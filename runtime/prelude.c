#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <setjmp.h>
typedef intptr_t V;
typedef struct { long n; const char *p; } Str;
typedef struct { long tag; V f[]; } Node;
typedef struct { long n; unsigned int d[]; } Big;
/* ---- v2.2 記憶體管理：保守式 mark-sweep GC ----
   小物件（<= 4096 位元組）依大小類別放在 64KB 對齊的區段（每區段單一類別與單一種類），
   大物件個別 malloc；區段表（雜湊）把任意位址對應回物件，支援內部指標。
   根：C 堆疊（main 記下堆疊底，setjmp 溢出暫存器）＋ rt_root 登記的靜態槽（CAF 快取）。
   種類：ns=1 為不含指標（Str/Big），ns=0 為需掃描（Node/閉包）。
   全部狀態放在弱符號 rt_H，分檔編譯時各模組的 runtime 副本共用同一個堆積。
   LEAN0_GC=0 關閉回收（等同 v1.5 arena，只配置不回收）；LEAN0_GC=<位元組數> 改為每配置固定位元組數就回收一次（壓力測試用）。 */
#define RT_SEG 65536
#define RT_SMALLMAX 4096
#define RT_NCLS 48
#define RT_HB 16384
#define RT_MINGC 33554432
typedef struct RtChunk { struct RtChunk *next; char *start; char *end; size_t osz; size_t nobj; int cls; int ns; int large; unsigned char lmark; unsigned char *mark; } RtChunk;
typedef struct RtSE { uintptr_t seg; RtChunk *c; struct RtSE *next; } RtSE;
typedef struct { const char *k; Str *s; } RtLit;
typedef struct {
  int init, gcoff, gcfix; char *stackbase;
  RtSE *ht[RT_HB]; RtChunk *chunks; void *freel[2][RT_NCLS]; size_t csz[RT_NCLS];
  char *segp, *sege; void *segfree; uintptr_t lo, hi;
  size_t since, thresh, mingc, live, heap, peak; unsigned long long total, ngc;
  V **roots; size_t nroots, croots; uintptr_t *mstk; size_t msp, mcap;
  RtLit *lits; size_t nlits, clits;
} RtHeap;
RtHeap rt_H __attribute__((weak)) = {0};
static void rt_hinit(void) {
  RtHeap *H = &rt_H; int i;
  static const size_t big[16] = {320, 384, 448, 512, 640, 768, 896, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096};
  for (i = 0; i < 32; i++) H->csz[i] = 8 * (i + 1);
  for (i = 0; i < 16; i++) H->csz[32 + i] = big[i];
  H->mingc = RT_MINGC; H->lo = ~(uintptr_t)0; H->hi = 0;
  { const char *g = getenv("LEAN0_GC"); if (g && strcmp(g, "0") == 0) H->gcoff = 1; else if (g && atol(g) > 0) { H->mingc = (size_t)atol(g); H->gcfix = 1; } }
  H->thresh = H->mingc;
  H->init = 1;
}
static int rt_clsOf(size_t n) { int i; if (n <= 256) return n == 0 ? 0 : (int)((n - 1) >> 3); for (i = 32; i < RT_NCLS; i++) if (n <= rt_H.csz[i]) return i; return RT_NCLS - 1; }
static void rt_bounds(char *a, char *b) { if ((uintptr_t)a < rt_H.lo) rt_H.lo = (uintptr_t)a; if ((uintptr_t)b > rt_H.hi) rt_H.hi = (uintptr_t)b; }
static void rt_htadd(char *a, char *b, RtChunk *c) { uintptr_t s; for (s = (uintptr_t)a >> 16; s <= ((uintptr_t)b - 1) >> 16; s++) { RtSE *e = (RtSE*)malloc(sizeof(RtSE)); e->seg = s; e->c = c; e->next = rt_H.ht[s & (RT_HB - 1)]; rt_H.ht[s & (RT_HB - 1)] = e; } rt_bounds(a, b); }
static void rt_htdel(char *a, char *b, RtChunk *c) { uintptr_t s; for (s = (uintptr_t)a >> 16; s <= ((uintptr_t)b - 1) >> 16; s++) { RtSE **pp = &rt_H.ht[s & (RT_HB - 1)]; while (*pp) { if ((*pp)->seg == s && (*pp)->c == c) { RtSE *d = *pp; *pp = d->next; free(d); break; } pp = &(*pp)->next; } } }
static RtChunk *rt_find(uintptr_t w, size_t *idx) {
  RtSE *e; if (w < rt_H.lo || w >= rt_H.hi) return 0;
  for (e = rt_H.ht[(w >> 16) & (RT_HB - 1)]; e; e = e->next) if (e->seg == (w >> 16)) { RtChunk *c = e->c; if (w >= (uintptr_t)c->start && w < (uintptr_t)c->end) { *idx = c->large ? 0 : (w - (uintptr_t)c->start) / c->osz; return c; } }
  return 0;
}
static char *rt_newseg(void) {
  char *s; RtHeap *H = &rt_H;
  if (H->segfree) { s = (char*)H->segfree; H->segfree = *(void**)s; return s; }
  if (H->segp == H->sege) { char *r = (char*)malloc(RT_SEG * 65); if (!r) { fputs("lean0: out of memory", stderr); fputc(10, stderr); exit(1); } H->segp = (char*)(((uintptr_t)r + RT_SEG - 1) & ~(uintptr_t)(RT_SEG - 1)); H->sege = H->segp + RT_SEG * 64; }
  s = H->segp; H->segp += RT_SEG; return s;
}
static void rt_gc(void);
static void rt_maybegc(void) { if (!rt_H.gcoff && rt_H.stackbase && rt_H.since >= rt_H.thresh) rt_gc(); }
static void rt_refill(int cls, int ns) {
  RtHeap *H = &rt_H; char *seg; RtChunk *c; size_t osz, n, i; char *p; void *fl;
  rt_maybegc(); if (H->freel[ns][cls]) return;
  seg = rt_newseg(); c = (RtChunk*)seg; osz = H->csz[cls];
  n = (RT_SEG - sizeof(RtChunk) - 16) / (osz + 1);
  for (;;) { char *st = (char*)(((uintptr_t)(seg + sizeof(RtChunk) + n) + 15) & ~(uintptr_t)15); if (st + n * osz <= seg + RT_SEG) { c->start = st; break; } n--; }
  c->mark = (unsigned char*)(seg + sizeof(RtChunk)); memset(c->mark, 0, n);
  c->end = c->start + n * osz; c->osz = osz; c->nobj = n; c->cls = cls; c->ns = ns; c->large = 0;
  c->next = H->chunks; H->chunks = c; rt_htadd(seg, seg + RT_SEG, c); H->heap += RT_SEG; if (H->heap > H->peak) H->peak = H->heap;
  fl = H->freel[ns][cls];
  for (i = n; i > 0; i--) { p = c->start + (i - 1) * osz; *(uintptr_t*)p = ~(uintptr_t)fl; fl = p; }
  H->freel[ns][cls] = fl;
}
static void *rt_allocL(size_t n, int ns) {
  RtHeap *H = &rt_H; RtChunk *c; char *p;
  rt_maybegc();
  c = (RtChunk*)malloc(sizeof(RtChunk)); p = (char*)malloc(n); if (!c || !p) { fputs("lean0: out of memory", stderr); fputc(10, stderr); exit(1); }
  c->start = p; c->end = p + n; c->osz = n; c->nobj = 1; c->cls = -1; c->ns = ns; c->large = 1; c->lmark = 0; c->mark = &c->lmark;
  c->next = H->chunks; H->chunks = c; rt_htadd(p, p + n, c);
  H->since += n; H->total += n; H->heap += n; if (H->heap > H->peak) H->peak = H->heap;
  if (!ns) memset(p, 0, n);
  return p;
}
static void *rt_allocK(size_t n, int ns) {
  RtHeap *H = &rt_H; int cls; void *p; size_t sz;
  if (!H->init) rt_hinit();
  if (n > RT_SMALLMAX) return rt_allocL(n, ns);
  cls = rt_clsOf(n);
  if (!H->freel[ns][cls]) rt_refill(cls, ns);
  p = H->freel[ns][cls]; H->freel[ns][cls] = (void*)~(*(uintptr_t*)p);
  sz = H->csz[cls]; H->since += sz; H->total += sz;
  if (!ns) memset(p, 0, sz);
  return p;
}
static void *rt_alloc(size_t n) { return rt_allocK(n, 0); }
static void rt_root(V *p) {
  RtHeap *H = &rt_H;
  if (H->nroots == H->croots) { H->croots = H->croots ? H->croots * 2 : 64; H->roots = (V**)realloc(H->roots, H->croots * sizeof(V*)); }
  H->roots[H->nroots++] = p;
}
static void rt_markw(uintptr_t w) {
  RtHeap *H = &rt_H; size_t i; RtChunk *c = rt_find(w, &i);
  if (!c || c->mark[i]) return;
  c->mark[i] = 1;
  if (c->ns) return;
  if (H->msp + 2 > H->mcap) { H->mcap = H->mcap ? H->mcap * 2 : 4096; H->mstk = (uintptr_t*)realloc(H->mstk, H->mcap * sizeof(uintptr_t)); }
  H->mstk[H->msp++] = (uintptr_t)(c->start + i * c->osz); H->mstk[H->msp++] = c->osz;
}
static void rt_drain(void) {
  RtHeap *H = &rt_H;
  while (H->msp > 0) { size_t n = H->mstk[--H->msp] / sizeof(uintptr_t); uintptr_t *p = (uintptr_t*)H->mstk[--H->msp]; size_t k; for (k = 0; k < n; k++) rt_markw(p[k]); }
}
static void __attribute__((noinline)) rt_markstack(void) {
  volatile uintptr_t here = 0; uintptr_t *p = (uintptr_t*)(((uintptr_t)&here) & ~(uintptr_t)7); uintptr_t *e = (uintptr_t*)rt_H.stackbase;
  for (; p < e; p++) { rt_markw(*p); rt_drain(); }
}
static void rt_sweep(void) {
  RtHeap *H = &rt_H; RtChunk **pp = &H->chunks; size_t live = 0, i;
  memset(H->freel, 0, sizeof H->freel);
  while (*pp) {
    RtChunk *c = *pp;
    if (c->large) {
      if (c->lmark) { c->lmark = 0; live += c->osz; pp = &c->next; }
      else { *pp = c->next; rt_htdel(c->start, c->end, c); H->heap -= c->osz; free(c->start); free(c); }
    } else {
      size_t used = 0; void *fl = H->freel[c->ns][c->cls]; void *keep = fl;
      for (i = c->nobj; i > 0; i--) { if (c->mark[i - 1]) { c->mark[i - 1] = 0; used++; } else { char *p = c->start + (i - 1) * c->osz; *(uintptr_t*)p = ~(uintptr_t)fl; fl = p; } }
      if (used == 0) { char *seg = (char*)c; *pp = c->next; rt_htdel(seg, seg + RT_SEG, c); H->heap -= RT_SEG; *(void**)seg = H->segfree; H->segfree = seg; H->freel[c->ns][c->cls] = keep; }
      else { H->freel[c->ns][c->cls] = fl; live += used * c->osz; pp = &c->next; }
    }
  }
  H->live = live;
}
static void __attribute__((noinline)) rt_gc(void) {
  RtHeap *H = &rt_H; jmp_buf jb; size_t i;
  setjmp(jb); __builtin_unwind_init();
  rt_markstack();
  for (i = 0; i < H->nroots; i++) { rt_markw((uintptr_t)*H->roots[i]); rt_drain(); }
  rt_sweep();
  H->ngc++; H->since = 0; H->thresh = (H->gcfix || H->live < H->mingc) ? H->mingc : H->live;
}
static void rt_gcinit(void *base) { if (!rt_H.init) rt_hinit(); rt_H.stackbase = (char*)base; }
static void rt_memstat(void) { fprintf(stderr, "[lean0-mem] total=%llu chunks=%llu gc=%llu live=%llu peak=%llu", rt_H.total, (unsigned long long)(rt_H.peak / RT_SEG), rt_H.ngc, (unsigned long long)rt_H.live, (unsigned long long)rt_H.peak); fputc(10, stderr); }
static Str *rt_s(V v) { return (Str *)v; }
static V rt_mkS(long n) { Str *s = (Str*)rt_allocK(sizeof(Str) + n + 1, 1); char *q = (char*)(s + 1); q[n] = 0; s->n = n; s->p = q; return (V)s; }
static V rt_mk(const char *p, long n) { V v = rt_mkS(n); memcpy((char*)rt_s(v)->p, p, n); return v; }
static V rt_lit(const char *p, long n) {
  RtHeap *H = &rt_H; size_t h, m; Str *s;
  if (H->nlits * 2 >= H->clits) { size_t oc = H->clits, nc = oc ? oc * 2 : 1024, k; RtLit *nt = (RtLit*)calloc(nc, sizeof(RtLit)); for (k = 0; k < oc; k++) if (H->lits[k].k) { h = ((uintptr_t)H->lits[k].k >> 3) & (nc - 1); while (nt[h].k) h = (h + 1) & (nc - 1); nt[h] = H->lits[k]; } free(H->lits); H->lits = nt; H->clits = nc; }
  m = H->clits - 1; h = ((uintptr_t)p >> 3) & m;
  while (H->lits[h].k) { if (H->lits[h].k == p) return (V)H->lits[h].s; h = (h + 1) & m; }
  s = (Str*)malloc(sizeof(Str)); s->n = n; s->p = p; H->lits[h].k = p; H->lits[h].s = s; H->nlits++;
  return (V)s;
}
/* 每個字串字面值出現處各有一格靜態快取：只有第一次求值查雜湊表 */
#define RT_LIT(p, n) ({ static V rt_lc_ = 0; rt_lc_ ? rt_lc_ : (rt_lc_ = rt_lit(p, n)); })
static V rt_node(long tag, long n, V *f) { Node *x = (Node*)rt_allocK(sizeof(Node) + n * sizeof(V), 0); long i; x->tag = tag; for (i = 0; i < n; i++) x->f[i] = f[i]; return (V)x; }
static int rt_isS(V v) { return (v & 1) != 0 || v == 0; }
static long long rt_getS(V v) { return v == 0 ? 0 : ((long long)v) >> 1; }
static V rt_small(long long v) { return v == 0 ? 0 : (V)((((unsigned long long)v) << 1) | 1); }
#define RT_SMAX 4611686018427387903LL
static Big *rt_bigN(long n) { Big *b = (Big*)rt_allocK(sizeof(Big) + (n > 0 ? n : 1) * sizeof(unsigned int), 1); b->n = n > 0 ? n : 1; { long i; for (i = 0; i < b->n; i++) b->d[i] = 0; } return b; }
static Big *rt_trimB(Big *b) { while (b->n > 1 && b->d[b->n - 1] == 0) b->n--; return b; }
static V rt_fromBig(Big *b) { rt_trimB(b); if (b->n == 0 || (b->n == 1 && b->d[0] == 0)) return 0; if (b->n == 1) return rt_small((long long)b->d[0]); if (b->n == 2 && b->d[1] < 1073741824u) { long long v = (long long)b->d[0] + ((long long)b->d[1] << 30); if (v <= RT_SMAX) return rt_small(v); } return (V)b; }
static Big *rt_toBig(V v) { if (rt_isS(v)) { long long x = rt_getS(v); Big *b = rt_bigN(3); b->d[0] = (unsigned int)(x & 0x3FFFFFFF); b->d[1] = (unsigned int)(((unsigned long long)x >> 30) & 0x3FFFFFFF); b->d[2] = (unsigned int)((unsigned long long)x >> 60); return rt_trimB(b); } return (Big*)v; }
static V rt_fromLL(long long v) { if (v <= RT_SMAX) return rt_small(v); Big *b = rt_bigN(3); unsigned long long u = (unsigned long long)v; b->d[0] = (unsigned int)(u & 0x3FFFFFFF); b->d[1] = (unsigned int)((u >> 30) & 0x3FFFFFFF); b->d[2] = (unsigned int)(u >> 60); return rt_fromBig(b); }
static int rt_bigcmp(Big *a, Big *b) { if (a->n != b->n) return a->n < b->n ? -1 : 1; long i; for (i = a->n - 1; i >= 0; i--) if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1; return 0; }
static int rt_cmpV(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); return x < y ? -1 : (x > y ? 1 : 0); } return rt_bigcmp(rt_toBig(a), rt_toBig(b)); }
static V rt_bigadd(Big *a, Big *b) { long n = (a->n > b->n ? a->n : b->n) + 1; Big *r = rt_bigN(n); unsigned int c = 0; long i; for (i = 0; i < n; i++) { unsigned int t = c; if (i < a->n) t += a->d[i]; if (i < b->n) t += b->d[i]; r->d[i] = t & 0x3FFFFFFFu; c = t >> 30; } return rt_fromBig(r); }
static Big *rt_bigsubB(Big *a, Big *b) { Big *r = rt_bigN(a->n); long i; unsigned int br = 0; for (i = 0; i < a->n; i++) { long long t = (long long)a->d[i] - br - (i < b->n ? (long long)b->d[i] : 0); if (t < 0) { t += 1073741824LL; br = 1; } else br = 0; r->d[i] = (unsigned int)t; } return rt_trimB(r); }
static V rt_bigmul(Big *a, Big *b) { long n = a->n + b->n; Big *r = rt_bigN(n); long i, j; for (i = 0; i < n; i++) r->d[i] = 0; for (i = 0; i < a->n; i++) { unsigned long long c = 0; for (j = 0; j < b->n; j++) { unsigned long long t = (unsigned long long)a->d[i] * b->d[j] + r->d[i + j] + c; r->d[i + j] = (unsigned int)(t & 0x3FFFFFFFull); c = t >> 30; } long k = i + b->n; while (c && k < n) { unsigned long long t = r->d[k] + c; r->d[k] = (unsigned int)(t & 0x3FFFFFFFull); c = t >> 30; k++; } } return rt_fromBig(r); }
static Big *rt_shl1(Big *b, unsigned int bit) { Big *r = rt_bigN(b->n + 1); long i; unsigned int c = bit; for (i = 0; i < b->n; i++) { unsigned int nv = ((b->d[i] << 1) | c) & 0x3FFFFFFFu; c = (b->d[i] >> 29) & 1u; r->d[i] = nv; } r->d[b->n] = c; return rt_trimB(r); }
static unsigned int rt_bit(Big *b, long i) { if (i < 0 || i >= b->n * 30) return 0; return (b->d[i / 30] >> (i % 30)) & 1u; }
static void rt_divmod(Big *a, Big *b, Big **qo, Big **ro) { Big *q = rt_bigN(a->n); Big *r = rt_bigN(1); long bit; for (bit = a->n * 30 - 1; bit >= 0; bit--) { r = rt_shl1(r, rt_bit(a, bit)); if (rt_bigcmp(r, b) >= 0) { r = rt_bigsubB(r, b); q->d[bit / 30] |= (1u << (bit % 30)); } } *qo = rt_trimB(q); *ro = rt_trimB(r); }
static V rt_nadd(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); unsigned long long r = (unsigned long long)x + (unsigned long long)y; if (r <= (unsigned long long)RT_SMAX) return rt_small((long long)r); } return rt_bigadd(rt_toBig(a), rt_toBig(b)); }
static V rt_nsub(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); return x >= y ? rt_small(x - y) : 0; } int c = rt_cmpV(a, b); if (c <= 0) return 0; return rt_fromBig(rt_bigsubB(rt_toBig(a), rt_toBig(b))); }
static V rt_nmul(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); if (x == 0 || y == 0) return 0; unsigned long long r = (unsigned long long)x * (unsigned long long)y; if (r <= (unsigned long long)RT_SMAX) return rt_small((long long)r); } return rt_bigmul(rt_toBig(a), rt_toBig(b)); }
static V rt_ndiv(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long y = rt_getS(b); if (y == 0) return 0; return rt_small(rt_getS(a) / y); } Big *qa, *ra; rt_divmod(rt_toBig(a), rt_toBig(b), &qa, &ra); return rt_fromBig(qa); }
static V rt_nmod(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long y = rt_getS(b); if (y == 0) return 0; return rt_small(rt_getS(a) % y); } Big *qa, *ra; rt_divmod(rt_toBig(a), rt_toBig(b), &qa, &ra); return rt_fromBig(ra); }
static V rt_nlt(V a, V b) { return rt_cmpV(a, b) < 0 ? rt_small(1) : 0; }
static V rt_nle(V a, V b) { return rt_cmpV(a, b) <= 0 ? rt_small(1) : 0; }
static V rt_ngt(V a, V b) { return rt_cmpV(a, b) > 0 ? rt_small(1) : 0; }
static V rt_nge(V a, V b) { return rt_cmpV(a, b) >= 0 ? rt_small(1) : 0; }
static V rt_neq(V a, V b) { return rt_cmpV(a, b) == 0 ? rt_small(1) : 0; }
static V rt_natEq(V a, V b) { return rt_neq(a, b); }
static int rt_truthy(V v) { return v != 0; }
static V rt_not(V v) { return v ? 0 : rt_small(1); }
static V rt_b(V v) { return v ? rt_small(1) : 0; }
static V rt_bigFromStr(const char *s) { long len = strlen(s); V acc = 0; long i; for (i = 0; i < len; i++) acc = rt_nadd(rt_nmul(acc, rt_small(10)), rt_small(s[i] - '0')); return acc; }
static V rt_natToStr(V v) { if (rt_isS(v)) { char buf[32]; snprintf(buf, sizeof buf, "%lld", rt_getS(v)); return rt_mk(buf, strlen(buf)); } Big *b = (Big*)v; if (b->n == 0 || (b->n == 1 && b->d[0] == 0)) return rt_mk("0", 1); unsigned int *t = (unsigned int*)malloc(b->n * sizeof(unsigned int)); long n = b->n, i, j; for (i = 0; i < n; i++) t[i] = b->d[i]; char *out = (char*)malloc(n * 10 + 4); long pos = 0; while (n > 0) { unsigned long long rem = 0; for (j = n - 1; j >= 0; j--) { unsigned long long cur = (rem << 30) | t[j]; t[j] = (unsigned int)(cur / 1000000000ull); rem = cur % 1000000000ull; } while (n > 0 && t[n - 1] == 0) n--; char tmp[16]; int L = snprintf(tmp, sizeof tmp, n > 0 ? "%09llu" : "%llu", rem); for (j = L - 1; j >= 0; j--) out[pos++] = tmp[j]; } long lo = 0, hi = pos - 1; while (lo < hi) { char c = out[lo]; out[lo] = out[hi]; out[hi] = c; lo++; hi--; } V r = rt_mk(out, pos); free(t); free(out); return r; }
static V rt_strLen(V s) { return rt_small(rt_s(s)->n); }
static V rt_strByte(V s, V i) { long long k = rt_getS(i); return k < rt_s(s)->n ? rt_small((unsigned char)rt_s(s)->p[k]) : 0; }
static V rt_strSub(V s, V i, V j) { long n = rt_s(s)->n; long long ii = rt_getS(i), jj = rt_getS(j); if (jj > n) jj = n; if (ii >= jj) return rt_mk("", 0); return rt_mk(rt_s(s)->p + ii, jj - ii); }
static V rt_strCat(V a, V b) { long na = rt_s(a)->n, nb = rt_s(b)->n; V r; char *q; if (na == 0) return b; if (nb == 0) return a; r = rt_mkS(na + nb); q = (char*)rt_s(r)->p; memcpy(q, rt_s(a)->p, na); memcpy(q + na, rt_s(b)->p, nb); return r; }
static V rt_strConcat(V xs) { long total = 0, pos = 0; V p = xs, r; char *q; while (((Node*)p)->tag != 0) { total += rt_s(((Node*)p)->f[0])->n; p = ((Node*)p)->f[1]; } r = rt_mkS(total); q = (char*)rt_s(r)->p; p = xs; while (((Node*)p)->tag != 0) { V s = ((Node*)p)->f[0]; long n = rt_s(s)->n; memcpy(q + pos, rt_s(s)->p, n); pos += n; p = ((Node*)p)->f[1]; } return r; }
static V rt_readfile(const char *path) { FILE *f = fopen(path, "rb"); long n; V r; if (!f) { fprintf(stderr, "cannot open %s", path); fputc(10, stderr); exit(1); } fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET); r = rt_mkS(n); if (fread((char*)rt_s(r)->p, 1, n, f) != (size_t)n) { fprintf(stderr, "cannot read %s", path); fputc(10, stderr); exit(1); } fclose(f); return r; }
static V rt_strEq(V a, V b) { return rt_s(a)->n == rt_s(b)->n && memcmp(rt_s(a)->p, rt_s(b)->p, rt_s(a)->n) == 0 ? rt_small(1) : 0; }
static V rt_clo(void *fp, V np, V nc, V *caps) { V f[64]; long i; f[0] = (V)fp; f[1] = np; for (i = 0; i < nc; i++) f[2 + i] = caps[i]; return rt_node(1000000007L, 2 + nc, f); } static V rt_apply(V c, V n, V *a) { Node *x = (Node *)c; if (n != x->f[1]) exit(1); return ((V (*)(V, V *))(void *)x->f[0])(c, a); } static V rt_ap0(V c) { Node *x = (Node *)c; return ((V (*)(V, V *))(void *)x->f[0])(c, 0); } static V rt_ap1(V c, V a0) { Node *x = (Node *)c; V a[1]; a[0] = a0; return ((V (*)(V, V *))(void *)x->f[0])(c, a); } static V rt_ap2(V c, V a0, V a1) { Node *x = (Node *)c; V a[2]; a[0] = a0; a[1] = a1; return ((V (*)(V, V *))(void *)x->f[0])(c, a); } static V rt_ap3(V c, V a0, V a1, V a2) { Node *x = (Node *)c; V a[3]; a[0] = a0; a[1] = a1; a[2] = a2; return ((V (*)(V, V *))(void *)x->f[0])(c, a); }
static V rt_println(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stdout); fputc(10, stdout); return 0; }
static V rt_eprint(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stderr); return 0; }
static V rt_eprintln(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stderr); fputc(10, stderr); return 0; }
static V rt_readfileV(V path) { return rt_readfile(rt_s(path)->p); }
static V rt_print(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stdout); return 0; }
static V rt_byteStr(V b) { char c = (char)rt_getS(b); return rt_mk(&c, 1); }
static V rt_utf8Str(V n) { long long x = rt_getS(n); char q[4]; long k = 0; if (x < 0x80) q[k++] = (char)x; else if (x < 0x800) { q[k++] = (char)(0xC0 | (x >> 6)); q[k++] = (char)(0x80 | (x & 0x3F)); } else if (x < 0x10000) { q[k++] = (char)(0xE0 | (x >> 12)); q[k++] = (char)(0x80 | ((x >> 6) & 0x3F)); q[k++] = (char)(0x80 | (x & 0x3F)); } else { q[k++] = (char)(0xF0 | (x >> 18)); q[k++] = (char)(0x80 | ((x >> 12) & 0x3F)); q[k++] = (char)(0x80 | ((x >> 6) & 0x3F)); q[k++] = (char)(0x80 | (x & 0x3F)); } return rt_mk(q, k); }
/* ---- v2.3 Array：持久向量（32 叉 trie + tail），全部操作非破壞性 ---- */
#define RT_ARR 1000000009L
#define RT_AN 1000000010L
typedef struct { long tag; long cnt; long shift; Node *root; Node *tail; } RtArr;
static Node *rt_anew(long n) { Node *x = (Node*)rt_allocK(sizeof(Node) + n * sizeof(V), 0); long i; x->tag = RT_AN; for (i = 0; i < n; i++) x->f[i] = 0; return x; }
static Node *rt_acopy(Node *s, long n, long m) { Node *x = rt_anew(m); long i; for (i = 0; i < n && i < m; i++) x->f[i] = s->f[i]; return x; }
static V rt_amk(long cnt, long shift, Node *root, Node *tail) { RtArr *a = (RtArr*)rt_allocK(sizeof(RtArr), 0); a->tag = RT_ARR; a->cnt = cnt; a->shift = shift; a->root = root; a->tail = tail; return (V)a; }
static long rt_atoff(long cnt) { return cnt < 32 ? 0 : ((cnt - 1) >> 5) << 5; }
static long rt_idx(V i) { if (i == 0) return 0; if (i & 1) return (long)(i >> 1); return -1; }
static V rt_arrEmpty(void) { return rt_amk(0, 5, rt_anew(32), rt_anew(0)); }
static V rt_arrSize(V v) { return rt_small(((RtArr*)v)->cnt); }
static Node *rt_aleaf(RtArr *a, long i) { Node *n; long lv; if (i >= rt_atoff(a->cnt)) return a->tail; n = a->root; for (lv = a->shift; lv > 0; lv -= 5) n = (Node*)n->f[(i >> lv) & 31]; return n; }
static V rt_arrPanic(void) { fputs("PANIC: index out of bounds", stderr); fputc(10, stderr); return 0; }
static V rt_arrGet(V v, V iv) { RtArr *a = (RtArr*)v; long i = rt_idx(iv); if (i < 0 || i >= a->cnt) return rt_arrPanic(); return rt_aleaf(a, i)->f[i & 31]; }
static Node *rt_anewpath(long lv, Node *n) { Node *r; if (lv == 0) return n; r = rt_anew(32); r->f[0] = (V)rt_anewpath(lv - 5, n); return r; }
static Node *rt_apushtail(long cnt, long lv, Node *p, Node *t) { long sub = ((cnt - 1) >> lv) & 31; Node *r = rt_acopy(p, 32, 32); if (lv == 5) r->f[sub] = (V)t; else { Node *c = (Node*)p->f[sub]; r->f[sub] = (V)(c ? rt_apushtail(cnt, lv - 5, c, t) : rt_anewpath(lv - 5, t)); } return r; }
static V rt_arrPush(V v, V x) {
  RtArr *a = (RtArr*)v; long cnt = a->cnt, tl = cnt - rt_atoff(cnt); Node *nt, *nr; long sh = a->shift;
  if (tl < 32) { nt = rt_acopy(a->tail, tl, tl + 1); nt->f[tl] = x; return rt_amk(cnt + 1, sh, a->root, nt); }
  if ((cnt >> 5) > (1L << sh)) { nr = rt_anew(32); nr->f[0] = (V)a->root; nr->f[1] = (V)rt_anewpath(sh, a->tail); sh += 5; }
  else nr = rt_apushtail(cnt, sh, a->root, a->tail);
  nt = rt_anew(1); nt->f[0] = x; return rt_amk(cnt + 1, sh, nr, nt);
}
static Node *rt_aassoc(long lv, Node *n, long i, V x) { Node *r = rt_acopy(n, 32, 32); if (lv == 0) r->f[i & 31] = x; else { long sub = (i >> lv) & 31; r->f[sub] = (V)rt_aassoc(lv - 5, (Node*)n->f[sub], i, x); } return r; }
static V rt_arrSet(V v, V iv, V x) {
  RtArr *a = (RtArr*)v; long i = rt_idx(iv), off = rt_atoff(a->cnt);
  if (i < 0 || i >= a->cnt) { rt_arrPanic(); return v; }
  if (i >= off) { Node *nt = rt_acopy(a->tail, a->cnt - off, a->cnt - off); nt->f[i - off] = x; return rt_amk(a->cnt, a->shift, a->root, nt); }
  return rt_amk(a->cnt, a->shift, rt_aassoc(a->shift, a->root, i, x), a->tail);
}
static Node *rt_apoptail(long cnt, long lv, Node *n) {
  long sub = ((cnt - 2) >> lv) & 31; Node *r;
  if (lv > 5) { Node *c = rt_apoptail(cnt, lv - 5, (Node*)n->f[sub]); if (!c && sub == 0) return 0; r = rt_acopy(n, 32, 32); r->f[sub] = (V)c; return r; }
  if (sub == 0) return 0;
  r = rt_acopy(n, 32, 32); r->f[sub] = 0; return r;
}
static V rt_arrPop(V v) {
  RtArr *a = (RtArr*)v; long cnt = a->cnt, off = rt_atoff(cnt), sh = a->shift; Node *nt, *nr;
  if (cnt == 0) return v;
  if (cnt == 1) return rt_arrEmpty();
  if (cnt - off > 1) { nt = rt_acopy(a->tail, cnt - off - 1, cnt - off - 1); return rt_amk(cnt - 1, sh, a->root, nt); }
  nt = rt_aleaf(a, cnt - 2); nr = rt_apoptail(cnt, sh, a->root); if (!nr) nr = rt_anew(32);
  if (sh > 5 && nr->f[1] == 0) { nr = (Node*)nr->f[0]; sh -= 5; }
  return rt_amk(cnt - 1, sh, nr, nt);
}
static V rt_arrToList(V v) { RtArr *a = (RtArr*)v; long i; V r = rt_node(0, 0, 0); for (i = a->cnt - 1; i >= 0; i--) { V f[2]; f[0] = rt_aleaf(a, i)->f[i & 31]; f[1] = r; r = rt_node(1, 2, f); } return r; }
static V rt_forInL(V v) { if (v && !(v & 1) && ((Node*)v)->tag == RT_ARR) return rt_arrToList(v); return v; }
