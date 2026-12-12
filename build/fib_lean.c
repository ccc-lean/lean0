#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef intptr_t V;
typedef struct { long n; const char *p; } Str;
typedef struct { long tag; V f[]; } Node;
static Str *rt_s(V v) { return (Str *)v; }
static V rt_mk(const char *p, long n) { Str *s = malloc(sizeof(Str)); char *q = malloc(n + 1); memcpy(q, p, n); q[n] = 0; s->n = n; s->p = q; return (V)s; }
static V rt_node(long tag, long n, V *f) { Node *x = malloc(sizeof(Node) + n * sizeof(V)); long i; x->tag = tag; for (i = 0; i < n; i++) x->f[i] = f[i]; return (V)x; }
static V rt_strLen(V s) { return rt_s(s)->n; }
static V rt_strByte(V s, V i) { return i < rt_s(s)->n ? (unsigned char)rt_s(s)->p[i] : 0; }
static V rt_strSub(V s, V i, V j) { long n = rt_s(s)->n; if (j > n) j = n; if (i >= j) return rt_mk("", 0); return rt_mk(rt_s(s)->p + i, j - i); }
static V rt_strCat(V a, V b) { long na = rt_s(a)->n, nb = rt_s(b)->n; char *q = malloc(na + nb + 1); Str *s = malloc(sizeof(Str)); memcpy(q, rt_s(a)->p, na); memcpy(q + na, rt_s(b)->p, nb); q[na + nb] = 0; s->n = na + nb; s->p = q; return (V)s; }
static V rt_strEq(V a, V b) { return rt_s(a)->n == rt_s(b)->n && memcmp(rt_s(a)->p, rt_s(b)->p, rt_s(a)->n) == 0; }
static V rt_natEq(V a, V b) { return a == b; }
static V rt_natToStr(V n) { char buf[32]; snprintf(buf, sizeof buf, "%lld", (long long)n); return rt_mk(buf, strlen(buf)); }
static V rt_byteStr(V b) { char c = (char)b; return rt_mk(&c, 1); }
static V rt_nsub(V a, V b) { return a > b ? a - b : 0; }
static V rt_ndiv(V a, V b) { return b == 0 ? 0 : a / b; }
static V rt_nmod(V a, V b) { return b == 0 ? a : a % b; }
static V rt_readfile(const char *path) { FILE *f = fopen(path, "rb"); long n; char *q; if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(1); } fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET); q = malloc(n + 1); fread(q, 1, n, f); fclose(f); return rt_mk(q, n); }
static void rt_print(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stdout); }
V f_fib(V v_n);
V f_main(void);
V f_fib(V v_n) { return (((v_n < ((V)2))) ? (v_n) : ((f_fib(rt_nsub(v_n, ((V)1))) + f_fib(rt_nsub(v_n, ((V)2)))))); }
V f_main(void) { return f_fib(((V)20)); }
int main(void) { printf("%lld\n", (long long)f_main()); return 0; }
