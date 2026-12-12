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
static V c_Tok_id(V a0) { V f[] = {a0}; return rt_node(0, 1, f); }
static V c_Tok_num(V a0) { V f[] = {a0}; return rt_node(1, 1, f); }
static V c_Tok_str(V a0) { V f[] = {a0}; return rt_node(2, 1, f); }
static V c_Tok_sym(V a0) { V f[] = {a0}; return rt_node(3, 1, f); }
static V c_Tok_eof(void) { return rt_node(4, 0, 0); }
static V c_TL_nil(void) { return rt_node(0, 0, 0); }
static V c_TL_cons(V a0, V a1) { V f[] = {a0, a1}; return rt_node(1, 2, f); }
static V c_SL_nil(void) { return rt_node(0, 0, 0); }
static V c_SL_cons(V a0, V a1) { V f[] = {a0, a1}; return rt_node(1, 2, f); }
static V c_Expr_nat(V a0) { V f[] = {a0}; return rt_node(0, 1, f); }
static V c_Expr_str(V a0) { V f[] = {a0}; return rt_node(1, 1, f); }
static V c_Expr_var(V a0) { V f[] = {a0}; return rt_node(2, 1, f); }
static V c_Expr_call(V a0, V a1) { V f[] = {a0, a1}; return rt_node(3, 2, f); }
static V c_Expr_bin(V a0, V a1, V a2) { V f[] = {a0, a1, a2}; return rt_node(4, 3, f); }
static V c_Expr_bnot(V a0) { V f[] = {a0}; return rt_node(5, 1, f); }
static V c_Expr_ifE(V a0, V a1, V a2) { V f[] = {a0, a1, a2}; return rt_node(6, 3, f); }
static V c_Expr_mat(V a0, V a1) { V f[] = {a0, a1}; return rt_node(7, 2, f); }
static V c_EL_nil(void) { return rt_node(0, 0, 0); }
static V c_EL_cons(V a0, V a1) { V f[] = {a0, a1}; return rt_node(1, 2, f); }
static V c_AL_nil(void) { return rt_node(0, 0, 0); }
static V c_AL_cons(V a0, V a1, V a2, V a3) { V f[] = {a0, a1, a2, a3}; return rt_node(1, 4, f); }
static V c_CL_nil(void) { return rt_node(0, 0, 0); }
static V c_CL_cons(V a0, V a1, V a2) { V f[] = {a0, a1, a2}; return rt_node(1, 3, f); }
static V c_Decl_inductiveD(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_Decl_structD(V a0, V a1) { V f[] = {a0, a1}; return rt_node(1, 2, f); }
static V c_Decl_funcD(V a0, V a1, V a2) { V f[] = {a0, a1, a2}; return rt_node(2, 3, f); }
static V c_Decl_skipD(void) { return rt_node(3, 0, 0); }
static V c_Decl_stopD(void) { return rt_node(4, 0, 0); }
static V c_Decl_errD(void) { return rt_node(5, 0, 0); }
static V c_DL_nil(void) { return rt_node(0, 0, 0); }
static V c_DL_cons(V a0, V a1) { V f[] = {a0, a1}; return rt_node(1, 2, f); }
static V c_SP_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_PE_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_AR_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_SR_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_DR_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_PT_mk(V a0, V a1, V a2) { V f[] = {a0, a1, a2}; return rt_node(0, 3, f); }
static V c_AA_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_CR_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_CLR_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
static V c_TP_mk(V a0, V a1) { V f[] = {a0, a1}; return rt_node(0, 2, f); }
V f_isLower(V v_b);
V f_isUpper(V v_b);
V f_isDigit(V v_b);
V f_isIdStart(V v_b);
V f_isIdChar(V v_b);
V f_isSpace(V v_b);
V f_isTwoSym(V v_s);
V f_isReserved(V v_s);
V f_isBuiltin(V v_s);
V f_tokOf(V v_ts);
V f_restOf(V v_ts);
V f_idText(V v_t);
V f_symText(V v_t);
V f_isIdTok(V v_t);
V f_isKw(V v_t, V v_s);
V f_isSym(V v_t, V v_s);
V f_isEof(V v_t);
V f_isTopKw(V v_t);
V f_eofTL(void);
V f_binPrec(V v_op);
V f_startsAtom(V v_t);
V f_isHeadId(V v_s);
V f_elNil(V v_xs);
V f_slIsNil(V v_l);
V f_slLen(V v_l);
V f_consSR(V v_x, V v_r);
V f_consAR(V v_e, V v_ar);
V f_skipN(V v_ts, V v_k);
V f_skipToTop(V v_ts);
V f_scanIdent(V v_src, V v_pos);
V f_scanDigits(V v_src, V v_pos);
V f_numVal(V v_src, V v_pos, V v_stop, V v_acc);
V f_skipLine(V v_src, V v_pos);
V f_unesc(V v_b);
V f_strBody(V v_src, V v_pos, V v_acc);
V f_isTwoAt(V v_src, V v_pos);
V f_revTL(V v_l, V v_acc);
V f_symTok(V v_src, V v_pos);
V f_lexAt(V v_src, V v_pos, V v_acc);
V f_lexFrom(V v_src, V v_pos);
V f_parsePatVars(V v_ts);
V f_parsePatAt(V v_c, V v_ts);
V f_parsePat(V v_ts);
V f_consArg(V v_e, V v_ar);
V f_parseExpr(V v_ts);
V f_parseExprAtom(V v_p);
V f_parseAtom(V v_ts);
V f_parseCall(V v_s, V v_ts);
V f_parseCallDone(V v_s, V v_ar);
V f_parseArgs(V v_ts);
V f_parseArgsOne(V v_p);
V f_parseSimple(V v_ts);
V f_parseParen(V v_ts);
V f_parseParenEnd(V v_p);
V f_parseBang(V v_ts);
V f_parseBin(V v_minp, V v_lhs, V v_ts);
V f_parseBinStep(V v_op, V v_minp, V v_lhs, V v_ts);
V f_parseBinR(V v_op, V v_minp, V v_lhs, V v_p);
V f_parseBinFin(V v_op, V v_minp, V v_lhs, V v_p);
V f_parseIf(V v_ts);
V f_parseIfCond(V v_p);
V f_parseIfThen(V v_c, V v_p);
V f_parseIfElse(V v_c, V v_t, V v_p);
V f_parseMatch(V v_ts);
V f_parseMatchWith(V v_p);
V f_parseMatchArms(V v_s, V v_aa);
V f_parseArms(V v_ts);
V f_parseArm(V v_ts);
V f_parseArmPat(V v_pt);
V f_parseArmBody(V v_c, V v_vs, V v_p);
V f_parseArmRest(V v_c, V v_vs, V v_body, V v_aa);
V f_skipGroups(V v_ts, V v_n);
V f_consCL(V v_cname, V v_n, V v_c);
V f_parseCtors(V v_ts);
V f_parseCtorGroups(V v_cname, V v_g);
V f_parseFieldNames(V v_ts);
V f_parseParams(V v_ts);
V f_parseInductiveDR(V v_name, V v_c);
V f_parseStructDR(V v_name, V v_f);
V f_parseDefFin(V v_name, V v_ps, V v_p);
V f_parseDefBody(V v_name, V v_ps, V v_ts);
V f_parseDefType(V v_name, V v_ps, V v_ts);
V f_parseDefParams(V v_name, V v_p);
V f_parseInductive(V v_ts);
V f_parseStructure(V v_ts);
V f_parseDef(V v_ts);
V f_parseDecl(V v_ts);
V f_parseProgram(V v_ts);
V f_parseProgramDR(V v_p);
V f_clTag(V v_tn, V v_cl, V v_name, V v_i);
V f_declCtorTag(V v_d, V v_name);
V f_ctorTag(V v_ds, V v_name);
V f_declFnArity(V v_d, V v_name);
V f_fnArity(V v_ds, V v_name);
V f_slIndex(V v_l, V v_f, V v_i);
V f_declFieldIdx(V v_d, V v_f);
V f_fieldIdx(V v_ds, V v_f);
V f_splitDot(V v_s, V v_i, V v_st);
V f_slMulti(V v_l);
V f_hasDot(V v_s);
V f_isUpperStart(V v_s);
V f_mangle(V v_s);
V f_projChain(V v_ds, V v_cur, V v_fs);
V f_genProj(V v_ds, V v_x);
V f_octal(V v_b);
V f_byteEsc(V v_b);
V f_escBytes(V v_s, V v_i, V v_acc);
V f_cstr(V v_s);
V f_paramsRest(V v_ps);
V f_paramsDecl(V v_ps);
V f_bindVars(V v_d, V v_vs, V v_i);
V f_caseTag(V v_ds, V v_cname);
V f_genExpr(V v_ds, V v_d, V v_e);
V f_genVar(V v_ds, V v_d, V v_x);
V f_genCall(V v_ds, V v_d, V v_f, V v_xs);
V f_genArgs(V v_ds, V v_d, V v_xs);
V f_genArgsRest(V v_ds, V v_d, V v_xs);
V f_genBin(V v_ds, V v_d, V v_op, V v_a, V v_b);
V f_genMatch(V v_ds, V v_d, V v_s, V v_arms);
V f_genArms(V v_ds, V v_d, V v_arms);
V f_genArm(V v_ds, V v_d, V v_cn, V v_vs, V v_body);
V f_argsDeclFrom(V v_n, V v_i);
V f_ctorParams(V v_n);
V f_argVals(V v_n, V v_i);
V f_ctorBody(V v_n, V v_tag);
V f_genCtorFn(V v_cn, V v_n, V v_tag);
V f_genCtorList(V v_tn, V v_cl, V v_i);
V f_genCtorD(V v_d);
V f_genCtorsAll(V v_ds);
V f_genProtoD(V v_d);
V f_genProtosAll(V v_ds);
V f_genFnD(V v_ds, V v_d);
V f_genFnsFrom(V v_ds, V v_cur);
V f_genFnsAll(V v_ds);
V f_genDriver(V v_ds);
V f_prelude(void);
V f_genProgram(V v_ds);
V f_compile(V v_src);
V f_isLower(V v_b) { return ((!(v_b < ((V)97))) && (v_b < ((V)123))); }
V f_isUpper(V v_b) { return ((!(v_b < ((V)65))) && (v_b < ((V)91))); }
V f_isDigit(V v_b) { return ((!(v_b < ((V)48))) && (v_b < ((V)58))); }
V f_isIdStart(V v_b) { return ((f_isLower(v_b) || f_isUpper(v_b)) || rt_natEq(v_b, ((V)95))); }
V f_isIdChar(V v_b) { return ((f_isIdStart(v_b) || f_isDigit(v_b)) || rt_natEq(v_b, ((V)39))); }
V f_isSpace(V v_b) { return (((rt_natEq(v_b, ((V)32)) || rt_natEq(v_b, ((V)10))) || rt_natEq(v_b, ((V)9))) || rt_natEq(v_b, ((V)13))); }
V f_isTwoSym(V v_s) { return ((((rt_strEq(v_s, rt_mk(":=", 2)) || rt_strEq(v_s, rt_mk("=>", 2))) || rt_strEq(v_s, rt_mk("++", 2))) || rt_strEq(v_s, rt_mk("&&", 2))) || rt_strEq(v_s, rt_mk("||", 2))); }
V f_isReserved(V v_s) { return ((((((((((((rt_strEq(v_s, rt_mk("def", 3)) || rt_strEq(v_s, rt_mk("partial", 7))) || rt_strEq(v_s, rt_mk("inductive", 9))) || rt_strEq(v_s, rt_mk("structure", 9))) || rt_strEq(v_s, rt_mk("where", 5))) || rt_strEq(v_s, rt_mk("deriving", 8))) || rt_strEq(v_s, rt_mk("mutual", 6))) || rt_strEq(v_s, rt_mk("end", 3))) || rt_strEq(v_s, rt_mk("if", 2))) || rt_strEq(v_s, rt_mk("then", 4))) || rt_strEq(v_s, rt_mk("else", 4))) || rt_strEq(v_s, rt_mk("match", 5))) || rt_strEq(v_s, rt_mk("with", 4))); }
V f_isBuiltin(V v_s) { return ((((((rt_strEq(v_s, rt_mk("natEq", 5)) || rt_strEq(v_s, rt_mk("strEq", 5))) || rt_strEq(v_s, rt_mk("strLen", 6))) || rt_strEq(v_s, rt_mk("strByte", 7))) || rt_strEq(v_s, rt_mk("strSub", 6))) || rt_strEq(v_s, rt_mk("natToStr", 8))) || rt_strEq(v_s, rt_mk("byteStr", 7))); }
V f_tokOf(V v_ts) { return ({ Node *_s0 = (Node*)(v_ts); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = c_Tok_eof(); break; } case 1: { V v_t = ((Node*)_s0)->f[0]; _r0 = v_t; break; } } _r0; }); }
V f_restOf(V v_ts) { return ({ Node *_s0 = (Node*)(v_ts); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = c_TL_nil(); break; } case 1: { V v_r = ((Node*)_s0)->f[1]; _r0 = v_r; break; } } _r0; }); }
V f_idText(V v_t) { return ({ Node *_s0 = (Node*)(v_t); V _r0 = 0; switch (_s0->tag) { case 0: { V v_s = ((Node*)_s0)->f[0]; _r0 = v_s; break; } default: { _r0 = rt_mk("", 0); break; } } _r0; }); }
V f_symText(V v_t) { return ({ Node *_s0 = (Node*)(v_t); V _r0 = 0; switch (_s0->tag) { case 3: { V v_s = ((Node*)_s0)->f[0]; _r0 = v_s; break; } default: { _r0 = rt_mk("", 0); break; } } _r0; }); }
V f_isIdTok(V v_t) { return ({ Node *_s0 = (Node*)(v_t); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)1); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_isKw(V v_t, V v_s) { return ({ Node *_s0 = (Node*)(v_t); V _r0 = 0; switch (_s0->tag) { case 0: { V v_x = ((Node*)_s0)->f[0]; _r0 = rt_strEq(v_x, v_s); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_isSym(V v_t, V v_s) { return ({ Node *_s0 = (Node*)(v_t); V _r0 = 0; switch (_s0->tag) { case 3: { V v_x = ((Node*)_s0)->f[0]; _r0 = rt_strEq(v_x, v_s); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_isEof(V v_t) { return ({ Node *_s0 = (Node*)(v_t); V _r0 = 0; switch (_s0->tag) { case 4: { _r0 = ((V)1); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_isTopKw(V v_t) { return ((((((f_isEof(v_t) || f_isKw(v_t, rt_mk("def", 3))) || f_isKw(v_t, rt_mk("partial", 7))) || f_isKw(v_t, rt_mk("inductive", 9))) || f_isKw(v_t, rt_mk("structure", 9))) || f_isKw(v_t, rt_mk("mutual", 6))) || f_isKw(v_t, rt_mk("end", 3))); }
V f_eofTL(void) { return c_TL_cons(c_Tok_eof(), c_TL_nil()); }
V f_binPrec(V v_op) { return ((rt_strEq(v_op, rt_mk("||", 2))) ? (((V)1)) : (((rt_strEq(v_op, rt_mk("&&", 2))) ? (((V)2)) : ((((rt_strEq(v_op, rt_mk("<", 1)) || rt_strEq(v_op, rt_mk(">", 1)))) ? (((V)3)) : (((rt_strEq(v_op, rt_mk("++", 2))) ? (((V)4)) : ((((rt_strEq(v_op, rt_mk("+", 1)) || rt_strEq(v_op, rt_mk("-", 1)))) ? (((V)5)) : (((((rt_strEq(v_op, rt_mk("*", 1)) || rt_strEq(v_op, rt_mk("/", 1))) || rt_strEq(v_op, rt_mk("%", 1)))) ? (((V)6)) : (((V)0))))))))))))); }
V f_startsAtom(V v_t) { return ({ Node *_s0 = (Node*)(v_t); V _r0 = 0; switch (_s0->tag) { case 1: { _r0 = ((V)1); break; } case 2: { _r0 = ((V)1); break; } case 0: { V v_s = ((Node*)_s0)->f[0]; _r0 = (!f_isReserved(v_s)); break; } case 3: { V v_s = ((Node*)_s0)->f[0]; _r0 = (rt_strEq(v_s, rt_mk("(", 1)) || rt_strEq(v_s, rt_mk("!", 1))); break; } case 4: { _r0 = ((V)0); break; } } _r0; }); }
V f_isHeadId(V v_s) { return (((!f_isReserved(v_s)) && (!rt_strEq(v_s, rt_mk("true", 4)))) && (!rt_strEq(v_s, rt_mk("false", 5)))); }
V f_elNil(V v_xs) { return ({ Node *_s0 = (Node*)(v_xs); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)1); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_slIsNil(V v_l) { return ({ Node *_s0 = (Node*)(v_l); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)1); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_slLen(V v_l) { return ({ Node *_s0 = (Node*)(v_l); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)0); break; } case 1: { V v_r = ((Node*)_s0)->f[1]; _r0 = (((V)1) + f_slLen(v_r)); break; } } _r0; }); }
V f_consSR(V v_x, V v_r) { return ({ Node *_s0 = (Node*)(v_r); V _r0 = 0; switch (_s0->tag) { case 0: { V v_sl = ((Node*)_s0)->f[0]; V v_rv = ((Node*)_s0)->f[1]; _r0 = c_SR_mk(c_SL_cons(v_x, v_sl), v_rv); break; } } _r0; }); }
V f_consAR(V v_e, V v_ar) { return ({ Node *_s0 = (Node*)(v_ar); V _r0 = 0; switch (_s0->tag) { case 0: { V v_xs = ((Node*)_s0)->f[0]; V v_rx = ((Node*)_s0)->f[1]; _r0 = c_AR_mk(c_EL_cons(v_e, v_xs), v_rx); break; } } _r0; }); }
V f_skipN(V v_ts, V v_k) { return ((rt_natEq(v_k, ((V)0))) ? (v_ts) : (f_skipN(f_restOf(v_ts), rt_nsub(v_k, ((V)1))))); }
V f_skipToTop(V v_ts) { return ((f_isTopKw(f_tokOf(v_ts))) ? (v_ts) : (f_skipToTop(f_restOf(v_ts)))); }
V f_scanIdent(V v_src, V v_pos) { return ((f_isIdChar(rt_strByte(v_src, v_pos))) ? (f_scanIdent(v_src, (v_pos + ((V)1)))) : ((((rt_natEq(rt_strByte(v_src, v_pos), ((V)46)) && f_isIdStart(rt_strByte(v_src, (v_pos + ((V)1)))))) ? (f_scanIdent(v_src, (v_pos + ((V)1)))) : (v_pos)))); }
V f_scanDigits(V v_src, V v_pos) { return ((f_isDigit(rt_strByte(v_src, v_pos))) ? (f_scanDigits(v_src, (v_pos + ((V)1)))) : (v_pos)); }
V f_numVal(V v_src, V v_pos, V v_stop, V v_acc) { return (((v_pos < v_stop)) ? (f_numVal(v_src, (v_pos + ((V)1)), v_stop, ((v_acc * ((V)10)) + rt_nsub(rt_strByte(v_src, v_pos), ((V)48))))) : (v_acc)); }
V f_skipLine(V v_src, V v_pos) { return (((v_pos < rt_strLen(v_src))) ? (((rt_natEq(rt_strByte(v_src, v_pos), ((V)10))) ? (v_pos) : (f_skipLine(v_src, (v_pos + ((V)1)))))) : (v_pos)); }
V f_unesc(V v_b) { return ((rt_natEq(v_b, ((V)110))) ? (rt_mk("\012", 1)) : (((rt_natEq(v_b, ((V)116))) ? (rt_mk("\011", 1)) : (rt_byteStr(v_b))))); }
V f_strBody(V v_src, V v_pos, V v_acc) { return ((rt_natEq(rt_strByte(v_src, v_pos), ((V)34))) ? (c_SP_mk(v_acc, (v_pos + ((V)1)))) : ((((!(v_pos < rt_strLen(v_src)))) ? (c_SP_mk(v_acc, v_pos)) : (((rt_natEq(rt_strByte(v_src, v_pos), ((V)92))) ? (f_strBody(v_src, (v_pos + ((V)2)), rt_strCat(v_acc, f_unesc(rt_strByte(v_src, (v_pos + ((V)1))))))) : (f_strBody(v_src, (v_pos + ((V)1)), rt_strCat(v_acc, rt_byteStr(rt_strByte(v_src, v_pos)))))))))); }
V f_isTwoAt(V v_src, V v_pos) { return ((rt_strByte(v_src, (v_pos + ((V)1))) < ((V)128)) && f_isTwoSym(rt_strSub(v_src, v_pos, (v_pos + ((V)2))))); }
V f_revTL(V v_l, V v_acc) { return ({ Node *_s0 = (Node*)(v_l); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = v_acc; break; } case 1: { V v_t = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = f_revTL(v_r, c_TL_cons(v_t, v_acc)); break; } } _r0; }); }
V f_symTok(V v_src, V v_pos) { return ((f_isTwoAt(v_src, v_pos)) ? (c_TP_mk(c_Tok_sym(rt_strSub(v_src, v_pos, (v_pos + ((V)2)))), (v_pos + ((V)2)))) : (c_TP_mk(c_Tok_sym(rt_strSub(v_src, v_pos, (v_pos + ((V)1)))), (v_pos + ((V)1))))); }
V f_lexAt(V v_src, V v_pos, V v_acc) { return (((!(v_pos < rt_strLen(v_src)))) ? (f_revTL(c_TL_cons(c_Tok_eof(), v_acc), c_TL_nil())) : ((((!(rt_strByte(v_src, v_pos) < ((V)128)))) ? (f_lexAt(v_src, (v_pos + ((V)1)), c_TL_cons(c_Tok_sym(rt_mk("?", 1)), v_acc))) : (((f_isSpace(rt_strByte(v_src, v_pos))) ? (f_lexAt(v_src, (v_pos + ((V)1)), v_acc)) : ((((rt_natEq(rt_strByte(v_src, v_pos), ((V)45)) && rt_natEq(rt_strByte(v_src, (v_pos + ((V)1))), ((V)45)))) ? (f_lexAt(v_src, f_skipLine(v_src, v_pos), v_acc)) : (((f_isIdStart(rt_strByte(v_src, v_pos))) ? (f_lexAt(v_src, f_scanIdent(v_src, v_pos), c_TL_cons(c_Tok_id(rt_strSub(v_src, v_pos, f_scanIdent(v_src, v_pos))), v_acc))) : (((f_isDigit(rt_strByte(v_src, v_pos))) ? (f_lexAt(v_src, f_scanDigits(v_src, v_pos), c_TL_cons(c_Tok_num(f_numVal(v_src, v_pos, f_scanDigits(v_src, v_pos), ((V)0))), v_acc))) : (((rt_natEq(rt_strByte(v_src, v_pos), ((V)34))) ? (({ Node *_s0 = (Node*)(f_strBody(v_src, (v_pos + ((V)1)), rt_mk("", 0))); V _r0 = 0; switch (_s0->tag) { case 0: { V v_s = ((Node*)_s0)->f[0]; V v_p = ((Node*)_s0)->f[1]; _r0 = f_lexAt(v_src, v_p, c_TL_cons(c_Tok_str(v_s), v_acc)); break; } } _r0; })) : (({ Node *_s0 = (Node*)(f_symTok(v_src, v_pos)); V _r0 = 0; switch (_s0->tag) { case 0: { V v_tk = ((Node*)_s0)->f[0]; V v_np = ((Node*)_s0)->f[1]; _r0 = f_lexAt(v_src, v_np, c_TL_cons(v_tk, v_acc)); break; } } _r0; }))))))))))))))); }
V f_lexFrom(V v_src, V v_pos) { return f_lexAt(v_src, v_pos, c_TL_nil()); }
V f_parsePatVars(V v_ts) { return ((f_isIdTok(f_tokOf(v_ts))) ? (f_consSR(f_idText(f_tokOf(v_ts)), f_parsePatVars(f_restOf(v_ts)))) : (c_SR_mk(c_SL_nil(), v_ts))); }
V f_parsePatAt(V v_c, V v_ts) { return ({ Node *_s0 = (Node*)(f_parsePatVars(v_ts)); V _r0 = 0; switch (_s0->tag) { case 0: { V v_sl = ((Node*)_s0)->f[0]; V v_rv = ((Node*)_s0)->f[1]; _r0 = c_PT_mk(v_c, v_sl, v_rv); break; } } _r0; }); }
V f_parsePat(V v_ts) { return f_parsePatAt(f_idText(f_tokOf(v_ts)), f_restOf(v_ts)); }
V f_consArg(V v_e, V v_ar) { return f_consAR(v_e, v_ar); }
V f_parseExpr(V v_ts) { return ((f_isKw(f_tokOf(v_ts), rt_mk("if", 2))) ? (f_parseIf(f_restOf(v_ts))) : (((f_isKw(f_tokOf(v_ts), rt_mk("match", 5))) ? (f_parseMatch(f_restOf(v_ts))) : (f_parseExprAtom(f_parseAtom(v_ts)))))); }
V f_parseExprAtom(V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_e = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = f_parseBin(((V)1), v_e, v_r); break; } } _r0; }); }
V f_parseAtom(V v_ts) { return ({ Node *_s0 = (Node*)(f_tokOf(v_ts)); V _r0 = 0; switch (_s0->tag) { case 0: { V v_s = ((Node*)_s0)->f[0]; _r0 = ((f_isHeadId(v_s)) ? (f_parseCall(v_s, f_restOf(v_ts))) : (f_parseSimple(v_ts))); break; } default: { _r0 = f_parseSimple(v_ts); break; } } _r0; }); }
V f_parseCall(V v_s, V v_ts) { return f_parseCallDone(v_s, f_parseArgs(v_ts)); }
V f_parseCallDone(V v_s, V v_ar) { return ({ Node *_s0 = (Node*)(v_ar); V _r0 = 0; switch (_s0->tag) { case 0: { V v_xs = ((Node*)_s0)->f[0]; V v_rx = ((Node*)_s0)->f[1]; _r0 = ((f_elNil(v_xs)) ? (c_PE_mk(c_Expr_var(v_s), v_rx)) : (c_PE_mk(c_Expr_call(v_s, v_xs), v_rx))); break; } } _r0; }); }
V f_parseArgs(V v_ts) { return ((f_startsAtom(f_tokOf(v_ts))) ? (f_parseArgsOne(f_parseSimple(v_ts))) : (c_AR_mk(c_EL_nil(), v_ts))); }
V f_parseArgsOne(V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_e = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = f_consArg(v_e, f_parseArgs(v_r)); break; } } _r0; }); }
V f_parseSimple(V v_ts) { return ({ Node *_s0 = (Node*)(f_tokOf(v_ts)); V _r0 = 0; switch (_s0->tag) { case 1: { V v_n = ((Node*)_s0)->f[0]; _r0 = c_PE_mk(c_Expr_nat(v_n), f_restOf(v_ts)); break; } case 2: { V v_s = ((Node*)_s0)->f[0]; _r0 = c_PE_mk(c_Expr_str(v_s), f_restOf(v_ts)); break; } case 0: { V v_s = ((Node*)_s0)->f[0]; _r0 = ((rt_strEq(v_s, rt_mk("true", 4))) ? (c_PE_mk(c_Expr_nat(((V)1)), f_restOf(v_ts))) : (((rt_strEq(v_s, rt_mk("false", 5))) ? (c_PE_mk(c_Expr_nat(((V)0)), f_restOf(v_ts))) : (((f_isReserved(v_s)) ? (c_PE_mk(c_Expr_nat(((V)0)), c_TL_nil())) : (c_PE_mk(c_Expr_var(v_s), f_restOf(v_ts)))))))); break; } case 3: { V v_s = ((Node*)_s0)->f[0]; _r0 = ((rt_strEq(v_s, rt_mk("(", 1))) ? (f_parseParen(f_restOf(v_ts))) : (((rt_strEq(v_s, rt_mk("!", 1))) ? (f_parseBang(f_restOf(v_ts))) : (c_PE_mk(c_Expr_nat(((V)0)), c_TL_nil()))))); break; } default: { _r0 = c_PE_mk(c_Expr_nat(((V)0)), c_TL_nil()); break; } } _r0; }); }
V f_parseParen(V v_ts) { return f_parseParenEnd(f_parseExpr(v_ts)); }
V f_parseParenEnd(V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_e = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = ((f_isSym(f_tokOf(v_r), rt_mk(")", 1))) ? (c_PE_mk(v_e, f_restOf(v_r))) : (c_PE_mk(v_e, c_TL_nil()))); break; } } _r0; }); }
V f_parseBang(V v_ts) { return ({ Node *_s0 = (Node*)(f_parseSimple(v_ts)); V _r0 = 0; switch (_s0->tag) { case 0: { V v_e = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = c_PE_mk(c_Expr_bnot(v_e), v_r); break; } } _r0; }); }
V f_parseBin(V v_minp, V v_lhs, V v_ts) { return ((((v_minp < (f_binPrec(f_symText(f_tokOf(v_ts))) + ((V)1))) && (((V)0) < f_binPrec(f_symText(f_tokOf(v_ts)))))) ? (f_parseBinStep(f_symText(f_tokOf(v_ts)), v_minp, v_lhs, f_restOf(v_ts))) : (c_PE_mk(v_lhs, v_ts))); }
V f_parseBinStep(V v_op, V v_minp, V v_lhs, V v_ts) { return f_parseBinR(v_op, v_minp, v_lhs, f_parseAtom(v_ts)); }
V f_parseBinR(V v_op, V v_minp, V v_lhs, V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_rhs1 = ((Node*)_s0)->f[0]; V v_r1 = ((Node*)_s0)->f[1]; _r0 = f_parseBinFin(v_op, v_minp, v_lhs, f_parseBin((f_binPrec(v_op) + ((V)1)), v_rhs1, v_r1)); break; } } _r0; }); }
V f_parseBinFin(V v_op, V v_minp, V v_lhs, V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_rhs = ((Node*)_s0)->f[0]; V v_r2 = ((Node*)_s0)->f[1]; _r0 = f_parseBin(v_minp, c_Expr_bin(v_op, v_lhs, v_rhs), v_r2); break; } } _r0; }); }
V f_parseIf(V v_ts) { return f_parseIfCond(f_parseExpr(v_ts)); }
V f_parseIfCond(V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_c = ((Node*)_s0)->f[0]; V v_r1 = ((Node*)_s0)->f[1]; _r0 = ((f_isKw(f_tokOf(v_r1), rt_mk("then", 4))) ? (f_parseIfThen(v_c, f_parseExpr(f_restOf(v_r1)))) : (c_PE_mk(v_c, c_TL_nil()))); break; } } _r0; }); }
V f_parseIfThen(V v_c, V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_t = ((Node*)_s0)->f[0]; V v_r2 = ((Node*)_s0)->f[1]; _r0 = ((f_isKw(f_tokOf(v_r2), rt_mk("else", 4))) ? (f_parseIfElse(v_c, v_t, f_parseExpr(f_restOf(v_r2)))) : (c_PE_mk(v_c, c_TL_nil()))); break; } } _r0; }); }
V f_parseIfElse(V v_c, V v_t, V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_e = ((Node*)_s0)->f[0]; V v_r3 = ((Node*)_s0)->f[1]; _r0 = c_PE_mk(c_Expr_ifE(v_c, v_t, v_e), v_r3); break; } } _r0; }); }
V f_parseMatch(V v_ts) { return f_parseMatchWith(f_parseExpr(v_ts)); }
V f_parseMatchWith(V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_s = ((Node*)_s0)->f[0]; V v_r1 = ((Node*)_s0)->f[1]; _r0 = ((f_isKw(f_tokOf(v_r1), rt_mk("with", 4))) ? (f_parseMatchArms(v_s, f_parseArms(f_restOf(v_r1)))) : (c_PE_mk(v_s, c_TL_nil()))); break; } } _r0; }); }
V f_parseMatchArms(V v_s, V v_aa) { return ({ Node *_s0 = (Node*)(v_aa); V _r0 = 0; switch (_s0->tag) { case 0: { V v_arms = ((Node*)_s0)->f[0]; V v_r2 = ((Node*)_s0)->f[1]; _r0 = c_PE_mk(c_Expr_mat(v_s, v_arms), v_r2); break; } } _r0; }); }
V f_parseArms(V v_ts) { return ((f_isSym(f_tokOf(v_ts), rt_mk("|", 1))) ? (f_parseArm(f_restOf(v_ts))) : (c_AA_mk(c_AL_nil(), v_ts))); }
V f_parseArm(V v_ts) { return f_parseArmPat(f_parsePat(v_ts)); }
V f_parseArmPat(V v_pt) { return ({ Node *_s0 = (Node*)(v_pt); V _r0 = 0; switch (_s0->tag) { case 0: { V v_c = ((Node*)_s0)->f[0]; V v_vs = ((Node*)_s0)->f[1]; V v_r1 = ((Node*)_s0)->f[2]; _r0 = ((f_isSym(f_tokOf(v_r1), rt_mk("=>", 2))) ? (f_parseArmBody(v_c, v_vs, f_parseExpr(f_restOf(v_r1)))) : (c_AA_mk(c_AL_nil(), c_TL_nil()))); break; } } _r0; }); }
V f_parseArmBody(V v_c, V v_vs, V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_body = ((Node*)_s0)->f[0]; V v_r2 = ((Node*)_s0)->f[1]; _r0 = f_parseArmRest(v_c, v_vs, v_body, f_parseArms(v_r2)); break; } } _r0; }); }
V f_parseArmRest(V v_c, V v_vs, V v_body, V v_aa) { return ({ Node *_s0 = (Node*)(v_aa); V _r0 = 0; switch (_s0->tag) { case 0: { V v_rest = ((Node*)_s0)->f[0]; V v_r3 = ((Node*)_s0)->f[1]; _r0 = c_AA_mk(c_AL_cons(v_c, v_vs, v_body, v_rest), v_r3); break; } } _r0; }); }
V f_skipGroups(V v_ts, V v_n) { return ((f_isSym(f_tokOf(v_ts), rt_mk("(", 1))) ? (f_skipGroups(f_skipN(v_ts, ((V)5)), (v_n + ((V)1)))) : (c_CR_mk(v_n, v_ts))); }
V f_consCL(V v_cname, V v_n, V v_c) { return ({ Node *_s0 = (Node*)(v_c); V _r0 = 0; switch (_s0->tag) { case 0: { V v_cl = ((Node*)_s0)->f[0]; V v_clr = ((Node*)_s0)->f[1]; _r0 = c_CLR_mk(c_CL_cons(v_cname, v_n, v_cl), v_clr); break; } } _r0; }); }
V f_parseCtors(V v_ts) { return ((f_isSym(f_tokOf(v_ts), rt_mk("|", 1))) ? (f_parseCtorGroups(f_idText(f_tokOf(f_restOf(v_ts))), f_skipGroups(f_skipN(v_ts, ((V)2)), ((V)0)))) : (c_CLR_mk(c_CL_nil(), v_ts))); }
V f_parseCtorGroups(V v_cname, V v_g) { return ({ Node *_s0 = (Node*)(v_g); V _r0 = 0; switch (_s0->tag) { case 0: { V v_n = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = f_consCL(v_cname, v_n, f_parseCtors(v_r)); break; } } _r0; }); }
V f_parseFieldNames(V v_ts) { return (((f_isIdTok(f_tokOf(v_ts)) && f_isSym(f_tokOf(f_restOf(v_ts)), rt_mk(":", 1)))) ? (f_consSR(f_idText(f_tokOf(v_ts)), f_parseFieldNames(f_skipN(v_ts, ((V)3))))) : (c_SR_mk(c_SL_nil(), v_ts))); }
V f_parseParams(V v_ts) { return ((f_isSym(f_tokOf(v_ts), rt_mk("(", 1))) ? (f_consSR(f_idText(f_tokOf(f_restOf(v_ts))), f_parseParams(f_skipN(v_ts, ((V)5))))) : (c_SR_mk(c_SL_nil(), v_ts))); }
V f_parseInductiveDR(V v_name, V v_c) { return ({ Node *_s0 = (Node*)(v_c); V _r0 = 0; switch (_s0->tag) { case 0: { V v_cl = ((Node*)_s0)->f[0]; V v_clr = ((Node*)_s0)->f[1]; _r0 = c_DR_mk(c_Decl_inductiveD(v_name, v_cl), f_skipToTop(v_clr)); break; } } _r0; }); }
V f_parseStructDR(V v_name, V v_f) { return ({ Node *_s0 = (Node*)(v_f); V _r0 = 0; switch (_s0->tag) { case 0: { V v_sl = ((Node*)_s0)->f[0]; V v_rv = ((Node*)_s0)->f[1]; _r0 = c_DR_mk(c_Decl_structD(v_name, v_sl), f_skipToTop(v_rv)); break; } } _r0; }); }
V f_parseDefFin(V v_name, V v_ps, V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_e = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = c_DR_mk(c_Decl_funcD(v_name, v_ps, v_e), v_r); break; } } _r0; }); }
V f_parseDefBody(V v_name, V v_ps, V v_ts) { return f_parseDefFin(v_name, v_ps, f_parseExpr(v_ts)); }
V f_parseDefType(V v_name, V v_ps, V v_ts) { return (((f_isSym(f_tokOf(v_ts), rt_mk(":", 1)) && f_isSym(f_tokOf(f_restOf(f_restOf(v_ts))), rt_mk(":=", 2)))) ? (f_parseDefBody(v_name, v_ps, f_restOf(f_restOf(f_restOf(v_ts))))) : (c_DR_mk(c_Decl_errD(), c_TL_nil()))); }
V f_parseDefParams(V v_name, V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_ps = ((Node*)_s0)->f[0]; V v_rv = ((Node*)_s0)->f[1]; _r0 = f_parseDefType(v_name, v_ps, v_rv); break; } } _r0; }); }
V f_parseInductive(V v_ts) { return ((f_isKw(f_tokOf(f_restOf(v_ts)), rt_mk("where", 5))) ? (f_parseInductiveDR(f_idText(f_tokOf(v_ts)), f_parseCtors(f_skipN(v_ts, ((V)2))))) : (c_DR_mk(c_Decl_errD(), c_TL_nil()))); }
V f_parseStructure(V v_ts) { return ((f_isKw(f_tokOf(f_restOf(v_ts)), rt_mk("where", 5))) ? (f_parseStructDR(f_idText(f_tokOf(v_ts)), f_parseFieldNames(f_skipN(v_ts, ((V)2))))) : (c_DR_mk(c_Decl_errD(), c_TL_nil()))); }
V f_parseDef(V v_ts) { return (((rt_strEq(f_idText(f_tokOf(v_ts)), rt_mk("main", 4)) && f_isSym(f_tokOf(f_restOf(v_ts)), rt_mk("(", 1)))) ? (c_DR_mk(c_Decl_stopD(), f_eofTL())) : (((f_isBuiltin(f_idText(f_tokOf(v_ts)))) ? (c_DR_mk(c_Decl_skipD(), f_skipToTop(f_restOf(v_ts)))) : (f_parseDefParams(f_idText(f_tokOf(v_ts)), f_parseParams(f_restOf(v_ts))))))); }
V f_parseDecl(V v_ts) { return ((f_isKw(f_tokOf(v_ts), rt_mk("inductive", 9))) ? (f_parseInductive(f_restOf(v_ts))) : (((f_isKw(f_tokOf(v_ts), rt_mk("structure", 9))) ? (f_parseStructure(f_restOf(v_ts))) : (((f_isKw(f_tokOf(v_ts), rt_mk("partial", 7))) ? (f_parseDef(f_restOf(f_restOf(v_ts)))) : (((f_isKw(f_tokOf(v_ts), rt_mk("def", 3))) ? (f_parseDef(f_restOf(v_ts))) : ((((f_isKw(f_tokOf(v_ts), rt_mk("mutual", 6)) || f_isKw(f_tokOf(v_ts), rt_mk("end", 3)))) ? (c_DR_mk(c_Decl_skipD(), f_restOf(v_ts))) : (c_DR_mk(c_Decl_errD(), c_TL_nil()))))))))))); }
V f_parseProgram(V v_ts) { return ({ Node *_s0 = (Node*)(v_ts); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = c_DL_cons(c_Decl_errD(), c_DL_nil()); break; } case 1: { V v_t = ((Node*)_s0)->f[0]; _r0 = ((f_isEof(v_t)) ? (c_DL_nil()) : (f_parseProgramDR(f_parseDecl(v_ts)))); break; } } _r0; }); }
V f_parseProgramDR(V v_p) { return ({ Node *_s0 = (Node*)(v_p); V _r0 = 0; switch (_s0->tag) { case 0: { V v_d = ((Node*)_s0)->f[0]; V v_r = ((Node*)_s0)->f[1]; _r0 = c_DL_cons(v_d, f_parseProgram(v_r)); break; } } _r0; }); }
V f_clTag(V v_tn, V v_cl, V v_name, V v_i) { return ({ Node *_s0 = (Node*)(v_cl); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)0); break; } case 1: { V v_cn = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[2]; _r0 = ((rt_strEq(rt_strCat(rt_strCat(v_tn, rt_mk(".", 1)), v_cn), v_name)) ? ((v_i + ((V)1))) : (f_clTag(v_tn, v_rest, v_name, (v_i + ((V)1))))); break; } } _r0; }); }
V f_declCtorTag(V v_d, V v_name) { return ({ Node *_s0 = (Node*)(v_d); V _r0 = 0; switch (_s0->tag) { case 0: { V v_tn = ((Node*)_s0)->f[0]; V v_cl = ((Node*)_s0)->f[1]; _r0 = f_clTag(v_tn, v_cl, v_name, ((V)0)); break; } case 1: { V v_sn = ((Node*)_s0)->f[0]; _r0 = ((rt_strEq(v_name, rt_strCat(v_sn, rt_mk(".mk", 3)))) ? (((V)1)) : (((V)0))); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_ctorTag(V v_ds, V v_name) { return ({ Node *_s0 = (Node*)(v_ds); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)0); break; } case 1: { V v_d = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = ((rt_natEq(f_declCtorTag(v_d, v_name), ((V)0))) ? (f_ctorTag(v_rest, v_name)) : (f_declCtorTag(v_d, v_name))); break; } } _r0; }); }
V f_declFnArity(V v_d, V v_name) { return ({ Node *_s0 = (Node*)(v_d); V _r0 = 0; switch (_s0->tag) { case 2: { V v_n = ((Node*)_s0)->f[0]; V v_ps = ((Node*)_s0)->f[1]; _r0 = ((rt_strEq(v_n, v_name)) ? ((f_slLen(v_ps) + ((V)1))) : (((V)0))); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_fnArity(V v_ds, V v_name) { return ({ Node *_s0 = (Node*)(v_ds); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)0); break; } case 1: { V v_d = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = ((rt_natEq(f_declFnArity(v_d, v_name), ((V)0))) ? (f_fnArity(v_rest, v_name)) : (f_declFnArity(v_d, v_name))); break; } } _r0; }); }
V f_slIndex(V v_l, V v_f, V v_i) { return ({ Node *_s0 = (Node*)(v_l); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)0); break; } case 1: { V v_h = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = ((rt_strEq(v_h, v_f)) ? ((v_i + ((V)1))) : (f_slIndex(v_rest, v_f, (v_i + ((V)1))))); break; } } _r0; }); }
V f_declFieldIdx(V v_d, V v_f) { return ({ Node *_s0 = (Node*)(v_d); V _r0 = 0; switch (_s0->tag) { case 1: { V v_sl = ((Node*)_s0)->f[1]; _r0 = f_slIndex(v_sl, v_f, ((V)0)); break; } default: { _r0 = ((V)0); break; } } _r0; }); }
V f_fieldIdx(V v_ds, V v_f) { return ({ Node *_s0 = (Node*)(v_ds); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = ((V)0); break; } case 1: { V v_d = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = ((rt_natEq(f_declFieldIdx(v_d, v_f), ((V)0))) ? (f_fieldIdx(v_rest, v_f)) : (f_declFieldIdx(v_d, v_f))); break; } } _r0; }); }
V f_splitDot(V v_s, V v_i, V v_st) { return (((v_i < rt_strLen(v_s))) ? (((rt_natEq(rt_strByte(v_s, v_i), ((V)46))) ? (c_SL_cons(rt_strSub(v_s, v_st, v_i), f_splitDot(v_s, (v_i + ((V)1)), (v_i + ((V)1))))) : (f_splitDot(v_s, (v_i + ((V)1)), v_st)))) : (c_SL_cons(rt_strSub(v_s, v_st, v_i), c_SL_nil()))); }
V f_slMulti(V v_l) { return ({ Node *_s0 = (Node*)(v_l); V _r0 = 0; switch (_s0->tag) { case 1: { V v_r = ((Node*)_s0)->f[1]; _r0 = (!f_slIsNil(v_r)); break; } case 0: { _r0 = ((V)0); break; } } _r0; }); }
V f_hasDot(V v_s) { return f_slMulti(f_splitDot(v_s, ((V)0), ((V)0))); }
V f_isUpperStart(V v_s) { return f_isUpper(rt_strByte(v_s, ((V)0))); }
V f_mangle(V v_s) { return (((rt_strLen(v_s) < ((V)1))) ? (rt_mk("", 0)) : (rt_strCat(((rt_natEq(rt_strByte(v_s, ((V)0)), ((V)46))) ? (rt_mk("_", 1)) : (rt_strSub(v_s, ((V)0), ((V)1)))), f_mangle(rt_strSub(v_s, ((V)1), rt_strLen(v_s)))))); }
V f_projChain(V v_ds, V v_cur, V v_fs) { return ({ Node *_s0 = (Node*)(v_fs); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = v_cur; break; } case 1: { V v_f = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = ((rt_natEq(f_fieldIdx(v_ds, v_f), ((V)0))) ? (rt_strCat(rt_mk("__undefined_field_", 18), f_mangle(v_f))) : (f_projChain(v_ds, rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("(((Node*)(", 10), v_cur), rt_mk("))->f[", 6)), rt_natToStr(rt_nsub(f_fieldIdx(v_ds, v_f), ((V)1)))), rt_mk("])", 2)), v_rest))); break; } } _r0; }); }
V f_genProj(V v_ds, V v_x) { return ({ Node *_s0 = (Node*)(f_splitDot(v_x, ((V)0), ((V)0))); V _r0 = 0; switch (_s0->tag) { case 1: { V v_h = ((Node*)_s0)->f[0]; V v_t = ((Node*)_s0)->f[1]; _r0 = f_projChain(v_ds, rt_strCat(rt_mk("v_", 2), v_h), v_t); break; } case 0: { _r0 = rt_strCat(rt_mk("v_", 2), v_x); break; } } _r0; }); }
V f_octal(V v_b) { return rt_strCat(rt_strCat(rt_strCat(rt_mk("\\", 1), rt_natToStr(rt_ndiv(v_b, ((V)64)))), rt_natToStr(rt_nmod(rt_ndiv(v_b, ((V)8)), ((V)8)))), rt_natToStr(rt_nmod(v_b, ((V)8)))); }
V f_byteEsc(V v_b) { return ((rt_natEq(v_b, ((V)34))) ? (rt_mk("\\\"", 2)) : (((rt_natEq(v_b, ((V)92))) ? (rt_mk("\\\\", 2)) : (((((v_b < ((V)32)) || (((V)127) < v_b))) ? (f_octal(v_b)) : (rt_byteStr(v_b))))))); }
V f_escBytes(V v_s, V v_i, V v_acc) { return (((v_i < rt_strLen(v_s))) ? (f_escBytes(v_s, (v_i + ((V)1)), rt_strCat(v_acc, f_byteEsc(rt_strByte(v_s, v_i))))) : (v_acc)); }
V f_cstr(V v_s) { return rt_strCat(rt_strCat(rt_mk("\"", 1), f_escBytes(v_s, ((V)0), rt_mk("", 0))), rt_mk("\"", 1)); }
V f_paramsRest(V v_ps) { return ({ Node *_s0 = (Node*)(v_ps); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_p = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(rt_strCat(rt_mk(", V v_", 6), v_p), f_paramsRest(v_rest)); break; } } _r0; }); }
V f_paramsDecl(V v_ps) { return ({ Node *_s0 = (Node*)(v_ps); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("void", 4); break; } case 1: { V v_p = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(rt_strCat(rt_mk("V v_", 4), v_p), f_paramsRest(v_rest)); break; } } _r0; }); }
V f_bindVars(V v_d, V v_vs, V v_i) { return ({ Node *_s0 = (Node*)(v_vs); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_v = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(((rt_strEq(v_v, rt_mk("_", 1))) ? (rt_mk("", 0)) : (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("V v_", 4), v_v), rt_mk(" = ((Node*)_s", 13)), rt_natToStr(v_d)), rt_mk(")->f[", 5)), rt_natToStr(v_i)), rt_mk("]; ", 3)))), f_bindVars(v_d, v_rest, (v_i + ((V)1)))); break; } } _r0; }); }
V f_caseTag(V v_ds, V v_cname) { return (((((V)0) < f_ctorTag(v_ds, v_cname))) ? (rt_natToStr(rt_nsub(f_ctorTag(v_ds, v_cname), ((V)1)))) : (rt_strCat(rt_mk("__undefined_", 12), f_mangle(v_cname)))); }
V f_genExpr(V v_ds, V v_d, V v_e) { return ({ Node *_s0 = (Node*)(v_e); V _r0 = 0; switch (_s0->tag) { case 0: { V v_n = ((Node*)_s0)->f[0]; _r0 = rt_strCat(rt_strCat(rt_mk("((V)", 4), rt_natToStr(v_n)), rt_mk(")", 1)); break; } case 1: { V v_s = ((Node*)_s0)->f[0]; _r0 = rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("rt_mk(", 6), f_cstr(v_s)), rt_mk(", ", 2)), rt_natToStr(rt_strLen(v_s))), rt_mk(")", 1)); break; } case 2: { V v_x = ((Node*)_s0)->f[0]; _r0 = f_genVar(v_ds, v_d, v_x); break; } case 3: { V v_f = ((Node*)_s0)->f[0]; V v_xs = ((Node*)_s0)->f[1]; _r0 = f_genCall(v_ds, v_d, v_f, v_xs); break; } case 4: { V v_op = ((Node*)_s0)->f[0]; V v_a = ((Node*)_s0)->f[1]; V v_b = ((Node*)_s0)->f[2]; _r0 = f_genBin(v_ds, v_d, v_op, v_a, v_b); break; } case 5: { V v_a = ((Node*)_s0)->f[0]; _r0 = rt_strCat(rt_strCat(rt_mk("(!", 2), f_genExpr(v_ds, v_d, v_a)), rt_mk(")", 1)); break; } case 6: { V v_c = ((Node*)_s0)->f[0]; V v_t = ((Node*)_s0)->f[1]; V v_f = ((Node*)_s0)->f[2]; _r0 = rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("((", 2), f_genExpr(v_ds, v_d, v_c)), rt_mk(") ? (", 5)), f_genExpr(v_ds, v_d, v_t)), rt_mk(") : (", 5)), f_genExpr(v_ds, v_d, v_f)), rt_mk("))", 2)); break; } case 7: { V v_s = ((Node*)_s0)->f[0]; V v_arms = ((Node*)_s0)->f[1]; _r0 = f_genMatch(v_ds, v_d, v_s, v_arms); break; } } _r0; }); }
V f_genVar(V v_ds, V v_d, V v_x) { return ((f_hasDot(v_x)) ? (((f_isUpperStart(v_x)) ? (f_genCall(v_ds, v_d, v_x, c_EL_nil())) : (f_genProj(v_ds, v_x)))) : (((f_isUpperStart(v_x)) ? (f_genCall(v_ds, v_d, v_x, c_EL_nil())) : (((rt_natEq(f_fnArity(v_ds, v_x), ((V)1))) ? (f_genCall(v_ds, v_d, v_x, c_EL_nil())) : (rt_strCat(rt_mk("v_", 2), v_x))))))); }
V f_genCall(V v_ds, V v_d, V v_f, V v_xs) { return ((f_isBuiltin(v_f)) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("rt_", 3), v_f), rt_mk("(", 1)), f_genArgs(v_ds, v_d, v_xs)), rt_mk(")", 1))) : ((((((V)0) < f_ctorTag(v_ds, v_f))) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("c_", 2), f_mangle(v_f)), rt_mk("(", 1)), f_genArgs(v_ds, v_d, v_xs)), rt_mk(")", 1))) : ((((((V)0) < f_fnArity(v_ds, v_f))) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("f_", 2), f_mangle(v_f)), rt_mk("(", 1)), f_genArgs(v_ds, v_d, v_xs)), rt_mk(")", 1))) : (rt_strCat(rt_mk("__undefined_", 12), f_mangle(v_f)))))))); }
V f_genArgs(V v_ds, V v_d, V v_xs) { return ({ Node *_s0 = (Node*)(v_xs); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_e = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(f_genExpr(v_ds, v_d, v_e), f_genArgsRest(v_ds, v_d, v_rest)); break; } } _r0; }); }
V f_genArgsRest(V v_ds, V v_d, V v_xs) { return ({ Node *_s0 = (Node*)(v_xs); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_e = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(rt_strCat(rt_mk(", ", 2), f_genExpr(v_ds, v_d, v_e)), f_genArgsRest(v_ds, v_d, v_rest)); break; } } _r0; }); }
V f_genBin(V v_ds, V v_d, V v_op, V v_a, V v_b) { return ((rt_strEq(v_op, rt_mk("-", 1))) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("rt_nsub(", 8), f_genExpr(v_ds, v_d, v_a)), rt_mk(", ", 2)), f_genExpr(v_ds, v_d, v_b)), rt_mk(")", 1))) : (((rt_strEq(v_op, rt_mk("/", 1))) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("rt_ndiv(", 8), f_genExpr(v_ds, v_d, v_a)), rt_mk(", ", 2)), f_genExpr(v_ds, v_d, v_b)), rt_mk(")", 1))) : (((rt_strEq(v_op, rt_mk("%", 1))) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("rt_nmod(", 8), f_genExpr(v_ds, v_d, v_a)), rt_mk(", ", 2)), f_genExpr(v_ds, v_d, v_b)), rt_mk(")", 1))) : (((rt_strEq(v_op, rt_mk("++", 2))) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("rt_strCat(", 10), f_genExpr(v_ds, v_d, v_a)), rt_mk(", ", 2)), f_genExpr(v_ds, v_d, v_b)), rt_mk(")", 1))) : (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("(", 1), f_genExpr(v_ds, v_d, v_a)), rt_mk(" ", 1)), v_op), rt_mk(" ", 1)), f_genExpr(v_ds, v_d, v_b)), rt_mk(")", 1)))))))))); }
V f_genMatch(V v_ds, V v_d, V v_s, V v_arms) { return rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("({ Node *_s", 11), rt_natToStr(v_d)), rt_mk(" = (Node*)(", 11)), f_genExpr(v_ds, (v_d + ((V)1)), v_s)), rt_mk("); V _r", 7)), rt_natToStr(v_d)), rt_mk(" = 0; switch (_s", 16)), rt_natToStr(v_d)), rt_mk("->tag) { ", 9)), f_genArms(v_ds, v_d, v_arms)), rt_mk("} _r", 4)), rt_natToStr(v_d)), rt_mk("; })", 4)); }
V f_genArms(V v_ds, V v_d, V v_arms) { return ({ Node *_s0 = (Node*)(v_arms); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_cn = ((Node*)_s0)->f[0]; V v_vs = ((Node*)_s0)->f[1]; V v_body = ((Node*)_s0)->f[2]; V v_rest = ((Node*)_s0)->f[3]; _r0 = rt_strCat(f_genArm(v_ds, v_d, v_cn, v_vs, v_body), f_genArms(v_ds, v_d, v_rest)); break; } } _r0; }); }
V f_genArm(V v_ds, V v_d, V v_cn, V v_vs, V v_body) { return ((rt_strEq(v_cn, rt_mk("_", 1))) ? (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("default: { _r", 13), rt_natToStr(v_d)), rt_mk(" = ", 3)), f_genExpr(v_ds, (v_d + ((V)1)), v_body)), rt_mk("; break; } ", 11))) : (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("case ", 5), f_caseTag(v_ds, v_cn)), rt_mk(": { ", 4)), f_bindVars(v_d, v_vs, ((V)0))), rt_mk("_r", 2)), rt_natToStr(v_d)), rt_mk(" = ", 3)), f_genExpr(v_ds, (v_d + ((V)1)), v_body)), rt_mk("; break; } ", 11)))); }
V f_argsDeclFrom(V v_n, V v_i) { return (((v_i < v_n)) ? (rt_strCat(rt_strCat(rt_strCat(((rt_natEq(v_i, ((V)0))) ? (rt_mk("", 0)) : (rt_mk(", ", 2))), rt_mk("V a", 3)), rt_natToStr(v_i)), f_argsDeclFrom(v_n, (v_i + ((V)1))))) : (rt_mk("", 0))); }
V f_ctorParams(V v_n) { return (((v_n < ((V)1))) ? (rt_mk("void", 4)) : (f_argsDeclFrom(v_n, ((V)0)))); }
V f_argVals(V v_n, V v_i) { return (((v_i < v_n)) ? (rt_strCat(rt_strCat(rt_strCat(((rt_natEq(v_i, ((V)0))) ? (rt_mk("", 0)) : (rt_mk(", ", 2))), rt_mk("a", 1)), rt_natToStr(v_i)), f_argVals(v_n, (v_i + ((V)1))))) : (rt_mk("", 0))); }
V f_ctorBody(V v_n, V v_tag) { return (((v_n < ((V)1))) ? (rt_strCat(rt_strCat(rt_mk("return rt_node(", 15), rt_natToStr(v_tag)), rt_mk(", 0, 0);", 8))) : (rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("V f[] = {", 9), f_argVals(v_n, ((V)0))), rt_mk("}; return rt_node(", 18)), rt_natToStr(v_tag)), rt_mk(", ", 2)), rt_natToStr(v_n)), rt_mk(", f);", 5)))); }
V f_genCtorFn(V v_cn, V v_n, V v_tag) { return rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("static V c_", 11), f_mangle(v_cn)), rt_mk("(", 1)), f_ctorParams(v_n)), rt_mk(") { ", 4)), f_ctorBody(v_n, v_tag)), rt_mk(" }\012", 3)); }
V f_genCtorList(V v_tn, V v_cl, V v_i) { return ({ Node *_s0 = (Node*)(v_cl); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_cn = ((Node*)_s0)->f[0]; V v_ar = ((Node*)_s0)->f[1]; V v_rest = ((Node*)_s0)->f[2]; _r0 = rt_strCat(f_genCtorFn(rt_strCat(rt_strCat(v_tn, rt_mk(".", 1)), v_cn), v_ar, v_i), f_genCtorList(v_tn, v_rest, (v_i + ((V)1)))); break; } } _r0; }); }
V f_genCtorD(V v_d) { return ({ Node *_s0 = (Node*)(v_d); V _r0 = 0; switch (_s0->tag) { case 0: { V v_tn = ((Node*)_s0)->f[0]; V v_cl = ((Node*)_s0)->f[1]; _r0 = f_genCtorList(v_tn, v_cl, ((V)0)); break; } case 1: { V v_sn = ((Node*)_s0)->f[0]; V v_sl = ((Node*)_s0)->f[1]; _r0 = f_genCtorFn(rt_strCat(v_sn, rt_mk(".mk", 3)), f_slLen(v_sl), ((V)0)); break; } default: { _r0 = rt_mk("", 0); break; } } _r0; }); }
V f_genCtorsAll(V v_ds) { return ({ Node *_s0 = (Node*)(v_ds); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_d = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(f_genCtorD(v_d), f_genCtorsAll(v_rest)); break; } } _r0; }); }
V f_genProtoD(V v_d) { return ({ Node *_s0 = (Node*)(v_d); V _r0 = 0; switch (_s0->tag) { case 2: { V v_n = ((Node*)_s0)->f[0]; V v_ps = ((Node*)_s0)->f[1]; _r0 = rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("V f_", 4), f_mangle(v_n)), rt_mk("(", 1)), f_paramsDecl(v_ps)), rt_mk(");\012", 3)); break; } default: { _r0 = rt_mk("", 0); break; } } _r0; }); }
V f_genProtosAll(V v_ds) { return ({ Node *_s0 = (Node*)(v_ds); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_d = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(f_genProtoD(v_d), f_genProtosAll(v_rest)); break; } } _r0; }); }
V f_genFnD(V v_ds, V v_d) { return ({ Node *_s0 = (Node*)(v_d); V _r0 = 0; switch (_s0->tag) { case 2: { V v_n = ((Node*)_s0)->f[0]; V v_ps = ((Node*)_s0)->f[1]; V v_body = ((Node*)_s0)->f[2]; _r0 = rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_strCat(rt_mk("V f_", 4), f_mangle(v_n)), rt_mk("(", 1)), f_paramsDecl(v_ps)), rt_mk(") { return ", 11)), f_genExpr(v_ds, ((V)0), v_body)), rt_mk("; }\012", 4)); break; } case 5: { _r0 = rt_mk("#error syntax error\012", 20); break; } default: { _r0 = rt_mk("", 0); break; } } _r0; }); }
V f_genFnsFrom(V v_ds, V v_cur) { return ({ Node *_s0 = (Node*)(v_cur); V _r0 = 0; switch (_s0->tag) { case 0: { _r0 = rt_mk("", 0); break; } case 1: { V v_d = ((Node*)_s0)->f[0]; V v_rest = ((Node*)_s0)->f[1]; _r0 = rt_strCat(f_genFnD(v_ds, v_d), f_genFnsFrom(v_ds, v_rest)); break; } } _r0; }); }
V f_genFnsAll(V v_ds) { return f_genFnsFrom(v_ds, v_ds); }
V f_genDriver(V v_ds) { return ((rt_natEq(f_fnArity(v_ds, rt_mk("main", 4)), ((V)1))) ? (rt_mk("int main(void) { printf(\"%lld\\n\", (long long)f_main()); return 0; }\012", 68)) : (((rt_natEq(f_fnArity(v_ds, rt_mk("compile", 7)), ((V)2))) ? (rt_mk("int main(int argc, char **argv) { rt_print(f_compile(rt_readfile(argv[argc - 1]))); return 0; }\012", 96)) : (rt_mk("", 0))))); }
V f_prelude(void) { return rt_mk("#include <stdio.h>\012#include <stdlib.h>\012#include <string.h>\012#include <stdint.h>\012typedef intptr_t V;\012typedef struct { long n; const char *p; } Str;\012typedef struct { long tag; V f[]; } Node;\012static Str *rt_s(V v) { return (Str *)v; }\012static V rt_mk(const char *p, long n) { Str *s = malloc(sizeof(Str)); char *q = malloc(n + 1); memcpy(q, p, n); q[n] = 0; s->n = n; s->p = q; return (V)s; }\012static V rt_node(long tag, long n, V *f) { Node *x = malloc(sizeof(Node) + n * sizeof(V)); long i; x->tag = tag; for (i = 0; i < n; i++) x->f[i] = f[i]; return (V)x; }\012static V rt_strLen(V s) { return rt_s(s)->n; }\012static V rt_strByte(V s, V i) { return i < rt_s(s)->n ? (unsigned char)rt_s(s)->p[i] : 0; }\012static V rt_strSub(V s, V i, V j) { long n = rt_s(s)->n; if (j > n) j = n; if (i >= j) return rt_mk(\"\", 0); return rt_mk(rt_s(s)->p + i, j - i); }\012static V rt_strCat(V a, V b) { long na = rt_s(a)->n, nb = rt_s(b)->n; char *q = malloc(na + nb + 1); Str *s = malloc(sizeof(Str)); memcpy(q, rt_s(a)->p, na); memcpy(q + na, rt_s(b)->p, nb); q[na + nb] = 0; s->n = na + nb; s->p = q; return (V)s; }\012static V rt_strEq(V a, V b) { return rt_s(a)->n == rt_s(b)->n && memcmp(rt_s(a)->p, rt_s(b)->p, rt_s(a)->n) == 0; }\012static V rt_natEq(V a, V b) { return a == b; }\012static V rt_natToStr(V n) { char buf[32]; snprintf(buf, sizeof buf, \"%lld\", (long long)n); return rt_mk(buf, strlen(buf)); }\012static V rt_byteStr(V b) { char c = (char)b; return rt_mk(&c, 1); }\012static V rt_nsub(V a, V b) { return a > b ? a - b : 0; }\012static V rt_ndiv(V a, V b) { return b == 0 ? 0 : a / b; }\012static V rt_nmod(V a, V b) { return b == 0 ? a : a % b; }\012static V rt_readfile(const char *path) { FILE *f = fopen(path, \"rb\"); long n; char *q; if (!f) { fprintf(stderr, \"cannot open %s\\n\", path); exit(1); } fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET); q = malloc(n + 1); fread(q, 1, n, f); fclose(f); return rt_mk(q, n); }\012static void rt_print(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stdout); }\012", 1973); }
V f_genProgram(V v_ds) { return rt_strCat(rt_strCat(rt_strCat(rt_strCat(f_prelude(), f_genCtorsAll(v_ds)), f_genProtosAll(v_ds)), f_genFnsAll(v_ds)), f_genDriver(v_ds)); }
V f_compile(V v_src) { return f_genProgram(f_parseProgram(f_lexFrom(v_src, ((V)0)))); }
int main(int argc, char **argv) { rt_print(f_compile(rt_readfile(argv[argc - 1]))); return 0; }
