/* lean0 v2.7 @[extern] FFI 標頭。
 * 在 Lean 端：
 *   @[extern "my_fn"] opaque myFn : Nat → String → Nat
 * 在 C 端（lean0 ABI：每個參數與回傳值都是 lean0_obj）：
 *   #include "lean0_ffi.h"
 *   lean0_obj my_fn(lean0_obj n, lean0_obj s) { ... }
 * 型別對應：Nat/UInt8/Char → lean0_box_nat/lean0_unbox_nat（小於 2^62）
 *           Bool → lean0_box_bool/lean0_unbox_bool；Unit 與 IO Unit → lean0_unit()
 *           String → lean0_mk_string/lean0_string_cstr/lean0_string_len（字串以 NUL 結尾，唯讀）
 *           ByteArray → lean0_mk_bytearray/lean0_bytearray_data/lean0_bytearray_size（唯讀）
 *           IO α → 與 α 相同（lean0 的 IO 直接執行副作用）
 * 參數物件由 GC 管理，C 端不得保留指標跨呼叫，也不得修改內容。
 *
 * v3.5 IR 後端（LEAN0_OPTS=--olean-ir）：extern 宣告寫成 Lean IR 的 Decl.extern，由 ruolean（--native）
 * 或真 Lean 呼叫，C 端走 lean.h 的 ABI。同一份 C 程式以 -DLEAN0_FFI_LEAN_H 編譯即可：下面的函式
 * 改成 lean.h 的 inline 版本（lean0_obj 是 lean_object*）。參數是自有的（owned），
 * 不再使用的參數可以用 lean0_dec 釋放（lean0 的 C 後端由 GC 管理，lean0_dec 什麼都不做）。 */
#ifndef LEAN0_FFI_H
#define LEAN0_FFI_H
#include <stdint.h>
#ifdef LEAN0_FFI_LEAN_H
#include <lean/lean.h>
typedef lean_object *lean0_obj;
static inline lean0_obj lean0_box_nat(unsigned long long n) { return lean_box((size_t)n); }
static inline unsigned long long lean0_unbox_nat(lean0_obj v) { return lean_is_scalar(v) ? lean_unbox(v) : 0; }
static inline lean0_obj lean0_box_bool(int b) { return lean_box(b ? 1 : 0); }
static inline int lean0_unbox_bool(lean0_obj v) { return lean_unbox(v) != 0; }
static inline lean0_obj lean0_unit(void) { return lean_box(0); }
static inline lean0_obj lean0_mk_string(const char *p, long n) { return lean_mk_string_from_bytes(p, (size_t)n); }
static inline const char *lean0_string_cstr(lean0_obj s) { return lean_string_cstr(s); }
static inline long lean0_string_len(lean0_obj s) { return (long)lean_string_size(s) - 1; }
static inline lean0_obj lean0_mk_bytearray(const unsigned char *p, long n) {
  lean_object *a = lean_alloc_sarray(1, (size_t)n, (size_t)n);
  for (long i = 0; i < n; i++) lean_sarray_cptr(a)[i] = p[i];
  return a;
}
static inline const unsigned char *lean0_bytearray_data(lean0_obj a) { return lean_sarray_cptr(a); }
static inline long lean0_bytearray_size(lean0_obj a) { return (long)lean_sarray_size(a); }
static inline void lean0_dec(lean0_obj o) { lean_dec(o); }
#else
typedef intptr_t lean0_obj;
static inline void lean0_dec(lean0_obj o) { (void)o; }
lean0_obj lean0_box_nat(unsigned long long n);
unsigned long long lean0_unbox_nat(lean0_obj v);
lean0_obj lean0_box_bool(int b);
int lean0_unbox_bool(lean0_obj v);
lean0_obj lean0_unit(void);
lean0_obj lean0_mk_string(const char *p, long n);
const char *lean0_string_cstr(lean0_obj s);
long lean0_string_len(lean0_obj s);
lean0_obj lean0_mk_bytearray(const unsigned char *p, long n);
const unsigned char *lean0_bytearray_data(lean0_obj a);
long lean0_bytearray_size(lean0_obj a);
#endif
#endif
