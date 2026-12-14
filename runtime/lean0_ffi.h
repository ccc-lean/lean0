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
 * 參數物件由 GC 管理，C 端不得保留指標跨呼叫，也不得修改內容。 */
#ifndef LEAN0_FFI_H
#define LEAN0_FFI_H
#include <stdint.h>
typedef intptr_t lean0_obj;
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
