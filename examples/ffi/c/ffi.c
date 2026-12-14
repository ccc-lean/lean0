/* v2.7 FFI 範例的 C 端：lean0 ABI，每個參數與回傳值都是 lean0_obj */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../../runtime/lean0_ffi.h"

lean0_obj ffi_getenv_or(lean0_obj name, lean0_obj dflt) {
  const char *v = getenv(lean0_string_cstr(name));
  return v ? lean0_mk_string(v, (long)strlen(v)) : dflt;
}

lean0_obj ffi_str_rev(lean0_obj s) {
  long n = lean0_string_len(s), i;
  const char *p = lean0_string_cstr(s);
  char *q = malloc(n + 1);
  lean0_obj r;
  for (i = 0; i < n; i++) q[i] = p[n - 1 - i];
  r = lean0_mk_string(q, n);
  free(q);
  return r;
}

lean0_obj ffi_checksum(lean0_obj a) {
  const unsigned char *d = lean0_bytearray_data(a);
  long n = lean0_bytearray_size(a), i;
  unsigned long long h = 0;
  for (i = 0; i < n; i++) h = h * 31 + d[i];
  return lean0_box_nat(h);
}

lean0_obj ffi_is_even(lean0_obj n) { return lean0_box_bool(lean0_unbox_nat(n) % 2 == 0); }

lean0_obj ffi_say(lean0_obj s) { printf("[C] %s\n", lean0_string_cstr(s)); return lean0_unit(); }

lean0_obj ffi_square(lean0_obj n) { unsigned long long k = lean0_unbox_nat(n); return lean0_box_nat(k * k); }
