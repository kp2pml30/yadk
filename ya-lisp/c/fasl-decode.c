#include "fasl.h"

word fasl_symbols_room(const word *args) {
   (void)args;
   return 0;
}

word fasl_symbols(const word *args) {
   return ext_fail("not implemented", args[0]);
}

word fasl_decode_room(const word *args) {
   (void)args;
   return 0;
}

word fasl_decode(const word *args) {
   return ext_fail("not implemented", args[0]);
}
