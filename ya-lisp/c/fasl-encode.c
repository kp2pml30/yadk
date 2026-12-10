#include "fasl.h"

word fasl_encode_room(const word *args) {
   (void)args;
   return 0;
}

word fasl_encode(const word *args) {
   return ext_fail("not implemented", args[0]);
}
