/* fasl, the format of (owl fasl), between heap values and lists of bytevectors */

#ifndef FASL_H
#define FASL_H

#include "ext.h"

word fasl_encode(const word *args);
word fasl_encode_room(const word *args);
word fasl_symbols(const word *args);
word fasl_symbols_room(const word *args);
word fasl_decode(const word *args);
word fasl_decode_room(const word *args);

#endif
