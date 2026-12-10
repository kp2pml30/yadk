/* fasl, the format of (owl fasl), between heap values and lists of bytevectors */

#ifndef FASL_H
#define FASL_H

#include <stddef.h>
#include "ext.h"

/* the version of the streams of fasl-encode and fasl-encode-with, part of every cache key: bump it
   whenever an encoder writes, or a decoder reads, other bytes for a value */
#define FASL_FORMAT 1

int fasl_string_order(word a, word b, int *order);
word fasl_format(const word *args);
/* the objects of the roots by extern number, malloc'd, and the shape of the walk that numbered them;
   NULL when the numbering is not canonical */
word *fasl_externs(word roots, size_t *n, byte print[32]);
word fasl_encode(const word *args);
word fasl_encode_room(const word *args);
word fasl_encode_with(const word *args);
word fasl_encode_with_room(const word *args);
word fasl_symbols_with(const word *args);
word fasl_symbols_with_room(const word *args);
word fasl_decode_with(const word *args);
word fasl_decode_with_room(const word *args);
word fasl_symbols(const word *args);
word fasl_symbols_or_false(const word *args);
word fasl_decode_or(const word *args);
word fasl_symbols_room(const word *args);
word fasl_decode(const word *args);
word fasl_decode_room(const word *args);

#endif
