/* fasl, the format of (owl fasl), between heap values and lists of bytevectors */

#ifndef FASL_H
#define FASL_H

#include <stddef.h>
#include "ext.h"
#include "hash.h"

/* the version of the streams of fasl-encode and fasl-encode-with, part of every cache key: bump it
   whenever an encoder writes, or a decoder reads, other bytes for a value */
#define FASL_FORMAT 1

/* an encoding, from room_of to fn: only bytes and field indices survive the collection between */
struct fasl_out {
   byte *bytes;
   size_t len, cap;
   const char *error;
   word *path;
   size_t depth;
};

/* a new table's objects by number and shape, from room_of to fn while no collection moves them */
struct fasl_made { word *objs, n, collections; byte shape[HASH_BYTES]; int ok; };

/* a decoding's plan, from room_of to fn: not a single pointer into the Lisp heap */
struct fasl_plan {
   byte *data;
   size_t size, pos, count, cap;
   struct fasl_node *nodes;
   word root;
   int valid;
   int externs; /* a stream of fasl-encode-with: kind 4, procedures, the tables' shape, a BLAKE3 */
   byte shape[HASH_BYTES]; /* of the encoder's tables; another shape numbers other objects */
   word *tables; /* the decoding tables, while building */
   size_t ntables;
};

int fasl_string_order(word a, word b, int *order);
/* calls f(ctx, rune) with each rune of string s; 0 when s is not a string */
int fasl_string_runes(word s, void (*f)(void *, word), void *ctx);
/* an extern table: a tuple of its shape (a 32-byte bytevector), its numbers in the address order of
   their objects (a tuple of fixnums), then its objects by number */
int fasl_table(word t);
word fasl_table_new(const word *args);
word fasl_table_room(const word *args);
word fasl_format(const word *args);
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
