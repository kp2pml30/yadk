/* the term store's state, see store.c */

#ifndef STORE_H
#define STORE_H

#include "ovm.h"

typedef uint32_t Id; /* a node, 0 is none */

typedef struct {
   uint32_t head; /* APP: the head, else the index */
   uint32_t args; /* APP: the first argument in args */
   uint32_t epoch;
   byte nargs, kind, flags;
} Node;

typedef struct { Id term, binding; } Meta;
typedef struct { uint32_t head; Id body; } Def;
typedef struct { uint32_t nodes, args, metas, trail, defs; word serial; } Mark;

/* Tokens may outlive a freed arena. Keep its identity until the job or VM ends. */
struct store {
   struct store_data *data;
   struct store *next;
};

struct store_data {
   struct store *owner, *initial;
   Node *nodes;      /* nodes[1..nn] */
   Id *args;         /* the arguments of APP nodes */
   Id *table;        /* hash table of nodes, open addressing, 0 is free */
   Meta *metas;
   uint32_t *trail;  /* bound metas, oldest first */
   Def *defs;
   uint32_t *def_of; /* head → its definition + 1 */
   uint32_t *rank_of; /* head → its rank in unify, while it has a definition */
   uint32_t *mentioned_by; /* head → its first definition with a body that mentions it + 1 */
   Mark *marks;
   Id *stack;        /* unify's pairs, occurs' nodes, instance's and resolve's arguments */
   uint32_t *memo_at, *memo; /* per call memo: memo[n] holds while memo_at[n] == stamp */
   uint32_t nn, na, nm, nt, nd, nmk, ns, table_mask, stamp;
   uint32_t cap_nodes, cap_args, cap_metas, cap_trail, cap_defs, cap_def_of, cap_rank_of, cap_mentioned_by, cap_marks, cap_stack, cap_memo;
   uint32_t epoch; /* below 2^EPOCH_BITS: one more truncation is refused */
   word generation;
   uint64_t fuel, steps, unfolds;
};

#endif
