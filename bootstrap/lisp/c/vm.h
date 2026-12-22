/* the mutable state of a VM: its heap, the declared functions' error, the term store and the fasl
   codecs' state between room_of and fn */

#ifndef VM_H
#define VM_H

#include <stddef.h>

#include "ovm.h"
#include "fasl.h"
#include "store.h"

struct par;

struct vm {
   /* memstart <= genstart <= memend */
   word *genstart;
   word *memstart;
   word *memend;
   word *fp;
   const byte *hp;     /* the image, while loading it */
   word *entry;        /* the image's entry and its argument list, until vm_run */
   word args;
   word collections;   /* collections so far: while it stays, no object has moved */
   word full;          /* full collections so far */
   const char *error;  /* a declared function's failure, see ext_fail */
   word culprit;
   uint64_t temp_seq;  /* of the names of temporary files */
   char image_hash[HASH32_CHARS + 1];
   struct store *stores;
   uint32_t store_epoch;
   word mark_serial;
   struct fasl_out enc;
   struct fasl_made made;
   struct fasl_plan dec;
   struct par *par;    /* a par-map worker's queue, see par.c */
   size_t job;         /* its job in flight, or SIZE_MAX */
   int took;           /* whether it took a job */
   struct par *ran;    /* a par-run's finished jobs, from room_of to fn */
   struct prof *prof;  /* YA_PROF's profile, see prof.h */
};

/* the VM running on this thread */
extern _Thread_local struct vm *cur_vm;

/* a VM booted from the fasl image of len bytes, a '#' line first skipped, its entry to be called
   with the arguments as strings; the image is not used after */
struct vm *vm_new(const byte *image, size_t len, int nargs, char **argv);
/* runs the entry once on this thread → the exit status */
int vm_run(struct vm *v);
void vm_free(struct vm *v);
/* the image built in with YA_IMAGE, or NULL */
const byte *vm_embedded_image(size_t *len);

void stores_free(struct vm *v);
void par_free(struct par *p);

word par_jobs(const word *args);
word par_run(const word *args);
word par_run_room(const word *args);
word par_take(const word *args);
word par_take_room(const word *args);
word par_put(const word *args);
word image_encode(const word *args);
word image_encode_room(const word *args);
word image_digest(const word *args);
word image_symbols(const word *args);
word image_symbols_room(const word *args);

#endif
