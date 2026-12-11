/* the mutable state of a VM: its heap, the declared functions' error, the term store and the fasl
   codecs' state between room_of and fn */

#ifndef VM_H
#define VM_H

#include "ovm.h"
#include "fasl.h"
#include "store.h"

struct vm {
   /* memstart <= genstart <= memend */
   word *genstart;
   word *memstart;
   word *memend;
   word *fp;
   const byte *hp;     /* the image, while loading it */
   byte *file_heap;    /* the image read from a file, until it is loaded */
   word collections;   /* collections so far: while it stays, no object has moved */
   const char *error;  /* a declared function's failure, see ext_fail */
   word culprit;
   uint64_t temp_seq;  /* of the names of temporary files */
   struct store store;
   struct fasl_out enc;
   struct fasl_made made;
   struct fasl_plan dec;
};

/* the VM running on this thread */
extern _Thread_local struct vm *cur_vm;

#endif
