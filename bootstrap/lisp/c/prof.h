/* The sampling profiler of YA_PROF=FILE: a CPU timer tick is taken at the next goto or ret, the
   running code counted as self, and it and the continuations pending then as total. Code
   is keyed by a hash of its bytes, which no collection moves, and procedures by that of their code
   and literals. Code compiled while profiling ends with the label of its definition (owl load);
   the runtime names what the image's libraries export, and the code they reach */

#ifndef PROF_H
#define PROF_H

#include <signal.h>
#include <stddef.h>

#include "ovm.h"

struct vm;
struct prof;

/* nonzero when a goto or ret is to call prof_goto or prof_ret: ticks of this thread's CPU timer its
   VM has not taken, or a stack waiting */
extern _Thread_local volatile sig_atomic_t prof_tick;

/* profiling v, its report to be written to path, "-" for stderr, its first %p the process id */
void prof_start(struct vm *v, const char *path);
/* a par-map worker v profiled when the main VM is, its profile parked when v ends, and merged into
   the main one when the main VM's par-map ends */
void prof_worker(struct vm *v);
void prof_park(struct vm *v);
void prof_merged(struct vm *v);
/* at a goto to callee with first argument first, or a ret to cont, code running, called as callable
   unless that is stale: a tick's sample and the continuations pending */
void prof_goto(struct vm *v, const word *code, word callable, word callee, word first);
void prof_ret(struct vm *v, const word *code, word callable, word cont);
/* after the declared C function name ran */
void prof_ext(struct vm *v, const char *name);
uint64_t prof_now(void); /* nanoseconds of this thread's CPU time */
/* after a collection started at t0 with used words of the heap in use */
void prof_collected(struct vm *v, uint64_t t0, size_t used);
/* the code of value named label → #true, or #false when it is no procedure */
word prof_name(struct prof *p, const char *label, word value);
/* the codes value reaches through its literals and closed values, unnamed so far, named as value */
word prof_claim(struct prof *p, word value);
/* stops the timer, writes the report and frees the profile */
void prof_finish(struct vm *v);
/* op 0 ends the main profile unreported, 1 pauses v's, 2 resumes it */
void prof_control(struct vm *v, int op);

#endif
