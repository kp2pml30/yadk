/* par-map's threads, see (ya par). par-run starts worker threads, each booting a VM from the worker
   image, a fasl image of a closure, and joins them. A worker's Lisp loop takes a job's argument blob
   with par-take and gives back its result or error blob with par-put. Only bytes cross threads, and
   the queue below, behind its mutex, is the only state they share */

#define _POSIX_C_SOURCE 200809L

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "ext.h"
#include "vm.h"

#define MAXJOBS              256 /* threads */
#define NONE                 SIZE_MAX

enum { DONE, FAILED, FAILED_TEXT }; /* a job's result: a value, an error blob, an error message */

struct job {
   byte *in, *out;
   size_t in_len, out_len;
   int status;
};

struct par {
   pthread_mutex_t lock;
   byte *image;
   size_t image_len, n;
   struct job *jobs;
   size_t next;   /* the next job to take */
   size_t failed; /* the lowest failed job, or n */
   int bad;       /* par-run's arguments are malformed */
};

static void *xmalloc(size_t n) {
   void *p = malloc(n ? n : 1);
   if (!p) {
      fputs("error: out of memory\n", stderr);
      exit(1);
   }
   return p;
}

static int bvecp(word x) {
   return allocp(x) && (V(x) & (RAWBIT | 63 << TPOS)) == (RAWBIT | TBVEC << TPOS);
}

/* a list of bytevectors or of bytes → its bytes in malloc'd memory, or 0 */
static int blob_bytes(word blob, byte **out, size_t *len) {
   word p;
   size_t n = 0;
   for (p = blob; pairp(p); p = G(p, 2)) {
      word x = G(p, 1);
      if (bvecp(x))
         n += payl_len(V(x));
      else if (bytep(x))
         n++;
      else
         return 0;
   }
   if (p != INULL)
      return 0;
   *out = xmalloc(n);
   *len = n;
   n = 0;
   for (p = blob; pairp(p); p = G(p, 2)) {
      word x = G(p, 1);
      if (bvecp(x)) {
         memcpy(*out + n, (byte *)x + W, payl_len(V(x)));
         n += payl_len(V(x));
      } else {
         (*out)[n++] = immval(x);
      }
   }
   return 1;
}

static size_t chunks_of(size_t len) {
   return len ? (len + MAXPAYL - 1) / MAXPAYL : 1;
}

static word blob_room(size_t len) {
   return len / W + 1 + chunks_of(len) * (2 + 3);
}

/* bytes → a list of bytevectors of at most MAXPAYL bytes */
static word bytes_blob(const byte *p, size_t len) {
   word res = INULL;
   for (size_t k = chunks_of(len); k--;) {
      size_t at = k * MAXPAYL, n = len - at < MAXPAYL ? len - at : MAXPAYL;
      word bv = ext_raw(TBVEC, n);
      memcpy((byte *)bv + W, p + at, n);
      res = ext_cons(bv, res);
   }
   return res;
}

static void fail(struct par *p, size_t j, int status, const char *text) {
   struct job *job = &p->jobs[j];
   size_t len = strlen(text);
   free(job->out);
   job->out = xmalloc(len);
   memcpy(job->out, text, len);
   job->out_len = len;
   job->status = status;
   pthread_mutex_lock(&p->lock);
   if (j < p->failed)
      p->failed = j;
   pthread_mutex_unlock(&p->lock);
}

/* the next job to run, or NONE: those above a failed one are skipped */
static size_t take(struct par *p) {
   size_t j = NONE;
   pthread_mutex_lock(&p->lock);
   if (p->next < p->failed)
      j = p->next++;
   pthread_mutex_unlock(&p->lock);
   return j;
}

/* boots worker VMs until no job is left: a VM that ends with a job in flight fails it, one that
   ends before taking a job fails the next one, so each boot makes progress */
static void *worker(void *arg) {
   struct par *p = arg;
   for (;;) {
      char text[96];
      size_t j;
      int status;
      pthread_mutex_lock(&p->lock);
      int left = p->next < p->failed;
      pthread_mutex_unlock(&p->lock);
      if (!left)
         return NULL;
      struct vm *v = vm_new(p->image, p->image_len, 0, NULL);
      v->par = p;
      v->job = NONE;
      status = vm_run(v);
      if ((j = v->job) != NONE || (!v->took && (j = take(p)) != NONE)) {
         snprintf(text, sizeof text, "par-map: the job's VM ended with status %d", status);
         fail(p, j, FAILED_TEXT, text);
      }
      vm_free(v);
   }
}

static long jobs_wanted(void) {
   const char *s = getenv("YA_LISP_JOBS");
   char *end;
   long n;
   if (!s || !*s) {
      n = sysconf(_SC_NPROCESSORS_ONLN);
      return n < 1 ? 1 : n > MAXJOBS ? MAXJOBS : n;
   }
   n = strtol(s, &end, 10);
   return *end || n < 1 ? -1 : n > MAXJOBS ? MAXJOBS : n;
}

void par_free(struct par *p) {
   if (!p)
      return;
   for (size_t i = 0; i < p->n; i++)
      free(p->jobs[i].in), free(p->jobs[i].out);
   free(p->jobs);
   free(p->image);
   pthread_mutex_destroy(&p->lock);
   free(p);
}

/* () → the threads a par-map uses: 1 in a worker, else $YA_LISP_JOBS or the core count */
word par_jobs(const word *args) {
   (void)args;
   long n = cur_vm->par ? 1 : jobs_wanted();
   return n < 0 ? ext_fail("YA_LISP_JOBS is not a positive number", IFALSE) : F(n);
}

/* runs the jobs, as fn then only builds the result */
word par_run_room(const word *args) {
   struct vm *v = cur_vm;
   struct par *p = calloc(1, sizeof *p);
   word x;
   size_t n = 0;
   long threads = jobs_wanted();
   if (!p)
      return 0;
   par_free(v->ran);
   v->ran = p;
   pthread_mutex_init(&p->lock, NULL);
   for (x = args[1]; pairp(x); x = G(x, 2))
      n++;
   p->jobs = calloc(n ? n : 1, sizeof *p->jobs);
   if (!p->jobs || x != INULL || !blob_bytes(args[0], &p->image, &p->image_len)) {
      p->bad = 1;
      return 0;
   }
   for (x = args[1]; pairp(x); x = G(x, 2), p->n++)
      if (!blob_bytes(G(x, 1), &p->jobs[p->n].in, &p->jobs[p->n].in_len)) {
         p->bad = 1;
         return 0;
      }
   p->failed = n;
   if (threads < 1)
      threads = 1;
   if ((size_t)threads > n)
      threads = n;
   pthread_t *t = xmalloc(threads * sizeof *t);
   long started = 0;
   while (started < threads && pthread_create(&t[started], NULL, worker, p) == 0)
      started++;
   if (!started)
      worker(p);
   for (long i = 0; i < started; i++)
      pthread_join(t[i], NULL);
   free(t);
   if (p->failed < n)
      return 6 + blob_room(p->jobs[p->failed].out_len);
   word room = 3;
   for (size_t i = 0; i < n; i++)
      room += 3 + blob_room(p->jobs[i].out_len);
   return room;
}

/* worker-image (blob ...) → (#true result-blob ...) | (#false index . error), the error a blob of
   (message . irritants) or a string */
word par_run(const word *args) {
   struct vm *v = cur_vm;
   struct par *p = v->ran;
   word res = INULL;
   (void)args;
   v->ran = NULL;
   if (!p || p->bad) {
      par_free(p);
      return ext_fail(p ? "a malformed image or argument blob" : "out of memory", IFALSE);
   }
   if (p->failed < p->n) {
      struct job *job = &p->jobs[p->failed];
      word e;
      if (job->status == FAILED_TEXT) {
         e = ext_raw(TSTRING, job->out_len);
         memcpy((byte *)e + W, job->out, job->out_len);
      } else {
         e = bytes_blob(job->out, job->out_len);
      }
      res = ext_cons(IFALSE, ext_cons(F(p->failed), e));
   } else {
      for (size_t i = p->n; i--;)
         res = ext_cons(bytes_blob(p->jobs[i].out, p->jobs[i].out_len), res);
      res = ext_cons(ITRUE, res);
   }
   par_free(p);
   return res;
}

/* a worker's next job */
word par_take_room(const word *args) {
   struct vm *v = cur_vm;
   (void)args;
   if (!v->par || v->job != NONE)
      return 0;
   v->job = take(v->par);
   if (v->job == NONE)
      return 0;
   v->took = 1;
   return blob_room(v->par->jobs[v->job].in_len);
}

/* () → the argument blob of the next job | #false when none is left */
word par_take(const word *args) {
   struct vm *v = cur_vm;
   (void)args;
   if (!v->par)
      return ext_fail("not in a par-map worker", IFALSE);
   if (v->job == NONE)
      return IFALSE;
   return bytes_blob(v->par->jobs[v->job].in, v->par->jobs[v->job].in_len);
}

/* ok? blob → #true: the job in flight's result blob, or its error blob */
word par_put(const word *args) {
   struct vm *v = cur_vm;
   struct job *job;
   if (!v->par || v->job == NONE)
      return ext_fail("no job in flight", IFALSE);
   job = &v->par->jobs[v->job];
   if (!blob_bytes(args[1], &job->out, &job->out_len))
      return ext_fail("not a blob", args[1]);
   if (args[0] == IFALSE) {
      job->status = FAILED;
      pthread_mutex_lock(&v->par->lock);
      if (v->job < v->par->failed)
         v->par->failed = v->job;
      pthread_mutex_unlock(&v->par->lock);
   }
   v->job = NONE;
   return ITRUE;
}
