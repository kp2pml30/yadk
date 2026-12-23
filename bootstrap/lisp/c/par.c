/* par-map's threads, see (ya par). par-run starts worker threads, each booting a VM from the worker
   image, a fasl image of a closure, and joins them. A worker's Lisp loop takes a job's argument blob
   with par-take and gives back its result or error blob with par-put. For par-dag a job waits for
   the jobs before it that it depends on and takes their result blobs too. Only bytes cross threads,
   and the queue below, behind its mutex, is the only state they share */

#define _GNU_SOURCE /* sched_getaffinity */

#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "ext.h"
#include "prof.h"
#include "vm.h"

#define MAXJOBS              256 /* threads */
#define NONE                 SIZE_MAX

enum { DONE, FAILED, FAILED_TEXT }; /* a job's result: a value, an error blob, an error message */

struct job {
   byte *in, *out, *share; /* share: what its dependents take, if not out */
   size_t in_len, out_len, share_len;
   int status;
   size_t *deps, ndeps; /* jobs before it whose results it takes */
   int started, finished;
};

struct par {
   pthread_mutex_t lock;
   pthread_cond_t changed; /* a job finished or failed */
   byte *image;
   size_t image_len, n;
   struct job *jobs;
   size_t next;   /* the lowest job not started */
   size_t failed; /* the lowest failed job, or n */
   int dag;       /* a job takes its argument and its dependencies' results */
   int bad;       /* par-run's arguments are malformed */
};

static void *xrealloc(void *p, size_t n) {
   if (!(p = realloc(p, n ? n : 1))) {
      fputs("error: out of memory\n", stderr);
      exit(1);
   }
   return p;
}

static void *xmalloc(size_t n) {
   return xrealloc(NULL, n);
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
   pthread_cond_broadcast(&p->changed);
   pthread_mutex_unlock(&p->lock);
}

/* the lowest job not started whose dependencies finished, waiting while one runs, or NONE: those
   above a failed one are skipped. Dependencies come before a job, so all jobs below the lowest
   failure run */
static size_t take(struct par *p) {
   size_t j = NONE;
   pthread_mutex_lock(&p->lock);
   while (p->next < p->failed) {
      for (size_t k = p->next; k < p->failed && j == NONE; k++) {
         struct job *job = &p->jobs[k];
         size_t d = 0;
         while (d < job->ndeps && p->jobs[job->deps[d]].finished)
            d++;
         if (!job->started && d == job->ndeps)
            j = k;
      }
      if (j != NONE)
         break;
      pthread_cond_wait(&p->changed, &p->lock);
   }
   if (j != NONE) {
      p->jobs[j].started = 1;
      while (p->next < p->n && p->jobs[p->next].started)
         p->next++;
   }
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
      prof_worker(v);
      status = vm_run(v);
      prof_park(v);
      if ((j = v->job) != NONE || (!v->took && (j = take(p)) != NONE)) {
         snprintf(text, sizeof text, "par-map: the job's VM ended with status %d", status);
         fail(p, j, FAILED_TEXT, text);
      }
      vm_free(v);
   }
}

/* the CPUs this process may use, as taskset or a cpuset limits them */
static long cpus(void) {
   cpu_set_t set;
   return sched_getaffinity(0, sizeof set, &set) == 0 ? CPU_COUNT(&set) : sysconf(_SC_NPROCESSORS_ONLN);
}

static long jobs_wanted(void) {
   const char *s = getenv("YA_LISP_JOBS");
   char *end;
   long n;
   if (!s || !*s) {
      n = cpus();
      return n < 1 ? 1 : n > MAXJOBS ? MAXJOBS : n;
   }
   n = strtol(s, &end, 10);
   return *end || n < 1 ? -1 : n > MAXJOBS ? MAXJOBS : n;
}

void par_free(struct par *p) {
   if (!p)
      return;
   for (size_t i = 0; i < p->n; i++)
      free(p->jobs[i].in), free(p->jobs[i].out), free(p->jobs[i].share), free(p->jobs[i].deps);
   free(p->jobs);
   free(p->image);
   pthread_mutex_destroy(&p->lock);
   pthread_cond_destroy(&p->changed);
   free(p);
}

/* () → the threads a par-map uses: 1 in a worker, else $YA_LISP_JOBS or the count of cpus */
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
   long threads = v->par ? 1 : jobs_wanted();
   if (!p)
      return 0;
   par_free(v->ran);
   v->ran = p;
   pthread_mutex_init(&p->lock, NULL);
   pthread_cond_init(&p->changed, NULL);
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
   /* deps: #false, or per job a list of the indices of the jobs before it it takes the results of */
   if ((p->dag = args[2] != IFALSE)) {
      size_t i = 0;
      for (x = args[2]; pairp(x) && i < n; x = G(x, 2), i++) {
         struct job *job = &p->jobs[i];
         word d;
         for (d = G(x, 1); pairp(d); d = G(d, 2))
            job->ndeps++;
         job->deps = xmalloc(job->ndeps * sizeof *job->deps);
         job->ndeps = 0;
         for (d = G(x, 1); pairp(d); d = G(d, 2)) {
            word k = G(d, 1);
            if (!fixnump(k) || (size_t)immval(k) >= i) {
               p->bad = 1;
               return 0;
            }
            job->deps[job->ndeps++] = immval(k);
         }
         if (d != INULL) {
            p->bad = 1;
            return 0;
         }
      }
      if (i != n || x != INULL) {
         p->bad = 1;
         return 0;
      }
   }
   p->failed = n;
   if (threads < 1)
      return 0;
   if ((size_t)threads > n)
      threads = n;
   pthread_t *t = xmalloc(threads * sizeof *t);
   long started = 0;
   while (threads > 1 && started < threads && pthread_create(&t[started], NULL, worker, p) == 0)
      started++;
   if (!started)
      worker(p);
   for (long i = 0; i < started; i++)
      pthread_join(t[i], NULL);
   free(t);
   prof_merged(v);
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
   if (!v->par && jobs_wanted() < 0) {
      par_free(p);
      return ext_fail("YA_LISP_JOBS is not a positive number", IFALSE);
   }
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
   struct job *job = &v->par->jobs[v->job];
   word room = blob_room(job->in_len);
   if (v->par->dag)
      for (size_t d = 0; d < job->ndeps; d++) {
         const struct job *dep = &v->par->jobs[job->deps[d]];
         room += 3 + blob_room(dep->share ? dep->share_len : dep->out_len);
      }
   return room + 3;
}

/* () → the argument blob of the next job, with a par-dag the list of it and its dependencies'
   result blobs | #false when none is left */
word par_take(const word *args) {
   struct vm *v = cur_vm;
   (void)args;
   if (!v->par)
      return ext_fail("not in a par-map worker", IFALSE);
   if (v->job == NONE)
      return IFALSE;
   struct job *job = &v->par->jobs[v->job];
   word in = bytes_blob(job->in, job->in_len);
   if (!v->par->dag)
      return in;
   word res = INULL;
   for (size_t d = job->ndeps; d--;) {
      struct job *dep = &v->par->jobs[job->deps[d]];
      res = ext_cons(dep->share ? bytes_blob(dep->share, dep->share_len) : bytes_blob(dep->out, dep->out_len), res);
   }
   return ext_cons(in, res);
}

/* ok? blob share → #true: the job in flight's result blob, or its error blob; share #false or the
   blob its dependents take instead of the result */
word par_put(const word *args) {
   struct vm *v = cur_vm;
   struct job *job;
   if (!v->par || v->job == NONE)
      return ext_fail("no job in flight", IFALSE);
   job = &v->par->jobs[v->job];
   if (!blob_bytes(args[1], &job->out, &job->out_len))
      return ext_fail("not a blob", args[1]);
   if (args[2] != IFALSE && !blob_bytes(args[2], &job->share, &job->share_len)) {
      free(job->out), job->out = NULL;
      return ext_fail("not a blob", args[2]);
   }
   pthread_mutex_lock(&v->par->lock);
   if (args[0] == IFALSE) {
      job->status = FAILED;
      if (v->job < v->par->failed)
         v->par->failed = v->job;
   } else {
      job->finished = 1;
   }
   pthread_cond_broadcast(&v->par->changed);
   pthread_mutex_unlock(&v->par->lock);
   stores_free(v);
   v->job = NONE;
   return ITRUE;
}

/* --Worker images: a closure and what it reaches, in the fasl format vm_new boots from, as (owl
   fasl)'s fasl-encode writes it but in C. Objects go in address order, each pointing only to older
   ones, so a pointer is the distance back to its target; the root is the newest */

struct reach {
   word *set; /* open addressing, 0 empty */
   size_t cap, n;
   word *all; /* the objects, then sorted */
};

static size_t slot_of(const struct reach *r, word x) {
   size_t i = (size_t)((x >> 3) * 0x9E3779B97F4A7C15u) & (r->cap - 1);
   while (r->set[i] && r->set[i] != x)
      i = (i + 1) & (r->cap - 1);
   return i;
}

static int add_object(struct reach *r, word x) {
   if (2 * (r->n + 1) > r->cap) {
      struct reach g = { xmalloc(2 * r->cap * sizeof(word)), 2 * r->cap, 0, NULL };
      memset(g.set, 0, g.cap * sizeof(word));
      for (size_t i = 0; i < r->cap; i++)
         if (r->set[i])
            g.set[slot_of(&g, r->set[i])] = r->set[i];
      free(r->set);
      r->set = g.set, r->cap = g.cap;
   }
   size_t i = slot_of(r, x);
   if (r->set[i])
      return 0;
   r->set[i] = x;
   if (r->n % 1024 == 0)
      r->all = xrealloc(r->all, (r->n + 1024) * sizeof(word));
   r->all[r->n++] = x;
   return 1;
}

static int by_address(const void *a, const void *b) {
   word x = *(const word *)a, y = *(const word *)b;
   return (x > y) - (x < y);
}

/* the allocated objects reachable from root, sorted, in r */
static void reach(struct reach *r, word root) {
   size_t sp = 0, scap = 1024;
   word *stack = xmalloc(scap * sizeof(word));
   r->cap = 1024, r->n = 0, r->all = NULL;
   r->set = xmalloc(r->cap * sizeof(word));
   memset(r->set, 0, r->cap * sizeof(word));
   if (allocp(root) && add_object(r, root))
      stack[sp++] = root;
   while (sp) {
      word x = stack[--sp], h = V(x);
      if (rawp(h))
         continue;
      for (word k = 1; k < objsize(h); k++) {
         word y = G(x, k);
         if (allocp(y) && add_object(r, y)) {
            if (sp == scap)
               stack = xrealloc(stack, (scap *= 2) * sizeof(word));
            stack[sp++] = y;
         }
      }
   }
   free(stack);
   qsort(r->all, r->n, sizeof(word), by_address);
}

static void reach_free(struct reach *r) {
   free(r->set);
   free(r->all);
}

struct bytes {
   byte *p;
   size_t n, cap;
   int userdata;
};

static void put_byte(struct bytes *b, byte x) {
   if (b->n == b->cap)
      b->p = xrealloc(b->p, b->cap = b->cap ? 2 * b->cap : 4096);
   b->p[b->n++] = x;
}

static void put_nat(struct bytes *b, word n) {
   byte d[11];
   int k = 0;
   do
      d[k++] = n & 127;
   while (n >>= 7);
   while (k-- > 1)
      put_byte(b, d[k] | 128);
   put_byte(b, d[0]);
}

static _Thread_local struct bytes image_out; /* from image_encode_room to image_encode */

/* the image bytes of root, an allocated object, into image_out: 1 when root is the newest of what
   it reaches and every pointer goes back */
static int encode_image(word root) {
   struct reach r;
   struct bytes *b = &image_out;
   int ok = allocp(root);
   free(b->p);
   *b = (struct bytes){ 0 };
   reach(&r, root);
   ok = ok && r.n && r.all[r.n - 1] == root;
   for (size_t i = 0; ok && i < r.n; i++) {
      word x = r.all[i], h = V(x);
      if (rawp(h)) {
         size_t len = payl_len(h);
         put_byte(b, 2), put_byte(b, h >> TPOS & 31), put_nat(b, len);
         for (size_t k = 0; k < len; k++)
            put_byte(b, ((byte *)x)[W + k]);
         continue;
      }
      put_byte(b, 1), put_byte(b, h >> TPOS & 63), put_nat(b, objsize(h) - 1);
      for (word k = 1; ok && k < objsize(h); k++) {
         word y = G(x, k);
         if (immediatep(y)) {
            if (is_type(y, TUSER)) {
               b->userdata = 1;
               ok = 0;
               break;
            }
            put_byte(b, 0), put_byte(b, y >> TPOS & 63), put_nat(b, immval(y));
         } else {
            word *at = bsearch(&y, r.all, i, sizeof(word), by_address);
            ok = at != NULL;
            if (ok)
               put_nat(b, i - (size_t)(at - r.all));
         }
      }
   }
   put_byte(b, 0);
   reach_free(&r);
   return ok;
}

word image_encode_room(const word *args) {
   if (encode_image(args[0]))
      return blob_room(image_out.n);
   image_out.n = 0;
   return 0;
}

/* closure → its image, a list of bytevectors */
word image_encode(const word *args) {
   struct bytes *b = &image_out;
   word res = b->p && b->n > 1 ? bytes_blob(b->p, b->n) : ext_fail(b->userdata ? "a worker closure captures userdata" : "not an image root", args[0]);
   free(b->p);
   *b = (struct bytes){ 0 };
   return res;
}

/* x → a 32-byte hash of what it reaches: of each object its bytes, or its fields and the hashes of
   those it points to, so neither the order nor the sharing of equal objects matters */
word image_digest(const word *args) {
   struct reach r;
   word out = 0;
   if (!allocp(args[0]))
      return ext_fail("not an allocated object", args[0]);
   reach(&r, args[0]);
   byte (*hashes)[HASH_BYTES] = xmalloc(r.n * HASH_BYTES);
   struct bytes b = { 0 };
   size_t i;
   for (i = 0; i < r.n; i++) {
      word x = r.all[i], h = V(x);
      b.n = 0;
      if (rawp(h)) {
         size_t len = payl_len(h);
         put_byte(&b, 2), put_byte(&b, h >> TPOS & 31);
         for (size_t k = 0; k < len; k++)
            put_byte(&b, ((byte *)x)[W + k]);
      } else {
         put_byte(&b, 1), put_byte(&b, h >> TPOS & 63), put_nat(&b, objsize(h) - 1);
         for (word k = 1; k < objsize(h); k++) {
            word y = G(x, k);
            if (immediatep(y)) {
               if (is_type(y, TUSER))
                  goto done;
               put_byte(&b, 0), put_byte(&b, y >> TPOS & 63), put_nat(&b, immval(y));
            } else {
               word *at = bsearch(&y, r.all, i, sizeof(word), by_address);
               if (!at)
                  goto done;
               put_byte(&b, 1);
               for (int j = 0; j < HASH_BYTES; j++)
                  put_byte(&b, hashes[at - r.all][j]);
            }
         }
      }
      bytes_blake3(b.p, b.n, hashes[i]);
   }
   out = ext_raw(TBVEC, HASH_BYTES);
   memcpy((byte *)out + W, hashes[r.n - 1], HASH_BYTES);
done:
   free(b.p);
   free(hashes);
   reach_free(&r);
   return out ? out : ext_fail("captures userdata, or points to a newer object", args[0]);
}

/* the length of a symbol's name, a flat string, or -1 */
static long name_len(word sym) {
   word s = G(sym, 1), h = allocp(s) ? V(s) : 0;
   if (!h)
      return -1;
   if (rawp(h))
      return (h >> TPOS & 31) == TSTRING ? (long)payl_len(h) : -1;
   return (h >> TPOS & 63) == TSTRINGWIDE ? (long)objsize(h) - 1 : -1;
}

static word name_at(word s, long i) {
   return rawp(V(s)) ? ((byte *)s)[W + i] : immval(G(s, i + 1));
}

/* by name as (owl intern) orders them, symbols of other names last */
static int by_name(const void *a, const void *b) {
   word x = *(const word *)a, y = *(const word *)b;
   long nx = name_len(x), ny = name_len(y);
   if (nx < 0 || ny < 0)
      return (nx < 0) - (ny < 0);
   word s = G(x, 1), t = G(y, 1);
   for (long i = 0; i < nx && i < ny; i++) {
      word c = name_at(s, i), d = name_at(t, i);
      if (c != d)
         return c < d ? -1 : 1;
   }
   return (nx > ny) - (nx < ny);
}

static uint symbols_of(word root, int cons, word *out) {
   struct reach r;
   uint n = 0;
   reach(&r, root);
   word *syms = cons ? malloc(r.n * sizeof(word) + 1) : NULL;
   for (size_t i = 0; i < r.n; i++)
      if (!rawp(V(r.all[i])) && (V(r.all[i]) >> TPOS & 63) == 4) {
         if (syms)
            syms[n] = r.all[i];
         n++;
      }
   reach_free(&r);
   if (syms) {
      qsort(syms, n, sizeof(word), by_name);
      for (uint i = 0; i < n; i++) /* the greatest first, as (owl intern) builds its tree fastest */
         *out = ext_cons(syms[i], *out);
      free(syms);
   }
   return n;
}

word image_symbols_room(const word *args) {
   return 3 * (word)symbols_of(args[0], 0, NULL);
}

/* x → the symbols it reaches, by name descending */
word image_symbols(const word *args) {
   word res = INULL;
   symbols_of(args[0], 1, &res);
   return res;
}
