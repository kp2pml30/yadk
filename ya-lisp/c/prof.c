#define _GNU_SOURCE /* sigev_notify_thread_id, gettid */

#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "prof.h"
#include "vm.h"

#ifndef sigev_notify_thread_id /* glibc before 2.41 */
#define sigev_notify_thread_id _sigev_un._tid
#endif

#define TICK_US              1000
#define DEPTH                4096 /* continuations followed in a stack sample */
#define CLAIM_DEPTH          1024
#define CODEHDR              (RAWBIT | make_header(0, TBYTECODE))
#define PROCHDR              make_header(0, TPROC)
#define CLOSHDR              make_header(0, TCLOS)

_Thread_local volatile sig_atomic_t prof_tick;
_Thread_local int prof_pending;
static _Thread_local int timed_here; /* whether a profile's timer ticks for this thread */
static struct prof *profile;  /* the main VM's, which par-map workers' profiles are merged into */
static pthread_mutex_t merging = PTHREAD_MUTEX_INITIALIZER;

/* a key's counts: of a procedure, by its code and literals, or of a code, by its bytes alone, for
   the code of procedures made at run time and code no procedure key names */
struct entry {
   uint64_t key;               /* 0 for a free slot */
   int32_t name;               /* -1 while unnamed, the first if shared */
   uint32_t bytes;             /* of the code */
   int shared;                 /* whether definitions of other names reach it too */
   int labelled;               /* whether named by its code's label */
   word self, total, stamp;    /* total: stack samples while unnamed or shared */
};

struct name {
   char *label;
   word total, stamp;
};

struct prof {
   char *path;
   long top;
   struct entry *entries;      /* open addressing by key */
   size_t n, cap;
   struct name *names;
   size_t nnames, capnames;
   int32_t *byname;            /* open addressing by label: name + 1, 0 for a free slot */
   size_t capbyname;
   word samples, worker_samples, stacks, gc_ticks, collections, truncated;
   word stamp;                 /* of the last stack sample, which entries and names count once */
   uint64_t gc_ns, alloc;
   size_t alloc_mark;          /* the heap's used words after the last collection */
   struct timespec cpu0;
   timer_t timer;              /* of the CPU time of the thread running the VM, if timed */
   int timed;
};

static void oom(void) {
   fputs("error: out of memory\n", stderr);
   exit(1);
}

/* the ticks since the last call */
static int took(void) {
   int n = prof_tick;
   if (n)
      prof_tick = 0;
   return n;
}

uint64_t prof_now(void) {
   struct timespec t;
   clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
   return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}

static word hdr_of(word f) {
   return allocp(f) ? V(f) & HDRINFO : 0;
}

static int procp(word f) {
   word h = hdr_of(f);
   return (h == PROCHDR || h == CLOSHDR) && objsize(V(f)) >= 2;
}

/* the bytecode of a procedure, closure or bytecode, or NULL */
static const word *code_of(word f) {
   for (int i = 0; i < 3; i++) {
      if (hdr_of(f) == CODEHDR)
         return (const word *)f;
      if (!procp(f))
         return NULL;
      f = G(f, 1);
   }
   return NULL;
}

/* the procedure a closure closes, a procedure itself, else 0 */
static word proc_of(word f) {
   if (hdr_of(f) == CLOSHDR && objsize(V(f)) >= 2)
      f = G(f, 1);
   return hdr_of(f) == PROCHDR && objsize(V(f)) >= 2 && hdr_of(G(f, 1)) == CODEHDR ? f : 0;
}

/* a continuation, as far as its code tells: it takes exactly 1 argument */
static int contp(word f) {
   const word *code = procp(f) ? code_of(f) : NULL;
   return code && payl_len(*code) >= 2 && ((const byte *)code)[W] == 60 && ((const byte *)code)[W + 1] == 1;
}

static uint64_t mix(uint64_t h, uint64_t x) {
   h = (h ^ x) * 0x9e3779b97f4a7c15u;
   return h ^ h >> 29;
}

static uint64_t code_key(const word *code) {
   word n = objsize(*code);
   uint64_t h = *code;
   for (word i = 1; i < n; i++)
      h = mix(h, code[i]);
   return h ? h : 1;
}

/* the same for values equal to depth, as far as their first fields and bytes tell */
static uint64_t value_key(word x, int depth) {
   const word *code = code_of(x);
   word n;
   uint64_t h;
   if (immediatep(x))
      return x;
   if (code)
      return code_key(code);
   h = V(x), n = objsize(V(x));
   if (rawp(V(x)))
      for (word i = 1; i < n && i < 9; i++)
         h = mix(h, G(x, i));
   else if (depth)
      for (word i = 1; i < n && i < 5; i++)
         h = mix(h, value_key(G(x, i), depth - 1));
   return h;
}

static uint64_t proc_key(word proc) {
   word n = objsize(V(proc));
   uint64_t h = mix(code_key(code_of(proc)), 1);
   for (word i = 2; i < n; i++)
      h = mix(h, value_key(G(proc, i), 1));
   return h ? h : 1;
}

static void grow(struct prof *p) {
   size_t cap = p->cap * 2;
   struct entry *entries = calloc(cap, sizeof *entries);
   if (!entries)
      oom();
   for (size_t i = 0; i < p->cap; i++) {
      if (p->entries[i].key) {
         size_t j = p->entries[i].key & (cap - 1);
         while (entries[j].key)
            j = (j + 1) & (cap - 1);
         entries[j] = p->entries[i];
      }
   }
   free(p->entries);
   p->entries = entries;
   p->cap = cap;
}

static struct entry *find(struct prof *p, uint64_t key) {
   size_t i;
   for (i = key & (p->cap - 1); p->entries[i].key && p->entries[i].key != key; i = (i + 1) & (p->cap - 1));
   return p->entries[i].key ? &p->entries[i] : NULL;
}

/* valid until the next call */
static struct entry *entry(struct prof *p, uint64_t key, uint32_t bytes) {
   size_t i;
   if (2 * (p->n + 1) > p->cap)
      grow(p);
   for (i = key & (p->cap - 1); p->entries[i].key && p->entries[i].key != key; i = (i + 1) & (p->cap - 1));
   if (!p->entries[i].key) {
      p->entries[i] = (struct entry){ .key = key, .name = -1, .bytes = bytes };
      p->n++;
   }
   return &p->entries[i];
}

static uint64_t label_key(const char *label, size_t len) {
   uint64_t h = len;
   for (size_t i = 0; i < len; i++)
      h = mix(h, (byte)label[i]);
   return h;
}

/* the name of the label of len bytes, made once */
static int32_t add_name(struct prof *p, const char *label, size_t len) {
   size_t i;
   if (2 * (p->nnames + 1) > p->capbyname) {
      size_t cap = p->capbyname ? p->capbyname * 2 : 2048;
      int32_t *byname = calloc(cap, sizeof *byname);
      if (!byname)
         oom();
      for (size_t j = 0; j < p->nnames; j++) {
         const char *l = p->names[j].label;
         for (i = label_key(l, strlen(l)) & (cap - 1); byname[i]; i = (i + 1) & (cap - 1));
         byname[i] = j + 1;
      }
      free(p->byname);
      p->byname = byname, p->capbyname = cap;
   }
   for (i = label_key(label, len) & (p->capbyname - 1); p->byname[i]; i = (i + 1) & (p->capbyname - 1)) {
      const char *l = p->names[p->byname[i] - 1].label;
      if (strlen(l) == len && !memcmp(l, label, len))
         return p->byname[i] - 1;
   }
   if (p->nnames == p->capnames) {
      p->capnames = p->capnames ? p->capnames * 2 : 1024;
      if (!(p->names = realloc(p->names, p->capnames * sizeof *p->names)))
         oom();
   }
   if (!(p->names[p->nnames].label = strndup(label, len)))
      oom();
   p->names[p->nnames].total = p->names[p->nnames].stamp = 0;
   p->byname[i] = p->nnames + 1;
   return p->nnames++;
}

/* the label (owl load) ends the code of a definition with: its bytes, their count in 2 bytes and
   FF FE 50 46 → its length, or -1 when code has none */
static long trailer(const word *code, const char **label) {
   static const byte magic[] = { 0xff, 0xfe, 0x50, 0x46 };
   const byte *b = (const byte *)code + W;
   size_t n = payl_len(*code), len;
   if (n < 6 || memcmp(b + n - 4, magic, 4))
      return -1;
   len = b[n - 6] | (size_t)b[n - 5] << 8;
   if (len + 6 > n)
      return -1;
   for (size_t i = n - 6 - len; i < n - 6; i++)
      if (b[i] < 0x20)
         return -1;
   *label = (const char *)b + n - 6 - len;
   return len;
}

/* code's own entry, named by its label if it has one; valid until the next call */
static struct entry *code_entry(struct prof *p, const word *code) {
   struct entry *e = entry(p, code_key(code), payl_len(*code));
   const char *label;
   long len;
   if (e->name < 0 && (len = trailer(code, &label)) >= 0)
      e->name = add_name(p, label, len), e->labelled = 1;
   return e;
}

/* where a sample of code run by callable counts: its label's, else its procedure's when that is
   named, else its code's */
static struct entry *running(struct prof *p, const word *code, word callable) {
   word proc = proc_of(callable);
   struct entry *e = code_entry(p, code);
   if (!e->labelled && proc && code_of(proc) == code) {
      struct entry *pe = find(p, proc_key(proc));
      if (pe && pe->name >= 0)
         return pe;
   }
   return e;
}

/* delivered to the thread whose CPU timer ticked */
static void on_tick(int sig) {
   (void)sig;
   prof_tick++;
}

/* v's profile, with a timer of this thread's CPU time unless one ticks for a VM it runs v in, as a
   par-map run with no threads does */
static struct prof *new_prof(struct vm *v) {
   struct prof *p = calloc(1, sizeof *p);
   struct sigevent ev = { .sigev_notify = SIGEV_THREAD_ID, .sigev_signo = SIGPROF };
   struct itimerspec every = { { 0, TICK_US * 1000 }, { 0, TICK_US * 1000 } };
   if (!p || !(p->entries = calloc(p->cap = 1 << 14, sizeof *p->entries)))
      oom();
   p->alloc_mark = v->fp - v->memstart;
   v->prof = p;
   if (timed_here)
      return p;
   ev.sigev_notify_thread_id = gettid();
   p->timed = timer_create(CLOCK_THREAD_CPUTIME_ID, &ev, &p->timer) == 0;
   if (p->timed && timer_settime(p->timer, 0, &every, NULL) != 0)
      timer_delete(p->timer), p->timed = 0;
   if (!p->timed)
      fputs("error: YA_PROF: no CPU timer for a thread, it goes unsampled\n", stderr);
   timed_here = p->timed;
   prof_tick = prof_pending = 0;
   return p;
}

static void stop_timer(struct prof *p) {
   if (!p->timed)
      return;
   timer_delete(p->timer);
   p->timed = timed_here = 0;
   prof_tick = prof_pending = 0;
}

static void free_prof(struct prof *p) {
   stop_timer(p);
   prof_pending = 0;
   for (size_t i = 0; i < p->nnames; i++)
      free(p->names[i].label);
   free(p->names), free(p->byname), free(p->entries), free(p->path), free(p);
}

void prof_worker(struct vm *v) {
   if (profile)
      new_prof(v);
}

void prof_merge(struct vm *v) {
   struct prof *w = v->prof, *p = profile;
   if (!w)
      return;
   w->alloc += (v->fp - v->memstart) - w->alloc_mark;
   pthread_mutex_lock(&merging);
   for (size_t i = 0; i < w->nnames; i++)
      p->names[add_name(p, w->names[i].label, strlen(w->names[i].label))].total += w->names[i].total;
   for (size_t i = 0; i < w->cap; i++) {
      struct entry *we = &w->entries[i], *e;
      if (!we->key || (!we->self && !we->total))
         continue;
      int32_t name = we->labelled ? add_name(p, w->names[we->name].label, strlen(w->names[we->name].label)) : -1;
      e = entry(p, we->key, we->bytes);
      if (e->name < 0 && we->labelled)
         e->name = name, e->labelled = 1;
      e->self += we->self;
      e->total += we->total;
   }
   p->samples += w->samples, p->worker_samples += w->samples, p->stacks += w->stacks;
   p->gc_ticks += w->gc_ticks, p->collections += w->collections, p->truncated += w->truncated;
   p->gc_ns += w->gc_ns, p->alloc += w->alloc;
   pthread_mutex_unlock(&merging);
   free_prof(w);
   v->prof = NULL;
}

void prof_start(struct vm *v, const char *path) {
   const char *top = getenv("YA_PROF_TOP");
   struct sigaction sa = { 0 };
   const char *pid = strstr(path, "%p");
   size_t len = strlen(path) + 24;
   struct prof *p;
   sa.sa_handler = on_tick;
   sa.sa_flags = SA_RESTART;
   sigemptyset(&sa.sa_mask);
   sigaction(SIGPROF, &sa, NULL);
   p = new_prof(v);
   if (!(p->path = malloc(len)))
      oom();
   if (pid)
      snprintf(p->path, len, "%.*s%ld%s", (int)(pid - path), path, (long)getpid(), pid + 2);
   else
      memcpy(p->path, path, strlen(path) + 1);
   p->top = top && atol(top) > 0 ? atol(top) : 30;
   clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &p->cpu0);
   profile = p;
}

static void count(struct prof *p, const word *code, word callable, word ticks) {
   struct entry *e = running(p, code, callable);
   if (e->name >= 0 && !e->shared) {
      struct name *n = &p->names[e->name];
      if (n->stamp != p->stamp)
         n->stamp = p->stamp, n->total += ticks;
   } else if (e->stamp != p->stamp) {
      e->stamp = p->stamp;
      e->total += ticks;
   }
}

/* code run by callable and the continuations from cont: the caller of a continuation is the first
   value it closes that is a continuation by contp, which may be a thunk it closes instead */
static void stack(struct prof *p, const word *code, word callable, word cont, word ticks) {
   word last = callable;
   p->stamp++;
   p->stacks += ticks;
   count(p, code, callable, ticks);
   for (uint depth = 0; procp(cont); depth++) {
      const word *k = code_of(cont);
      word n = objsize(V(cont)), next = IFALSE;
      if (depth == DEPTH) {
         p->truncated += ticks;
         break;
      }
      if (!k)
         break;
      if (proc_of(cont) != proc_of(last))
         count(p, k, cont, ticks);
      last = cont;
      for (word i = 2; i < n && next == IFALSE; i++)
         if (contp(G(cont, i)))
            next = G(cont, i);
      cont = next;
   }
}

void prof_take(struct vm *v, const word *code, word callable, word cont) {
   struct prof *p = v->prof;
   int ticks = took();
   if (ticks && p) {
      running(p, code, callable)->self += ticks;
      p->samples += ticks;
      prof_pending += ticks;
   }
   if (cont && prof_pending) {
      stack(p, code, callable, cont, prof_pending);
      prof_pending = 0;
   }
}

/* a tick in a declared C function counts as its own, keyed apart from code by a label key */
void prof_ext(struct vm *v, const char *name) {
   struct prof *p = v->prof;
   char label[96];
   int ticks = took();
   if (!ticks || !p)
      return;
   snprintf(label, sizeof label, "%s (C)", name);
   struct entry *e = entry(p, mix(label_key(label, strlen(label)), 2), 0);
   if (e->name < 0)
      e->name = add_name(p, label, strlen(label)), e->labelled = 1;
   e->self += ticks;
   p->samples += ticks;
   prof_pending += ticks;
}

void prof_collected(struct vm *v, uint64_t t0, size_t used) {
   struct prof *p = v->prof;
   p->collections++;
   p->gc_ns += prof_now() - t0;
   p->alloc += used - p->alloc_mark;
   p->alloc_mark = v->fp - v->memstart;
   p->gc_ticks += took();
}

/* the keys of f, a procedure, closure or bytecode, named name where unnamed → whether its
   procedure's was */
static int name_keys(struct prof *p, word f, int32_t name) {
   const word *code = code_of(f);
   word proc = proc_of(f);
   int fresh = 0;
   struct entry *e;
   if (proc) {
      e = entry(p, proc_key(proc), payl_len(*code));
      if (e->name < 0)
         e->name = name, fresh = 1;
      else if (e->name != name)
         e->shared = 1;
   }
   e = code_entry(p, code);
   if (e->name < 0)
      e->name = name;
   else if (e->name != name && !e->labelled)
      e->shared = 1;
   return fresh;
}

/* the name of f's procedure or code, else -1 */
static int32_t name_of(struct prof *p, word f) {
   const word *code = code_of(f);
   word proc = proc_of(f);
   struct entry *e = proc ? find(p, proc_key(proc)) : NULL;
   if (!e || e->name < 0)
      e = find(p, code_key(code));
   return e ? e->name : -1;
}

/* a procedure unless its procedure is named, bytecode unless its code is */
word prof_name(struct prof *p, const char *label, word value) {
   const word *code = code_of(value);
   word proc = proc_of(value);
   struct entry *e;
   if (!code)
      return IFALSE;
   e = find(p, proc ? proc_key(proc) : code_key(code));
   if (!e || e->name < 0)
      name_keys(p, value, add_name(p, label, strlen(label)));
   return ITRUE;
}

/* the procedures and code in the fields of f, a procedure or closure, and in theirs when unnamed */
static void claim(struct prof *p, word f, int32_t name, uint depth) {
   word n = objsize(V(f));
   int clos = hdr_of(f) == CLOSHDR;
   if (depth == CLAIM_DEPTH)
      return;
   for (word i = clos ? 1 : 2; i < n; i++) {
      word g = G(f, i);
      if (!code_of(g))
         continue;
      /* a closure's own procedure is named with it, its literals not yet */
      if ((name_keys(p, g, name) || (clos && i == 1)) && procp(g))
         claim(p, g, name, depth + 1);
   }
}

word prof_claim(struct prof *p, word value) {
   int32_t name;
   if (!code_of(value) || (name = name_of(p, value)) < 0)
      return IFALSE;
   if (procp(value))
      claim(p, value, name, 0);
   return ITRUE;
}

struct row {
   const char *label;          /* else own */
   word self, total;
   char own[160];
};

static int by_self(const void *a, const void *b) {
   const struct row *x = a, *y = b;
   return x->self != y->self ? (x->self < y->self ? 1 : -1) : x->total != y->total ? (x->total < y->total ? 1 : -1) : 0;
}

static int by_total(const void *a, const void *b) {
   const struct row *x = a, *y = b;
   return x->total != y->total ? (x->total < y->total ? 1 : -1) : x->self != y->self ? (x->self < y->self ? 1 : -1) : 0;
}

static double percent(word n, word of) {
   return of ? 100.0 * n / of : 0;
}

static void table(FILE *out, const char *title, struct row *rows, size_t n, struct prof *p) {
   fprintf(out, "\n%s\n  self%%     self  total%%    total  procedure\n", title);
   for (size_t i = 0; i < n && i < (size_t)p->top && (rows[i].self || rows[i].total); i++)
      fprintf(out, "%6.2f %8lu %6.2f %8lu  %s\n", percent(rows[i].self, p->samples), (unsigned long)rows[i].self,
         percent(rows[i].total, p->stacks), (unsigned long)rows[i].total, rows[i].label ? rows[i].label : rows[i].own);
}

static void report(struct prof *p, FILE *out) {
   struct timespec cpu;
   size_t n = p->nnames, k = 0;
   struct row *rows = calloc(p->nnames + p->n + 1, sizeof *rows);
   word all = p->samples + p->gc_ticks;
   if (!rows)
      oom();
   for (size_t i = 0; i < p->nnames; i++)
      rows[i] = (struct row){ .label = p->names[i].label, .total = p->names[i].total };
   for (size_t i = 0; i < p->cap; i++) {
      struct entry *e = &p->entries[i];
      if (!e->key || (!e->self && !e->total))
         continue;
      if (e->name >= 0 && !e->shared) {
         rows[e->name].self += e->self;
         rows[e->name].total += e->total;
      } else {
         struct row *r = &rows[n + k++];
         if (e->name >= 0)
            snprintf(r->own, sizeof r->own, "%s and others: %u bytes of code they share", p->names[e->name].label, e->bytes);
         else
            snprintf(r->own, sizeof r->own, "#<code %u bytes %016llx>", e->bytes, (unsigned long long)e->key);
         r->self = e->self, r->total = e->total;
      }
   }
   n += k;
   clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &cpu);
   fprintf(out, "# ya-lisp profile: a sample per %d us of CPU time, %.1f s of CPU in all\n", TICK_US,
      (double)(cpu.tv_sec - p->cpu0.tv_sec) + (cpu.tv_nsec - p->cpu0.tv_nsec) / 1e9);
   fprintf(out, "# samples %lu: code %lu (%.1f%%), collections %lu (%.1f%%); in par-map jobs %lu (%.1f%%)\n",
      (unsigned long)all, (unsigned long)p->samples, percent(p->samples, all), (unsigned long)p->gc_ticks,
      percent(p->gc_ticks, all), (unsigned long)p->worker_samples, percent(p->worker_samples, all));
   fprintf(out, "# collections %lu in %.1f ms of CPU; %.1f MiB allocated\n", (unsigned long)p->collections, p->gc_ns / 1e6,
      p->alloc * W / 1048576.0);
   fprintf(out, "# self: of the code samples, the procedure running; total: of %lu stack samples, the procedure\n"
      "# running or a continuation of it pending, %lu cut at %d continuations. Continuations and\n"
      "# lambdas count as the definition they are in; a continuation's caller is guessed\n",
      (unsigned long)p->stacks, (unsigned long)p->truncated, DEPTH);
   qsort(rows, n, sizeof *rows, by_self);
   table(out, "by self", rows, n, p);
   qsort(rows, n, sizeof *rows, by_total);
   table(out, "by total", rows, n, p);
   free(rows);
}

void prof_finish(struct vm *v) {
   struct prof *p = v->prof;
   FILE *out;
   if (!p)
      return;
   stop_timer(p);
   signal(SIGPROF, SIG_IGN);
   p->alloc += (v->fp - v->memstart) - p->alloc_mark;
   out = strcmp(p->path, "-") ? fopen(p->path, "w") : stderr;
   if (out) {
      report(p, out);
      if (out != stderr)
         fclose(out);
   } else {
      fprintf(stderr, "error: YA_PROF: cannot write %s\n", p->path);
   }
   free_prof(p);
   profile = v->prof = NULL;
}
