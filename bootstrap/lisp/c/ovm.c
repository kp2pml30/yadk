/* ya-lisp VM. Built with -DYA_IMAGE='"path.fasl"' it embeds that image, otherwise it loads the image
   named by its first argument */

#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#include "ext.h"
#include "hash.h"
#include "prof.h"
#include "vm.h"

_Static_assert(sizeof(word) == 8, "headers keep sizes up to MAXOBJ only in 64 bits");

#ifdef YA_IMAGE
static const byte heap[] = {
#embed YA_IMAGE
};
#endif

#define SLACK                (1024 * 8) /* words a function body may allocate before the next call */
#define MEMPAD               ((NR + 2) * 8) /* words after memend, for starting a collection */
#define MINGEN               (1024 * 32) /* free words below which a collection is a full one */
/* A full collection leaves half the live words free, at least NURSERY and at most the larger of HEADROOM
   and an eighth of them: past 2 GiB live the heap still grows geometrically */
#define NURSERY              ((intptr_t)(16 << 20) / W) /* words of 16 MiB */
#define HEADROOM             ((intptr_t)(256 << 20) / W) /* words of 256 MiB */
#define INITCELLS            100000
#define allocate(v, size, to) (to = (v)->fp, (v)->fp += size)
#define A0                   R[*ip]
#define A1                   R[ip[1]]
#define A2                   R[ip[2]]
#define A3                   R[ip[3]]
#define A4                   R[ip[4]]
#define A5                   R[ip[5]]
#define NEXT(n)              ip += n; continue
/* a and b may name the registers set here */
#define error(opcode, a, b)  do { word a_ = (word)(a), b_ = (word)(b); R[4] = F(opcode); R[5] = a_; R[6] = b_; goto invoke_mcp; } while (0)
#define assert(exp, val, code) do { if (!(exp)) error(code, val, ITRUE); } while (0)
/* the fixnum operands of a fixnum op, so it never makes a pointer or a userdata; 1 rare branch */
#define NONFIX(x)            (((x) ^ 2) & (31 << TPOS | 3)) /* nonzero unless a fixnum of either sign */
#define FIX1(a, code)        do { if (__builtin_expect(NONFIX(a), 0)) error(code, a, ITRUE); } while (0)
#define NOZERO(x)            (immval(x) ? (x) : F(0)) /* a fixnum result is never -0 */
#define FIX2(a, b, code)     do { if (__builtin_expect(NONFIX(a) | NONFIX(b), 0)) error(code, NONFIX(a) ? (a) : (b), ITRUE); } while (0)

_Thread_local struct vm *cur_vm;

static void oom(void) {
   fputs("error: out of memory\n", stderr);
   exit(1);
}

/*** Garbage Collector, based on "Efficient Garbage Compaction Algorithm" by Johannes Martin (1982) ***/

#define FLAG                 1
#define cont(n)              V((word)(n) & ~FLAG)
#define flag(n)              ((word)(n) ^ FLAG)
#define flagged(n)           ((word)(n) & FLAG)
#define flagged_or_raw(n)    ((word)(n) & (RAWBIT | FLAG))

static __inline__ void rev(word pos) {
   word val = V(pos);
   word next = cont(val);
   V(pos) = next;
   cont(val) = (pos | FLAG) ^ (val & FLAG);
}

static __inline__ word *chase(word *pos) {
   word val = cont(pos);
   while (allocp(val) && flagged(val)) {
      pos = (word *)val;
      val = cont(pos);
   }
   return pos;
}

static void mark(word *pos, word *end, word *genstart) {
   while (pos != end) {
      word val = *pos;
      if (allocp(val) && val >= (word)genstart) {
         if (flagged(val)) {
            pos = (word *)flag(chase((word *)val));
         } else {
            word hdr = V(val);
            rev((word) pos);
            if (!flagged_or_raw(hdr))
               pos = (word *)val + objsize(hdr);
         }
      }
      --pos;
   }
}

static word *compact(word *genstart, word *memend) {
   word *new = genstart;
   word *old = new;
   word *end = memend - 1;
   while (old < end) {
      word val = *old;
      if (flagged(val)) {
         word h;
         *new = val;
         do { /* unthread */
            rev((word) new);
         } while (flagged(*new));
         h = objsize(*new);
         if (old == new) {
            old += h;
            new += h;
         } else {
            while (--h)
               *++new = *++old;
            old++;
            new++;
         }
      } else {
         old += objsize(val);
      }
   }
   return new;
}

static void fix_pointers(word *pos, intptr_t delta) {
   for (;;) {
      word hdr = *pos;
      word n = objsize(hdr);
      if (hdr == 0) /* end marker reached. only dragons beyond this point. */
         return;
      if (rawp(hdr)) {
         pos += n; /* no pointers in raw objects */
      } else {
         for (++pos; --n; ++pos) {
            word val = *pos;
            if (allocp(val))
               *pos = val + delta;
         }
      }
   }
}

/* grow or shrink the heap by words, the live data ending before regs' end marker, → regs moved */
static word *adjust_heap(struct vm *v, word *regs, intptr_t words) {
   word *old = v->memstart;
   word new_words = v->memend - v->memstart + MEMPAD + words; /* MEMPAD is after memend */
   intptr_t delta;
   regs[objsize(*regs)] = 0; /* an invalid header marks the end of live data */
   v->memstart = realloc(v->memstart, new_words * W);
   if (!v->memstart)
      oom();
   delta = (word)v->memstart - (word)old;
   v->memend = v->memstart + new_words - MEMPAD;
   if (delta)
      fix_pointers(v->memstart, delta);
   return (word *)((word)regs + delta);
}

/* collect, then grow the heap to leave more than size free words: regs is the only root, → where it moved */
static word *gc(struct vm *v, word size, word *regs) {
   word *root;
   word *realend = v->memend;
   intptr_t nfree;
   v->collections++;
   v->fp = regs + objsize(*regs);
   root = v->fp + 1;
   *root = (word)regs;
   v->memend = v->fp;
   mark(root, v->fp, v->genstart);
   v->fp = compact(v->genstart, v->memend);
   regs = (word *)*root;
   v->memend = realend;
   nfree = v->memend - regs;
   if (v->genstart == v->memstart) {
      intptr_t heapsize = v->memend - v->memstart;
      v->full++;
      intptr_t nused = heapsize - nfree;
      intptr_t cap = nused / 8 > HEADROOM ? nused / 8 : HEADROOM;
      intptr_t want = nused / 2 < cap ? nused / 2 : cap;
      want = want > NURSERY ? want : NURSERY;
      nfree -= size + MEMPAD; /* what could be cut off */
      if (nfree < want)
         /* grow to leave the request and want free */
         regs = adjust_heap(v, regs, want - nfree + 4096);
      else if (nfree > 3 * want)
         /* shrink halfway to 2 * want free */
         regs = adjust_heap(v, regs, -((nfree - 2 * want) / 2));
      v->genstart = regs; /* always start new generation */
   } else if (nfree < MINGEN || nfree < (intptr_t)(size * 2)) {
      v->genstart = v->memstart; /* start full generation */
      return gc(v, size, regs);
   } else {
      v->genstart = regs; /* start new generation */
   }
   return regs;
}

/* collect with the registers and the running code ob as roots, leaving n free words, → ob moved */
static word *collect(struct vm *v, word *R, word *ob, word n) {
   word *fp = v->fp;
   uint64_t t0 = v->prof ? prof_now() : 0;
   size_t used = fp - v->memstart;
   *fp = make_header(NR + 2, TTUPLE);
   memcpy(fp + 1, R, NR * W);
   fp[NR + 1] = (word)ob;
   v->fp = fp = gc(v, n, fp);
   if (v->prof)
      prof_collected(v, t0, used);
   ob = (word *)fp[NR + 1];
   memcpy(R, fp + 1, NR * W);
   if (v->memend - fp <= (intptr_t)n)
      oom();
   return ob;
}

/*** Objects ***/

static word cons(struct vm *v, word a, word d) {
   word *pair;
   allocate(v, 3, pair);
   pair[0] = PAIRHDR;
   pair[1] = a;
   pair[2] = d;
   return (word)pair;
}

/* a raw object for len bytes, the padding cleared */
static word mkraw(struct vm *v, uint type, word len) {
   word *ob;
   byte *end;
   word hdr = (W + len + W - 1) << FPOS | RAWBIT | make_header(0, type);
   uint pads = -len % W;
   allocate(v, objsize(hdr), ob);
   *ob = hdr;
   end = (byte *)ob + W + len;
   while (pads--)
      *end++ = 0;
   return (word)ob;
}

static word raw_words(word len) {
   return (W + len + W - 1) / W;
}


static int bvecp(word x) {
   return allocp(x) && (V(x) & (RAWBIT | 63 << TPOS)) == (RAWBIT | TBVEC << TPOS);
}

/* the text of a NUL-terminated raw string, or NULL */
static const char *cstring(word s) {
   word hdr = allocp(s) ? V(s) : 0, n = payl_len(hdr);
   if (!rawp(hdr) || !is_type(hdr, TSTRING) || n == 0 || ((byte *)s)[W + n - 1] != 0)
      return NULL;
   return (const char *)s + W;
}

word prim_less(word a, word b) {
   if (immediatep(a))
      return immediatep(b) ? BOOL(a < b) : ITRUE;  /* imm < alloc */
   else
      return immediatep(b) ? IFALSE : BOOL(a < b); /* alloc > imm */
}

/* fields count from 1, bytes of raw objects from 0 */
static word prim_ref(word ob, word pos) {
   word hdr;
   if (immediatep(ob) || !fixnump(pos))
      return IFALSE;
   hdr = V(ob);
   pos = immval(pos);
   if (rawp(hdr))
      return pos < payl_len(hdr) ? F(((byte *)ob)[W + pos]) : IFALSE;
   return pos && pos < objsize(hdr) ? G(ob, pos) : IFALSE;
}

/* a copy of ob with field pos set to val, but not of a procedure; the space is there */
static word prim_set(struct vm *v, word ob, word pos, word val) {
   word *new, size;
   if (immediatep(ob) || !fixnump(pos) || rawp(V(ob)) || is_type(V(ob), TPROC) || is_type(V(ob), TCLOS))
      return IFALSE;
   size = objsize(V(ob));
   pos = immval(pos);
   if (pos == 0 || pos >= size)
      return IFALSE;
   allocate(v, size, new);
   memcpy(new, (word *)ob, size * W);
   new[pos] = val;
   return (word)new;
}

/*** Finite Functions ***/

/* An ff is #false or a node [l k v r] of type TFFB or TFFR, a red-black tree ordered by
   prim_less, which the collector keeps as it keeps the order of objects. Nodes come from user code
   too, so each one is checked before it is read */
#define FFNODE(t)            make_header(5, t)
#define FFDEPTH              128 /* deeper than any balanced tree that fits in memory */
#define FFROOM               (5 * 3 * (FFDEPTH + 1))

static int ffp(word x) {
   return x == IFALSE || (allocp(x) && (V(x) == FFNODE(TFFB) || V(x) == FFNODE(TFFR)));
}

static int ffred(word x) {
   return allocp(x) && V(x) == FFNODE(TFFR);
}

static word ffnode(struct vm *m, uint type, word l, word k, word v, word r) {
   word *n;
   allocate(m, 5, n);
   n[0] = FFNODE(type);
   n[1] = l, n[2] = k, n[3] = v, n[4] = r;
   return (word)n;
}

/* a black node, rebalanced when a red child has a red child (Okasaki) */
static word ffbalance(struct vm *m, word l, word k, word v, word r) {
   word a, b;
   if (ffred(l) && ffred(a = G(l, 1)))
      return ffnode(m, TFFR, ffnode(m, TFFB, G(a, 1), G(a, 2), G(a, 3), G(a, 4)), G(l, 2), G(l, 3), ffnode(m, TFFB, G(l, 4), k, v, r));
   if (ffred(l) && ffred(a = G(l, 4)))
      return ffnode(m, TFFR, ffnode(m, TFFB, G(l, 1), G(l, 2), G(l, 3), G(a, 1)), G(a, 2), G(a, 3), ffnode(m, TFFB, G(a, 4), k, v, r));
   if (ffred(r) && ffred(b = G(r, 1)))
      return ffnode(m, TFFR, ffnode(m, TFFB, l, k, v, G(b, 1)), G(b, 2), G(b, 3), ffnode(m, TFFB, G(b, 4), G(r, 2), G(r, 3), G(r, 4)));
   if (ffred(r) && ffred(b = G(r, 4)))
      return ffnode(m, TFFR, ffnode(m, TFFB, l, k, v, G(r, 1)), G(r, 2), G(r, 3), ffnode(m, TFFB, G(b, 1), G(b, 2), G(b, 3), G(b, 4)));
   return ffnode(m, TFFB, l, k, v, r);
}

/* n with k mapped to v, its root maybe red; 0 for a malformed tree */
static word ffins(struct vm *m, word n, word k, word v, uint depth) {
   word nk, x;
   if (!ffp(n) || depth > FFDEPTH)
      return 0;
   if (n == IFALSE)
      return ffnode(m, TFFR, IFALSE, k, v, IFALSE);
   nk = G(n, 2);
   if (nk == k)
      return ffnode(m, ffred(n) ? TFFR : TFFB, G(n, 1), k, v, G(n, 4));
   if (prim_less(k, nk) == ITRUE) {
      if (!(x = ffins(m, G(n, 1), k, v, depth + 1)))
         return 0;
      return ffred(n) ? ffnode(m, TFFR, x, nk, G(n, 3), G(n, 4)) : ffbalance(m, x, nk, G(n, 3), G(n, 4));
   }
   if (!(x = ffins(m, G(n, 4), k, v, depth + 1)))
      return 0;
   return ffred(n) ? ffnode(m, TFFR, G(n, 1), nk, G(n, 3), x) : ffbalance(m, G(n, 1), nk, G(n, 3), x);
}

/*** System Calls ***/

/* after a failed read or write: whether to try again, waiting for a non-blocking fd */
static int io_retry(int fd, short events) {
   struct pollfd p = { fd, events, 0 };
   if (errno == EINTR)
      return 1;
   if (errno == EAGAIN || errno == EWOULDBLOCK)
      return poll(&p, 1, -1) != -1 || errno == EINTR;
   return 0;
}

static int write_all(int fd, const byte *p, size_t n) {
   while (n) {
      ssize_t done = write(fd, p, n);
      if (done <= 0) {
         if (done == -1 && io_retry(fd, POLLOUT))
            continue;
         return 0;
      }
      p += done;
      n -= done;
   }
   return 1;
}

/* the contents of the file at path in malloc'd memory, at most max bytes, or NULL with *len 0 when
   it cannot be read and past max when it is longer. A FIFO or device could feed it forever: of one
   that is not a regular file at most MAXPAYL bytes are read */
static byte *read_file(const char *path, size_t *len, size_t max) {
   size_t cap = 65536, n = 0;
   byte *buf = malloc(cap);
   int fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
   ssize_t got = -1;
   struct stat st;
   if (!buf)
      oom();
   if (fd != -1 && (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) && max > MAXPAYL)
      max = MAXPAYL;
   if (fd != -1) {
      while ((got = read(fd, buf + n, cap - n)) != 0) {
         if (got == -1) {
            if (io_retry(fd, POLLIN))
               continue;
            break;
         }
         n += got;
         if (n > max)
            break;
         if (n == cap && (buf = realloc(buf, cap *= 2)) == NULL)
            oom();
      }
      close(fd);
   }
   *len = n;
   if (got != 0) {
      free(buf);
      if (n <= max)
         *len = 0;
      return NULL;
   }
   return buf;
}

/* whether chunks is a bytevector or a list of them */
static int chunksp(word chunks) {
   word p;
   for (p = chunks; pairp(p); p = G(p, 2))
      if (!bvecp(G(p, 1)))
         return 0;
   return p == INULL || bvecp(p);
}

/* chunks written one after another, then fd closed */
static int write_chunks(int fd, word chunks) {
   int ok = 1;
   word p;
   for (p = chunks; ok && pairp(p); p = G(p, 2))
      ok = write_all(fd, (byte *)G(p, 1) + W, payl_len(V(G(p, 1))));
   if (ok && bvecp(p))
      ok = write_all(fd, (byte *)p + W, payl_len(V(p)));
   return close(fd) == 0 && ok;
}

/* how: O_TRUNC or O_APPEND */
static word write_file(const char *path, word chunks, int how) {
   int fd;
   if (!chunksp(chunks))
      return IFALSE;
   fd = open(path, O_WRONLY | O_CREAT | how | O_CLOEXEC, 0666);
   return BOOL(fd != -1 && write_chunks(fd, chunks));
}

/* the bytes of the file from after those of path, which exists */
static int append_from(const char *path, const char *from) {
   byte buf[65536];
   ssize_t got = -1;
   int in = open(from, O_RDONLY | O_CLOEXEC), out = open(path, O_WRONLY | O_APPEND | O_CLOEXEC);
   if (in != -1 && out != -1)
      while (((got = read(in, buf, sizeof buf)) > 0 && write_all(out, buf, got)) || (got == -1 && errno == EINTR));
   if (in != -1)
      close(in);
   return out != -1 && close(out) == 0 && got == 0;
}

/* the parent directories of path made where missing */
static int make_parents(char *path) {
   for (char *s = strchr(path + 1, '/'); s; s = strchr(s + 1, '/')) {
      *s = 0;
      int ok = mkdir(path, 0777) == 0 || errno == EEXIST;
      *s = '/';
      if (!ok)
         return 0;
   }
   return 1;
}

/* a new file .tmp.NNNNNNNNNNNNNNNN in tmp's directory, its name written over the X's at name */
static int create_temp(char *tmp, char *name) {
   struct vm *v = cur_vm;
   struct timespec t;
   clock_gettime(CLOCK_REALTIME, &t);
   for (int tries = 0; tries < 100; tries++) {
      uint64_t x = ((uint64_t)getpid() << 40 ^ (uint64_t)t.tv_nsec << 8 ^ (uint64_t)t.tv_sec) + ++v->temp_seq * 0x9e3779b97f4a7c15u;
      snprintf(name, 17, "%016llx", (unsigned long long)x);
      int fd = open(tmp, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0666);
      if (fd != -1 || errno != EEXIST)
         return fd;
   }
   return -1;
}

/* whether write_file_atomic found no space, in any thread: the next sweep of a cache is due */
static _Atomic int disk_full;
static void note_full(void) {
   if (errno == ENOSPC || errno == EDQUOT) disk_full = 1;
}

/* chunks written to a new file in path's directory, renamed over path; missing parent directories are
   made. A process dying or a failure leaves path whole, old or new; a power loss may not (no fsync):
   for a cache, whose readers check what they read */
static word write_file_atomic(const char *path, word chunks) {
   static const char temp[] = ".tmp.XXXXXXXXXXXXXXXX";
   size_t len = strlen(path), dir;
   char *tmp;
   int fd, ok;
   if (!chunksp(chunks) || len == 0 || path[len - 1] == '/')
      return IFALSE;
   for (dir = len; dir && path[dir - 1] != '/'; dir--);
   if ((tmp = malloc(dir + sizeof temp)) == NULL)
      return IFALSE;
   memcpy(tmp, path, dir);
   memcpy(tmp + dir, temp, sizeof temp);
   fd = create_temp(tmp, tmp + dir + 5);
   if (fd == -1 && errno == ENOENT && make_parents(tmp))
      fd = create_temp(tmp, tmp + dir + 5);
   if (fd == -1) {
      note_full();
      free(tmp);
      return IFALSE;
   }
   ok = write_chunks(fd, chunks) && rename(tmp, path) == 0;
   if (!ok) {
      note_full();
      unlink(tmp);
   }
   free(tmp);
   return BOOL(ok);
}

/* c-string chunks → bool: write_file_atomic in a job, for what a par-dag saves */
word par_save(const word *args) {
   const char *path = cstring(args[0]);
   if (!cur_vm->par)
      return ext_fail("not in a par-map worker", IFALSE);
   return path ? write_file_atomic(path, args[1]) : IFALSE;
}

#include "cache-sweep.h"

/* a b → #false if a's bytes sort first, 0 if equal, 1 if after, 2 unless both are raw */
static inline word bytes_compare(word a, word b) {
   if (!allocp(a) || !allocp(b) || !rawp(V(a)) || !rawp(V(b)))
      return F(2);
   size_t na = payl_len(V(a)), nb = payl_len(V(b));
   int c = memcmp((byte *)a + W, (byte *)b + W, na < nb ? na : nb);
   return c < 0 || (!c && na < nb) ? IFALSE : !c && na == nb ? F(0) : F(1);
}

/* Keep infrequent filesystem paths, including cache collection, out of the opcode loop. */
[[gnu::cold, gnu::noinline]] static word prim_sys(word op, word a, word b) {
   const char *path;
   switch (immval(op)) {
      case 4: /* write-file path bvec|(bvec ...) → bool */
         return (path = cstring(a)) ? write_file(path, b, O_TRUNC) : IFALSE;
      case 19: /* append-file path bvec|(bvec ...) → bool */
         return (path = cstring(a)) ? write_file(path, b, O_APPEND) : IFALSE;
      case 20: { /* append-file-from path from → bool */
         const char *from = cstring(b);
         return BOOL((path = cstring(a)) && from && append_from(path, from));
      }
      case 11: /* sweep cache namespaces */
         return (path = cstring(a)) ? sweep_cache(path, b) : IFALSE;
      case 12: /* touch a cache hit path → bool */
         return BOOL((path = cstring(a)) && cache_touch(path));
      case 18: /* hold a cache namespace until its sweep or the end of this process → bool */
         return BOOL((path = cstring(a)) && cache_hold(path));
      case 9: /* write-file-atomic path bvec|(bvec ...) → bool */
         return (path = cstring(a)) ? write_file_atomic(path, b) : IFALSE;
      case 5: /* delete-file path → bool, whether no file is left at path */
         return BOOL((path = cstring(a)) && (unlink(path) == 0 || errno == ENOENT || errno == ENOTDIR));
      case 7: /* write port bvec → bool */
         return BOOL(is_type(a, TPORT) && bvecp(b) && write_all(immval(a), (byte *)b + W, payl_len(V(b))));
      case 8: /* immediate x type → the value of x as an immediate of type, never a userdata */
         return immediatep(a) && !is_type(a, TUSER) && fixnump(b) && immval(b) < 64 && immval(b) != TUSER
            ? make_immediate(immval(a), immval(b)) : IFALSE;
      case 13: /* profiling → bool, whether YA_PROF profiles this run */
         return BOOL(cur_vm->prof);
      case 14: /* profile-name label value → bool */
         return cur_vm->prof && (path = cstring(a)) ? prof_name(cur_vm->prof, path, b) : IFALSE;
      case 15: /* profile-claim value → bool */
         return cur_vm->prof ? prof_claim(cur_vm->prof, a) : IFALSE;
      case 16: /* profile-control op → bool: 0 ends the profile unreported, 1 pauses it, 2 resumes it */
         if (!cur_vm->prof || !fixnump(a) || immval(a) > 2)
            return IFALSE;
         prof_control(cur_vm, immval(a));
         return ITRUE;
      default:
         return IFALSE;
   }
}

/*** Declared C Functions ***/

word ext_cons(word a, word d) {
   return cons(cur_vm, a, d);
}

static word mkstring(struct vm *v, const char *s) {
   size_t len = strlen(s);
   word str = mkraw(v, TSTRING, len);
   memcpy((byte *)str + W, s, len);
   return str;
}

word ext_string(const char *s) {
   return mkstring(cur_vm, s);
}

static word joined_size(word parts) {
   word n = 0;
   for (; pairp(parts); parts = G(parts, 2)) {
      word bv = G(parts, 1);
      if (!bvecp(bv) || payl_len(V(bv)) > MAXPAYL - n)
         return MAXPAYL + 1;
      n += payl_len(V(bv));
   }
   return parts == INULL ? n : MAXPAYL + 1;
}

word bytes_join_room(const word *args) {
   word n = joined_size(args[0]);
   return n <= MAXPAYL ? raw_words(n) : 0;
}

word bytes_join(const word *args) {
   word n = joined_size(args[0]);
   if (n > MAXPAYL)
      return ext_fail("expected bytevectors fitting in one raw object", IFALSE);
   word result = mkraw(cur_vm, TBVEC, n);
   byte *dst = (byte *)result + W;
   for (word p = args[0]; pairp(p); p = G(p, 2)) {
      word bv = G(p, 1), len = payl_len(V(bv));
      memcpy(dst, (byte *)bv + W, len);
      dst += len;
   }
   return result;
}

/* the size of the ASCII string leaves of parts joined, else STRING_JOIN_NONE */
#define STRING_JOIN_LEAF 4096 /* the largest leaf (owl string) makes */
#define STRING_JOIN_NONE (STRING_JOIN_LEAF + 1)
static word ascii_joined_size(word parts) {
   word n = 0;
   for (; pairp(parts); parts = G(parts, 2)) {
      word s = G(parts, 1), len;
      if (!allocp(s) || !rawp(V(s)) || !is_type(V(s), TSTRING) || (len = payl_len(V(s))) > STRING_JOIN_LEAF - n)
         return STRING_JOIN_NONE;
      for (word i = 0; i < len; i++)
         if (((byte *)s + W)[i] >= 0x80)
            return STRING_JOIN_NONE;
      n += len;
   }
   return parts == INULL ? n : STRING_JOIN_NONE;
}

word string_join_room(const word *args) {
   word n = ascii_joined_size(args[0]);
   return n < STRING_JOIN_NONE ? raw_words(n) : 0;
}

/* the 1 leaf joining ASCII string leaves, as (owl string) makes it, else #false */
word string_join(const word *args) {
   word n = ascii_joined_size(args[0]);
   if (n == STRING_JOIN_NONE)
      return IFALSE;
   word result = mkraw(cur_vm, TSTRING, n);
   byte *dst = (byte *)result + W;
   for (word p = args[0]; pairp(p); p = G(p, 2)) {
      word s = G(p, 1), len = payl_len(V(s));
      memcpy(dst, (byte *)s + W, len);
      dst += len;
   }
   return result;
}

word bytes_uint_le(const word *a) {
   word x = a[0], width = immval(a[1]);
   uint64_t value = 0;
   if (width > 8)
      return ext_fail("bytevector-uint-le: width outside 0..8", a[1]);
   if (fixnump(x)) {
      value = immval(x);
   } else {
      /* (owl math integer): positive bignums are low-to-high fixnum digits */
      for (unsigned shift = 0;; shift += FBITS) {
         if (shift >= 64 || !allocp(x) || V(x) != make_header(3, TINTPOS) || !fixnump(G(x, 1)))
            return ext_fail("bytevector-uint-le: expected an unsigned 64-bit integer", a[0]);
         uint64_t digit = immval(G(x, 1));
         if (digit > (UINT64_MAX >> shift))
            return ext_fail("bytevector-uint-le: integer out of range", a[0]);
         value |= digit << shift;
         x = G(x, 2);
         if (x == INULL)
            break;
      }
   }
   if (width < 8 && value >> (8 * width))
      return ext_fail("bytevector-uint-le: integer does not fit width", a[0]);
   word r = mkraw(cur_vm, TBVEC, width);
   for (word i = 0; i < width; i++) {
      ((byte *)r + W)[i] = (byte)value;
      value >>= 8;
   }
   return r;
}

#define UTF8_OVERSIZED (MAXPAYL + 1)
#define UTF8_INVALID (MAXPAYL + 2)

/* Size or encode a string leaf; dispatch nodes are walked in Scheme. */
static word utf8_leaf(word s, byte *dst) {
   if (!allocp(s))
      return UTF8_INVALID;
   word hdr = V(s), bytes = 0;
   int narrow = rawp(hdr) && is_type(hdr, TSTRING);
   if (!narrow && (rawp(hdr) || !is_type(hdr, TSTRINGWIDE)))
      return UTF8_INVALID;
   word count = narrow ? payl_len(hdr) : objsize(hdr) - 1;
   for (word i = 0; i < count; i++) {
      if (!narrow && !fixnump(G(s, i + 1)))
         return UTF8_INVALID;
      word c = narrow ? ((byte *)s + W)[i] : immval(G(s, i + 1));
      if (c > 0x10ffff || (0xd800 <= c && c <= 0xdfff))
         return UTF8_INVALID;
      unsigned n = c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
      if (bytes > MAXPAYL - n)
         return UTF8_OVERSIZED;
      if (dst) {
         for (unsigned j = n - 1; j; --j, c >>= 6)
            dst[j] = (byte)(0x80 | (c & 63));
         dst[0] = (byte)(c | (n == 1 ? 0 : n == 2 ? 0xc0 : n == 3 ? 0xe0 : 0xf0));
         dst += n;
      }
      bytes += n;
   }
   return bytes;
}

word bytes_utf8_room(const word *a) {
   word n = utf8_leaf(a[0], NULL);
   return n <= MAXPAYL ? raw_words(n) : 0;
}

/* #false when not a Unicode string leaf */
word bytes_utf8(const word *a) {
   word n = utf8_leaf(a[0], NULL);
   if (n == UTF8_INVALID)
      return IFALSE;
   if (n == UTF8_OVERSIZED)
      return ext_fail("oversized UTF-8 string leaf", IFALSE);
   word result = mkraw(cur_vm, TBVEC, n);
   utf8_leaf(a[0], (byte *)result + W);
   return result;
}

word ext_raw(uint type, word len) {
   return mkraw(cur_vm, type, len);
}

word *ext_alloc(word words) {
   struct vm *v = cur_vm;
   word *ob;
   allocate(v, words, ob);
   return ob;
}

word ext_fail(const char *error, word culprit) {
   struct vm *v = cur_vm;
   v->error = error;
   v->culprit = culprit;
   return 0;
}

/* entry i → (name arity) | #false */
word ext_describe(const word *args) {
   struct vm *v = cur_vm;
   word i = immval(args[0]);
   return i < nexts ? cons(v, mkstring(v, exts[i].name), cons(v, F(exts[i].arity), INULL)) : IFALSE;
}

static const struct ext *ext_lookup(word key) {
   if (fixnump(key))
      return immval(key) < nexts ? &exts[immval(key)] : NULL;
   if (allocp(key) && rawp(V(key)) && is_type(V(key), TSTRING)) {
      size_t n = payl_len(V(key));
      for (uint i = 0; i < nexts; i++)
         if (strlen(exts[i].name) == n && !memcmp(exts[i].name, (byte *)key + W, n))
            return &exts[i];
   }
   return NULL;
}

static int ext_kind(byte kind, word x) {
   if (kind == K_ANY)
      return 1;
   if (kind == K_FIX)
      return fixnump(x);
   if (kind == K_STATE)
      return pairp(x) && udp(G(x, 1), TAG_STORE) && fixnump(G(x, 2));
   if (kind == K_LIST) {
      while (pairp(x))
         x = G(x, 2);
      return x == INULL;
   }
   return udp(x, kind - K_UD);
}

/* (ext id a b c) → the result, or 0 with msg the error and *culprit its value */
static word ext_call(struct vm *v, const struct ext *e, const word *args, char *msg, size_t len, word *culprit) {
   for (uint i = 0; i < e->arity; i++) {
      byte k = e->kinds[i];
      if (!ext_kind(k, args[i])) {
         snprintf(msg, len, "%s: argument %u is not %s%s", e->name, i + 1, k == K_FIX ? "a fixnum" : k == K_LIST ? "a list" : k == K_STATE ? "a store state" : "a ",
            k >= K_UD ? ext_tags[k - K_UD] : "");
         *culprit = args[i];
         return 0;
      }
   }
   word res = e->fn(args);
   if (!res) {
      snprintf(msg, len, "%s: %s", e->name, v->error);
      *culprit = v->culprit;
   }
   return res;
}

/*** The Interpreter ***/

/* → the exit status */
static int vm(struct vm *v, word *ob, word arg) {
   byte *ip;
   uint acc, op;
   word R[NR];

   static const uint16_t load_imms[] = { F(0), INULL, ITRUE, IFALSE };

#define ROOM(n) do { \
      if (v->memend - v->fp <= (intptr_t)((n) + SLACK)) { \
         size_t at = ip - (byte *)ob; \
         ob = collect(v, R, ob, (n) + SLACK); \
         ip = (byte *)ob + at; \
      } } while (0)

   for (acc = 1; acc != NR; ++acc)
      R[acc] = INULL;
   R[0] = IFALSE;
   R[3] = IHALT;
   R[4] = arg;
   acc = 2; /* boot always calls with 2 args */

apply: /* apply something at ob to values in regs */
   if (allocp(ob)) {
      word hdr = *ob & HDRINFO;
      if (hdr == make_header(0, TPROC)) {
         R[1] = (word)ob;
         ob = (word *)ob[1];
      } else if (hdr == make_header(0, TCLOS)) {
         R[1] = (word)ob;
         ob = (word *)ob[1];
         if (allocp(ob)) {
            R[2] = (word)ob;
            ob = (word *)ob[1];
         }
      }
      if (immediatep(ob) || (*ob & HDRINFO) != (RAWBIT | make_header(0, TBYTECODE)))
         error(259, ob, INULL);
      ip = (byte *)ob + W;
   } else if ((word)ob == IHALT) {
      /* the final continuation: tell the runtime, if there is one, that the program is done */
      ob = (word *)R[0];
      if (allocp(ob)) {
         R[0] = IFALSE;
         R[4] = R[3];
         R[3] = F(2);
         R[5] = IFALSE;
         R[6] = IFALSE;
         acc = 4;
         goto apply;
      }
      return fixnump(R[3]) && immval(R[3]) < 128 ? immval(R[3]) : 127;
   } else {
      word *args;
      allocate(v, acc + 1, args);
      *args = make_header(acc + 1, TTUPLE);
      memcpy(args + 1, R + 3, acc * W); /* first arg at R3 */
      error(0, ob, args); /* not callable */
   }

   ROOM(0);
   for (;;) {
      op = *ip++;
      switch (op & 63) {
      case 1: /* refi a p t: Rt = Ra[p], loading from a closure */
         A2 = G(A0, ip[1]);
         NEXT(3);
      case 3: /* goto f nargs */
         if (__builtin_expect(prof_tick, 0))
            prof_goto(v, ob, R[1], A0, R[3]);
         ob = (word *)A0;
         acc = ip[1];
         goto apply;
      case 5: /* mov2 from1 to1 from2 to2 */
         A1 = A0;
         A3 = A2;
         NEXT(4);
      case 6: { /* clos size [r] o e1 .. en t: opcodes 134, 6, 198, 70 */
         word size = *ip++, tmp;
         word *clos;
         tmp = R[op & 64 ? 1 : *ip++];
         allocate(v, size, clos);
         *clos = make_header(size, (op >> 7) + TPROC);
         clos[1] = G(tmp, *ip++);
         for (tmp = 2; tmp != size; ++tmp)
            clos[tmp] = R[*ip++];
         R[*ip++] = (word)clos;
         NEXT(0); }
      case 7: /* eq? a b r */
         A2 = BOOL(A0 == A1);
         NEXT(3);
      case 8: /* jeq a b lo hi */
         if (A0 == A1)
            ip += ip[3] << 8 | ip[2];
         NEXT(4);
      case 9: /* move from to */
         A1 = A0;
         NEXT(2);
      case 10: /* ldfix n to, encoding: nnnnnnnn nsoooooo (num-1/sign/op) */
         A1 = ((hval)*ip << 9) + (op << 1) + F(1) - 20;
         NEXT(2);
      case 11: { /* ffget ff key default r */
         word n = A0;
         for (uint depth = 0; n != IFALSE; depth++) {
            if (!ffp(n) || depth > FFDEPTH)
               error(11, A0, A1);
            if (G(n, 2) == A1)
               break;
            n = prim_less(A1, G(n, 2)) == ITRUE ? G(n, 1) : G(n, 4);
         }
         A3 = n == IFALSE ? A2 : G(n, 3);
         NEXT(4); }
      case 12: { /* ffput ff key value r */
         word n;
         ROOM(FFROOM);
         if (!(n = ffins(v, A0, A1, A2, 0)))
            error(12, A0, A1);
         V(n) = FFNODE(TFFB); /* a new root */
         A3 = n;
         NEXT(4); }
      case 14: { /* fxadd? a b r: a + b if both are nonnegative fixnums and it is one, else #false */
         word a = A0, b = A1;
         hval s = immval(a) + immval(b);
         A2 = fixnump(a) && fixnump(b) && s <= FMAX ? F(s) : IFALSE;
         NEXT(3); }
      case 17: { /* fxsub? a b r: a - b if both are nonnegative fixnums and a >= b, else #false */
         word a = A0, b = A1;
         A2 = fixnump(a) && fixnump(b) && a >= b ? F(immval(a) - immval(b)) : IFALSE;
         NEXT(3); }
      case 19: { /* fxlt? a b r: a < b if both are nonnegative fixnums, else () */
         word a = A0, b = A1;
         A2 = fixnump(a) && fixnump(b) ? BOOL(a < b) : INULL;
         NEXT(3); }
      case 20: { /* fxeq? a b r: a = b if both are fixnums, else () */
         word a = A0, b = A1;
         A2 = NONFIX(a) | NONFIX(b) ? INULL : BOOL(a == b);
         NEXT(3); }
      case 25: /* pair? a r */
         A1 = BOOL(pairp(A0));
         NEXT(2);
      case 13: /* ldi{2bit what} [to] */
         A0 = load_imms[op >> 6];
         NEXT(1);
      case 15: { /* type o r */
         word x = A0;
         if (allocp(x))
            x = V(x);
         A1 = F(x >> TPOS & 63);
         NEXT(2); }
      case 16: /* jeqi[which] a lo hi */
         if (A0 == load_imms[op >> 6])
            ip += ip[2] << 8 | ip[1];
         NEXT(3);
      case 18: /* fxand a b r */
         FIX2(A0, A1, op);
         A2 = NOZERO(A0 & A1);
         NEXT(3);
      case 21: { /* fx- a b r u, signs ignored */
         hval r;
         FIX2(A0, A1, op);
         r = immval(A0) - immval(A1);
         A3 = F(r >> FBITS & 1);
         A2 = F(r);
         NEXT(4); }
      case 22: { /* fx+ a b r o, signs ignored */
         hval r;
         FIX2(A0, A1, op);
         r = immval(A0) + immval(A1);
         A3 = F(r >> FBITS);
         A2 = F(r);
         NEXT(4); }
      case 23: { /* mkt t s f1 .. fs r */
         word t = *ip++;
         word s = *ip++ + 1; /* the argument is n-1 to allow making a 256-tuple with 255, and avoid 0-tuples */
         word *tuple;
         uint p;
         allocate(v, s + 1, tuple);
         *tuple = make_header(s + 1, t);
         for (p = 0; p != s; ++p)
            tuple[p + 1] = R[ip[p]];
         R[ip[p]] = (word)tuple;
         NEXT(s + 1); }
      case 24: /* ret val == implicit call r3 with 1 arg */
         if (__builtin_expect(prof_tick, 0))
            prof_ret(v, ob, R[1], R[3]);
         ob = (word *)R[3];
         R[3] = A0;
         acc = 1;
         goto apply;
      case 26: { /* fxqr ah al b qh ql r, int48 / int24 → int48 and the remainder, as fixnums */
         uint64_t a, q;
         hval b;
         FIX2(A0, A1, op);
         FIX1(A2, op);
         a = (uint64_t)immval(A0) << FBITS | immval(A1);
         b = immval(A2);
         assert(b != 0, A2, op);
         q = a / b;
         A3 = F(q >> FBITS);
         A4 = F(q);
         A5 = F(a - q * b);
         NEXT(6); }
      case 27: /* sys cont op arg1 arg2: a request to the runtime */
         ob = (word *)R[0];
         R[0] = IFALSE;
         R[3] = A1;
         R[4] = A0;
         R[5] = A2;
         R[6] = A3;
         acc = 4;
         goto apply;
      case 28: { /* sizeb obj to: bytes of a raw object | #f */
         word x = A0;
         A1 = allocp(x) && rawp(V(x)) ? F(payl_len(V(x))) : IFALSE;
         NEXT(2); }
      case 29: /* fxior a b r */
         FIX2(A0, A1, op);
         A2 = A0 | A1;
         NEXT(3);
      case 32: { /* bind tuple n r1 .. rn */
         word *tuple = (word *)R[*ip++];
         word pos = 1, n = *ip++ + 1;
         if (!(allocp(tuple) && !rawp(*tuple) && objsize(*tuple) == n))
            error(32, tuple, F(n - 1));
         while (--n)
            R[*ip++] = tuple[pos++];
         NEXT(0); }
      case 33: /* fxxor a b r, taking the sign of a */
         FIX2(A0, A1, op);
         A2 = NOZERO(A0 ^ (FMAX << IPOS & A1));
         NEXT(3);
      case 35: { /* listuple type size lst to */
         word type = immval(A0), size = immval(A1) + 1, *lst, *tuple, p;
         assert(fixnump(A0) && type < 64, A0, 35);
         assert(fixnump(A1) && size < MAXOBJ, A1, 35);
         for (p = 1, lst = (word *)A2; p != size; ++p, lst = (word *)lst[2])
            assert(pairp(lst), A2, 35);
         ROOM(size);
         allocate(v, size, tuple);
         *tuple = make_header(size, type);
         for (p = 1, lst = (word *)A2; p != size; ++p, lst = (word *)lst[2])
            tuple[p] = lst[1];
         A3 = (word)tuple;
         NEXT(4); }
      case 36: /* size obj to: words with the header | #f for an immediate */
         A1 = immediatep(A0) ? IFALSE : F(objsize(V(A0)));
         NEXT(2);
      case 39: { /* fx* a b l h */
         uint64_t res;
         FIX2(A0, A1, op);
         res = (uint64_t)immval(A0) * immval(A1);
         A3 = F(res >> FBITS);
         A2 = F(res);
         NEXT(4); }
      case 41: /* car a r, or cdr d r */
         assert(pairp(A0), A0, op);
         A1 = G(A0, op >> 6);
         NEXT(2);
      case 44: /* less a b r */
         A2 = prim_less(A0, A1);
         NEXT(3);
      case 45: /* set t o v r */
         if (allocp(A0))
            ROOM(objsize(V(A0)));
         A3 = prim_set(v, A0, A1, A2);
         NEXT(4);
      case 47: /* ref t o r */
         A2 = prim_ref(A0, A1);
         NEXT(3);
      case 50: /* run thunk: call it with this continuation as the one system calls and errors go to */
         ob = (word *)A0;
         R[0] = R[3];
         R[3] = IHALT;
         acc = 1;
         goto apply;
      case 51: /* cons a b r */
         A2 = cons(v, A0, A1);
         NEXT(3);
      case 57: { /* var-args n: collect the arguments past n in a list */
         uint needed = *ip;
         word tail;
         if (acc < needed) {
            word *t;
            allocate(v, 4, t);
            t[0] = make_header(4, TTUPLE);
            t[1] = F(needed);
            t[2] = F(acc);
            t[3] = R[1];
            error(57, ob, t);
         }
         for (tail = INULL; acc > needed; --acc)
            tail = cons(v, R[acc + 2], tail);
         R[acc + 3] = tail;
         NEXT(1); }
      case 58: { /* fx>> x n hi lo */
         hval x, n;
         FIX2(A0, A1, op);
         x = immval(A0);
         n = immval(A1);
         assert(n <= FBITS, A1, op);
         A2 = F(x >> n);
         A3 = F(x << (FBITS - n));
         NEXT(4); }
      case 59: { /* lraw lst type r: a raw object of the bytes in lst */
         word type = immval(A1), len = 0, *lst, raw;
         byte *pos;
         assert(fixnump(A1) && type < 64, A1, 59);
         for (lst = (word *)A0; pairp(lst) && bytep(lst[1]) && len <= MAXPAYL; lst = (word *)lst[2])
            len++;
         if ((word)lst != INULL || len > MAXPAYL) {
            A2 = IFALSE;
            NEXT(3);
         }
         ROOM(raw_words(len));
         raw = mkraw(v, type, len);
         pos = (byte *)raw + W;
         for (lst = (word *)A0; (word)lst != INULL; lst = (word *)lst[2])
            *pos++ = immval(lst[1]);
         A2 = raw;
         NEXT(3); }
      case 60: /* arity n */
         if (acc == *ip) {
            NEXT(1);
         } else {
            word *t;
            /* [func desired-arity given-arity a0 .. an] */
            allocate(v, acc + 6, t);
            *t = make_header(acc + 6, TTUPLE);
            t[1] = F(*ip);
            t[2] = F(acc);
            memcpy(t + 3, R, (acc + 3) * W);
            error(60, ob, t);
         }
      case 62: { /* ext id a b c r: declared C function id, see ext.h */
         char msg[160];
         word res, culprit = A0, room;
         const struct ext *e = ext_lookup(A0);
         assert(e, A0, 62);
         room = e->room;
         if (e->room_of)
            room += e->room_of((word[]){ A1, A2, A3 });
         ROOM(room + sizeof msg / W + 2);
         res = ext_call(v, e, (word[]){ A1, A2, A3 }, msg, sizeof msg, &culprit);
         if (__builtin_expect(prof_tick, 0))
            prof_ext(v, e->name);
         if (!res)
            error(62, mkstring(v, msg), culprit);
         A4 = res;
         NEXT(5); }
      case 63: /* sys-prim op a b c r */
         if (A0 == F(17)) { /* bytes-compare, hot in interning: no effect, so jobs may call it too */
            A4 = bytes_compare(A1, A2);
            NEXT(5);
         }
         if (v->par && A0 != F(7) && A0 != F(8)) { /* a par-map job has no effects but writing to a port */
            ROOM(8);
            error(62, mkstring(v, "par-map: a system call in a job"), A0);
         }
         if (A0 == F(3)) { /* read-file path chunk|#f → bvec | (bvec ...) | #f | #t when longer than MAXPAYL */
            const char *path = cstring(A1);
            size_t len = 0, chunk = fixnump(A2) && immval(A2) > 0 ? immval(A2) : 0;
            byte *data = path ? read_file(path, &len, chunk ? SIZE_MAX : MAXPAYL) : NULL;
            if (data && chunk) { /* chunks of chunk bytes but the last, 1 empty chunk for an empty file */
               size_t k = len ? (len + chunk - 1) / chunk : 1, last = len - (k - 1) * chunk;
               word res = INULL;
               ROOM(len / W + k * (3 + 2));
               while (k--) {
                  size_t n = res == INULL ? last : chunk;
                  word bv = mkraw(v, TBVEC, n);
                  memcpy((byte *)bv + W, data + k * chunk, n);
                  res = cons(v, bv, res);
               }
               free(data);
               A4 = res;
            } else if (data) {
               ROOM(raw_words(len));
               A4 = mkraw(v, TBVEC, len);
               memcpy((byte *)A4 + W, data, len);
               free(data);
            } else {
               A4 = BOOL(len);
            }
         } else if (A0 == F(10)) { /* getenv name → string | #f, for the runtime */
            const char *name = cstring(A1), *value = name ? getenv(name) : NULL;
            size_t len = value ? strlen(value) : 0;
            if (value && len <= MAXPAYL) {
               ROOM(raw_words(len));
               A4 = mkraw(v, TSTRING, len);
               memcpy((byte *)A4 + W, value, len);
            } else {
               A4 = IFALSE;
            }
         } else if (A0 == F(6)) { /* exit status: the VM ends */
            return immval(A1) & 255;
         } else {
            A4 = prim_sys(A0, A1, A2);
         }
         NEXT(5);
      default:
         error(256, F(op), IFALSE); /* report unimplemented opcode */
      }
   }

invoke_mcp: /* R4-R6 set, set R3=cont and R4=syscall and call mcp */
   ob = (word *)R[0];
   R[0] = IFALSE;
   R[3] = F(3);
   if (allocp(ob)) {
      acc = 4;
      goto apply;
   }
   return 127; /* no mcp to handle error (fail in it?), so nonzero exit */
}

/*** Loading the Image ***/

static word get_nat(struct vm *v) {
   word result = 0;
   word new, i;
   do {
      i = *v->hp++;
      new = result << 7;
      if (result != new >> 7)
         exit(9); /* overflow kills */
      result = new + (i & 127);
   } while (i & 128);
   return result;
}

static void get_field(struct vm *v, word *ptrs, int pos) {
   if (0 == *v->hp) {
      byte type;
      v->hp++;
      type = *v->hp++;
      *v->fp++ = make_immediate(get_nat(v), type);
   } else {
      word diff = get_nat(v);
      if (ptrs != NULL)
         *v->fp++ = ptrs[pos - diff];
   }
}

static void get_obj(struct vm *v, word *ptrs, int me) {
   uint type;
   word size;
   if (ptrs != NULL)
      ptrs[me] = (word)v->fp;
   switch (*v->hp++) {
      case 1:
         type = *v->hp++;
         size = get_nat(v);
         *v->fp++ = make_header(size + 1, type); /* +1 to include header in size */
         while (size--)
            get_field(v, ptrs, me);
         break;
      case 2: {
         type = *v->hp++ & 31; /* low 5 bits, the others are pads */
         size = get_nat(v);
         memcpy((word *)mkraw(v, type, size) + 1, v->hp, size);
         v->hp += size;
         break;
      }
      default:
         exit(42);
   }
}

/* dry run fasl decode - just compute sizes */
static void get_obj_metrics(struct vm *v, word *rwords, word *rnobjs) {
   word size;
   switch (*v->hp++) {
      case 1:
         v->hp++;
         size = get_nat(v);
         *rnobjs += 1;
         *rwords += size;
         while (size--) {
            if (0 == *v->hp)
               v->hp += 2;
            get_nat(v);
         }
         break;
      case 2:
         v->hp++;
         size = get_nat(v);
         *rnobjs += 1;
         *rwords += raw_words(size);
         v->hp += size;
         break;
      default:
         exit(42);
   }
}

/* count number of objects and measure heap size */
static void heap_metrics(struct vm *v, word *rwords, word *rnobjs) {
   const byte *hp_start = v->hp;
   while (*v->hp != 0)
      get_obj_metrics(v, rwords, rnobjs);
   v->hp = hp_start;
}

static word *decode_fasl(struct vm *v, word nobjs) {
   word *ptrs;
   word *entry;
   word pos;
   allocate(v, nobjs + 1, ptrs);
   for (pos = 0; pos != nobjs; ++pos) {
      if (v->fp >= v->memend) /* bug */
         exit(1);
      get_obj(v, ptrs, pos);
   }
   entry = (word *)ptrs[pos - 1];
   *ptrs = make_header(nobjs + 1, 0) | RAWBIT;
   return entry;
}

static void setup(struct vm *v, word nwords, word nobjs) {
   nwords += nobjs + INITCELLS;
   v->memstart = v->genstart = v->fp = malloc((nwords + MEMPAD) * W);
   if (v->memstart == NULL)
      oom();
   v->memend = v->memstart + nwords - MEMPAD;
}

/* the arguments as a list of raw strings, in the room setup left */
static word args_list(struct vm *v, int nargs, char **argv) {
   word args = INULL;
   while (nargs--) {
      size_t len = strlen(argv[nargs]);
      word s = mkraw(v, TSTRING, len);
      memcpy((byte *)s + W, argv[nargs], len);
      args = cons(v, s, args);
   }
   return args;
}

struct vm *vm_new(const byte *image, size_t len, int nargs, char **argv) {
   struct vm *v = calloc(1, sizeof *v);
   word nobjs = 0, nwords = 0;
   const byte *end = image + len;
   if (!v)
      oom();
   if (image != end && *image == '#')
      while (image != end && *image++ != '\n');
   image_hash_init(v->image_hash, image, end - image);
   v->hp = image;
   heap_metrics(v, &nwords, &nobjs);
   for (int i = 0; i < nargs; i++)
      nwords += raw_words(strlen(argv[i])) + 3;
   setup(v, nwords + nobjs + 1, nobjs); /* decode_fasl's table of the objects too */
   v->entry = decode_fasl(v, nobjs);
   v->hp = NULL;
   v->args = args_list(v, nargs, argv);
   return v;
}

int vm_run(struct vm *v) {
   struct vm *outer = cur_vm;
   int status;
   cur_vm = v;
   status = vm(v, v->entry, v->args);
   cur_vm = outer;
   v->entry = NULL;
   return status;
}

void vm_free(struct vm *v) {
   if (!v)
      return;
   free(v->memstart);
   stores_free(v);
   free(v->enc.bytes), free(v->enc.path);
   free(v->made.objs);
   free(v->dec.data), free(v->dec.nodes), free(v->dec.tables);
   par_free(v->ran);
   free(v);
}

const byte *vm_embedded_image(size_t *len) {
#ifdef YA_IMAGE
   *len = sizeof heap;
   return heap;
#else
   *len = 0;
   return NULL;
#endif
}

#ifndef YA_LISP_NO_MAIN
/* runs the embedded image, or without one the image named by the first argument, which is then
   dropped */
int main(int nargs, char **argv) {
   const byte *image;
   byte *file = NULL;
   const char *prof;
   size_t len;
   struct vm *v;
   int status;

   signal(SIGPIPE, SIG_IGN); /* a write to a closed pipe fails instead of ending the process */
   if (!(image = vm_embedded_image(&len))) {
      if (nargs < 2 || (file = read_file(argv[1], &len, SIZE_MAX)) == NULL || len == 0)
         return 1;
      image = file;
      ++argv;
      --nargs;
   }
   for (int i = 0; i < nargs; i++) {
      if (strlen(argv[i]) > MAXPAYL) {
         fputs("error: argument too long\n", stderr);
         return 1;
      }
   }
   v = vm_new(image, len, nargs, argv);
   free(file);
   if ((prof = getenv("YA_PROF")) && *prof)
      prof_start(v, prof);
   status = vm_run(v);
   prof_finish(v);
   vm_free(v);
   return status;
}
#endif
