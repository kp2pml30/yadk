/* Best-effort collection of named cache namespaces. Never follow links inside the cache. */
#include <dirent.h>
#include <sys/file.h>
#include <sys/statvfs.h>

struct cache_file {
   int root;
   char prefix[6], name[53];
   off_t bytes;
   struct timespec used;
};
struct cache_files {
   struct cache_file *v;
   size_t n, cap;
   uint64_t bytes;
};

static int cache_dir(int parent, const char *name) {
   return openat(parent, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
}
/* An entry's mtime is its last use: a hit sets it, at most hourly. Reads never move it, whatever the mount's atime policy */
static int cache_touch(const char *path) {
   struct stat st;
   if (fstatat(AT_FDCWD, path, &st, AT_SYMLINK_NOFOLLOW) || !S_ISREG(st.st_mode)) return 0;
   if (difftime(time(NULL), st.st_mtime) < 3600) return 1;
   return !utimensat(AT_FDCWD, path, (struct timespec[2]){{.tv_nsec = UTIME_OMIT}, {.tv_nsec = UTIME_NOW}}, AT_SYMLINK_NOFOLLOW);
}
static int cache_hash_name(const char *s, size_t n) {
   return strlen(s) == n && strspn(s, "0123456789abcdefghjkmnpqrstvwxyz") == n;
}
static void cache_scan(struct cache_files *fs, int root, int fd, char prefix[6], int depth) {
   DIR *dir = fdopendir(fd);
   if (!dir) { close(fd); return; }
   struct dirent *e;
   while ((e = readdir(dir))) {
      const char *s = e->d_name;
      if (depth < 2 && cache_hash_name(s, 2)) {
         int sub = cache_dir(fd, s);
         if (sub >= 0) {
            memcpy(prefix + depth * 3, s, 3);
            cache_scan(fs, root, sub, prefix, depth + 1);
         }
         continue;
      }
      int temp = strlen(s) == 21 && !strncmp(s, ".tmp.", 5) && strspn(s + 5, "0123456789abcdef") == 16;
      if (!temp && !(depth == 0 && cache_hash_name(s, 52)) && !(depth == 2 && cache_hash_name(s, 48))) continue;
      struct stat st;
      if (fstatat(fd, s, &st, AT_SYMLINK_NOFOLLOW) || !S_ISREG(st.st_mode)) continue;
      if (temp) {
         if (difftime(time(NULL), st.st_mtime) > 86400) unlinkat(fd, s, 0);
         continue;
      }
      if (fs->n == fs->cap) {
         size_t cap = fs->cap ? 2 * fs->cap : 64;
         struct cache_file *p = cap > fs->cap && cap <= SIZE_MAX / sizeof(*p) ? realloc(fs->v, cap * sizeof(*p)) : NULL;
         if (!p) break;
         fs->cap = cap;
         fs->v = p;
      }
      struct cache_file *f = &fs->v[fs->n++];
      *f = (struct cache_file){.root = root, .bytes = st.st_size, .used = st.st_mtim};
      if (depth) memcpy(f->prefix, prefix, 6);
      strcpy(f->name, s);
      fs->bytes += st.st_size;
   }
   closedir(dir);
}
static int cache_oldest(const void *a, const void *b) {
   struct timespec x = ((const struct cache_file *)a)->used, y = ((const struct cache_file *)b)->used;
   if (x.tv_sec != y.tv_sec) return (x.tv_sec > y.tv_sec) - (x.tv_sec < y.tv_sec);
   return (x.tv_nsec > y.tv_nsec) - (x.tv_nsec < y.tv_nsec);
}
/* Each collector's first namespace owns its state: budget, runs since the last sweep, when that ended, 0 for one that did not.
   A sweep is due 16 runs and 10 minutes after it, 1 minute on a full disk, and at once for a new budget or no state. It holds a
   lock on root until that is closed; beside it none is due. *mark is the file of the state, for cache_swept. */
static int cache_sweep_due(int root, uint64_t limit, int *mark) {
   uint64_t state[3] = {0};
   int fd = openat(root, ".sweep-count", O_RDWR | O_CREAT | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK, 0600);
   if (fd < 0) return 1;
   struct stat st;
   if (fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_nlink != 1) { close(fd); return 1; }
   if (flock(fd, LOCK_EX)) { close(fd); return 1; }
   /* 2 words are enough: a ya-lisp that keeps no time may share the file */
   int same = pread(fd, state, sizeof state, 0) >= (ssize_t)(2 * sizeof *state) && state[0] == limit;
   /* a clock set back makes this huge */
   uint64_t age = time(NULL) - state[2];
   state[1]++;
   int due = !same || (disk_full && age >= 60) || (state[1] >= 16 && age >= 600);
   if (due && flock(root, LOCK_EX | LOCK_NB) && errno == EWOULDBLOCK) { close(fd); return 0; }
   state[0] = limit;
   if (due) state[1] = state[2] = 0;
   int written = pwrite(fd, state, sizeof state, 0) == sizeof state;
   flock(fd, LOCK_UN);
   if (due && written) *mark = fd;
   else close(fd);
   return due || !written;
}
static void cache_swept(int mark) {
   uint64_t now = time(NULL);
   if (!flock(mark, LOCK_EX)) (void)!pwrite(mark, &now, sizeof now, 2 * sizeof now);
   close(mark);
}
/* The processes that hold a namespace share a lock on its .live, whose mtime is no later than the start of the oldest.
   The lock ends with its process, however that ends. */
static int cache_held = -1;
static int cache_hold(const char *dir) {
   size_t len = strlen(dir);
   char *live = malloc(len + sizeof "/.live");
   if (!live) return 0;
   memcpy(live, dir, len);
   memcpy(live + len, "/.live", sizeof "/.live");
   int fd = make_parents(live) ? open(live, O_RDWR | O_CREAT | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK, 0600) : -1;
   free(live);
   if (fd < 0) return 0;
   if (!flock(fd, LOCK_EX | LOCK_NB)) futimens(fd, NULL);
   /* waits for a sweep that deletes */
   if (flock(fd, LOCK_SH)) { close(fd); return 0; }
   if (cache_held >= 0) close(cache_held);
   cache_held = fd;
   return 1;
}
/* → the time from which another process may hold what was used, 0 when none holds root; *lock keeps new ones out until closed */
static time_t cache_live(int root, int *lock) {
   struct stat st;
   *lock = openat(root, ".live", O_RDWR | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
   if (*lock < 0 || !flock(*lock, LOCK_EX | LOCK_NB)) return 0;
   /* a hit within the hour of its last use does not touch the entry */
   return fstat(*lock, &st) ? 1 : st.st_mtime - 3600;
}
/* 1/4 of what the disk of dir has for a cache, what it takes now included, but at most 32 GiB */
static uint64_t cache_share(int dir, uint64_t used) {
   const uint64_t most = (uint64_t)32 << 30;
   struct statvfs st;
   if (fstatvfs(dir, &st)) return most;
   uint64_t share = (st.f_bavail * (uint64_t)st.f_frsize + used) / 4;
   return share < most ? share : most;
}
/* spec = (limit-MiB namespace ...), #false for cache_share; each namespace is a list of path components. This process holds
   nothing after it. Entries deleted within a day of their last use are reported to stderr. */
static word sweep_cache(const char *path, word spec) {
   if (!pairp(spec) || (!fixnump(G(spec, 1)) && G(spec, 1) != IFALSE)) return IFALSE;
   int share = G(spec, 1) == IFALSE;
   /* a share changes with the disk, which is no reason to sweep: its counter has 1 mark for all */
   uint64_t limit = share ? UINT64_MAX : immval(G(spec, 1)) * (uint64_t)1048576;
   if (cache_held >= 0) close(cache_held);
   cache_held = -1;
   int base = cache_dir(AT_FDCWD, path), roots[16], locks[16], n = 0, mark = -1;
   time_t live[16];
   if (base < 0) return IFALSE;
   struct cache_files fs = {0};
   for (word ns = G(spec, 2); pairp(ns) && n < 16; ns = G(ns, 2)) {
      int fd = dup(base);
      word parts = G(ns, 1);
      if (!pairp(parts)) { if (fd >= 0) close(fd); continue; }
      for (; pairp(parts) && fd >= 0; parts = G(parts, 2)) {
         const char *s = cstring(G(parts, 1));
         int sub = s && *s && strspn(s, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-") == strlen(s) ? cache_dir(fd, s) : -1;
         close(fd);
         fd = sub;
      }
      if (fd < 0) continue;
      if (!n && !cache_sweep_due(fd, limit, &mark)) { close(fd); break; }
      locks[n] = -1;
      roots[n] = fd;
      char prefix[6] = {0};
      int scan = dup(fd);
      if (scan >= 0) cache_scan(&fs, n, scan, prefix, 0);
      n++;
   }
   if (share) limit = cache_share(base, fs.bytes);
   size_t recent = 0;
   uint64_t recent_bytes = 0;
   if (fs.bytes > limit) {
      time_t now = time(NULL);
      qsort(fs.v, fs.n, sizeof(*fs.v), cache_oldest);
      for (int i = 0; i < n; i++) live[i] = cache_live(roots[i], &locks[i]);
      for (size_t i = 0; i < fs.n && fs.bytes > limit; i++) {
         struct cache_file *f = &fs.v[i];
         if (live[f->root] && f->used.tv_sec >= live[f->root]) continue;
         int fd = dup(roots[f->root]);
         for (int j = 0; *f->prefix && j < 6 && fd >= 0; j += 3) {
            int sub = cache_dir(fd, f->prefix + j);
            close(fd);
            fd = sub;
         }
         struct stat st;
         /* used since the scan */
         if (fd >= 0 && !fstatat(fd, f->name, &st, AT_SYMLINK_NOFOLLOW) && st.st_mtime != f->used.tv_sec) {
            close(fd);
            fd = -1;
         }
         if (fd >= 0) {
            int gone = !unlinkat(fd, f->name, 0);
            if (gone && difftime(now, f->used.tv_sec) < 86400) {
               recent++;
               recent_bytes += f->bytes;
            }
            if (gone || errno == ENOENT) fs.bytes -= f->bytes;
            close(fd);
         }
      }
   }
   if (recent)
      fprintf(stderr, "cache %s: over its limit of %llu MiB, so %zu entries of the last day are gone, %llu KiB\n", path,
         (unsigned long long)(limit >> 20), recent, (unsigned long long)(recent_bytes >> 10));
   free(fs.v);
   if (mark >= 0) cache_swept(mark);
   while (n) {
      close(roots[--n]);
      if (locks[n] >= 0) close(locks[n]);
   }
   close(base);
   return ITRUE;
}
