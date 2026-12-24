#| doc
Input and Output

Synchronous IO on the VM's system primitive, for the runtime and the values
handed to main. Files are read and written whole. User code cannot import this
library.
|#

(define-library (owl io)

   (export
      read-file               # path → bytevector | #false, an error when longer than 16 MiB - 1
      read-file-chunks        # path → (bytevector ...) | #false, 8 MiB each but the last
      write-file              # path bytevector → bool, truncating, mode 666 before umask
      append-file             # path bytevector|(bytevector ...) → bool, after what the file has, if any
      append-file-from        # path from → bool, the bytes of the file from after what the file at path has
      write-file-atomic       # path bytevector|(bytevector ...) → bool, a new file renamed over path, parents made
      sweep-cache             # path namespaces max-MiB|#false → bool, #false for a share of the disk; what a process that holds a namespace may read stays
      hold-cache              # path of a namespace → bool, held until this process sweeps or ends
      read-cache-file         # path → (bytevector ...) | #false as read-file-chunks, a hit marked for sweep-cache
      delete-file             # path → bool, whether no file is left at path
      getenv                  # name → string | #false, the process environment's value by utf8-decode, #false if it fails
      write-bytes             # port (byte ...) → bool
      print-to                # port x ... → bool, rendered as by display, with a newline
      exit-status?            # x → bool, 0-255
      exit-process            # status → never returns
      profiling?              # → bool, whether YA_PROF profiles this run
      profile-name            # label value → bool, the code of procedure value named label in the profile
      profile-claim           # value → bool, the code value reaches through procedures, unnamed so far, named as value
      profile-off             # → bool, the profile ended unreported, for runs that build an image
      profile-pause           # → bool, ticks uncounted until profile-resume
      profile-resume)         # → bool

   (import
      (owl core)
      (owl list)
      (owl math)
      (owl bytevector)
      (owl string)
      (owl render)
      (owl port)
      (only (owl unicode) utf8-decode)
      (only (owl syscall) error))

   (begin

      # a path with a NUL would name a prefix of itself
      (define (c-path path)
         (and (not (memq 0 (string->list path)))
            (c-string path)))

      (define (read-file path)
         (lets ((c (c-path path)) (data (and c (sys-prim 3 c #f #f))))
            (if (eq? data #true)
               (error "file longer than 16777215 bytes:" path)
               data)))

      # a stream that is not a regular file is read up to 16777215 bytes, as read-file reads
      (define (read-file-chunks path)
         (lets ((c (c-path path)) (data (and c (sys-prim 3 c 8388608 #f))))
            (if (eq? data #true)
               (error "not a regular file, longer than 16777215 bytes:" path)
               data)))

      (define (write-file path bvec)
         (let ((path (c-path path)))
            (and path (sys-prim 4 path bvec #f))))

      (define (append-file path bvec)
         (let ((path (c-path path)))
            (and path (sys-prim 19 path bvec #f))))

      (define (append-file-from path from)
         (lets ((path (c-path path)) (from (c-path from)))
            (and path from (sys-prim 20 path from #f))))

      (define (write-file-atomic path bvec)
         (let ((path (c-path path)))
            (and path (sys-prim 9 path bvec #f))))

      (define (sweep-cache path namespaces mib)
         (let ((p (c-path path)))
            (and p (sys-prim 11 p (cons mib (map (lambda (parts) (map c-path parts)) namespaces)) #f))))

      (define (hold-cache path)
         (let ((p (c-path path)))
            (and p (sys-prim 18 p #f #f))))

      (define (read-cache-file path)
         (lets ((c (c-path path)) (data (and c (sys-prim 3 c 8388608 #f))))
            (cond
               ((eq? data #true) (error "not a regular file, longer than 16777215 bytes:" path))
               (data (sys-prim 12 c #f #f) data)
               (else #false))))

      (define (delete-file path)
         (let ((path (c-path path)))
            (and path (sys-prim 5 path #f #f))))

      # the VM gives the bytes, as for the command line
      (define (getenv name)
         (lets ((name (c-path name))
                (value (and name (sys-prim 10 name #f #f)))
                (runes (and value (utf8-decode (string->list value)))))
            (and runes (list->string runes))))

      (define output-block-size 4096)

      (define (write-bytes port bytes)
         (let loop ((bytes bytes) (n 0) (out #n))
            (cond
               ((or (null? bytes) (eq? n output-block-size))
                  (and
                     (sys-prim 7 port (list->bytevector (reverse out)) #f)
                     (or (null? bytes) (loop bytes 0 #n))))
               (else
                  (loop (cdr bytes) (+ n 1) (cons (car bytes) out))))))

      (define (print-to port . xs)
         (write-bytes port (foldr render '(10) xs)))

      (define (exit-status? x)
         (and (fixnum? x) (< -1 x) (< x 256)))

      (define (exit-process status)
         (sys-prim 6 status #f #f))

      (define (profiling?)
         (sys-prim 13 #f #f #f))

      (define (profile-name label value)
         (let ((label (c-path label)))
            (and label (sys-prim 14 label value #f))))

      (define (profile-claim value)
         (sys-prim 15 value #f #f))

      (define (profile-off) (sys-prim 16 0 #f #f))
      (define (profile-pause) (sys-prim 16 1 #f #f))
      (define (profile-resume) (sys-prim 16 2 #f #f))))
