#| doc
Input and Output

Synchronous IO on the VM's system primitive, for the runtime and the values
handed to main. Files are read and written whole. User code cannot import this
library.
|#

(define-library (owl io)

   (export
      read-file               # path → bytevector | #false
      write-file              # path bytevector → bool, truncating, mode 666 before umask
      write-bytes             # port (byte ...) → bool
      print-to                # port x ... → bool, rendered as by display, with a newline
      mem-strings             # **char → (raw-string ...)
      exit-status?            # x → bool, 0-255
      exit-process)           # status → never returns

   (import
      (owl core)
      (owl list)
      (owl math)
      (owl bytevector)
      (owl string)
      (owl render)
      (owl port))

   (begin

      # a path with a NUL would name a prefix of itself
      (define (c-path path)
         (and (not (memq 0 (string->list path)))
            (c-string path)))

      (define (read-file path)
         (let ((path (c-path path)))
            (and path (sys-prim 3 path #f #f))))

      (define (write-file path bvec)
         (let ((path (c-path path)))
            (and path (sys-prim 4 path bvec #f))))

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

      (define (peek-byte ptr)
         (sys-prim 41 ptr 1 #f))

      (define (peek-word ptr)
         (sys-prim 41 ptr #f #f))

      (define (mem-string ptr)
         (let loop ((ptr ptr) (out #n))
            (let ((byte (peek-byte ptr)))
               (if (eq? byte 0)
                  (raw (reverse out) type-string)
                  (loop (+ ptr 1) (cons byte out))))))

      (define (mem-strings ptr)
         (let ((word-size (sys-prim 8 1 #f #f)))
            (let loop ((ptr ptr))
               (let ((next (peek-word ptr)))
                  (if (eq? next 0)
                     #n
                     (cons (mem-string next) (loop (+ ptr word-size))))))))

      (define (exit-status? x)
         (and (fixnum? x) (< -1 x) (< x 256)))

      (define (exit-process status)
         (sys-prim 6 status #f #f))))
