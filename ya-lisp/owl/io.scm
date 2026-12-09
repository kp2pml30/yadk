#| doc
Input and Output

Synchronous IO on the VM's system primitive, for the runtime and the values
handed to main. User code cannot import this library.
|#

(define-library (owl io)

   (export
      read-file               # path → (byte ...) | #false
      open-output-file        # path → port | #false, truncating, mode 666 before umask
      close-port              # port → bool
      write-bytes             # port (byte ...) → bool
      write-bytevector        # bvec port → bool
      print-to                # port x ... → bool, rendered as by display, with a newline
      display-to              # port x → bool
      writer-to               # names → (port x → bool), as by write
      print                   # x ... → bool, to stdout
      mem-strings             # **char → (raw-string ...)
      exit-process)           # status → never returns

   (import
      (owl core)
      (owl eof)
      (owl list)
      (owl math)
      (owl bytevector)
      (owl string)
      (owl render)
      (owl port))

   (begin

      (define (sys-const i)
         (sys-prim 8 i #f #f))

      # a path with a NUL would name a prefix of itself
      (define (open path flags mode)
         (and
            (not (memq 0 (string->list path)))
            (sys-prim 1 (c-string path) flags mode)))

      (define (close-port port)
         (sys-prim 2 port #f #f))

      (define read-block-size #x10000)

      # → (byte ...) | #false, closing the port
      (define (read-blocks port tail)
         (let ((block (sys-prim 5 port read-block-size #f)))
            (cond
               ((eof-object? block)
                  (close-port port)
                  (bytevector-concatenate->list (reverse tail)))
               ((not block)
                  (close-port port)
                  #false)
               (else
                  (read-blocks port (cons block tail))))))

      (define (read-file path)
         (let ((port (open path (sys-const 94) 0))) # O_RDONLY
            (and port (read-blocks port #n))))

      (define (open-output-file path)
         (open path
            (bior (sys-const 97) (bior (sys-const 100) (sys-const 109))) # O_WRONLY | O_CREAT | O_TRUNC
            #o666))

      (define (write-bytevector bvec port)
         (let ((end (sizeb bvec)))
            (let loop ((pos 0))
               (if (eq? pos end)
                  #true
                  (let ((wrote (sys-prim 42 port (if (eq? pos 0) bvec (bytevector-copy bvec pos end)) #f)))
                     (and wrote (loop (+ pos wrote))))))))

      (define output-block-size 4096)

      (define (write-bytes port bytes)
         (let loop ((bytes bytes) (n 0) (out #n))
            (cond
               ((or (null? bytes) (eq? n output-block-size))
                  (and
                     (write-bytevector (list->bytevector (reverse out)) port)
                     (or (null? bytes) (loop bytes 0 #n))))
               (else
                  (loop (cdr bytes) (+ n 1) (cons (car bytes) out))))))

      (define (print-to port . xs)
         (write-bytes port (foldr render '(10) xs)))

      (define (print . xs)
         (write-bytes stdout (foldr render '(10) xs)))

      (define (display-to port x)
         (write-bytes port (render x #n)))

      (define (writer-to names)
         (let ((serialize (make-serializer names)))
            (λ (port x)
               (write-bytes port (serialize x #n)))))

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
         (let ((word-size (sys-const 1)))
            (let loop ((ptr ptr))
               (let ((next (peek-word ptr)))
                  (if (eq? next 0)
                     #n
                     (cons (mem-string next) (loop (+ ptr word-size))))))))

      (define (exit-process status)
         (sys-prim 6 status #f #f))))
