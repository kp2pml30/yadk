#| doc
Runtime

The program runs as a thunk under the VM's `run`, which makes the runtime its
second continuation. The VM comes back here when a time slice is over, when the
program finishes or fails, and on system calls from (owl syscall). The runtime
interns symbols and bytecode, remembers an environment to name functions in
error messages, and ends the process on errors.
|#

(define-library (owl runtime)

   (export
      start-runtime     # interner thunk → never returns
      syscall-names     # env → env, functions named in later errors
      exit-on-error     # message irritants → never returns
      error-status)

   (import
      (owl core)
      (owl list)
      (owl ff)
      (owl math)
      (owl string)
      (owl render)
      (owl port)
      (owl io)
      (owl syscall)
      (owl intern)
      (owl eval env))

   (begin

      (define error-status 1)

      (define syscall-set-names 7)

      (define (syscall-names env)
         (syscall syscall-set-names env #false))

      # (byte ...) → never returns
      (define (report-and-exit bytes)
         (write-bytes stderr (render "error: " (append bytes '(10))))
         (exit-process error-status))

      # the message is displayed, the irritants written
      (define (exit-on-error message irritants)
         (report-and-exit
            (render message
               (foldr
                  (λ (x tl) (cons #\space ((make-serializer empty) x tl)))
                  #n irritants))))

      (define quantum #xffffff)

      (define (start-runtime interner thunk)
         (let loop ((next thunk) (interner interner) (names empty-env))
            (lets ((op a b c (run next quantum)))
               (cond
                  ((eq? op 1) # time slice over, a is the suspended program
                     (loop a interner names))
                  ((eq? op syscall-intern)
                     (lets ((interner value (interner-intern interner b)))
                        (loop (λ () (a value)) interner names)))
                  ((eq? op syscall-set-names)
                     (loop (λ () (a b)) interner b))
                  ((eq? op syscall-error)
                     (exit-on-error b c))
                  ((eq? op 3) # VM error: opcode a b
                     (report-and-exit (render (verbose-vm-error names a b c) #n)))
                  ((eq? op 2) # the program returned a
                     (exit-process (if (and (fixnum? a) (< -1 a) (< a 256)) a error-status)))
                  ((eq? op 10) # the VM flags only memory trouble
                     (report-and-exit (render "out of memory" #n)))
                  (else
                     (exit-on-error "bad system call" (list op b c)))))))))
