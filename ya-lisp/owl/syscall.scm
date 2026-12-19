#| doc
Owl System Calls

A program runs under the runtime of (owl runtime), which holds its second
continuation. A system call captures the continuation of the program and passes
it to the runtime along with the request; the runtime resumes it with the answer.

The runtime answers only interning, which needs global state, and errors, which
end the program.
|#
(define-library (owl syscall)

   (export
      syscall
      call-with-cleanup run-with-cleanups
      syscall-intern
      syscall-error
      error
      intern)

   (import
      (owl core))

   (begin

      # VM-generated requests use 2 (done) and 3 (VM error)
      (define syscall-error 5)
      (define syscall-intern 8)

      (define (syscall op a b)
         (call/cc (λ (resume) (sys resume op a b))))

      # Only the runtime registers cleanups; they do not yield or fail.
      (define (call-with-cleanup thunk cleanup) (syscall 9 thunk cleanup))

      (define (run-with-cleanups next frames)
         (lets ((op a b c (run next)))
            (cond
               ((eq? op 9) (run-with-cleanups b (cons (cons a c) frames)))
               ((and (eq? op 2) (pair? frames))
                  ((cdr (car frames)))
                  (run-with-cleanups (λ () ((car (car frames)) a)) (cdr frames)))
               ((or (eq? op syscall-error) (eq? op 3))
                  (let unwind ((fs frames))
                     (if (pair? fs) (begin ((cdr (car fs))) (unwind (cdr fs)))))
                  (values op a b c #n))
               (else (values op a b c frames)))))

      (define (error message . irritants)
         (syscall syscall-error message irritants))

      # string → symbol, (string ...) → (symbol ...) in 1 call, or bytecode → its first equal copy
      (define (intern x)
         (let loop ((xs x))
            (cond
               ((pair? xs)
                  (if (let ((t (type (car xs))))
                        (or (eq? t type-string) (eq? t type-string-wide) (eq? t type-string-dispatch)))
                     (loop (cdr xs))
                     (error "string->symbol: not a string:" (car xs))))
               ((null? xs) (syscall syscall-intern x #false))
               ((eq? xs x) (syscall syscall-intern x #false))
               (else (error "string->symbol: not a list of strings:" x)))))))
