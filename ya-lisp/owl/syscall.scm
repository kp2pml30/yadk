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
      syscall-intern
      syscall-error
      error
      intern)

   (import
      (owl core))

   (begin

      # VM-generated requests use 1 (time slice over), 2 (done), 3 (VM error) and 10 (signal)
      (define syscall-error 5)
      (define syscall-intern 8)

      (define (syscall op a b)
         (call/cc (λ (resume) (sys resume op a b))))

      (define (error message . irritants)
         (syscall syscall-error message irritants))

      # string → symbol, or bytecode → its first equal copy
      (define (intern x)
         (syscall syscall-intern x #false))))
