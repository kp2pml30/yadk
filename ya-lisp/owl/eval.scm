#| doc

Evaluation

Evaluation ties together all the separate compiler passes. Each pass is a function of
the environment in which the evaluation occurs and the current version of the expression
to be evaluated, and returns either an error or next versions of the environment and
expression. In the final step the expression has been converted to a thunk, meaning a
function of zero arguments, which when called gives the value(s) of the expression.

Evaluate returns the success/failure data structure used in the compiler. An error while
running the thunk ends the process.
|#


(define-library (owl eval)

   (export
      evaluate)

   (import
      (owl core)
      (owl list)
      (owl eval data)
      (owl eval env)
      (owl eval ast)
      (owl eval fixedpoint)
      (owl eval alpha)
      (owl eval cps)
      (owl eval closure)
      (owl eval rtl)
      (only (owl runtime) syscall-names))

   (begin

      (define (execute exp env)
         (syscall-names env)
         (receive (exp)
            (λ vals
               (ok
                  (cond
                     ((null? vals) "nothing")
                     ((null? (cdr vals)) (car vals))
                     (else (cons 'values vals)))
                  env))))

      # system? → ((op exp env) → #(ok exp' env') | #(fail info) | success ...)
      (define (compiler-passes system?)
         (list
                            # macros have already been expanded
            apply-env       # apply previous definitions
            sexp->ast       # safe sane tupled structure
            fix-points      # make recursion explicit <3
            alpha-convert   # assign separate symbols to all bound values
            cps             # convert to continuation passing style
            build-closures  # turn lambdas into closures where necessary
            (λ (exp env)    # translate and flatten to bytecode, privileged if system?
               (compile system? exp env))
            execute))       # call the resulting code

      (define (evaluate exp env system?)
         (call/cc
            (λ (exit)
               (fold
                  (λ (state next)
                     (success state
                        ((ok exp env)
                           (next exp env))
                        ((fail why)
                           (exit (fail why)))))
                  (ok exp env)
                  (compiler-passes system?)))))))
