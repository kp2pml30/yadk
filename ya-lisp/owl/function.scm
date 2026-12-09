(define-library (owl function)

   (export
      bytecode?
      function?
      procedure?)

   (import
      (owl core))

   (begin

      (define (bytecode? x)
         (let ((t (type x)))
            (or (eq? t type-bytecode)
                (eq? t type-user-bytecode))))

      # raw bytecode vector, 1-level (proc) or 2-level (clos) function
      (define (function? x)
         (or (bytecode? x)
             (let ((t (type x)))
                (or (eq? t type-proc)
                    (eq? t type-clos)))))

      (define procedure? function?)))
