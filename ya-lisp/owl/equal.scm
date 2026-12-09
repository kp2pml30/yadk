(define-library (owl equal)

   (export
      equal?
      eqv?)

   (import
      (owl core)
      (owl equal-prim)
      (owl string)
      (owl list)
      (owl math)
      (only (owl vector) vector? vector->list))

   (begin

      # functions are equal only to themselves, so ffs and rlists, which are made of closures,
      # are too; vectors hold an rlist and are compared by their elements
      (define (equal? a b)
         (cond
            ((eq? a b) #true)
            ((string? a)
               (if (string? b)
                  (string=? a b)
                  #false))
            ((pair? a)
               (if (pair? b)
                  (and (equal? (car a) (car b)) (equal? (cdr a) (cdr b)))
                  #false))
            ((vector? a)
               (and (vector? b) (equal? (vector->list a) (vector->list b))))
            (else
               (equal-prim? equal? a b))))

      (define (eqv? a b)
         (if (eq? a b)
            #true
            (and (number? b) (simple-equal? a b))))
))
