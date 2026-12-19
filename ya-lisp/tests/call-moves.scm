# a call's arguments are moved to their registers in parallel: permuted, repeated, mixed with
# literals, and 60 of them, which once took exponential time to compile
(define (g . x) x)
(define (rot a b c d) (g b c d a))
(define (swap a b) (g b a))
(define (fan a b) (g b a a "x" b a 1 b))
(define (many a b)
   (g a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x"
      b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b a "x" b))
(print (rot 1 2 3 4))
(print (swap 1 2))
(print (fan 1 2))
(print (many 1 2))
(print (length (many 1 2)))
