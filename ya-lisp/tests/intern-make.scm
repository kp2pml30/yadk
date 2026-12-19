# an interner made of symbols in any order, with wide names and names twice, finds the first of each
# name; a par-map job's symbols are those of its closure, wide names too

(import (owl intern) (ya par))

(define (u s) (string->uninterned-symbol s))

# in the order of names: a, b, z, then äbc of a code point past z
(define a (u "a")) (define b (u "b")) (define b2 (u "b")) (define z (u "z")) (define wide (u "äbc"))

(define (finds interner syms)
   (map (λ (s) (lets ((_ found (interner-intern interner (symbol->string s)))) (eq? found s))) syms))

(define all (list a b z wide))
(print (finds (make-interner (list wide z b a) #n) all))
(print (finds (make-interner (list a b z wide) #n) all))
(print (finds (make-interner (list z wide a b) #n) all))
(print (finds (make-interner (list z b b2 a) #n) (list a b b2 z)))
(print (finds (make-interner #n #n) #n))

(print (par-map (λ (x) (list (eq? x 'äbc) (eq? (string->symbol "äbc") 'äbc) (eq? (string->symbol "zz") 'zz))) (list 'äbc 'x)))
