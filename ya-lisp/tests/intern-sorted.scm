# symbols interned in sorted order keep the symbol tree an AVL tree

(import (owl intern))

(define (name i) (string-append "sym-" (number->string (+ 100000 i) 10)))

(define syms
   (let loop ((i 0) (acc #n))
      (if (= i 3000) (reverse acc) (loop (+ i 1) (cons (string->symbol (name i)) acc)))))

(print
   (let loop ((i 0) (syms syms) (bad 0))
      (if (null? syms)
         bad
         (loop (+ i 1) (cdr syms) (if (eq? (car syms) (string->symbol (name i))) bad (+ bad 1))))))
(print (eq? (string->symbol "sym-100042") (list-ref syms 42)))

# the runtime's tree code on the same names: every node keeps its height, its subtrees differ in
# height by at most 1, so 3000 names stay within 1.44 log2 3000
(define tree (car (make-interner (map (λ (i) (string->uninterned-symbol (name i))) (iota 0 1 3000)) #n)))

(define (height t) (if t (ref t 4) 0))

(define (avl? t)
   (or (not t)
      (lets ((l s r h t))
         (and (avl? l) (avl? r)
            (<= (abs (- (height l) (height r))) 1)
            (= h (+ 1 (max (height l) (height r))))))))

(print (avl? tree))
(print (<= (height tree) 17))
