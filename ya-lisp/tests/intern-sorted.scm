# symbols interned in sorted order keep the symbol tree balanced: unbalanced, this takes ~20 s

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
