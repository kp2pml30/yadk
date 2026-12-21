# the symbol tree orders names as Owl's walk did, rune by rune with a proper prefix first, on raw
# strings of bytes >= 128 and on mixed narrow and wide strings

(import (owl intern) (ya fasl))

# a raw string of bytes, as C makes one from argv or a blob
(define (raw-string bytes)
   (fasl-decode (list (list->bytevector (append (list 2 3 (length bytes)) bytes (list 0))))))

(define (old< a b)
   (let loop ((a (string->list a)) (b (string->list b)))
      (cond
         ((null? b) #false)
         ((null? a) #true)
         ((= (car a) (car b)) (loop (cdr a) (cdr b)))
         (else (< (car a) (car b))))))

(define names
   (list "b" "ab" "abc" "a" "" "z" (raw-string '(200 121 122)) (raw-string '(128)) (raw-string '(255 1))
      (raw-string '(97 255)) (raw-string '(127)) "äbc" "λ" (list->string '(255 2)) (list->string '(97 256))))

# Tuple L sym R height, the greater names on the left
(define (in-order node tl)
   (if node (in-order (ref node 3) (cons (symbol->string (ref node 2)) (in-order (ref node 1) tl))) tl))

(define syms (map string->uninterned-symbol names))
(define sorted (sort old< names))

(define (finds interner)
   (map (λ (s) (lets ((_ found (interner-intern interner (symbol->string s)))) (eq? found s))) syms))

(print (equal? (in-order (car (make-interner syms #n)) #n) sorted))
(print (equal? (in-order (car (make-interner (reverse syms) #n)) #n) sorted))
(print (finds (make-interner syms #n)))
(define descending (sort (λ (a b) (old< (symbol->string b) (symbol->string a))) syms))
(print (equal? (in-order (car (make-interner descending #n)) #n) sorted))
(print (finds (make-interner descending #n)))
(print (map (λ (n) (bytes-compare (raw-string '(200 121 122)) n)) (list (raw-string '(200 121)) (raw-string '(201)) "z")))
# a raw and a wide string of the same runes are 1 name
(print (eq? (string->symbol (raw-string '(200 121 122))) (string->symbol (list->string '(200 121 122)))))
