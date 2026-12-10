(import (only (ya fasl) fasl-encode) (owl bytevector) (owl ff))
(define (bytes x) (bytevector-concatenate->list (fasl-encode x)))
(print (bytes (put (put empty 9 2) 3 1)))

# With no shared objects, the 2 keys' records must appear in this order
(define (ordered a b)
   (define (prefix l r)
      (if (null? l) #true (and (eq? (car l) (car r)) (prefix (cdr l) (cdr r)))))
   (let ((m (put (put empty b 8) a 9)))
      (prefix (append (reverse (cdr (reverse (bytes a)))) (reverse (cdr (reverse (bytes b))))) (bytes m))))
(print (ordered 'alpha 'omega))
(print (ordered (mkt 22 97 98) "ac"))
(print (ordered (bytevector 2 0) (bytevector 3)))
(print (ordered (cons 3 4) (cons 3 5)))
(print (ordered (put empty 5 2) (put empty 6 2)))

(define (fresh x) (bytevector (+ 42 (- x x))))
(define (duplicate-keys a b) (bytes (put (put empty a 9) b 8)))
(define first (fresh seed))
(define second (fresh (+ seed 1)))
(print (equal? (duplicate-keys first second) (duplicate-keys second first)))
(define m (put (put empty 2 'b) 1 'a))
(print (equal? (bytes m) (bytes (put (put empty 1 'a) 2 'b))))
(define singleton (put empty 1 2))
(print (bytes (cons singleton singleton)))

(define (tied a b) (put (put empty a 3) b 3))
(print (equal? (bytes (cons (tied first second) first)) (bytes (cons (tied second first) first))))
(define wide (mkt 22 97))
(print (equal? (bytes (tied wide "a")) (bytes (tied "a" wide))))

# A content tie puts the key written earlier first, whichever address it has
(print (equal? (bytes (cons first (tied first second))) (bytes (cons second (tied first second)))))
(print (bytes (cons first (tied first second))))
# then the key whose value was written earlier
(define seven (bytevector 7))
(print (equal? (bytes (cons seven (put (put empty first seven) second (bytevector 7))))
               (bytes (cons seven (put (put empty second seven) first (bytevector 7))))))

# Many tied entries cost a sort, not a search over their orders
(define private-map
   (let loop ((i 30) (m empty))
      (if (= i 0) m (loop (- i 1) (put m (fresh i) 8)))))
(print (length (bytes private-map)))
