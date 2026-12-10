(import (only (ya fasl) fasl-encode) (owl bytevector))

(define (bytes x) (bytevector-concatenate->list (fasl-encode x)))
(print (bytes 42))
(print (map bytes (list 127 128 16256 -128 #true #false #n #\A)))
(print (map bytes (list (bytevector) "" (bytevector 0 128 255))))

(define (graph rev x)
   (let* ((a (bytevector (if rev 2 x))) (b (bytevector (if rev x 2))))
      (if rev (cons b a) (cons a b))))
(print (bytes (graph #false 1)))
(print (equal? (bytes (graph #false 1)) (bytes (graph #true 1))))

(define shared (bytevector 9))
(print (bytes (cons shared shared)))
(define (fresh x) (bytevector (+ 9 (- x x))))
(print (bytes (cons (fresh seed) (fresh (+ seed 1)))))

(define (copies n x)
   (let loop ((n n) (out #n))
      (if (= n 0) out (loop (- n 1) (cons x out)))))
(print (map bytevector-length (fasl-encode (copies 20000 0))))

# Distinct raw leaves with 8 MiB of payload alone force a second chunk
(define payload (copies 32768 173))
(define large
   (let loop ((n 256) (out #n))
      (if (= n 0) out (loop (- n 1) (cons (list->bytevector payload) out)))))
(define chunks (fasl-encode large))
(print (map bytevector-length chunks))
(print (map (λ (bv) (list (ref bv 0) (ref bv (- (bytevector-length bv) 1)))) chunks))
