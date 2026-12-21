(import (only (ya fasl) fasl-decode))

# Fixtures from fasl-encode in (owl fasl), loaded from source with --bootstrap
(define (decode bytes) (fasl-decode (list (list->bytevector bytes))))
(print (equal? (map decode '((0 13 0) (0 13 1) (0 13 2) (0 32 129 0)
                             (0 0 0) (0 0 127) (0 0 129 0) (0 0 192 128 0)))
               (list #n #f #t -128 0 127 128 1048576)))

(print (equal? (decode '(1 40 2 0 0 1 0 13 0 1 40 2 0 0 0 1
                         1 40 2 0 0 1 0 13 0 1 41 2 0 0 0 1
                         1 42 2 0 0 5 0 0 11 1 43 2 0 0 2 0 0 3 1 2 4 5 3 2 1 0))
               (tuple 16777216 -16777216 5/11 2+3i)))
(print (equal? (decode '(2 3 0 2 19 0 1 2 2 2 1 0)) (tuple "" (list->bytevector #n))))

(print (equal? (string->list (decode '(1 22 1 0 0 131 176 0 0))) '(55296)))
(define flat-name 'alpha-beta)
(print (eq? flat-name (decode '(2 3 5 97 108 112 104 97 2 3 5 45 98 101 116 97
                               1 21 3 0 0 10 2 1 1 4 1 1 0))))

(define shared (cons 1 2))
(define wanted (tuple 'λ-test shared shared (list->bytevector '(0 127 128 255)) "☃"))
(define mixed '(1 22 6 0 0 135 59 0 0 45 0 0 116 0 0 101 0 0 115 0 0 116
                1 22 1 0 0 204 3 1 4 1 2 1 1 2 0 0 1 0 0 2 2 19 4 0 127 128 255
                1 2 5 3 2 2 1 4 0))
(define (matches? x)
   (and (equal? x wanted) (eq? (ref x 1) 'λ-test) (eq? (ref x 2) (ref x 3))))
(print (matches? (decode mixed)))

(print (let loop ((rev #n) (rest mixed))
   (and (matches? (fasl-decode (map list->bytevector (list #n (reverse rev) #n rest #n))))
        (or (null? rest) (loop (cons (car rest) rev) (cdr rest))))))
(print (matches? (fasl-decode (map (λ (b) (list->bytevector (list b))) mixed))))

(define symbols (decode '(2 3 1 97 1 4 1 1 2 3 1 98 1 4 1 1
                          1 1 2 3 0 13 0 1 1 2 2 1 1 1 2 5 1 0)))
(print (and (equal? symbols '(a b a)) (eq? (car symbols) (caddr symbols))))

# Extend the encoder's (1) fixture with repeated cons cells referring to their predecessor
(define cell (list->bytevector '(1 1 2 0 0 1 1)))
(define (copies n x end)
   (let loop ((n n) (out end))
      (if (= n 0) out (loop (- n 1) (cons x out)))))
(print (equal? (fasl-decode (cons (list->bytevector '(1 1 2 0 0 1 0 13 0))
                                 (copies 2047 cell (list (list->bytevector '(0))))))
               (copies 2048 1 #n)))

# Bootstrap regression, run from bootstrap/lisp/:
# mkdir -p tmp/dec-tests && cp -R owl scheme ya tmp/dec-tests/
# awk '/^#\| BOOTSTRAP/{p=1;next} /^\|#/{p=0} p' tests/fasl-decode.scm >tmp/dec-tests/robust.scm
# bin/vm fasl/ol.fasl --bootstrap tmp/dec-tests/robust.scm
#| BOOTSTRAP
(import (owl toplevel) (only (owl fasl) fasl-encode) (only (ya fasl) fasl-decode))

(define (attempt bytes)
   (lets ((op a b c (run (λ () (fasl-decode (list (list->bytevector bytes)))))))
      (cond ((eq? op 2) (cons #true a))
            ((and (eq? op 3) (eq? a 62)) #false)
            (else (error "unexpected VM request" op a)))))

(define (truncations? bs)
   (let loop ((rev #n) (rest bs))
      (or (null? rest)
          (and (not (attempt (reverse rev))) (loop (cons (car rest) rev) (cdr rest))))))

(define (flip bs pos bit)
   (if (= pos 0) (cons (bxor (car bs) bit) (cdr bs))
      (cons (car bs) (flip (cdr bs) (- pos 1) bit))))

(define (step n) (modulo (+ (* n 48271) 17) 2147483647))

(define (mutations n corpus)
   (let loop ((n n) (seed 72891) (hits #n))
      (if (= n 0) hits
         (lets ((s (step seed)) (t (step s)) (u (step t))
                (bs (list-ref corpus (modulo s (length corpus))))
                (bs (flip bs (modulo t (length bs)) (<< 1 (modulo u 8))))
                (r (attempt bs)))
            (loop (- n 1) u (if r (cons (cons bs (cdr r)) hits) hits))))))

(define (allocate n out)
   (if (= n 0) (length out) (allocate (- n 1) (cons n out))))

(define (declared name)
   (let loop ((i 1))
      (let ((d (ext 0 i #f #f)))
         (and d (if (string=? name (car d)) i (loop (+ i 1)))))))

(define (mismatch?)
   (let ((id (declared "fasl-decode"))
         (blob (list (list->bytevector (fasl-encode 'alpha-beta)))))
      (lets ((op a b c (run (λ () (ext id blob '(alpha-betz) #f)))))
         (and (= op 3) (= a 62) (string=? b "fasl-decode: fasl symbol name mismatch")))))

(define (main args)
   (let* ((xs (list -1024 (tuple #n 129 -1 "Hello" (list->bytevector '(0 128 255))) '(1 2 3 4 5) "hello"))
          (corpus (map fasl-encode xs)))
      (cond ((not (mismatch?)) (debug-print 'missing-name-error) 1)
            ((not (every (λ (bs) (not (attempt bs)))
                     '((0 12 1) (0 14 0) (0 1 0) (0 0 136 128 128 0)
                       (2 16 0 0) (1 17 0 0) (1 18 0 0) (2 1 0 0) (1 19 0 0)
                       (1 1 1 0 0 7 0) (1 2 1 1 0) (1 2 1 128 0 0)
                       (1 4 1 0 0 7 0) (1 40 2 0 0 0 0 13 0 0)
                       (1 24 4 0 0 1 0 0 2 0 0 3 0 13 1 0))))
                (debug-print 'accepted-invalid-shape) 1)
             ((not (every truncations? corpus)) (debug-print 'accepted-truncation) 1)
            ((not (every (λ (bs) (and (not (attempt (append bs '(0))))
                                      (not (attempt (append bs '(255 32)))))) corpus))
               (debug-print 'accepted-trailing-bytes) 1)
            (else
               (let ((hits (mutations 512 corpus)))
                  (debug-print (list 'accepted-mutations (length hits)))
                  (if (and (> (length hits) 0) (= (allocate 500000 #n) 500000)
                           (every (λ (hit) (let ((r (attempt (car hit))))
                                              (and r (equal? (cdr r) (cdr hit))))) hits))
                     0 1))))))
|#
