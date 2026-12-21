(import
   (owl rlist))

# compare against O(n)
# (define rcons cons)
# (define rget lget)
# (define rset lset)
# (define rlist (lambda x x))
# (define (rlist->list x) x)
# (define (list->rlist x) x)

# test rl = 0 ... n-1
(define (make-rlist n)
   (let loop ((rl rnull) (n (- n 1)))
      (if (eq? n -1)
         rl
         (loop (rcons n rl) (- n 1)))))


(define (get-all rl n)
   (if (eq? n -1)
      rl
      (let ((val (rget rl n #f)))
         # (print "rl[" n "] = " val)
         (if (and val (= n val))
            (get-all rl (- n 1))
            (error "rlist value error" (cons n val))))))

(define (cxr-all in-rl n)
   (let loop ((last -1) (rl in-rl))
      (cond
         ((eq? last n)
            (if (rnull? rl)
               in-rl
               (error "rlist cxr fail: " (rlist->list rl))))
         (else
            (let ((val (rcar rl)))
               (if (eq? (+ last 1) val)
                  (loop val (rcdr rl))
                  (error "cxr value fail: " val)))))))

(define (set-all rl n)
   (if (eq? n -1)
      rl
      (let ((rl (rset rl n n)))
         (set-all rl (- n 1)))))

(define (repeat thunk n)
   (let ((val (thunk)))
      (if (eq? n 1)
         val
         (repeat thunk (- n 1)))))

(define (run-test size)
   (lets
      ((rl (make-rlist size))
       (rl (cxr-all rl (- size 1)))
       (rl (get-all rl (- size 1)))
       (rl (set-all rl (- size 1))))
      (if (not (= size (rlen rl)))
         (error "len fail: " (rlen rl)))
     0))


(map
   (λ (l)
      (if (not (equal? l (rlist->list (list->rlist l))))
         (error "bidirectional conversion fails for " l)))
   (map
      (λ (end) (iota 0 1 end))
      (iota 0 1 100)))

(run-test 100)
