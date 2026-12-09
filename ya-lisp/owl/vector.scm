
# new experimental functional vectors with to-be support for assignment and push to end


(define-library (owl vector)

   (import
      (owl core)
      (owl math integer)
      (owl list)
      (owl list-extra)
      (only (owl syscall) error)
      (owl lazy)
      (owl rlist)
      (owl proof)
      )

   (export
      vector
      vector?
      list->vector
      make-vector
      vector->list
      vector-length
      vector-ref   vref
      vector-set   vset
      vector-snoc
      vector-map
      vector-iter
      vector-iterr
      vector-fold
      vector-foldr
      vector-zip
      vector-append)

   (begin

      # vector is (mkt type-vector rl len)
      #
      # experiment: the values live in an rlist (owl rlist), len is kept
      # for length checks only. all operations map trivially to rlist ops.
      # (benchmark variant vs the binary tree implementation)

      (define (vector? x)
         (eq? (type x) type-vector))

      # get

      (define (vref vec pos)
         (cond
            ((not (eq? (type vec) type-vector))
               (error "vector-ref: not a vector: " vec))
            ((not (eq? (type pos) type-fix+))
               (error "vector-ref: position out of fixnum range: " pos))
            (else
               (lets ((rl len vec))
                  (if (< pos len)
                     (rget rl pos #f)
                     (error "out of vector: " pos))))))

      # set

      (define (vset vec pos val)
         (cond
            ((not (eq? (type vec) type-vector))
               (error "vector-set: not a vector: " vec))
            ((not (eq? (type pos) type-fix+))
               (error "vector-set: position not a fixnum: " pos))
            (else
               (lets ((rl len vec))
                  (if (< pos len)
                     (mkt type-vector (rset rl pos val) len)
                     (error "vector-set: out of vector: " pos))))))

      # snoc

      # rlist has no cheap end-append: this is linear (the point of the
      # benchmark)

      (define (vsnoc vec val)
         (if (eq? (type vec) type-vector)
            (lets ((rl len vec))
               (mkt type-vector (rappend rl (rcons val rnull)) (+ len 1)))
            (error "vector-snoc: not a vector: " vec)))

      # construction

      (define (vec lst)
         (mkt type-vector (list->rlist lst) (length lst)))

      (define empty-vector
         (vec '()))

      # vector mapping

      (define (vector-map fn vec)
         (if (eq? (type vec) type-vector)
            (lets ((rl len vec))
               (mkt type-vector (rmap fn rl) len))
            (error "vector-map: not a vector: " vec)))

      # length

      (define (vector-length vec)
         (if (eq? (type vec) type-vector)
            (ref vec 2)
            (error "vector-length: not a vector: " vec)))

      # iterator, left to right

      (define (rlist-iter rl)
         (if (rnull? rl)
            null
            (cons (rcar rl) (λ () (rlist-iter (rcdr rl))))))

      (define (vector-iter vec)
         (if (eq? (type vec) type-vector)
            (lets ((rl len vec))
               (rlist-iter rl))
            (error "vector-iter: not a vector: " vec)))

      # iterator, right to left
      # no reverse traversal in rlist → force and reverse

      (define (vector-iterr vec)
         (if (eq? (type vec) type-vector)
            (lets ((rl len vec))
               (lfold (λ (st x) (cons x st)) null (rlist-iter rl)))
            (error "vector-iterr: not a vector: " vec)))

      # folds map directly to rlist folds

      (define (vector-fold o s v)
         (lets ((rl len v))
            (rfold o s rl)))

      (define (vector-foldr o s v)
         (lets ((rl len v))
            (rfoldr o s rl)))

      (define (vector-append v1 v2)
         (lets ((rl1 len1 v1)
                (rl2 len2 v2))
            (mkt type-vector (rappend rl1 rl2) (+ len1 len2))))

      (define (vector-zip op v1 v2)
         (vec (force-ll (lzip op
                     (vector-iter v1)
                     (vector-iter v2)))))

      (define list->vector vec)

      (define (vector->list vec)
         (lets ((rl len vec))
            (rlist->list rl)))

      (define vector-ref vref)

      (define vector-set vset)

      (define vector-snoc vsnoc)

      (define (vector . args)
         (list->vector args))

      (define (make-vector n . elem?)
         (list->vector
            (make-list n
               (if (null? elem?) #f (car elem?)))))

      (example

         (vector? (vector 1 2 3)) = #t
         (vector? (vector)) = #t
         (vector? (list 1 2 3)) = #f

         (vector-ref (vector 1 2 3) 0) = 1
         (vector-ref (vector 1 2 3) 1) = 2
         (vector-ref (vector 1 2 3) 2) = 3
         (vector-ref (make-vector 100 42) 99) = 42

         # vectors hold rlists, which are closures, so the examples compare their lists
         (vector->list (vector-snoc (vector) 42)) = '(42)
         (vector->list (vector-snoc (vector 42) 43)) = '(42 43)
         (vector->list (vector-snoc (vector 42 43) 44)) = '(42 43 44)

         (vector->list (vector-append (vector 1 2 3) (vector 4 5 6))) = '(1 2 3 4 5 6)

         (vector->list (vector-zip + (vector 1 2 3) (vector 10 20 30))) = '(11 22 33)

         (vector->list (list->vector '())) = '()
         (vector->list (list->vector '(a))) = '(a)
         (vector->list (list->vector '(a b))) = '(a b)
         (vector->list (list->vector (iota 0 1 100))) = (iota 0 1 100)

         (vector->list (vector-map (λ (x) (+ x 10)) (vector 1 2 3))) = '(11 12 13)

         (vector-fold  - 0 (vector 1 2 3 4)) = (fold  - 0 (list 1 2 3 4))
         (vector-foldr - 0 (vector 1 2 3 4)) = (foldr - 0 (list 1 2 3 4))

         (vector->list (vset (vector 1 2 3) 0 42)) = '(42 2 3)
         (vector->list (vset (vector 1 2 3) 1 42)) = '(1 42 3)
         (vector->list (vset (vector 1 2 3) 2 42)) = '(1 2 42)

         # growth past power-of-2 boundaries
         (vector-length (vector-snoc (vector 1 2 3 4) 5)) = 5
         (vref (vector-snoc (vector 1 2 3 4) 5) 4) = 5
         (vector->list (vector-snoc (vector 1 2 3 4) 5)) = '(1 2 3 4 5)
         (vector->list (vector-map (λ (x) x) (vector-snoc (vector 1 2 3 4) 5))) = '(1 2 3 4 5)
         (vector->list (vector-map (λ (x) (+ x 1)) (vector))) = '()


      )

))

# (import (owl vector-fun))
#
# (import (owl rlist))

# (define len 1000000)
# (define l (iota 0 1 len))
# (define v (list->vector l))
# (define r (list->rlist l))
#
# (print "LIST FOLD + " len)
# ,time (fold + 0 l)
# (print "VECTOR FOLD + " len ", fn 200ms , pairs 100ms")
# ,time (vector-fold + 0 v)
#

# (print "LIST FOLD lref " len)
# ,time (fold (lambda (last p) (lref l p)) 0 l)

# (print "VECTOR FOLD vref " len)
# ,time (fold (lambda (last p) (vref v p)) 0 l)

# (print "RLIST FOLD vref " len)
# ,time (fold (lambda (last p) (rget r p #f)) 0 l)

#
# (print "LIST FOLD lset " len)
# ,time (fold (lambda (last p) (lset l p p)) 0 l)
# (print "VECTOR FOLD vset " len)
# ,time (fold (lambda (last p) (vector-set last p p)) v l)

# (print "RLIST FOLD vset " len)
# ,time (fold (lambda (last p) (rset last p p)) r l)

#
# (import (owl fasl))
#
# (print "list size: " (fold + 0 (map object-size (objects-below l))))
# (print "vect size: " (fold + 0 (map object-size (objects-below v))))
#








