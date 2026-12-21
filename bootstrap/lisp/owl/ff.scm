#| doc
Finite Functions

This library defines finite functions. They are commonly used in Owl to
construct efficient key-value mappings. A finite function is much like
an association list, which are frequently used in Lisp. The main difference
is that finite functions are represented as red-black trees internally,
so the performance is much better when there are many keys.

The value `empty` is an empty finite function. It contains no mappings.
You can read the value of of a mapping with `get`, which accepts a
finite function, a key to be fetched and optionally a default value to
return if the key is not mapped. `put` can be used to extend a ff and
`del` removes a mapping.

    > (define f (put (put empty 'foo 100) 'bar 42))
    > f
    #<function>
    > (get f 'foo #f)
    100
    > (get f 'x #f)
    #f
    > (get (del f 'foo) 'foo #f)
    #f

This data structure is made possible by the fact, that Owl has an
order-preserving garbage collector. Therefore we have a total order on objects,
which makes it possible to build balanced trees by comparison.

|#

(define-library (owl ff)

   (import
      (owl core)
      (owl list)
      (owl proof)
      (owl function))

   (export
      put
      get
      del
      empty
      empty?
      fupd
      ff-fold
      ff-foldr
      ff-union
      ff-has?
      list->ff
      ff->list
      ff-iter
      ff-min
      ff-max
      ff-map
      ff
      keys)

   (begin

      # A node is [l k v r], black or red by its type (TFFB and TFFR in c/ovm.h); the VM looks
      # keys up (ffget) and inserts them (ffput), Lisp does the rest

      (define (black l k v r) (mkt 24 l k v r))

      (define (red l k v r) (mkt 25 l k v r))

      # node is a variable
      (define-syntax with-node
         (syntax-rules ()
            ((with-node node (l k v r) . body)
               (let ((l (ref node 1)) (k (ref node 2)) (v (ref node 3)) (r (ref node 4))) . body))))

      #
      # Utils
      #

      (define empty #f)

      (define empty? (C eq? empty))

      (define (red? node)
         (and node (eq? (type node) 25)))

      (define (color-black node)
         (with-node node (l k v r) (black l k v r)))

      (define (color-red node)
         (with-node node (l k v r) (red l k v r)))

      #
      # Insertion and lookup
      #

      (define put ffput)

      # key known to occur
      (define fupd ffput)

      (define (get ff key . def)
         (ffget ff key (if (eq? def #null) #f (car def))))

      (define not-there '(x))

      (define (ff-has? ff key)
         (not (eq? (ffget ff key not-there) not-there)))

      # a black node, rebalanced; left is not empty
      (define (black-left left key val right)
         (if (red? left)
            (with-node left (ll lk lv lr)
               (cond
                  ((red? right)
                     (red (color-black left) key val (color-black right)))
                  ((red? ll)
                     (with-node ll (a xk xv b)
                        (red (black a xk xv b) lk lv (black lr key val right))))
                  ((red? lr)
                     (with-node lr (b yk yv c)
                        (red (black ll lk lv b) yk yv (black c key val right))))
                  (else
                     (black left key val right))))
            (black left key val right)))

      # a black node, rebalanced; right is not empty
      (define (black-right left key val right)
         (if (red? right)
            (with-node right (rl rk rv rr)
               (cond
                  ((red? rl)
                     (with-node rl (b yk yv c)
                        (red (black left key val b) yk yv (black c rk rv rr))))
                  ((red? rr)
                     (with-node rr (c zk zv d)
                        (red (black left key val rl) rk rv (black c zk zv d))))
                  (else
                     (black left key val right))))
            (black left key val right)))

      #
      # Derived Operations
      #

      (define (ff-min ff def)
         (if ff (ff-min (ref ff 1) (ref ff 3)) def))

      (define (ff-max ff def)
         (if ff (ff-max (ref ff 4) (ref ff 3)) def))

      # (k v -> v') ff -> ff'
      (define (ff-map fn ff)
         (if ff
            (with-node ff (l k v r)
               (if (red? ff)
                  (red (ff-map fn l) k (fn k v) (ff-map fn r))
                  (black (ff-map fn l) k (fn k v) (ff-map fn r))))
            empty))

      # utilities

      (define (ff-foldr o s t)
         (if t
            (with-node t (l k v r)
               (ff-foldr o (o (ff-foldr o s r) k v) l))
            s))

      (define (ff-fold o s t)
         (if t
            (with-node t (l k v r)
               (ff-fold o (o (ff-fold o s l) k v) r))
            s))

      (define (keys ff)
         (ff-foldr
            (λ (out k v) (cons k out))
            '()
            ff))

      (define (ff-iter ff)
         (let loop ((ff ff) (tail null))
            (if ff
               (with-node ff (l k v r)
                  (loop l
                     (cons (cons k v)
                        (λ () (loop r tail)))))
               tail)))

      (define (list->ff lst)
         (fold
            (λ (ff elem)
               (put ff (car elem) (cdr elem)))
            #f lst))

      (define (ff->list ff)
         (ff-foldr
            (λ (out k v)
               (cons (cons k v) out))
            #null ff))

      # preferably small b
      (define (ff-union a b collide)
         (ff-fold
            (λ (a bk bv)
               (let ((x (get a bk not-there)))
                  (if (eq? x not-there)
                     (put a bk bv)
                     (fupd a bk
                        (collide x bv)))))
            a b))

      #
      # Deletion
      #

      (define (ball-left left key val right)
         (cond
            ((red? left)
               (red (color-black left) key val right))
            ((red? right)
               (with-node right (r zk zv c)
                  (with-node r (a yk yv b)
                     (red
                        (black left key val a)
                        yk yv
                        (black-right b zk zv (color-red c))))))
            (else
               (black-right left key val (color-red right)))))

      (define (ball-right left key val right)
         (cond
            ((red? right)
               (red left key val (color-black right)))
            ((red? left)
               (with-node left (a xk xv b)
                  (with-node b (b yk yv c)
                     (red
                        (black-left (color-red a) xk xv b)
                        yk yv
                        (black c key val right)))))
            (else
               (black-left (color-red left) key val right))))

      (define (app left right)
         (cond
            # if other branch is empty
            ((eq? left empty) right)
            ((eq? right empty) left)
            # otherwise full nodes
            ((red? left)
               (if (red? right)
                  (let ((middle (app (ref left 4) (ref right 1))))
                     (if (red? middle)
                        (with-node middle (ml mk mv mr)
                           (with-node left (ll lk lv lr)
                              (with-node right (rl rk rv rr)
                                 (red
                                    (red ll lk lv ml)
                                    mk mv
                                    (red mr rk rv rr)))))
                        (with-node left (a xk xv b)
                           (with-node right (c yk yv d)
                              (red a xk xv
                                 (red middle yk yv d))))))
                  (with-node left (a xk xv b)
                     (red a xk xv (app b right)))))
            ((red? right)
               (with-node right (rl rk rv rr)
                  (red (app left rl) rk rv rr)))
            (else
               # both are black
               (let ((middle (app (ref left 4) (ref right 1))))
                  (if (red? middle)
                     (with-node middle (ml mk mv mr)
                        (with-node left (ll lk lv lr)
                           (with-node right (rl rk rv rr)
                              (red
                                 (black ll lk lv ml)
                                 mk mv
                                 (black mr rk rv rr)))))
                     (with-node left (ll lk lv lr)
                        (with-node right (rl rk rv rr)
                           (ball-left
                              ll lk lv
                              (black middle rk rv rr)))))))))

      (define (deln ff key)
         (if (eq? ff empty)
            ff
            (with-node ff (left this-key val right)
               (cond
                  ((lesser? key this-key)
                     (let ((sub (deln left key)))
                        (cond
                           ((eq? sub left)  # ← check usefulness, intended to avoid rebalancing if not there
                              ff)
                           ((red? left)
                              (red sub this-key val right))
                           (else
                              (ball-left sub this-key val right)))))
                  ((eq? key this-key)
                     (app left right))
                  (else
                     (let ((sub (deln right key)))
                        (cond
                           ((eq? sub right) # ← check usefulness
                              ff)
                           ((red? right)
                              (red left this-key val sub))
                           (else
                              (ball-right left this-key val sub)))))))))

      (define (del ff key)
         (let ((ff (deln ff key)))
            (if (red? ff)
               (color-black ff)
               ff)))

      (define-syntax ff
         (syntax-rules ()
            ((ff a b . cs)
               (put (ff . cs) a b))
            ((ff) empty)
            ((ff a)
               (syntax-error "Uneven ff construction. Last argument: " a))))

      (example
         let test = (list->ff '((a . 1) (b . 2) (c . 3)))
         (get test 'a 0) = 1
         (get test 'x 0) = 0
         (keys test) = '(a b c)
         (ff->list empty) = ()
         (ff->list (put empty 'a 42)) = '((a . 42))
         (ff->list (put test 'a 42)) = '((a . 42) (b . 2) (c . 3))
         (ff->list (put test 'd 42)) = '((a . 1) (b . 2) (c . 3) (d . 42))
         (ff->list (del test 'a)) = '((b . 2) (c . 3))
         (ff->list (del test 'x)) = '((a . 1) (b . 2) (c . 3))
         (ff-fold (λ (out k v) (cons v out)) #n test) = '(3 2 1)
         (ff-foldr (λ (out k v) (cons v out)) #n test) = '(1 2 3)
         (ff-map (lambda (k v) (null? v)) (ff 'a 1 'b '())) = (ff 'a #f 'b #t)
         )


))




