#| doc
Value interning and conversions
|#

# have mappings:
#  - strings->symbol
#  - bytes->bytecode (where returned bytecode may use spacial primops)
# (- intern-char     -> x → x')

(define-library (owl intern)
   (export
      make-interner
      interner-intern
      string->uninterned-symbol
      intern-symbols)

   (import
      (owl core)
      (owl string)
      (owl list)
      (owl math)
      (owl symbol))

   (begin
      # hack warning, could use normal = and < here, but
      # using primitives speeds up parsing a bit

      (define empty-symbol-tree #false)

      (define less-val #false)
      (define equal-val 0)
      (define more-val 1)

      # #false = s1 is less, 0 = equal, 1 = s1 is more
      (define (walk s1 s2)
         (cond
            ((null? s1)
               (cond
                  ((pair? s2) less-val)
                  ((null? s2) equal-val)
                  (else (walk s1 (s2)))))
            ((pair? s1)
               (cond
                  ((pair? s2)
                     (lets
                        ((a as s1)
                         (b bs s2))
                        (cond
                           ((eq? a b) (walk as bs))
                           ((lesser? a b) less-val)
                           (else #true))))
                  ((null? s2) more-val)
                  (else (walk s1 (s2)))))
            (else (walk (s1) s2))))

      (define (compare s1 s2)
         (walk (str-iter s1) (str-iter s2)))

      (define (string->uninterned-symbol str)
         (mkt type-symbol str))

      # lookup node str sym -> node' sym'

      (define (left node)
         (if node (ref node 1) node))

      (define (right node)
         (if node (ref node 3) node))

      (define (weight node)
         (if node (ref node 4) 0))

      # #(l sym r) → #(l sym r weight)
      (define (maybe-lookup-symbol node str)
         (if node
            (lets
               ((this (symbol->string (ref node 2)))
                (res (compare str this)))
               (cond
                  ((eq? res 0) # match
                     (ref node 2))
                  (res
                     (maybe-lookup-symbol (ref node 1) str))
                  (else
                     (maybe-lookup-symbol (ref node 3) str))))
            #false))

      (define (cons-tree l s r)
         (tuple l s r
            (+ 1 (+ (weight l) (weight r)))))

      # (A x B) y C → A x (B y C)
      (define (rot-right l y C)
         (lets ((A x B wl l))
            (cons-tree A x
               (cons-tree B y C))))

      # A x (B y C) → (A x B) y C
      (define (rot-left A x r)
         (lets ((B y C _ r))
            (cons-tree
               (cons-tree A x B)
               y C)))

      (define (balance l sym r)
         (let ((wl (weight left))
               (wr (weight right)))
            (cond
               ((> wl (+ wr 2))
                  (rot-right l sym r))
               ((< (+ wl 2) wr)
                  (rot-left l sym r))
               (else
                  (cons-tree l sym r)))))

      # node is a balanced trie of symbols (F | (Tuple L sym R <depth>))
      (define (put-symbol node sym)
         (if node
            (lets
               ((this (ref node 2))
                (res (compare (symbol->string sym) (symbol->string this))))
               (cond
                  ((eq? res 0)
                     (balance #f sym #f))
                  (res
                     (balance
                        (put-symbol (ref node 1) sym)
                        (ref node 2)
                        (ref node 3)))
                  (else
                     (balance
                        (ref node 1)
                        (ref node 2)
                        (put-symbol (ref node 3) sym)))))
            (tuple #false sym #false 1)))

      # note, only leaf strings for now
      (define (string->interned-symbol root str)
         (let ((old (maybe-lookup-symbol root str)))
            (if old
               (values root old)
               (let ((new (string->uninterned-symbol str)))
                  (values (put-symbol root new) new)))))


      #
      # BYTECODE INTERNING
      #

      (define is-less #false)
      (define is-equal #true)
      (define is-greater #null)

      (define (compare-bytes a b pos end)
         (if (eq? pos end)
            is-equal
            (let ((ab (ref a pos)) (bb (ref b pos)))
               (cond
                  ((eq? ab bb) (compare-bytes a b (+ pos 1) end))
                  ((lesser? ab bb) is-less)
                  (else is-greater)))))

      # by type first, so user code never comes back as privileged code; shorter is less,
      # otherwise lexical comparison from start
      (define (compare-code a b)
         (lets
            ((ta (type a))
             (tb (type b))
             (as (sizeb a))
             (bs (sizeb b)))
            (cond
               ((not (eq? ta tb)) (if (lesser? ta tb) is-less is-greater))
               ((eq? as bs) (compare-bytes a b 0 as))
               ((lesser? as bs) is-less)
               (else is-greater))))

      # fixme: should occasionally balance the tree

      # codes bcode value → codes'
      (define (insert-code codes bcode value)
         (if codes
            (lets
               ((l k v r codes)
                (res (compare-code k bcode)))
               (cond
                  ((eq? res is-equal)
                     (tuple l bcode value r))
                  ((eq? res is-less)
                     (tuple (insert-code l bcode value) k v r))
                  (else
                     (tuple l k v (insert-code r bcode value)))))
            (tuple #false bcode value #false)))

       # codes bcode → bcode' | #false
       (define (lookup-code codes bcode)
         (if codes
            (lets
               ((l k v r codes)
                (res (compare-code k bcode)))
               (cond
                  ((eq? res is-equal) v)
                  ((eq? res is-less) (lookup-code l bcode))
                  (else (lookup-code r bcode))))
            #false))

      # codes bcode → codes(') bcode(')
      (define (intern-code codes bcode)
         (let ((res (lookup-code codes bcode)))
            (if res
               (values codes res)
               (values (insert-code codes bcode bcode) bcode))))

      (define (intern-symbols sexp)
         (cond
            ((symbol? sexp)
               (string->symbol (ref sexp 1)))
            ((pair? sexp)
               (cons (intern-symbols (car sexp)) (intern-symbols (cdr sexp))))
            (else sexp)))

      # interner state, kept by the runtime: (symbol-tree . code-tree)

      # (sym ...) ((bcode . value) ...) → interner
      (define (make-interner symbol-list codes)
         (cons
            (fold put-symbol empty-symbol-tree symbol-list)
            (fold (λ (codes pair) (insert-code codes (car pair) (cdr pair))) #false codes)))

      # interner string|bytecode → interner' symbol|bytecode
      (define (interner-intern interner x)
         (lets ((root codes interner))
            (if (string? x)
               (lets ((root sym (string->interned-symbol root x)))
                  (values (cons root codes) sym))
               (lets ((codes code (intern-code codes x)))
                  (values (cons root codes) code)))))))
