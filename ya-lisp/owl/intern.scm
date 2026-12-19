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
      (owl symbol)
      (only (owl bytevector) bytes-compare))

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
         (if (and (eq? (type s1) type-string) (eq? (type s2) type-string))
            (bytes-compare s1 s2) # walk's order on byte strings
            (walk (str-iter s1) (str-iter s2))))

      (define (string->uninterned-symbol str)
         (mkt type-symbol str))

      (define (height node)
         (if node (ref node 4) 0))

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
         (let ((hl (height l)) (hr (height r)))
            (tuple l s r (+ 1 (if (lesser? hl hr) hr hl)))))

      # AVL: subtree heights differ by at most 1
      (define (balance l sym r)
         (let ((hl (height l)) (hr (height r)))
            (cond
               ((lesser? (+ hr 1) hl)
                  (lets ((A x B _ l))
                     (if (lesser? (height A) (height B))
                        (lets ((B1 y B2 _ B))
                           (cons-tree (cons-tree A x B1) y (cons-tree B2 sym r)))
                        (cons-tree A x (cons-tree B sym r)))))
               ((lesser? (+ hl 1) hr)
                  (lets ((B x C _ r))
                     (if (lesser? (height C) (height B))
                        (lets ((B1 y B2 _ B))
                           (cons-tree (cons-tree l sym B1) y (cons-tree B2 x C)))
                        (cons-tree (cons-tree l sym B) x C))))
               (else
                  (cons-tree l sym r)))))

      # node is a balanced tree of symbols (F | (Tuple L sym R height))
      (define (put-symbol node sym)
         (if node
            (lets
               ((this (ref node 2))
                (res (compare (symbol->string sym) (symbol->string this))))
               (cond
                  ((eq? res 0) node)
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

      # shorter is less, otherwase lexical comparison from start
      (define (compare-code a b)
         (lets
            ((as (sizeb a))
             (bs (sizeb b)))
            (cond
               ((eq? as bs)
                  (let ((res (bytes-compare a b)))
                     (cond
                        ((eq? res 0) is-equal)
                        (res is-greater)
                        (else is-less))))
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

      # syms → their count if their names descend strictly, else #false
      (define (descending syms)
         (let loop ((syms syms) (n 0))
            (cond
               ((null? syms) n)
               ((null? (cdr syms)) (+ n 1))
               ((memq (compare (symbol->string (car syms)) (symbol->string (cadr syms))) '(#false 0)) #false)
               (else (loop (cdr syms) (+ n 1))))))

      # the first n of descending syms → a tree of them, the greater on the left as put-symbol puts them, the rest
      (define (sorted->tree syms n)
         (if (eq? n 0)
            (values #false syms)
            (lets ((nl (>> (- n 1) 1))
                   (l syms (sorted->tree syms nl))
                   (r rest (sorted->tree (cdr syms) (- n 1 nl))))
               (values (cons-tree l (car syms) r) rest))))

      # (sym ...) ((bcode . value) ...) → interner, faster for syms in descending order
      (define (make-interner symbol-list codes)
         (cons
            (let ((n (descending symbol-list)))
               (if n
                  (lets ((tree _ (sorted->tree symbol-list n))) tree)
                  (fold put-symbol empty-symbol-tree symbol-list)))
            (fold (λ (codes pair) (insert-code codes (car pair) (cdr pair))) #false codes)))

      # interner string|(string ...)|bytecode → interner' symbol|(symbol ...)|bytecode
      (define (interner-intern interner x)
         (lets ((root codes interner))
            (cond
               ((string? x)
                  (lets ((root sym (string->interned-symbol root x)))
                     (values (cons root codes) sym)))
               ((or (pair? x) (null? x))
                  (let loop ((root root) (xs x) (out #n))
                     (if (null? xs)
                        (values (cons root codes) (reverse out))
                        (lets ((root sym (string->interned-symbol root (car xs))))
                           (loop root (cdr xs) (cons sym out))))))
               (else
                  (lets ((codes code (intern-code codes x)))
                     (values (cons root codes) code))))))))
