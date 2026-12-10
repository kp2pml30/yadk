#| doc
Hygienic Macros

This library implements hygienic macro expansion. The role of this library is to construct the transformer
functions out of the usual define-syntax definitions as specified in R7RS Scheme.

A macro mainly consists of a set of patterns to be tried on code. If one of them matches, then the corresponding
rewrite rule is used to transform the expression. A pattern may contain literals, which means symbols that must
be the same as in the pattern, and rest are generally used as syntax variables. A syntax variable is matched to
any expression in the input expression, and it can be used to place the expression somewhere in the rewrite rule.

It is also possible to use the ellipsis pattern, denoted by suffixing a pattern ..., which means that the
pattern may occur zero or more times. Suffixing a syntax variable bound within such pattern with ... in the
rewrite rule causes all of the matches to be added.
|#

(define-library (owl syntax-rules)

   (import
      (owl core)
      (owl list)
      (owl ff)
      (owl equal)
      (owl symbol)
      (owl gensym)
      (owl list-extra)
      (owl math)
      (only (owl render) str)
      (only (owl syscall) error)
      (owl proof))

   (export
      define-syntax
      new-define-syntax-transformer)

   (begin

      # copied from (owl env) to avoid a circular dependency for now
      (define lookup # <- to be replaced with env-get
         (let ((undefined (tuple 'undefined)))
            (λ (env key)
               (get env key undefined))))

      (define env-get-raw get)

      (define (env-get env key def)
         (tuple-case (lookup env key)
            ((defined val)
               (tuple-case val
                  ((value v) v)
                  (else def)))
            (else def)))

      (define empty-env
         (put empty 'syntax 'env))

      #
      # UTILS
      #

      (define implicit-literals
         (append
            '(lambda quote if ...)
            (map (lambda (x) (ref x 1)) primops)))


      # env = ff of symbol ->
      #          (literal . value)
      #          (bound . value)    a pattern variable
      #          ([depth] . values)
      #          (other . value)    bound, but not value (macro, prim)
      #          (toplevel . value) the value at definition time, quoted
      #          (fresh . symbol)   a gensym for a symbol unbound at definition time or bound by the template

      # to be sum values later
      (define (literal? binding)
         (and (pair? binding) (eq? (car binding) 'literal)))

      (define (bound? binding)
         (and (pair? binding) (eq? (car binding) 'bound)))

      (define (other? binding)
         (and (pair? binding) (eq? (car binding) 'other)))

      (define (toplevel? binding)
         (and (pair? binding) (eq? (car binding) 'toplevel)))

      (define (fresh? binding)
         (and (pair? binding) (eq? (car binding) 'fresh)))

      (define (ellipsis? binding)
         (and (pair? binding)
         (number? (car binding))))

      (define (env-bind env key val)
         (put env key (cons 'bound val)))

      (define (ellipsis-pattern? exp)
         (and (pair? exp)
            (pair? (cdr exp))
            (eq? (cadr exp) '...)))

      (define gensym-key (list 'gensym))

      (define get-gensym
         # special key under which a fresh gensym is kept
         (lambda (env)
            (let ((val (get env gensym-key)))
               (if val
                  (values
                     (put env gensym-key (gensym val))
                     val)
                  (let ((first (gensym 'x)))
                     (values
                        (put env gensym-key (gensym first))
                        first))))))

      (define (inherit-gensym env envp)
         (put env gensym-key
            (get envp gensym-key)))


      #
      # MATCHING: pattern + expression -> environment
      #

      # start a new list at given depth constructing the path to it if necessary
      (define (new-ellipsis lst depth)
         (cond
            ((eq? depth 1)
               (append lst '(())))
            ((null? lst)
               (new-ellipsis '(()) depth))
            (else
               (led lst
                  (- (length lst) 1)
                  (lambda (elem)
                     (new-ellipsis elem (- depth 1)))))))

      (define (push-ellipsis lst depth val)
         (cond
            ((eq? depth 1)
               (append lst (list val)))
            ((null? lst)
               (error "bug: push-ellipsis null at " depth))
            (else
               (led lst (- (length lst) 1)
                  (lambda (elem)
                     (push-ellipsis elem (- depth 1) val))))))

      (example
         (new-ellipsis '() 1) = '(())
         (new-ellipsis '(a) 1) = '(a ())
         (new-ellipsis '(a (b c)) 2) = '(a (b c ()))
         (push-ellipsis '(a b c) 1 'd) = '(a b c d)
         (push-ellipsis '((a b) (c d)) 2 'e) = '((a b) (c d e))
         )

      (define (env-store env key ellipsis-depth val)
         (let ((stored (get env key #f)))
            (cond
               ((not stored)
                  (if (eq? ellipsis-depth 0)
                     (env-bind env key val)
                     (error "env-store: depth " ellipsis-depth)))
               ((ellipsis? stored)
                  (if (= ellipsis-depth (car stored)) # matching ellipsis
                     (put env key
                        (cons ellipsis-depth
                           (push-ellipsis (cdr stored) ellipsis-depth val)))
                     (error "mismatching ellipsis depth" ellipsis-depth)))
               (else
                  (error "env-store: not an ellipsis: " val)))))

      (define (symbols-of exp)
         (cond
            ((pair? exp)
               (union (symbols-of (car exp))
                      (symbols-of (cdr exp))))
            ((symbol? exp)
               (list exp))
            (else null)))

      (define (syntax-variables exp env)
         (remove
            (lambda (x) (literal? (get env x)))
            (diff
               (symbols-of exp)
               implicit-literals)))

      # -> env | #f (cannot be empty env)
      (define (new-ellipsis-variables env vars depth)
         (fold
            (lambda (env var)
               (let ((val (get env var)))
                  (cond
                     ((not env)
                        #f)
                     ((not val)
                        # (put env var (cons depth (new-ellipsis null depth)))
                        (put env var (list depth))
                        )
                     ((eq? depth (car val))
                        (put env var
                           (cons depth (new-ellipsis (cdr val) (- depth 1)))))
                     ((equal? (car val) (- depth 1))
                        # override with a deeper ellipsis. should also check emptiness.
                        (put env var
                           (cons depth (new-ellipsis (cdr val) (- depth 1)))))
                     # (#t
                     #   (put env var
                     #      (cons (car val)
                     #         (new-ellipsis (cdr val) (- depth 1)))))
                     (else
                        # (print "new-ellipsis-vars: failed to make " var " at depth " depth " vs " val)
                        #f))))
             env vars))

      (define (match exp pattern env depth ok fail)
         (cond
            ((ellipsis-pattern? pattern)
               (if (list? exp)
                  (lets ((vars (syntax-variables (car pattern) env))
                         (env (new-ellipsis-variables env vars (+ depth 1))))
                     (if env
                        (let loop ((env env) (exp exp) (fail fail))
                           (if (null? exp)
                              (match exp (cddr pattern) env depth ok fail)
                              (let ((backtrack (lambda () (match exp (cddr pattern) env depth ok fail))))
                                 (match (car exp) (car pattern) env (+ depth 1)
                                    (lambda (env fail)
                                       (loop env (cdr exp) fail))
                                    backtrack))))
                        (fail)))
                  (fail)))
            ((pair? pattern)
               (if (pair? exp)
                  # car and cdr must match, or call fail
                  (match (car exp) (car pattern) env depth
                     (lambda (env fail)
                        # fail may backtrack to another interpretation of car, so use it
                        (match (cdr exp) (cdr pattern) env depth ok fail))
                     fail)
                  (fail)))
            ((eq? pattern '_)
               (ok env fail))
            ((symbol? pattern)
               (let ((val (get env pattern)))
                  (cond
                     ((not val)
                        (ok (env-store env pattern depth exp) fail))
                     ((bound? val)
                        (if (eq? exp (cdr val))
                           (ok env fail)
                           (fail)))
                     ((literal? val)
                        (if (eq? exp pattern)
                           (ok env fail)
                           (fail)))
                     ((and (pair? val) (equal? depth (car val)))
                        (ok (env-store env pattern depth exp) fail))
                     (else
                        # (print "Unknown match to " val)
                        (fail)
                        ))))
            ((eq? pattern exp)
               (ok env fail))
            (else
               (fail))))





      #
      # REWRITING: pattern + environment -> term
      #

      # env = ff of key -> (depth . val), depth=0 = fixed value

      (define (pick-list lst pos ok fail)
         (cond
            ((null? lst) (fail))
            ((eq? pos 0) (ok (car lst)))
            (else
               (pick-list (cdr lst) (- pos 1) ok fail))))

      (define (pick-ellipsis-value env path ok fail)
         (cond
            ((null? env)
               (fail))
            ((null? (cdr path))
               (pick-list env (car path) ok fail))
            (else
               (pick-list env (car path)
                  (lambda (env)
                     (pick-ellipsis-value env (cdr path) ok fail))
                  fail))))

      # testing

      (define (test-ok env x) (list 'ok x))
      (define (test-fail) (list 'fail))

      (define (pick-ellipsis binding path ok fail)
         (lets ((depth (car binding))
                (env (cdr binding)))
            (if (= (length path) depth)
               (pick-ellipsis-value env path ok fail)
               (begin
                  # maybe allow later
                 #  (print "pick-ellipsis: mismatching depth: path " path ", depth " depth)
                  (fail)))))



      # template env path Ok Fail -> (ok env val) | (fail)
      # path = (offset ...). In a quoted part of the template only pattern variables are replaced (in a
      # quasiquote, up to an unquote; nested quasiquotes are not counted):
      # other symbols are data and stay as written
      (define (rewrite pattern env path ok fail)
         (let rewrite ((pattern pattern) (env env) (path path) (quoted #false) (ok ok) (fail fail))
            (cond
               ((ellipsis-pattern? pattern) # (a ... . rest )
                  # extend path until rewrite fails
                  (let loop ((nth 0) (loop-env env) (vals '()))
                     (rewrite (car pattern) loop-env (append path (list nth)) quoted
                        (lambda (loop-env done)
                           # env comes back, ignored (holds gensyms), resume original,
                           # but copy gensym
                           (loop (+ nth 1)
                              (inherit-gensym env loop-env)
                              (cons done vals)))
                        (lambda ()
                           (rewrite (cddr pattern) env path quoted
                              (lambda (env tail)
                                 (ok
                                    (inherit-gensym env loop-env)
                                    (append (reverse vals) tail)))
                              fail)))))
               # in a quasiquote (quoted is quasi), the argument of an unquote is code again
               ((and (eq? quoted 'quasi) (pair? pattern) (memq (car pattern) '(unquote unquote-splicing)) (pair? (cdr pattern)))
                  (rewrite (cdr pattern) env path #false
                     (lambda (env tl) (ok env (cons (car pattern) tl)))
                     fail))
               ((pair? pattern)
                  (let ((quoted
                           (or quoted
                              (and (eq? (car pattern) 'quote) (pair? (cdr pattern)))
                              (and (eq? (car pattern) 'quasiquote) (pair? (cdr pattern)) 'quasi))))
                     (rewrite (car pattern) env path quoted
                        (lambda (env hd)
                           (rewrite (cdr pattern) env path quoted
                              (lambda (env tl)
                                 (ok env (cons hd tl)))
                              fail))
                        fail)))
               ((symbol? pattern)
                  (let ((val (get env pattern)))
                     (cond
                        ((literal? val)
                           (ok env pattern))
                        ((ellipsis? val)
                           (pick-ellipsis val path
                              (lambda (val)
                                 (ok env val))
                              fail))
                        ((bound? val)
                           (ok env (cdr val)))
                        ((or (other? val) quoted)
                           (ok env pattern))
                        ((or (toplevel? val) (fresh? val))
                           (ok env (cdr val)))
                        ((not val) # unbound, gensym
                           (lets ((env val (get-gensym env)))
                              (ok
                                 (put env pattern (cons 'fresh val))
                                 val)))
                        (else
                           (error "invalid environment node: " val)))))
               (else
                  (ok env pattern)))))

      (define (test-rewrite pat env)
         (rewrite pat (list->ff env)
            '()
            test-ok test-fail))

      (example
         (test-rewrite '(a b c) '((a bound . A) (b bound . B) (c literal)))
            = '(ok (A B c))

         (test-rewrite '(a ... b ...)
               '((a 1 a1 a2 a3)
                 (b 1 b1 b2 b3)))
             = '(ok (a1 a2 a3 b1 b2 b3))

         (test-rewrite '((a b) ...)
               '((a 1 a1 a2 a3)
                 (b 1 b1 b2 b3)))
             = '(ok ((a1 b1) (a2 b2) (a3 b3)))

         (test-rewrite '((a b ...) ...)
               '((a 1 a1 a2)
                 (b 2 (b1 b2 b3) (B1 B2 B3))))
             = '(ok ((a1 b1 b2 b3) (a2 B1 B2 B3)))

         (test-rewrite '(x y z) '())
             = '(ok (g1 g2 g3))

         (test-rewrite '(x (a x) ... x)
               '((a 1 a1 a2)))
             = '(ok (g1 (a1 g1) (a2 g1) g1))

         (test-rewrite '((a x) ...)
               '((a 1 a1 a2)))
             = '(ok ((a1 g1) (a2 g2)))

      )



      # rewrite + match test

      (define (test-match exp pat lits rewrite-pat target)
         (lets ((fresh (gensym (list exp pat rewrite)))
                (env (fold (lambda (env x) (put env x (cons 'literal x))) empty-env lits))
                (outcome
                  (match exp pat env 0
                     (lambda (env fail)
                        (rewrite rewrite-pat
                           (put env gensym-key fresh)
                           '()
                           test-ok
                           fail))
                     test-fail)))
            (if (equal? outcome (list 'ok target))
               42 # (print "OK " exp " -> " target)
               (error "ERROR " (str exp " -> " outcome)))))


         (test-match
            '(1 2 3)
            '(a b ...)
            '()
            '(111 a b ... b ... 111)
            '(111 1 2 3 2 3 111)
            )

         (test-match
            '(11 (1 2 3) (10 20 30))
            '(x (a b ...) ...)
            '()
            '(x (a b ...) ...)
            '(11 (1 2 3) (10 20 30))
            )

         (test-match
            '(100 1 2 100 3 4)
            '(x a ... x b ...)
            '()
            '(a ... b ...)
            '(1 2 3 4))

         (test-match
            '(x 1 2 x 3 4)
            '(x a ... x b ...)
            '(x)
            '(a ... b ...)
            '(1 2 3 4))


      (define (maybe-quote val)
         (if (or (pair? val) (symbol? val))
            (list 'quote val)
            val))

      (define (maybe-add-definition toplevel)
         (lambda (env key)
            (lets
               ((undefined (list 'no))
                (val (env-get toplevel key undefined)))
               (if (eq? val undefined)
                  (let ((val (env-get-raw toplevel key undefined)))
                     (if (eq? val undefined)
                        env
                        (put env key
                           (cons 'other val))))
                  (put env key
                     (cons 'toplevel (maybe-quote val)))))))

      (define (formal-symbols x)
         (cond
            ((eq? x '...) #n)
            ((symbol? x) (list x))
            ((pair? x) (append (formal-symbols (car x)) (formal-symbols (cdr x))))
            (else #n)))

      (define (binding-names bindings)
         (if (pair? bindings)
            (append
               (if (pair? (car bindings)) (formal-symbols (caar bindings)) #n)
               (binding-names (cdr bindings)))
            #n))

      # the symbols the forms of template t bind
      (define (template-binders t)
         (define (binders-here head rest)
            (cond
               ((memq head '(define _define define-values define-syntax lambda λ rlambda))
                  (formal-symbols (car rest)))
               ((memq head '(let let* letrec letrec*))
                  (if (and (symbol? (car rest)) (pair? (cdr rest)))
                     (cons (car rest) (binding-names (cadr rest)))
                     (binding-names (car rest))))
               ((memq head '(do let-values let*-values))
                  (binding-names (car rest)))
               ((eq? head 'case-lambda)
                  (fold (lambda (out c) (if (pair? c) (append (formal-symbols (car c)) out) out)) #n rest))
               ((eq? head 'lets)
                  (fold
                     (lambda (out b)
                        (if (pair? b)
                           (append (remove (lambda (x) (eq? x '<-)) (formal-symbols (reverse (cdr (reverse b))))) out)
                           out))
                     #n
                     (if (list? (car rest)) (car rest) #n)))
               (else #n)))
         (cond
            ((not (pair? t)) #n)
            ((eq? (car t) 'quote) #n)
            (else
               (append
                  (if (and (symbol? (car t)) (pair? (cdr t))) (binders-here (car t) (cdr t)) #n)
                  (let loop ((t t))
                     (if (pair? t) (append (template-binders (car t)) (loop (cdr t))) #n))))))

      (define (make-transformer lits pats targets toplevel)
         (lets ((lits (append implicit-literals lits))
                (env (fold (lambda (env x) (put env x (cons 'literal x))) empty-env lits))
                (fresh (gensym (list lits pats targets))) # optimization
                (bound (syntax-variables pats env))
                (used (syntax-variables targets env))
                # syntax variables not bound within a pattern → toplevel references, or gensyms when
                # unbound at definition time or bound by the template itself
                (required (diff (diff used bound) (template-binders targets)))
                (env (fold (maybe-add-definition toplevel) env required)))
            (lambda (form free)
               (let ((env (put env gensym-key (gensym (list fresh free)))))
                  (let loop ((pats pats) (targets targets))
                     (if (null? pats)
                        #f
                        (match
                           (cdr form)               # do not match the first value, which is whatever the macro name happens
                           (cdr (car pats))         # to be after renaming etc
                           (env-bind env            # bind the name of the original macro to the actual matched value
                              (caar pats)
                              (car form))
                            0
                           (lambda (env fail)
                              (rewrite (car targets) env '()
                                 (lambda (env result)
                                    (cons result (get env gensym-key)))
                                 fail))
                           (lambda ()
                              (loop (cdr pats) (cdr targets))))))))))

      # a macro is a procedure of the form and the free names → (form' . free') | #f

      (_define-macro xlet
         (lambda (form free)
            (cons 42 free)))

      (example
         (xlet ((foo 100)) foo) = 42)

      (define new-define-syntax-transformer
         (make-transformer
            '(define-syntax syntax-rules
              _define-macro *toplevel*)
            '(
               (define-syntax name
                  (syntax-rules literals
                     (pattern template)
                     ...))
             )
            '(
               (_define-macro name
                  (make-transformer
                     (quote (name . literals))
                     (quote (pattern ...))
                     (quote (template ...))
                     *toplevel*))
            )
            # empty
            *toplevel* # get make-transformer
            ))

      # definer definition via macro api
      (_define-macro define-syntax new-define-syntax-transformer)

      (define-syntax xlet
         (syntax-rules ()
            ((xlet ((var val) ...) . body)
               ((lambda (var ...) . body) val ...))))

      (example
         (xlet ((a 1) (b 2)) (list a b)) = '(1 2))

))

