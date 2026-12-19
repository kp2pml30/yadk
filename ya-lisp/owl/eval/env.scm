#| doc
Environment

Evaluation happens in an environment. An environment maps variables to values. This library
defines operations on the environment structure used by the compiler.
|#

(define-library (owl eval env)

   (export
      lookup env-bind
      empty-env
      apply-env env-fold
      verbose-vm-error prim-opcodes opcode->wrapper primop-of primitive?
      current-library-key
      profile-label-key
      env-set-macro *tabula-rasa* env-del
      env-get # env key default → val | default
      env-del # env key → env'
      env-set # env-set env key val → env'
      env-keep # env (name → name' | #false) → env'
      env-get-raw # env key → value      -- temporary
      env-put-raw # env key value → env' -- temporary
      env-keys # env → (key ...)
      )

   (import
      (owl core)
      (owl ff)
      (owl function)
      (owl list)
      (owl list-extra)
      (owl tuple)
      (owl symbol)
      (owl string)
      (owl render)
      (owl equal)
      (owl math)
      (owl eval data)
      (scheme base)
      (scheme cxr))

   (begin

      (define empty-env empty)

      (define env-del del)

      (define current-library-key '*owl-source*) # toplevel value storing what is being loaded atm

      (define profile-label-key 1) # with YA_PROF, the bytes the code of a definition ends with

      (define lookup # <- to be replaced with env-get
         (let ((undefined (tuple 'undefined)))
            (λ (env key)
               (get env key undefined))))

      # get a value from env, or return def if not there or not a value
      (define (env-get env key def)
         (tuple-case (lookup env key)
            ((defined val)
               (tuple-case val
                  ((value v) v)
                  (else def)))
            (else def)))

      (define env-get-raw get)

      (define env-put-raw put)

      (define (env-set env key val)
         (put env key
            (tuple 'defined
               (tuple 'value val))))

      (define (env-set-macro env key transformer)
         (put env key
            (tuple 'macro transformer)))

      (define-syntax invoke
         (syntax-rules ()
            ((invoke module name arg ...)
               ((env-get module (quote name)
                  (λ (arg ...)
                     (error "invoke: failed to invoke "
                        (cons (quote name)
                           (list arg ...)))))
                  arg ...))))

      # mark an argument list (possibly improper list of symbols) as bound
      (define env-bind
         (let ((bound (tuple 'bound)))
            (λ (env keys)
               (let loop ((env env) (keys keys))
                  (cond
                     ((null? keys) env)
                     ((pair? keys)
                        (loop (put env (car keys) bound) (cdr keys)))
                     (else # improper argument list
                        (put env keys bound)))))))

      #
      # apply-env
      #

      # this compiler pass maps sexps to sexps where each free
      # occurence of a variable is replaced by it's value

      # this is functionally equivalent to making a big
      # (((lambda (name ..) exp) value)), but the compiler currently
      # handles values occurring in the sexp itself a bit more efficiently

      (define (value-exp val)
         # represent the literal value val safely as an s-exp
         (if (or (pair? val) (symbol? val))
            (list 'quote val)
            val))

      (define (handle-symbol exp env fail)
         # (print (list 'handle-symbol exp 'being (lookup env exp)))
         (tuple-case (lookup env exp)
            ((bound) exp)
            ((defined defn)
               (tuple-case defn
                  ((value val)
                     (value-exp val))
                  (else is funny
                     (fail (list "funny defined value: " funny)))))
            ((undefined)
               (fail (list "What is"
                  (bytes->string (foldr render '() (list "'" exp "'?"))))))
            (else is bad
               (fail (list "The symbol" exp "has a funny value: '" bad "'")))))

      (define (formals-cool? call)
         (let ((formals (cadr call)))
            (let loop ((formals formals))
               (cond
                  ((and (pair? formals) (symbol? (car formals)))
                     (loop (cdr formals)))
                  ((symbol? formals) #true)
                  ((null? formals) #true)
                  (else #false)))))

      (define (walker env fail)
         (define (walk exp)
            # (print (list 'walk exp))
            (cond
               ((null? exp)
                  # allow null as a self-evaluating form
                  (list 'quote exp))
               ((list? exp)
                  (case (car exp)
                     ((lambda)
                        (if (and (= (length exp) 3) (formals-cool? exp))
                           (list 'lambda (cadr exp)
                              ((walker (env-bind env (cadr exp)) fail)
                                 (caddr exp)))
                           (fail (list "funny lambda: " exp))))
                     ((rlambda)
                        (if (and (= (length exp) 4) (formals-cool? exp))
                           (let ((walk (walker (env-bind env (cadr exp)) fail)))
                              (list 'rlambda
                                 (cadr exp)
                                 (map walk (caddr exp))
                                 (walk (car (cdddr exp)))))
                           (fail (list "funny rlambda: " (list exp 'len (length exp) 'forms (formals-cool? exp))))))
                     ((values receive _branch)
                        (cons (car exp)
                           (map walk (cdr exp))))
                     ((quote) exp)
                     (else
                        (map walk exp))))
               ((symbol? exp)
                  (handle-symbol exp env fail))
               ((pair? exp)
                  (fail (list "improper code: " exp)))
               ((number? exp)
                  exp)
               (else
                  (list 'quote exp))))
         walk)

      # drop definitions from env to unbound occurrences in exp
      # after macros have been expanded

      (define (apply-env exp env)
         (call/cc
            (λ (ret)
               (ok
                  ((walker env (B ret fail)) exp)
                  env
                  ))))

      (define (env-fold o s ff)
         (ff-fold o s ff))


      # Functions can be bytecode, procedures or closures, where in the latter
      # two cases the first field contains the underlying bytecode/procedure.
      (define (subfunction-of? val sub)
         (cond
            ((eq? val sub) #true)
            ((function? val)
               (subfunction-of? (ref val 1) sub))
            (else #false)))

      (define (maybe-names env x)
               (ff-fold
                  (lambda (found key val)
                        (if (eq? (ref val 1) 'defined) # otherwise macro
                           (let ((value (ref (ref val 2) 2)))
                              (if (subfunction-of? value x)
                                 (cons key found)
                                 found))
                           found))
                  '() env))


      (define max-arg-length 80)

      (define (bounded-render x)
         (let ((res (render x null)))
            (list->string
               (if (> (length res) max-arg-length)
                  (append (take res (- max-arg-length 3)) (list #\. #\. #\.))
                  res))))

      (define (find-name env fn r1)
         (let ((names # can be many, up to nine billion
            (if (subfunction-of? r1 fn)
               (maybe-names env r1)
               (maybe-names env fn))))
            (cond
               ((null? names)
                  "#<anonymous>")
               ((null? (cdr names))
                  (car names))
               (else
                  (str "One of the functions " names)))))


      (define (render-arguments args)
         (foldr
            (lambda (a b) (str "\n - " (bounded-render a) b))
            ""
            args))

      # VM error → message, functions named as in env
      (define (verbose-vm-error env opcode a b)
         (case opcode
            ((60)
               (if (null? b)
                  "arity error"
                  (lets
                     ((fn a)
                      (required (ref b 1))
                      (given (ref b 2))
                      (regs (cddr (tuple->list b)))
                      (r1 (cadr regs))
                      (args (cdddr regs)))
                     (cond
                        ((eq? required 0) # see bind and mkt in core
                           (str (find-name env fn r1) " is an operator, not a value"))
                        ((null? args)
                           "arity error with no arguments")
                        ((function? (car args))
                           # most likely a regular function call with a continuation argument,
                           # but can also be a return with arity error to continuation where the first
                           # argument just happens to be a function
                           (str (find-name env fn r1) " was called with " (- given 1) " instead of " (- required 1) " arguments:"
                              (render-arguments (cdr args))))
                        (else
                           (str "returning " given " instead of " required " values:"
                              (render-arguments args)))))))
            ((57)
               (lets ((needed given r1 b))
                  (str (find-name env a r1) " was called with " (- given 1) " instead of at least "
                     (- needed 1) " arguments")))
            ((0)
               (str "bad call: operator " (bounded-render a)))
            ((259)
               (str "bad call: no code in " (bounded-render a)))
            ((105)
               (str "car on non-pair " (bounded-render a)))
            ((169)
               (str "cdr on non-pair " (bounded-render a)))
            ((32)
               (str "bind: not a tuple of " b " fields: " (bounded-render a)))
            ((35)
               (str "listuple: bad type, size or list: " (bounded-render a)))
            ((59)
               (str "raw: bad type " (bounded-render a)))
            ((11 12)
               (str (if (eq? opcode 11) "get" "put") ": not a finite function: " (bounded-render a)))
            ((18 21 22 26 29 33 39 58)
               (let ((name (cdr (assq opcode '((18 . "fxand") (21 . "fx-") (22 . "fx+") (26 . "fxqr")
                                                (29 . "fxior") (33 . "fxxor") (39 . "fx*") (58 . "fx>>"))))))
                  (cond
                     ((not (memq (type a) (list type-fix+ type-fix-)))
                        (str name ": not a fixnum: " (bounded-render a)))
                     ((eq? opcode 26)
                        "fxqr: division by zero")
                     (else
                        (str "fx>>: shift by more than 24 bits: " (bounded-render a))))))
            ((62)
               (if (string? a)
                  (str a ": " (bounded-render b))
                  (str "ext: no declared function " (bounded-render a))))
            ((256)
               (str "unimplemented opcode " a))
            (else
               (str "VM error " opcode " on " (bounded-render a) " " (bounded-render b)))))

      # ff of wrapper-fn → opcode
      (define prim-opcodes
         (fold
            (λ (ff node)
               (put ff (ref node 5) (ref node 2)))
            empty primops))

      # ff of opcode → wrapper
      (define opcode->wrapper
         (fold
            (λ (ff node)
               (put ff (ref node 2) (ref node 5)))
            empty primops))

      # later check type, get first opcode and compare to primop wrapper
      # move elsewhere
      (define (primop-of val)
         (cond
            ((get prim-opcodes val #false) => self)
            ((not (bytecode? val)) #false)
            ((equal? val mkt) 23) # by bytes, see core
            ((equal? val bind) 32)
            (else #false)))

      # only special forms supported by the compiler, no primops etc
      (define *tabula-rasa*
         (list->ff
            (list
               (cons 'lambda  (tuple 'special 'lambda))
               (cons 'quote   (tuple 'special 'quote))
               (cons 'rlambda (tuple 'special 'rlambda)) # letrec etc, removed in compilation
               (cons 'receive (tuple 'special 'receive)) # generate continuation to receive multiple values during compilation
               (cons '_branch (tuple 'special '_branch)) # if
               (cons '_define (tuple 'special '_define)) # handled by the loader
               (cons 'values   (tuple 'special 'values))))) # ends up as as regular call to continuation during compilation

      # take a subset of env
      (define (env-keep env namer)
         (env-fold
            (λ (out name value)
               (let ((name (namer name)))
                  (if name (put out name value) out)))
            empty env))

      (define (env-keys env)
         (ff-fold (λ (words key value) (cons key words)) #n env))

      (define primitive? primop-of)
))
