#| doc
Loading

Reads source files, evaluates their forms in order and keeps the library
machinery: define-library, import with only, except, prefix and rename,
include, cond-expand, and loading a library from its source file when it is
first imported.
|#

(define-library (owl load)

   (export
      load-file           # env path → (ok value env) | (fail reason)
      print-load-error    # reason → bool, to stderr
      bind-toplevel
      library-key
      *owl-kernel*)

   (import
      (owl core)
      (owl list)
      (owl eval)
      (owl ff)
      (owl eval env)
      (owl eval data)
      (owl io)
      (owl port)
      (owl alist)
      (owl list-extra)
      (owl render)
      (owl string)
      (owl sexp)
      (owl symbol)
      (owl math integer)
      (owl syntax-rules)
      (only (owl parse) report-syntax-error syntax-error?)
      (owl function)
      (owl lazy)
      (owl macro)
      (scheme cxr)
      (scheme base))

   (begin

      # library (just the value of) containing only special forms, primops and define-syntax
      (define *owl-kernel*
         (fold
            (λ (env op)
               (env-set env (ref op 1) (ref op 5)))
            (env-set-macro
               *tabula-rasa* # from (owl env), env with only special form tags, no primops
               'define-syntax
               new-define-syntax-transformer)
            primops))

      (define (? x) #true)

      (define library-key '*libraries*)     # list of loaded libraries
      (define features-key '*features*)     # list of implementation feature symbols
      (define includes-key '*include-dirs*) # paths where to try to load includes from

      (define definition?
         (H match (list '_define symbol? ?)))

      (define macro-definition?
         (H match (list '_define-macro symbol? ?)))

      (define multi-definition?
         (H match (list '_define list? ?)))

      # a list ending in a list prints the latter on the next line, indented
      (define (print-load-error lst)
         (define (nested? lst)
            (and (pair? lst) (null? (cdr lst)) (list? (car lst))))
         (define (format-error lst ind)
            (cond
               ((nested? lst)
                  (cons 10
                     (let ((ind (+ ind 2)))
                        (append (make-list ind 32) (format-error (car lst) ind)))))
               ((pair? lst)
                  (render (car lst)
                     (if (or (null? (cdr lst)) (nested? (cdr lst)))
                        (format-error (cdr lst) ind)
                        (cons 32 (format-error (cdr lst) ind)))))
               ((null? lst) '(10))
               (else (render lst '(10)))))
         (write-bytes stderr
            (format-error lst 0)))

      # (byte ...) → (sexp ...), syntax errors included as values
      (define (bytes->sexps bytes)
         (force-ll (byte-stream->sexp-stream bytes)))

      # → (exported-name ...) | #false
      (define (exported-names env lib-name)
         (let ((libp (alget (env-get env library-key #n) lib-name #f)))
            (if libp
               (env-fold (λ (out name value) (cons name out)) #n libp)
               #false)))

      # <export spec> = <identifier>
      #               | (rename <identifier_1> <identifier_2>)
      #               | (exports <lib)
      (define (build-export names env fail)
         (let loop ((names names) (unbound #n) (module empty-env))
            (cond
               ((null? names)
                  (cond
                     ((null? unbound) module)
                     ((null? (cdr unbound))
                        (fail (list "Undefined exported value:" (car unbound))))
                     (else
                        (fail (list "Undefined exports:" unbound)))))
               ((env-get-raw env (car names) #false) =>
                  (λ (value)
                     (loop (cdr names) unbound (env-put-raw module (car names) value))))
               ((and # swap name for (rename <local> <exported>)
                   (match `(rename ,symbol? ,symbol?) (car names))
                   (env-get-raw env (cadar names) #false)) =>
                  (λ (value)
                     (loop (cdr names) unbound (env-put-raw module (caddar names) value))))
               ((match `(exports ,list?) (car names))
                  (let ((exported (exported-names env (cadr (car names)))))
                     (if exported
                        (loop (append exported (cdr names)) unbound module)
                        (fail (list "Didn't find" (cadar names) "for exporting.")))))
               (else
                  (loop (cdr names) (cons (car names) unbound) module)))))

      (define import?
         (H match `(import . ,(λ (x) #true))))

      # used to get definiton of *toplevel*, which define-syntax needs
      (define (bind-toplevel env)
         (env-set env '*toplevel*
            (env-del env '*toplevel*)))

      # list starting with val?
      (define (headed? val exp)
         (and (pair? exp) (eq? val (car exp)) (list? exp)))

      # (define-library <name> <term> ...), with the export terms moved last
      (define (library-definition? exp)
         (and (headed? 'define-library exp) (pair? (cdr exp))))

      (define (export-term? term)
         (headed? 'export term))

      # (import <import set> ...)
      # <import set> = <library name>
      #              | (only <import set> <identifier> ...)
      #              | (except <import set> <identifier> ...)
      #              | (prefix <import set> <identifier>)
      #              | (rename <import set_1> (<identifier_a> <identifier_b>) ..)

      (define (symbols? exp)
         (and (list? exp) (every symbol? exp)))

      # ((a b) ...)
      (define (pairs? exp)
         (and (list? exp)
            (every (λ (x) (and (list? x) (= (length x) 2) (every symbol? x))) exp)))

      # → 'ok env | 'needed name | 'circular name, non-ok exists via fail
      (define (import-set->library iset libs fail)
         (cond
            ((alget libs iset #f) =>
               (λ (val)
                  (if (eq? val 'loading) # trying to reload something
                     (fail 'circular iset)
                     (values 'ok val))))
            ((match `(only ,? . ,symbols?) iset)
               (lets ((ok lib (import-set->library (cadr iset) libs fail)))
                  (values 'ok
                     (env-keep lib (λ (var) (if (memq var (cddr iset)) var #false))))))
            ((match `(except ,? . ,symbols?) iset)
               (lets ((ok is (import-set->library (cadr iset) libs fail)))
                  (values 'ok
                     (env-keep is (λ (var) (if (memq var (cddr iset)) #false var))))))
            ((match `(rename ,? . ,pairs?) iset)
               (lets ((ok lib (import-set->library (cadr iset) libs fail)))
                  (values 'ok
                     (env-keep lib
                        (λ (var)
                           (let ((val (assq var (cddr iset))))
                              (if val (cadr val) var)))))))
            ((match `(prefix ,? ,symbol?) iset)
               (lets
                  ((ok lib (import-set->library (cadr iset) libs fail))
                   (prefix (symbol->string (caddr iset))))
                  (values 'ok
                     (env-keep lib
                        (λ (var)
                           (string->symbol
                              (string-append prefix (symbol->string var))))))))
            (else
               (fail 'needed iset))))

      # (foo bar baz) → "/foo/bar/baz.scm"
      (define (library-name->path iset)
         (bytes->string
            (cons #\/
               (foldr
                  (λ (thing tl)
                     (append
                        (string->list (symbol->string thing))
                        (if (null? tl)
                           (string->list ".scm")
                           (cons #\/ tl))))
                  #n iset))))

      # try to find and parse contents of <path> and wrap to (begin ...) or call fail
      (define (load-include env path fail)
         (lets
            ((include-dirs (env-get env includes-key #n))
             (paths (map (λ (dir) (string-append dir (string-append "/" path))) include-dirs))
             (data (find self (map read-file paths))))
            (if data
               (let ((exps (list->sexps data "library fail" path)))
                  (if exps # all of the file parsed to a list of sexps
                     (cons 'begin exps)
                     (fail (list "Failed to parse contents of" path))))
               (fail (list "Couldn't find" path "from any of" include-dirs)))))

      # nonempty list of symbols or integers
      (define (valid-library-name? x)
         (and (pair? x) (list? x) (every (λ (x) (or (integer? x) (symbol? x))) x)))

      # try to load a library based on it's name and current include prefixes if
      # it is required by something being loaded and we don't have it yet
      # → 'ok x env | 'error x reason | 'not-found x _
      # load is load-exps, passed down because definitions cannot refer forward
      (define (try-autoload env iset load)
         (if (valid-library-name? iset) # (foo bar baz) → try to load "./foo/bar/baz.scm"
            (let
               ((exps
                  (call/cc
                     (λ (ret)
                        (load-include env
                           (library-name->path iset) (λ (why) (ret #false)))))))
               (if exps
                  (success (load env (cdr exps)) # drop begin
                     ((ok value env)
                        # we now have the library if it was defined in the file
                        (values 'ok env))
                     ((fail why)
                        (values 'error why)))
                  (values 'not-found (library-name->path iset))))
            (values 'error (list "Bad library name:" iset))))

      (define (any->string obj)
         (list->string (render obj #n)))

      (define (import-iset ret load)
         (lambda (env iset)
            (lets ((status lib (call/cc2 (λ (ret) (import-set->library iset (env-get env library-key #n) ret)))))
               (cond
                  ((eq? status 'needed)
                     (lets ((status env (try-autoload env lib load)))
                        (cond
                           ((eq? status 'ok)
                              # file loaded, did we get the library?
                              (lets ((status msg (import-set->library iset (env-get env library-key #n) (lambda (a b) (values a b)))))
                                 (if (eq? status 'needed)
                                    (ret (fail (list "Found file, but no library definition in it for" (str iset) ".")))
                                    ((import-iset ret load) env iset))))
                           ((eq? status 'error)
                              (ret (fail (list "Failed to load" lib "because" env))))
                           (else
                              (ret (fail (list "I didn't have or find library" (any->string lib))))))))
                  ((eq? status 'ok)
                     (env-fold env-put-raw env lib)) # <- TODO env op, should be in (owl env)
                  ((eq? status 'circular)
                     (ret (fail (list "Circular dependency causing reload of" (bytes->string (render lib #n))))))
                  (else
                     (ret (fail (list "BUG: bad library load status:" status))))))))

      (define (library-import env exps load)
         (lets/cc ret ()
            (ok "loaded"
               (fold (import-iset ret load) env exps))))

      (define (match-feature req feats libs fail)
         (cond
            ((memv req feats) #true) # a supported implementation feature
            ((symbol? req) #false)
            ((assv req libs) #true) # an available (loaded) library
            ((and (headed? 'not req) (= (length req) 2))
               (not (match-feature (cadr req) feats libs fail)))
            ((headed? 'and req)
               (every (λ (req) (match-feature req feats libs fail)) (cdr req)))
            ((headed? 'or req)
               (any (λ (req) (match-feature req feats libs fail)) (cdr req)))
            (else
               (fail (list "Weird feature requirement:" req)))))

      (define (choose-branch bs env fail)
         (cond
            ((null? bs) bs) # nothing matches, no else
            ((match `(else . ,list?) (car bs)) (cdar bs))
            ((pair? (car bs))
               (if (match-feature
                        (caar bs)
                        (env-get env features-key #n)
                        (env-get env library-key #n)
                        fail)
                  (cdar bs)
                  (choose-branch (cdr bs) env fail)))
            (else
               (fail (list "Funny cond-expand node:" bs)))))

      # -> success, fail is a cont to a regular fail
      (define (load-library exp env fail load)
         (cond
            ((null? exp) (fail "no export?"))
            ((headed? 'import (car exp))
               (success (library-import env (cdar exp) load)
                  ((ok value env)
                     (load-library (cdr exp) env fail load))
                  ((fail why)
                     (fail why))))
            ((headed? 'begin (car exp))
               (success (load env (cdar exp))
                  ((ok value env)
                     # continue on to other defines or export
                     (load-library (cdr exp) env fail load))
                  ((fail why)
                     (fail why))))
            ((headed? 'export (car exp))
               # build the export out of current env
               (ok (build-export (cdar exp) env fail) env))
            ((headed? 'include (car exp))
               (load-library
                  (foldr
                     (λ (path exp) (cons (load-include env path fail) exp))
                     (cdr exp) (cdar exp))
                  env fail load))
            ((headed? 'cond-expand (car exp))
               (load-library
                  (append (choose-branch (cdar exp) env fail) (cdr exp))
                  env fail load))
            (else
               (fail (list "unknown library term:" (car exp))))))

      # the environment libraries start from, *owl-kernel* if not set
      (define kernel-key '*kernel*)

      # variables which are added to the kernel when evaluating libraries
      (define library-exports
         (list
            library-key     # loaded libraries
            includes-key    # where to load libraries from
            features-key))  # implementation features

      # evaluate libraries in a blank kernel env (only primops, specials and define-syntax)
      # include just loaded *libraries* and *include-paths* from the current one to share them
      (define (load-define-library name terms env load)
         (lets/cc ret
            ((terms (append (remove export-term? terms) (filter export-term? terms)))
             (libs (env-get env library-key #n))
             # mark the current library as being loaded for circular dependency detection
             (env (env-set env library-key (alset libs name 'loading)))
             (fail
               (λ (reason)
                  (ret (fail (list "Library" name "failed:" reason)))))
             (kernel (env-get env kernel-key *owl-kernel*))
             (lib-env
               (fold
                  (λ (lib-env key) (env-set lib-env key (env-get env key #n)))
                  (env-set kernel kernel-key kernel) library-exports))
             (lib-env
                (bind-toplevel
                   (env-set lib-env current-library-key name))))
            (success (load-library terms lib-env fail load) # anything else must be incuded explicitly
               ((ok library lib-env)
                  (ok "library"
                     (env-set env library-key
                        (cons (cons name library)
                           (remove # drop the loading tag for this library
                              (B (C equal? name) car)
                              (env-get lib-env library-key #n)))))) # <- lib-env may also have just loaded dependency libs
               ((fail why)
                  (fail
                     (list "Library" name "failed to load because" why))))))

      (define (eval-form exp env load)
         (if (library-definition? exp)
            (load-define-library (cadr exp) (cddr exp) env load)
            (lets/cc ret
               ((abort (λ (why) (ret (fail (list "Macro expansion of" exp "failed:" why)))))
                (env exp (macro-expand exp env abort)))
               (cond
                  ((syntax-error? exp)
                     (report-syntax-error exp)
                     (fail (list "syntax errors")))
                  ((import? exp)
                     (success (library-import env (cdr exp) load)
                        ((ok value env)
                           (ok value env))
                        ((fail why)
                           (fail
                              (list "Failed to import" exp "because:" why)))))
                  ((definition? exp)
                     (success (evaluate (caddr exp) env)
                        ((ok value env2)
                           (ok (cadr exp) (bind-toplevel (env-set env (cadr exp) value))))
                        ((fail reason)
                           (fail
                              (list "Definition of" (cadr exp) "failed because" reason)))))
                  ((macro-definition? exp)
                     (success (evaluate (caddr exp) env)
                        ((ok value env2)
                           (ok (cadr exp) (bind-toplevel (env-set-macro env (cadr exp) value))))
                        ((fail reason)
                           (fail
                              (list "Definition of macro" (cadr exp) "failed because" reason)))))
                  ((multi-definition? exp)
                     (success (evaluate (caddr exp) env)
                        ((ok value env2)
                           (let ((names (cadr exp)))
                              (if (and (list? value)
                                    (= (length value) (length names)))
                                 (ok names
                                    (fold
                                       (λ (env pair)
                                          (env-set env (car pair) (cdr pair)))
                                       env
                                       (zip cons names value)))
                                 (fail
                                    (list "Didn't get expected values for definition of" names)))))
                        ((fail reason)
                           (fail
                              (list "Definition of" (cadr exp) "failed because" reason)))))
                  ((headed? '__repl_begin exp)
                     # multiple expressions, likely containing definitions
                     (load env (cadr (cadr exp))))
                  (else
                     (success (evaluate exp env)
                        ((ok val env) (ok val env))
                        ((fail why)
                           (fail (list "Failed to evaluate" exp "because" why)))))))))

      # env (exp ...) → (ok last-value env) | (fail reason), in order
      (define (load-exps env exps)
         (let loop ((env env) (exps exps) (last 'blank))
            (cond
               ((null? exps)
                  (ok last env))
               ((syntax-error? (car exps))
                  (report-syntax-error (car exps))
                  (fail (list "syntax error")))
               (else
                  (success (eval-form (car exps) env load-exps)
                     ((ok result env)
                        (loop env (cdr exps) result))
                     ((fail reason)
                        (fail reason)))))))

      (define (load-file env path)
         (let ((bytes (read-file path)))
            (if bytes
               (success (load-exps env (bytes->sexps bytes))
                  ((ok exp env)
                     (ok exp env))
                  ((fail why)
                     (fail (list "cannot load" (string-append path ":") why))))
               (fail (list "cannot read" path)))))))
