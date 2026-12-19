#| doc
Loading

Reads source files, evaluates their forms in order and keeps the library
machinery: define-library, import with only, except, prefix and rename,
cond-expand, and loading a library from its source file when it is first
imported.

A loader is a kernel, a list of features and a root directory, closed over
rather than looked up in an environment, as user code can bind any name there.
A library is defined in an environment made from the kernel and is loaded from
ROOT/a/b.scm when (a b) is imported and not yet defined.

With a cache directory, a file that holds just the definition of the library
imported, with no cond-expand, is compiled once: its exported environment is
kept in CACHE/lisp/library/ under the BLAKE3 of the image, the fasl format, the
file, the keys of its imports, which load first, and the shape of the image's
table. Its name and import sets are kept in CACHE/lisp/library-head/ under the
file's, so a hit does not read the file as code. Objects of the kernel, of the
image's libraries and of the imports' environments, transitively, are kept as
references to them, by extern tables (ya fasl), so they stay eq?. A library
that imports one loaded otherwise (not from the image, not cached) loads from
source, and so does one whose compilation resolved a library it does not
import in its import declarations or defined another library: it is not cached.
As a hit does not evaluate the body, its side effects, such as debug-print,
happen only on a miss. The cache directory is trusted: its blobs hold bytecode
that is run unchecked.
|#

(define-library (owl load)

   (export
      make-loader         # kernel features root cache-dir|#false → loader
      load-file           # loader env path → (ok value env) | (fail reason)
      print-load-error    # reason → bool, to stderr
      library-source      # roots name → (path . bytes) | #false
      library-name->path  # (a b) → "/a/b.scm", under a loader's root
      bind-toplevel
      loaded-libraries    # env → ((name . env) ...)
      export-keys         # env symbol → ((exported-value . library-key) ...)
      library-sources     # env → ((key name path hash ((import-set key macros?) ...)) ...)
      with-image-libraries # env ((name . env) ...) → env, with those libraries of the image loaded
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
      (only (owl parse) syntax-error-lines syntax-error-place syntax-error?)
      (only (owl bytevector) bytevector->list)
      (owl function)
      (owl lazy)
      (owl macro)
      (only (ya fasl) fasl-encode fasl-format fasl-table fasl-encode-with fasl-decode-with)
      (ya hash)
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

      # The loader's state is kept in an env under a key no program can name, as it could a symbol,
      # and left out of *toplevel*, so a library's value cannot depend on what else is loaded. It is
      # - the loaded libraries, ((name . env | 'loading) ...)
      # - their cache entries, ((name . #(key (table ...) env source)) ...): of a library of the image,
      #   key 'image, no tables and source #false, else of one loaded by the cache, its key, the
      #   extern tables of the libraries its import sets name and of theirs, but the image's, each
      #   after its own, then its own table, and source (PATH BYTES-HASH (IMPORT-SET NAME . ENTRY)
      #   ...), ENTRY that of the library NAME the import set names; an entry holds only while env
      #   is the one loaded under name, as a program can define a library again
      # - the extern table of the kernel and the image's libraries, made when first needed, 'none
      #   when it cannot be, else #false
      # - while a library is compiled to be cached, (resolved . defined), the names of the
      #   libraries its compilation resolved and defined, else #false
      (define state-key 0)

      (define empty-state (tuple #n #n #false #false))

      (define (state env)
         (env-get env state-key empty-state))

      (define (state-set env i value)
         (env-set env state-key (set (state env) i value)))

      (define (loaded-libraries env) (ref (state env) 1))
      (define (cache-entries env) (ref (state env) 2))
      (define (image-table env) (ref (state env) 3))
      (define (trace env) (ref (state env) 4))

      (define (with-libraries env libs)
         (state-set env 1 libs))

      # env with the state of from
      (define (with-state-of env from)
         (env-set env state-key (state from)))

      (define (with-image-libraries env libs)
         (env-set env state-key
            (tuple libs (map (λ (lib) (cons (car lib) (tuple 'image #n (cdr lib) #false))) libs) #false #false)))

      # → library name's cache entry, if it holds
      (define (cache-entry env name)
         (let ((entry (alget (cache-entries env) name #f)))
            (and entry (eq? (ref entry 3) (alget (loaded-libraries env) name #f)) entry)))

      # the key of library name of entry, as programs get it
      (define (entry-key name entry)
         (let ((key (ref entry 1)))
            (if (eq? key 'image) (cons (image-hash) name) key)))

      (define (export-keys env binding)
         (let ((missing (list 'missing)))
            (fold (λ (out lib)
                     (lets ((v (env-get (cdr lib) binding missing))
                            (entry (and (not (eq? v missing)) (cache-entry env (car lib)))))
                        (if entry
                            (cons (cons v (entry-key (car lib) entry)) out)
                            out)))
               #n (loaded-libraries env))))

      (define (macro? value)
         (eq? (ref value 1) 'macro))

      # the libraries loaded by the cache, with the files they were loaded from; macros? is whether a
      # library not of the image exports a macro
      (define (library-sources env)
         (define (import iset+lib)
            (let ((entry (cddr iset+lib)))
               (list (car iset+lib) (entry-key (cadr iset+lib) entry)
                  (and (ref entry 4) (env-fold (λ (found name value) (or found (macro? value))) #false (ref entry 3))))))
         (fold
            (λ (out lib)
               (lets ((entry (cache-entry env (car lib))) (source (and entry (ref entry 4))))
                  (if source
                     (cons (list (ref entry 1) (car lib) (car source) (cadr source) (map import (cddr source))) out)
                     out)))
            #n (loaded-libraries env)))

      # load-exps is defined last, so it is carried along with the settings
      (define (make-loader kernel features root cache)
         (tuple kernel features root cache))

      (define (loader-kernel ld) (ref ld 1))
      (define (loader-features ld) (ref ld 2))
      (define (loader-root ld) (ref ld 3))
      (define (loader-cache ld) (ref ld 4))

      (define definition?
         (H match (list '_define symbol? ?)))

      (define macro-definition?
         (H match (list '_define-macro symbol? ?)))

      (define multi-definition?
         (H match (list '_define list? ?)))

      # a list ending in a list prints the latter on the next line, indented, and so do
      # the lines of a string after its first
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
                  (foldr
                     (λ (b tl) (if (eq? b 10) (cons 10 (append (make-list ind 32) tl)) (cons b tl)))
                     (if (or (null? (cdr lst)) (nested? (cdr lst)))
                        (format-error (cdr lst) ind)
                        (cons 32 (format-error (cdr lst) ind)))
                     (render (car lst) #n)))
               ((null? lst) '(10))
               (else (render lst '(10)))))
         (write-bytes stderr
            (format-error lst 0)))

      # syntax error → reason, the failing line and a caret under the failure
      (define (syntax-error-reason e)
         (let ((lines (syntax-error-lines e)))
            (list "syntax error:" (car lines)
               (list (string-append (cadr lines) (string-append "\n" (caddr lines)))))))

      # a syntax error read from a file, which no datum can be
      (define located-tag (list 'syntax-error))

      (define (located-syntax-error? x)
         (and (pair? x) (eq? (car x) located-tag)))

      # path bytevector → (sexp ...), a syntax error included as a value with its reason
      (define (bytes->sexps path bytes)
         (let ((input (bytevector->list bytes)))
            (map
               (λ (x)
                  (if (syntax-error? x)
                     (lets ((place (syntax-error-place x input)))
                        (cons located-tag
                           (cons (str path ":" (car place) ":" (cdr place) ":") (syntax-error-reason x))))
                     x))
               (force-ll (byte-stream->sexp-stream input)))))

      # → (exported-name ...) | #false
      (define (exported-names env lib-name)
         (let ((libp (alget (loaded-libraries env) lib-name #f)))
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

      # used to get definiton of *toplevel*, which define-syntax needs, without the loader's state
      (define (bind-toplevel env)
         (env-set env '*toplevel*
            (env-del (env-del env '*toplevel*) state-key)))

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

      (define (env-has? env name)
         (env-get-raw env name #false))

      # (name ...) → first name occurring twice | #false
      (define (duplicate names)
         (cond
            ((null? names) #false)
            ((memq (car names) (cdr names)) (car names))
            (else (duplicate (cdr names)))))

      (define import-set-operators '(only except prefix rename))

      # → 'ok env | 'needed name | 'circular name | 'error reason, non-ok exits via fail
      (define (import-set->library iset libs fail)
         # lib (name ...) → lib, or fail on a name lib does not export
         (define (exported! lib names)
            (let ((missing (remove (H env-has? lib) names)))
               (if (null? missing)
                  lib
                  (fail 'error (list "Import set" (str iset) "names what the library does not export:" (str missing))))))
         (cond
            ((alget libs iset #f) =>
               (λ (val)
                  (if (eq? val 'loading) # trying to reload something
                     (fail 'circular iset)
                     (values 'ok val))))
            ((match `(only ,? . ,symbols?) iset)
               (lets ((ok lib (import-set->library (cadr iset) libs fail)))
                  (values 'ok
                     (env-keep (exported! lib (cddr iset))
                        (λ (var) (if (memq var (cddr iset)) var #false))))))
            ((match `(except ,? . ,symbols?) iset)
               (lets ((ok lib (import-set->library (cadr iset) libs fail)))
                  (values 'ok
                     (env-keep (exported! lib (cddr iset))
                        (λ (var) (if (memq var (cddr iset)) #false var))))))
            ((match `(rename ,? . ,pairs?) iset)
               (lets
                  ((ok lib (import-set->library (cadr iset) libs fail))
                   (lib (exported! lib (map car (cddr iset))))
                   (rename
                     (λ (var)
                        (let ((val (assq var (cddr iset))))
                           (if val (cadr val) var))))
                   (twice (duplicate (env-fold (λ (out name value) (cons (rename name) out)) #n lib))))
                  (if twice
                     (fail 'error (list "Import set" (str iset) "binds" twice "twice"))
                     (values 'ok (env-keep lib rename)))))
            ((match `(prefix ,? ,symbol?) iset)
               (lets
                  ((ok lib (import-set->library (cadr iset) libs fail))
                   (prefix (symbol->string (caddr iset))))
                  (values 'ok
                     (env-keep lib
                        (λ (var)
                           (string->symbol
                              (string-append prefix (symbol->string var))))))))
            ((and (pair? iset) (memq (car iset) import-set-operators))
               (fail 'error (list "Malformed import set:" (str iset))))
            (else
               (fail 'needed iset))))

      # (foo bar baz) → "/foo/bar/baz.scm"
      (define (library-name->path iset)
         (bytes->string
            (cons #\/
               (foldr
                  (λ (thing tl)
                     (append
                        (string->list (if (symbol? thing) (symbol->string thing) (number->string thing 10)))
                        (if (null? tl)
                           (string->list ".scm")
                           (cons #\/ tl))))
                  #n iset))))

      # a part of a library name that is one file or directory name under the root
      (define (path-part? x)
         (cond
            ((integer? x) (>= x 0))
            ((symbol? x)
               (let ((s (symbol->string x)))
                  (not (or (member s '("" "." "..")) (memv #\/ (string->list s)) (memv 0 (string->list s))))))
            (else #false)))

      # nonempty list of path parts
      (define (valid-library-name? x)
         (and (pair? x) (list? x) (every path-part? x)))

      # the kernel with the loaded libraries of env, where a library file is evaluated
      (define (file-env ld env)
         (bind-toplevel (with-state-of (loader-kernel ld) env)))

      # → 'ok env | 'error reason, with only the libraries the file defines kept
      (define (load-source ld env exps load)
         (success (load ld (file-env ld env) exps)
            ((ok value file-env)
               (values 'ok (with-state-of env file-env)))
            ((fail why)
               (values 'error why))))

      # env, with what a compilation being traced resolved, or defined, the library name
      (define (traced env name defined?)
         (let ((trace (trace env)))
            (cond
               ((not trace) env)
               (defined? (state-set env 4 (cons (car trace) (cons name (cdr trace)))))
               (else (state-set env 4 (cons (cons name (car trace)) (cdr trace)))))))

      # a file of just the definition of library name, with no cond-expand
      (define (cacheable? name exps)
         (and (pair? exps) (null? (cdr exps))
            (library-definition? (car exps))
            (equal? (cadar exps) name)
            (not (any (λ (term) (headed? 'cond-expand term)) (cddar exps)))))

      # the library name of an import set
      (define (import-base libs iset)
         (if (and (pair? iset) (memq (car iset) import-set-operators) (pair? (cdr iset)) (not (alget libs iset #f)))
            (import-base libs (cadr iset))
            iset))

      (define (cache-path ld kind key)
         (string-append (loader-cache ld) "/lisp/" kind "/"
            (substring key 0 2) "/" (substring key 2 4) "/" (substring key 4 52)))

      (define (cache-key . parts)
         (hash32 (blake3 (fasl-encode (ilist (image-hash) (fasl-format) parts)))))

      (define miss (list 'miss))

      (define (import-sets terms)
         (foldr (λ (term sets) (if (headed? 'import term) (append (cdr term) sets) sets)) #n terms))

      (define (head-path ld bytes)
         (cache-path ld "library-head" (cache-key "library-head" bytes)))

      # → the import sets of library name in a file of bytes, as kept by write-head | #false
      (define (read-head ld name bytes)
         (lets ((blob (read-cache-file (head-path ld bytes)))
                (head (if blob (fasl-decode-with blob #n miss) miss)))
            (and (pair? head) (equal? (car head) name) (cdr head))))

      # the extern codec, for the BLAKE3 a corrupt blob fails
      (define (write-head ld name bytes sets)
         (let ((blob (fasl-encode-with (cons name sets) #n)))
            (if blob (write-file-atomic (head-path ld bytes) blob))))

      # → env table | env #false: the table of the kernel and the libraries of the image, which the
      # image and their names fix, so its walk is not hashed
      (define (image-table-of ld env)
         (let ((table (image-table env)))
            (cond
               ((eq? table 'none) (values env #false))
               (table (values env table))
               (else
                  (lets ((image (keep (λ (entry) (eq? (ref (cdr entry) 1) 'image)) (cache-entries env)))
                         (pin (blake3 (fasl-encode (list (image-hash) (fasl-format) "image-table" (map car image)))))
                         (table (fasl-table (cons (loader-kernel ld) (map (λ (entry) (ref (cdr entry) 3)) image)) #n pin)))
                     (values (state-set env 3 (or table 'none)) table))))))

      # the image's table, then those of the libraries of the entries and of theirs, each after its own
      (define (tables-of image entries)
         (cons image
            (reverse
               (fold
                  (λ (out entry)
                     (cond
                        ((null? out) (reverse (ref entry 2)))
                        (else (fold (λ (out t) (if (memq t out) out (cons t out))) out (ref entry 2)))))
                  #n entries))))

      # env with library name's cache entry, unless no table of lib can be made on tables
      (define (entered env name key lib tables source)
         (let ((table (fasl-table lib tables #false)))
            (if table
               (state-set env 2 (cons (cons name (tuple key (append (cdr tables) (list table)) lib source)) (cache-entries env)))
               env)))

      # → 'ok env | 'error reason: library name from the cache, else compiled, cached when its
      # compilation resolved only the libraries its import sets name and defined only it. sets are
      # its import sets, exps its file's expressions if parsed, (import env sets) → (ok value env) |
      # (fail reason) loads them
      (define (load-cached ld env name path bytes sets exps load import)
         (let ((loading (with-libraries env (alset (loaded-libraries env) name 'loading))))
            (success (import (file-env ld loading) sets)
               ((ok value deps-env)
                  (lets ((libs (remove (λ (lib) (equal? (car lib) name)) (loaded-libraries deps-env)))
                         (env (with-libraries (with-state-of env deps-env) libs))
                         (deps (map (λ (iset) (import-base libs iset)) sets))
                         (entries (map (λ (dep) (cache-entry env dep)) deps))
                         (env image (if (every self entries) (image-table-of ld env) (values env #false)))
                         (source (λ () (or exps (bytes->sexps path bytes)))))
                     (if image
                        (lets ((tables (tables-of image entries))
                               (from (ilist path (blake3 bytes) (zip cons sets (zip cons deps entries))))
                               (key (cache-key "library" bytes (ref image 1)
                                       (zip (λ (dep entry) (cons dep (ref entry 1))) deps entries)))
                               (path (cache-path ld "library" key))
                               (blob (read-cache-file path))
                               (lib (if blob (fasl-decode-with blob tables miss) miss)))
                           (if (eq? lib miss)
                              (success (load ld (file-env ld (state-set env 4 (cons #n #n))) (source))
                                 ((ok value file-env)
                                    (lets ((lib (alget (loaded-libraries file-env) name #f))
                                           (seen (trace file-env))
                                           (env (state-set (with-state-of env file-env) 4 (trace env))))
                                       (if (and lib (equal? (cdr seen) (list name)) (every (λ (dep) (member dep deps)) (car seen)))
                                          (let ((blob (fasl-encode-with lib tables)))
                                             (if blob (write-file-atomic path blob))
                                             (values 'ok (if blob (entered env name key lib tables from) env)))
                                          (values 'ok env))))
                                 ((fail why)
                                    (values 'error why)))
                              (values 'ok (entered (with-libraries env (cons (cons name lib) libs)) name key lib tables from))))
                        (load-source ld env (source) load))))
               ((fail why)
                  (values 'error (list "Library" name "failed:" why))))))

      (define (library-source roots name)
         (let ((suffix (library-name->path name)))
            (let loop ((rs (if (string? roots) (list roots) roots)))
               (and (pair? rs)
                  (let* ((path (string-append (car rs) suffix)) (bytes (read-file path)))
                     (if bytes (cons path bytes) (loop (cdr rs))))))))

      # try to load a library from ROOT/foo/bar.scm when it is required by something
      # being loaded and we don't have it yet. The file is evaluated in the kernel and only
      # the libraries it defines are kept.
      # → 'ok env | 'error reason | 'not-found path
      (define (try-autoload ld env iset load import)
         (if (valid-library-name? iset)
            (let*
               ((source (library-source (loader-root ld) iset))
                (path (and source (car source))) (bytes (and source (cdr source)))
                (sets (and bytes (loader-cache ld) (read-head ld iset bytes))))
               (cond
                  ((not bytes)
                     (values 'not-found path))
                  (sets
                     (load-cached ld env iset path bytes sets #false load import))
                  (else
                     (let ((exps (bytes->sexps path bytes)))
                        (if (and (loader-cache ld) (cacheable? iset exps))
                           (let ((sets (import-sets (cddar exps))))
                              (write-head ld iset bytes sets)
                              (load-cached ld env iset path bytes sets exps load import))
                           (load-source ld env exps load))))))
            (values 'error (list "Bad library name:" iset))))

      (define (any->string obj)
         (list->string (render obj #n)))

      # with bind? the import set's bindings added to env, else only its library loaded
      (define (import-iset ld ret load bind?)
         (lambda (env iset)
            (lets ((status lib (call/cc2 (λ (ret) (import-set->library iset (loaded-libraries env) ret)))))
               (cond
                  ((eq? status 'needed)
                     (lets ((status env (try-autoload ld env lib load
                                          (λ (env sets)
                                             (lets/cc ret () (ok "loaded" (fold (import-iset ld ret load #false) env sets)))))))
                        (cond
                           ((eq? status 'ok)
                              # file loaded, did we get the library?
                              (lets ((status msg (call/cc2 (λ (ret) (import-set->library iset (loaded-libraries env) ret)))))
                                 (if (eq? status 'needed)
                                    (ret (fail (list "Found file, but no library definition in it for" (str iset) ".")))
                                    ((import-iset ld ret load bind?) env iset))))
                           ((eq? status 'error)
                              (ret (fail (list "Failed to load" lib "because" env))))
                           (else
                              (ret (fail (list "I didn't have or find library" (any->string lib))))))))
                  ((eq? status 'ok)
                     (traced (if bind? (env-fold env-put-raw env lib) env) (import-base (loaded-libraries env) iset) #false)) # <- TODO env op, should be in (owl env)
                  ((eq? status 'circular)
                     (ret (fail (list "Circular dependency causing reload of" (bytes->string (render lib #n))))))
                  ((eq? status 'error)
                     (ret (fail lib)))
                  (else
                     (ret (fail (list "BUG: bad library load status:" status))))))))

      # the loader of the full kernel, which compiles the system, binds *libraries* for ol.scm
      (define (system-libraries ld env)
         (if (eq? (loader-kernel ld) *owl-kernel*)
            (env-set env '*libraries* (loaded-libraries env))
            env))

      (define (library-import ld env exps load)
         (lets/cc ret ()
            (ok "loaded"
               (bind-toplevel (system-libraries ld (fold (import-iset ld ret load #true) env exps))))))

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

      (define (choose-branch ld bs env fail)
         (cond
            ((null? bs) bs) # nothing matches, no else
            ((match `(else . ,list?) (car bs)) (cdar bs))
            ((pair? (car bs))
               (if (match-feature (caar bs) (loader-features ld) (loaded-libraries env) fail)
                  (cdar bs)
                  (choose-branch ld (cdr bs) env fail)))
            (else
               (fail (list "Funny cond-expand node:" bs)))))

      # -> success, fail is a cont to a regular fail
      (define (load-library ld exp env fail load)
         (cond
            ((null? exp) (fail "no export?"))
            ((headed? 'import (car exp))
               (success (library-import ld env (cdar exp) load)
                  ((ok value env)
                     (load-library ld (cdr exp) env fail load))
                  ((fail why)
                     (fail why))))
            ((headed? 'begin (car exp))
               (success (load ld env (cdar exp))
                  ((ok value env)
                     # continue on to other defines or export
                     (load-library ld (cdr exp) env fail load))
                  ((fail why)
                     (fail why))))
            ((headed? 'export (car exp))
               # build the export out of current env
               (ok (build-export (cdar exp) env fail) env))
            ((headed? 'cond-expand (car exp))
               (load-library ld
                  (append (choose-branch ld (cdar exp) env fail) (cdr exp))
                  env fail load))
            (else
               (fail (list "unknown library term:" (car exp))))))

      # evaluate libraries in the loader's kernel, sharing the loaded libraries
      (define (load-define-library ld name terms env load)
         (lets/cc ret
            ((terms (append (remove export-term? terms) (filter export-term? terms)))
             # mark the current library as being loaded for circular dependency detection
             (env (with-libraries env (alset (loaded-libraries env) name 'loading)))
             (fail
               (λ (reason)
                  (ret (fail (list "Library" name "failed:" reason)))))
             (lib-env
                (bind-toplevel
                   (env-set
                      (with-state-of (loader-kernel ld) env)
                      current-library-key name))))
            (success (load-library ld terms lib-env fail load)
               ((ok library lib-env)
                  (ok "library"
                     (traced
                        (with-libraries (with-state-of env lib-env)
                           (cons (cons name library)
                              (remove # drop the loading tag for this library
                                 (B (C equal? name) car)
                                 (loaded-libraries lib-env)))) # <- lib-env may also have just loaded dependency libs
                        name #true)))
               ((fail why)
                  (fail
                     (list "Library" name "failed to load because" why))))))

      # with YA_PROF, the label of a definition, "name (library)" or "name" in a program, else #false
      (define (profile-label env name)
         (and (profiling?)
            (let ((lib (env-get env current-library-key #false)))
               (list->string (render name (if lib (cons #\space (render lib #n)) #n))))))

      # its code ends with the label, so that no code of another definition is equal to it
      (define (profile-env env label)
         (if label (env-set env profile-label-key (string->bytes label)) env))

      # a defined procedure's code named, and its lambdas and continuations as it
      (define (profile-definition label value)
         (if (and label (function? value))
            (begin
               (profile-name label value)
               (profile-claim value))))

      (define (eval-form ld exp env load)
         (if (library-definition? exp)
            (load-define-library ld (cadr exp) (cddr exp) env load)
            (lets/cc ret
               ((abort (λ (why) (ret (fail (list "Macro expansion of" exp "failed:" why)))))
                (env exp (macro-expand exp env abort)))
               (cond
                  ((import? exp)
                     (success (library-import ld env (cdr exp) load)
                        ((ok value env)
                           (ok value env))
                        ((fail why)
                           (fail
                              (list "Failed to import" exp "because:" why)))))
                  ((definition? exp)
                     (let ((label (profile-label env (cadr exp))))
                        (success (evaluate (caddr exp) (profile-env env label))
                           ((ok value env2)
                              (profile-definition label value)
                              (ok (cadr exp) (bind-toplevel (env-set env (cadr exp) value))))
                           ((fail reason)
                              (fail
                                 (list "Definition of" (cadr exp) "failed because" reason))))))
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
                                    (bind-toplevel
                                       (fold
                                          (λ (env pair)
                                             (env-set env (car pair) (cdr pair)))
                                          env
                                          (zip cons names value))))
                                 (fail
                                    (list "Didn't get expected values for definition of" names)))))
                        ((fail reason)
                           (fail
                              (list "Definition of" (cadr exp) "failed because" reason)))))
                  ((headed? '__repl_begin exp)
                     # multiple expressions, likely containing definitions
                     (load ld env (cadr (cadr exp))))
                  (else
                     (success (evaluate exp env)
                        ((ok val env) (ok val env))
                        ((fail why)
                           (fail (list "Failed to evaluate" exp "because" why)))))))))

      # loader env (exp ...) → (ok last-value env) | (fail reason), in order
      (define (load-exps ld env exps)
         (let loop ((env env) (exps exps) (last 'blank))
            (cond
               ((null? exps)
                  (ok last env))
               ((located-syntax-error? (car exps))
                  (fail (cdar exps)))
               (else
                  (success (eval-form ld (car exps) env load-exps)
                     ((ok result env)
                        (loop env (cdr exps) result))
                     ((fail reason)
                        (fail reason)))))))

      (define (load-file ld env path)
         (let ((bytes (read-file path)))
            (if bytes
               (success (load-exps ld env (bytes->sexps path bytes))
                  ((ok exp env)
                     (ok exp env))
                  ((fail why)
                     (fail (list "cannot load" (string-append path ":") why))))
               (fail (list "cannot read" path)))))))
