#| Entry

This file is the program that ends up being the ya-lisp image: `ya-lisp FILE
ARG ...` loads FILE in an environment without effects and calls its `main` with
a sys value. `ya-lisp --bootstrap ol.scm -o OUTPUT` loads this file in an
environment with the full kernel and no libraries, so every library is compiled
from its source next to it, and writes the next image. `ya-lisp --preload FILE
-o OUTPUT` loads FILE as a program and writes this image with the libraries it
loaded from FILE's directory compiled in; a program run by that image gets
them when the files under its own directory are the same, else it loads them
from source.

A few complications arise from the fact that we are dealing with a compiler
intended to compile itself.Most essentially, any regular dependencies left from
the existing compiler to the next version of itself will cause a snowballing
effect. Each new version of the compiler would have a larger proportion of old
legacy code with it, leading to increasingly large compilers. Such dependencies
typically include things like addition, which would bring in the previous version
of bignum arithmetic. Loading without libraries avoids them.

Each compilation of a new version of owl will additionally use new version to
repeatedly compile itself until a version is reached which compiles an exact
replica of itself from the same source code. This ensures that all changes have
propagated everywhere and there cannot be any snowballing effects due to
accidental dependencies.

|#

#| Copyright (c) Aki Helin
 |
 | Permission is hereby granted, free of charge, to any person obtaining a
 | copy of this software and associated documentation files (the "Software"),
 | to deal in the Software without restriction, including without limitation
 | the rights to use, copy, modify, merge, publish, distribute, sublicense,
 | and/or sell copies of the Software, and to permit persons to whom the
 | Software is furnished to do so, subject to the following conditions
 |
 | The above copyright notice and this permission notice shall be included
 | in all copies or substantial portions of the Software.
 |
 | THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 | IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 | FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL
 | THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 | LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
 | FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
 | DEALINGS IN THE SOFTWARE.
 |#

(import
   (owl core)
   (owl list)
   (owl ff)
   (owl string)
   (owl function)
   (owl intern)
   (owl eval env)
   (owl eval data)
   (owl compile)
   (owl load)
   (owl runtime)
   (owl port)
   (prefix (owl io) io-)
   (owl toplevel)
   (ya sys)
   (ya fasl)
   (ya hash)
   (ya cache)
   (ya store reference)
   (ya par))
(define *features*
   '(ya-lisp owl-lisp r7rs exact-closed ratios exact-complex full-unicode immutable unix))

# Libraries user code can import; the effectful and compiler ones are not among them
(define user-library-names
   '((owl alist) (owl boolean) (owl bytevector) (owl char) (owl core) (owl eof)
     (owl equal) (owl ff) (owl function) (owl gensym) (owl iff) (owl lazy) (owl lcd) (owl list)
     (owl list-extra) (owl math) (owl math complex) (owl math extra) (owl math integer)
     (owl math rational) (owl parse) (owl proof) (owl render) (owl rlist)
     (owl sexp) (owl sort) (owl string) (owl symbol) (owl syntax-rules) (owl toplevel) (owl tuple)
     (owl unicode) (owl vector)
     (scheme base) (scheme case-lambda) (scheme complex) (scheme cxr)
     (ya sys) (ya store) (ya store reference) (ya fasl) (ya hash) (ya cache) (ya par)))

# Names user code does not get: the system primitive, declared C functions, the runtime, the sys constructor and making
# raw objects or procedures of any type. ref, mkt, bind and the like stay, as the macros of (owl core)
# expand to them by name; the compiler refuses mkt of code and procedures.
(define hidden-names
   '(primops sys sys-prim ext run make-sys raw listuple create-type retype fasl-table fasl-encode-with
     fasl-decode-with))

(define (visible env)
   (env-fold
      (λ (out name entry)
         (if (memq name hidden-names) out (env-put-raw out name entry)))
      empty env))

(define user-kernel (visible *owl-kernel*))

(define user-libraries
   (fold
      (λ (out lib)
         (if (member (car lib) user-library-names)
            (cons (cons (car lib) (visible (cdr lib))) out)
            out))
      #n *libraries*))

(define (user-environment-of libraries)
   (bind-toplevel
      (with-image-libraries
         (env-fold env-put-raw user-kernel (cdr (assoc '(owl toplevel) user-libraries)))
         libraries)))

(define user-environment (user-environment-of user-libraries))

# for --bootstrap: no libraries, so they load from source, and the full kernel
(define system-environment
   (bind-toplevel (with-image-libraries *owl-kernel* #n)))

(define usage "usage: ya-lisp FILE [ARG ...]")

# where compiled libraries are cached: $YA_LISP_CACHE, empty for none, else $XDG_CACHE_HOME/ya-lisp
# if absolute, else $HOME/.cache/ya-lisp; a value that is not UTF-8 counts as unset
(define (cache-directory)
   (define (set name)
      (let ((value (io-getenv name)))
         (and value (not (string=? value "")) value)))
   (cond
      ((io-getenv "YA_LISP_CACHE") (set "YA_LISP_CACHE"))
      ((let ((d (set "XDG_CACHE_HOME"))) (and d (eq? (string-ref d 0) #\/) d))
         => (λ (d) (string-append d "/ya-lisp")))
      ((set "HOME") => (λ (d) (string-append d "/.cache/ya-lisp")))
      (else #false)))

# "a/b/c.scm" → "a/b", "c.scm" → "."
(define (directory-of path)
   (let loop ((cs (reverse (string->list path))))
      (cond
         ((null? cs) ".")
         ((eq? (car cs) #\/)
            (if (null? (cdr cs)) "/" (list->string (reverse (cdr cs)))))
         (else (loop (cdr cs))))))

# load path with loader in env and call its main with (main-argument (path . args))
(define (run-file loader env path args main-argument cache)
   (define (load-program)
      (let ((result (load-file loader env path)))
         (if cache
            (cache-sweep (make-cache (sys-fs (make-sys #n #false #false)) cache)
               '(("lisp" "library") ("lisp" "library-head")) "YA_LISP_CACHE_MIB" 4096))
         result))
   (success (load-program)
      ((ok value env)
         (let ((main (env-get env 'main #false)))
            (if (function? main)
               (begin
                  (syscall-names env)
                  (let ((status (main (main-argument (cons path args) (λ (binding) (export-keys env binding)) (λ () (library-sources env))))))
                     (if (io-exit-status? status)
                        (io-exit-process status)
                        (exit-on-error "main returned a value that is not an exit status 0-255:" (list status)))))
               (exit-on-error (string-append path " does not define a procedure main") #n))))
      ((fail why)
         (print-load-error (cons "error:" why))
         (io-exit-process error-status))))

# An image may preload libraries: ((NAME ENV . SOURCE) ...), SOURCE the bytes of the file under the
# root it was compiled from. A program gets them when the files under its own directory are the same
# for all of them; else each loads from its source, as without them
(define (program-environment preloaded root)
   (if (and (pair? preloaded)
         (every
            (λ (p) (let ((src (library-source root (car p)))) (and src (equal? (cdr src) (cddr p)))))
            preloaded))
      (user-environment-of (append (map (λ (p) (cons (car p) (cadr p))) preloaded) user-libraries))
      user-environment))

# --preload FILE -o OUTPUT: FILE loaded as a program, and this image with the libraries it loaded
# preloaded written as OUTPUT, by make-entry
(define (preload path output make-entry)
   (let ((root (directory-of path)))
      (success (load-file (make-loader user-kernel *features* root #false) user-environment path)
         ((ok value env)
            (let ((preloaded
                     (map
                        (λ (lib) (cons (car lib) (cons (cdr lib) (io-read-file (string-append root (library-name->path (car lib)))))))
                        (remove (λ (lib) (assoc (car lib) user-libraries)) (loaded-libraries env)))))
               (cond
                  ((find (λ (p) (not (cddr p))) preloaded)
                     => (λ (p) (exit-on-error "--preload: a library that is not a file under the root:" (list (car p)))))
                  ((write-image (make-entry preloaded) output) (io-exit-process 0))
                  (else (io-exit-process error-status)))))
         ((fail why)
            (print-load-error (cons "error:" why))
            (io-exit-process error-status)))))

# with YA_PROF, the code of what the image's user libraries export named, then the code it
# reaches, unsampled
(define (profile-image-libraries)
   (define (each f)
      (for-each
         (λ (lib)
            (for-each
               (λ (name)
                  (let ((value (env-get (cdr lib) name #false)))
                     (if (function? value) (f name (car lib) value))))
               (env-keys (cdr lib))))
         user-libraries))
   (io-profile-pause)
   (io-profile-name "run-file ol.scm" run-file)
   (each (λ (name lib value) (io-profile-name (bytes->string (render name (cons #\space (render lib #n)))) value)))
   (io-profile-claim run-file)
   (each (λ (name lib value) (io-profile-claim value)))
   (io-profile-resume))

# --bootstrap gives main the argument list, not a sys value, as its (ya sys) is a fresh copy
(define (start vm-args preloaded make-entry)
   (let ((args (cdr vm-args)))
      # images are built as without YA_PROF, their code unlabelled
      (if (and (pair? args) (member (car args) '("--bootstrap" "--preload")))
         (io-profile-off))
      (cond
         ((null? args)
            (io-print-to stderr usage)
            (io-exit-process 2))
         ((equal? (car args) "--bootstrap")
            (if (null? (cdr args))
               (begin
                  (io-print-to stderr "usage: ya-lisp --bootstrap FILE [ARG ...]")
                  (io-exit-process 2))
               (run-file (make-loader *owl-kernel* *features* (directory-of (cadr args)) #false)
                  system-environment (cadr args) (cddr args) (λ (args keys sources) args) #false)))
         ((equal? (car args) "--preload")
            (if (and (= (length args) 4) (equal? (caddr args) "-o"))
               (preload (cadr args) (cadddr args) make-entry)
               (begin
                  (io-print-to stderr "usage: ya-lisp --preload FILE -o OUTPUT")
                  (io-exit-process 2))))
         (else
            (let loop ((args args) (dirs #n))
               (cond
                  ((null? args) (exit-on-error usage #n))
                  ((equal? (car args) "-I")
                     (if (pair? (cdr args)) (loop (cddr args) (cons (cadr args) dirs)) (exit-on-error usage #n)))
                  ((io-profiling?)
                     # libraries are compiled with their labels (owl load), cached apart, never preloaded
                     (profile-image-libraries)
                     (let ((roots (reverse (cons (directory-of (car args)) dirs)))
                           (cache (let ((d (cache-directory))) (and d (string-append d "/profile")))))
                        (run-file (make-loader user-kernel *features* roots cache)
                           user-environment (car args) (cdr args) make-sys cache)))
                  (else
                     (let ((roots (reverse (cons (directory-of (car args)) dirs))) (cache (cache-directory)))
                        (run-file (make-loader user-kernel *features* roots cache)
                           (program-environment preloaded roots) (car args) (cdr args) make-sys cache)))))))))

(define (heap-entry preloaded)
   (λ (symbol-list)
      (λ (codes)
         (let ((interner (make-interner symbol-list codes)))
            (λ (vm-args)
               (start-runtime interner
                  (λ () (start vm-args preloaded heap-entry))))))))

# --bootstrap ol.scm -o OUTPUT: write this file's heap-entry as the next image
(define (main args)
   (if (and (= (length args) 3) (equal? (cadr args) "-o"))
      (if (write-image (heap-entry #n) (caddr args)) 0 1)
      (begin
         (io-print-to stderr "usage: ya-lisp --bootstrap ol.scm -o OUTPUT")
         2)))
