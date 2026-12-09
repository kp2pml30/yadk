#| Entry

This file is the program that ends up being the ya-lisp image: `ya-lisp FILE
ARG ...` loads FILE in an environment without effects and calls its `main` with
a sys value. `ya-lisp --bootstrap owl/ol.scm -o OUTPUT` loads this file in an
environment with the full kernel and no libraries, so every library is compiled
from its source, and writes the next image.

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
   (ya sys))

(define *features*
   '(ya-lisp owl-lisp r7rs exact-closed ratios exact-complex full-unicode immutable unix))

# Libraries user code can import; the effectful and compiler ones are not among them
(define user-library-names
   '((owl alist) (owl boolean) (owl bytevector) (owl char) (owl core) (owl digest) (owl eof)
     (owl equal) (owl ff) (owl function) (owl gensym) (owl iff) (owl json) (owl lazy) (owl list)
     (owl list-extra) (owl math) (owl math complex) (owl math extra) (owl math integer)
     (owl math rational) (owl parse) (owl proof) (owl random) (owl regex) (owl render) (owl rlist)
     (owl sexp) (owl sort) (owl string) (owl symbol) (owl syntax-rules) (owl toplevel) (owl tuple)
     (owl unicode) (owl vector)
     (scheme base) (scheme case-lambda) (scheme complex) (scheme cxr)
     (ya sys)))

# Names hidden from user code in every library and in the kernel: they reach the VM's
# system primitive, make code, or construct sys
(define hidden-names
   '(primops run set-ticker halt set-memory-limit get-memory-limit make-sys
     sys sys-prim raw ext-unary ext-binary ext-trinary))

(define (hide env)
   (env-keep env (λ (name) (if (memq name hidden-names) #false name))))

(define (env-set-all env bindings)
   (fold (λ (env pair) (env-set env (car pair) (cdr pair))) env bindings))

(define user-kernel (hide *owl-kernel*))

(define user-libraries
   (fold
      (λ (out lib)
         (if (member (car lib) user-library-names)
            (cons (cons (car lib) (hide (cdr lib))) out)
            out))
      #n *libraries*))

(define user-environment
   (bind-toplevel
      (env-set-all
         (env-fold env-put-raw user-kernel (cdr (assoc '(owl toplevel) user-libraries)))
         (list
            (cons '*libraries* user-libraries)
            (cons '*include-dirs* '("."))
            (cons '*features* *features*)
            (cons '*kernel* user-kernel)))))

# for --bootstrap: no libraries, so they load from source, and the full kernel
(define system-environment
   (bind-toplevel
      (env-set-all *owl-kernel*
         (list
            (cons '*libraries* #n)
            (cons '*include-dirs* '("."))
            (cons '*features* *features*)))))

(define usage "usage: ya-lisp FILE [ARG ...]")

(define (exit-status? x)
   (and (fixnum? x) (< -1 x) (< x 256)))

# load path in env and call its main with (main-argument (path . args))
(define (run-file env path args main-argument)
   (success (load-file env path)
      ((ok value env)
         (let ((main (env-get env 'main #false)))
            (if (function? main)
               (begin
                  (syscall-names env)
                  (let ((status (main (main-argument (cons path args)))))
                     (if (exit-status? status)
                        (io-exit-process status)
                        (exit-on-error "main returned a value that is not an exit status 0-255:" (list status)))))
               (exit-on-error (string-append path " does not define a procedure main") #n))))
      ((fail why)
         (print-load-error (cons "error:" why))
         (io-exit-process error-status))))

# --bootstrap gives main the argument list, not a sys value, as its (ya sys) is a fresh copy
(define (start vm-args system-env)
   (let ((args (cdr vm-args)))
      (cond
         ((null? args)
            (io-print-to stderr usage)
            (io-exit-process 2))
         ((equal? (car args) "--bootstrap")
            (if (null? (cdr args))
               (begin
                  (io-print-to stderr "usage: ya-lisp --bootstrap FILE [ARG ...]")
                  (io-exit-process 2))
               (run-file system-env (cadr args) (cddr args) self)))
         (else
            (run-file user-environment (car args) (cdr args) make-sys)))))

(define (heap-entry symbol-list)
   (λ (codes)
      (let ((interner (make-interner symbol-list codes)))
         (λ (vm-special-ops)
            (let ((system-env (env-set system-environment '*vm-special-ops* vm-special-ops)))
               (λ (vm-args)
                  (start-runtime interner
                     (λ () (start vm-args system-env)))))))))

# compiled to native VM instructions with -s some
(define usual-suspects
   (list
         put get del ff-fold fupd
         (fold (λ (ff x) (put ff x x)) empty (iota 0 1 100)) # all kinds of nodes
         - + * /
         quotient gcd
         << < <= = >= > >>
         equal? memq member
         band bior bxor
         fold foldr map reverse length zip append
         list-ref lset iota
         take filter remove
         uncons lfold lmap
         rand seed->rands
         vector-ref vector-set vector-iter vector-fold vector-foldr
         ))

(define (choose-natives str)
   (cond
      ((equal? str "none") #n)
      ((equal? str "some") usual-suspects)
      ((equal? str "all") heap-entry)
      (else #false)))

(define bootstrap-usage "usage: ya-lisp --bootstrap owl/ol.scm [-s none|some|all] -o OUTPUT.fasl|OUTPUT.c")

# --bootstrap owl/ol.scm ARG ...: write this file's heap-entry as the next image
(define (main args)
   (let loop ((args (cdr args)) (natives #n) (output #false))
      (cond
         ((and (pair? args) (pair? (cdr args)) (equal? (car args) "-s") (choose-natives (cadr args)))
            (loop (cddr args) (choose-natives (cadr args)) output))
         ((and (pair? args) (pair? (cdr args)) (equal? (car args) "-o"))
            (loop (cddr args) natives (cadr args)))
         ((or (pair? args) (not output))
            (io-print-to stderr bootstrap-usage)
            2)
         (((make-compiler *vm-special-ops*) heap-entry
             (list->ff
                `((output . ,output)
                  (want-symbols . #true)
                  (want-codes . #true)
                  (want-native-ops . #true)))
             natives)
            0)
         (else 1))))
