(define-library (scheme base)
  (export
      *
      +
      -
      ...
      /
      <
      <=
      =
      =>
      >
      >=
      abs
      and
      append
      apply
      assoc
      assq
      assv
      begin
      boolean=?
      boolean?
      bytevector
      bytevector-append
      bytevector-copy
      bytevector-length
      bytevector-u8-ref
      bytevector?
      caar
      cadr
      call-with-current-continuation
      call-with-values
      call/cc
      car
      case
      cdar
      cddr
      cdr
      ceiling
      char->integer
      char<=?
      char<?
      char=?
      char>=?
      char>?
      char?
      complex?
      cond
      cons
      define
      define-record-type
      define-syntax
      define-values
      denominator
      do
      else
      eof-object
      eof-object?
      eq?
      equal?
      eqv?
      error
      even?
      exact
      exact-integer-sqrt
      exact-integer?
      exact?
      expt
      floor
      floor-quotient
      floor-remainder
      floor/
      for-each
      gcd
      if
      inexact
      inexact?
      integer->char
      integer?
      lambda
      lcm
      length
      let
      let*
      let*-values
      let-values
      letrec
      letrec*
      list
      list->string
      list->vector
      list-copy
      list-ref
      list-tail
      list?
      make-bytevector
      make-list
      make-string
      make-vector
      map
      max
      member
      memq
      memv
      min
      modulo
      negative?
      not
      null?
      number->string
      number?
      numerator
      odd?
      or
      pair?
      positive?
      procedure?
      quasiquote
      quote
      quotient
      rational?
      rationalize
      real?
      remainder
      reverse
      round
      square
      string
      string->list
      string->number
      string->symbol
      string->utf8
      string->vector
      string-append
      string-copy
      string-for-each
      string-length
      string-map
      string-ref
      string<=?
      string<?
      string=?
      string>=?
      string>?
      string?
      substring
      symbol->string
      symbol=?
      symbol?
      syntax-error
      truncate
      truncate-quotient
      truncate-remainder
      truncate/
      unless
      unquote
      unquote-splicing
      utf8->string
      values
      vector
      vector->list
      vector->string
      vector-append
      vector-copy
      vector-for-each
      vector-length
      vector-map
      vector-ref
      vector?
      when
      zero?
      string->integer # NOT R7RS but used currently in many places in owl stuff
      )

   (import
      (owl core)
      (owl eof)
      (owl equal)
      (owl list)
      (only (owl function) procedure?)
      (only (owl syscall) error)
      (owl string)
      (only (owl tuple) tuple-length)
      (owl math)
      (owl math extra)
      (owl bytevector)
      (owl vector)
      (owl unicode)
      (only (owl symbol) string->symbol symbol? symbol=? symbol->string)
      (only (owl sexp) list->number)
      (owl list-extra)
      (owl boolean)
      (owl char))

   (begin

      (define-syntax define-symbols
         (syntax-rules (define-values values)
            ((define-symbols x ...)
               (define-values (x ...)
                  (values (quote x) ...)))))

      (define-symbols ... => else unquote unquote-splicing)

      (define call-with-current-continuation call/cc)

      # grr, scheme member functions don't follow the argument conventions of other functions used in owl...

      (define (member x lst . cmp)
         (find-tail
            (H (if (null? cmp) equal? (car cmp)) x)
            lst))

      (define (memv x lst)
         (member x lst eqv?))

      (define (assoc k lst . cmp)
         (find
            (B (H (if (null? cmp) equal? (car cmp)) k) car)
            lst))

      (define (assv k lst)
         (assoc k lst eqv?))

      # just for compatibility, as lists are always immutable in owl
      (define list-copy self)

      # lst (start [end]) → the elements from start to end, R7RS's optional arguments of copies
      (define (sublist lst range)
         (lets
            ((n (length lst))
             (start (if (pair? range) (car range) 0))
             (end (if (and (pair? range) (pair? (cdr range))) (cadr range) n)))
            (if (and (<= (length range) 2) (fixnum? start) (fixnum? end) (<= 0 start end n))
               (take (drop lst start) (- end start))
               (error "not a range 0 <= start <= end <=" n range))))

      (define (make-bytevector n . fill)
         (if (and (fixnum? n) (<= 0 n bytevector-max-length))
            (list->bytevector (make-list n (if (null? fill) 0 (car fill))))
            (error "make-bytevector: not a length from 0 to" bytevector-max-length n)))

      (define (vector-copy vec . range)
         (list->vector (sublist (vector->list vec) range)))

      (define (vector-append . vecs)
         (list->vector (foldr (λ (vec tail) (append (vector->list vec) tail)) #n vecs)))

      (define (vector-for-each proc vec)
         (for-each proc (vector->list vec)))

      (define (vector->string vec . range)
         (list->string (sublist (vector->list vec) range)))

      (define (string->vector str . range)
         (list->vector (sublist (string->list str) range)))

      (define (string->utf8 str . range)
         (define (leaf s) (or (ext "string-leaf-utf8" s #f #f) (error "not a Unicode string:" str)))
         (define (chunks s tail)
            (if (eq? (type s) type-string-dispatch)
               (let loop ((i (tuple-length s)) (tail tail))
                  (if (< i 2) tail (loop (- i 1) (chunks (ref s i) tail))))
               (cons (leaf s) tail)))
         (cond
            ((pair? range)
               (let ((points (sublist (string->runes str) range)))
                  (if (all scalar-value? points)
                     (list->bytevector (utf8-encode points))
                     (error "not a Unicode string:" str))))
            ((eq? (type str) type-string-dispatch) (bytevector-concatenate (chunks str '())))
            (else (leaf str))))

      (define (utf8->string bvec . range)
         (let ((points (utf8-decode (sublist (bytevector->list bvec) range))))
            (if (and points (all scalar-value? points))
               (runes->string points)
               (error "not UTF-8:" bvec))))

      (define (floor-quotient n d)
         (floor (/ n d)))

      (define floor-remainder modulo)
      (define truncate-quotient quotient)
      (define truncate-remainder remainder)

      (define (floor/ n d)
         (values (floor-quotient n d) (floor-remainder n d)))

      # owl doesn't have inexact numbers, so any argument
      # coming in will always be rational differing by 0
      (define rationalize K)

      (define (exact? n) #t)
      (define (inexact? n) #f)
      (define exact self)
      (define inexact self)
      (define exact-integer? integer?)

      (define (string-for-each proc str)
         (str-fold (λ (_ c) (proc c)) #t str))

      (define string->number
         (case-lambda
            ((str base)
               (list->number (string->list str) base))
            ((str)
               (list->number (string->list str) 10))))

      (define (string->integer str)
         (let ((n (string->number str 10)))
            (and (integer? n) n)))

      (define (number->string/base n base)
         (list->string (render-number n '() base)))

      (define number->string
         (case-lambda
            ((n) (number->string/base n 10))
            ((n base) (number->string/base n base))))

      (define (square x) (* x x))

      (define-syntax call-with-values
         (syntax-rules ()
            ((call-with-values (lambda () exp) (lambda (arg ...) body))
               (receive exp (lambda (arg ...) body)))
            ((call-with-values thunk (lambda (arg ...) body))
               (receive (thunk) (lambda (arg ...) body)))))

      (define-syntax do
         (syntax-rules (__init)
            ((do __init () ((var init step) ...) (test then ...) command ...)
               (let loop ((var init) ...)
                  (if test
                     (begin then ...)
                     (begin
                        command ...
                        (loop step ...)))))
            ((do __init ((var init step) . rest) done . tail)
               (do __init rest ((var init step) . done) . tail))
            ((do __init ((var init) . rest) done . tail)
               (do __init rest ((var init var) . done) . tail))
            ((do (vari ...) (test exp ...) command ...)
               (do __init (vari ...) () (test exp ...) command ...))))

      (define-syntax let*-values
         (syntax-rules ()
            ((let*-values (((var ...) gen) . rest) . body)
               (receive gen
                  (λ (var ...) (let*-values rest . body))))
            ((let*-values () . rest)
               (begin . rest))))

      (define-syntax let-values
         (syntax-rules ()
            ((let-values . stuff) (let*-values . stuff))))

      (define-syntax let*
         (syntax-rules ()
            ((let* . stuff) (lets . stuff))))
))
