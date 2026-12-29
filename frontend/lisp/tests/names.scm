# How the .mm0 files spell the names that the meaning knows: all of `lt_globals`, printed, and each other symbol. The pushing has the
# same names with the same numbers, and the same words of the syntax
(import (owl toplevel) (only (frontend lisp push push) lps-globals lps-word) (only (frontend lisp push text) lps-text)
	(only (frontend lisp tests decode) caller entries nat))

(define files
	'("logic/word/widths.mm0" "frontend/sx/text/grammar.mm0" "frontend/lisp/source/values.mm0" "frontend/lisp/source/machine.mm0"
		"frontend/lisp/source/primitives.mm0" "frontend/lisp/source/read.mm0" "frontend/lisp/source/text.mm0"))
(define procedures '(("values" . lm_values) ("call-with-values" . lm_cwv) ("apply" . lm_apply)))
(define primitives
	'(("cons" . lp_cons) ("car" . lp_car) ("cdr" . lp_cdr) ("null?" . lp_isNull) ("pair?" . lp_isPair) ("eq?" . lp_eq) ("eqv?" . lp_eq) ("+" . lp_add)
		("-" . lp_sub) ("*" . lp_mul) ("quotient" . lp_quotient) ("remainder" . lp_remainder) ("=" . lp_equal) ("<" . lp_less)
		("integer?" . lp_isInteger) ("symbol?" . lp_isSymbol) ("boolean?" . lp_isBoolean) ("procedure?" . lp_isProcedure)
		("bytevector?" . lp_isBytes) ("list->bytevector" . lp_ofList) ("bytevector-length" . lp_length) ("bytevector-u8-ref" . lp_at)
		("typed?" . lp_isTyped) ("typed" . lp_type) ("type-name" . lp_typeName) ("inner" . lp_inner) ("error" . lp_error)
		("<<" . lp_shl) (">>" . lp_shr) ("band" . lp_band) ("bior" . lp_bior) ("bxor" . lp_bxor)
		("symbol->octets" . lp_nameOf) ("octets->symbol" . lp_symbolOf)))
(define symbols
	'(("#quote" . lt_quote) ("#lambda" . lt_lambda) ("#if" . lt_if) ("#letrec" . lt_letrec) ("#seq" . lt_seq) ("define" . lt_define) ("main" . lt_main)
		("quote" . lr_quote) ("quasiquote" . lr_quasi) ("unquote" . lr_unquote) ("unquote-splicing" . lr_splicing) ("utf8" . ln_utf8)
		("pure" . ln_pure) ("bind" . ln_bind) ("op" . ln_op) ("write" . ln_write) ("read" . ln_read) ("fail" . ln_fail) ("Ok" . ln_ok)
		("Err" . ln_err) ("io" . ln_io)))

(define words '(("#quote" . lwQuote) ("#lambda" . lwLambda) ("#if" . lwIf) ("#letrec" . lwLetrec) ("#seq" . lwSeq) ("#lambd" . lwBad) ("define" . lwNone)))

(define (unnat n) (cond ((= n 0) 'Z) ((even? n) (list 'B0 (unnat (quotient n 2)))) (else (list 'B1 (unnat (quotient n 2))))))
(define (octets s) (foldr (λ (x r) (list 'Cons (unnat x) r)) 'Nil (string->bytes s)))
(define (from-sx l) (if (pair? l) (cons (cadr l) (from-sx (caddr l))) '()))
(define (pushed . xs) (lps-text (octets (foldr str "" xs))))
(define (defines w) (pushed "(define " w " (#lambda (x) x)) (define main (#lambda (x) x))"))
(define (uses w) (pushed "(define main (#lambda (x) (" w " x x)))"))
# what the pushing has otherwise than the names NAMES of the language and its primitives NUMBERED, `(NAME . NUMBER)`
(define (differs names numbered)
	(let ((own (map (λ (w) (bytes->string (map nat (from-sx w)))) (from-sx (lps-globals)))))
		(append
			(if (equal? (sort (λ (a b) (< (cdr a) (cdr b))) (filter (λ (e) (not (equal? (car e) "eqv?"))) numbered)) (zip cons own (iota 0 1 (length own)))) '()
				(list 'lps-globals))
			(if (and (pair? (uses "eq?")) (equal? (uses "eqv?") (uses "eq?")) (not (equal? (uses "eq?") (uses "car")))) '() (list "eqv?"))
			(if (pair? (defines "other")) '() (list "other"))
			(filter (λ (w) (pair? (defines w))) names)
			(filter (λ (e) (not (eq? (cdr e) (lps-word (list 'ldSym (octets (car e))))))) words))))

# the text of the symbol `lp_sym L`, a pair of 10 and characters
(define (name s) (let loop ((l (cdr s))) (if (= (car l) 2) (cons (cdadr l) (loop (cddr l))) '())))
(define (spelled s) (bytes->string (name s)))

(define (main sys)
	(lets ((call (caller (sys-fs sys) files (put empty 'yb_set (λ (g x v) (cons (cons x v) (entries g))))))
			(value (λ (w) (call w '())))
			(globals (map (λ (e) (cons (spelled (car e)) (cdr e))) (value 'lt_globals)))
			(wanted
				(append (map (λ (e) (cons (car e) (value (cdr e)))) procedures)
					(map (λ (e) (cons (car e) (call 'lm_prim (list (value (cdr e)))))) primitives)))
			(numbers (map (λ (e) (value (cdr e))) primitives))
			(wrong
				(append
					(if (equal? globals wanted) '() (list 'lt_globals))
					# `eq?` and `eqv?` are 1 primitive, all others have their own numbers, without a gap
					(if (equal? (sort < numbers) (sort < (cons (value 'lp_eq) (iota 0 1 (- (length numbers) 1))))) '() (list 'numbers))
					(filter (λ (e) (not (equal? (spelled (value (cdr e))) (car e)))) symbols)
					(differs (map car globals) (zip (λ (e n) (cons (car e) n)) primitives numbers)))))
		(for-each (λ (e) (debug-print (car e) " " (cdr e))) globals)
		(if (null? wrong)
			(begin (debug-print (length globals) " global names and " (length symbols) " other symbols: OK") 0)
			(begin (debug-print "not spelled or numbered as they should be: " wrong) 1))))
