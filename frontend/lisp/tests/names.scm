# The names that ../source/text.mm0 gives a meaning against those of ../push/push.scm: each primitive has the same number in both, all
# else that is bound is refused by the pushing, and both have the same words of the syntax
(import (owl toplevel) (only (frontend lisp push push) lps-globals lps-text lps-word) (only (frontend lisp tests decode) caller entries nat))

(define files
	'("logic/word/widths.mm0" "frontend/sx/text/grammar.mm0" "frontend/lisp/source/machine.mm0" "frontend/lisp/source/primitives.mm0"
		"frontend/lisp/source/read.mm0" "frontend/lisp/source/text.mm0"))
(define keywords
	'((lt_lambda . lwLambda) (lt_letrec . lwLetrec) (lt_if . lwIf) (lr_quote . lwQuote) (lt_define . lwDefine) (lt_recordType . lwRecord)))

(define (unnat n) (cond ((= n 0) 'Z) ((even? n) (list 'B0 (unnat (quotient n 2)))) (else (list 'B1 (unnat (quotient n 2))))))
(define (sx-list l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
(define (from-sx l) (if (pair? l) (cons (cadr l) (from-sx (caddr l))) '()))
# the text of the symbol `lp_sym L`, a pair of 10 and characters
(define (name s) (let loop ((l (cdr s))) (if (= (car l) 2) (cons (cdadr l) (loop (cddr l))) '())))
(define (refused? w) (not (pair? (lps-text (sx-list (map unnat (string->bytes (str "(define main (lambda (sys) " w "))"))))))))

(define (main sys)
	(let* ((call (caller (sys-fs sys) files (put empty 'yb_set (λ (g x v) (cons (cons x v) (entries g))))))
			(globals (map (λ (e) (cons (bytes->string (name (car e))) (cdr e))) (call 'lt_globals '())))
			(primitive? (λ (e) (eq? (cadr e) 6)))
			(pushed (map (λ (x) (bytes->string (map nat (from-sx (cadr x))))) (from-sx (lps-globals))))
			(wrong
				(append
					(filter (λ (e) (not (and (< (cddr e) (length pushed)) (equal? (list-ref pushed (cddr e)) (car e))))) (filter primitive? globals))
					(filter (λ (w) (not (assoc w globals))) pushed)
					(filter (λ (e) (not (refused? (car e)))) (remove primitive? globals))
					(filter (λ (k) (not (eq? (cdr k) (lps-word (list 'ldSym (sx-list (map unnat (name (call (car k) '()))))))))) keywords))))
		(if (null? wrong)
			(begin (debug-print (length pushed) " primitives and " (length keywords) " words of the syntax: OK") 0)
			(begin (debug-print "text.mm0 and push.scm differ in: " wrong) 1))))
