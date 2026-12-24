# The text of whole.scm for the SX compiler: `sx-equal?` is a function for its type, and the runtime and the room are constants. PASSES
# is what the program does, to measure it: `push`, `lower` or `bottom` stop there and give no octets
# Usage: whole-text.scm TARGET OUT [PASSES]
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend lisp self target) (only (frontend lisp tests runtime) runtime)
	(only (frontend sx text join) sx-join))

(define names '((lz-index . lc-same-key) (cg-index . lc-same-pair)))
(define (replaced e name)
	(cond ((pair? e) (cons (replaced (car e) name) (replaced (cdr e) name))) ((eq? e 'sx-equal?) name) (else e)))
(define (form d)
	(if (eq? (car d) 'define-fn)
		(let ((f (assq (car (cadr d)) names))) (replaced d (if f (cdr f) 'lc-same-nats)))
		d))
(define (spelled e)
	(cond
		((null? e) "()")
		((not (pair? e)) (str e))
		(else (str "(" (spelled (car e)) (foldr (λ (x l) (str " " (spelled x) l)) "" (cdr e)) ")"))))
# a value of SX as it stands in a text
(define (datum v)
	(cond ((eq? v 'Z) 0) ((not (pair? v)) v) ((memq (car v) '(B0 B1)) (nat->number v)) (else (cons (car v) (map datum (cdr v))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (target (string->symbol (car args)))
			(name (string->symbol (str "sx-lisp-" target))) (passes (if (null? (cddr args)) 'all (string->symbol (caddr args))))
			(forms (force-ll (read-ll (list->string (sx-join fs '(".") "frontend/lisp/self/whole.scm" name)))))
			(run (list 'quote (datum (target-runtime target (runtime fs))))) (room (list 'quote (datum (target-room target))))
			(only (λ (e) (list 'match e '((quote None) (quote LcRefused)) '(_ (quote (ok Nil))))))
			(body
				(case passes
					((all) (list (string->symbol (str "lc-" target)) run room 'input))
					((push) (only '(lps-text input)))
					((lower) (list 'match '(lps-text input) (list '((quote Some) q) (only (list 'lz-lower run 'q))) '(_ (quote LcRefused))))
					((bottom) (only (list 'lc-bottom run room 'input)))
					(else (error "whole-text: no passes" passes))))
			(more
				(list
					# `lz-index` is used for names and for constants
					'(define-fn (lc-same-key (a t) (b t)) Bool
						(match a ((quote Nil) (lc-same-nats a b)) (((quote Cons) _ _) (lc-same-nats a b)) (_ (lc-same-const a b))))
					(list 'define-fn '(main (input (List Nat))) 'LcOut body))))
		(if (write-file fs (cadr args) (string->bytes (foldr (λ (d l) (string-append (spelled (form d)) "\n" l)) "" (append forms more)))) 0
			(error "whole-text: cannot write" (cadr args)))))
