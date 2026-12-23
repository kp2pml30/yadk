# Whether def NAME of JOINED.mm0, a joined file that mm0-c accepted, is the list of the octets of FILE, for each pair given
# Usage: ya-lisp cmd/sxoctets.scm JOINED.mm0 (NAME FILE) ...
(import (owl toplevel) (ya sys) (mm0 error) (mm0 lex) (mm0 load) (mm0 env))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))))
		(if (or (< (length args) 3) (even? (length args))) (error "usage: sxoctets JOINED.mm0 (NAME FILE) ...:" args))
		(lets ((loaded cache atoms (load-file fs empty-cache empty-atoms (car args)))
				(decls (cond ((mm0-error? loaded) (error "sxoctets:" (format-error loaded))) ((pair? loaded) (cdr loaded)) (else (error "sxoctets: cannot read" (car args)))))
				# the nullary defs, which stand for their bodies, but the constructors
				(bodies
					(fold (λ (ff d) (if (and (eq? (decl-kind d) 'def) (null? (caddr d)) (not (memq (decl-name d) '(sx_Nil sx_Z)))) (put ff (decl-name d) (list-ref d 5)) ff))
						empty decls)))
			(define (node e) (let ((b (and (null? (cdr e)) (get bodies (car e) #f)))) (if b (node b) e)))
			(define (number e)
				(let ((n (node e)))
					(case (car n)
						((sx_Z) 0)
						((sx_B0) (* 2 (number (cadr n))))
						((sx_B1) (+ 1 (* 2 (number (cadr n)))))
						(else (error "sxoctets: not a numeral:" (car n))))))
			(define (numbers e)
				(let loop ((e e) (out '()))
					(let ((n (node e)))
						(case (car n)
							((sx_Nil) (reverse out))
							((sx_Cons) (loop (caddr n) (cons (number (cadr n)) out)))
							(else (error "sxoctets: not a list:" (car n)))))))
			(let loop ((xs (cdr args)))
				(if (null? xs) 0
					(lets ((name (string->symbol (car xs))) (file (cadr xs)) (octets (read-file fs file)))
						(if (not (get bodies name #f)) (error "sxoctets: no def" name))
						(if (not (and octets (equal? (numbers (list name)) (bytevector->list octets)))) (error "sxoctets: not the octets of the file:" (list name file)))
						(loop (cddr xs))))))))
