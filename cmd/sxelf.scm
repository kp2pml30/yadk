# The SX compiler for the bottom subset as a command (cmd/sxelf.sh), untrusted: (sxelf sys PROGRAM F) with arguments
# OUT K [INPUT] writes the ELF of F, a function of PROGRAM from the octets of stdin to 'ok of those of stdout, or 'err, with
# an arena of 2^K octets. INPUT gets the octets that the compiler reads, so that a compiled compiler can do the same
# Exit 0 written; 1 not written, the reason on stderr; 2 bad usage

(define-library (cmd sxelf)
	(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend sx lift) (bootstrap sx-compiler src sx main))
	(export sxelf)
	(begin
		(define (octets l)
			(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
		(define (sxelf sys program f)
			(define (fail code msg) (write-stderr sys (string-append "sxelf: " msg "\n")) code)
			(define (write file l) (or (write-file (sys-fs sys) file l) (begin (fail 1 (string-append "cannot write " file)) #false)))
			(let* ((args (cdr (command-line sys))) (k (and (>= (length args) 2) (string->number (cadr args) 10))))
				(if (not (and (memv (length args) '(2 3)) (integer? k) (<= 0 k) (< k 47)))
					(fail 2 "arguments OUT K [INPUT], K below 47")
					(lets ((input (core-octets (sx-core program f) k))
							(r (sxc-main (foldr (λ (o l) (list 'Cons (number->nat o) l)) 'Nil input))))
						(cond
							((and (pair? (cddr args)) (not (write (caddr args) input))) 1)
							((eq? r 'err) (fail 1 "the constants or a block need more than 2^K octets, or the code more than 252 MiB"))
							((write (car args) (octets (cadr r))) 0)
							(else 1))))))))
