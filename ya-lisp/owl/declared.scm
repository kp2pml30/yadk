(define-library (owl declared)
	(export declared)
	(import (owl core) (owl list) (owl math) (owl symbol) (only (owl syscall) error))
	(begin
		(define (declared name)
			(let loop ((i 1))
				(let ((d (ext 0 i #f #f)))
					(cond
						((not d) (error "no declared function" name))
						((not (eq? (string->symbol (car d)) name)) (loop (+ i 1)))
						(else
							(let ((key (car d)))
								(case (cadr d)
									((0) (λ () (ext key #f #f #f)))
									((1) (λ (a) (ext key a #f #f)))
									((2) (λ (a b) (ext key a b #f)))
									(else (λ (a b c) (ext key a b c))))))))))))
