# The raw program (Y1.1) of a checked one (docs/spec/yair/core.yamd), as text: without ghosts, `pre`, formulas and the names of
# theorems. `have` goes, and `assume` too: without it a run that had UB there has none. Untrusted: what is compiled is the
# text that this writes
# Usage: ya-elab -I . cmd/yair-erase.scm TEXT OUT

(import (owl toplevel) (ya sys))

# the operands of the ops that have the name of a theorem behind them
(define operands
	'(
		(mem_raw_load . 3) (mem_raw_store . 4) (mem_raw_forget . 2) (code_ptr_code . 2) (linux_amd64_read . 3) (linux_amd64_write . 3)
		(jump . 2) (jump-indirect . 2)))
(define (refuse form) (error "yair-erase: no raw form of" form))

(define (op f)
	(let ((n (and (pair? f) (assq (car f) operands))))
		(cond ((not n) f) ((> (length (cdr f)) (cdr n)) (cons (car f) (take (cdr f) (cdr n)))) (else f))))
(define (items l)
	(foldr
		(λ (f r)
			(cond
				((not (pair? f)) (refuse f))
				((memq (car f) '(have assume)) r)
				((eq? (car f) 'let) (if (and (pair? (caddr f)) (eq? (car (caddr f)) 'choose)) (refuse f) (cons (list 'let (cadr f) (op (caddr f))) r)))
				((eq? (car f) 'branch) (cons (list 'branch (cadr f) (items (caddr f)) (items (cadddr f))) r))
				(else (cons (op f) r))))
		'() l))
(define (form f)
	(cond
		((not (pair? f)) (refuse f))
		((eq? (car f) 'dialect) f)
		((eq? (car f) 'block)
			(let loop ((l (cdddr f)))
				(if (and (pair? l) (pair? (car l)) (memq (car (car l)) '(ghost pre))) (loop (cdr l))
					(append (take f 3) (items l)))))
		(else (refuse f))))

(define (main sys)
	(let ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(write-file-string fs (cadr args)
			(foldr (λ (f r) (string-append (list->string (render (form f) '())) "\n" r)) "" (force-ll (read-ll (read-file-string fs (car args))))))
		0))
