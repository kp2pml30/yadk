# `c-p4f-compile` (bootstrap/sx-compiler/src/bk/fast.scm) gives the result of `c-p4c-compile` on the YAIR examples' blocks and
# data (cmd/yair.scm's output) and on mutations that `p4c_src` refuses. Usage: ya-elab -I . THIS TERM...

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src top value) (bootstrap sx-compiler src bk cv) (bootstrap sx-compiler src bk image)
	(bootstrap sx-compiler src bk fast))

(define (irl-append a b) (if (eq? a 'nil) b (list 'pair (cadr a) (irl-append (caddr a) b))))
(define (label b) (list 'codeV (cadr b)))
(define (last-block l) (if (eq? (caddr l) 'nil) (cadr l) (last-block (caddr l))))
# each block's branches moved to the then-arm of a branch
(define (nest l)
	(if (eq? l 'nil) l
		(let ((b (cadr l)))
			(list 'pair (list 'block (cadr b) (caddr b) (list 'br 'cz (cadddr b) (cadddr b))) (nest (caddr l))))))
(define (table . cells)
	(list 'pair (list 'tab 'cz '(tCode nil) (foldr (λ (x r) (list 'pair x r)) 'nil cells)) 'nil))
# D with 2^2 cells per table and the only table T
(define (with-table d t) (list 'data (list 'old '(B0 (B1 Z)) (caddr (cadr d)) t) (caddr d)))

(define (main sys)
	(define (same name l d)
		(if (equal? (c-p4f-compile cv-eq l d) (c-p4c-compile cv-eq l d))
			0
			(begin (write-stderr sys (string-append "fast: differs from c-p4c-compile: " name "\n")) 1)))
	(foldl
		(λ (bad file)
			(lets ((ld (sx-read-value (string-append "(" (read-file-string (sys-fs sys) file) ")"))) (l (car ld)) (d (cadr ld))
					(first (label (cadr l))) (last (label (last-block l))) (none '(codeV (vHelper (s (s (s (s (s (s (s (s (s cz)))))))))))))
				(if (not (pair? (c-p4f-compile cv-eq l d))) (error "fast: no image:" file))
				(+ bad (same file l d)
					(same (string-append file ", no blocks") 'nil d)
					(same (string-append file ", without block 0") (caddr l) d)
					(same (string-append file ", every block twice") (irl-append l l) d)
					(same (string-append file ", nested branches") (nest l) d)
					(same (string-append file ", a code table") l (with-table d (table first first last none)))
					(same (string-append file ", a short table") l (with-table d (table none first first)))
					(same (string-append file ", words in a code table") l (with-table d (table '(wordV (B1 Z)) first '(handleV cz) '(wordV Z)))))))
		0 (cdr (command-line sys))))
