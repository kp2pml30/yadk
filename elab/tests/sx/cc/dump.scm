# For mirror.py: `(BLOCKS DATA)` of the module in MODULE, the SX values `r34-blocks M`, `r34-data M Args B K`
# with naturals as numerals, to DUMP; to NODES `(j m t environment-size first-slot slots)` of every node as the SX
# backend lays them out, one per line. Usage: ya-elab -I work -I . THIS MODULE DUMP NODES B K [ARG ...]

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src top value) (bootstrap sx-compiler src fe walk)
	(bootstrap sx-compiler src top data) (bootstrap sx-compiler src top compile) (bootstrap sx-compiler src bk layout))

(define (n x) (number->nat x))
(define (to-seq l) (if (null? l) 'SNil (list 'SCons (n (car l)) (to-seq (cdr l)))))

(define (nodes l)
	(let ((nb (nat->number (c-bk-nb l))))
		(foldr append '()
			(map
				(λ (j)
					(foldr append '()
						(map
							(λ (m)
								(map
									(λ (t)
										(list j m t (nat->number (c-bk-en l (n j) (n m) (n t)))
											(nat->number (c-p4c-idx l (n j) (n m) (n t) 'Z))
											(nat->number (c-p4c-size (cadr (c-bk-node l (n j) (n m) (n t)))))))
									(iota 0 1 (nat->number (c-bk-gl (cadr (c-bk-node l (n j) (n m) 'Z)))))))
							(iota 0 1 (+ 1 (nat->number (c-bk-n l (n j))))))))
				(iota 0 1 nb)))))

(define (main sys)
	(lets ((args (cdr (command-line sys)))
			(m (sx-read-value (read-file-string (sys-fs sys) (car args))))
			(nums (map (λ (s) (string->number s 10)) (cdddr args)))
			(l (cadr (r34-blocks m)))
			(d (r34-data m (to-seq (cddr nums)) (n (car nums)) (n (cadr nums)))))
		(if (and
				(write-file-string (sys-fs sys) (cadr args) (list->string (render (list (sx-show-value l) (sx-show-value d)) '())))
				(write-file-string (sys-fs sys) (caddr args)
					(foldr (λ (x acc) (string-append (list->string (render x '())) "\n" acc)) "" (nodes l))))
			0
			1)))
