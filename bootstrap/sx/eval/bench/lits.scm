# Goals of the bench units: nat_inc on 2^K - 1, the longest carry chain of K bits; nat_dbl on K B1-nodes
(define-library (bootstrap sx eval bench lits)
	(import (owl toplevel) (only (bootstrap sx eval eval) sx-eval-goals) (only (bootstrap sx eval test crec) crec-options)
		(only (bootstrap sx eval test pilot) pilot-options))
	(export inc-decls dbl-defs dbl-decls cdbl-decls)
	(begin
		(define (ones k) (if (= k 0) '(sx_Z) (list 'sx_B1 (ones (- k 1)))))
		(define (pow k) (if (= k 0) '(sx_B1 (sx_Z)) (list 'sx_B0 (pow (- k 1)))))
		(define (name s k) (string->symbol (string-append s (number->string k 10))))
		(define (inc-decls env k)
			(sx-eval-goals env 'evi (list (list (name "inc" k) (list 'nat_inc (ones k)) (pow k))) pilot-options))

		# literals past 8192 nodes are named by defs dbl_c1 .. of 1024 nodes each, as no mm0-c
		# declaration holds 65536 terms; bench.sh writes the same
		(define chunk 1024)
		(define (b1s n leaf) (if (= n 0) leaf (list 'sx_B1 (b1s (- n 1) leaf))))
		(define (chunks k)
			(let loop ((i 1) (left k) (prev '(sx_Z)) (out '()))
				(if (= left 0)
					(reverse out)
					(let ((n (if (= i 1) (- k (* chunk (quotient (- k 1) chunk))) chunk)) (c (name "dbl_c" i)))
						(loop (+ i 1) (- left n) (list c) (cons (list c (b1s n prev)) out))))))
		(define (lit k) (if (<= k 8192) (ones k) (list (car (car (reverse (chunks k)))))))

		(define (dbl-defs k)
			(if (<= k 8192) '() (map (λ (c) (list 'pub (list 'def (car c) '() '(class ()) '() (cadr c)) #f)) (chunks k))))

		# track C's dbl on the natural k: k recursive calls
		(define (mss k) (if (= k 0) '(mz) (list 'ms (mss (- k 1)))))
		(define (cdbl-decls env k)
			(sx-eval-goals env 'evk (list (list (name "cdbl" k) (list 'dbl (mss k)) (mss (* 2 k)))) crec-options))

		# nat_dbl on a literal of k B1-nodes
		(define (dbl-decls env k)
			(sx-eval-goals env 'evd (list (list (name "dbl" k) (list 'nat_dbl (lit k)) (list 'sx_B0 (lit k))))))))
