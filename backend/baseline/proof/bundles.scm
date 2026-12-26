# A step of links.scm that keeps proofs short: each step behind a call repeats the proofs of the state in front of it several times, so in a long chain they grow with each call
#
#   (bundled NEXT)   proves the long proofs of the state once, and NEXT has them as given
(define-library (backend baseline proof bundles)
	(import (owl toplevel)
		(backend object proof tac)
		(only (backend baseline proof links) has set-all lifted))
	(export bundled)
	(begin
		(define long 300)
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		# the leaves of T and N, but no more than are LONG
		(define (leaves t n) (cond ((> n long) n) ((pair? t) (leaves (cdr t) (leaves (car t) n))) (else (+ n 1))))
		(define (long? t) (> (leaves t 0) long))
		(define (bundled next)
			(λ (st)
				(let* ((keys (filter (λ (k) (and (has st k) (long? (has st k)))) (has st 'proofs))) (words (filter (λ (w) (long? (cdr w))) (has st 'words)))
						(proofs (append (map (λ (k) (has st k)) keys) (map cdr words))) (n (length proofs)))
					(if (= n 0) (next st)
						(let* ((given (map (λ (i) (part i n 'anr)) (iota 0 1 n))) (new (zip cons (map car words) (drop given (length keys))))
								(in (fold (λ (in p) (set-all in (car p) (cdr p))) (lifted st) (zip cons keys (take given (length keys)))))
								(rest (next (set-all in 'words (map (λ (w) (or (assoc (car w) new) w)) (has in 'words))))))
							(cons `(Lmpd ,(foldr (λ (p r) (if r `(iand ,p ,r) p)) #false proofs) (exp ,(car rest))) (cdr rest)))))))
))
