# A step of links.scm that keeps proofs short: each step behind a call repeats the proofs of the state in front of it several times, so in a long chain they grow with each call
#
#   (bundled NEXT)   proves all proofs of the state once, and NEXT goes on from these alone
(define-library (backend baseline proof bundles)
	(import (owl toplevel)
		(only (backend baseline proof links) has set-all))
	(export bundled)
	(begin
		# the conjunction of the N proofs PS, a balanced tree so that no path in it is long; and its parts from P, a proof of it
		(define (joined ps n)
			(if (= n 1) (car ps) (let ((k (quotient n 2))) `(iand ,(joined (take ps k) k) ,(joined (drop ps k) (- n k))))))
		(define (step part p) (if (eq? p 'Lid) part `(Lsyl ,part ,p)))
		(define (parts p n)
			(if (= n 1) (list p) (let ((k (quotient n 2))) (append (parts (step 'anl p) k) (parts (step 'anr p) (- n k))))))
		(define (bundled next)
			(λ (st)
				(let* ((keys (filter (λ (k) (has st k)) (has st 'proofs))) (words (has st 'words)) (proofs (append (map (λ (k) (has st k)) keys) (map cdr words))) (n (length proofs))
						(given (parts 'Lid n)) (count (length keys))
						(in (fold (λ (in p) (set-all in (car p) (cdr p))) st (zip cons keys (take given count))))
						(rest (next (set-all in 'words (zip cons (map car words) (drop given count))))))
					(cons `(Lmpd ,(joined proofs n) (La1i ,(car rest))) (cdr rest)))))
))
