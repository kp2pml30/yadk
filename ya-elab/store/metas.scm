# ya-lisp ya-elab/store/metas.scm: metavariables until the C store refuses one, past 2^24 indices
(import (ya store))

(define (main sys)
	(lets ((S (sys-store sys)) (fresh (store-fresh S)) (st ((store-start S))))
		(let loop ((i 0) (st st))
			(lets ((m st (fresh st)))
				(if (= i 16777215)
					(debug-print "the 2^24th metavariable: " ((store-stats S) st)))
				(loop (+ i 1) st)))))
