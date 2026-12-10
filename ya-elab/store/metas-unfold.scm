# ya-lisp ya-elab/store/metas-unfold.scm: the last metavariable index taken, then an unfolding that
# needs 1 for a dummy of a definition; the C store refuses it naming the state, as store-fresh does
(import (ya store))

(define (main sys)
	(lets ((S (sys-store sys)) (fresh (store-fresh S)) (st ((store-start S)))
			# head 1 unfolds to (2 formal-0 formal-1): formal 1 is a dummy
			(f0 st ((store-formal S) st 0))
			(f1 st ((store-formal S) st 1))
			(body st ((store-app S) st 2 (list f0 f1)))
			(st ((store-define S) st 1 body))
			(c st ((store-app S) st 3 '()))
			(a st ((store-app S) st 1 (list c)))
			(b st ((store-app S) st 2 (list c c))))
		(let loop ((i 0) (st st))
			(if (< i 16777216)
				(lets ((m st (fresh st))) (loop (+ i 1) st))
				(begin
					(debug-print "metavariables: " ((store-stats S) st))
					((store-unify S) st a b))))))
