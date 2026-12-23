# 12 nested calls that use an argument twice: evaluated once each, so the proofs stay small
(define-library (bootstrap sx eval test nest)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval test fns) F) bootstrap/sx/eval/test/fns:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/nest"))
		(import-unit F bootstrap/sx/eval/test/fns:F)
		(define (nodes x) (if (pair? x) (fold (λ (n y) (+ n (nodes y))) 1 x) 1))
		# 1201 nodes; 320338 when each use of an argument evaluated it again
		(generate F
			(λ (env mutation)
				(let* ((ds (sx-eval-goals env 'evn '((ev_nest (nest (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_Z)))))))) '())) (n (nodes ds)))
					(if (> n 4000) (error "nest: the proofs have too many nodes:" n) ds))))))
