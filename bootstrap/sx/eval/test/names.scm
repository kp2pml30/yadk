# Helpers are named by their content: those of goal ev_nOdd are the same after other goals, and with names of
# no hash each collides, takes a suffix and is proved
(define-library (bootstrap sx eval test names)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval test fns) F) bootstrap/sx/eval/test/fns:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/names"))
		(import-unit F bootstrap/sx/eval/test/fns:F)
		(define goal '(ev_nOdd (both_odd (sx_pair (sx_B1 (sx_Z)) (sx_B1 (sx_B1 (sx_Z)))))))
		(define goals
			(list '(ev_nDiffer (differ (sx_pair (sx_B1 (sx_Z)) (sx_B1 (sx_B1 (sx_Z))))))
				'(ev_nDeep (deep2 (sx_B1 (sx_B1 (sx_Z)))))
				'(ev_nQuad (quad (sx_B1 (sx_B1 (sx_Z)))))
				goal))
		(define (names ds) (map (λ (d) (cadr (cadr d))) ds))
		(generate F
			(λ (env mutation)
				(lets ((alone (sx-eval-goals env 'evn (list goal))) (after (sx-eval-goals env 'evn goals))
						(clash (sx-eval-goals env 'evn goals '((name-length . 0)))))
					(if (null? (cdr alone)) (error "names: no helper of" goal))
					(for-each (λ (d) (if (not (member d after)) (error "names: other goals change" d))) alone)
					(if (not (and (memq 'evn_s (names clash)) (memq 'evn_s_1 (names clash)) (memq 'evn_s_2 (names clash))))
						(error "names: no collision in" (names clash)))
					(if (not (= (length clash) (length after))) (error "names: a collision loses helpers of" (names after)))
					clash)))))
