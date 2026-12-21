# Case equations of E's list_append, list_take and c_bk_spine by (bootstrap sx rec cases), its refusals, list induction
(define-library (bootstrap sx-compiler rec cases-test)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx rec cases) rec-cases rec-cases-try rec-case-try)
		(prefix (only (bootstrap sx rec lind) F) bootstrap/sx/rec/lind:)
		(prefix (only (bootstrap sx-compiler export bk layout) F) bootstrap/sx-compiler/export/bk/layout:))
	(export F rec-cases-test)
	(begin
		(define rec-cases-test
			(list
				(λ (env) (rec-cases env 'list_append 'rcs_append))
				(λ (env) (rec-cases env 'list_take 'rcs_take))
				(λ (env) (rec-cases env 'c_bk_spine 'rcs_spine))))
		(define (refused? r msg) (and (pair? r) (eq? (car r) 'rec-refused) (member msg r)))
		(define tests
			(list
				(cons "no def" (λ (env) (refused? (rec-cases-try env 'rcs_none 'rcs_x) "no def")))
				(cons "a case without the premise its arm needs"
					(λ (env) (refused? (rec-case-try env 'rcs_x 'list_append '((sx_Cons H T) X2) '((ws_isSet H) (ws_isSet T) (ws_isSet X2))) "undecided")))
				(cons "only the cases asked"
					(λ (env) (let ((r (rec-cases-try env 'list_take 'rcs_x '(only "Cons" "B0")))) (and (pair? r) (= (length r) 1)))))))
		(define F (unit "bootstrap/sx-compiler/rec/cases-test"))
		(import-unit F bootstrap/sx/rec/lind:F)
		(import-unit F bootstrap/sx-compiler/export/bk/layout:F)
		(generate F (λ (env m) ((list-ref rec-cases-test 0) env)))
		(generate F (λ (env m) ((list-ref rec-cases-test 1) env)))
		(generate F (λ (env m) ((list-ref rec-cases-test 2) env)))
		(generate F
			(λ (env m)
				(for-each (λ (t) (if (not ((cdr t) env)) (error "bootstrap/sx-compiler/rec/cases-test: failed:" (car t)))) tests)
				'()))))
