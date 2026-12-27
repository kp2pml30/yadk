# The pairs of rank 2, as `fairobjects` for rank 1
(define-library (backend baseline proof fairlisp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) el-ex)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str)
		(only (backend baseline proof pairs) all-by)
		(only (backend baseline proof lisppairs) lisp-cases lisp-named-of)
		(only (backend baseline proof fairrows) rows row-fair)
		(only (backend baseline proof fairobjects) all-fair)
		(prefix (only (backend baseline proof fairobjects) F) backend/baseline/proof/fairobjects:)
		(prefix (only (backend baseline proof lisppairs) F) backend/baseline/proof/lisppairs:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/fairlisp"))
		(import-unit F backend/baseline/proof/fairobjects:F)
		(import-unit F backend/baseline/proof/lisppairs:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# --1 case: a row that takes turns has 2 lists, the first one is of the last turn
		(define (last-turn? c) (member (car c) '("FillEnd" "OutwardsEnd" "LoadNamesEnd" "PutWordsEnd")))
		(define (ops-of c)
			(let ((turns (map cadr (filter (λ (row) (= (car row) (cadr (cadr c)))) rows))))
				(cond ((null? turns) (error "fairlisp: no such row" (car c))) ((or (null? (cdr turns)) (last-turn? c)) (car turns)) (else (cadr turns)))))
		(define (case-fair c) (el-ex (lisp-named-of c) (row-fair (cadr (cadr c)) (ops-of c) 'hIs '(Lsyl xEq1 anl) (on 'anr 'anr 'anr))))
		(define F (add-theorem F 'bpf_lispPairAtFair '((Es K Y Fo Fn Ax Bx Cx Dx Fv E X Is Yn Js class) (hIs "xSet Is"))
			"blr_lispPairAt Es K Y Fo Fn Ax Bx Cx Dx Fv E X Is Yn Js -> blp_fair (blt_with (blt_put Fo Fn Ax Bx Cx Dx Fv) E X) Is Js"
			(named `(Lsyl ,(all-by (λ (p r) `(eori ,p ,r)) (map case-fair lisp-cases)) anr))))

		# --All pairs
		(define F (add-theorem F 'bpf_lispPairForFair '((Es K Y Fi E X Is Yn Js class) (hIs "xSet Is"))
			"blr_lispPairFor Es K Y Fi E X Is Yn Js -> blp_fair (blt_with Fi E X) Is Js"
			(named (el-ex '(i n a b c d v) `(mpbird (Lsyl bpf_wholeC anl) (Lsyl (bpf_lispPairAtFair hIs) anr))))))
		(theorem F pub blr_lispPairsFair ((Es K class)) "blp_fairs (blr_lispPairs Es K)" (all-fair 'blr_lispMemberC '(bpf_lispPairForFair xSetS)))
	))
