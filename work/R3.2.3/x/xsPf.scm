# Transpiled once from R3.2.3/x/xsPf.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x xsPf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 x xsLib) F) R3.2.3/x/xsLib:)
		(prefix (only (R3.1.1 fe xblocks) F) R3.1.1/fe/xblocks:)
		(only (R3.1.1 fe xblocks) fex-bs fex-cs fex-dne fex-gs fex-inj fex-is fex-mem fex-ord)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 x xsLib) xic-tab xs-mem xs-ns xs-walk2))
	(export F xf-fex xf-tag xf-pf)
	(begin
		(define F (unit "R3.2.3/x/xsPf"))
		(import-unit F R3.2.3/x/xsLib:F)
		(import-unit F R3.1.1/fe/xblocks:F)
		# `(xf-pf e)`: `xs-pf` over R3.1.1's closed terms, with the tags `(CS k)`, `(GS k)`, `(BS k)`, `(FINJ k)`, `(FMEM)`,
		# `(FDNE i j)`, `(FORD p ..)` of the blocks of `fe_xProg`
		(define xf-fex '(cz mz ms cS pMul u100000000 ws_pr bytes_empty))
		(define (xf-tag k e)
			(mm1-lazy
				(let* ((h (car e)))
					(if (mm1-equal? k 'is) (if (mm1-truthy (xs-mem h xf-fex)) (fex-is e) (tac-return #false))
						(if (mm1-equal? h 'CS) (tac-return (fex-cs (nth 1 e)))
							(if (mm1-equal? h 'GS) (tac-return (fex-gs (nth 1 e)))
								(if (mm1-equal? h 'BS) (tac-return (fex-bs (nth 1 e))) (if (mm1-equal? h 'FINJ) (tac-return (fex-inj (nth 1 e) 14)) (if (mm1-equal? h 'FMEM) (tac-return fex-mem) (if (mm1-equal? h 'FDNE) (tac-return (fex-dne (nth 1 e) (nth 2 e))) (if (mm1-equal? h 'FORD) (tac-bind (tac-bind (mm1-map (mm1-efn (lambda (a) (mm1-lazy (xs-walk2 xic-tab (mm1-efn xf-tag) a)))) (cdr e)) (lambda (%v3) (tac-return (fex-ord %v3)))) (lambda (%v4) (tac-return (list 'ax_mp 'tru %v4)))) (tac-return #false))))))))))))
		(define (xf-pf e)
			(mm1-lazy (tac-bind (xs-walk2 xic-tab (mm1-efn xf-tag) (xs-ns e)) (lambda (%v6) (fresh %v6)))))))
