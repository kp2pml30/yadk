# What is known at the start of a block of ranks 1 and 2: the names of rank 2 are those that the program has for it
(define-library (backend baseline proof entered)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(prefix (only (backend baseline proof starts) F) backend/baseline/proof/starts:)
		(prefix (only (backend baseline proof ranks) F) backend/baseline/proof/ranks:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/entered"))
		(import-unit F backend/baseline/proof/starts:F)
		(import-unit F backend/baseline/proof/ranks:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		(def F pub blp_knows ((E H F X B Y class) (dummy s n w set)) wff
			#"E. s E. n E. w (pr B (pr s (pr n w)) e. E /\ Y = yb_set (blr_args F X H) blr_lispKey (pr n w)) \/ (~ E. w pr B w e. E /\ Y = blr_args F X H)")
		(theorem F blp_noPair ((A class)) "~ A e. mz" '(ax_mp (Lsyl xNone (iand (La1i mEqId) Lid)) inot))
		(theorem F blp_noEntry ((Q wff) (H F X B Y class) (bound s n w set)) #"E. s E. n E. w (pr B (pr s (pr n w)) e. mz /\ Y = yb_set (blr_args F X H) blr_lispKey (pr n w)) -> Q"
			'(!! eex s (!! eex n (!! eex w (sylc absurd (La1i blp_noPair) anl)))))
		(theorem F blp_noneAt ((B class) (bound w set)) "E. w pr B w e. mz -> mz e. mz" '(!! eex w (sylc absurd (La1i blp_noPair) Lid)))
		(theorem F pub blp_knowsNone ((H F X B Y class)) "blp_knows mz H F X B Y <-> Y = blr_args F X H"
			(named '(ibii (eor (!! blp_noEntry s n w) anr) (orrd (iand (mtd (La1i blp_noPair) (La1i (!! blp_noneAt w))) Lid)))))
	))
