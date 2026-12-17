# Transpiled once from R3.1.3/yair/cmpValid.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 yair cmpValid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R2.3.2b yair sumValid) F) R3.1.3/stage/R2.3.2b/yair/sumValid:)
		(prefix (only (R3.1.3 yair cmpProg) F) R3.1.3/yair/cmpProg:)
		(only (R3.1.3 stage R2.3.2b yair sumValid) sv-arg sv-by sv-c64 sv-case sv-kop sv-lk sv-op sv-valid))
	(export F)
	(begin
		(define F (unit "R3.1.3/yair/cmpValid"))
		(import-unit F R3.1.3/stage/R2.3.2b/yair/sumValid:F)
		(import-unit F R3.1.3/yair/cmpProg:F)
		(theorem F cv_litSet () #"ir_isSet cmp_lit"
			'(!! eximi aux1 anr (gd1 tu80)))
		(theorem F cv_body ((a set) (hl #"ir_isSet cmp_lit")) #"sv_gc (cmp_prog a) cmp_body cz"
			(mm1-proof
				(sv-by
					(sv-op
						(sv-kop sv-c64
							(sv-op
								(sv-arg 0 (sv-kop '(sv_tyI ir_tyTrunc8) (sv-op (sv-arg 0 (sv-kop '(sv_tyI ir_tyZext8) (sv-op (sv-arg 0 (sv-arg 2 (sv-kop '(sv_tyI ir_tyLtU64) `(sv_gExit _ ,(sv-lk 0)))))))))))))))))
		(theorem F cv_valid ((a set) (hl #"ir_isSet cmp_lit")) #"ir_valid (cmp_prog a)"
			(mm1-proof (sv-by (sv-valid 'sv_seteq (sv-case '(cv_body hl))))))
		# The program term of the comparison example passes validation; no word structure is involved
		(theorem F pub cmp_valid ((a set)) #"ir_valid (cmp_prog a)"
			'(cv_valid cv_litSet))))
