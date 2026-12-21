# Transpiled once from R2.3.4/yair/cmpValid.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any cmpValid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any sumValid) F) model/yair/any/sumValid:)
		(prefix (only (model yair any cmpProg) F) model/yair/any/cmpProg:)
		(only (model yair any sumValid) sv-arg sv-by sv-c64 sv-case sv-kop sv-lk sv-op sv-valid))
	(export F)
	(begin
		(define F (unit "model/yair/any/cmpValid"))
		(import-unit F model/yair/any/sumValid:F)
		(import-unit F model/yair/any/cmpProg:F)
		(theorem F cv_litSet () #"ir_isSet cmp_lit"
			'(!! eximi aux1 anr (gd1 tu80)))
		(theorem F cv_body ((a set) (hl #"ir_isSet cmp_lit")) #"sv_gc (cmp_prog a) cmp_body cz"
			(mm1-proof
				(sv-by
					(sv-op
						(sv-kop sv-c64
							(sv-op
								(sv-arg 0 (sv-kop '(sv_tyI ir_tyTrunc8) (sv-op (sv-arg 0 (sv-kop '(sv_tyI ir_tyZext8) (sv-op (sv-arg 0 (sv-arg 2 (sv-kop '(sv_tyI ir_tyLtu64) `(sv_gExit _ ,(sv-lk 0)))))))))))))))))
		(theorem F cv_valid ((a set) (hl #"ir_isSet cmp_lit")) #"ir_valid (cmp_prog a)"
			(mm1-proof (sv-by (sv-valid 'sv_seteq (sv-case '(cv_body hl))))))
		# The program term of the comparison example passes validation; no word structure is involved
		(theorem F pub cmp_valid ((a set)) #"ir_valid (cmp_prog a)"
			'(cv_valid cv_litSet))))
