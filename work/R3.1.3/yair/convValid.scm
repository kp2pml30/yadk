# Transpiled once from R3.1.3/yair/convValid.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 yair convValid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R2.3.2b yair sumValid) F) R3.1.3/stage/R2.3.2b/yair/sumValid:)
		(prefix (only (R3.1.3 yair convProg) F) R3.1.3/yair/convProg:)
		(only (R3.1.3 stage R2.3.2b yair sumValid) sv-arg sv-by sv-case sv-kop sv-lk sv-op sv-valid))
	(export F)
	(begin
		(define F (unit "R3.1.3/yair/convValid"))
		(import-unit F R3.1.3/stage/R2.3.2b/yair/sumValid:F)
		(import-unit F R3.1.3/yair/convProg:F)
		(theorem F vv_litSet () #"ir_isSet conv_lit"
			'(!! eximi aux1 anr (pMulNat (gd1 tu100) tu100000000)))
		(theorem F vv_kSet () #"ir_isSet u100000000"
			'(!! eximi aux1 anr tu100000000))
		(theorem F vv_body ((a set) (hl #"ir_isSet conv_lit") (hk #"ir_isSet u100000000"))
			#"sv_gc (conv_prog a) conv_body cz"
			(mm1-proof
				(sv-by
					(sv-op
						(sv-kop '(sv_tyI (ax_mp hl ir_tyConst64))
							(sv-op
								(sv-arg 0 (sv-kop '(sv_tyI ir_tyShr32) (sv-op (sv-arg 0 (sv-kop '(sv_tyI ir_tyTrunc8) (sv-op (sv-arg 0 (sv-kop '(sv_tyI ir_tyZext8) (sv-op (sv-arg 0 (sv-kop '(sv_tyI ir_tyShl32) (sv-op (sv-kop '(sv_tyI (ax_mp hk ir_tyConst64)) (sv-op (sv-arg 1 (sv-arg 0 (sv-kop '(sv_tyI ir_tyEq64) `(sv_gExit _ ,(sv-lk 0)))))))))))))))))))))))))
		(theorem F vv_valid ((a set) (hl #"ir_isSet conv_lit") (hk #"ir_isSet u100000000"))
			#"ir_valid (conv_prog a)"
			(mm1-proof (sv-by (sv-valid 'sv_seteq (sv-case '(vv_body hl hk))))))
		# The program term of the conversion example passes validation; no word structure is involved
		(theorem F pub conv_valid ((a set)) #"ir_valid (conv_prog a)"
			'(vv_valid vv_litSet vv_kSet))))
