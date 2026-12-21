# Transpiled once from R2.3.4/yair/anyValid.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any anyValid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any sumValid) F) model/yair/any/sumValid:)
		(prefix (only (model yair any anyProg) F) model/yair/any/anyProg:)
		(only (model yair any sumValid) sv-addr sv-arg sv-by sv-c64 sv-case sv-cong3 sv-eff sv-jmp sv-keff sv-kjmp sv-kop sv-lk sv-op sv-valid))
	(export F)
	(begin
		(define F (unit "model/yair/any/anyValid"))
		(import-unit F model/yair/any/sumValid:F)
		(import-unit F model/yair/any/anyProg:F)
		(theorem F av_opqCode ((S class) (h #"ir_isSet S")) #"ir_opq (ir_tCode S)"
			(with-dummies (aux1 aux2 aux3) '(orl @ orl @ eximi (Lsyl (ir_pairEq mEqId) ir_eqcom) h)))
		(theorem F av_main ((th a0 a1 a2 set))
			#"sv_gc (any_prog th a0 a1 a2) (any_mainBody th a1 a2) any_sigMain"
			(mm1-proof
				(sv-by
					(sv-op
						(sv-kop '(sv_tyI (ax_mp _ ir_tyTable))
							(sv-op
								(sv-kop (sv-addr sv-cong3 '(Lsyl orl orr)) (sv-op (sv-arg 0 (sv-kop '(sv_tyI3 (ax_mp _ ir_tyToAny) (orl (av_opqCode _))) (sv-op (sv-kop sv-c64 (sv-eff (sv-arg 3 (sv-arg 0 (sv-arg 1 (sv-keff '(sv_etyI (ax_mp _ ir_tySet)) (sv-op (sv-kop (sv-addr sv-cong3 'orr) (sv-op (sv-arg 0 (sv-kop '(sv_tyI3 (ax_mp _ ir_tyToAny) (orl (av_opqCode _))) (sv-op (sv-kop sv-c64 (sv-eff (sv-arg 6 (sv-arg 0 (sv-arg 1 (sv-keff '(sv_etyI (ax_mp _ ir_tySet)) (sv-op (sv-arg 6 (sv-arg 7 (sv-kop '(sv_tyI (ax_mp _ ir_tyGet)) (sv-op (sv-arg 0 (sv-kop '(sv_tyI3 (ax_mp _ ir_tyIs) (av_opqCode _)) `(sv_gBr _ _ _ ,(sv-lk 0) ,(sv-op (sv-arg 1 (sv-kop '(sv_tyI3 (ax_mp _ ir_tyCast) (av_opqCode _)) (sv-jmp (sv-arg 1 (sv-kjmp 0)))))) (sv_gExit _ ,(sv-lk 0)))))))))))))))))))))))))))))))))))))))
		(theorem F av_exit1 ((P class)) #"sv_gc P any_exitBody any_sig1"
			(mm1-proof (sv-by `(sv_gExit _ ,(sv-lk 0)))))
		(theorem F av_exit2 ((P class)) #"sv_gc P any_exitBody any_sig2"
			(mm1-proof (sv-by `(sv_gExit _ ,(sv-lk 0)))))
		# The `any` example passes validation; no word structure is involved
		(theorem F pub any_valid ((th a0 a1 a2 set)) #"ir_valid (any_prog th a0 a1 a2)"
			(mm1-proof
				(sv-by
					(sv-valid sv-cong3
						`(eord (eord ,(sv-case 'av_main) ,(sv-case 'av_exit1)) ,(sv-case 'av_exit2))))))))
