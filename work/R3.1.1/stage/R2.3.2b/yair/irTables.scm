# Transpiled once from R3.1.1/stage/R2.3.2b/yair/irTables.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.3.2b yair irTables)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.3.2b yair irTsem) F) R3.2.2/stage/R2.3.2b/yair/irTsem:)
		(prefix (only (R3.2.2 stage R2.3.2b yair sumProg) F) R3.2.2/stage/R2.3.2b/yair/sumProg:)
		(prefix (only (R3.2.2 stage R2.3.2b yair sumValid) F) R3.2.2/stage/R2.3.2b/yair/sumValid:)
		(only (R3.2.2 stage R2.3.2b yair sumValid) sv-addr sv-arg sv-by sv-case sv-cong3 sv-eff sv-jmp sv-keff sv-kjmp sv-kop sv-op sv-valid))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.3.2b/yair/irTables"))
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irTsem:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/sumProg:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/sumValid:F)
		(theorem F tv_call ((acall aset aret set))
			#"sv_gc (table_prog acall aset aret) table_callBody table_callSig"
			(mm1-proof
				(sv-by
					(sv-op
						(sv-arg 0
							(sv-arg 1 (sv-kop '(sv_tyI (ax_mp _ ir_tyGet)) (sv-jmp (sv-arg 3 (sv-kjmp 0))))))))))
		(theorem F tv_set ((acall aset aret set))
			#"sv_gc (table_prog acall aset aret) (table_setBody aret) table_setSig"
			(mm1-proof
				(sv-by
					(sv-op
						(sv-kop (sv-addr sv-cong3 'orr)
							(sv-eff
								(sv-arg 1 (sv-arg 2 (sv-arg 0 (sv-keff '(sv_etyI (ax_mp _ ir_tySet)) (sv-op (sv-arg 1 (sv-arg 2 (sv-kop '(sv_tyI (ax_mp _ ir_tyGet)) (sv-jmp (sv-arg 3 (sv-kjmp 0)))))))))))))))))
		# Calls through a table of code values, after a table write of `addr ret`, pass validation
		(theorem F pub table_valid ((acall aset aret set)) #"ir_valid (table_prog acall aset aret)"
			(mm1-proof
				(sv-by
					(sv-valid sv-cong3
						`(eord (eord ,(sv-case 'tv_call) ,(sv-case 'tv_set)) ,(sv-case 'sv_sumRet))))))))
