# What a MOV to a register does, wherever it lies
(define-library (backend amd64-baseline proof domove)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof doescell) F) backend/amd64-baseline/proof/doescell:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/domove"))
		(import-unit F backend/amd64-baseline/proof/doescell:F)
		(define same '(La1i mEqId))

		(theorem F abl_movQuad () #"sx_isNat (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) /\ abl_quad (natv (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))))"
			`(iani ,(sxb-isnat 139) (ax_mp tru (orld (orld ,(sxb-natv 139))))))
		(theorem F abl_movOp ((R S A U class))
			#"cpu_quadOp R S (natv (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))) A U <-> cpu_quadOp R S cpu_x8B A U"
			`(ax_mp tru (Lsyl congr_cpu_quadOp (iand ,same (iand ,same (iand ,(sxb-natv 139) (iand ,same ,same)))))))
		(theorem F abl_movCan ((A U class) (r set) (bound s set))
			#"sx_isNat A /\ xSet U -> E. s cpu_quadOp r s (natv (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))) (natv A) U"
			(with-dummies (y f) `(!! opsUse j (Lsyl abl_natSet (Lsyl natvNat anl)) (!! opsUse u (Lsyl anr anl)
				(Lmpd (La1i (!! abp_movSet s xSetS xSetS xSetS)) (!! eximd s (exp (Lsyl (bi2i abl_movOp) (orld (orld (iand ,same
					(mpbid (Lsyl congr_x_movEffect (iand ,same (iand ,same (iand ,(at 3 1) ,(at 3 2))))) anr))))))))))))
		(theorem F abl_movDone ((R S A U class))
			#"cpu_quadOp R S (natv (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))) A U -> x_movEffect R S A U"
			'(Lsyl abl_movOf (bi1i abl_movOp)))
		(theorem F pub abl_doMov ((G wff) (N X V E L T A B J class) (r k set) (bound s set) (hr #"G -> abl_num A /\ abl_num B")
				(hx #"G /\ x_movEffect r s (natv A) (x_reg r (natv B)) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) A B J) r k"
			'(!! abl_doRR s s3 (iand (La1i abl_movQuad) hr) (Lsyl (!! abl_movCan s3) (iand (Lsyl anl (Lsyl anl hr)) (La1i abl_regSet)))
				(Lsyl hx (iand anl (Lsyl abl_movDone anr)))))
		(theorem F pub abl_doGet ((G wff) (N X V E L T A Y J U class) (r k set) (bound s set) (hr #"G -> abl_num A /\ abl_cellNo Y")
				(hy #"G -> xSet U /\ mem_raw_loadRel k (abp_cell (natv Y)) u8 U")
				(hx #"G /\ x_movEffect r s (natv A) U -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_rc (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) A Y J) r k"
			'(!! abl_doLoad s s3 (iand (La1i abl_movQuad) hr) hy (Lsyl (!! abl_movCan s3) (iand (Lsyl anl (Lsyl anl hr)) (Lsyl anl hy)))
				(Lsyl hx (iand anl (Lsyl abl_movDone anr)))))
))
