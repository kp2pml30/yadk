# The induction over a body at an exit
(define-library (backend wasm proof quits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up pth named)
		(prefix (only (backend wasm proof exits) F) backend/wasm/proof/exits:)
		(prefix (only (backend wasm proof lets) F) backend/wasm/proof/lets:)
		(prefix (only (backend amd64-baseline proof exits) F) backend/amd64-baseline/proof/exits:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/quits"))
		(import-unit F backend/wasm/proof/exits:F)
		(import-unit F backend/wasm/proof/lets:F)
		(import-unit F backend/amd64-baseline/proof/exits:F)

		(define site (string-append "(a = bwd_run F k (bwd_code (bw_body (sx_bExit X))) mz l r /\\ (sx_isBTerm (sx_bExit X) /\\ "
			#"(sx_isList sxt_Bind d /\ (bw_fits (sx_bExit X) (list_len P) d = sx_True /\ bwd_widths d g)))) /\ ((bwd_mem k m /\ bwd_locals l g) /\ bwd_labels r)"))
		(theorem F bwd_exitGoes ((M P F X class) (a b l r d set) (bound m g w k set))
			(string-append #"((bwd_ofImage M P F /\ (" site #")) /\ b = yb_state m g (sxd_term (sx_bExit X))) /\ yb_at g (natv X) (yb_bv u40) w -> "
				"abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b")
			(lets ((image (pth 'anl 'anl 'anl)) (site (pth 'anl 'anl 'anr)) (typed (pth site 'anl 'anr 'anl)) (world (pth site 'anr))
					(good `(Lsyl bwd_goodOf (iand ,image ,world))))
				`(Lsyl abl_aheadHere (Lsyl bwd_okE (iand
					(Lsyl bwd_doesOk (iand (iand (iand (Lsyl bw_bodyTy ,typed) ,good) (La1i mEqId))
						(Lsyl bwd_exitDoes (iand (iand (iand (Lsyl bwd_imageSmall ,image) (Lsyl abj_exitTy ,typed)) (iand ,(pth 'anl 'anr) anr))
							(iand (iand ,(pth good 'anl 'anr) ,(pth world 'anl 'anr)) ,(pth world 'anr))))))
					,(pth site 'anl 'anl))))))
		(theorem F pub bwd_exit ((M P F X class)) "bwd_ofImage M P F -> bwd_bodyOk M P F (sx_bExit X)"
			(named `(!! bwd_bodyBy a b m g p (Lmpd (Lsyl (!! bwd_siteOf k l r d) ,(pth 'anl 'anr 'anr)) (!! opsElim k (!! opsElim l (!! opsElim r (!! opsElim d (exp
				(Lmpd (Lmpd ,(pth 'anl 'anr) (Lsyl (!! abj_exitWord p w) (iand (Lsyl abj_exitTy ,(pth 'anr 'anl 'anr 'anl)) ,(pth 'anl 'anl 'anr 'anl))))
					(!! opsElim w (exp (Lsyl (!! bwd_exitGoes m g w k) (iand (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anr)) ,(pth 'anl 'anl 'anl 'anr 'anl)) anr))))))))))))))
	))
