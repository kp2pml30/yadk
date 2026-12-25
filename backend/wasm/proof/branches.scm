# The induction over a body at a branch
(define-library (backend wasm proof branches)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example hi_program) hi-bits)
		(only (backend object proof tac) at up pth pS named same)
		(only (backend object proof eval) equation)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend wasm proof tac) set-of tag-ne)
		(prefix (only (backend wasm proof lets) F) backend/wasm/proof/lets:)
		(prefix (only (backend wasm proof forks) F) backend/wasm/proof/forks:)
		(prefix (only (backend wasm proof memops) F) backend/wasm/proof/memops:)
		(prefix (only (backend amd64-baseline proof branches) F) backend/amd64-baseline/proof/branches:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/branches"))
		(import-unit F backend/wasm/proof/lets:F)
		(import-unit F backend/wasm/proof/forks:F)
		(import-unit F backend/wasm/proof/memops:F)
		(import-unit F backend/amd64-baseline/proof/branches:F)
		(define (s . xs) (string-concatenate xs))
		(define Z '(xSetN pZeroNat))
		(define branch "(sx_bBranch X J K)")
		(generate F (λ (env mutation) (list
			(equation env '(bwd_bodyBranch (X J K) ((sx_sized (sx_bBranch X J K)) (ws_isSet (sx_bBranch X J K))) (bw_body (sx_bBranch X J K))) 'bw_low)
			(equation env '(bwd_fitsBranchIs (X J K N D) ((sx_sized (sx_bBranch X J K)) (ws_isSet (sx_bBranch X J K)) (ws_isSet N) (ws_isSet D)) (bw_fits (sx_bBranch X J K) N D)) 'ab_name))))

		(theorem F bwd_fitsBranch ((X J K N D class))
			(s "(sx_isBTerm " branch #" /\ (sx_isNat N /\ sx_isList sxt_Bind D)) /\ bw_fits " branch #" N D = sx_True -> bw_fits J N D = sx_True /\ bw_fits K N D = sx_True")
			`(Lsyl bwv_ifYes (Lsyl anr (Lsyl bwv_ifYes ,(tr (sym (mp* 'bwd_fitsBranchIs `(Lsyl sx_isBTermSized ,(pth 'anl 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anl))
				`(Lsyl sx_indSet ,(pth 'anl 'anr 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anr 'anr)))) 'anr)))))

		# -- The arm T, which the value V takes

		(define (site j)
			(s "(a = bwd_run F k (bwd_code (bw_body " j #")) mz l r /\ (sx_isBTerm " j #" /\ (sx_isList sxt_Bind d /\ (bw_fits " j #" (list_len P) d = sx_True /\ bwd_widths d g)))) /\ "
				#"((bwd_mem k m /\ bwd_locals l g) /\ bwd_labels r)"))
		(define ahead "abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b")
		(define there (s #"(bwd_ofImage M P F /\ (" (site branch) "))"))
		(define takes #"(sx_isBTerm T /\ bw_fits T (list_len P) d = sx_True)")
		(define value #"((yb_at g (natv X) (yb_bv u1) V /\ yb_bits u20 V) /\ ((V = mz -> bw_body T = bw_body K) /\ (~ V = mz -> bw_body T = bw_body J)))")
		(define arm (s "(" there #" /\ (" takes #" /\ " value "))"))
		(define inside "(seq_cons (w32_label (w32_sig mz mz) mz mz mz) r)")
		(define world (pth 'anl 'anr 'anr))
		(define labels (pth world 'anr))
		(define terms `(Lsyl abj_branchTy ,(pth 'anl 'anr 'anl 'anr 'anl)))
		(theorem F bwd_armLabels ((r set)) (s "bwd_labels r -> bwd_labels " inside) `(Lsyl bwd_labelsMore (iand (iand Lid bwd_labelsAre) (La1i ,(pS Z (pS Z Z) Z Z Z)))))
		(theorem F bwd_armWorld ((M P F X J K T V class) (a k l r d m g set)) (s arm #" -> bwd_ofImage M P F /\ ((bwd_mem k m /\ bwd_locals l g) /\ bwd_labels " inside ")")
			`(iand ,(pth 'anl 'anl) (iand ,(pth world 'anl) (Lsyl bwd_armLabels ,labels))))
		(theorem F bwd_armDoes ((M P F X J K T V Q class) (a k l r d m g set) (hv "xSet V"))
			(s arm #" /\ bwd_does M F Q k (bw_body T) mz l " inside " -> bwd_does M F Q k (bw_low X (sx_wFork (bw_body J) (bw_body K))) mz l r")
			(let ((arm-code (λ path `(Lsyl bw_bodyTy (Lsyl ,(apply pth (cons terms path)) anl)))) (value (pth 'anl 'anr 'anr)))
				`(Lsyl bwd_lowIs (iand
					(iand (Lsyl ,(pth terms 'anl) anl) (Lsyl bwd_localAt (iand
						(iand (Lsyl ,(pth world 'anl 'anr) anl) (La1i (iani sxd_natvSet (iani ,(pS Z (set-of 'u1)) hv)))) ,(pth value 'anl 'anl))))
					(iand ,(pth value 'anl 'anr) (Lsyl bwd_doesFork (iand
						(iand (iand ,(arm-code 'anr 'anl) ,(arm-code 'anr 'anr)) ,(pth value 'anl 'anr)) (iand ,(pth value 'anr) anr))))))))
		(theorem F bwd_armRuns ((M P F X J K T V Q class) (a k l r d m g set) (hv "xSet V"))
			(s arm " -> bwd_ok M F Q (bwd_run F k (bwd_code (bw_body T)) mz l " inside ") -> bwd_ok M F Q (bwd_run F k (bwd_code (bw_body " branch ")) mz l r)")
			(let ((typed (pth 'anl 'anr 'anl 'anr 'anl)))
				`(exp (Lsyl bwd_doesOk (iand
					(iand (iand (Lsyl (sylc bw_lowTy ,(pth terms 'anl) (sylc sx_isWCode_wFork (Lsyl bw_bodyTy ,(pth terms 'anr 'anl)) (Lsyl bw_bodyTy ,(pth terms 'anr 'anr)))) anl)
						(Lsyl (Lsyl bwd_goodOf (iand ,(pth 'anl 'anl) ,world)) anl)) (Lsyl (sylc bwd_bodyBranch (Lsyl sx_isBTermSized ,typed) (Lsyl sx_indSet ,typed)) anl))
					(Lsyl (bwd_armDoes hv) (iand anl (Lsyl bwd_doesI anr))))))))
		(theorem F bwd_armGoes ((M P F X J K T V class) (a b c k l r d m g set) (bound d2 q set) (hv "xSet V"))
			(s "(" arm #" /\ bwd_bodyOk M P F T) /\ (pr b (pr mz c) e. bwd_bottom P /\ c = yb_state m g (sxd_term T)) -> " ahead)
			(lets ((arm (pth 'anl 'anl)) (world (pth arm 'bwd_armWorld 'anr)) (typed (pth arm 'anr 'anl)) (site (pth arm 'anl 'anr)))
				`(Lsyl (!! bwd_onward d2 q) (iand
					(iand (iand ,(pth site 'anl 'anl) (Lsyl bwd_goodSet (iand (Lsyl bw_bodyTy ,(pth typed 'anl)) (Lsyl bwd_goodOf (Lsyl bwd_armWorld ,arm))))) ,(pth 'anr 'anl))
					(iand
						(Lsyl (!! bwd_bodyAt d2) (iand ,(pth 'anl 'anr) (iand (iand ,(pth 'anr 'anr) (La1i (iani xSetS xSetS))) (Lsyl bwd_atBodyI (iand
							(iand ,same (iand ,(pth typed 'anl) (iand ,(pth site 'anl 'anr 'anr 'anl) (iand ,(pth typed 'anr) ,(pth site 'anl 'anr 'anr 'anr 'anr)))))
							(iand ,(pth world 'anl) (iand ,(pth world 'anr) (Lsyl ws_seqSet (Lsyl bwd_labelsAre ,(pth world 'anr))))))))))
						(!! iald q (Lsyl (bwd_armRuns hv) ,arm)))))))

		# -- The branch

		(theorem F pub bwd_branch ((M P F X J K class)) (s "bwd_ofImage M P F -> bwd_bodyOk M P F J -> bwd_bodyOk M P F K -> bwd_bodyOk M P F " branch)
			(lets ((site 'anr) (typed (pth site 'anl 'anr 'anl)) (all (up 3))
					(tests `(Lsyl bwd_fitsBranch (iand (iand ,typed (iand (Lsyl ,(pth 'bwd_imageLen 'anr 'anl) ,(pth all 'anl 'anl)) ,(pth site 'anl 'anr 'anr 'anl))) ,(pth site 'anl 'anr 'anr 'anr 'anl))))
					# in a context with the step to c and the value of the name
					(go (λ (side ok set bits which) `(Lsyl (!! bwd_armGoes d2 q ,set) (iand
						(iand (iand (Lsyl (iand ,(pth all 'anl 'anl) ,site) ,(up 2)) (iand
								(Lsyl (iand (Lsyl ,(pth 'abj_branchTy 'anr side) ,typed) (Lsyl ,side ,tests)) ,(up 2))
								(iand (iand ,(pth 'anr 'anl) (La1i ,bits)) (La1i ,which))))
							(Lsyl ,(apply pth (cons all ok)) ,(up 2)))
						(iand ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anr)))))))
				(named `(exp (exp (!! bwd_bodyBy a b m g p (Lmpd (Lsyl (!! bwd_siteOf k l r d) ,(pth 'anl 'anr 'anr))
					(!! opsElim k (!! opsElim l (!! opsElim r (!! opsElim d (exp
						(Lmpd (Lmpd ,(pth 'anl 'anr) (Lsyl (!! abj_branchStep p c e n i j) (iand ,typed ,(pth 'anl 'anl 'anr 'anl))))
							(!! opsElim c (exp (Lmpd ,(pth 'anr 'anr) (eord
								(exp ,(go 'anl '(anl anr) (set-of 'u1) (hi-bits 1) `(iani (absurd ,(tag-ne 'u1 'mz)) (ax_mp mEqId ax_1))))
								(exp ,(go 'anr '(anr) Z 'bwd_zero32 '(iani (ax_mp mEqId ax_1) (ax_mp mEqId absurdr)))))))))))))))))))))
	))
