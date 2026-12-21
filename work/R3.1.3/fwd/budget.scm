# Copied from R3.4b/budget.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd budget)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 top deep) F) R3.1.3/top/deep:)
		(prefix (only (frontend wasm module layN) F) frontend/wasm/module/layN:)
		(prefix (only (model amd64 mem model) F) model/amd64/mem/model:)
		(only (frontend wasm module layN) fgl-n-exps fgl-n-p)
		(only (model yair irTyping) irt-app))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/budget"))
		(import-unit F R3.1.3/top/deep:F)
		(import-unit F frontend/wasm/module/layN:F)
		(import-unit F model/amd64/mem/model:F)
		# Control-row high water at the least validating depth
		(def F r34b_high ((M B class)) class #"pMul (ms (r34_depth M)) B")
		(def F r34b_cap ((M B K class)) wff #"paLT B (a64_pow2 K) /\ paLT (r34b_high M B) (a64_pow2 K)")
		(theorem F pub r34b_budgetWord ((M B D class)) #"fg_room M B D -> ws_w64 B"
			'fg_roomB64)
		# Word bounds for the *full* mathematical sum even when the call is denied
		(theorem F pub r34b_sumWord ((M B D U F class))
			#"fg_room M B D -> fg_fnOf M F -> pNat U -> ws_le U B -> ws_w64 (pAdd U (ws_cost F))"
			(let* ((nu 'anlr) (nb '(Lsyl fgl_nRoomB an3l)) (nc '(La1i fgl_nCostNat)))
				`(exp
					(exp
						(exp
							(iand (sylc pAddNat ,nu ,nc)
								(fgl_nLeLt (sylc pAddNat ,nu ,nc) (sylc pAddNat ,nb ,nc) (fgl_nLeAddR ,nu ,nb ,nc anr) (sylc fgl_nRoomFn an3l anllr))))))))
		# The modeled word addition computes that exact sum, not just a congruent residue
		(theorem F pub r34b_addExact ((M B D U F class) (a b x set))
			#"fg_room M B D -> fg_fnOf M F -> pNat U -> ws_le U B -> a = U -> b = ws_cost F -> (wAdd word_V c64 a b x <-> x = pAdd U (ws_cost F))"
			(let* ((p (lambda (i) (fgl-n-p i 6))))
				(fgl-n-exps 6
					(irt-app 'fer_add64 (p 5) (p 6) (irt-app 'fg_roomW64 (p 1) (p 3) (p 4))
						(list 'Lsyl 'anl (irt-app 'fg_roomCost (p 1) (p 2) (p 3) (p 4))) '(La1i mEqId)
						(irt-app 'r34b_sumWord (p 1) (p 2) (p 3) (p 4))))))
		# Result bit 1 denotes denial. YAIR's collected list stores the right operand first
		(theorem F pub r34b_deny ((B U F class) (f q b s w set) (bound x set))
			#"f = ir_fLtU64 -> q = ir_l3 s b w -> wNum word_V c64 B b -> wNum word_V c64 (pAdd U (ws_cost F)) s -> ir_opR word_V f q x -> (wNum word_V c1 c1 x <-> paLT B (pAdd U (ws_cost F)))"
			(let* ((p (lambda (i) (fgl-n-p i 5))))
				(fgl-n-exps 5
					`(bitrd ,(irt-app '(ir_ltuOne word_lawBool) (p 1) (p 2) (p 5))
						(bitrd (La1i word_Lt64)
							(bitrd
								(Lsyl bian1 (iand (Lsyl word_numBound64 ,(p 3)) (Lsyl word_numBound64 ,(p 4))))
								(bitrd (Lsyl word_ltCongL (Lsyl (sylbi word_Num64 anr) ,(p 3))) (Lsyl ordLtCongR (Lsyl (sylbi word_Num64 anr) ,(p 4))))))))))))
