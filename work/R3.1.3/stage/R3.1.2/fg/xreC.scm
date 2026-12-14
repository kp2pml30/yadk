# Transpiled once from R3.1.3/stage/R3.1.2/fg/xreC.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg xreC)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg xreB) F) R3.1.3/stage/R3.1.2/fg/xreB:)
		(rename (only (R3.1.2 fg rules) xre-cw) (xre-cw ws-cw))
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xlt)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app irt-expn irt-pj)
		(only (R3.1.3 stage R3.1.2 fe xsim) fes-dblR))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/xreC"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/xreB:F)
		# 64-bit room for budgets 8 and 7 (label depth 1, one function of cost 4)
		(theorem F fgx_lt16 () #"paLT (Tb0 ws_n8) word_mod64"
			(fresh
				(fes-dblR 59 '(gd0 ws_n8Nat) 'tu20
					(list 'fes_dbl2 'ws_n8Nat 'tu10
						(list 'mpbi '(fes_ltCongL ws_n4n4)
							(list 'fes_dbl2 'ws_n4Nat 'tu8 (list 'ordTrans 'ws_n4Nat (ws-xlt 4 7) 'fes_lt7u8)))))))
		(theorem F fgx_lt14 () #"paLT (Tb0 ws_n7) word_mod64"
			(fresh
				(list 'ordTrans '(gd0 ws_n7Nat) (list 'fes_dbl2 'ws_n7Nat 'ws_n8Nat (ws-xlt 7 8)) 'fgx_lt16)))
		(theorem F fgx_roomB ((B class) (hB #"pNat B") (h4 #"paLT ws_n4 B") (hT #"paLT (Tb0 B) word_mod64"))
			#"fg_room ws_xMod B (ms mz)"
			'(iani (iani (iani hB (pSuccNat pZeroNat)) (mpbir (fes_ltCongL (Tb0mul21 hB)) hT)) @ !! ax_gen i @
				!! ax_gen f @ mpbird
				(Lsyl fes_ltCongL (Taddeq2d (mEqTrd (Lsyl ws_costEq (Lsyl fgx_fOne Lid)) (La1i ws_xCost)))) @
				La1i @ ordTrans (pAddNat hB ws_n4Nat)
				(ax_mp tru (fgl_ltAdd (La1i hB) (La1i ws_n4Nat) (La1i h4))) hT))
		(theorem F fgx_room8 () #"fg_room ws_xMod ws_n8 (ms mz)"
			(fresh (list 'fgx_roomB 'ws_n8Nat (ws-xlt 4 8) 'fgx_lt16)))
		(theorem F fgx_room7 () #"fg_room ws_xMod ws_n7 (ms mz)"
			(fresh (list 'fgx_roomB 'ws_n7Nat (ws-xlt 4 7) 'fgx_lt14)))
		# The argument `1` is an i32
		(theorem F fgx_stkA ((A A2 K class)) #"A = A2 -> (fg_stk A K <-> fg_stk A2 K)"
			(mm1-proof (tac-bind (ws-cw '(fg_stk A K) 'A) (lambda (%v1) (fresh %v1)))))
		(theorem F fgx_stk () #"fg_stk (ws_params (fe_fn ws_xMod mz)) ws_xArgs"
			'(mpbir (fgx_stkA (mEqTr (ws_fstEq ws_xModF) ws_getParams))
				(ax_mp fg_stkEmpty
					(ax_mp (ax_mp (iani mEqId (iani (pSuccNat pZeroNat) wasm_oneLt32)) orl) fg_stkCons))))
		# WASM determinism: two runs from one state that end in terminal states end in the same one
		(theorem F fgx_iterK ((M B K K2 S T class)) #"K = K2 -> (ws_iter M B K S T <-> ws_iter M B K2 S T)"
			(mm1-proof (tac-bind (ws-cw '(ws_iter M B K S T) 'K) (lambda (%v2) (fresh %v2)))))
		(theorem F fgx_iterT ((M B K S T T2 class)) #"T = T2 -> (ws_iter M B K S T <-> ws_iter M B K S T2)"
			(mm1-proof (tac-bind (ws-cw '(ws_iter M B K S T) 'T) (lambda (%v3) (fresh %v3)))))
		(theorem F fgx_nextFix ((M B X class)) #"~ ws_live X -> ws_next M B X = X"
			'ws_ifF)
		(theorem F fgx_iterKeep ((M B N K S X class))
			#"ws_iter M B N S X -> ~ ws_live X -> ws_isSet X -> pNat N -> pNat K -> ws_iter M B (pAdd N K) S X"
			(mm1-proof
				(let* ((g (lambda (i) (list 'Lsyl (irt-pj 4 i) 'anll))))
					(fresh
						(irt-expn 4
							(list 'interpIndD '(Lsyl fgx_iterK Taddeq2) '(Lsyl fgx_iterK Taddeq2)
								'(Lsyl fgx_iterK Taddeq2) '(Lsyl fgx_iterK Taddeq2)
								(list 'mpbird (list 'Lsyl 'fgx_iterK (list 'Dadd02 (irt-pj 4 4))) (irt-pj 4 1))
								(list 'exp (list 'mpbird (list 'bitrd (list 'Lsyl 'fgx_iterK (list 'DaddS2 (g 4) '(Lsyl anr anl))) (list 'Lsyl 'fgx_iterT (list 'opsSym (list 'Lsyl 'fgx_nextFix (g 2))))) (list 'sylc 'ws_iterSucc 'anr (list 'sylc 'fgl_fSetEq (list 'opsSym (list 'Lsyl 'fgx_nextFix (g 2))) (g 3)))))))))))
		(theorem F fgx_stepsSet ((M B K S T class)) #"ws_steps M B K S T -> ws_isSet T"
			(fresh (list 'eex (list 'eex (list 'eex (list 'Lsyl 'iex (irt-pj 5 2)))))))
		(theorem F fgx_det ((M B K N S X Y class))
			#"ws_steps M B K S X -> ~ ws_live X -> ws_steps M B N S Y -> ~ ws_live Y -> X = Y"
			(mm1-proof
				(let* ((h (lambda (i) (irt-pj 4 i))))
					(let*
						((iX (list 'Lsyl 'ws_stepsIter (h 1))) (iY (list 'Lsyl 'ws_stepsIter (h 3)))
							(pK (list 'Lsyl 'ws_stepsNat (h 1))) (pN (list 'Lsyl 'ws_stepsNat (h 3))))
						(let* ((up (lambda (p) (list 'Lsyl p 'anll))))
							(fresh
								(irt-expn 4 (list 'Lmpd (list 'sylc 'word_compare pK pN) (list 'eord (list 'exp (list '!! 'opsUse 'k 'anr (list 'sylc 'ws_iterUnique (up iX) (list 'mpbid (list 'Lsyl 'fgx_iterK '(Lsyl anr anr)) (irt-app 'fgx_iterKeep (up iY) (up (h 4)) (up (list 'Lsyl 'fgx_stepsSet (h 3))) (up pN) '(Lsyl indNatCv (Lsyl anl anr))))))) (list 'exp (list '!! 'opsUse 'k (list 'word_ltLe (list 'anwl pK) 'anr) (list 'sylc 'ws_iterUnique (list 'mpbid (list 'Lsyl 'fgx_iterK '(Lsyl anr anr)) (irt-app 'fgx_iterKeep (up iX) (up (h 2)) (up (list 'Lsyl 'fgx_stepsSet (h 1))) (up pK) '(Lsyl indNatCv (Lsyl anl anr)))) (up iY)))))))))))))))
