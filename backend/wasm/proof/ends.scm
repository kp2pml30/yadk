# The steps from an exit
(define-library (backend wasm proof ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (backend object proof tac) up at pth pS ne named)
		(backend wasm proof tac)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:)
		(prefix (only (backend wasm proof entries) F) backend/wasm/proof/entries:)
		(prefix (only (backend wasm proof related) F) backend/wasm/proof/related:)
		(prefix (only (backend wasm proof replies) F) backend/wasm/proof/replies:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/ends"))
		(import-unit F backend/wasm/proof/entries:F)
		(import-unit F backend/wasm/proof/related:F)
		(import-unit F backend/wasm/proof/replies:F)
		(import-unit F logic/nat/peano/ops/summand:F)
		(define N2 (set-of 'u2))
		(define N4 (set-of 'u4))

		# -- A status below 126 is a number

		(define few "(Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))")
		(theorem F bwd_predNat ((w set) (bound a y set)) "pNat (ms w) -> pNat w"
			(named `(!! opsUse a (La1i ,V) (!! opsUseSucc y (!! opsNatI a
				(Lmpd (sylc natSet ,(pth 'anl 'anl) (mEqTrd (Lsyl mSuccBridge anr) (mSuccEqd anlr))) (Lsyl finitePred anr)) anlr)))))
		(theorem F bwd_fewNat ((w set) (bound a y set)) (string-append "paLT w " few " -> pNat w")
			(named (alone (ex '(d1) `(Lsyl (!! bwd_predNat a y)
				(Lmpd (mpbird (Lsyl bNatCong ,rest) (La1i ,(lia-nat 126))) (Lmpd (Lsyl indNatCv ,first)
					(Lsyl pAddNatL (mpbird (Lsyl (noteqd Teqeq1) ,rest) (La1i ,(ne 126 0)))))))))))

		# -- The step that a state of the module has, and a silent one to a related state

		(theorem F bwd_notStuck ((M F E T class) (a set) (Q wff) (bound t p set) (he "xSet E"))
			#"ws_isSet T /\ w32_step (bwd_module M F) wp1_host a E T -> run_ub (bwd_steps M F) a -> Q"
			`(exp (sylc absurd (Lsyl anr anr) (!! opsUse t ,(pth 'anl 'anl) (!! xPut p (xSetP he ,V) (sylc xElL (Lsyl xEq2 (opsSym anr))
				(Lsyl (Lsyl (bwd_stepsI he) (mpbird (Lsyl congr_w32_step ,(eqs same same same same 'anr)) ,(pth 'anl 'anl 'anr))) anl)))))))
		(theorem F bwd_goalSet ((M S T class)) "bwd_only M S T -> ws_isSet T" (named (pth 'anl 'anl)))
		(theorem F bwd_silentOk((M P F T class) (a b set) (bound c e set)) #"bwd_only (bwd_module M F) a T /\ pr T b e. bwd_rel P F -> bwd_stepOk M P F a b"
			(let ((is `(Lmpd (Lsyl bwd_stepsE anr) (Lsyl (Lsyl (!! eal c) (!! eal e)) ,(pth 'anl 'anl 'anr)))))
				(named `(iand (Lsyl (bwd_notStuck ,Z) ,(pth 'anl 'anl))
					(!! iald e (!! iald c (exp (orld (orld (iand (Lsyl anl ,is) (mpbird (Lsyl bwd_inPair (iand (Lsyl anr ,is) ,same)) ,(pth 'anl 'anr))))))))))))

		# -- The function that calls itself

		(define start-fn "(sx_wFunc sx_Z (bw_const sx_Z (sx_wThen (sx_wTail (sx_B1 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd)))")
		(define hang-fn "(sx_wFunc sx_Z (sx_wThen (sx_wTail (sx_B0 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd))")
		(define hang-code "(seq_cons (w32_returnCall u4) mz)")
		(theorem F bwd_notBelow ((A B class)) #"pNat A /\ B = mz -> ~ paLT A B" '(mpbird (Lsyl (noteqd ordLtCongR) anr) (Lsyl ordZeroLeast anl)))
		(theorem F bwd_hangArgs () (string-append "natv (sx_arg1 " hang-fn ") = mz") '(mEqTr (ax_mp sx_arg1Node natvEq) natv_Z))
		(theorem F bwd_hangHas ((M P F class)) (string-append "bwd_ofImage M P F -> w32_hasAt (bwd_funcs F) (ms mz) (bwd_func " hang-fn ")")
			(lets ((p (pth 'bwd_imageTyped 'anr 'anl)) (f (pth 'bwd_imageTyped 'anr 'anr)) (blocks `(Lsyl w32ex_vecOf (Lsyl bwd_funcsVec (Lsyl bw_blocksTy ,p))))
					(hang-set '(La1i (ax_mp bwd_hangTy bwd_funcSet))))
				`(mpbird (Lsyl congr_w32_hasAt ,(eqs `(mEqTrd (Lsyl bwd_funcsX ,f) (Lsyl bwd_compileFuncs ,p)) same same))
					(Lsyl bwv_hasNext (iand (iand (La1i (ax_mp bwd_startTy bwd_funcSet)) (Lsyl bwv_consVec (iand ,hang-set ,blocks))) (Lsyl bwv_hasHead (iand ,hang-set ,blocks)))))))
		(theorem F bwd_noArgs () #"w32_typed mz (seq_rep u40 (w32_len mz)) /\ w32_len mz = mz"
			'(iani (mpbir (ax_mp (iani mEqId (mEqTr (ax_mp ws_lenEmpty bwv_repN) bwv_repNil)) congr_w32_typed) bwd_noneTyped) ws_lenEmpty))
		(theorem F bwd_entersSet ((M I V C D class)) "bwd_enters M I V C D -> ws_isSet D" (named (alone (ex '(p1 j1 z1 a1) (pth 'anr 'anr 'anr)))))
		(theorem F bwd_hangNumber () "pAdd wb_3 (ms mz) = u4" (proof (by lia)))
		(theorem F bwd_entersD ((M I V C D E class)) "D = E -> (bwd_enters M I V C D <-> bwd_enters M I V C E)" (proof (by congr)))
		(theorem F bwd_hangEnters ((M P F class) (bound d set)) (string-append "bwd_ofImage M P F -> E. d bwd_enters (bwd_module M F) u4 mz " hang-code " d")
			(lets ((small 'bwd_imageSmall)
					(enters `(mpbid (La1i (ax_mp (iani bwd_hangNumber (mEqTr (ax_mp sx_arg2Node sxb_trEq) bwd_hangCode)) bwd_entersC))
						(Lsyl bwd_fnEnters (iand (iand (iand (iand ,small (La1i (pSuccNat pZeroNat))) (La1i bwd_hangTy))
								(iand (Lsyl bwd_notBelow (iand (Lsyl natvNat (Lsyl ,(pth 'anl 'anl) ,small)) (La1i bwd_hangArgs))) bwd_hangHas))
							(La1i (iani (ax_mp bwd_noArgs anl) (mEqTr (ax_mp bwd_noArgs anr) (Teqcom bwd_hangArgs)))))))))
				`(!! bwd_putD d (Lsyl bwd_entersSet ,enters) (mpbird (Lsyl bwd_entersD anr) (Lsyl ,enters anl)))))
		(theorem F bwd_smallTable ((M F class)) "bwv_small M F -> ws_isSet (bwd_table F)"
			`(Lsyl ws_seqSet (Lsyl bwd_tableSeq (Lsyl seq_nat (Lsyl bwd_funcsVec ,(pth 'anl 'anr))))))
		(define hangs (λ (l r) (string-append "(bwd_run F k " hang-code " mz " l " " r ")")))
		(theorem F bwd_hangOn ((M F class) (a k l r set)) (string-append #"bwv_small M F /\ a = " (hangs "l" "r")
				" -> bwd_on a (w32_returnCall u4) mz (w32_store k (bwd_table F) mz) mz l r w32_afterRequest")
			`(iand anr (iand
				(iand (iand (La1i ,(pS N4 N2 N4)) (La1i bwd_vecNil)) (iand (Lsyl bwd_storeSet (iand (La1i ,V) (iand (Lsyl bwd_smallTable anl) (La1i ,Z)))) (La1i ,Z)))
				(iand (iand (La1i ,V) (La1i ,V)) (La1i ,(pS N2 Z))))))
		(define after (hangs "d" "(bytes_one (w32_funcLabel mz))"))
		(theorem F bwd_afterC ((F class) (k d l r set)) (string-append #"l = d /\ r = bytes_one (w32_funcLabel mz) -> " (hangs "l" "r") " = " after) (proof (by congr)))
		(theorem F bwd_labelsD ((Q R class)) "Q = R -> (bwd_labels Q <-> bwd_labels R)" (proof (by congr)))
		(define bottom #"(b = yb_state m g (linux_amd64_exit c) /\ yb_at g c (yb_bv u40) w)")
		(theorem F bwd_hangsOn ((P F class) (a b set) (bound m g c w k i l r n d set))
			(string-append bottom #" /\ a = " after " -> pr a b e. bwd_rel P F")
			`(Lsyl (bi1i ahhToAt) (Lsyl bwd_toExit (Lsyl (!! bwd_exitAt m g c w k i r l n) (iand anl (orrd
				(!! xPut l ,V (!! xPut r (ax_mp tru (La1i bwd_labelsSet)) (!! xPut n ,Z (iand
					(mpbird (Lsyl bwd_labelsD ,(at 3 2)) (La1i bwd_oneLabel))
					(mEqTrd ,(pth (up 3) 'anr) (opsSym (Lsyl bwd_afterC (iand ,(at 3 1) ,(at 3 2)))))))))))))))
		(theorem F bwd_fromHang ((M P F class) (a b l r set) (bound m g c w k i n j v e d t set))
			(string-append #"(bwd_ofImage M P F /\ " bottom #") /\ (bwd_labels r /\ a = " (hangs "l" "r") ") -> bwd_stepOk M P F a b")
			(let ((only `(Lsyl bwd_onlyTail (iand (Lsyl bwd_hangOn (iand (Lsyl bwd_imageSmall (Lsyl ,(pth 'anl 'anl) anl)) (Lsyl ,(pth 'anr 'anr) anl)))
						(iand anr (Lsyl ,(pth 'anr 'anl) anl))))))
				`(Lmpd (Lsyl (!! bwd_hangEnters d) ,(pth 'anl 'anl)) (!! opsElim d (exp (Lsyl (!! bwd_silentOk t e) (iand ,only
					(!! opsUse t (Lsyl bwd_goalSet ,only) (mpbid (Lsyl bwd_inPair (iand anr ,same)) (Lsyl (!! bwd_hangsOn m g c w k i j v n d) (iand (Lsyl ,(pth 'anl 'anr) ,(up 2)) anr)))))))))))

		# -- The call of proc_exit

		(define exited "(w32_pending (w32_importId u2 wp1_module wp1_exit) (w32_sig (bytes_one u20) mz) (bytes_one (w32_val u20 w)) mz (w32_store k D mz) r)")
		(theorem F bwd_tableC ((D X class) (w k r set)) (string-append "D = X -> " exited " = w32_pending (w32_importId u2 wp1_module wp1_exit) (w32_sig (bytes_one u20) mz) (bytes_one (w32_val u20 w)) mz (w32_store k X mz) r") (proof (by congr)))
		(theorem F bwd_stepBy ((S B C E L D X class)) #"B = C /\ (E = L /\ D = X) -> (pr B (pr E D) e. S <-> pr C (pr L X) e. S)" (proof (by congr)))
		(theorem F bwd_endsAt ((M P F class) (c d set)) #"c = mz -> abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) c d" '(Lsyl abl_aheadHere (Lsyl abl_sureNow bwd_toEnded)))
		(theorem F bwd_fromCalled ((M P F class) (a b r set) (bound m g c w k d e t v z set))
			(string-append #"(bwd_ofImage M P F /\ (" bottom #" /\ bytes_seq k (w32_len k))) /\ (paLT w " few #" /\ a = w32_pending (w32_importId u2 wp1_module wp1_exit) (w32_sig (bytes_one u20) mz) (bytes_one (w32_val u20 w)) mz (w32_store k (bwd_table F) mz) r) -> bwd_stepOk M P F a b")
			(lets ((state `(mEqTrd (Lsyl ,(pth 'anr 'anr) anl) (Lsyl bwd_tableC (opsSym anr)))) (low (pth 'anr 'anl)) (atb (pth 'anl 'anr 'anl))
					(is `(sylc bwd_exitSteps (Lsyl (iand ,state (Lsyl ,low anl)) anl) (Lsyl bwd_stepsE anr))))
				`(!! opsUse d (Lsyl bwd_smallTable (Lsyl bwd_imageSmall ,(pth 'anl 'anl))) (iand
					(Lsyl (!! bwd_notStuck v z ,(pS (w32ex-nset 60) V)) (iand (La1i ,Z)
						(Lsyl bwd_exitStep (iand ,state (Lsyl (iand ,(pth 'anl 'anr 'anr) (Lsyl bwd_fewBits (iand (Lsyl (!! bwd_fewNat v z) ,low) ,low))) anl)))))
					(!! iald e (!! iald t (exp (orld (orrd (!! xPut z ,Z (iand
						(mpbird (Lsyl bwd_stepBy (iand (Lsyl ,(pth atb 'anl) ,(up 3)) (iand (Lsyl (Lsyl anl ,is) anl) anr)))
							(Lsyl (!! abp_ybExit m g c w) (Lsyl ,(pth atb 'anr) ,(up 3))))
						(Lsyl bwd_endsAt (Lsyl (Lsyl anr ,is) anl)))))))))))))

		(theorem F pub bwd_fromExit ((M P F class) (a b set)) "bwd_ofImage M P F -> bwd_atExit F a b -> bwd_stepOk M P F a b"
			(named `(exp ,(ex '(m1 g1 c1 w1 k1) `(Lsyl
				,(alts
					`(Lsyl ,(ex '(i1 r1) `(Lsyl bwd_fromCalled (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr) anr))))
						(iand (iand (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl 'anl))) ,(pth 'anr 'anl 'anr)) ,rest))
					(ex '(l1 r1 n1) 'bwd_fromHang))
				(iand (iand anl ,first) ,rest))))))
	))
