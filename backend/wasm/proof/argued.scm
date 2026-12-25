# The operands that the code of a jump leaves are the arguments of the bottom's jump
(define-library (backend wasm proof argued)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic word lia)
		(only (backend object proof tac) up at pth named)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-baseline proof tac) by-list ih)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof gets) F) backend/wasm/proof/gets:)
		(prefix (only (backend amd64-baseline proof jumpargs) F) backend/amd64-baseline/proof/jumpargs:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/argued"))
		(import-unit F backend/wasm/proof/gets:F)
		(import-unit F backend/amd64-baseline/proof/jumpargs:F)
		(define (s . l) (apply string-append l))
		(define base "(seq_cons (w32_val u40 (natv sx_Z)) mz)")
		(define args "(sxd_from1 (sxd_nats X))")

		# -- Each position below the length has a name

		(define (body j) (s "(word_below (natv (list_len X)) " j " -> E. z pr " j " z e. sxd_nats X)"))
		(def F local bwd_total ((X class) (dummy j z set)) wff (s "A. j " (body "j")))
		(theorem F bwd_totalC ((X Y class)) "X = Y -> (bwd_total X <-> bwd_total Y)" (proof (by congr)))
		(theorem F bwd_totalIs ((X class) (bound j z set)) (s "bwd_total X <-> A. j " (body "j")) 'biid)
		(theorem F bwd_totalBody ((X class) (j k set) (bound z set)) (s "j = k -> (" (body "j") " <-> " (body "k") ")")
			'(imeqd (Lsyl seq_belowCong (bi1i mSetEq)) (!! exeqd z abj_posCg)))
		(theorem F bwd_totalAt ((X class) (k set) (bound j z set)) (s "bwd_total X -> " (body "k"))
			'(sylc (!! bwv_spec j (!! bwd_totalBody z)) (La1i xSetS) (bi1i (!! bwd_totalIs j z))))
		(theorem F bwd_countBelowC ((A B class) (i set)) "A = B -> (word_below A i <-> word_below B i)" (proof (by congr)))
		(theorem F bwd_ltBack ((J N class)) #"(pNat J /\ pNat N) /\ paLT (ms J) (ms N) -> paLT J N" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_belowPred ((N class) (i j set)) #"i = ms j /\ pNat N -> pNat j -> word_below (ms N) i -> word_below N j"
			`(exp (exp (iand (Lsyl bwv_finOf ,(pth 'anl 'anr)) (Lsyl bwd_ltBack (iand (iand ,(pth 'anl 'anr) ,(pth 'anl 'anl 'anr))
				(mpbid (Lsyl word_ltCongL ,(pth 'anl 'anl 'anl)) (Lsyl anr anr))))))))
		(theorem F bwd_totalNil () "bwd_total sx_Nil"
			(named '(ax_mp (!! ax_gen j (sylc absurd (Lsyl ordZeroLeast (word_belowNat Lid)) (Lsyl anr (bi1i (ax_mp bwv_lenNil bwd_countBelowC))))) (bi2i (!! bwd_totalIs j z)))))
		(theorem F bwd_totalNext ((X T class) (bound i j k x y z set)) #"(sx_isNat X /\ sx_isList sxt_Nat T) /\ bwd_total T -> bwd_total (sx_Cons X T)"
			(lets ((below `(mpbid (Lsyl bwd_countBelowC (Lsyl anr (Lsyl abl_lenNext ,(pth 'anl 'anl)))) anr)) (nat-n `(Lsyl anl (Lsyl abl_lenNext ,(pth 'anl 'anl)))) (g (up 2)))
				`(Lsyl (bi2i (!! bwd_totalIs j z)) (!! iald j (exp (casesda
					(!! xPut z sxd_natvSet (mpbird (Lsyl abj_edge (iand anlr anr)) (Lsyl abj_natsHead ,(pth 'anl 'anl 'anl 'anl))))
					(Lmpd (Lmpd anr (Lsyl (!! rec_pdNz x y k) (Lsyl (word_belowNat anr) anl))) (!! opsElim k (exp
						(Lmpd (Lmpd (Lsyl ,below ,g) (Lmpd (Lsyl anl anr) (Lsyl bwd_belowPred (iand (Lsyl anr anr) (Lsyl ,nat-n ,g)))))
							(syld (Lsyl (!! bwd_totalAt i z) ,(pth 'anl 'anl 'anl 'anr)) (!! eximd z (exp (mpbird (Lsyl abj_posCg ,(pth 'anl 'anr 'anr))
								(Lsyl abj_natsNext (iand (iand (Lsyl ,(pth 'anl 'anl) ,(up 3)) (iand ,(pth 'anl 'anr 'anl) (La1i xSetS))) anr))))))))))))))))
		(theorem F bwd_totalAll ((X class)) "sx_isList sxt_Nat X -> bwd_total X"
			(named `(ax_mp tru ,(by-list 'bwd_totalC '(La1i bwd_totalNil) `(Lsyl (!! bwd_totalNext i j k m n z) (iand
				(iand (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(at 3 1))) ,(at 3 2)) ,(ih 'bwd_totalC 3)))))))

		# -- The positions of the arguments: 1 to their number

		(theorem F bwd_baseLen () (s "w32_len " base " = u1")
			`(mEqTr (ax_mp (iani bwd_vecNil (ax_mp bwd_zeroOperand bwd_valSet)) bwd_lenMore) (mEqTr (ax_mp ws_lenEmpty Tsuceq) bwd_oneSucc)))
		(theorem F bwd_onePlus ((N class)) "pNat N -> pAdd u1 N = ms N" (proof (by lia)))
		(theorem F bwd_oneMoreNz ((W class)) "W = mz -> w32_len W = mz" '(mEqTrd ws_lenEq (La1i ws_lenEmpty)))
		(define pushed (s "sx_isList sxt_Nat X /\\ bwd_pushed L " base " X W"))
		(define len-ty '(Lsyl natvNat (sylc list_lenTy anl (La1i sxt_NatSized))))
		(theorem F bwd_argsLen ((L X W class)) (s pushed " -> w32_len W = ms (natv (list_len X))")
			(named (tr (pth 'anr 'anl 'anr) '(sylc pAddEq (La1i bwd_baseLen) (La1i mEqId)) `(Lsyl bwd_onePlus ,len-ty))))
		(define below "(~ i = mz /\\ word_below (w32_len W) i)")
		(theorem F bwd_argsIn ((L X W class) (i set) (bound j z y set)) (s pushed " -> E. z pr i z e. " args " -> " below)
			(lets ((g (up 1)) (is '(Lsyl anl anr)) (at-j `(Lsyl (!! abl_natsAt y) (iand (Lsyl anl ,g) (iand (La1i xSetS) (Lsyl anr anr))))) (nat-j (pth at-j 'anl 'anl)))
				`(!! opsElim z (syl5 (bi1i (!! sxd_from1At j)) (!! opsElim j (exp (iand
						(mtbird (Lsyl Teqeq1 ,is) (Lsyl pPeano1 ,nat-j))
						(iand (Lsyl bwv_finOf (mpbird (Lsyl abj_natCg ,is) (Lsyl pSuccNat ,nat-j)))
							(mpbird (Lsyl abl_ltCg (iand ,is (Lsyl bwd_argsLen ,g))) (Lsyl abl_ltNext (iand (iand ,nat-j (Lsyl ,len-ty ,g)) ,(pth at-j 'anl 'anr))))))))))))
		(theorem F bwd_argsHave ((L X W class) (i set) (bound j k z x y set)) (s pushed " -> " below " -> E. z pr i z e. " args)
			(lets ((g (pth 'anl 'anl)) (nat-n `(Lsyl ,len-ty ,g))
					(in `(mpbid (Lsyl bwd_countBelowC (Lsyl bwd_argsLen ,g)) ,(pth 'anl 'anr 'anr)))
					(at `(Lmpd ,in (Lmpd ,(pth 'anr 'anl) (Lsyl bwd_belowPred (iand ,(pth 'anr 'anr) ,nat-n))))))
				`(exp (Lmpd (Lmpd ,(pth 'anr 'anl) (Lmpd (Lsyl (word_belowNat Lid) ,(pth 'anr 'anr)) (La1i (!! rec_pdNz x y j)))) (!! opsElim j (exp
					(Lmpd (Lmpd ,at (Lsyl (!! bwd_totalAt k z) (Lsyl bwd_totalAll ,(pth g 'anl))))
						(!! eximd z (exp (Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,(pth 'anl 'anr 'anr) anr))))))))))))

		# -- The arguments, each with its value

		(define world (s "((" pushed #") /\ bwd_locals L G) /\ abl_typed G"))
		(theorem F bwd_slotsVec ((L G class)) "bwd_locals L G -> w32_vec L" (named `(Lsyl w32ex_vecOf ,(pth 'anl 'anl))))
		(theorem F bwd_argsGet ((L G X W class) (i set) (bound t x y j k n w z set))
			(s "(" world #") /\ yb_at (yb_args G " args ") i t x -> w32_hasAt (w32_rev W) i (w32_val u40 x)")
			(lets ((in (λ (d . steps) `(Lsyl ,(apply pth (append '(anl anl) steps)) ,(up d))))
					(nat-j `(Lsyl ,(pth '(!! abl_natsAt z) 'anl 'anl) (iand ,(in 3 'anl 'anl) (iand (La1i xSetS) ,(pth 'anl 'anr 'anr))))))
				`(Lmpd (Lsyl (!! abl_argsAt y (xSetP xSetS xSetS)) anr) (!! opsElim y (exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) ,(pth 'anr 'anl)) (!! opsElim j (exp
					(Lmpd (Lmpd ,(pth 'anr 'anr) (Lsyl (!! bwd_pushedValue k n w) (iand ,(in 2 'anl 'anr) (La1i (iani xSetS xSetS))))) (!! opsElim w (exp
						(mpbid (Lsyl congr_w32_hasAt ,(eqs same
								(tr '(sylc pAddEq (La1i bwd_baseLen) (La1i mEqId)) `(Lsyl bwd_onePlus ,nat-j) (sym (pth 'anl 'anr 'anl)))
								`(Lsyl bwd_hasOne (iand (Lsyl bwd_slotsVec ,(in 3 'anr))
									(iand ,(pth 'anr 'anl) (sylc (!! bwd_nameHas y t x) ,(in 3 'anr) (Lsyl ,(pth 'anr 'anr) ,(up 2))))))))
							,(pth 'anr 'anr)))))))))))))
		(theorem F bwd_argsVec ((V G A class)) "bwd_args V G A -> w32_vec V" (named `(Lsyl bwd_typedVec ,(pth 'anl 'anl 'anl))))
		(theorem F bwd_argTyped ((G X class) (bound b t v set)) #"abl_typed G /\ (xSet X /\ pr X b e. G) -> (E. t E. v b = pr t v) /\ abp_narrow b"
			(named `(!! opsUse y (Lsyl anl anr) (Lsyl (!! abj_typedAt y b t v) (iand (Lsyl anl anl) (mpbird (Lsyl abj_edge (iand anr ,same)) ,(pth 'anl 'anr 'anr)))))))
		(theorem F pub bwd_argsOf ((L G X W class)) (s world " -> bwd_args W G " args)
			(named `(iand
				(iand (iand ,(pth 'anl 'anl 'anr 'anl 'anl)
						(mtd (mtbird (Lsyl Teqeq1 (Lsyl bwd_argsLen ,(pth 'anl 'anl))) (Lsyl pPeano1 (Lsyl ,len-ty ,(pth 'anl 'anl)))) (La1i bwd_oneMoreNz)))
					(!! iald i (!! iald z (exp (Lmpd (Lsyl (!! abl_argsAt y xSetS) anr) (!! opsElim y (exp
						(Lsyl (!! bwd_argTyped z t x) (iand (Lsyl anr ,(up 2)) (iand (La1i xSetS) ,(pth 'anr 'anr)))))))))))
				(iand (!! iald i (Lsyl (ibid (!! bwd_argsIn j z k) (!! bwd_argsHave j k z m n)) ,(pth 'anl 'anl)))
					(!! iald i (!! iald t (!! ialda x (!! bwd_argsGet t x y j k n w z))))))))
	))
