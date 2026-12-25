# A jump whose arguments have the types of a block has 1 more operand than the block has parameters
(define-library (backend wasm proof domains)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic word lia)
		(only (backend object proof tac) at up pth named same)
		(only (backend object proof eval) equation)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-baseline proof tac) by-list ih)
		(prefix (only (backend wasm proof argued) F) backend/wasm/proof/argued:)
		(prefix (only (backend object proof jumps) F) backend/object/proof/jumps:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/domains"))
		(import-unit F backend/wasm/proof/argued:F)
		(import-unit F backend/object/proof/jumps:F)
		(define (s . l) (apply string-append l))
		(generate F (λ (env mutation) (list (equation env '(bwd_lenTypes (X R) ((sx_isList (sxt_BTy) (sx_Cons X R))) (list_len (sx_Cons X R))) 'nat_inc))))

		# -- The positions of the types of a block: all below their number

		(define (count x) (s "(natv (list_len " x "))"))
		(define (body x j) (s "(E. t pr " j " t e. sxd_ty " x " <-> word_below " (count x) " " j ")"))
		(def F local bwd_filled ((X class) (dummy j t set)) wff (s "A. j " (body "X" "j")))
		(theorem F bwd_filledC ((X Y class)) "X = Y -> (bwd_filled X <-> bwd_filled Y)" (proof (by congr)))
		(theorem F bwd_filledIs ((X class) (bound j t set)) (s "bwd_filled X <-> A. j " (body "X" "j")) 'biid)
		(theorem F bwd_filledBody ((X class) (j k set) (bound t set)) (s "j = k -> (" (body "X" "j") " <-> " (body "X" "k") ")")
			'(bieqd (!! exeqd t abj_posCg) (Lsyl seq_belowCong (bi1i mSetEq))))
		(theorem F bwd_filledHas ((X class) (k set) (bound j t set)) (s "bwd_filled X -> " (body "X" "k"))
			'(sylc (!! bwv_spec j (!! bwd_filledBody t)) (La1i xSetS) (bi1i (!! bwd_filledIs j t))))
		(theorem F bwd_belowNext ((N class) (i j set)) #"(j = ms i /\ pNat N) /\ word_below N i -> word_below (ms N) j"
			(let ((is (pth 'anl 'anl)) (nat '(word_belowNat anr)))
				`(iand (Lsyl bwv_finOf (mpbird (Lsyl abj_natCg ,is) (Lsyl pSuccNat ,nat)))
					(mpbird (Lsyl abl_ltCg (iand ,is ,same)) (Lsyl abl_ltNext (iand (iand ,nat ,(pth 'anl 'anr)) (Lsyl anr anr)))))))
		(theorem F bwd_belowFirst ((N class) (j set)) #"j = mz /\ pNat N -> word_below (ms N) j"
			`(iand (Lsyl bwv_finOf (mpbird (Lsyl abj_natCg anl) (La1i pZeroNat))) (mpbird (Lsyl abl_ltCg (iand anl ,same)) (Lsyl abl_ltFirst anr))))
		(theorem F bwd_filledNil () "bwd_filled sx_Nil"
			(named '(ax_mp (!! ax_gen j (ibii
				(!! eex t (Lsyl xNone (iand (La1i sxd_tyNil) Lid)))
				(sylc absurd (Lsyl ordZeroLeast (word_belowNat Lid)) (Lsyl anr (bi1i (ax_mp bwv_lenNil bwd_countBelowC)))))) (bi2i (!! bwd_filledIs j t)))))
		(define step #"(sx_isBTy X /\ sx_isList sxt_BTy R)")
		(theorem F bwd_typesNext ((X R class)) (s step " -> pNat " (count "R") #" /\ " (count "(sx_Cons X R)") " = ms " (count "R"))
			(let ((len '(sylc list_lenTy anr (La1i sxt_BTySized))))
				`(iand (Lsyl natvNat ,len) ,(tr '(Lsyl natvEq (Lsyl bwd_lenTypes (sylc sx_isList_Cons (Lsyl sx_isBTy_el anl) anr))) `(Lsyl sxa_incV ,len)))))
		(theorem F bwd_typesAt ((X R class) (j t set) (bound i set))
			(s step #" -> (pr j t e. sxd_ty (sx_Cons X R) <-> j = mz /\ t = sxd_ty X \/ E. i (j = ms i /\ pr i t e. sxd_ty R))")
			'(bitrd (Lsyl abl_inCg (sylc sxd_tyCons anl (Lsyl sx_isList__BTyMem anr))) (La1i (!! sxd_consAt i))))
		(theorem F bwd_filledNext ((X R class) (bound j t i k n x y set)) (s step #" /\ bwd_filled R -> bwd_filled (sx_Cons X R)")
			(lets ((next '(Lsyl bwd_typesNext anl)) (nat `(Lsyl anl ,next)) (below `(Lsyl bwd_countBelowC (Lsyl anr ,next))))
				`(Lsyl (bi2i (!! bwd_filledIs j t)) (!! iald j (ibid
					(!! opsElim t (exp (mpbird (Lsyl ,below anl) (Lmpd (mpbid (Lsyl (!! bwd_typesAt i) ,(pth 'anl 'anl)) anr) (eord
						(exp (Lsyl bwd_belowFirst (iand (Lsyl anl anr) (Lsyl ,nat ,(up 2)))))
						(!! opsElim i (exp (Lsyl bwd_belowNext (iand (iand (Lsyl anl anr) (Lsyl ,nat ,(up 2)))
							(mpbid (Lsyl (!! bwd_filledHas n t) ,(pth (up 2) 'anr)) (Lsyl (!! iex t) (Lsyl anr anr))))))))))))
					(exp (casesda
						(!! xPut t (ax_mp sxd_trSet Lid) (mpbird (Lsyl (!! bwd_typesAt i) ,(pth (up 3) 'anl)) (orld (iand ,(at 3 2) anr))))
						(Lmpd (Lmpd anr (Lsyl (!! rec_pdNz x y k) (Lsyl (word_belowNat anr) anl))) (!! opsElim k (exp
							(Lmpd (mpbird (Lsyl (!! bwd_filledHas n t) ,(pth (up 3) 'anr)) (Lmpd (mpbid (Lsyl ,below ,(up 3)) ,(at 3 1))
									(Lmpd (Lsyl anl anr) (Lsyl bwd_belowPred (iand (Lsyl anr anr) (Lsyl ,nat ,(up 3)))))))
								(!! eximd t (exp (mpbird (Lsyl (!! bwd_typesAt i) ,(pth (up 4) 'anl)) (orrd
									(!! xPut i xSetS (iand ,(tr (pth 'anl 'anl 'anr 'anr) (sym '(Lsyl Tsuceq anr))) (mpbird (Lsyl abj_posCg anr) anlr))))))))))))))))))
		(theorem F bwd_filledAll ((X class)) "sx_isList sxt_BTy X -> bwd_filled X"
			(named `(ax_mp tru ,(by-list 'bwd_filledC '(La1i bwd_filledNil) `(Lsyl (!! bwd_filledNext j t i k n m z) (iand
				(iand (Lsyl sx_isBTy_elE (Lsyl sx_elOf ,(at 3 1))) ,(at 3 2)) ,(ih 'bwd_filledC 3)))))))

		# -- The positions of the parameters and of the arguments: 1 to their number

		(define (within n) (s "(~ i = mz /\\ word_below " n " i)"))
		(define params (s "(ms " (count "T") ")"))
		(define len-t '(Lsyl natvNat (sylc list_lenTy Lid (La1i sxt_BTySized))))
		(theorem F bwd_typesDom ((T class) (i set) (bound t j n k x y set)) (s "sx_isList sxt_BTy T -> (E. t pr i t e. sxd_from1 (sxd_ty T) <-> " (within params) ")")
			(let ((filled (λ (d) `(Lsyl (!! bwd_filledHas n t) (Lsyl bwd_filledAll ,(up d))))))
				`(ibid
					(!! opsElim t (syl5 (bi1i (!! sxd_from1At j)) (!! opsElim j (exp
						,(let ((below `(mpbid ,(filled 1) (Lsyl (!! iex t) (Lsyl anr anr)))))
							`(iand (mtbird (Lsyl Teqeq1 (Lsyl anl anr)) (Lsyl pPeano1 (word_belowNat ,below)))
								(Lsyl bwd_belowNext (iand (iand (Lsyl anl anr) (Lsyl ,len-t anl)) ,below))))))))
					(exp (Lmpd (Lmpd ,(pth 'anr 'anl) (Lmpd (word_belowNat ,(pth 'anr 'anr)) (La1i (!! rec_pdNz x y k)))) (!! opsElim k (exp
						(Lmpd (mpbird ,(filled 2) (Lmpd ,(pth 'anl 'anr 'anr) (Lmpd (Lsyl anl anr) (Lsyl bwd_belowPred (iand (Lsyl anr anr) (Lsyl ,len-t ,(up 2)))))))
							(!! eximd t (exp (Lsyl (bi2i (!! sxd_from1At k)) (Lsyl (!! iex k) (iand ,(pth 'anl 'anr 'anr) anr)))))))))))))
		(theorem F bwd_argsDom ((U H A class) (bound i z set)) (s "bwd_args U H A -> (E. z pr i z e. A <-> " (within "(w32_len U)") ")")
			(named `(Lsyl (!! eal i) ,(pth 'anr 'anl))))
		(theorem F bwd_argsTyped ((U H A class)) "bwd_args U H A -> abl_typed (yb_args H A)" (named (pth 'anl 'anr)))
		(theorem F bwd_domTo ((U H A class) (i set) (bound z v t x set))
			#"bwd_args U H A /\ yb_argsOk H A -> E. z pr i z e. A -> E. t pr i t e. yb_types (yb_args H A)"
			`(!! opsElim z (exp (Lmpd (Lmpd anr (Lsyl (!! abj_argHas v) (iand ,(pth 'anl 'anr) (La1i (iani xSetS xSetS))))) (!! opsElim v (exp
				,(let ((arg '(Lsyl (obl_frontArg xSetS xSetS xSetS) (iand anlr anr))))
					`(Lmpd (Lsyl (!! abj_argTyped v t x) (iand (Lsyl bwd_argsTyped (Lsyl anl ,(up 2))) (iand (La1i xSetS) ,arg)))
						(!! eximd t (!! opsElim x (exp (Lsyl (!! abj_typeOf x) (mpbid (Lsyl abj_inCg anr) (Lsyl ,arg anl))))))))))))))
		(theorem F bwd_domOf ((H A class) (i set) (bound z t x set)) "E. t pr i t e. yb_types (yb_args H A) -> E. z pr i z e. A"
			'(!! eex t (Lsyl (!! eex x (Lsyl (!! eximi z anl) (!! abl_argsAt z (xSetP xSetS xSetS)))) (!! abl_typesAt x))))

		# -- So the numbers are the same

		(theorem F bwd_notLess ((G wff) (A B class) (bound i set) (ha #"G -> pNat A /\ ~ A = mz") (h #"G /\ (~ i = mz /\ word_below B i) -> word_below A i")) "G -> ~ paLT A B"
			`(mtand (Lsyl ordIrrefl (Lsyl anl ha)) (!! opsUseNat i (Lsyl (Lsyl anl ha) anl)
				,(let ((is '(Lsyl anr anr)))
					`(mpbid (Lsyl abl_ltCg (iand ,is ,same)) (Lsyl anr (Lsyl h (iand ,(up 2) (iand (mtbird (Lsyl Teqeq1 ,is) (Lsyl (Lsyl anr ha) ,(up 2)))
						(iand (Lsyl anl anr) (mpbird (Lsyl abl_ltCg (iand ,is ,same)) anlr)))))))))))
		(theorem F bwd_noneAt ((U class) (i b set) (Q wff)) #"seq_of U mz seq_univ /\ bytes_at U i b -> Q"
			(let ((below '(Lsyl anl (sylc seq_bound anl anr)))) `(sylc absurd (Lsyl ordZeroLeast (word_belowNat ,below)) (Lsyl anr ,below))))
		(theorem F bwd_lenNone ((U class)) "seq_of U mz seq_univ -> U = mz"
			(named '(Lmpd (!! iald i (!! iald b (ibid (exp bwd_noneAt) (exp (Lsyl bwd_noneAt (iand (La1i (! seq_emptySeq seq_univ)) anr))))))
				(sylc (!! seq_ext i b) Lid (La1i (! seq_emptySeq seq_univ))))))
		(theorem F bwd_seqLenC ((U N K class)) "N = K -> (seq_of U N seq_univ <-> seq_of U K seq_univ)" (proof (by congr)))
		(theorem F bwd_lenNz ((U class)) #"w32_vec U /\ ~ U = mz -> ~ w32_len U = mz"
			'(mtand anr (Lsyl bwd_lenNone (mpbid (Lsyl bwd_seqLenC anr) (Lsyl anl anl)))))
		(theorem F bwd_argsSome ((U H A class)) #"bwd_args U H A -> ~ U = mz" (named (pth 'anl 'anl 'anr)))
		(theorem F bwd_typesDomC ((M N class) (i set) (bound t set)) "M = N -> (E. t pr i t e. M <-> E. t pr i t e. N)" (proof (by congr)))
		(theorem F pub bwd_countArgs ((U H A T class))
			(s #"(bwd_args U H A /\ yb_argsOk H A) /\ (sx_isList sxt_BTy T /\ yb_types (yb_args H A) = sxd_from1 (sxd_ty T)) -> w32_len U = " params)
			(lets ((args (pth 'anl 'anl)) (len `(Lsyl seq_nat (Lsyl bwd_argsVec ,args))) (num `(Lsyl pSuccNat (Lsyl ,len-t ,(pth 'anr 'anl)))))
				(named `(Lsyl abg_neither (iand (iand (iand ,len ,num)
					(!! bwd_notLess i (iand ,len (Lsyl bwd_lenNz (iand (Lsyl bwd_argsVec ,args) (Lsyl bwd_argsSome ,args))))
						(Lsyl anr (mpbid (Lsyl (!! bwd_argsDom i z) (Lsyl ,args anl)) (Lsyl (!! bwd_domOf z t x) (mpbird (Lsyl (!! bwd_typesDomC t) ,(pth 'anl 'anr 'anr))
							(mpbird (Lsyl (!! bwd_typesDom t j n k q18 q19) ,(pth 'anl 'anr 'anl)) anr)))))))
					(!! bwd_notLess i (iand ,num (Lsyl pPeano1 (Lsyl ,len-t ,(pth 'anr 'anl))))
						(Lsyl anr (mpbid (Lsyl (!! bwd_typesDom t j n k q18 q19) ,(pth 'anl 'anr 'anl)) (mpbid (Lsyl (!! bwd_typesDomC t) ,(pth 'anl 'anr 'anr))
							(Lmpd (mpbird (Lsyl (!! bwd_argsDom i z) (Lsyl ,args anl)) anr) (Lsyl (!! bwd_domTo z v t x) ,(pth 'anl 'anl))))))))))))
	))
