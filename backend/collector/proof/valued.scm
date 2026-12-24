# The values that both targets of a `ref_new` get, those of the program and those of the output
(define-library (backend collector proof valued)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof readied) F) backend/collector/proof/readied:)
		(prefix (only (backend collector proof opening) F) backend/collector/proof/opening:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/valued"))
		(import-unit F backend/collector/proof/readied:F)
		(import-unit F backend/collector/proof/opening:F)
		(define str string-append)
		(define pair (pS V V))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define any-ty (pS (num 2) (num 0)))
		(define nothing "(pr yo_any (yo_ofObj mz))")
		(define nothing-set (pS any-ty (pS (num 1) (num 0))))
		(define zero "(pr (yb_bv u40) mz)")
		(define zero-set (pS (pS (num 0) (num 64)) (num 0)))
		(define iff-same '(La1i Lbiid))
		(define (args-of p x) `(Lsyl (bi1i (!! obl_argsAt ,x ,V ,V)) ,p))
		(define (to-args x p) `(Lsyl (bi2i (!! obl_argsAt ,x ,V ,V)) (Lsyl (!! iex ,x) ,p)))
		(theorem F cgvl_sameC ((M A B class)) "A = B -> (obl_same M A <-> obl_same M B)" (proof (by congr)))

		# --`Y` is `X` with all positions 1 less
		(def F local cgvl_up ((X Y class) (dummy i k v set)) wff "A. i A. k A. v (i = ms k -> (pr i v e. X <-> pr k v e. Y))")
		(theorem F cgvl_upAt ((X Y class) (bound i k v set)) "cgvl_up X Y -> i = ms k -> (pr i v e. X <-> pr k v e. Y)" (named (inst '(i k v))))
		(theorem F cgvl_upAtC ((X Y V1 class) (bound i k v set) (hV #"xSet V1")) "cgvl_up X Y -> i = ms k -> (pr i V1 e. X <-> pr k V1 e. Y)"
			(of-names '((v hV)) '(imp (cgvl_up X Y) (imp (= i (ms k)) (iff (wcel (pr i v) X) (wcel (pr k v) Y)))) '(!! cgvl_upAt i k v)))
		(theorem F cgvl_argsUp ((G M class)) "cgvl_up (yb_args G (sxd_from1 M)) (yb_args G M)"
			(named `(ax_mp tru ,(all '(i k v) `(exp (bitrd (La1i (!! obl_argsAt x ,V ,V)) (bitrd (!! exeqd x (aneqd (Lsyl obl_fromUp anr) ,iff-same)) (La1i (bicom (!! obl_argsAt x ,V ,V))))))))))
		(theorem F cgvl_argsOne ((G N class) (k v set) (bound x l set)) #"pr k v e. yb_args G (sxd_from1 N) -> E. l (k = ms l /\ pr l v e. yb_args G N)"
			`(Lsyl (!! eex x (Lmpd (Lsyl (bi1i (!! sxd_from1At l)) anl) (!! eximd l (exp (iand anrl ,(to-args 'x '(iand anrr anlr))))))) (bi1i (!! obl_argsAt x ,V ,V))))
		(theorem F cgvl_argsTwo ((G N class) (bound k v l i set)) #"E. l (k = ms l /\ pr l v e. yb_args G N) -> ~ k = mz /\ pr k v e. yb_args G (sxd_from1 N)"
			`(!! eex l (iand (mpbird (noteqd (Lsyl Teqeq1 anl)) (La1i obl_msNe)) (mpbird ,(mps '(!! cgvl_upAt k l v) '(La1i cgvl_argsUp) 'anl) anr))))
		(theorem F cgvl_one ((I K class)) "I = ms K -> K = mz -> I = u1" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgvl_oneIff ((i k set)) "i = ms k -> (i = u1 <-> k = mz)"
			`(ibid (exp (Lsyl (obl_msInjC ,V ,(num 0)) (mEqTrd (opsSym anl) (mEqTrd anr (opsSym (La1i (ax_mp tru obl_one))))))) cgvl_one))
		(theorem F cgvl_newAt ((G A class) (i v set)) (str "pr i v e. yo_newArgs G A mz <-> i = u1 /\\ v = " nothing #" \/ ~ i = u1 /\ pr i v e. yb_args G A") `(obl_setAt ,V ,V))
		(theorem F cgvl_newUp ((G N class)) (str "cgvl_up (yo_newArgs G (sxd_from1 (sxd_from1 N)) mz) (sxd_cons " nothing " (yb_args G N))")
			(named `(ax_mp tru ,(all '(i k v) `(exp (bitrd (La1i cgvl_newAt) (bitrd
				(oreqd (aneqd (Lsyl cgvl_oneIff anr) ,iff-same) (aneqd (noteqd (Lsyl cgvl_oneIff anr)) ,(mps '(!! cgvl_upAt i k v) '(La1i cgvl_argsUp) 'anr)))
				(bitrd (oreqd ,iff-same (ibid (La1i (Lsyl (!! cgvl_argsOne x l) anr)) (La1i (!! cgvl_argsTwo k v l i)))) (La1i (bicom (!! sxd_consAt l)))))))))))

		# --Their types
		(theorem F cgvl_typesAt ((G class) (i v set) (bound x set)) "pr i v e. yb_types G <-> E. x pr i (pr v x) e. G" '(!! obl_typesAt x))
		(theorem F cgvl_typesUp ((X Y T class)) #"cgvl_up X Y /\ yb_types X = sxd_from1 T -> obl_same (yb_types Y) T"
			(named (all '(k w) `(!! opsUse i (La1i obl_msSet) (bitrd (La1i (!! cgvl_typesAt x)) (bitrd (!! exeqd x (bicomd ,(mps `(!! cgvl_upAtC i k v ,pair) 'anll 'anr)))
				(bitrd (La1i (bicom (!! cgvl_typesAt x))) (bitrd (Lsyl (obl_sameAt ,V ,V) (Lsyl obl_sameEq anlr)) (Lsyl obl_fromUp anr)))))))))
		(theorem F cgvl_typesNone ((Y class)) "obl_same (yb_types Y) mz -> yb_types Y = mz"
			(named '(Lsyl (bi2i (!! df_cleq x)) (!! iald x (ibid (!! obl_relSub a b x) (exp (sylc absurd (La1i mNoBits) anr)))))))
		(theorem F cgvl_typesEq ((Y S class)) #"sx_isList sxt_OTy S /\ obl_same (yb_types Y) (yod_ty S) -> yb_types Y = yod_ty S"
			(let ((by (λ (lemma eq same) `(mEqTrd (Lsyl ,lemma (mpbid (Lsyl cgvl_sameC ,eq) ,same)) (opsSym ,eq)))))
				(named `(Lmpd (Lsyl (!! obl_tysCases a b) (Lsyl sx_isList__OTyMem anl)) (eord
					(exp ,(by 'cgvl_typesNone '(mEqTrd (Lsyl congr_yod_ty anr) (La1i yod_tyNil)) 'anlr))
					,(elim '(a b) (by '(!! obl_relEq i t j u) `(mEqTrd (Lsyl congr_yod_ty anrr) ,(mps 'yod_tyCons (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr))) 'anlr)))))))

		# --Each position of a list of arguments has 1 name, and that a value
		(theorem F cgvl_okVal ((G A class) (bound i x v set)) "yb_argsOk G A -> pr i x e. A -> E. v pr x v e. G" (named `(Lsyl ,(inst '(i x)) anl)))
		(theorem F cgvl_okOne ((G A class) (bound i x y set)) "yb_argsOk G A -> pr i x e. A -> pr i y e. A -> x = y" (named `(Lsyl ,(inst '(i x y)) anr)))
		(theorem F cgvl_okUp ((G M class)) "yb_argsOk G (sxd_from1 M) -> yb_argsOk G M"
			(named `(iand
				,(all '(j x) `(!! opsUse i (La1i obl_msSet) (exp ,(mps '(!! cgvl_okVal i x v) 'anll '(mpbird (Lsyl obl_fromUp anlr) anr)))))
				,(all '(j x y) `(!! opsUse i (La1i obl_msSet) (exp (exp ,(mps '(!! cgvl_okOne i x y) (up 3) `(mpbird (Lsyl obl_fromUp ,(at 3 1)) anlr) `(mpbird (Lsyl obl_fromUp ,(at 3 1)) anr)))))))))
		(theorem F cgvl_okMap ((G M class)) "yb_argsOk G M -> abp_ybMap M" (named (all '(i x y) `(exp (exp ,(mps '(!! cgvl_okOne i x y) (up 2) 'anlr 'anr))))))
		(theorem F cgvl_argsMap ((G M class)) #"abp_ybMap M /\ abp_ybMap G -> abp_ybMap (yb_args G M)"
			(named (all '(j v u) `(exp (exp (Lmpd ,(args-of 'anlr 'x) (!! opsElim x (exp (Lmpd ,(args-of 'anlr 'y) (!! opsElim y (exp
				,(mps `(abpD_mapAt ,V ,V ,V) (pth (up 4) 'anr) (snd (at 4 3))
					`(sylc xElL (sylc xPairEq ,(mps `(abpD_mapAt ,V ,V ,V) (pth (up 4) 'anl) 'anrl (fst (at 4 3))) ,same) anrr)))))))))))))
		(theorem F cgvl_namesAt ((M M2 class) (bound i y x set)) #"obl_up M M2 -> (pr i y e. M2 <-> E. x (pr i x e. M /\ y = ms (ms x)))" (named (inst '(i y))))
		(theorem F cgvl_namesMap ((M M2 class)) #"obl_up M M2 /\ abp_ybMap M -> abp_ybMap M2"
			(let ((names (λ (d v p) `(mpbid (Lsyl (!! cgvl_namesAt j ,v x) ,(pth (up d) 'anl)) ,p))))
				(named (all '(j v u) `(exp (exp (Lmpd ,(names 2 'v 'anlr) (!! opsElim x (exp (Lmpd (mpbid (Lsyl (!! cgvl_namesAt j u y) ,(pth (up 3) 'anl)) anlr) (!! opsElim y (exp
					(mEqTrd ,(snd (at 4 3)) (mEqTrd (Lsyl Tsuceq (Lsyl Tsuceq ,(mps `(abpD_mapAt ,V ,V ,V) (pth (up 4) 'anr) (fst (at 4 3)) 'anrl))) (opsSym anrr)))))))))))))))

		# --The values of the output are those of the program
		(theorem F cgvl_shownTo ((L A E H class) (bound j v w set)) #"cgr_shown L A E H -> pr j v e. E -> E. w (obl_val L A v w /\ pr j w e. H)" (named `(Lsyl ,(inst '(j v)) anl)))
		(theorem F cgvl_shownOf ((L A E H class) (bound j v w set)) #"cgr_shown L A E H -> pr j w e. H -> E. v (obl_val L A v w /\ pr j v e. E)" (named `(Lsyl ,(inst '(j w)) anr)))
		(theorem F cgvl_shownToC ((L A E H V1 class) (bound j v w set) (hV #"xSet V1")) #"cgr_shown L A E H -> pr j V1 e. E -> E. w (obl_val L A V1 w /\ pr j w e. H)"
			(of-names '((v hV)) '(imp (cgr_shown L A E H) (imp (wcel (pr j v) E) (ex w (and (obl_val L A v w) (wcel (pr j w) H))))) '(!! cgvl_shownTo j v w)))
		(theorem F cgvl_shownOfC ((L A E H W1 class) (bound j v w set) (hW #"xSet W1")) #"cgr_shown L A E H -> pr j W1 e. H -> E. v (obl_val L A v W1 /\ pr j v e. E)"
			(of-names '((w hW)) '(imp (cgr_shown L A E H) (imp (wcel (pr j w) H) (ex v (and (obl_val L A v w) (wcel (pr j v) E))))) '(!! cgvl_shownOf j v w)))
		(theorem F cgvl_argsTo ((M M2 N class) (bound j x w y set)) #"(obl_up M M2 /\ pr j x e. M) /\ pr (ms (ms x)) w e. N -> pr j w e. yb_args N M2"
			`(Lsyl (bi2i (!! obl_argsAt y ,V ,V)) (!! xPut y obl_ms2Set (iand
				(mpbird (Lsyl (!! cgvl_namesAt j y x) ,(pth 'anl 'anl 'anl)) (Lsyl (!! iex x) (iand ,(pth 'anl 'anl 'anr) anr)))
				(sylc xElL (sylc xPairEq (opsSym anr) ,same) anlr)))))
		(theorem F cgvl_shownArgs ((L A G N M M2 class)) #"(obl_names L A G N /\ abp_ybMap N) /\ (obl_up M M2 /\ yb_argsOk G M) -> cgr_shown L A (yb_args G M) (yb_args N M2)"
			(let ((names (λ (d) (pth (up d) 'anl 'anl))) (up-to (λ (d) (pth (up d) 'anr 'anl))))
				(named `(iand
					,(all '(j v) `(exp (Lmpd ,(args-of 'anr 'x) (!! opsElim x (exp (Lmpd ,(mps `(!! obl_namesAt w ,V ,V) (names 2) 'anrr) (!! eximd w (exp
						(iand anrl (Lsyl (!! cgvl_argsTo j x w y) (iand (iand ,(up-to 3) ,(fst (at 3 2))) anrr)))))))))))
					,(all '(j w) `(exp (Lmpd ,(args-of 'anr 'y) (!! opsElim y (exp (Lmpd (mpbid (Lsyl (!! cgvl_namesAt j y x) ,(up-to 2)) anrl) (!! opsElim x (exp
						(Lmpd ,(mps '(!! cgvl_okVal j x v) (pth (up 3) 'anr 'anr) 'anrl) (!! eximd v (exp (Lmpd ,(mps `(!! obl_namesAt z ,V ,V) (names 4) 'anr) (!! opsElim z (exp (iand
							(mpbird ,(congr 'congr_obl_val same same same
								(mps `(abpD_mapAt ,V ,V ,V) (pth (up 5) 'anl 'anr) (snd (at 5 2)) `(sylc xElL (sylc xPairEq (opsSym ,(snd (at 5 3))) ,same) anrr))) anrl)
							,(to-args 'x `(iand ,(fst (at 5 3)) ,(at 5 4))))))))))))))))))))))
		(theorem F cgvl_shownCons ((L A X Y E H class) (hX #"xSet X") (hY #"xSet Y")) #"obl_val L A X Y /\ cgr_shown L A E H -> cgr_shown L A (sxd_cons X E) (sxd_cons Y H)"
			(let ((side (λ (from other other-set lemma)
							`(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt l)) anr) (eord
								(exp (!! xPut ,other ,other-set (iand (mpbird ,(apply congr (append (list 'congr_obl_val same same) (if (eq? other 'w) '((Lsyl anrr anl) anr) '(anr (Lsyl anrr anl))))) ,(pth (up 3) 'anl))
									(mpbird (Lsyl obl_consZero (Lsyl anrl anl)) anr))))
								(!! opsElim l (exp (Lmpd ,(mps `(!! ,lemma l v w) (pth (up 2) 'anr) 'anrr) (!! eximd ,other (exp (iand anrl (mpbird (Lsyl obl_consUp (Lsyl anrl anl)) anrr)))))))))))))
				(named `(iand ,(all '(j v) (side 'v 'w 'hY 'cgvl_shownTo)) ,(all '(j w) (side 'w 'v 'hX 'cgvl_shownOf))))))

		# --Their words have the bits that their types say
		(theorem F cgvl_fitsAt ((G class) (bound y v set)) "obl_fitsEnv G -> pr y v e. G -> obl_fitsVal v" (named (inst '(y v))))
		(theorem F cgvl_fitsArgs ((G M class)) "obl_fitsEnv G -> obl_fitsEnv (yb_args G M)"
			(named (all '(j v) `(exp (Lmpd ,(args-of 'anr 'x) (!! opsElim x (exp ,(mps '(!! cgvl_fitsAt x v) (up 2) 'anrr))))))))
		(theorem F cgvl_fitsCons ((X E class)) #"obl_fitsVal X /\ obl_fitsEnv E -> obl_fitsEnv (sxd_cons X E)"
			(named (all '(j v) `(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt l)) anr) (eord
				(exp (mpbird (Lsyl congr_obl_fitsVal anrr) ,(pth (up 2) 'anl)))
				(!! opsElim l (exp ,(mps '(!! cgvl_fitsAt l v) (pth (up 2) 'anr) 'anrr)))))))))
		(define words #"yb_bits u40 w /\ (A. n (u = yb_bv n -> yb_bits n w) /\ A. s (u = yb_code s -> E. k yb_blockAt P D s w k))")
		(theorem F cgvl_bitsC ((A B X Y class)) #"A = B /\ X = Y -> (yb_bits A X <-> yb_bits B Y)" (proof (by congr)))
		(theorem F cgvl_blockC ((P D A B X Y class) (bound k set)) #"A = B /\ X = Y -> (E. k yb_blockAt P D A X k <-> E. k yb_blockAt P D B Y k)" (proof (by congr)))
		(theorem F cgvl_wordBv ((P D N class) (u w set) (bound n s k set) (hN #"xSet N")) (str #"u = yb_bv N /\ yb_bits N w -> " words)
			(let ((met '(mEqTrd (opsSym anr) anll)))
				`(iand (Lsyl cgr_wide anr) (iand
					,(all '(n) `(exp (mpbird (Lsyl cgvl_bitsC (iand ,(snd `(xInjD ,(num 0) ,V ,(num 0) hN ,met)) ,same)) anlr)))
					,(all '(s) `(exp (sylc absurd (La1i ,(ne 1 0)) ,(fst `(xInjD ,(num 1) ,V ,(num 0) hN ,met)))))))))
		(theorem F cgvl_wordCode ((P D S class) (u w set) (bound n s k set) (hS #"xSet S")) (str #"u = yb_code S /\ (yb_bits u40 w /\ E. k yb_blockAt P D S w k) -> " words)
			(let ((met '(mEqTrd (opsSym anr) anll)))
				`(iand anrl (iand
					,(all '(n) `(exp (sylc absurd (La1i ,(ne 0 1)) ,(fst `(xInjD ,(num 0) ,V ,(num 1) hS ,met)))))
					,(all '(s) `(exp (mpbird (Lsyl (!! cgvl_blockC k) (iand ,(snd `(xInjD ,(num 1) ,V ,(num 1) hS ,met)) ,same)) (Lsyl anrr anl))))))))
		(theorem F cgvl_valE ((L A X Y class) (bound n x s b o w set)) (str "obl_val L A X Y -> "
			#"((E. n E. x (X = pr (yb_bv n) x /\ Y = pr (yb_bv n) x) \/ "
			#"E. s E. b E. w ((sx_isList__OTy s /\ obl_entry L (pr (sxd_from1 (yod_ty s)) b) w) /\ (X = pr (yb_code (sxd_from1 (yod_ty s))) b /\ Y = pr (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) w))) \/ "
			#"E. o E. w (obl_entry A o w /\ (X = pr yo_any (yo_ofObj o) /\ Y = pr (yb_bv u40) w))) \/ "
			#"E. s E. b E. w (obl_entry L (pr s b) w /\ (X = pr yo_any (yo_ofCode s b) /\ Y = pr (yb_bv u40) w))") 'Lid)
		(define forms '(!! cgvl_valE n1 x1 s1 b1 o1 w1))
		# from a proof for each form, all under the names of the form
		(define (by-forms p word code obj of-code)
			`(Lmpd (Lsyl ,forms ,p) (eord (eord (eord ,(elim '(n1 x1) word) ,(elim '(s1 b1 w1) code)) ,(elim '(o1 w1) obj)) ,(elim '(s1 b1 w1) of-code))))
		(define (halves ty x eq) `(!! xPut u ,ty (!! xPut y ,x (mEqTrd (Lsyl ,eq ,(up 2)) (sylc xPairEq (opsSym anlr) (opsSym anr))))))
		(define bv-ty (pS (num 0) V))
		(define b64-ty (pS (num 0) (num 64)))
		(define code-ty (pS (num 1) from-set))
		(theorem F cgvl_valOut ((L A X Y class) (bound u y set)) "obl_val L A X Y -> E. u E. y Y = pr u y"
			(let ((word (halves b64-ty V (pth 'anr 'anr 'anr)))) (named (by-forms 'Lid (halves bv-ty V 'anrr) (halves code-ty V (pth 'anr 'anr 'anr)) word word))))
		(theorem F cgvl_valIn ((L A X Y class) (bound u y set)) "obl_val L A X Y -> E. u E. y X = pr u y"
			(let ((is (pth 'anr 'anr 'anl))) (named (by-forms 'Lid (halves bv-ty V 'anrl) (halves code-ty V is) (halves any-ty (pS (num 1) V) is) (halves any-ty (pS (num 0) V V) is)))))
		(theorem F cgvl_fitsWord ((X class) (bound n x set)) "obl_fitsVal X -> X = pr (yb_bv n) x -> yb_bits n x" (named (inst '(n x))))
		(theorem F cgvl_entryE ((M K W class)) #"obl_entry M K W -> yb_bits u40 W /\ pr K W e. M" 'Lid)
		(theorem F cgvl_words ((P D L A X class) (u w set) (bound n s k set)) (str #"(obl_codes L P D /\ obl_fitsVal X) /\ obl_val L A X (pr u w) -> " words)
			(let* ((is (λ (ty-set eq) `(xInjD ,V ,V ,ty-set ,V ,eq))) (eq (pth 'anr 'anr 'anr)) (entry (λ (p) `(Lsyl cgvl_entryE ,p))) (moved (λ (inj p) `(mpbird (Lsyl cgvl_bitsC (iand ,same ,(snd inj))) ,p)))
					(word (let ((inj (is b64-ty eq))) `(Lsyl (!! cgvl_wordBv n s k ,(num 64)) (iand ,(fst inj) ,(moved inj (fst (entry 'anrl))))))))
				(named (by-forms 'anr
					(let ((inj (is bv-ty 'anrr))) `(Lsyl (!! cgvl_wordBv n s k ,V) (iand ,(fst inj) ,(moved inj (mps '(!! cgvl_fitsWord n1 x1) (pth 'anl 'anl 'anr) 'anrl)))))
					(let ((inj (is code-ty eq)) (has (entry (pth 'anr 'anl 'anr)))) `(Lsyl (!! cgvl_wordCode n s k ,from-set) (iand ,(fst inj) (iand ,(moved inj (fst has))
						(mpbird (Lsyl (!! cgvl_blockC k) (iand ,same ,(snd inj))) ,(mps `(!! obl_codesAtC k ,V) (pth 'anl 'anl 'anl) (pth 'anr 'anl 'anl) (snd has)))))))
					word word))))

		# --So they are values for a target
		(theorem F cgvl_valuesI ((P D T H class) (bound j t u v w n s k set)) (str
			#"(abp_ybMap H /\ (A. j A. t (pr j t e. T -> E. u E. w (pr j (pr u w) e. H /\ obl_low t u)) /\ A. j A. v (pr j v e. H -> E. t pr j t e. T))) /\ "
			"A. j A. u A. w (pr j (pr u w) e. H -> " words ") -> cgr_values P D T H") 'Lid)
		(define shown-all #"((cgr_shown L A E H /\ abp_ybMap H) /\ (obl_fitsEnv E /\ obl_codes L P D))")
		(theorem F cgvl_values ((P D L A E H T class)) (str shown-all #" /\ yb_types E = T -> cgr_values P D T H")
			(let* ((base (λ (d . path) (apply pth (cons (up d) (cons 'anl path))))) (shown (λ (d) (base d 'anl 'anl))) (types (λ (d) `(Lsyl (obl_sameAt ,V ,V) (Lsyl obl_sameEq ,(pth (up d) 'anr))))))
				(named `(Lsyl (!! cgvl_valuesI j t u v w n s k) (iand (iand ,(base 0 'anl 'anr) (iand
					,(all '(j t) `(exp (Lmpd (Lsyl (bi1i (!! cgvl_typesAt x)) (mpbird ,(types 1) anr)) (!! opsElim x (exp (Lmpd ,(mps `(!! cgvl_shownToC j v z ,pair) (shown 2) 'anr) (!! opsElim z (exp
						(Lmpd (Lsyl (!! cgvl_valOut u w) anrl) (!! eximd u (!! eximd w (exp (iand (sylc xElL (sylc xPairEq ,same anr) (Lsyl anrr anl))
							(Lsyl obl_valLow (mpbid ,(congr 'congr_obl_val same same same 'anr) (Lsyl anrl anl))))))))))))))))
					,(all '(j v) `(exp (Lmpd ,(mps '(!! cgvl_shownOf j z v) (shown 1) 'anr) (!! opsElim z (exp (Lmpd (Lsyl (!! cgvl_valIn t y) anrl) (!! eximd t (!! opsElim y (exp
						(mpbid ,(types 3) (Lsyl (bi2i (!! cgvl_typesAt y)) (Lsyl (!! iex y) (sylc xElL (sylc xPairEq ,same anr) (Lsyl anrr anl))))))))))))))))
					,(all '(j u w) `(exp (Lmpd ,(mps `(!! cgvl_shownOfC j z v ,pair) (shown 1) 'anr) (!! opsElim z (exp
						(Lsyl (!! cgvl_words n s k) (iand (iand ,(base 2 'anr 'anr) ,(mps '(!! cgvl_fitsAt j z) (base 2 'anr 'anl) 'anrr)) anrl))))))))))))
		(theorem F cgvl_targetI ((P D S H F1 K class)) (str #"cgr_values P D (yod_ty S) H /\ (cgv_ranks cgr_isAny (yod_ty S) F1 mz mz (natv (list_len S)) (natv (cg_count sx_True S)) /\ "
			"cgv_ranks cgr_notAny (yod_ty S) K mz mz (natv (list_len S)) (natv (cg_count sx_False S))) -> cgv_target P D S H F1 K") 'Lid)
		(define typed #"(sx_isList sxt_OTy S /\ yb_types E = yod_ty S)")
		(theorem F cgvl_target ((P D L A E H S class) (bound f k set)) (str shown-all #" /\ " typed " -> E. f E. k cgv_target P D S H f k")
			`(Lmpd (Lsyl (!! cgv_ranksAny f) anrl) (!! eximd f (exp (Lmpd (Lsyl (!! cgv_ranksOther k) (Lsyl anrl anl)) (!! eximd k (exp
				(Lsyl cgvl_targetI (iand (Lsyl (Lsyl cgvl_values (iand anl anrr)) ,(up 2)) (iand anlr anr))))))))))

		# --Both targets
		(define given (str
			#"((obl_env L A G t p q /\ (sx_isList sxt_Nat E /\ sx_isList sxt_Nat F0)) /\ "
				#"((yb_argsOk G (sxd_from1 (sxd_from1 (sxd_nats E))) /\ (sx_isList sxt_OTy VS /\ yb_types (yo_newArgs G (sxd_from1 (sxd_from1 (sxd_nats E))) mz) = sxd_from1 (yod_ty (sx_Cons sx_oAny VS)))) /\ "
					#"(yb_argsOk G (sxd_from1 (sxd_nats F0)) /\ (sx_isList sxt_OTy S /\ yb_types (yb_args G (sxd_from1 (sxd_nats F0))) = sxd_from1 (yod_ty S))))) /\ "
			#"(((abp_ybMap G /\ obl_fitsEnv G) /\ obl_codes L P D) /\ cgc_addrs I A)"))
		(define (of-args x) (list (str "(yb_args G (sxd_nats " x "))") (str "(yb_args t (sxd_nats (ol_xs " x ")))")))
		(define (known e h s) (str "(((cgr_shown L A " e " " h #" /\ abp_ybMap " h #") /\ (obl_fitsEnv " e #" /\ obl_codes L P D)) /\ (sx_isList sxt_OTy " s #" /\ yb_types " e " = yod_ty " s #")) /\ abp_ybMap " e))
		(define e1 (str "(sxd_cons " nothing " " (car (of-args "E")) ")")) (define h1 (str "(sxd_cons " zero " " (cadr (of-args "E")) ")"))
		(define e2 (car (of-args "F0"))) (define h2 (cadr (of-args "F0")))
		(theorem F cgvl_plain ((L A G X class) (t p q set)) (str #"(obl_env L A G t p q /\ sx_isList sxt_Nat X) /\ (abp_ybMap G /\ yb_argsOk G (sxd_nats X)) -> "
				"(cgr_shown L A " (car (of-args "X")) " " (cadr (of-args "X")) #" /\ abp_ybMap " (cadr (of-args "X")) #") /\ abp_ybMap " (car (of-args "X")))
			(let ((env (λ path (apply pth (append '(anl anl anl) path)))) (names '(Lsyl obl_xsUp anlr)) (ok 'anrr))
				`(iand (iand (Lsyl cgvl_shownArgs (iand (iand ,(env 'anr) ,(env 'anl 'anl)) (iand ,names ,ok)))
						(Lsyl cgvl_argsMap (iand (Lsyl cgvl_namesMap (iand ,names (Lsyl cgvl_okMap ,ok))) ,(env 'anl 'anl))))
					(Lsyl cgvl_argsMap (iand (Lsyl cgvl_okMap ,ok) anrl)))))
		(theorem F cgvl_addrAt ((I A class) (bound o w e set)) #"cgc_addrs I A -> (pr o w e. A <-> o = w /\ E. e pr o e e. I)" (named `(Lsyl ,(inst '(o w)) anr)))
		(theorem F cgvl_addrNone ((I A class) (bound e set)) #"cgc_addrs I A -> E. e pr mz e e. I" (named 'anl))
		(theorem F cgvl_addrIn ((I A class) (bound e set)) #"cgc_addrs I A -> mz = mz /\ E. e pr mz e e. I -> pr mz mz e. A"
			(named (of-names `((o ,(num 0)) (w ,(num 0))) '(imp (cgc_addrs I A) (imp (and (= o w) (ex e (wcel (pr o e) I))) (wcel (pr o w) A))) '(Lsyl bi2 (!! cgvl_addrAt o w e)))))
		(theorem F cgvl_nothing ((L I A class)) (str "cgc_addrs I A -> obl_val L A " nothing " " zero)
			(named `(Lsyl (obl_valObjI ,(num 0) ,(num 0)) (iand (La1i cgv_bits0) (Lmpd (iand ,same (!! cgvl_addrNone e)) (!! cgvl_addrIn e))))))
		(theorem F cgvl_first ((X E class) (hX #"xSet X")) "pr mz X e. sxd_cons X E"
			(named `(ax_mp tru (!! opsUse y (La1i ,(num 0)) (!! opsUse w (La1i hX) (sylc xElL (sylc xPairEq anlr anr) (mpbird (Lsyl obl_consZero anlr) anr)))))))
		(define facts (λ path (apply pth (cons 'anr path))))
		(define (plain list-path ok)
			`(Lsyl cgvl_plain (iand (iand ,(pth 'anl 'anl 'anl) ,(apply pth (append '(anl anl anr) list-path))) (iand ,(facts 'anl 'anl 'anl) ,ok))))
		(theorem F cgvl_one1 ((P D L A I G E F0 VS S class) (t p q set)) (str given " -> " (known e1 h1 "(sx_Cons sx_oAny VS)"))
			(let* ((of (λ path (apply pth (append '(anl anr anl) path)))) (it (plain '(anl) `(Lsyl cgvl_okUp (Lsyl cgvl_okUp ,(of 'anl)))))
					(types `(Lsyl sx_isList__OTyInst (sylc sx_isList__OTy_Cons (La1i sx_isOTy_oAny) (Lsyl sx_isList__OTyMem ,(of 'anr 'anl))))))
				`(iand (iand (iand
						(iand (Lsyl (cgvl_shownCons ,nothing-set ,zero-set) (iand (Lsyl cgvl_nothing ,(facts 'anr)) ,(pth it 'anl 'anl))) (Lsyl obl_mapCons ,(pth it 'anl 'anr)))
						(iand (Lsyl cgvl_fitsCons (iand (La1i (obl_fitsAny ,(pS (num 1) (num 0)))) (Lsyl cgvl_fitsArgs ,(facts 'anl 'anl 'anr)))) ,(facts 'anl 'anr)))
						(iand ,types (Lsyl cgvl_typesEq (iand ,types (Lsyl cgvl_typesUp (iand (La1i cgvl_newUp) ,(of 'anr 'anr)))))))
					(Lsyl obl_mapCons ,(snd it)))))
		(theorem F cgvl_one2 ((P D L A I G E F0 VS S class) (t p q set)) (str given " -> " (known e2 h2 "S"))
			(let* ((of (λ path (apply pth (append '(anl anr anr) path)))) (it (plain '(anr) `(Lsyl cgvl_okUp ,(of 'anl)))))
				`(iand (iand (iand ,(fst it) (iand (Lsyl cgvl_fitsArgs ,(facts 'anl 'anl 'anr)) ,(facts 'anl 'anr)))
						(iand ,(of 'anr 'anl) (Lsyl cgvl_typesEq (iand ,(of 'anr 'anl) (Lsyl cgvl_typesUp (iand (La1i cgvl_argsUp) ,(of 'anr 'anr)))))))
					,(snd it))))
		(theorem F pub cgvl_valued ((P D L A I G E F0 VS S class) (t p q set) (bound f1 k1 f2 k2 set)) (str given " -> E. f1 E. k1 E. f2 E. k2 ((cgv_target P D (sx_Cons sx_oAny VS) " h1 #" f1 k1 /\ cgv_target P D S " h2 #" f2 k2) /\ "
				"((cgr_shown L A " e1 " " h1 #" /\ cgr_shown L A " e2 " " h2 #") /\ (((abp_ybMap " e1 #" /\ yb_types " e1 #" = yod_ty (sx_Cons sx_oAny VS)) /\ "
					"(abp_ybMap " e2 #" /\ yb_types " e2 #" = yod_ty S)) /\ pr mz " nothing " e. " e1 ")))")
			(let ((one (λ (d . path) (pth `(Lsyl cgvl_one1 ,(up d)) (if (null? path) 'Lid (car path))))) (part (λ (which d . path) (apply pth (cons `(Lsyl ,which ,(up d)) path)))))
				`(Lmpd (Lsyl (!! cgvl_target f1 k1) ,(part 'cgvl_one1 0 'anl)) (!! eximd f1 (!! eximd k1 (exp (Lmpd (Lsyl (!! cgvl_target f2 k2) ,(part 'cgvl_one2 1 'anl)) (!! eximd f2 (!! eximd k2 (exp
					(iand (iand anlr anr) (iand (iand ,(part 'cgvl_one1 2 'anl 'anl 'anl 'anl) ,(part 'cgvl_one2 2 'anl 'anl 'anl 'anl))
						(iand (iand (iand ,(part 'cgvl_one1 2 'anr) ,(part 'cgvl_one1 2 'anl 'anr 'anr)) (iand ,(part 'cgvl_one2 2 'anr) ,(part 'cgvl_one2 2 'anl 'anr 'anr)))
							(La1i (cgvl_first ,nothing-set)))))))))))))))
	))
