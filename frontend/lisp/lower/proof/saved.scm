# The frame of a continuation: the cut, then the word, the code and the names that the dialect goes on with
(define-library (frontend lisp lower proof saved)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY set-of-types)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof within) step-of)
		(only (frontend lisp lower proof cells) set-code-set name-it-set)
		(prefix (only (frontend lisp lower proof closure) F) frontend/lisp/lower/proof/closure:)
		(prefix (only (frontend lisp lower proof fill) F) frontend/lisp/lower/proof/fill:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/saved"))
		(import-unit F frontend/lisp/lower/proof/closure:F)
		(import-unit F frontend/lisp/lower/proof/fill:F)
		(define V 'xSetS)
		(define CONT (pS (num 5) (num 0)))
		(define object (pS (num 1) V))
		(define sig-set (set-of-types (list ANY ANY ANY)))

		(def F lz_lies ((Y C H X R D class) (dummy p t v u w set)) wff
			(flat #"A. p ((pNat p /\ ~ p = mz) /\ paLT p R -> E. t E. v (A. u (pr p u e. D <-> u = pr t v) /\ lz_typedIn Y C H X p t v)) /\
				A. p A. w (pr p w e. D -> pNat p /\ paLT p R)"))
		(def F local lzLiesOne ((Y C H X D P class) (dummy t v set)) wff #"E. t E. v (lzFirst D P t v /\ lz_typedIn Y C H X P t v)")
		(theorem F lzLiesOneE ((Y C H X D P class) (bound t v set)) #"lzLiesOne Y C H X D P -> E. t E. v (lzFirst D P t v /\ lz_typedIn Y C H X P t v)" 'Lid)
		(theorem F lzLiesE ((Y C H X R D class) (bound p w set))
			#"lz_lies Y C H X R D -> A. p ((pNat p /\ ~ p = mz) /\ paLT p R -> lzLiesOne Y C H X D p) /\ A. p A. w (pr p w e. D -> pNat p /\ paLT p R)" 'Lid)

		# -- The rows
		(theorem F lzSavedPartRow ((H I T class) (bound x p v a z d w t q set))
			(flat #"E. x E. p (
				T = lz_mList x p lm_nil \/
				E. v E. a E. z (T = lz_mList x p (lm_pair v a) /\ ((lz_slot H x p z /\ lz_mValue z v e. I) /\ lz_mList x (ms p) a e. I)) \/
				E. d (T = lz_mNames x p d /\ ~ E. q E. w (pr q w e. d /\ ~ paLT q p)) \/
				E. d E. v E. t E. z ((T = lz_mNames x p d /\ A. w (pr p w e. d <-> w = pr t v)) /\ ((lz_slot H x p z /\ lz_mNames x (ms p) d e. I) /\
					(t = ll_value /\ lz_mValue z v e. I \/ (t = ll_env /\ lz_mEnv z v e. I \/ t = ll_cont /\ lz_mCont z v e. I))))) ->
				lz_partRow H I T") 'Lid)
		(define (part-row i names p) `(Lsyl (bi2i lzRowAt) (orrd (orrd (Lsyl (!! lzSavedPartRow x p v a z d w t q) ,(ex '(x p) (dis i 4 (ex names p))))))))
		(define names-set `(xSetP ,(num 4) (xSetP (xSetP ,V ,V) ,V)))
		(theorem F lzNoNames ((Y C H class) (bound x p v a z d w t q i y set)) #"lzNone d p -> sx_ind (lz_repRule Y C H) (lz_mNames x p d)"
			`(Lmpd (La1i ,names-set) (!! sx_indI0c y (exp (!! iald i ,(part-row 2 '(d) `(iand anr (Lsyl (!! lzNoneE q w) ,(up 1)))))))))
		(theorem F lzFirstE ((D P T V class) (bound w set)) #"lzFirst D P T V -> A. w (pr P w e. D <-> w = pr T V)" 'Lid)
		(define (more-text type rel)
			(str "((lzFirst d p t v /\\ lz_slot H x p z) /\\ sx_ind (lz_repRule Y C H) (lz_mNames x (ms p) d)) /\\ (t = " type " /\\ " rel
				" Y C H z v) -> sx_ind (lz_repRule Y C H) (lz_mNames x p d)"))
		(define (more i)
			(let* ((base (up 5)) (in (λ (e p) `(Lsyl sktMem (iand ,(at 5 e) ,(at 5 p))))) (typed `(iand ,(pth base 'anr 'anl) ,(in 2 5))))
				`(Lmpd (La1i ,names-set) (Lmpd ,(snd 'anr) (Lmpd ,(snd 'anl)
					(!! sx_indI2c x1 z1 y (exp (exp (exp (!! iald i (exp (exp ,(part-row 3 '(d v t z)
						`(iand (iand ,(at 5 3) (Lsyl (!! lzFirstE w) ,(pth base 'anl 'anl 'anl)))
							(iand (iand ,(pth base 'anl 'anl 'anr) ,(in 1 4)) ,(list-ref (list `(orld ,typed) `(orrd (orld ,typed)) `(orrd (orrd ,typed))) i))))))))))))))))
		(theorem F lzMoreValue ((Y C H class) (bound x p v a z d w t q i y x1 z1 set)) (more-text "ll_value" "lz_rep") (more 0))
		(theorem F lzMoreEnv ((Y C H class) (bound x p v a z d w t q i y x1 z1 set)) (more-text "ll_env" "lz_env") (more 1))
		(theorem F lzMoreCont ((Y C H class) (bound x p v a z d w t q i y x1 z1 set)) (more-text "ll_cont" "lz_cont") (more 2))
		(theorem F lzTypedInE ((Y C H X P T V class) (bound z set))
			(flat #"lz_typedIn Y C H X P T V -> E. z (lz_slot H X P z /\ (T = ll_value /\ lz_rep Y C H z V \/ (T = ll_env /\ lz_env Y C H z V \/ T = ll_cont /\ lz_cont Y C H z V)))") 'Lid)
		(theorem F lzMoreNames ((Y C H class) (bound x p d v a z w t q i y x1 z1 set))
			#"lzLiesOne Y C H x d p /\ sx_ind (lz_repRule Y C H) (lz_mNames x (ms p) d) -> sx_ind (lz_repRule Y C H) (lz_mNames x p d)"
			(let ((case (λ (rule) `(exp (Lsyl (!! ,rule x p v a z d w t q i y x1 z1) (iand (iand (iand ,(fst (at 3 1)) ,(fst (at 3 2))) ,(snd (up 3))) anr))))))
				(uses '(t v) '(Lsyl (!! lzLiesOneE t v) anl) (uses '(z) `(Lsyl (!! lzTypedInE z) ,(snd 'anr))
					`(Lmpd ,(snd 'anr) (eord ,(case 'lzMoreValue) (eord ,(case 'lzMoreEnv) ,(case 'lzMoreCont))))))))

		# -- All names, from the last one on
		(theorem F lzNoneI ((D P class) (bound q w set)) #"~ E. q E. w (pr q w e. D /\ ~ paLT q P) -> lzNone D P" 'Lid)
		(theorem F lzNotOut ((a b wff)) #"(a -> b) -> ~ (a /\ ~ b)" `(Lsyl inot (exp (sylc absurd ,(snd 'anr) (Lmpd ,(fst 'anr) anl)))))
		(theorem F lzNoneFrom ((D P class) (bound q w set)) #"A. q A. w (pr q w e. D -> paLT q P) -> lzNone D P"
			`(Lsyl (!! lzNoneI q w) (Lsyl (bi1i (!! alnex q)) (!! alimi q (Lsyl (bi1i (!! alnex w)) (!! alimi w lzNotOut))))))
		(define tail-text #"A. p ((pNat p /\ ~ p = mz) /\ pAdd p K = R -> sx_ind (lz_repRule Y C H) (lz_mNames x p d))")
		(def F local lzSavedTail ((Y C H R K class) (x d set) (dummy p set)) wff (str #"lz_lies Y C H x R d /\ pNat R -> " tail-text))
		(theorem F lzTailI ((Y C H R K class) (x d set) (bound p set)) (str #"(lz_lies Y C H x R d /\ pNat R -> " tail-text ") -> lzSavedTail Y C H R K x d") 'Lid)
		(theorem F lzTailE ((Y C H R K class) (x d set) (bound p set)) (str #"lzSavedTail Y C H R K x d -> lz_lies Y C H x R d /\ pNat R -> " tail-text) 'Lid)
		(theorem F lzTailC ((Y C H R K J class) (x d set)) #"K = J -> (lzSavedTail Y C H R K x d <-> lzSavedTail Y C H R J x d)" (proof (by congr)))
		(theorem F lzLessRight ((A B N class)) #"A = B -> (paLT N A <-> paLT N B)" (proof (by congr)))
		(theorem F lzLiesAt ((Y C H X R D class) (bound p w set)) #"lz_lies Y C H X R D /\ ((pNat p /\ ~ p = mz) /\ paLT p R) -> lzLiesOne Y C H X D p"
			`(Lmpd anr (Lsyl (!! eal p) (Lsyl anl (Lsyl (!! lzLiesE p w) anl)))))
		(theorem F lzLiesUnder ((Y C H X R D class) (bound p q w set)) #"lz_lies Y C H X R D -> A. q A. w (pr q w e. D -> paLT q R)"
			`(Lsyl (!! alimi q (!! alimi w (imim2i anr))) ,(snd '(!! lzLiesE q w))))
		(theorem F lzTailNone ((Y C H R class) (bound x p d v a z w t q i y set)) #"T. -> lzSavedTail Y C H R mz x d"
			`(La1i (ax_mp (!! iald p (exp ,(note `(mEqTrd (Lsyl lzPlus0 ,(fst (fst 'anr))) ,(snd 'anr))
				`(Lsyl (!! lzNoNames x p v a z d w t q i y) (mpbird (Lsyl lzNoneC (iand ,refl anr))
					(Lsyl (!! lzNoneFrom q w) (Lsyl (!! lzLiesUnder p q w) ,(fst (up 2)))))))))
				(!! lzTailI p))))
		(theorem F lzPlusUnder ((P K R class)) #"(pNat P /\ pNat K) /\ pAdd P (ms K) = R -> paLT P R" (proof (by lia :cert ((0 1)))))
		(theorem F lzNamesSame ((Y C H X P Q D class)) #"P = Q -> (sx_ind (lz_repRule Y C H) (lz_mNames X P D) <-> sx_ind (lz_repRule Y C H) (lz_mNames X Q D))" (proof (by congr)))
		(theorem F lzSameNot ((A B class)) #"A = B -> (~ A = mz <-> ~ B = mz)" (proof (by congr)))
		(theorem F lzTailMore ((Y C H R class) (bound x p d k v a z w t q i y x1 z1 p2 set)) #"pNat k -> lzSavedTail Y C H R k x d -> lzSavedTail Y C H R (ms k) x d"
			(let ((nat-p (fst (fst (at 4 3)))))
				`(exp (Lsyl (!! lzTailI p) (exp (!! iald p (exp
					(Lsyl (!! lzMoreNames x p d v a z w t q i y x1 z1) (iand
						(Lsyl (!! lzLiesAt p w) (iand ,(fst (at 3 2)) (iand ,(fst 'anr) (Lsyl lzPlusUnder (iand (iand ,(fst (fst 'anr)) ,(up 3)) ,(snd 'anr))))))
						(!! opsUse p2 (La1i smMsSet) (mpbid (Lsyl lzNamesSame anr)
							(Lmpd (iand (iand (Lsyl lzSucNat (iand ,nat-p anr)) (mpbird (Lsyl lzSameNot anr) (Lsyl pPeano1 ,nat-p)))
									(mEqTrd (Lsyl lzPlusS (iand (iand ,nat-p ,(up 4)) anr)) ,(snd (at 4 3))))
								(Lsyl (!! eal p2) (Lmpd ,(at 4 2) (Lsyl (!! lzTailE p2) ,(at 4 1))))))))))))))))
		(theorem F lzTailAll ((Y C H R K class) (bound x d j k p v a z w t q i y x1 z1 p2 set)) #"pNat K -> lzSavedTail Y C H R K x d"
			'(!! interpInd j k lzTailC lzTailC lzTailC lzTailC (ax_mp tru (!! lzTailNone x p d v a z w t q i y)) (!! lzTailMore x p d k v a z w t q i y x1 z1 p2)))
		(theorem F lzNamesAll ((Y C H R class) (bound x d j k p v a z w t q i y x1 z1 p2 k2 set))
			#"(pNat R /\ ~ R = mz) /\ lz_lies Y C H x R d -> sx_ind (lz_repRule Y C H) (lz_mNames x u1 d)"
			(let ((nat-k `(Lsyl indNatCv ,(fst (snd 'anl)))))
				`(Lmpd (Lsyl word_splitNat ,(fst 'anl)) (eord (exp (sylc absurd ,(snd (fst 'anl)) anr))
					(!! opsElim k2 (exp (!! opsUse p (La1i ,(num 1)) (mpbid (Lsyl lzNamesSame anr)
						(Lmpd (iand (iand (Lsyl lzOneNat anr) (mpbird (Lsyl lzSameNot anr) (La1i ,(ne 1 0))))
								(mEqTrd (Lsyl lzPlus1 (iand ,nat-k anr)) (opsSym ,(snd (snd 'anl)))))
							(Lsyl (!! eal p) (Lmpd (iand ,(snd (up 2)) ,(fst (fst (up 2))))
								(Lsyl (!! lzTailE p) (Lsyl (!! lzTailAll x d j k p v a z w t q i y x1 z1 p2) ,nat-k)))))))))))))

		# -- The continuation
		(theorem F lzContRow ((C H I T class) (bound x c q b d k z f u set))
			(flat #"E. x E. c E. q (
				(lz_word H x lz_isCont /\ (lz_slot H x mz c /\ lz_code C q c)) /\ (
					(q = lz_atEnd /\ T = lz_mCont x mz) \/
					E. b E. d ((q = lz_ofBlock b (lz_wants d) /\ T = lz_mCont x (pr b d)) /\ lz_mNames x u1 d e. I) \/
					E. k E. z ((q = lz_atRun /\ T = lz_mCont x (pr lm_kRun k)) /\ (lz_slot H x u1 z /\ lz_mCont z k e. I)) \/
					E. f E. k E. u E. z ((q = lz_atThen /\ T = lz_mCont x (pr (lm_kThen f) k)) /\
						((lz_slot H x u1 u /\ lz_mValue u f e. I) /\ (lz_slot H x u2 z /\ lz_mCont z k e. I))))) ->
				lz_contRow C H I T") 'Lid)
		(theorem F lzFrameMade ((Y C H class) (bound x c q b d k z f u i y x1 set))
			(flat #"((lz_word H x lz_isCont /\ (lz_slot H x mz c /\ lz_code C q c)) /\ q = lz_ofBlock b (lz_wants d)) /\ sx_ind (lz_repRule Y C H) (lz_mNames x u1 d) ->
				lz_cont Y C H x (pr b d)")
			(let ((base (up 3)))
				`(Lmpd (La1i (xSetP ,(num 2) (xSetP ,V (xSetP ,V ,V)))) (Lmpd anr
					(!! sx_indI1c x1 y (exp (exp (!! iald i (exp (Lsyl (bi2i lzRowAt) (orrd (orld (Lsyl (!! lzContRow x c q b d k z f u)
						,(ex '(x c q) `(iand ,(fst (fst base)) ,(dis 1 4 (ex '(b d)
							`(iand (iand ,(snd (fst base)) ,(at 3 2)) (Lsyl sktMem (iand ,(at 3 1) ,(at 3 3)))))))))))))))))))))
		(theorem F lzSavedCodeInE ((C H X P B class) (bound a set)) #"lz_codeIn C H X P B -> E. a (lz_slot H X P a /\ lz_code C B a)" 'Lid)
		(theorem F lzCodeSame ((C H X A P Q class)) #"P = Q -> (lz_slot H X mz A /\ lz_code C P A <-> lz_slot H X mz A /\ lz_code C Q A)" (proof (by congr)))
		(define (frame x b d r)
			(str "((pNat " r " /\\ ~ " r " = mz) /\\ lz_lies Y C H " x " " r " " d ") /\\ (lz_word H " x " lz_isCont /\\ lz_codeIn C H " x " mz (lz_ofBlock " b
				" (lz_wants " d "))) -> lz_cont Y C H " x " (pr " b " " d ")"))
		(theorem F lzFrameOf ((Y C H class) (r set) (bound x b d c q k z f u i y x1 j p v a w t z1 p2 k2 set)) (frame "x" "b" "d" "r")
			(uses '(c) `(Lsyl (!! lzSavedCodeInE c) ,(snd 'anr))
				`(!! opsUse q (La1i (xSetP ,(num 0) (xSetP ,V (lzWantsSet ,V))))
					(Lsyl (!! lzFrameMade x c q b d k z f u i y x1) (iand
						(iand (iand ,(fst (snd (up 2))) (mpbird (Lsyl lzCodeSame anr) ,(at 2 1))) anr)
						(Lsyl (!! lzNamesAll x d j k p v a z w t q i y x1 z1 p2 k2) ,(fst (up 2))))))))
		(theorem F lzSavedFrameC ((Y C H class) (x b d r x1 b1 d1 set)) (str "x1 = x /\\ (b1 = b /\\ d1 = d) -> ((" (frame "x1" "b1" "d1" "r") ") <-> (" (frame "x" "b" "d" "r") "))")
			(proof (by congr)))
		(theorem F pub lz_savedIs ((Y C H class) (x b d r set)) (frame "x" "b" "d" "r")
			`(ax_mp tru ,(wits `((x1 ,V) (b1 ,V) (d1 ,V))
				`(mpbid (Lsyl lzSavedFrameC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (La1i (!! lzFrameOf x1 b1 d1 c1 q1 k1 z1 f1 u1 i1 y1 x2 j1 p1 v1 a1 w1 t1 z2 p2 k2))))))

		# -- What the frame takes
		(def F lz_noBits ((W class) (dummy b t k x set)) wff #"A. b A. t A. k A. x (pr b (pr t k) e. W -> ~ pr x (yb_bv u1) e. t)")
		(def F lz_frameCode ((P C W B R E class) (dummy t k set)) wff
			#"A. t A. k (pr B (pr t k) e. W -> pr (lz_ofBlock B t) R e. C) /\ skv_is P R (pr lz_sig E)")
		(def F lz_savesAll ((A R class) (dummy p x set)) wff
			(flat #"((pNat R /\ paLT R word_mod64) /\ ~ R = mz) /\ (A. p A. x (pr p x e. A -> (pNat p /\ ~ p = mz) /\ paLT p R) /\
				A. p ((pNat p /\ ~ p = mz) /\ paLT p R -> E. x pr p x e. A))"))
		(theorem F lzNoBitsAt ((W class) (bound b t k x set)) #"lz_noBits W -> pr b (pr t k) e. W -> ~ pr x (yb_bv u1) e. t" (all-of '(b t k x) 'Lid))
		(theorem F lzNoBitC ((W B T K X B2 T2 K2 X2 class))
			#"B = B2 /\ (T = T2 /\ (K = K2 /\ X = X2)) -> ((pr B (pr T K) e. W -> ~ pr X (yb_bv u1) e. T) <-> (pr B2 (pr T2 K2) e. W -> ~ pr X2 (yb_bv u1) e. T2))"
			(proof (by congr)))
		(theorem F lzNoBitsUse ((W B T K class) (p set) (bound b t k x set) (hB #"xSet B") (hT #"xSet T") (hK #"xSet K"))
			#"lz_noBits W -> pr B (pr T K) e. W -> ~ pr p (yb_bv u1) e. T"
			(wits `((b hB) (t hT) (k hK) (x ,V)) `(mpbid (Lsyl lzNoBitC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) (Lsyl (!! lzNoBitsAt b t k x) ,(up 4)))))
		(theorem F lzSavedArgsSame ((G A B class)) #"A = B -> (xSet (yb_args G A) <-> xSet (yb_args G B))" (proof (by congr)))
		(theorem F lzSavedArgsSet ((A class) (g set) (bound a set) (hA #"xSet A")) #"xSet (yb_args g A)"
			'(ax_mp tru (!! opsUse a (La1i hA) (mpbid (Lsyl lzSavedArgsSame anr) (La1i yl_argsSet)))))
		(def F local lzNoFirst ((A class) (dummy x set)) wff #"~ E. x pr mz x e. A")
		(theorem F lzNoFirstE ((A class) (bound x set)) #"lzNoFirst A -> ~ E. x pr mz x e. A" 'Lid)
		(theorem F lzResumeThere ((D V class) (x u set)) #"~ x = mz -> (pr x u e. ll_resume D V <-> pr x u e. D)" 'lzSetThere)
		(theorem F lzHasFrameE ((W B D A class) (bound k set))
			#"lz_hasFrame W B D A -> (yb_argsOk D A /\ lzNoFirst A) /\ E. k ll_enters W B (ll_resume (yb_args D A) mz) k" 'Lid)
		(theorem F lzEntersE ((W B D K class)) #"ll_enters W B D K -> pNat B /\ pr B (pr (yb_types D) K) e. W" 'Lid)
		(theorem F lzArgsOkE ((G A class) (bound i x y v set))
			#"yb_argsOk G A -> A. i A. x (pr i x e. A -> E. v pr x v e. G) /\ A. i A. x A. y (pr i x e. A -> pr i y e. A -> x = y)" 'Lid)
		(theorem F lzNotFirst ((A class) (p x1 set) (bound x set)) #"lzNoFirst A /\ pr p x1 e. A -> ~ p = mz"
			`(Lsyl inot (exp (sylc absurd (Lsyl (!! lzNoFirstE x) ,(fst 'anl)) ,(put-as 'x V `(mpbird (Lsyl skrElL ,(cong2 `(opsSym ,(snd 'anl)) 'anr)) ,(snd (fst 'anl))))))))
		(define kept-text #"(lz_noBits W /\ lz_hasFrame W B d D) /\ ")
		(theorem F lzArgIn ((G D class) (p x v set) (bound y set)) #"pr p x e. D /\ pr x v e. G -> pr p v e. yb_args G D"
			`(Lsyl (bi2i (!! skvArgsAt y)) ,(put-as 'y V `(iand
				(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) ,(fst 'anl)) (mpbird (Lsyl skrElL (Lsyl xEq1 anr)) ,(snd 'anl))))))
		(theorem F lzNotBit ((W B D class) (d p x w t v set) (bound x1 k b1 t1 k1 x2 y a set) (hB #"xSet B") (hD #"xSet D"))
			(str kept-text #"((pr p x e. D /\ pr x w e. d) /\ w = pr t v) -> ~ t = yb_bv u1")
			(let ((has (λ (d) (fst (up d)))) (row (λ (d) (snd (up d)))))
				`(Lsyl inot (exp ,(uses '(k) (snd `(Lsyl (!! lzHasFrameE k) ,(snd (has 1))))
					`(sylc absurd
						(Lmpd (Lsyl anr (Lsyl lzEntersE anr)) (Lsyl (!! lzNoBitsUse b1 t1 k1 x2 hB (lzWantsSet (!! lzSavedArgsSet a hD)) ,V) ,(fst (has 2))))
						(mpbid (Lsyl skrElL (Lsyl xEq2 ,(at 2 1)))
							(Lsyl (bi2i (!! skvTypesAt x1)) ,(put-as 'x1 V
								`(mpbird (Lsyl skrElL (Lsyl xEq2 (mEqTrd (Lsyl xEq2 anr) (opsSym ,(snd (row 3))))))
									(mpbird (Lsyl lzResumeThere (Lsyl (!! lzNotFirst x1) (iand ,(snd (fst `(Lsyl (!! lzHasFrameE k) ,(snd (has 3))))) ,(fst (fst (row 3))))))
										(Lsyl (!! lzArgIn y) ,(fst (row 3))))))))))))))
		# a rule about the sets p, x, .. from RULE about bound ones
		(theorem F lzArgValueC ((G A P X P2 X2 class) (bound v set)) #"P = P2 /\ X = X2 -> ((pr P X e. A -> E. v pr X v e. G) <-> (pr P2 X2 e. A -> E. v pr X2 v e. G))" (proof (by congr)))
		(theorem F lzArgValue ((G A class) (p x set) (bound i x1 y v set)) #"yb_argsOk G A -> pr p x e. A -> E. v pr x v e. G"
			(wits `((i ,V) (x1 ,V)) `(mpbid (Lsyl (!! lzArgValueC v) (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal x1) (Lsyl (!! eal i) (Lsyl ,(fst '(!! lzArgsOkE i x1 y v)) ,(up 2)))))))
		(theorem F lzArgSameC ((A P X Y P2 X2 Y2 class)) #"P = P2 /\ (X = X2 /\ Y = Y2) -> ((pr P X e. A -> pr P Y e. A -> X = Y) <-> (pr P2 X2 e. A -> pr P2 Y2 e. A -> X2 = Y2))" (proof (by congr)))
		(theorem F lzArgSame ((G A class) (p x y set) (bound i x1 y1 v set)) #"yb_argsOk G A -> pr p x e. A -> pr p y e. A -> x = y"
			(wits `((i ,V) (x1 ,V) (y1 ,V)) `(mpbid (Lsyl lzArgSameC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (!! eal y1) (Lsyl (!! eal x1) (Lsyl (!! eal i) (Lsyl ,(snd '(!! lzArgsOkE i x1 y1 v)) ,(up 3))))))))
		(def F local lzSavedHasOne ((D X class) (dummy t v set)) wff #"E. t E. v lzOne D X t v")
		(theorem F lzSavedHasOneE ((D X class) (bound t v set)) #"lzSavedHasOne D X -> E. t E. v lzOne D X t v" 'Lid)
		(theorem F lzSavedHasOneC ((D X W X2 W2 class)) #"X = X2 /\ W = W2 -> ((pr X W e. D -> lzSavedHasOne D X) <-> (pr X2 W2 e. D -> lzSavedHasOne D X2))" (proof (by congr)))
		(theorem F lzSingleOf ((D class) (x w set) (bound x1 w1 t v set)) #"lz_single D -> pr x w e. D -> lzSavedHasOne D x"
			(wits `((x1 ,V) (w1 ,V)) `(mpbid (Lsyl lzSavedHasOneC (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal w1) (Lsyl (!! eal x1) (Lsyl (!! lzSingleE x1 w1 t v) ,(up 2)))))))
		(define (typed store) (str "(t = ll_value /\\ lz_rep Y C " store " z v \\/ (t = ll_env /\\ lz_env Y C " store " z v \\/ t = ll_cont /\\ lz_cont Y C " store " z v))"))
		(theorem F lzNameOpen ((Y C H G class) (x t v set) (bound z set))
			(str #"lz_nameIs Y C H G x t v -> (t = yb_bv u1 /\ skv_is G (lz_free x) (pr t v)) \/ E. z (skv_is G (lz_free x) (pr yo_any z) /\ " (typed "H") ")") 'Lid)
		(define from-text #"((lz_noBits W /\ lz_hasFrame W B d D) /\ lz_named Y C H d N G)")
		(define frame-sets '((hB #"xSet B") (hD #"xSet D")))
		(define spare '(w0 i0 x2 y0 v0 x3 k0 b0 t0 k2 x4 y2 a0))
		(define good-text (str #"E. t E. v E. z ((lzOne D X t v /\ paLT X N) /\ (skv_is G (lz_free X) (pr yo_any z) /\ " (typed "H") "))"))
		(def F local lzGood ((Y C H G D X N class) (dummy t v z set)) wff good-text)
		(theorem F lzGoodI ((Y C H G D X N class) (bound t v z set)) (str good-text " -> lzGood Y C H G D X N") 'Lid)
		(theorem F lzGoodE ((Y C H G D X N class) (bound t v z set)) (str "lzGood Y C H G D X N -> " good-text) 'Lid)
		(theorem F lzSavedArgAt ((Y C H G N W B D class) (d p x set) (bound t v z w0 i0 x2 y0 v0 x3 k0 b0 t0 k2 x4 y2 a0 set) (hB #"xSet B") (hD #"xSet D"))
			(str from-text #" /\ pr p x e. D -> lzGood Y C H G d x N")
			(let ((kept (λ (d) (fst (fst (up d))))) (named (λ (d) (snd (fst (up d))))) (row (λ (d) (snd (up d)))))
				(uses '(w0) `(Lmpd ,(row 0) (Lsyl (!! lzArgValue i0 x2 y0 w0) ,(fst (fst `(Lsyl (!! lzHasFrameE k0) ,(snd (kept 0)))))))
					(uses '(t v) `(Lsyl (!! lzSavedHasOneE t v) (Lmpd anr (Lsyl (!! lzSingleOf x2 v0 t0 y0) (Lsyl lzNamedOnce ,(named 1)))))
						(note `(mpbid (Lsyl (!! lzOneE w0) anr) ,(at 2 1))
							(note `(Lsyl lz_namedAt (iand ,(named 3) (mpbid (Lsyl skrElL (Lsyl xEq2 anr)) ,(at 3 1))))
								(split-ex `(Lsyl (!! lzNameOpen z) ,(snd 'anr))
									`(sylc absurd (Lsyl (!! lzNotBit x3 k0 b0 t0 k2 x4 y2 a0 hB hD) (iand ,(kept 5) (iand (iand ,(row 5) ,(at 5 1)) ,(at 5 3)))) ,(fst 'anr))
									'(z) `(Lsyl (!! lzGoodI t v z) ,(ex '(t v z) `(iand (iand ,(at 5 2) ,(fst (at 5 4))) anr))))))))))
		(def F local lzHasAny ((G X class) (dummy z set)) wff #"E. z skv_is G (lz_free X) (pr yo_any z)")
		(theorem F lzHasAnyI ((G X class) (bound z set)) #"E. z skv_is G (lz_free X) (pr yo_any z) -> lzHasAny G X" 'Lid)
		(theorem F lzAbleI ((A G N R class) (bound p x set))
			#"A. p A. x (pr p x e. A -> ((pNat p /\ ~ p = mz) /\ paLT p R) /\ (paLT x N /\ lzHasAny G x)) -> lz_fillable A G N R" 'Lid)
		(theorem F lzTakesE ((A R class) (bound p x set)) (flat #"lz_savesAll A R -> ((pNat R /\ paLT R word_mod64) /\ ~ R = mz) /\
			(A. p A. x (pr p x e. A -> (pNat p /\ ~ p = mz) /\ paLT p R) /\ A. p ((pNat p /\ ~ p = mz) /\ paLT p R -> E. x pr p x e. A))") 'Lid)
		(theorem F lzTakesSize ((A R class) (bound p x set)) #"lz_savesAll A R -> (pNat R /\ paLT R word_mod64) /\ ~ R = mz" '(Lsyl anl (!! lzTakesE p x)))
		(theorem F lzTakesFrom ((A R class) (bound p x set)) #"lz_savesAll A R -> pr p x e. A -> (pNat p /\ ~ p = mz) /\ paLT p R"
			`(Lsyl (!! eal x) (Lsyl (!! eal p) (Lsyl anl anr))))
		(theorem F lzTakesEach ((A R class) (bound p x set)) #"lz_savesAll A R -> (pNat p /\ ~ p = mz) /\ paLT p R -> E. x pr p x e. A"
			`(Lsyl (!! eal p) (Lsyl anr anr)))
		(theorem F lzFillableOf ((Y C H G E N W B D R class) (d set) (bound p x t v z w0 i0 x2 y0 v0 x3 k0 b0 t0 k2 x4 y2 a0 set) (hB #"xSet B") (hD #"xSet D"))
			(str from-text #" /\ (lz_savesAll D R /\ lz_keeps G E N) -> lz_fillable D E N R")
			`(Lsyl (!! lzAbleI p x) (!! iald p (!! iald x (exp ,(uses '(t v z) `(Lsyl (!! lzGoodE t v z) (Lsyl (!! lzSavedArgAt t v z ,@spare hB hD) (iand ,(fst (up 1)) anr)))
				`(iand (Lmpd ,(at 2 1) (Lsyl (!! lzTakesFrom p x) ,(fst (snd (up 2)))))
					(iand ,(snd (fst 'anr)) (Lsyl (!! lzHasAnyI z) ,(ex '(z) `(Lsyl (lzKeepsAt ,V ,(pS ANY V)) (iand (iand ,(snd (snd (up 2))) ,(snd (fst 'anr))) ,(fst (snd 'anr))))))))))))))
		(theorem F lzSavedArgsOne ((G A class) (p x t v set) (bound u y i x1 y1 v1 y3 set))
			#"(yb_argsOk G A /\ pr p x e. A) /\ lzOne G x t v -> lzOne (yb_args G A) p t v"
			(let ((one (λ (d) `(Lsyl (!! lzOneE u) ,(snd (up d))))) (at-p (λ (d) (snd (fst (up d))))))
				`(Lsyl (!! lzOneI u) (!! iald u (ibid
					(exp ,(uses '(y) '(Lsyl (bi1i (!! skvArgsAt y)) anr)
						`(mpbid ,(one 2) (mpbird (Lsyl skrElL (Lsyl xEq1 (Lmpd ,(fst 'anr) (Lmpd ,(at-p 2) (Lsyl (!! lzArgSame i x1 y1 v1) ,(fst (fst (up 2)))))))) ,(snd 'anr)))))
					(exp (Lsyl (!! lzArgIn y3) (iand ,(at-p 1) (mpbird ,(one 1) anr)))))))))
		(theorem F lzFirstOne ((D X T V class)) #"lzOne D X T V -> lzFirst D X T V" 'Lid)
		(theorem F lzTypedGrows ((Y C K H class) (t v z set)) (str "lz_grows K H -> " (typed "K") " -> " (typed "H"))
			'(orimd (anim2d lz_repKeep) (orimd (anim2d lz_envKeep) (anim2d lz_contKeep))))
		(theorem F lzSavedPutE ((A G S class) (bound p x z set)) #"lz_slotsPut A G S -> pr p x e. A -> E. z (skv_is G (lz_free x) (pr yo_any z) /\ skv_is S p z)" (all-of '(p x) 'Lid))
		(theorem F lzAnySame ((G N class) (y z set) (bound w set)) #"skv_is G N (pr yo_any y) /\ skv_is G N (pr yo_any z) -> y = z"
			`(!! opsUse w (La1i ,(pS ANY V))
				(Lsyl anr (xInjD ,ANY ,V ,ANY ,V (mEqTrd
					(opsSym (Lsyl skv_only (iand ,(fst (up 1)) (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl skv_val ,(snd (up 1))))))) anr)))))
		(theorem F lzLiesOneI ((Y C H X D P class) (bound t v set)) #"E. t E. v (lzFirst D P t v /\ lz_typedIn Y C H X P t v) -> lzLiesOne Y C H X D P" 'Lid)
		(theorem F lzLiesI ((Y C H X R D class) (bound p w set))
			#"A. p ((pNat p /\ ~ p = mz) /\ paLT p R -> lzLiesOne Y C H X D p) /\ A. p A. w (pr p w e. D -> pNat p /\ paLT p R) -> lz_lies Y C H X R D" 'Lid)
		(theorem F lzTypedInI ((Y C H X P class) (t v set) (bound z set)) (str "E. z (lz_slot H X P z /\\ " (typed "H") ") -> lz_typedIn Y C H X P t v") 'Lid)
		(theorem F lzLiesOf ((Y C H K G E N W B D R S J class) (o d set) (bound p x t v z z3 w w0 i0 x2 y0 v0 x3 k0 b0 t0 k2 x4 y2 a0 set) (hB #"xSet B") (hD #"xSet D"))
			(str "((((lz_noBits W /\\ lz_hasFrame W B d D) /\\ lz_named Y C K d N G) /\\ (lz_savesAll D R /\\ lz_keeps G E N)) /\\ "
				"((lz_grows K H /\\ skv_obj H o R u8 S J) /\\ lz_slotsPut D E S)) -> lz_lies Y C H (yo_ofObj o) R (yb_args d D)")
			(let* ((b (λ (d . path) (apply pth (cons (up d) path)))) (from (λ (d) (b d 'anl 'anl))) (takes (λ (d) (b d 'anl 'anr 'anl))) (keeps (λ (d) (b d 'anl 'anr 'anr)))
					(ok (λ (d) (fst (fst `(Lsyl (!! lzHasFrameE k0) ,(snd (fst (from d)))))))) (good (at 4 3)) (z-is (fst (snd good))))
				`(Lsyl (!! lzLiesI p w) (iand
					(!! iald p (exp ,(uses '(x) `(Lmpd anr (Lsyl (!! lzTakesEach p x) ,(takes 1)))
						(uses '(t v z) `(Lsyl (!! lzGoodE t v z) (Lsyl (!! lzSavedArgAt t v z ,@spare hB hD) (iand ,(from 2) anr)))
							(uses '(z3) `(Lmpd ,(at 3 2) (Lsyl (!! lzSavedPutE p x z3) ,(b 3 'anr 'anr)))
								`(Lsyl (!! lzLiesOneI t v) ,(ex '(t v) `(iand
									(Lsyl lzFirstOne (Lsyl (!! lzSavedArgsOne w0 y0 i0 x2 y2 v0 x4) (iand (iand ,(ok 4) ,(at 4 2)) ,(fst (fst good)))))
									(Lsyl (!! lzTypedInI z) ,(ex '(z) `(iand
										(Lsyl lz_objectSlot (iand ,(b 4 'anr 'anl 'anr) (iand ,(snd (at 4 1))
											(mpbid (Lsyl lzIsBoth (iand ,refl (Lsyl (!! lzAnySame w0) (iand ,(fst 'anr)
													(Lsyl (lzKeepsAt ,V ,(pS ANY V)) (iand (iand ,(keeps 4) ,(snd (fst good))) ,z-is))))))
												,(snd 'anr)))))
										(Lmpd ,(snd (snd good)) (Lsyl lzTypedGrows ,(b 4 'anr 'anl 'anl))))))))))))))
					(!! iald p (!! iald w (exp ,(uses '(x) '(Lsyl (bi1i (!! skvArgsAt x)) anr)
						(note `(Lmpd ,(fst 'anr) (Lsyl (!! lzTakesFrom p x) ,(takes 2))) `(iand ,(fst (fst 'anr)) ,(snd 'anr)))))))))))

		# -- The run
		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_frameStep '(s e t d x b a j) (step-of "yb_let x (ll_frame b a) j" "lz_frameTo W t d x b a j")))))
		(define F (fold (over-classes '(Y C H)) F (list (list 'lz_savedIs '(x b d r) (frame "x" "b" "d" "r")))))
		(theorem F lzFrameToE ((W T D N B A K class)) #"lz_frameTo W T D N B A K -> lz_hasFrame W B D A /\ T = ll_run (yb_set D N (pr ll_cont (pr B (yb_args D A)))) K" 'Lid)
		(theorem F lzSavedContWord () #"pNat lz_isCont /\ paLT lz_isCont word_mod64" (proof (by lia)))
		(theorem F lzSomeSlot ((R class)) #"pNat R /\ ~ R = mz -> paLT mz R"
			'(Lmpd anr (Lsyl ordNonzero anl)))
		(theorem F lzMakingSame ((K H R S S2 D class) (o set)) #"S = S2 -> (lz_making K H R S D o <-> lz_making K H R S2 D o)" (proof (by congr)))
		(theorem F lzSavedWholeSame ((R B S S2 D class)) #"S = S2 -> (lz_whole R B S D <-> lz_whole R B S2 D)" (proof (by congr)))
		(theorem F lzIsSame ((S S2 P X class)) #"S = S2 -> (skv_is S P X <-> skv_is S2 P X)" (proof (by congr)))
		(theorem F lzIsAt ((S P X X2 class)) #"X = X2 -> (skv_is S P X <-> skv_is S P X2)" (proof (by congr)))
		(theorem F lzFromWhole ((R D S T class) (bound z set)) #"lz_fromSlots R D S T -> lz_whole R u8 S D -> lz_whole R u8 T D" '(Lsyl anr (!! lzFromE z)))
		(theorem F lzFromZero ((R D S T Z class) (bound z set) (hZ #"xSet Z")) #"lz_fromSlots R D S T /\ skv_is S mz Z -> skv_is T mz Z"
			`(!! opsUse z (La1i hZ) (mpbid (Lsyl lzIsAt anr) (Lmpd (mpbird (Lsyl lzIsAt anr) ,(snd 'anl)) (Lsyl (!! eal z) ,(fst (fst 'anl)))))))
		(theorem F lzCodeInC ((C H X P B A A2 class)) #"A = A2 -> (lz_slot H X P A /\ lz_code C B A <-> lz_slot H X P A2 /\ lz_code C B A2)" (proof (by congr)))
		(theorem F lzSavedCodeInI ((C H X P B A class) (bound a set) (hA #"xSet A")) #"lz_slot H X P A /\ lz_code C B A -> lz_codeIn C H X P B"
			`(!! opsUse a (La1i hA) (Lsyl (!! iex a) (mpbird (Lsyl lzCodeInC anr) anl))))
		(theorem F lzFrameCodeE ((P C W B R E class) (bound t k set))
			#"lz_frameCode P C W B R E -> A. t A. k (pr B (pr t k) e. W -> pr (lz_ofBlock B t) R e. C) /\ skv_is P R (pr lz_sig E)" 'Lid)
		(theorem F lzFrameSig ((P C W B R E class) (bound t k set)) #"lz_frameCode P C W B R E -> skv_is P R (pr lz_sig E)" '(Lsyl anr (!! lzFrameCodeE t k)))
		(theorem F lzFrameCodeC ((C W B R T T2 K K2 class)) #"T = T2 /\ K = K2 -> ((pr B (pr T K) e. W -> pr (lz_ofBlock B T) R e. C) <-> (pr B (pr T2 K2) e. W -> pr (lz_ofBlock B T2) R e. C))"
			(proof (by congr)))
		(theorem F lzFrameCodeAt ((P C W B R E D class) (d set) (bound k t k1 a set) (hD #"xSet D"))
			#"lz_frameCode P C W B R E /\ lz_hasFrame W B d D -> pr (lz_ofBlock B (lz_wants (yb_args d D))) R e. C"
			(uses '(k) (snd '(Lsyl (!! lzHasFrameE k) anr))
				`(Lmpd (Lsyl anr (Lsyl lzEntersE anr)) (!! opsUse t (La1i (lzWantsSet (!! lzSavedArgsSet a hD))) (!! opsUse k1 (La1i ,V)
					(mpbid (Lsyl lzFrameCodeC (iand ,(at 2 1) anr)) (Lsyl (!! eal k1) (Lsyl (!! eal t) ,(fst (fst (up 3)))))))))))
		(define frame-spare '(w0 i0 x2 y0 v0 x3 k0 b0 t0 k2 x4 y2 a0))
		(theorem F pub lz_frameRuns ((U I T A O W P Y C L N S M Z B D R V E K F J class)
				(hN #"xSet N") (hS #"xSet S") (hM #"xSet M") (hZ #"xSet Z") (hB #"xSet B") (hD #"xSet D") (hR #"xSet R") (hV #"xSet V")
				(hE #"xSet E") (hK #"xSet K") (hF #"xSet F") (hJ #"xSet J"))
			(flat #"((lz_inBody U I T A O W P Y C L N /\ lz_cutAt P N S M Z (lz_tag N lz_isCont (lz_setCode N R J))) /\
					((lz_noBits W /\ lz_frameCode P C W B R E) /\ (lz_savesAll D V /\ lz_fills (lz_free N) D (lz_nameIt N F) u1 J))) /\
					lz_runs U I T P (lz_sim U P Y C L) Y C L (ms N) (yb_set S N yo_any) K F ->
				lz_runs U I T P (lz_sim U P Y C L) Y C L N S (yb_let N (ll_frame B D) K) (lz_new N V M Z)")
			(let*
				# P of the premises and the state of the relation, with D facts behind them
				((of (λ (d . path) `(Lsyl ,(apply pth path) ,(up d)))) (part (λ (base) (λ (d . path) (apply of (append (cons d base) path)))))
					(body (part '(anl anl anl anl))) (cut (part '(anl anl anl anr))) (bits (part '(anl anl anr anl anl))) (code (part '(anl anl anr anl anr)))
					(takes (part '(anl anl anr anr anl))) (fills (part '(anl anl anr anr anr)))
					(nat (λ (d) (body d 'anr 'anl))) (world (λ (d) (of d 'anr 'anl))) (named (λ (d) (of d 'anr 'anr 'anl))) (rt (λ (d) (of d 'anr 'anr 'anr 'anl)))
					(typed (λ (d) (of d 'anr 'anr 'anr 'anr)))
					(sized (λ (d) `(Lsyl (!! lzTakesSize p x) ,(takes d)))) (size (λ (d) (fst (sized d)))) (size-nat (λ (d) (fst (size d)))) (some (λ (d) `(iand ,(size-nat d) ,(snd (sized d)))))
					(any-object (pS ANY object)) (args-set '(!! lzSavedArgsSet a1 hD)) (cont-value `(xSetP hB ,args-set)) (code-set (pS (num 0) sig-set 'hR))
					# the steps, each 1 fact: 3 the dialect, 4 the cut, 5 the code, 6 the slots as a set, 7 the names, 8 the new name
					(to (λ (d) `(Lsyl lzFrameToE ,(snd (at d 3))))) (new (λ (d . path) (apply pth (cons (at d 4) path))))
					(keep-5 (λ (d) (snd (at d 5)))) (made-7 (λ (d) (fst (fst (at d 7))))) (keep-7 (λ (d) (snd (fst (at d 7))))) (then (λ (p q) `(Lsyl lz_carriesTrans (iand ,p ,q))))
					(from (λ (d) `(iand (iand ,(bits d) ,(fst (to d))) ,(named d))))
					(keeps (λ (d carries) `(Lsyl lzKeepsTrans (iand ,(new d 'anr 'anr) (Lsyl lzCarriesKeeps ,carries)))))
					(stored (λ (d) `(iand ,(from d) (iand ,(takes d) ,(keeps d (keep-5 d)))))))
				`(!! iald h (!! iald m (!! iald z (!! iald e (!! iald d (!! iald g (exp
					(!! lzBySeen d g s e1 t1 h1 y ,(pS (num 5) 'hN (pS (num 15) (num 4) 'hB 'hD) 'hK) ,(body 0 'anl 'anl)
						,(note `(Lsyl (lz_frameStepAt ,V ,V ,V ,V hN hB hD hK) (iand ,(snd 'anl) anr))
							`(!! lz_newRun o1 i1 d1 f1 ,V hN hV hM hZ hS ,(set-code-set 'hR 'hJ) (ax_mp (ax_mp lzSavedContWord anl) lzWordSet) ,V
								(iand (iand ,(typed 3) ,(rt 3)) (iand (iand ,(nat 3) (iand ,(size-nat 3) (Lsyl skxBits ,(size 3)))) (La1i lzSavedContWord)))
								,(cut 3 'anl)
								(iand ,(cut 3 'anr) ,(body 3 'anr 'anr))
								(Lsyl (!! lzTakes s e1 t1 g) (iand (iand ,(body 4 'anl 'anl) ,(at 4 2)) (iand ,(fst (at 4 3))
									(mpbird (Lsyl lzRunFrom ,(snd (to 4)))
										(!! lz_codeRun h2 f2 ,V hN hR ,sig-set hE hJ
											(iand (iand ,(new 4 'anr 'anl 'anl) ,(new 4 'anl 'anl)) (iand ,(nat 4) (iand (Lsyl (!! lzFrameSig t2 k3) ,(code 4)) (Lsyl lzSomeSlot ,(some 4)))))
											(!! opsUse s1 ,(pth (fst (at 5 5)) 'anr 'anl 'anr 'anr 'anl)
												(!! lz_fillRun h3 s3 f3 ,V hN ,V ,(name-it-set 'hF) hJ
													(iand
														(iand (iand (Lsyl (lzCarriesOne ,any-object) (iand ,(keep-5 6) ,(new 6 'anr 'anl 'anl))) (mpbird (Lsyl lzMakingSame anr) ,(fst (at 6 5))))
															(iand ,(nat 6) ,(size 6)))
														(iand (Lsyl (!! lzFillableOf p x t v z1 ,@frame-spare hB hD) ,(stored 6)) ,(fills 6)))
													(!! lz_nameRun f4 ,V hN ,object hF
														(iand (Lsyl (lzCarriesOne ,any-object) (iand ,(then (keep-5 7) (keep-7 7)) ,(new 7 'anr 'anl 'anl))) ,(nat 7))
														,(note
															`(Lsyl lz_madeWorld (iand (iand ,(world 8) ,(made-7 8))
																(Lmpd
																	(mpbird (Lsyl lzSavedWholeSame ,(at 8 6)) (Lsyl (lz_wholeSet ,(num 0) ,code-set) (Lsyl lz_wholeNew (iand ,(size-nat 8) ,(new 8 'anl 'anr 'anr)))))
																	(Lsyl (!! lzFromWhole z1) ,(pth (at 8 7) 'anr 'anr)))))
															(note
																`(Lsyl (lz_savedIsAt ,object hB ,args-set hV) (iand
																	(iand ,(some 9)
																		(Lsyl (!! lzLiesOf p x t v z1 z3 w ,@frame-spare hB hD) (iand ,(stored 9)
																			(iand (iand ,(snd (at 9 9)) (Lsyl anr ,(made-7 9))) ,(pth (at 9 7) 'anr 'anl)))))
																	(iand
																		(Lsyl lz_objectWord (iand (Lsyl anr ,(made-7 9)) ,(new 9 'anl 'anr 'anl)))
																		(Lsyl (!! lzSavedCodeInI a1 ,code-set) (iand
																			(Lsyl lz_objectSlot (iand (Lsyl anr ,(made-7 9)) (iand (Lsyl lzSomeSlot ,(some 9))
																				(Lsyl (!! lzFromZero z1 ,code-set) (iand ,(pth (at 9 7) 'anr 'anr)
																					(mpbird (Lsyl lzIsSame ,(at 9 6)) (La1i (ax_mp (iani ,(num 0) ,code-set) skv_here))))))))
																			(Lsyl (!! lzCodeI q hR) (iand (Lsyl (!! lzFrameCodeAt k1 t2 k3 a1 hD) (iand ,(code 9) ,(fst (to 9)))) (La1i mEqId))))))))
																(let ((kept (then (then (keep-5 10) (keep-7 10)) (fst (at 10 8)))))
																	`(Lmpd
																		(iand ,(fst (at 10 9))
																			(Lsyl (lz_madeName ,CONT ,cont-value ,object)
																				(iand
																					(iand (iand (iand ,(named 10) ,(typed 10)) (iand ,(nat 10) ,(snd (at 10 9))))
																						(iand ,(keeps 10 kept)
																							(iand (Lsyl (lzCarriesTwo ,(pS ANY V)) (iand ,kept ,(new 10 'anr 'anl 'anr))) ,(snd (at 10 8)))))
																					(orrd (orrd (iand ,refl anr))))))
																		(Lsyl (lzRunsAt ,V ,V ,V ,V (ax_mp (iani ,V (iani hN ,(pS CONT cont-value))) skvSetSet) ,V) ,(of 10 'anl 'anr))))))))))))))
								(Lsyl (!! lzStopsHere s e1 t1 g) (iand ,(body 3 'anl 'anr) ,(at 3 2)))))))))))))))
		))
