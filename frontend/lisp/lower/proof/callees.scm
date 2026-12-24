# What `apply` finds: the kind of what is called, by its word, and the frame of the arguments
(define-library (frontend lisp lower proof callees)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY look enter)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof answers) run-to pow)
		(prefix (only (frontend lisp lower proof applied) F) frontend/lisp/lower/proof/applied:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/callees"))
		(import-unit F frontend/lisp/lower/proof/applied:F)
		(define V 'xSetS)

		# -- The kind of what is called

		(define others '("v = lm_nil" "v = lm_false" "v = lp_true" "lzASym v" "v = lp_nat m" "v = lp_neg m" "lz_aPair v" "lz_aTyped v" "v = lp_bytes m"))
		(theorem F lzNotProc ((v set) (bound m set)) (str "(" (fold (λ (a b) (str a " \\/ " b)) (car others) (cdr others)) ") /\\ lp_isProc v -> mz = u1") '(:steps (by decide)))
		# any goal at depth D where P says that v is the I-th of these
		(define (no-at d m i p) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl (!! lzNotProc ,m) (iand ,(dis i (length others) p) ,(snd (up d))))))
		(define a-prim "(pNat i /\\ (v = lm_prim i /\\ W = pAdd (pMul u8 i) (Tb1 u1)))")
		(def F local lzIsPrim ((v set) (W class) (dummy i set)) wff (str "E. i " a-prim))
		(theorem F lzIsPrimI ((v set) (W class) (bound i set)) (str a-prim " -> lzIsPrim v W") (ex '(i) 'Lid))
		(theorem F lzIsPrimE ((v set) (W class) (bound i set)) (str "lzIsPrim v W -> E. i " a-prim) 'Lid)
		(theorem F lzPrimOf ((Y W class) (v set) (bound i m set)) "lz_small Y v W /\\ lp_isProc v -> lzIsPrim v W"
			(split-ex (snd '(Lsyl (!! lzSmallE i m) anl))
				(split 'anr (no-at 2 'm 0 (fst 'anr)) (split 'anr (no-at 3 'm 1 (fst 'anr)) (no-at 3 'm 2 (fst 'anr))))
				'(i) (split (snd 'anr)
					(split 'anr `(Lsyl (!! lzIsPrimI i) (iand ,(fst (at 3 1)) anr))
						(no-at 3 'm 3(fst '(Lsyl (!! lzSymRow m) anr))))
					(split (snd 'anr) (no-at 3 'i 4 (fst 'anr)) (no-at 3 'i 5 (fst 'anr))))))
		(define kind-text #"lz_small Y v W \/ (lz_aPair v /\ W = lz_isPair) \/ (lz_aTyped v /\ W = lz_isTyped) \/
			E. s E. n ((v = lp_bytes s /\ (paLT n u8000000 /\ lz_octets H f s n)) /\ W = lz_isBytes n) \/ E. n E. b E. r E. g (v = lm_clo n b r g /\ lz_ofCount n W)")
		(theorem F lzKindRow ((Y H W class) (f v set) (bound s n b r g set)) (flat (str "lz_kind Y H f v W -> " kind-text)) 'Lid)
		(define object "(lz_storeOnce H /\\ (lz_rep Y C H f v /\\ lz_word H f W))")
		(define kind `(Lsyl (!! lzKindRow s n b r g) (Lsyl lz_repKind ,(pth 'anl 'anl))))
		(define (kinds small pair typed bytes clo)
			`(Lmpd ,kind (eord (eord (eord (eord (exp ,small) (exp ,pair)) (exp ,typed)) ,(case-ex '(s n) bytes)) ,(case-ex '(n b r g) clo))))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define low (snd (fst (up 1))))
		(define (far n last word) `(sylc absurd (Lsyl lzHeapHigh (iand (iand ,n ,(nat last)) ,word)) ,low))
		(define low-text (str "(" object " /\\ paLT W u80000000) /\\ lp_isProc v -> "))
		(theorem F lzLowPrimOf ((Y C H W class) (f v set) (bound i m s n b r g r1 n1 set)) (str low-text "lzIsPrim v W")
			(kinds `(Lsyl (!! lzPrimOf i m) (iand anr ,(snd (up 1)))) (far (nat 0) 1 (snd 'anr)) (far (nat 0) 7 (snd 'anr))
				(far `(Lsyl lzOctetsNat ,(pth 'anr 'anl 'anr 'anr)) 5 (snd 'anr))
				`(sylc absurd ,(fst `(Lsyl (!! lzCountOdd r1 n1) ,(snd 'anr))) ,low)))
		(theorem F pub lz_lowPrim ((Y C H W class) (f v set) (bound i set)) (str low-text "E. i " a-prim) (named '(Lsyl (!! lzIsPrimE i) lzLowPrimOf)))
		(define a-clo "(v = lm_clo n b r g /\\ ((n = ll_count e m /\\ (pNat m /\\ (e = mz \\/ e = u1))) /\\ W = lz_isClosure (pAdd (pMul u2 m) e)))")
		(define some-clo (str "E. n E. b E. r E. g E. e E. m " a-clo))
		(def F local lzIsClo ((v set) (W class) (dummy n b r g e m set)) wff some-clo)
		(theorem F lzIsCloI ((v set) (W class) (bound n b r g e m set)) (str some-clo " -> lzIsClo v W") 'Lid)
		(theorem F lzIsCloE ((v set) (W class) (bound n b r g e m set)) (str "lzIsClo v W -> " some-clo) 'Lid)
		(define high-text (str "(" object " /\\ ~ paLT W u80000000) /\\ lp_isProc v -> "))
		(theorem F lzCountOf ((Q W class) (bound e m set)) #"lz_ofCount Q W -> E. e E. m ((Q = ll_count e m /\ (pNat m /\ (e = mz \/ e = u1))) /\ W = lz_isClosure (pAdd (pMul u2 m) e))" 'Lid)
		(theorem F lzHighCloOf ((Y C H W class) (f v set) (bound n b r g e m s i set)) (str high-text "lzIsClo v W")
			(kinds `(sylc absurd ,(snd (fst (up 1))) ,(fst '(Lsyl (!! lzSmallE i m) anr))) (no-at 1 'm 6 (fst 'anr)) (no-at 1 'm 7 (fst 'anr)) (no-at 1 's 8 (pth 'anr 'anl 'anl))
				`(Lsyl (!! lzIsCloI n b r g e m) ,(ex '(n b r g) (map-ex '(e m) `(Lsyl (!! lzCountOf e m) ,(snd 'anr)) `(iand ,(fst (at 2 1)) anr))))))
		(theorem F pub lz_highClo ((Y C H W class) (f v set) (bound n b r g e m set)) (str high-text some-clo) (named '(Lsyl (!! lzIsCloE n b r g e m) lzHighCloOf)))

		# -- Its word

		(theorem F lzCallPowC ((M N class)) #"M = N -> pow2 M = pow2 N" (proof (by congr)))
		(theorem F lzCallLoad ((D W class)) #"mem_raw_loadRel D mz u8 W -> paLT W word_mod64"
			`(mpbid (La1i (ordLtCongR (Teqtr (ax_mp ,(bkM-mul 8 8) lzCallPowC) abp_pow64))) (Lsyl (Lsyl anr anr) (Lsyl anl anr))))
		(theorem F lzCallWordOf ((H X W class) (bound o r b s d set)) #"lz_word H X W -> paLT W word_mod64" (foldr (λ (x p) `(!! eex ,x ,p)) '(Lsyl lzCallLoad anr) '(o r b s d)))
		(theorem F lzCallWord ((H X W class)) #"lz_word H X W -> pNat W /\ paLT W word_mod64" (named '(iand lz_wordNat lzCallWordOf)))
		(define (word x) (str "(pNat " x " /\\ paLT " x " word_mod64)"))
		(theorem F lzPrimNums ((I W class)) (str "pNat I /\\ (W = pAdd (pMul u8 I) (Tb1 u1) /\\ paLT W word_mod64) -> " (word "I") " /\\ pAdd (pMul I u8) (Tb1 u1) = W") (proof (by lia :cert ((#false ((0 -1) (1 1))) ((0 -1))))))
		(define NINE "(pAdd (pMul u10 N) (Tb1 u4))")
		(theorem F lzFrameNumsOf ((N class))
			(let ((all (str "(pAdd u80000000 " NINE ")")))
				(str "pNat N /\\ paLT N u8000000 -> ((" (word all) " /\\ " (word NINE) ") /\\ (pAdd " NINE " u80000000 = " all " /\\ pAdd (pMul N u10) (Tb1 u4) = " NINE ")) /\\ "
					"((" (word "N") " /\\ " (word "(pAdd N N)") ") /\\ pMul N u2 = pAdd N N)"))
			(proof (by lia :cert ((((#false ((0 16))) (#false ((0 16)))) #false) (((#false ((0 1))) (#false ((0 2)))) #false)))))
		(theorem F lzFrameNums ((N class))
			(str "pNat N /\\ paLT N u8000000 -> ((" (word "(lz_isArgs N)") " /\\ " (word NINE) ") /\\ (pAdd " NINE " u80000000 = lz_isArgs N /\\ pAdd (pMul N u10) (Tb1 u4) = " NINE ")) /\\ "
				"((" (word "N") " /\\ " (word "(pAdd N N)") ") /\\ pMul N u2 = pAdd N N)") 'lzFrameNumsOf)
		(define THREE "(pAdd (pMul u10 N) (Tb1 u1))")
		(define (clo-nums w) (str "pNat N /\\ (W = " w " /\\ paLT W word_mod64) -> (" (word THREE) " /\\ " (word "N") ") /\\ (pAdd " THREE " u80000000 = W /\\ pAdd (pMul N u10) (Tb1 u1) = " THREE ")"))
		(theorem F lzCloNumsOf ((N W class)) (clo-nums (str "pAdd u80000000 " THREE)) (proof (by lia :cert (((#false ((0 -1) (1 1))) (#false ((0 -1) (1 1)))) (((0 -1)) #false)))))
		(theorem F lzCloNums ((N W class)) (clo-nums "lz_isClosure N") 'lzCloNumsOf)
		(theorem F lzHalfNums ((M E class)) (str "((pNat M /\\ pNat E) /\\ paLT E u2) /\\ paLT (pAdd (pMul u2 M) E) word_mod64 -> " (word "M") " /\\ (pNat (pAdd (pMul u2 M) E) /\\ pAdd (pMul M u2) E = pAdd (pMul u2 M) E)")
			(proof (by lia :cert ((#false ((1 1))) #false))))
		(theorem F lzBitNat ((E class)) #"E = mz \/ E = u1 -> pNat E /\ paLT E u2"
			`(eori (iand (mpbird bNatCong ,(nat 0)) (mpbird lzLowC (La1i ,(bkM-lt 0 2)))) (iand (mpbird bNatCong ,(nat 1)) (mpbird lzLowC (La1i ,(bkM-lt 1 2))))))
		(theorem F lzNoneLess () #"~ paLT mz mz" (proof (by lia)))
		(theorem F lzEvenLess ((M N class)) #"((pNat M /\ pNat N) /\ pAdd (pMul u2 M) mz = pAdd N N) /\ paLT M N -> paLT mz mz" (proof (by lia :cert ((0 -1) (1 2)))))
		(theorem F lzEvenMore ((M N class)) #"((pNat M /\ pNat N) /\ pAdd (pMul u2 M) mz = pAdd N N) /\ paLT N M -> paLT mz mz" (proof (by lia :cert ((0 1) (1 2)))))
		(theorem F lzOddLess ((M N class)) #"((pNat M /\ pNat N) /\ pAdd (pMul u2 M) u1 = pAdd N N) /\ paLT M N -> paLT mz mz" (proof (by lia :cert ((0 -1) (1 2)))))
		(theorem F lzOddMore ((M N class)) #"((pNat M /\ pNat N) /\ pAdd (pMul u2 M) u1 = pAdd N N) /\ ~ paLT M N -> paLT mz mz" (proof (by lia :cert ((0 1) (1 2)))))
		(define (none thm) `(Lsyl inot (exp (sylc absurd (La1i lzNoneLess) ,thm))))
		(theorem F lzCountSumC ((M E K class)) #"E = K -> pAdd (pMul u2 M) E = pAdd (pMul u2 M) K" (proof (by congr)))
		(theorem F lzCountEven ((M N E class)) #"((pNat M /\ pNat N) /\ (E = mz \/ E = u1)) /\ pAdd (pMul u2 M) E = pAdd N N -> E = mz /\ M = N"
			(let ((sum '(mEqTrd (opsSym (Lsyl lzCountSumC anr)) anlr)) (ns (pth 'anl 'anl 'anl)))
				(split (snd 'anl)
					`(iand anr (Lsyl lzEqual (iand ,ns ,(note `(iand ,ns ,sum) `(iand ,(none '(Lsyl lzEvenLess (iand anlr anr))) ,(none '(Lsyl lzEvenMore (iand anlr anr))))))))
					`(sylc absurd (La1i lzNoneLess) ,(note `(iand ,ns ,sum) '(casesd (exp (Lsyl lzOddLess (iand anlr anr))) (exp (Lsyl lzOddMore (iand anlr anr)))))))))
		(theorem F lzTwiceIs ((N class)) #"pNat N -> pAdd (pMul u2 N) mz = pAdd N N" (proof (by lia)))
		(theorem F lzCountSumAll ((M E N K class)) #"E = K /\ M = N -> pAdd (pMul u2 M) E = pAdd (pMul u2 N) K" (proof (by congr)))
		(theorem F lzCountOther ((M N E class)) #"pNat N /\ ~ pAdd (pMul u2 M) E = pAdd N N -> ~ (E = mz /\ M = N)"
			'(mtd anr (exp (mEqTrd (Lsyl lzCountSumAll anr) (Lsyl lzTwiceIs (Lsyl anl anl))))))

		# -- Quotients

		(theorem F lzShareC ((X K J Q class)) #"K = J -> (word_div X K Q <-> word_div X J Q)" (proof (by congr)))
		(theorem F lzShareI ((X K Q class) (bound t set)) #"(finiteNat t /\ paLT t K) /\ pAdd (pMul Q K) t = X -> word_div X K Q" (ex '(t) 'Lid))
		(theorem F lzQuoIs ((X K Q R class) (bound t set) (hR #"xSet R")) #"(pNat R /\ paLT R K) /\ pAdd (pMul Q K) R = X -> word_div X K Q"
			`(!! opsUse t (La1i hR) (Lsyl (!! lzShareI t) (iand (iand (Lsyl powFin (mpbird (Lsyl bNatCong anr) ,(pth 'anl 'anl 'anl))) (mpbird (Lsyl lzLowC anr) ,(pth 'anl 'anl 'anr)))
				(mEqTrd (Lsyl Taddeq2 anr) ,(pth 'anl 'anr))))))
		(define (quo n r) `(mpbird (La1i (ax_mp ,(pow n) lzShareC)) (Lsyl (!! lzQuoIs t ,(num r)) (iand (La1i (iani ,(bkM-nat r) ,(bkM-lt r (expt 2 n)))) Lid))))
		(theorem F lzQuo8 ((X Q class) (bound t set)) #"pAdd (pMul Q u8) (Tb1 u1) = X -> word_div X (pow2 (Tb1 u1)) Q" (quo 3 3))
		(theorem F lzQuo16By9 ((X Q class) (bound t set)) #"pAdd (pMul Q u10) (Tb1 u4) = X -> word_div X (pow2 u4) Q" (quo 4 9))
		(theorem F lzQuo16By3 ((X Q class) (bound t set)) #"pAdd (pMul Q u10) (Tb1 u1) = X -> word_div X (pow2 u4) Q" (quo 4 3))
		(theorem F lzQuo2 ((X Q R class) (bound t set) (hR #"xSet R")) #"(pNat R /\ paLT R u2) /\ pAdd (pMul Q u2) R = X -> word_div X (pow2 u1) Q"
			`(mpbird (La1i (ax_mp abp_pow1 lzShareC)) (!! lzQuoIs t hR)))

		# -- The frame, which the store H does not have

		(define framed (str "((x = yo_ofObj o /\\ ((lz_storeOnce j /\\ lz_storeOk j) /\\ lz_grows H j)) /\\ "
			"(lz_making H j (ms (ms n)) s d o /\\ (lz_whole (ms (ms n)) u8 s d /\\ mem_raw_loadRel d mz u8 (lz_isArgs n)))) /\\ "
			"((pNat n /\\ paLT n u8000000) /\\ (ll_drop a n lm_nil /\\ lz_argsIn Y C H s a))"))
		(define frame-text (str "(lz_storeOnce H /\\ lz_storeOk H) /\\ lz_newArgs Y C H j x a -> E. o E. s E. d E. n (" framed ")"))
		(define newly (flat #"((x = yo_ofObj o /\ pNat o) /\ ~ E. v pr o v e. H) /\
			((j = yb_set H o (yo_object yo_refKind (ms (ms n)) u8 s d) /\ lz_storeOk j) /\ (((paLT n u8000000 /\ mem_raw_loadRel d mz u8 (lz_isArgs n)) /\ ll_drop a n lm_nil) /\ lz_argsIn Y C H s a))"))
		(theorem F lzNewArgsE ((Y C H class) (j x a set) (bound o s d n v set)) (str "lz_newArgs Y C H j x a -> E. o E. s E. d E. n (" newly ")") 'Lid)
		(theorem F lzHereC ((G H A X class)) #"G = H -> (skv_is G A X <-> skv_is H A X)" (proof (by congr)))
		(theorem F lzFrameObj ((H J class) (o n s d set)) #"pNat n /\ J = yb_set H o (yo_object yo_refKind (ms (ms n)) u8 s d) -> skv_obj J o (ms (ms n)) u8 s d"
			(let ((slots '(Lsyl abpD_natSet (Lsyl pSuccNat (Lsyl pSuccNat anl)))) (closed (λ (p) `(La1i ,p))))
				`(iand (iand ,(closed V) (iand (iand ,slots ,(closed (num 8))) (iand ,(closed V) ,(closed V))))
					(mpbird (Lsyl lzHereC anr) (Lsyl skv_here (iand ,(closed V) (Lsyl lzObjectSet ,(closed V))))))))
		(theorem F lzFrameOf ((Y C H class) (j x a set) (bound o s d n v a1 set)) frame-text
			(let ((new (λ (d . path) (apply pth (cons (at d 1) path)))))
				(map-ex '(o s d n) '(Lsyl (!! lzNewArgsE o s d n v) anr)
					(note `(Lsyl (ltkNatAt ,V ,V ,(pS (num 0) (num 0))) ,(new 1 'anr 'anr 'anl 'anr))
						(note `(Lsyl lzFrameObj (iand anr ,(new 2 'anr 'anl 'anl)))
							(note `(mpbird (Lsyl lzNewC ,(new 3 'anr 'anl 'anl)) (Lsyl lz_newSet (Lsyl (!! lzNewSelf a1 v) ,(new 3 'anl 'anr))))
								(note `(Lsyl lzObjectWhole (iand ,(new 4 'anr 'anl 'anr) ,(at 3 2)))
									(let ((making `(iand (iand ,(at 4 3) ,(snd 'anr)) ,(at 4 2))))
										`(iand
											(iand
												(iand ,(new 5 'anl 'anl 'anl)
													(iand (Lsyl lz_newStore (iand (iand ,(fst (up 5)) (iand ,(at 4 3) ,(snd 'anr))) (iand ,(at 4 2) ,(fst 'anr)))) (Lsyl lzGrowsNew ,(at 4 3))))
												(iand ,making (iand ,(fst 'anr) ,(new 5 'anr 'anr 'anl 'anl 'anr))))
											(iand (iand ,(at 4 1) ,(new 5 'anr 'anr 'anl 'anl 'anl)) (iand ,(new 5 'anr 'anr 'anl 'anr) ,(new 5 'anr 'anr 'anr))))))))))))
		(theorem F lz_frame ((Y C H class) (j x a set) (bound o s d n set)) frame-text (named '(!! lzFrameOf o s d n q1 q2)))

		# -- The errors and the primitives

		(define failing (str "((lz_ready U I T P Y C L W /\\ lz_refuses U I T P Y C L W lzb_50) /\\ (lz_mayFail W S /\\ lz_world U Y C L H M Z)) /\\ skv_is G B (pr yo_any Z) -> "
			"lz_goes U I T P Y C L H M G (yb_jump (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))) (sxd_from1 (sxd_cons B mz))) S"))
		(define env50 (enter (list (cons ANY '(La1i hZ)))))
		(theorem F lzTo50 ((U I T P Y C L H M G W S B Z class) (bound g s h m z e g1 set) (hS #"xSet S") (hB #"xSet B") (hZ #"xSet Z")) failing
			`(!! iald g ,(run-to 50 '(hB) '(anr) (list (cons ANY '(La1i hZ))) `(Lsyl anr (Lsyl lz_readyHas ,(pth 'anl 'anl 'anl)))
				(all-of '(g) `(Lsyl (!! lzRefusesAt s h m z e g1 hS hZ) (iand (iand ,(pth 'anl 'anl 'anr) ,(snd 'anl)) ,(look env50 1)))))))
		(theorem F lz_toNoProcedure ((U I T P Y C L H M G W S B Z class) (hS #"xSet S") (hB #"xSet B") (hZ #"xSet Z")) failing (named '(lzTo50 hS hB hZ)))
		(define (primed u i t p y c l h j m z x a k e r n)
			(str "((lz_world " u " " y " " c " " l " " h " " m " " z " /\\ lz_newArgs " y " " c " " h " " j " " x " " a ") /\\ (lz_cont " y " " c " " h " " k " " e " /\\ ((pNat " r " /\\ pNat " n ") /\\ ll_drop " a " " n " lm_nil))) -> "
				"lz_goes " u " " i " " t " " p " " y " " c " " l " " j " " m " (sxd_from1 (sxd_cons (pr (yb_bv u40) " r ") (sxd_cons (pr (yb_bv u40) " n ") (sxd_cons (pr yo_any " x ") (sxd_cons (pr yo_any " k ") (sxd_cons (pr yo_any " z ") mz)))))) lzb_7 (lm_ap (lm_prim " r ") " a " " e ")"))
		(define any-prim (primed "U" "I" "T" "P" "Y" "C" "L" "h" "j" "m" "z" "x" "a" "k" "e" "r" "n"))
		(def F lz_prims ((U I T P Y C L class) (dummy h j m z x a k e r n set)) wff
			(str "A. h A. j A. m A. z A. x A. a A. k A. e A. r A. n (" any-prim ")"))
		(theorem F lzPrimsOf ((U I T P Y C L class) (bound h j m z x a k e r n set)) (str "lz_prims U I T P Y C L -> " any-prim) (all-of '(h j m z x a k e r n) 'Lid))
		(theorem F lzPrimsC ((U I T P Y C L class) (h j m z x a k e r n h1 j1 m1 z1 x1 a1 k1 e1 r1 n1 set))
			(str "(h1 = h /\\ (j1 = j /\\ (m1 = m /\\ (z1 = z /\\ (x1 = x /\\ (a1 = a /\\ (k1 = k /\\ (e1 = e /\\ (r1 = r /\\ n1 = n))))))))) -> (("
				(primed "U" "I" "T" "P" "Y" "C" "L" "h1" "j1" "m1" "z1" "x1" "a1" "k1" "e1" "r1" "n1") ") <-> (" any-prim "))") (proof (by congr)))
		(theorem F lzPrimsAt ((U I T P Y C L class) (h j m z x a k e r n set) (bound h1 j1 m1 z1 x1 a1 k1 e1 r1 n1 set)) (str "lz_prims U I T P Y C L -> " any-prim)
			(let ((new '(h1 j1 m1 z1 x1 a1 k1 e1 r1 n1)))
				(wits (map (λ (x) (list x V)) new) `(mpbid ,(at-all 10 'lzPrimsC 1 2 3 4 5 6 7 8 9 10) (Lsyl (!! lzPrimsOf ,@new) ,(up 10))))))
		(theorem F lz_primsAt ((U I T P Y C L class) (h j m z x a k e r n set)) (str "lz_prims U I T P Y C L -> " any-prim) (named 'lzPrimsAt))
))
