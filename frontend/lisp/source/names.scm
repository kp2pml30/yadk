# The sets of names of text.mm0: that they are sets, and what is in them; and `sx_ind` by a rule with 3 premises
(define-library (frontend lisp source names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source steps) wits)
		(prefix (only (frontend lisp source steps) F) frontend/lisp/source/steps:)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/names"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/lisp/source/steps:F)
		(define (closed p) `(ax_mp tru ,p))

		# -- Congruences
		(theorem F lnAddC ((T N U M class)) #"T = U /\ N = M -> lt_add T N = lt_add U M" (proof (by congr)))
		(theorem F lnBothC ((S T U V class)) #"S = U /\ T = V -> lt_both S T = lt_both U V" (proof (by congr)))
		(theorem F lnNamesC ((R S class)) #"R = S -> lt_names R = lt_names S" (proof (by congr)))
		(theorem F lnInC ((A B S T class)) #"A = B /\ S = T -> (A e. S <-> B e. T)" (proof (by congr)))
		(theorem F lnSymbolC ((A B class)) #"A = B -> (lt_isSymbol A <-> lt_isSymbol B)" (proof (by congr)))
		(theorem F lnPairC ((A B class)) #"A = B -> (lt_isPair A <-> lt_isPair B)" (proof (by congr)))
		(theorem F lnLamC ((A B class)) #"A = B -> (lt_isLam A <-> lt_isLam B)" (proof (by congr)))
		(theorem F lnGetsC((T U X V W Y class)) #"(T = V /\ U = W) /\ X = Y -> (sx_ind (lt_getsRule T U) X <-> sx_ind (lt_getsRule V W) Y)" (proof (by congr)))

		# -- What is in them
		(theorem F lnLift ((N S class) (Q wff) (bound x set) (P (wff x)) (hn #"xSet N") (a #"x ec. S <-> P") (h #"x = N -> (P <-> Q)")) #"N e. S <-> Q"
			(closed (wits '((x hn)) `(bitrd (Lsyl lmInC ,(sym 'anr)) (bitrd (La1i (ibii sx_elAt sx_elOf)) (bitrd (La1i a) (Lsyl h anr)))))))
		(define in= '(bitrd (La1i (ibii sx_elOf sx_elAt)) lmInC))
		(define add-at '(!! mBeta y (oreqd xClel (Lsyl Teqeq1 (bi2i mSetEq)))))
		(define both-at '(!! mBeta y (oreqd xClel xClel)))
		(define names-at '(!! mBeta y (!! exeqd v (Lsyl lmInC (Lsyl xEq1 (bi2i mSetEq))))))
		(theorem F lnAddAt ((T N M class) (hn #"xSet N")) #"N e. lt_add T M <-> (N e. T \/ N = M)"
			`(!! lnLift x hn ,add-at (oreqd ,in= Teqeq1)))
		(theorem F lnBothAt ((S T N class) (hn #"xSet N")) #"N e. lt_both S T <-> (N e. S \/ N e. T)"
			`(!! lnLift x hn ,both-at (oreqd ,in= ,in=)))
		(theorem F lnNamesAt ((R N class) (bound v set) (hn #"xSet N")) #"N e. lt_names R <-> E. v pr N v e. R"
			`(!! lnLift x hn ,names-at (!! exeqd v (Lsyl lmInC xEq1))))
		(theorem F lnNot0 ((N class)) #"~ N e. mz" '(ax_mp (Lsyl xNone (iand (La1i mEqId) Lid)) inot))
		(theorem F lnNames0 ((N class) (hn #"xSet N")) #"~ N e. lt_names mz" '(mt (bi1i (!! lnNamesAt v hn)) (!! nexi v lnNot0)))
		(theorem F lnNamesNew ((R X V class) (hx #"xSet X") (hv #"xSet V")) #"X e. lt_names (yb_set R X V)"
			(closed (wits '((v hv))
				`(Lsyl (bi2i (!! lnNamesAt v hx)) (Lsyl (!! iex v) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) (La1i (ax_mp (ax_mp (iani mEqId mEqId) orl) (bi2i (smSetAt hx hv))))))))))
		(theorem F lnNamesPut ((R X V N class) (hn #"xSet N") (ne #"~ N = X")) #"N e. lt_names (yb_set R X V) <-> N e. lt_names R"
			`(bitr (!! lnNamesAt v hn) (bitr4
				(!! exeqi v (bitr (smSetAt hn xSetS) (ibii (eori (Lsyl (ax_mp ne absurd) anl) anr) (Lsyl orr (iand (La1i ne) Lid)))))
				(!! lnNamesAt v hn))))

		# -- They are sets
		(define (member-of is p) `(Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElR ,(sym is) (Lsyl sx_elOf ,p)))))
		(theorem F lnAddSet ((T N class) (ht #"xSet T") (hn #"xSet N")) #"xSet (lt_add T N)"
			(closed
				(wits '((a ht) (k hn) (b insertExists))
					`(Lsyl (!! bsSep s t) (!! iald t (exp (mpbird (Lsyl insertAt ,(at 4 3))
						,(cases* `(Lsyl (bi1i ,add-at) anr)
							`(orld ,(member-of (at 5 1) 'anr))
							`(orrd (Lsyl (bi1i mSetEq) ,(to 'anr (at 5 2))))))))))))
		(theorem F lnBothSet ((S T class) (hs #"xSet S") (ht #"xSet T")) #"xSet (lt_both S T)"
			(closed
				(wits '((a hs) (b ht) (u ws_hull2))
					`(Lsyl (!! bsSep s t) (!! iald t (exp
						,(cases* `(Lsyl (bi1i ,both-at) anr)
							`(sylc inclAt ,(fst (at 5 3)) ,(member-of (at 5 1) 'anr))
							`(sylc inclAt ,(snd (at 5 3)) ,(member-of (at 5 2) 'anr)))))))))
		# the names of R are in the pairs of what is in R
		(theorem F lnUnion ((a set) (bound u y set)) #"E. u A. y (zUnionElt y a -> y es. u)" '(!! ax_un u y w))
		(theorem F lnUnionAt ((a u s set) (bound y set)) #"A. y (zUnionElt y a -> y es. u) -> zUnionElt s a -> s es. u"
			'(!! get y (exp (exp (mpbid (Lsyl elemEq anll) (Lmpd (mpbird (Lsyl (!! exeqd w (aneq1d elemEq)) anll) anr) anlr))))))
		(theorem F lnNamesAll ((R class) (hr #"xSet R")) #"xSet (lt_names R)"
			(closed
				(wits '((a hr) (u lnUnion) (w lnUnion))
					`(Lsyl (!! bsSep s t) (!! iald t (exp
						,(el `(Lsyl (bi1i ,names-at) anr) (el-ex '(v) (leaf
							(el `(Lsyl (bi2i xEdge) (sylc xElR ,(sym (at 5 1)) anr)) (el-ex '(p) (leaf
								(el (fst 'anr) (el-ex '(q r) (leaf
									(let ((in (λ (i up low) `(sylc (!! lnUnionAt y) ,(at 7 i) (Lsyl zUnionI (iand ,up ,low))))))
										(in 3 `(Lsyl upLeft ,(fst (fst 'anr)))
											(in 2 `(Lsyl upLeft ,(snd 'anr)) `(Lsyl (bi1i mMember) ,(snd (at 7 6)))))))))))))))))))))

		# -- 3 premises
		(def F local lnStep3 ((R class) (a b g y set) (dummy i set)) wff #"A. i (a es. i -> b es. i -> g es. i -> iterEdge i y R)")
		(theorem F lnIn ((R class) (c d a set) (bound i set)) #"(sx_in R c a /\ incl c d) /\ sx_lc R d i -> a es. i" '(sylc sx_inLeast anll (sylc sx_lcDown anlr anr)))
		(theorem F lnIn3 ((R class) (a b g c e f d set) (bound i y set))
			#"((sx_in R c a /\ incl c d) /\ ((sx_in R e b /\ incl e d) /\ (sx_in R f g /\ incl f d))) /\ (y es. d /\ lnStep3 R a b g y) -> sx_in R d y"
			(let ((from (λ (p) `(Lsyl lnIn (iand ,p anr)))) (h (fst (up 1))))
				`(iand ,(fst 'anr) (!! iald i (exp
					(Lmpd
						(Lmpd ,(from (snd (snd h))) (Lmpd ,(from (fst (snd h))) (Lmpd ,(from (fst h)) (Lsyl (!! eal i) ,(snd (snd (up 1)))))))
						(sylc sx_lcAt anr ,(fst (snd (up 1))))))))))
		(theorem F lnInd3 ((G wff) (R X Z W Y class) (bound x z w y i set) (g #"G") (hx #"sx_ind R X") (hz #"sx_ind R Z") (hw #"sx_ind R W") (hy #"xSet Y")
				(h #"(((((((G /\ x = X) /\ z = Z) /\ w = W) /\ y = Y) /\ x es. i) /\ z es. i) /\ w es. i) -> iterEdge i y R"))
			#"sx_ind R Y"
			(let ((in (λ (at p) `(Lsyl (bi1i sx_indS) (mpbird (Lsyl sx_indCong ,at) (La1i ,p))))))
				(closed
					(wits '((x (ax_mp hx sx_indSet)) (z (ax_mp hz sx_indSet)) (w (ax_mp hw sx_indSet)) (y hy))
						`(mpbid (Lsyl sx_indCong ,(at 4 4))
							(!! opsUse c ,(in (at 4 1) 'hx) @ !! opsUse e ,(in (at 5 2) 'hz) @ !! opsUse f ,(in (at 6 3) 'hw) @
								!! opsUse u (La1i (! ws_hull2 c e u)) @ !! opsUse v (La1i (! ws_hull2 u f v)) @ !! opsUse d (La1i (! hullExists v y d)) @
								Lsyl sx_indOf @ Lsyl (!! lnIn3 i y) @ iand
									(iand
										(iand ,(at 10 5) (sylc ws_inclTr (sylc ws_inclTr ,(fst (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10))))
										(iand
											(iand ,(at 10 6) (sylc ws_inclTr (sylc ws_inclTr ,(snd (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10))))
											(iand ,(at 10 7) (sylc ws_inclTr ,(snd (at 10 9)) ,(fst (at 10 10))))))
									(iand ,(snd (at 10 10))
										(!! iald i @ exp @ exp @ exp @ Lsyl h
											,(fold (λ (p i) `(iand ,p ,(at 13 i))) '(La1i g) '(1 2 3 4 11 12 13))))))))))))
