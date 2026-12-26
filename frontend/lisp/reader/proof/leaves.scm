# The nodes with no nodes in them: symbols, numbers and strings, against the words that have a number and the text
(define-library (frontend lisp reader proof leaves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof turned) F) frontend/lisp/reader/proof/turned:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/leaves"))
		(import-unit F frontend/lisp/reader/proof/turned:F)

		(def F lrn_true () class #"lp_c2 sxt_t sxt_hash lm_nil")
		(def F lrn_false () class #"lp_c2 sxt_f sxt_hash lm_nil")
		(def F lrn_named ((L D class) (dummy b set)) wff
			(flat #"(L = lrn_true /\ D = lp_true \/ L = lrn_false /\ D = lm_false) \/
				((~ L = lrn_true /\ ~ L = lrn_false) /\ E. b (lrn_onto L lm_nil b /\ D = lp_sym b))"))
		(def F lrn_wordOf ((S N W class) (dummy k set)) wff
			(flat #"~ S = sxt_minus /\ (W = pAdd N N /\ paLT N u20000000) \/
				S = sxt_minus /\ (N = mz /\ W = mz \/ (~ N = mz /\ ~ paLT u20000000 N) /\ E. k (pAdd N k = Tb0 u20000000 /\ W = pAdd k k))"))
		(def F lrn_symbol ((Y V D class) (dummy w l set)) wff #"E. w E. l ((pr w V e. Y /\ lrn_spells mz w l) /\ lrn_named l D)")
		(def F lrn_integer ((V D class) (dummy s n set)) wff #"E. s E. n ((pNat n /\ lrn_wordOf s n V) /\ lr_number s n D)")
		(def F lrn_string ((T V Q D class) (dummy l b s set)) wff
			#"E. l E. b E. s (((lrn_stretch T (ms Q) V l /\ lrn_onto l lm_nil b) /\ lp_octets b s) /\ D = lp_utf8 s)")
		(def F lrn_leafy ((Y T K V Q D class)) wff #"K = mz /\ lrn_symbol Y V D \/ (K = u1 /\ lrn_integer V D \/ K = u2 /\ lrn_string T V Q D)")
		(def F local lrnLeafsAll ((Y T Z class) (dummy k v q d set)) wff #"E. k E. v E. q E. d (Z = pr k (pr v (pr q d)) /\ lrn_leafy Y T k v q d)")
		(def F lrn_leafs ((Y T class) (dummy z k v q d set)) class #"{z | E. k E. v E. q E. d (z = pr k (pr v (pr q d)) /\ lrn_leafy Y T k v q d)}")

		(theorem F lrnLeafsC ((Y T Z X class)) #"Z = X -> (lrnLeafsAll Y T Z <-> lrnLeafsAll Y T X)" (proof (by congr)))
		(theorem F lrnLeafsAt ((Y T class) (z set)) #"z ec. lrn_leafs Y T <-> lrnLeafsAll Y T z"
			(with-dummies (d1 d2 d3 d4) '(!! mBeta y1 (Lsyl lrnLeafsC (bi2i mSetEq)))))
		(theorem F lrnLeafyC ((Y T K V Q D A B C E class)) #"K = A /\ (V = B /\ (Q = C /\ D = E)) -> (lrn_leafy Y T K V Q D <-> lrn_leafy Y T A B C E)" (proof (by congr)))
		(theorem F lrnLeafsPut ((Y T class) (z k v q d set)) #"z = pr k (pr v (pr q d)) /\ lrn_leafy Y T k v q d -> lrnLeafsAll Y T z"
			'(:steps (by decide lrn_leafy (same lrnLeafyC))))
		(theorem F lrnLeafsGet ((Y T class) (z k v q d set)) #"z = pr k (pr v (pr q d)) /\ lrnLeafsAll Y T z -> lrn_leafy Y T k v q d"
			'(:steps (by decide lrn_leafy (same lrnLeafyC))))
		(define tuple-set (tset '(k v q . d)))
		(theorem F pub lrn_leafsIn ((Y T class) (k v q d set)) #"lrn_leafy Y T k v q d -> pr k (pr v (pr q d)) e. lrn_leafs Y T"
			`(!! opsUse z (La1i ,tuple-set) (mpbid (Lsyl lnInC (iand anr ,refl)) (Lsyl sx_elOf (Lsyl (bi2i lrnLeafsAt) (Lsyl lrnLeafsPut (iand anr anl)))))))
		(theorem F pub lrn_leafsOf ((Y T class) (k v q d set)) #"pr k (pr v (pr q d)) e. lrn_leafs Y T -> lrn_leafy Y T k v q d"
			`(!! opsUse z (La1i ,tuple-set) (Lsyl lrnLeafsGet (iand anr (Lsyl (bi1i lrnLeafsAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl)))))))
		(theorem F lrnLowC ((A B class)) #"A = B -> (paLT A (Tb1 u1) <-> paLT B (Tb1 u1))" (proof (by congr)))
		(theorem F lrnLeafKind ((Y T K V Q D class)) #"lrn_leafy Y T K V Q D -> paLT K (Tb1 u1)"
			(let ((low (λ (n) `(Lsyl (bi2i lrnLowC) ,n))))
				`(eori (mpbird (Lsyl lrnLowC anl) (La1i ,(lt 0 3))) (eori (mpbird (Lsyl lrnLowC anl) (La1i ,(lt 1 3))) (mpbird (Lsyl lrnLowC anl) (La1i ,(lt 2 3)))))))
		(theorem F pub lrn_leafsKinds ((Y T class)) #"lrn_leaves (lrn_leafs Y T)"
			'(!! ax_gen k (!! ax_gen v (!! ax_gen q (!! ax_gen d (Lsyl lrnLeafKind lrn_leafsOf))))))

		# -- More words
		(theorem F lrnSymbolGrows ((Y Z V D class)) #"lrn_less Y Z /\ lrn_symbol Y V D -> lrn_symbol Z V D"
			(open 'anr (list '(w l) (ex '(w l) `(iand (iand (Lsyl (!! lrnLessIn z1 y1) (iand ,(fst (up 1)) ,(fst (fst 'anr)))) ,(snd (fst 'anr))) ,(snd 'anr))))))
		(theorem F lrnLeafyGrows ((Y Z T K V Q D class)) #"lrn_less Y Z /\ lrn_leafy Y T K V Q D -> lrn_leafy Z T K V Q D"
			(cases* 'anr `(orld (iand ,(fst 'anr) (Lsyl lrnSymbolGrows (iand ,(fst (up 1)) ,(snd 'anr))))) '(orrd anr)))
		(theorem F lrnLeafsGrows ((Y Z T X class)) #"lrn_less Y Z /\ lrnLeafsAll Y T X -> lrnLeafsAll Z T X"
			(open 'anr (list '(k v q d) (ex '(k v q d) `(iand ,(fst 'anr) (Lsyl lrnLeafyGrows (iand ,(fst (up 1)) ,(snd 'anr))))))))
		(theorem F pub lrn_leafsGrow ((Y Z T class)) #"lrn_less Y Z -> lrn_less (lrn_leafs Y T) (lrn_leafs Z T)"
			'(!! iald z1 (exp (Lsyl (bi2i lrnLeafsAt) (Lsyl lrnLeafsGrows (iand anl (Lsyl (bi1i lrnLeafsAt) anr)))))))
))
