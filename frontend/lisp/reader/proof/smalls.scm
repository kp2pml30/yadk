# The word of the record for a symbol, for an integer and for a primitive is that of its datum in the dialect
(define-library (frontend lisp reader proof smalls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp reader proof owns) letters)
		(prefix (only (frontend lisp source rows) F) frontend/lisp/source/rows:)
		(prefix (only (frontend lisp reader proof table) F) frontend/lisp/reader/proof/table:)
		(prefix (only (frontend lisp reader proof names) F) frontend/lisp/reader/proof/names:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/smalls"))
		(import-unit F frontend/lisp/source/rows:F)
		(import-unit F frontend/lisp/reader/proof/table:F)
		(import-unit F frontend/lisp/reader/proof/names:F)

		# -- The kinds of small values
		(def F local lrcSmallAt ((Y D W N class) (dummy m set)) wff
			(flat #"pNat N /\ (
				(D = lm_prim N /\ W = pAdd (pMul u8 N) (Tb1 u1) \/ E. m ((D = lp_sym m /\ pr m N e. Y) /\ W = pAdd (pMul u8 N) u1)) \/
				paLT N u20000000 /\ (D = lp_nat N /\ W = pMul u2 N \/ D = lp_neg N /\ pAdd W (pMul u2 (ms N)) = u80000000))"))
		(theorem F lrcSmallAtC ((Y D W N K class)) "N = K -> (lrcSmallAt Y D W N <-> lrcSmallAt Y D W K)" (proof (by congr)))
		(theorem F lrcSmallOf ((Y D W class) (n set)) #"paLT W u80000000 /\ lrcSmallAt Y D W n -> lz_small Y D W"
			(with-dummies (m1) `(iand anl (orrd (!! xPut n1 xSetS (mpbird (Lsyl lrcSmallAtC anr) ,(snd (up 1))))))))
		(define true-word "(Tb1 (Tb0 (Tb1 u2)))")
		(define false-word "(Tb1 (Tb0 (Tb1 u1)))")
		(theorem F lrcTruthsLow () (str "paLT " true-word #" u80000000 /\ (paLT " false-word #" u80000000 /\ paLT (Tb1 u2) u80000000)") (proof (by ground)))
		(theorem F pub lrc_smallNil ((Y class)) "lz_small Y lm_nil (Tb1 u2)"
			(with-dummies (n1 m1) `(iani (ax_mp lrcTruthsLow ,(snd 'anr)) (ax_mp (iani mEqId mEqId) (orld (orld Lid))))))
		(theorem F lrcSmallFalse ((Y D class)) (str "D = lm_false -> lz_small Y D " false-word)
			(with-dummies (n1 m1) `(iand (La1i (ax_mp lrcTruthsLow ,(fst 'anr))) (orld (orrd (orld (iand Lid ,refl)))))))
		(theorem F lrcSmallTrue ((Y D class)) (str "D = lp_true -> lz_small Y D " true-word)
			(with-dummies (n1 m1) `(iand (La1i (ax_mp lrcTruthsLow anl)) (orld (orrd (orrd (iand Lid ,refl)))))))
		(theorem F pub lrc_smallPrim ((Y class) (n set)) #"pNat n /\ paLT (pAdd (pMul u8 n) (Tb1 u1)) u80000000 -> lz_small Y (lm_prim n) (pAdd (pMul u8 n) (Tb1 u1))"
			(with-dummies (m1) `(Lsyl lrcSmallOf (iand anr (iand anl (orld (orld (La1i (iani mEqId mEqId)))))))))
		(theorem F lrcSmallSym ((Y D class) (b n set)) #"(pNat n /\ paLT (pAdd (pMul u8 n) u1) u80000000) /\ (D = lp_sym b /\ pr b n e. Y) -> lz_small Y D (pAdd (pMul u8 n) u1)"
			`(Lsyl lrcSmallOf (iand ,(snd 'anl) (iand ,(fst 'anl) (orld (orrd (!! xPut m1 xSetS (iand (iand ,(tr (fst (snd (up 1))) (sym `(sylc xPairEq ,refl anr)))
				(mpbird (Lsyl lnInC (iand (sylc xPairEq anr ,refl) ,refl)) ,(snd (snd (up 1))))) ,refl))))))))

		# -- Symbols
		(theorem F lrcOwnNumber ((Y N L class) (w v l set) (hn #"xSet N"))
			#"((lrt_once Y /\ lrn_own Y N L) /\ (pr w v e. Y /\ lrn_spells mz w l)) /\ l = L -> v = N"
			(open (snd (fst 'anl)) (list '(u)
				(let* ((given (snd (fst (up 2)))) (own (snd (up 1)))
						(u-w `(Lsyl lrn_spellsApart (iand ,(snd given) (mpbird (Lsyl lrnSpellsC (iand ,refl ,(snd (up 2)))) ,(snd own))))))
					`(!! opsUse n (La1i hn) ,(tr `(Lsyl lrtOnce (iand ,(fst (fst (fst (up 2))))
						(iand (iand ,(fst given) (mpbid (Lsyl lnInC (iand (sylc xPairEq ,u-w ,(sym 'anr)) ,refl)) ,(fst own))) (La1i xSetS)))) 'anr))))))
		(theorem F lrcNumberOwn ((Y N L class) (w v l set) (hn #"xSet N") (hl #"xSet L"))
			#"((lrt_sole Y /\ lrn_own Y N L) /\ (pr w v e. Y /\ lrn_spells mz w l)) /\ v = N -> l = L"
			`(Lsyl (lrn_ownIs hn hl) (iand ,(fst 'anl) (iand (mpbid (Lsyl lrcNumberIn anr) ,(fst (snd 'anl))) ,(snd (snd 'anl))))))
		(define is-true "v = Tb1 (Tb1 u4)")
		(define is-false "v = Tb1 (Tb0 (Tb1 u2))")
		(define (word-of case word) (str "(" case #" /\ lz_small (lrc_names Y) d " word ")"))
		(define true-set (tset (letters '(116 35))))
		(define false-set (tset (letters '(102 35))))
		(theorem F lrcOwnTruths ((Y class)) #"lrn_owns Y -> lrn_own Y (Tb1 (Tb1 u4)) lrn_true /\ lrn_own Y (Tb1 (Tb0 (Tb1 u2))) lrn_false"
			`(iand ,(fst (snd (snd (fst (fst 'anr))))) ,(fst (fst (snd (fst 'anr))))))
		(def F local lrcTurns ((L D class) (dummy m set)) wff #"E. m (lrn_onto L lm_nil m /\ D = lp_sym m)")
		(theorem F lrcNamedCases ((L D class)) (flat #"lrn_named L D -> (L = lrn_true /\ D = lp_true \/ L = lrn_false /\ D = lm_false) \/
			((~ L = lrn_true /\ ~ L = lrn_false) /\ lrcTurns L D)") 'Lid)
		(theorem F pub lrc_smallSymbol((Y class) (v d set))
			(str #"(lrn_owns Y /\ (pNat v /\ paLT (pAdd (pMul u8 v) u1) u80000000)) /\ lrn_symbol Y v d -> "
				(word-of is-true true-word) #" \/ (" (word-of is-false false-word) #" \/ " (word-of (str "(~ " is-true #" /\ ~ " is-false ")") "(pAdd (pMul u8 v) u1)") ")")
			(open 'anr (list '(w l)
				# what holds at K facts behind those of the word
				(let* ((owns (λ (k) (fst (fst (up (+ k 1)))))) (once (λ (k) (fst (fst (owns k))))) (sole (λ (k) (snd (fst (owns k)))))
						(own (λ (k side) (side (list 'Lsyl 'lrcOwnTruths (owns k))))) (word (λ (k) (fst (snd (up k))))))
					(cases* `(Lsyl lrcNamedCases ,(snd 'anr))
						(cases* 'anr
							`(orld (iand (Lsyl (lrcOwnNumber ,(num-set 19)) (iand (iand (iand ,(once 2) ,(own 2 fst)) ,(word 2)) ,(fst 'anr))) (Lsyl lrcSmallTrue ,(snd 'anr))))
							`(orrd (orld (iand (Lsyl (lrcOwnNumber ,(num-set 21)) (iand (iand (iand ,(once 2) ,(own 2 snd)) ,(word 2)) ,(fst 'anr))) (Lsyl lrcSmallFalse ,(snd 'anr))))))
						`(orrd (orrd (iand
							(iand
								(mtand ,(fst (fst 'anr)) (Lsyl (lrcNumberOwn ,(num-set 19) ,true-set) (iand (iand (iand ,(sole 2) ,(own 2 fst)) ,(word 2)) anr)))
								(mtand ,(snd (fst 'anr)) (Lsyl (lrcNumberOwn ,(num-set 21) ,false-set) (iand (iand (iand ,(sole 2) ,(own 2 snd)) ,(word 2)) anr))))
							,(open (snd 'anr) (list '(m) `(Lsyl lrcSmallSym (iand ,(snd (fst (up 3))) (iand ,(snd 'anr) (Lsyl lrc_namesIn
								,(ex '(w l) `(iand ,(word 2) (iand ,(fst (snd (up 1))) ,(fst 'anr))))))))))))))))))

		# -- Integers
		(define small-nat #"(pNat n /\ (v = pAdd n n /\ paLT n u20000000))")
		(define neg-word #"((pNat n /\ ~ paLT u20000000 n) /\ (pAdd n k = Tb0 u20000000 /\ v = pAdd k k)) /\ ((pNat k /\ pNat j) /\ n = pAdd mz (ms j))")
		(theorem F lrcNatWord ((n v set)) (str small-nat #" -> paLT v u80000000 /\ v = pMul u2 n") (proof (by lia :cert (((0 1) (1 2)) ((0 1))))))
		(theorem F lrcSmallNat ((Y D class) (n v set)) (str small-nat #" /\ D = lp_nat n -> lz_small Y D v")
			(let ((is '(Lsyl lrcNatWord anl)))
				(with-dummies (m1) `(Lsyl lrcSmallOf (iand ,(fst is) (iand ,(fst 'anl) (orrd (iand ,(snd (snd 'anl)) (orld (iand anr ,(snd is)))))))))))
		(theorem F lrcZeroWord ((n v set)) (str #"pNat n /\ (n = mz /\ v = mz) -> " small-nat) (proof (by lia :cert (#false (((0 -2) (1 1)) ((0 1)))))))
		(theorem F lrcNegWord ((n k v j set)) (str neg-word #" -> paLT v u80000000 /\ (paLT j u20000000 /\ pAdd v (pMul u2 (ms j)) = u80000000)")
			(proof (by lia :cert (((1 1) (0 2) (2 -1)) (((2 -1) (3 1)) ((1 1) (2 -2) (0 2)))))))
		(theorem F lrcSmallNeg ((Y D class) (n k v j set)) (str "(" neg-word #") /\ D = lp_neg j -> lz_small Y D v")
			(let ((is '(Lsyl lrcNegWord anl)))
				(with-dummies (m1) `(Lsyl lrcSmallOf (iand ,(fst is) (iand ,(snd (fst (snd 'anl))) (orrd (iand ,(fst (snd is)) (orrd (iand anr ,(snd (snd is))))))))))))
		(def F local lrcNegOf ((D N class) (dummy j set)) wff #"E. j (pNat j /\ (D = lp_neg j /\ N = pAdd mz (ms j)))")
		(theorem F lrcDiffNeg ((D class) (n set)) #"(~ n = mz /\ pNat n) /\ lp_diff D mz n -> lrcNegOf D n"
			(open (snd 'anr) (list '(i)
				(cases* (snd 'anr)
					`(sylc absurd ,(fst (fst (up 2))) (Lsyl rwAddsNone (iand (iand ,(snd (fst (up 2))) (Lsyl indNatCv ,(down (fst 'anr)))) ,(snd 'anr))))
					(ex '(i) `(iand (Lsyl indNatCv ,(down (fst 'anr))) anr))))))
		(theorem F pub lrc_smallInteger ((Y class) (v d set)) #"lrn_integer v d -> lz_small Y d v"
			(open 'Lid (list '(s n)
				(let ((nat-n (fst (fst 'anr))) (word `(Lsyl lrnWordCases ,(snd (fst 'anr)))) (value (snd 'anr)))
					(cases* word
						(cases* (down value) `(sylc absurd ,(down (fst 'anr)) ,(fst 'anr))
							`(Lsyl lrcSmallNat (iand (iand ,(downs 2 nat-n) ,(down (snd 'anr))) (Lsyl lrnPlusOf (iand (iand ,(fst 'anr) ,(downs 2 nat-n)) ,(snd 'anr))))))
						(cases* (down value)
							(cases* (down (snd 'anr))
								`(Lsyl lrcSmallNat (iand (Lsyl lrcZeroWord (iand ,(downs 3 nat-n) anr))
									,(tr `(Lsyl lrnZeroOf (iand (iand (iand ,(down (fst 'anr)) ,(downs 3 nat-n)) ,(fst 'anr)) ,(down (snd 'anr)))) `(sylc xPairEq ,refl ,(sym (fst 'anr))))))
								(open (snd 'anr) (list '(k)
									(open `(Lsyl lrcDiffNeg (iand (iand ,(down (fst (fst 'anr))) ,(downs 4 nat-n)) ,(downs 2 (snd 'anr)))) (list '(j)
										`(Lsyl lrcSmallNeg (iand (iand (iand (iand ,(downs 5 nat-n) ,(downs 2 (snd (fst 'anr)))) ,(down 'anr))
											(iand (iand (mpd (mtand (La1i lrnTopNot0) ,(tr (sym (downs 2 (fst 'anr))) 'anr)) (La1i pAddNatR)) ,(fst 'anr)) ,(snd (snd 'anr)))) ,(fst (snd 'anr)))))))))
							`(sylc absurd ,(fst 'anr) ,(down (fst 'anr)))))))))
))
