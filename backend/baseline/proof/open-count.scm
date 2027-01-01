# How many of the numbers below N a set of blocks has, counted one number after another
#
#   ob_count_ind               what holds at 0 and goes on with each number
#   ob_count_none              none of no blocks
#   ob_count_all               N of them, if it has them all
#   ob_count_more              a block more is at most 1 more
(define-library (backend baseline proof open-count)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof bounds) F) backend/baseline/proof/bounds:)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/open-count"))
		(import-unit F backend/baseline/proof/bounds:F)
		(import-unit F backend/baseline/proof/records:F)
		(def F ob_goes ((D K C I J class)) wff #"I = ms K ∧ ((pr K mz ∈ D ∧ J = ms C) ∨ (¬ pr K mz ∈ D ∧ J = C))")
		(def F ob_tick ((D class) (dummy v w k c i j set)) class
			#"relationClass v w (∃ k ∃ c ∃ i ∃ j ((v = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j)))")
		(def F ob_count ((D N C class) (dummy a b set)) wff #"∃ a ∃ b ((a = pr mz mz ∧ b = pr N C) ∧ reaches (ob_tick D) a b)")
		(theorem F ob_tick_is ((D class) (v w set) (bound k c i j set))
			#"related (ob_tick D) v w ↔ ∃ k ∃ c ∃ i ∃ j ((v = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j))"
			(proof
				(m #"pair v w ∈ ob_tick D ↔ ∃ k ∃ c ∃ i ∃ j ((v = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j))" (by member)) (r #"related (ob_tick D) v w ↔ pair v w ∈ ob_tick D" Lbiid)
				(by taut m r)))
		(theorem F ob_tick_at ((D class) (v w k c i j set) (bound k1 c1 i1 j1 set))
			#"(v = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j) → related (ob_tick D) v w"
			(proof
				(a #"(v = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j) → (v = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j)" Lid)
				(b #"(v = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j) → ∃ k1 ∃ c1 ∃ i1 ∃ j1 ((v = pr k1 c1 ∧ w = pr i1 j1) ∧ ((finiteNat k1 ∧ finiteNat c1) ∧ ob_goes D k1 c1 i1 j1))" (by exi a k c i j))
				(m #"related (ob_tick D) v w ↔ ∃ k1 ∃ c1 ∃ i1 ∃ j1 ((v = pr k1 c1 ∧ w = pr i1 j1) ∧ ((finiteNat k1 ∧ finiteNat c1) ∧ ob_goes D k1 c1 i1 j1))" (!! ob_tick_is k1 c1 i1 j1))
				(by taut b m)))
		(theorem F ob_count_zero ((D class) (bound a b c set)) #"ob_count D mz mz"
			(proof
				(r #"reaches (ob_tick D) a a" reaches_refl)
				(k0 #"a = pr mz mz → (a = pr mz mz ∧ a = pr mz mz) ∧ reaches (ob_tick D) a a" (by taut r))
				(k1 #"a = pr mz mz → ∃ b ∃ c ((b = pr mz mz ∧ c = pr mz mz) ∧ reaches (ob_tick D) b c)" (by exi k0 a a))
				(s #"is_set (pr mz mz)" ym_pair_set)
				(ax_mp s (!! yi_val0 a k1))))
		# the next number, which is there or not
		(theorem F ob_count_next ((D class) (k c i j set) (bound a b w k1 c1 i1 j1 set))
			#"ob_count D k c → (finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j → ob_count D i j"
			(proof
				(t #"(b = pr k c ∧ w = pr i j) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j) → related (ob_tick D) b w" (!! ob_tick_at k1 c1 i1 j1))
				(u #"reaches (ob_tick D) a b ∧ related (ob_tick D) b w → reaches (ob_tick D) a w" reaches_step)
				(x0 #"w = pr i j ∧ (((a = pr mz mz ∧ b = pr k c) ∧ reaches (ob_tick D) a b) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j)) → (a = pr mz mz ∧ w = pr i j) ∧ reaches (ob_tick D) a w" (by taut t u))
				(x1 #"w = pr i j ∧ (((a = pr mz mz ∧ b = pr k c) ∧ reaches (ob_tick D) a b) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j)) → ob_count D i j" (by exi x0 a w))
				(s #"is_set (pr i j)" ym_pair_set)
				(x2 #"((a = pr mz mz ∧ b = pr k c) ∧ reaches (ob_tick D) a b) ∧ ((finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j) → ob_count D i j" (ax_mp s (!! yi_val0 w (exp x1))))
				(x3 #"(∃ a ∃ b ((a = pr mz mz ∧ b = pr k c) ∧ reaches (ob_tick D) a b)) → (finiteNat k ∧ finiteNat c) ∧ ob_goes D k c i j → ob_count D i j" (!! eex a (!! eex b (exp x2))))
				x3))
		# `T` has the pairs of which something is so
		(theorem F ob_count_ind ((bound k c i j set) (Q wff) (D T class) (n m set) (bound a b v w g h set)
				(hz #"Q → k = mz ∧ c = mz → pr k c ∈ T") (hs #"Q ∧ ((finiteNat i ∧ finiteNat j) ∧ pr i j ∈ T) → ob_goes D i j k c → pr k c ∈ T"))
			#"Q → ob_count D n m → pr n m ∈ T"
			(proof
				(z0 #"k = mz ∧ c = mz → (pr k c ∈ T ↔ pr mz mz ∈ T)" (by congr)) (z1 #"k = mz → c = mz → Q → pr mz mz ∈ T" (by taut z0 hz)) (zs #"is_set mz" yi_set0)
				(z2 #"k = mz → Q → pr mz mz ∈ T" (ax_mp zs (!! yi_val0 c (Lcom12 z1)))) (z3 #"Q → pr mz mz ∈ T" (ax_mp zs (!! yi_val0 k z2)))
				(ea #"a = pr mz mz → (a ∈ T ↔ pr mz mz ∈ T)" (by congr)) (eb #"b = pr n m → (b ∈ T ↔ pr n m ∈ T)" (by congr)) (ev #"v = pr i j → (v ∈ T ↔ pr i j ∈ T)" (by congr)) (ew #"w = pr k c → (w ∈ T ↔ pr k c ∈ T)" (by congr))
				(tk #"related (ob_tick D) v w ↔ ∃ i ∃ j ∃ k ∃ c ((v = pr i j ∧ w = pr k c) ∧ ((finiteNat i ∧ finiteNat j) ∧ ob_goes D i j k c))" (!! ob_tick_is i j k c))
				(s0 #"(v = pr i j ∧ w = pr k c) ∧ ((finiteNat i ∧ finiteNat j) ∧ ob_goes D i j k c) → Q ∧ v ∈ T → w ∈ T" (by taut ev ew hs))
				(s1 #"(∃ i ∃ j ∃ k ∃ c ((v = pr i j ∧ w = pr k c) ∧ ((finiteNat i ∧ finiteNat j) ∧ ob_goes D i j k c))) → Q ∧ v ∈ T → w ∈ T" (!! eex i (!! eex j (!! eex k (!! eex c s0)))))
				(s2 #"Q → (v ∈ T ∧ related (ob_tick D) v w → w ∈ T)" (by taut tk s1))
				(s3 #"Q → ∀ v ∀ w (v ∈ T ∧ related (ob_tick D) v w → w ∈ T)" (!! iald v (!! iald w s2)))
				(r #"a ∈ T → ∀ v ∀ w (v ∈ T ∧ related (ob_tick D) v w → w ∈ T) → reaches (ob_tick D) a b → b ∈ T" (!! reaches_induction v w))
				(f #"(a = pr mz mz ∧ b = pr n m) ∧ reaches (ob_tick D) a b → Q → pr n m ∈ T" (by taut z3 ea eb s3 r))
				(f1 #"(∃ a ∃ b ((a = pr mz mz ∧ b = pr n m) ∧ reaches (ob_tick D) a b)) → Q → pr n m ∈ T" (!! eex a (!! eex b f)))
				(Lcom12 f1)))

		# --No blocks
		(theorem F ob_count_none ((Q wff) (D N class) (bound n i a b w k1 c1 i1 j1 x y z set) (h #"Q → ¬ pr i mz ∈ D")) #"Q → pNat N → ob_count D N mz"
			(proof
				(h0 #"x = mz → (ob_count D x mz ↔ ob_count D mz mz)" (by congr)) (ha #"x = N → (ob_count D x mz ↔ ob_count D N mz)" (by congr))
				(hy #"x = n → (ob_count D x mz ↔ ob_count D n mz)" (by congr)) (hs #"x = ms n → (ob_count D x mz ↔ ob_count D (ms n) mz)" (by congr))
				(b0 #"ob_count D mz mz" (!! ob_count_zero a b w))
				(e1 #"z = mz → (ob_count D n z ↔ ob_count D n mz)" (by congr)) (e2 #"z = mz ∧ y = ms n → (ob_count D y z ↔ ob_count D (ms n) mz)" (by congr))
				(t #"ob_count D n z → (finiteNat n ∧ finiteNat z) ∧ ob_goes D n z y z → ob_count D y z" (!! ob_count_next a b w k1 c1 i1 j1))
				(r #"z = z" mEqId)
				(hi #"Q → ∀ i ¬ pr i mz ∈ D" (!! iald i h)) (hn #"Q → ¬ pr n mz ∈ D" (by inst hi n))
				(u #"((Q ∧ finiteNat n) ∧ (finiteNat z ∧ z = mz)) ∧ (finiteNat y ∧ y = ms n) → ob_count D n mz → ob_count D (ms n) mz" (by taut e1 e2 t (ob_goes D n z y z) r hn))
				(ny #"finiteNat n → pNat n" indNatCv) (n1 #"pNat n → pNat (ms n)" pSuccNat)
				(u1 #"(Q ∧ finiteNat n) ∧ (finiteNat z ∧ z = mz) → ob_count D n mz → ob_count D (ms n) mz" (!! opsUseNat y (Lsyl n1 (Lsyl ny (Lsyl anr anl))) u))
				(u2 #"Q ∧ finiteNat n → ob_count D n mz → ob_count D (ms n) mz" (!! opsUseNat z (La1i pZeroNat) u1))
				(nn #"pNat n → finiteNat n" yi_fin)
				(st #"Q ∧ pNat n → ob_count D n mz → ob_count D (ms n) mz" (by taut u2 nn))
				(!! interpIndD x n h0 ha hy hs (La1i b0) st)))

		# --All of them
		(def F local ob_same ((N class) (dummy k c set)) class #"relationClass k c (¬ paLT N k → c = k)")
		(theorem F ob_same_at ((N class) (k c set)) #"pr k c ∈ ob_same N ↔ (¬ paLT N k → c = k)" (proof (by member)))
		(theorem F ob_count_all ((D N class) (n m set) (bound t k c i j a b v w g h set)) #"pNat N ∧ ∀ t (word_below N t → pr t mz ∈ D) → ob_count D n m → ¬ paLT N n → m = n"
			(proof
				(s1 #"pr k c ∈ ob_same N ↔ (¬ paLT N k → c = k)" ob_same_at) (s2 #"pr i j ∈ ob_same N ↔ (¬ paLT N i → j = i)" ob_same_at) (s3 #"pr n m ∈ ob_same N ↔ (¬ paLT N n → m = n)" ob_same_at)
				(z #"k = mz ∧ c = mz → c = k" (mEqTrd anr (opsSym anl)))
				(hz #"pNat N ∧ ∀ t (word_below N t → pr t mz ∈ D) → k = mz ∧ c = mz → pr k c ∈ ob_same N" (by taut s1 z))
				(u0 #"pNat N ∧ ∀ t (word_below N t → pr t mz ∈ D) → ∀ t (word_below N t → pr t mz ∈ D)" anr) (u #"pNat N ∧ ∀ t (word_below N t → pr t mz ∈ D) → (word_below N i → pr i mz ∈ D)" (by inst u0 i))
				(ni #"finiteNat i → pNat i" indNatCv)
				(l1 #"(pNat N ∧ pNat i) ∧ ¬ paLT N (ms i) → paLT i N" (by lia :cert ((0 1)))) (l2 #"(pNat N ∧ pNat i) ∧ paLT i N → ¬ paLT N i" (by lia :cert ((0 1))))
				(e #"k = ms i → (paLT N k ↔ paLT N (ms i))" (by congr))
				(f0 #"j = i → ms j = ms i" (by congr)) (f #"(c = ms j ∧ k = ms i) ∧ ms j = ms i → c = k" (mEqTrd anll (mEqTrd anr (opsSym anlr))))
				(hs #"(pNat N ∧ ∀ t (word_below N t → pr t mz ∈ D)) ∧ ((finiteNat i ∧ finiteNat j) ∧ pr i j ∈ ob_same N) → ob_goes D i j k c → pr k c ∈ ob_same N" (by taut s1 s2 u (word_below N i) ni l1 l2 e f0 f (ob_goes D i j k c)))
				(r #"pNat N ∧ ∀ t (word_below N t → pr t mz ∈ D) → ob_count D n m → pr n m ∈ ob_same N" (!! ob_count_ind k c i j a b v w g h hz hs))
				(by taut r s3)))

		# --A block more
		(theorem F ob_next_nat ((a b set)) #"finiteNat a ∧ b = ms a → finiteNat b"
			(proof (n #"finiteNat a → pNat (ms a)" (Lsyl pSuccNat indNatCv)) (e #"b = ms a → (pNat b ↔ pNat (ms a))" (by congr)) (f #"pNat b → finiteNat b" yi_fin) (by taut n e f)))
		(def F ob_most ((E N C class) (dummy y set)) wff #"ob_count E N C ∨ ∃ y ((finiteNat y ∧ y = ms C) ∧ ob_count E N y)")
		(def F local ob_either ((E B class) (dummy k c y set)) class
			#"relationClass k c (((finiteNat k ∧ ¬ paLT B k) ∧ ob_count E k c) ∨ ((finiteNat k ∧ paLT B k) ∧ ∃ y ((finiteNat y ∧ y = ms c) ∧ ob_count E k y)))")
		(theorem F ob_either_at ((E B class) (k c set) (bound y set))
			#"pr k c ∈ ob_either E B ↔ ((finiteNat k ∧ ¬ paLT B k) ∧ ob_count E k c) ∨ ((finiteNat k ∧ paLT B k) ∧ ∃ y ((finiteNat y ∧ y = ms c) ∧ ob_count E k y))" (proof (by member)))
		(theorem F ob_last_same ((b i set)) #"(finiteNat b ∧ finiteNat i) ∧ (¬ paLT b i ∧ paLT b (ms i)) → i = b"
			(proof
				(nb #"finiteNat b → pNat b" indNatCv) (ni #"finiteNat i → pNat i" indNatCv)
				(l #"(pNat b ∧ pNat i) ∧ paLT b (ms i) → ¬ paLT i b" (by lia :cert ((0 1))))
				(p #"(pNat i ∧ pNat b) ∧ (¬ paLT i b ∧ ¬ paLT b i) → i = b" yz_point)
				(by taut nb ni l p)))
		# the count of E goes on
		(theorem F ob_more_on ((D E class) (b i k y z set) (bound a v w k1 c1 i1 j1 x set))
			#"((finiteNat i ∧ finiteNat y) ∧ ((i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E) ∧ ob_count E i y)) ∧ (k = ms i ∧ ((pr i mz ∈ E ∧ z = ms y) ∨ (¬ pr i mz ∈ E ∧ z = y))) → ob_count E k z"
			(proof (t #"ob_count E i y → (finiteNat i ∧ finiteNat y) ∧ ob_goes E i y k z → ob_count E k z" (!! ob_count_next a v w k1 c1 i1 j1)) (by taut t (ob_goes E i y k z))))
		(theorem F ob_more_step ((D E class) (b i j k c set) (bound y z a v w k1 c1 i1 j1 x set))
			#"(finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ pr i j ∈ ob_either E b) → ob_goes D i j k c → pr k c ∈ ob_either E b"
			(proof
				(m1 #"pr i j ∈ ob_either E b ↔ ((finiteNat i ∧ ¬ paLT b i) ∧ ob_count E i j) ∨ ((finiteNat i ∧ paLT b i) ∧ ∃ y ((finiteNat y ∧ y = ms j) ∧ ob_count E i y))" (!! ob_either_at y))
				(m2 #"pr k c ∈ ob_either E b ↔ ((finiteNat k ∧ ¬ paLT b k) ∧ ob_count E k c) ∨ ((finiteNat k ∧ paLT b k) ∧ ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x))" (!! ob_either_at x))
				(nb #"finiteNat b → pNat b" indNatCv) (ni #"finiteNat i → pNat i" indNatCv) (nj #"finiteNat j → pNat j" indNatCv)
				(nk #"finiteNat i ∧ k = ms i → finiteNat k" ob_next_nat) (nc #"finiteNat j ∧ c = ms j → finiteNat c" ob_next_nat) (ncs #"c = j → (finiteNat c ↔ finiteNat j)" (by subst))
				(ek #"k = ms i → (paLT b k ↔ paLT b (ms i))" (by congr)) (ib #"i = b → (pr i mz ∈ D ↔ pr b mz ∈ D)" (by congr)) (lb #"i = b → (paLT b (ms i) ↔ paLT b (ms b))" (by congr)) (l0 #"pNat b → paLT b (ms b)" ordLtSuccSelf)
				(la #"(finiteNat b ∧ finiteNat i) ∧ (¬ paLT b i ∧ paLT b (ms i)) → i = b" ob_last_same) (l1 #"(pNat b ∧ pNat i) ∧ paLT b i → paLT b (ms i)" (by lia :cert ((0 1))))
				(ir #"pNat b → ¬ paLT b b" ordIrrefl) (li #"i = b → (paLT b i ↔ paLT b b)" (by congr))
				# the left part, to the same and to 1 more
				(t1 #"((finiteNat i ∧ finiteNat j) ∧ ((i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E) ∧ ob_count E i j)) ∧ (k = ms i ∧ ((pr i mz ∈ E ∧ c = ms j) ∨ (¬ pr i mz ∈ E ∧ c = j))) → ob_count E k c" (!! ob_more_on a v w k1 c1 i1 j1 x))
				(t2 #"((finiteNat i ∧ finiteNat j) ∧ ((i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E) ∧ ob_count E i j)) ∧ (k = ms i ∧ ((pr i mz ∈ E ∧ z = ms j) ∨ (¬ pr i mz ∈ E ∧ z = j))) → ob_count E k z" (!! ob_more_on a v w k1 c1 i1 j1 x))
				(t3 #"((finiteNat i ∧ finiteNat y) ∧ ((i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E) ∧ ob_count E i y)) ∧ (k = ms i ∧ ((pr i mz ∈ E ∧ z = ms y) ∨ (¬ pr i mz ∈ E ∧ z = y))) → ob_count E k z" (!! ob_more_on a v w k1 c1 i1 j1 x))
				(p1 #"c = j → ms c = ms j" (by congr)) (p2 #"c = ms j ∧ y = ms j → c = y" (mEqTrd anl (opsSym anr))) (p3 #"c = y → ms c = ms y" (by congr))
				(p4 #"z = ms c ∧ ms c = ms j → z = ms j" (mEqTrd anl anr)) (p5 #"z = ms c ∧ ms c = ms y → z = ms y" (mEqTrd anl anr)) (p6 #"z = ms j ∧ y = ms j → z = y" (mEqTrd anl (opsSym anr)))
				(q2 #"c = j ∧ z = ms c → z = ms j" (by taut p1 p4)) (q3 #"(c = ms j ∧ y = ms j) ∧ z = ms c → z = ms y" (by taut p2 p3 p5)) (q4 #"(c = j ∧ y = ms j) ∧ z = ms c → z = y" (by taut q2 p6))
				(w1 #"(finiteNat z ∧ z = ms c) ∧ ob_count E k z → (finiteNat z ∧ z = ms c) ∧ ob_count E k z" Lid) (w0 #"(finiteNat z ∧ z = ms c) ∧ ob_count E k z → ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x)" (by exi w1 z))
				(nc1 #"finiteNat c → pNat (ms c)" (Lsyl pSuccNat indNatCv))
				(x1 #"(((finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ finiteNat c)) ∧ (ob_goes D i j k c ∧ (i = b ∧ ob_count E i j))) ∧ (finiteNat z ∧ z = ms c) → ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x)" (by taut (ob_goes D i j k c) ib t2 q2 w0))
				(x2 #"((finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ finiteNat c)) ∧ (ob_goes D i j k c ∧ (i = b ∧ ob_count E i j)) → ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x)" (!! opsUseNat z (Lsyl nc1 (Lsyl anr anlr)) x1))
				(y1 #"(((finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ finiteNat c)) ∧ ((ob_goes D i j k c ∧ ¬ i = b) ∧ ((finiteNat y ∧ y = ms j) ∧ ob_count E i y))) ∧ (finiteNat z ∧ z = ms c) → ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x)" (by taut (ob_goes D i j k c) t3 q3 q4 w0))
				(y2 #"((finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ finiteNat c)) ∧ ((ob_goes D i j k c ∧ ¬ i = b) ∧ ((finiteNat y ∧ y = ms j) ∧ ob_count E i y)) → ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x)" (!! opsUseNat z (Lsyl nc1 (Lsyl anr anlr)) y1))
				(y3 #"(finiteNat y ∧ y = ms j) ∧ ob_count E i y → ((finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ finiteNat c)) ∧ (ob_goes D i j k c ∧ ¬ i = b) → ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x)" (by taut y2))
				(y4 #"(∃ y ((finiteNat y ∧ y = ms j) ∧ ob_count E i y)) → ((finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ finiteNat c)) ∧ (ob_goes D i j k c ∧ ¬ i = b) → ∃ x ((finiteNat x ∧ x = ms c) ∧ ob_count E k x)" (!! eex y y3))
				(g #"ob_goes D i j k c → k = ms i ∧ ((pr i mz ∈ D ∧ c = ms j) ∨ (¬ pr i mz ∈ D ∧ c = j))" Lid)
				(nall #"(finiteNat i ∧ finiteNat j) ∧ ob_goes D i j k c → finiteNat k ∧ finiteNat c" (by taut g nk nc ncs))
				(z1 #"(finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ (((finiteNat i ∧ finiteNat j) ∧ ob_goes D i j k c) ∧ (¬ paLT b i ∧ ob_count E i j)) → pr k c ∈ ob_either E b" (by taut m2 nall g t1 x2 nb ni ek ib lb l0 la))
				(z2 #"(finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ (((finiteNat i ∧ finiteNat j) ∧ ob_goes D i j k c) ∧ (paLT b i ∧ ∃ y ((finiteNat y ∧ y = ms j) ∧ ob_count E i y))) → pr k c ∈ ob_either E b" (by taut m2 nall g y4 nb ni ek l1 ir li))
				(by taut m1 z1 z2)))
		(theorem F ob_count_more ((Q wff) (D E class) (b n c set) (bound k d i j y z a v w g h k1 c1 i1 j1 x set) (q #"Q → finiteNat b ∧ ¬ pr b mz ∈ D") (e #"Q → (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E)"))
			#"Q → ob_count D n c → ob_most E n c"
			(proof
				(s #"(finiteNat b ∧ (¬ pr b mz ∈ D ∧ (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E))) ∧ ((finiteNat i ∧ finiteNat j) ∧ pr i j ∈ ob_either E b) → ob_goes D i j k d → pr k d ∈ ob_either E b" (!! ob_more_step y z a v w k1 c1 i1 j1 x))
				(hs #"Q ∧ ((finiteNat i ∧ finiteNat j) ∧ pr i j ∈ ob_either E b) → ob_goes D i j k d → pr k d ∈ ob_either E b" (by taut s q e))
				(m1 #"pr k d ∈ ob_either E b ↔ ((finiteNat k ∧ ¬ paLT b k) ∧ ob_count E k d) ∨ ((finiteNat k ∧ paLT b k) ∧ ∃ y ((finiteNat y ∧ y = ms d) ∧ ob_count E k y))" (!! ob_either_at y))
				(m2 #"pr n c ∈ ob_either E b ↔ ((finiteNat n ∧ ¬ paLT b n) ∧ ob_count E n c) ∨ ((finiteNat n ∧ paLT b n) ∧ ∃ y ((finiteNat y ∧ y = ms c) ∧ ob_count E n y))" (!! ob_either_at y))
				(o #"ob_count E mz mz" (!! ob_count_zero a v w)) (o1 #"k = mz ∧ d = mz → (ob_count E k d ↔ ob_count E mz mz)" (by congr)) (kn #"k = mz → (pNat k ↔ pNat mz)" (by congr)) (z0 #"pNat mz" pZeroNat) (kf #"pNat k → finiteNat k" yi_fin)
				(k2 #"k = mz → (paLT b k ↔ paLT b mz)" (by congr)) (nb #"finiteNat b → pNat b" indNatCv) (l #"pNat b → ¬ paLT b mz" (by lia))
				(hz #"Q → k = mz ∧ d = mz → pr k d ∈ ob_either E b" (by taut m1 o o1 kn z0 kf k2 nb l q))
				(r #"Q → ob_count D n c → pr n c ∈ ob_either E b" (!! ob_count_ind k d i j a g v w x h hz hs))
				(f #"ob_most E n c ↔ ob_count E n c ∨ ∃ y ((finiteNat y ∧ y = ms c) ∧ ob_count E n y)" Lbiid)
				(by taut r m2 f)))))
