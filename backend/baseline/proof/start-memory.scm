# Memory behind a `read` and a `mmap`, for the blocks in front of `compile`: what is read comes behind what is there, and a new area is zeros
(define-library (backend baseline proof start-memory)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(only (model yair raw area) pow2-num)
		(only (backend baseline proof regs-calls) word-bits)
		(only (backend baseline proof formulas) decls-text)
		(prefix (only (backend object proof octets) F) backend/object/proof/octets:)
		(prefix (only (backend baseline proof contracts) F) backend/baseline/proof/contracts:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-memory"))
		(import-unit F backend/object/proof/octets:F)
		(import-unit F backend/baseline/proof/contracts:F)

		# --The octets of the word 0
		(theorem F ys_least ((X class)) #"pNat X ∧ ¬ paLT mz X → X = mz"
			(proof
				(a #"pNat X → (pNat X ∧ pNat mz) ∧ ¬ paLT X mz" (by lia))
				(p #"(pNat X ∧ pNat mz) ∧ (¬ paLT X mz ∧ ¬ paLT mz X) → X = mz" yz_point)
				(by taut a p)))
		(theorem F ys_quotient_zero ((q k r set)) #"((finiteNat q ∧ finiteNat k) ∧ finiteNat r) ∧ (paLT r k ∧ pAdd (pMul q k) r = mz) → q = mz"
			(proof
				(nq #"finiteNat q → pNat q" indNatCv) (nk #"finiteNat k → pNat k" indNatCv) (nr #"finiteNat r → pNat r" indNatCv)
				(a #"(pNat k ∧ pNat r) ∧ paLT r k → paLT mz k" (by lia :cert ((0 1))))
				(m #"(pNat q ∧ pNat k) ∧ paLT mz k → ¬ paLT (pMul q k) q" yw_mul_more)
				(n #"pNat q → pNat k → pNat (pMul q k)" pMulNat)
				(l #"((pNat q ∧ pNat r) ∧ pNat (pMul q k)) ∧ (pAdd (pMul q k) r = mz ∧ ¬ paLT (pMul q k) q) → ¬ paLT mz q" (by lia :cert ((1 1) (0 1))))
				(z #"pNat q ∧ ¬ paLT mz q → q = mz" ys_least)
				(by taut nq nk nr a m n l z)))
		(theorem F ys_rem_zero ((x b set) (bound q set)) #"(x = mz ∧ finiteNat b) ∧ paRem x word_mod8 b → b = mz"
			(proof
				(nq #"finiteNat q → pNat q" indNatCv) (nb #"finiteNat b → pNat b" indNatCv)
				(d #"paRem x word_mod8 b → paLT b word_mod8 ∧ ∃ q (finiteNat q ∧ pAdd (pMul q word_mod8) b = x)" Lid)
				(e #"pAdd (pMul q word_mod8) b = x ∧ x = mz → pAdd (pMul q word_mod8) b = mz" (mEqTrd anl anr))
				(l #"(pNat q ∧ pNat b) ∧ pAdd (pMul q word_mod8) b = mz → ¬ paLT mz b" (by lia :cert ((0 1))))
				(z #"pNat b ∧ ¬ paLT mz b → b = mz" ys_least)
				(k #"finiteNat q ∧ pAdd (pMul q word_mod8) b = x → x = mz ∧ finiteNat b → b = mz" (by taut nq nb e l z))
				(k1 #"(∃ q (finiteNat q ∧ pAdd (pMul q word_mod8) b = x)) → x = mz ∧ finiteNat b → b = mz" (!! eex q k))
				(by taut d k1)))
		(theorem F ys_div_zero ((x k q set) (bound r set)) #"(x = mz ∧ (finiteNat q ∧ finiteNat k)) ∧ word_div x k q → q = mz"
			(proof
				(d #"word_div x k q → ∃ r (finiteNat r ∧ paLT r k ∧ pAdd (pMul q k) r = x)" Lid)
				(e #"pAdd (pMul q k) r = x ∧ x = mz → pAdd (pMul q k) r = mz" (mEqTrd anl anr))
				(z #"((finiteNat q ∧ finiteNat k) ∧ finiteNat r) ∧ (paLT r k ∧ pAdd (pMul q k) r = mz) → q = mz" ys_quotient_zero)
				(k1 #"finiteNat r ∧ paLT r k ∧ pAdd (pMul q k) r = x → x = mz ∧ (finiteNat q ∧ finiteNat k) → q = mz" (by taut e z))
				(k2 #"(∃ r (finiteNat r ∧ paLT r k ∧ pAdd (pMul q k) r = x)) → x = mz ∧ (finiteNat q ∧ finiteNat k) → q = mz" (!! eex r k1))
				(by taut d k2)))
		(theorem F ys_octet_zero ((x i b set) (bound k q set)) #"x = mz ∧ word_octet x i b → b = mz"
			(proof
				(o #"word_octet x i b → finiteNat x ∧ finiteNat i ∧ finiteNat b ∧ ((zEmpty i ∧ paRem x word_mod8 b) ∨ (¬ zEmpty i ∧ ∃ k ∃ q (finiteNat k ∧ finiteNat q ∧ word_power word_mod8 i k ∧ word_div x k q ∧ paRem q word_mod8 b)))" Lid)
				(e0 #"(x = mz ∧ finiteNat b) ∧ paRem x word_mod8 b → b = mz" (!! ys_rem_zero q))
				(d #"(x = mz ∧ (finiteNat q ∧ finiteNat k)) ∧ word_div x k q → q = mz" (!! ys_div_zero r))
				(e1 #"(q = mz ∧ finiteNat b) ∧ paRem q word_mod8 b → b = mz" (!! ys_rem_zero r))
				(k1 #"finiteNat k ∧ finiteNat q ∧ word_power word_mod8 i k ∧ word_div x k q ∧ paRem q word_mod8 b → x = mz ∧ finiteNat b → b = mz" (by taut d e1))
				(k2 #"(∃ k ∃ q (finiteNat k ∧ finiteNat q ∧ word_power word_mod8 i k ∧ word_div x k q ∧ paRem q word_mod8 b)) → x = mz ∧ finiteNat b → b = mz" (!! eex k (!! eex q k1)))
				(by taut o e0 k2)))

		# --A new area
		# octet i of the word at R, where J is the place of it in the zeros
		(theorem F ys_zero_octet ((M I K R class) (i b set) (bound s j t set))
			#"(((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ (word_below u8 i ∧ b = mz) → pr i b ∈ bytes_slice (seq_write M I (seq_rep mz K) K) R u8"
			(proof
				(m #"pr i b ∈ bytes_slice (seq_write M I (seq_rep mz K) K) R u8 ↔ word_below u8 i ∧ ∃ t (pAdd R i = t ∧ bytes_at (seq_write M I (seq_rep mz K) K) t b)" (!! yf_slice_at t))
				(ni #"word_below u8 i → pNat i" (word_belowNat Lid)) (nj #"finiteNat j → pNat j" indNatCv)
				(li #"word_below u8 i ↔ finiteNat i ∧ paLT i u8" Lbiid)
				(a #"(pNat (pAdd R i) ∧ pNat I) ∧ ¬ paLT (pAdd R i) I → ∃ j (finiteNat j ∧ pAdd I j = pAdd R i)" (!! ya_behind j))
				(a1 #"((pNat R ∧ pNat i) ∧ pNat I) ∧ ¬ paLT R I → (pNat (pAdd R i) ∧ pNat I) ∧ ¬ paLT (pAdd R i) I" (by lia :cert (#false ((0 1)))))
				(b0 #"(((pNat I ∧ pNat K) ∧ pNat R) ∧ (pNat i ∧ pNat j)) ∧ ((paLT i u8 ∧ pAdd I j = pAdd R i) ∧ ¬ paLT (pAdd I K) (pAdd R u8)) → paLT j K" (by lia :cert ((0 1) (2 1) (1 1))))
				(lj #"word_below K j ↔ finiteNat j ∧ paLT j K" Lbiid)
				(r #"bytes_at (seq_rep mz K) j b ↔ word_below K j ∧ b = mz" seq_repAt)
				(w #"pNat I → word_below K j → pAdd I j = s → (bytes_at (seq_write M I (seq_rep mz K) K) s b ↔ bytes_at (seq_rep mz K) j b)" seq_writeIn)
				(e #"pAdd I j = pAdd R i ∧ s = pAdd R i → pAdd I j = s" (mEqTrd anl (opsSym anr)))
				(e1 #"s = pAdd R i → pAdd R i = s" (opsSym Lid))
				(k0 #"(((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ (word_below u8 i ∧ b = mz)) ∧ (finiteNat j ∧ pAdd I j = pAdd R i)) ∧ (finiteNat s ∧ s = pAdd R i) → pAdd R i = s ∧ bytes_at (seq_write M I (seq_rep mz K) K) s b"
					(by taut ni nj li b0 lj r w e e1))
				(k1 #"(((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ (word_below u8 i ∧ b = mz)) ∧ (finiteNat j ∧ pAdd I j = pAdd R i)) ∧ (finiteNat s ∧ s = pAdd R i) → ∃ t (pAdd R i = t ∧ bytes_at (seq_write M I (seq_rep mz K) K) t b)" (by exi k0 s))
				(g #"((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ (word_below u8 i ∧ b = mz)) ∧ (finiteNat j ∧ pAdd I j = pAdd R i) → pNat (pAdd R i)" (by taut ni a1))
				(k2 #"((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ (word_below u8 i ∧ b = mz)) ∧ (finiteNat j ∧ pAdd I j = pAdd R i) → ∃ t (pAdd R i = t ∧ bytes_at (seq_write M I (seq_rep mz K) K) t b)" (!! opsUseNat s g k1))
				(k3 #"(((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ (word_below u8 i ∧ b = mz) → (∃ j (finiteNat j ∧ pAdd I j = pAdd R i)) → ∃ t (pAdd R i = t ∧ bytes_at (seq_write M I (seq_rep mz K) K) t b)" (!! opsElim j (exp k2)))
				(by taut ni a a1 k3 m)))
		(theorem F ys_zero_slice ((N M I K R class) (z set) (bound i b s j t x set)) # where N is the memory behind `mmap`
			#"(N = seq_write M I (seq_rep mz K) K ∧ bytes_seq (bytes_slice N R u8) u8) ∧ ((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ z = mz) → bytes_slice N R u8 = mem_raw_le u8 z"
			(proof
				(o #"z = z → (iterEdge i b (mem_raw_le u8 z) ↔ word_below u8 i ∧ word_octet z i b)" yo_w_leAt)
				(r #"z = z" mEqId)
				(d #"bytes_at (mem_raw_le u8 z) i b ↔ iterEdge i b (mem_raw_le u8 z)" biid)
				(n #"z = mz ∧ word_octet z i b → b = mz" (!! ys_octet_zero s t))
				(h #"(((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ (word_below u8 i ∧ b = mz) → pr i b ∈ bytes_slice (seq_write M I (seq_rep mz K) K) R u8" (!! ys_zero_octet s j t))
				(c #"N = seq_write M I (seq_rep mz K) K → (pr i b ∈ bytes_slice N R u8 ↔ pr i b ∈ bytes_slice (seq_write M I (seq_rep mz K) K) R u8)" (by congr))
				(x1 #"bytes_at (bytes_slice N R u8) i b ↔ pr i b ∈ bytes_slice N R u8" xEdge)
				(k #"N = seq_write M I (seq_rep mz K) K ∧ ((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ z = mz) → bytes_at (mem_raw_le u8 z) i b → bytes_at (bytes_slice N R u8) i b" (by taut o r d n h c x1))
				(k1 #"N = seq_write M I (seq_rep mz K) K ∧ ((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ z = mz) → ∀ i ∀ b (bytes_at (mem_raw_le u8 z) i b → bytes_at (bytes_slice N R u8) i b)" (!! iald i (!! iald b k)))
				(e #"(∀ i ∀ b (bytes_at (mem_raw_le u8 z) i b → bytes_at (bytes_slice N R u8) i b)) ∧ (bytes_seq (mem_raw_le u8 z) u8 ∧ bytes_seq (bytes_slice N R u8) u8) → mem_raw_le u8 z = bytes_slice N R u8" (!! ye_same i b s t x))
				(l #"pNat u8 ∧ pNat z → bytes_seq (mem_raw_le u8 z) u8" ya_le_octets)
				(n8 #"pNat u8" (by lia))
				(zz #"z = mz → (pNat z ↔ pNat mz)" (by congr)) (z0 #"pNat mz" pZeroNat)
				(s0 #"(N = seq_write M I (seq_rep mz K) K ∧ bytes_seq (bytes_slice N R u8) u8) ∧ ((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ z = mz) → mem_raw_le u8 z = bytes_slice N R u8" (by taut k1 e l n8 zz z0))
				(opsSym s0)))
		(theorem F pub ys_fresh_zero ((Q wff) (N M I K R class) (m #"Q → yi_memory N") (f #"Q → yw_fresh M K N I") (k #"Q → pNat K") (r #"Q → pNat R") (l #"Q → ¬ paLT R I") (u #"Q → ¬ paLT (pAdd I K) (pAdd R u8)") (a #"Q → ya_area N R u8"))
			#"Q → yw_get N R = mz"
			`(:steps
				(p "ym_page I → pNat I" yz_page_nat)
				(o "yi_memory N → ya_area N R u8 → bytes_seq (bytes_slice N R u8) u8" ya_area_octets)
				(z0 "(N = seq_write M I (seq_rep mz K) K ∧ bytes_seq (bytes_slice N R u8) u8) ∧ ((((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) ∧ z = mz) → bytes_slice N R u8 = mem_raw_le u8 z" (!! ys_zero_slice i b s j t x))
				(c "z = mz → (bytes_slice N R u8 = mem_raw_le u8 z ↔ bytes_slice N R u8 = mem_raw_le u8 mz)" (by congr))
				(k0 "z = mz → (N = seq_write M I (seq_rep mz K) K ∧ bytes_seq (bytes_slice N R u8) u8) ∧ (((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) → bytes_slice N R u8 = mem_raw_le u8 mz" (by taut z0 c))
				(k1 "(N = seq_write M I (seq_rep mz K) K ∧ bytes_seq (bytes_slice N R u8) u8) ∧ (((pNat I ∧ pNat K) ∧ pNat R) ∧ (¬ paLT R I ∧ ¬ paLT (pAdd I K) (pAdd R u8))) → bytes_slice N R u8 = mem_raw_le u8 mz" (ax_mp (ax_mp pZeroNat yn_number) (!! yi_val0 z k0)))
				(b0 "yb_bits u40 mz" ,(word-bits 0))
				(b1 "pMul u8 u8 = u40" ,(bkM-mul 8 8))
				(b2 "pMul u8 u8 = u40 → (yb_bits (pMul u8 u8) mz ↔ yb_bits u40 mz)" (by congr))
				(w "ya_word N R u8 mz ↔ (pNat R ∧ yb_bits (pMul u8 u8) mz) ∧ bytes_slice N R u8 = mem_raw_le u8 mz" Lbiid)
				(g "yi_memory N ∧ ya_area N R u8 → ya_word N R u8 mz → yw_get N R = mz" yp_get)
				(h "Q → bytes_slice N R u8 = mem_raw_le u8 mz" (by taut k1 p o m f k r l u a (yw_fresh M K N I)))
				(by taut h b0 b1 b2 w g m a r)))

		# --Octets that are read come behind those that are there
		(theorem F ys_slice_split ((M S J K class) (bound i b j k t s set)) #"(pNat S ∧ pNat J) ∧ pNat K → bytes_slice M S (pAdd J K) = bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K)"
			(proof
				(ni #"word_below (pAdd J K) i → pNat i" (word_belowNat Lid)) (nk #"word_below K k → pNat k" (word_belowNat Lid)) (nf #"finiteNat k → pNat k" indNatCv)
				(li #"word_below (pAdd J K) i ↔ finiteNat i ∧ paLT i (pAdd J K)" Lbiid) (lj #"word_below J i ↔ finiteNat i ∧ paLT i J" Lbiid) (lk #"word_below K k ↔ finiteNat k ∧ paLT k K" Lbiid)
				(m1 #"pr i b ∈ bytes_slice M S (pAdd J K) ↔ word_below (pAdd J K) i ∧ ∃ t (pAdd S i = t ∧ bytes_at M t b)" (!! yf_slice_at t))
				(m2 #"pr i b ∈ bytes_slice M S J ↔ word_below J i ∧ ∃ t (pAdd S i = t ∧ bytes_at M t b)" (!! yf_slice_at t))
				(m3 #"pr k b ∈ bytes_slice M (pAdd S J) K ↔ word_below K k ∧ ∃ t (pAdd (pAdd S J) k = t ∧ bytes_at M t b)" (!! yf_slice_at t))
				(c #"bytes_at (bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K)) i b ↔ bytes_at (bytes_slice M S J) i b ∨ ∃ k (bytes_at (bytes_slice M (pAdd S J) K) k b ∧ pAdd J k = i)" bytes_catAt)
				(x2 #"bytes_at (bytes_slice M S J) i b ↔ pr i b ∈ bytes_slice M S J" xEdge) (x3 #"bytes_at (bytes_slice M (pAdd S J) K) k b ↔ pr k b ∈ bytes_slice M (pAdd S J) K" xEdge)
				(as #"(pNat S ∧ pNat J) ∧ pNat k → pAdd S (pAdd J k) = pAdd (pAdd S J) k" (by lia))
				(cs #"pAdd J k = i → pAdd S (pAdd J k) = pAdd S i" (by congr))
				(sm #"pAdd S (pAdd J k) = pAdd (pAdd S J) k ∧ pAdd S (pAdd J k) = pAdd S i → pAdd S i = pAdd (pAdd S J) k" (mEqTrd (opsSym anr) anl))
				(ct #"pAdd S i = pAdd (pAdd S J) k → (pAdd S i = t ∧ bytes_at M t b ↔ pAdd (pAdd S J) k = t ∧ bytes_at M t b)" (by congr))
				(ce #"pAdd S i = pAdd (pAdd S J) k → ((∃ t (pAdd S i = t ∧ bytes_at M t b)) ↔ ∃ t (pAdd (pAdd S J) k = t ∧ bytes_at M t b))" (!! exeqd t ct))
				(w1 #"(pNat i ∧ pNat J) ∧ pNat K → paLT i J → paLT i (pAdd J K)" (by lia :cert ((0 1))))
				(cw #"pAdd J k = i → (paLT (pAdd J k) (pAdd J K) ↔ paLT i (pAdd J K))" (by congr))
				(w3 #"((pNat k ∧ pNat J) ∧ pNat K) ∧ paLT k K → paLT (pAdd J k) (pAdd J K)" (by lia :cert ((0 1)))) (w4 #"((pNat k ∧ pNat J) ∧ pNat K) ∧ paLT (pAdd J k) (pAdd J K) → paLT k K" (by lia :cert ((0 1))))
				(w2 #"(pNat k ∧ pNat J) ∧ pNat K → (paLT (pAdd J k) (pAdd J K) ↔ paLT k K)" (by taut w3 w4))
				(n5 #"finiteNat i → pNat i" indNatCv)
				(h #"(pNat i ∧ pNat J) ∧ ¬ paLT i J → ∃ k (finiteNat k ∧ pAdd J k = i)" (!! ya_behind k))
				# from the whole to its parts
				(r1 #"(((pNat S ∧ pNat J) ∧ pNat K) ∧ pr i b ∈ bytes_slice M S (pAdd J K)) ∧ (finiteNat k ∧ pAdd J k = i) → bytes_at (bytes_slice M (pAdd S J) K) k b ∧ pAdd J k = i" (by taut nf li lk m1 m3 x3 as cs sm ce cw w2))
				(r2 #"(((pNat S ∧ pNat J) ∧ pNat K) ∧ pr i b ∈ bytes_slice M S (pAdd J K)) ∧ (finiteNat k ∧ pAdd J k = i) → ∃ s (bytes_at (bytes_slice M (pAdd S J) K) s b ∧ pAdd J s = i)" (by exi r1 k))
				(r3 #"((pNat S ∧ pNat J) ∧ pNat K) ∧ pr i b ∈ bytes_slice M S (pAdd J K) → (∃ k (finiteNat k ∧ pAdd J k = i)) → ∃ s (bytes_at (bytes_slice M (pAdd S J) K) s b ∧ pAdd J s = i)" (!! opsElim k (exp r2)))
				(c0 #"bytes_at (bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K)) i b ↔ bytes_at (bytes_slice M S J) i b ∨ ∃ s (bytes_at (bytes_slice M (pAdd S J) K) s b ∧ pAdd J s = i)" bytes_catAt)
				(r4 #"((pNat S ∧ pNat J) ∧ pNat K) ∧ pr i b ∈ bytes_slice M S (pAdd J K) → bytes_at (bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K)) i b" (by taut ni li lj m1 m2 x2 h r3 c0))
				# and back
				(l1 #"bytes_at (bytes_slice M (pAdd S J) K) k b ∧ pAdd J k = i → ((pNat S ∧ pNat J) ∧ pNat K) ∧ finiteNat i → pr i b ∈ bytes_slice M S (pAdd J K)" (by taut nk li lk m1 m3 x3 as cs sm ce cw w2))
				(l2 #"(∃ k (bytes_at (bytes_slice M (pAdd S J) K) k b ∧ pAdd J k = i)) → ((pNat S ∧ pNat J) ∧ pNat K) ∧ finiteNat i → pr i b ∈ bytes_slice M S (pAdd J K)" (!! eex k l1))
				(ns #"pNat i → finiteNat i" yi_fin) (na #"pNat J → pNat k → pNat (pAdd J k)" pAddNat) (ne #"pAdd J k = i → (pNat (pAdd J k) ↔ pNat i)" (by congr))
				(fi #"bytes_at (bytes_slice M (pAdd S J) K) k b ∧ pAdd J k = i → pNat J → finiteNat i" (by taut nk m3 x3 ns na ne))
				(fe #"(∃ k (bytes_at (bytes_slice M (pAdd S J) K) k b ∧ pAdd J k = i)) → pNat J → finiteNat i" (!! eex k fi))
				(l3 #"((pNat S ∧ pNat J) ∧ pNat K) ∧ bytes_at (bytes_slice M S J) i b → pr i b ∈ bytes_slice M S (pAdd J K)" (by taut n5 li lj m1 m2 x2 w1))
				(p1 #"pair i b ∈ bytes_slice M S (pAdd J K) ↔ pr i b ∈ bytes_slice M S (pAdd J K)" Lbiid)
				(p2 #"pair i b ∈ bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K) ↔ bytes_at (bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K)) i b" (bicom xEdge))
				(e #"(pNat S ∧ pNat J) ∧ pNat K → (pair i b ∈ bytes_slice M S (pAdd J K) ↔ pair i b ∈ bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K))" (by taut p1 p2 c r4 l2 l3 fe))
				(z #"yi_pairs (bytes_slice M S (pAdd J K)) ∧ yi_pairs (bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K)) → (pNat S ∧ pNat J) ∧ pNat K → bytes_slice M S (pAdd J K) = bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K)" (!! yi_pairs_eq i b e))
				(y1 #"yi_pairs (bytes_slice M S (pAdd J K))" yf_slice_pairs)
				(y2 #"yi_pairs (relationClass i b (bytes_at (bytes_slice M S J) i b ∨ ∃ j (bytes_at (bytes_slice M (pAdd S J) K) j b ∧ pAdd J j = i)))" (!! yi_rel_pairs i b))
				(y3 #"yi_pairs (bytes_cat (bytes_slice M S J) J (bytes_slice M (pAdd S J) K))" y2)
				(by taut z y1 y3)))
		(theorem F ys_at_most ((R K class)) #"(pNat R ∧ pNat K) ∧ ¬ paLT K R → pAdd mz R = K ∨ paLT (pAdd mz R) K"
			(proof
				(n #"pNat R → pNat (pAdd mz R) ∧ pAdd mz R = R" (by lia))
				(c #"pAdd mz R = R → (paLT K (pAdd mz R) ↔ paLT K R)" (by congr))
				(e #"(pNat (pAdd mz R) ∧ pNat K) ∧ (¬ paLT (pAdd mz R) K ∧ ¬ paLT K (pAdd mz R)) → pAdd mz R = K" yz_point)
				(by taut n c e)))
		# what is at S before is as it was, and what was read is behind it
		(theorem F ys_read_first ((z set) (M N S J K R E class)) # with the octets z of the buffer
			#"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice N S (pAdd J R) = bytes_cat (bytes_slice M S J) J E ∧ (bytes_seq E R ∧ bytes_slice N S J = bytes_slice M S J)"
			(proof
				(a #"(pNat S ∧ pNat J) ∧ pNat R → bytes_slice N S (pAdd J R) = bytes_cat (bytes_slice N S J) J (bytes_slice N (pAdd S J) R)" (!! ys_slice_split i b j k t s))
				(o #"((pNat (pAdd S J) ∧ pNat K) ∧ (pNat S ∧ pNat J)) ∧ (¬ paLT S (pAdd (pAdd S J) K) ∨ ¬ paLT (pAdd S J) (pAdd S J)) → bytes_slice (seq_write M (pAdd S J) z K) S J = bytes_slice M S J" yf_other)
				(c #"seq_of z K seq_octets → pNat (pAdd S J) → bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K = z" yf_same)
				(d #"((pNat (pAdd S J) ∧ pNat mz) ∧ (pNat R ∧ pNat K)) ∧ ¬ paLT K (pAdd mz R) → bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R = bytes_slice (seq_write M (pAdd S J) z K) (pAdd (pAdd S J) mz) R" obl_sliceSlice)
				(n1 #"pNat S ∧ pNat J → pNat (pAdd S J) ∧ ¬ paLT (pAdd S J) (pAdd S J)" (by lia)) (n0 #"pNat mz" pZeroNat) (n2 #"pNat R → pAdd mz R = R" (by lia)) (n3 #"pNat S ∧ pNat J → pAdd (pAdd S J) mz = pAdd S J" (by lia))
				(c2 #"pAdd mz R = R → (paLT K (pAdd mz R) ↔ paLT K R)" (by congr))
				(c3 #"pAdd (pAdd S J) mz = pAdd S J → bytes_slice (seq_write M (pAdd S J) z K) (pAdd (pAdd S J) mz) R = bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) R" (by congr))
				(c4 #"bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K = z → bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R = bytes_slice z mz R" (by congr))
				(c5 #"N = seq_write M (pAdd S J) z K → bytes_slice N (pAdd S J) R = bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) R ∧ bytes_slice N S J = bytes_slice (seq_write M (pAdd S J) z K) S J" (iand (by congr) (by congr)))
				(q #"bytes_seq z K ↔ seq_of z K seq_octets" seq_bytes)
				(g1 #"bytes_slice N S J = bytes_slice (seq_write M (pAdd S J) z K) S J ∧ bytes_slice (seq_write M (pAdd S J) z K) S J = bytes_slice M S J → bytes_slice N S J = bytes_slice M S J" (mEqTrd anl anr))
				(G #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice N S J = bytes_slice M S J" (by taut c5 o n1 g1))
				# the octets behind: in the whole buffer, then in the part of it that was read
				(g2 #"bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R = bytes_slice (seq_write M (pAdd S J) z K) (pAdd (pAdd S J) mz) R ∧ bytes_slice (seq_write M (pAdd S J) z K) (pAdd (pAdd S J) mz) R = bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) R → bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) R = bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R" (opsSym (mEqTrd anl anr)))
				(u1 #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) R = bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R" (by taut d n1 n0 n2 c2 c3 n3 g2))
				(g3 #"bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R = bytes_slice z mz R ∧ E = bytes_slice z mz R → bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R = E" (mEqTrd anl (opsSym anr)))
				(u2 #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice (bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) K) mz R = E" (by taut c q n1 c4 g3))
				(u0 #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice N (pAdd S J) R = bytes_slice (seq_write M (pAdd S J) z K) (pAdd S J) R" (by taut c5))
				(u3 #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice N (pAdd S J) R = E" (mEqTrd u0 (mEqTrd u1 u2)))
				(h #"bytes_slice N S J = bytes_slice M S J ∧ bytes_slice N (pAdd S J) R = E → bytes_cat (bytes_slice N S J) J (bytes_slice N (pAdd S J) R) = bytes_cat (bytes_slice M S J) J E" (by congr))
				(v0 #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice N S (pAdd J R) = bytes_cat (bytes_slice N S J) J (bytes_slice N (pAdd S J) R)" (by taut a))
				(v #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_slice N S (pAdd J R) = bytes_cat (bytes_slice M S J) J E" (mEqTrd v0 (Lsyl h (iand G u3))))
				(e #"bytes_seq z K → pNat mz → pNat R → (pAdd mz R = K ∨ paLT (pAdd mz R) K) → bytes_seq (bytes_slice z mz R) R" bytes_sliceSeq)
				(e1 #"(pNat R ∧ pNat K) ∧ ¬ paLT K R → pAdd mz R = K ∨ paLT (pAdd mz R) K" ys_at_most)
				(e2 #"E = bytes_slice z mz R → (bytes_seq E R ↔ bytes_seq (bytes_slice z mz R) R)" (by congr))
				(w #"(((pNat S ∧ pNat J) ∧ (pNat K ∧ pNat R)) ∧ ¬ paLT K R) ∧ ((bytes_seq z K ∧ E = bytes_slice z mz R) ∧ N = seq_write M (pAdd S J) z K) → bytes_seq E R" (by taut e e1 e2 n0))
				(iand v (iand w G))))

		# --The reads, one after another
		# from n octets d and the trace h to those behind a `read` that gave the j octets e
		(def F ys_read_step ((dummy v w n d h k j e set)) class
			#"relationClass v w (∃ n ∃ d ∃ h ∃ k ∃ j ∃ e (v = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ w = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h))))))")
		# the trace goes from B to H by reads that gave the N octets D in all
		(def F ys_reads ((B N D H class) (dummy a b set)) wff #"∃ a ∃ b ((a = pr mz (pr bytes_empty B) ∧ b = pr N (pr D H)) ∧ reaches ys_read_step a b)")
		(theorem F pub ys_reads_none ((B class) (bound a b c d set)) #"ys_reads B mz bytes_empty B"
			(proof
				(r #"reaches ys_read_step a a" reaches_refl)
				(k0 #"a = pr mz (pr bytes_empty B) → (a = pr mz (pr bytes_empty B) ∧ a = pr mz (pr bytes_empty B)) ∧ reaches ys_read_step a a" (by taut r))
				(k1 #"a = pr mz (pr bytes_empty B) → ∃ c ∃ d ((c = pr mz (pr bytes_empty B) ∧ d = pr mz (pr bytes_empty B)) ∧ reaches ys_read_step c d)" (by exi k0 a a))
				(s #"is_set (pr mz (pr bytes_empty B))" ym_pair_set)
				(ax_mp s (!! yi_val0 a k1))))
		(theorem F ys_read_step_at ((b v n d h k j e set) (bound n1 d1 h1 k1 j1 e1 set))
			#"b = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)))) → related ys_read_step b v"
			(proof
				(s0 #"b = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)))) → b = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h))))" Lid)
				(s1 #"b = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)))) → ∃ n1 ∃ d1 ∃ h1 ∃ k1 ∃ j1 ∃ e1 (b = pr n1 (pr d1 h1) ∧ ((pAdd n1 k1 = u100000000 ∧ (¬ j1 = mz ∧ ¬ paLT k1 j1)) ∧ (bytes_seq e1 j1 ∧ v = pr (pAdd n1 j1) (pr (bytes_cat d1 n1 e1) (pr (linux_amd64_readEvent mz k1 j1 e1) h1)))))" (by exi s0 n d h k j e))
				(m #"pair b v ∈ ys_read_step ↔ ∃ n1 ∃ d1 ∃ h1 ∃ k1 ∃ j1 ∃ e1 (b = pr n1 (pr d1 h1) ∧ ((pAdd n1 k1 = u100000000 ∧ (¬ j1 = mz ∧ ¬ paLT k1 j1)) ∧ (bytes_seq e1 j1 ∧ v = pr (pAdd n1 j1) (pr (bytes_cat d1 n1 e1) (pr (linux_amd64_readEvent mz k1 j1 e1) h1)))))" (by member))
				(r #"related ys_read_step b v ↔ pair b v ∈ ys_read_step" Lbiid)
				(by taut s1 m r)))
		(theorem F ys_reads_more ((B class) (n d h k j e set) (bound a b v n1 d1 h1 k1 j1 e1 set))
			#"ys_reads B n d h → (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ bytes_seq e j → ys_reads B (pAdd n j) (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)"
			(proof
				(s #"b = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)))) → related ys_read_step b v" (!! ys_read_step_at n1 d1 h1 k1 j1 e1))
				(t #"reaches ys_read_step a b ∧ related ys_read_step b v → reaches ys_read_step a v" reaches_step)
				(x0 #"v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)) ∧ (((a = pr mz (pr bytes_empty B) ∧ b = pr n (pr d h)) ∧ reaches ys_read_step a b) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ bytes_seq e j)) → (a = pr mz (pr bytes_empty B) ∧ v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h))) ∧ reaches ys_read_step a v" (by taut s t))
				(x1 #"v = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)) ∧ (((a = pr mz (pr bytes_empty B) ∧ b = pr n (pr d h)) ∧ reaches ys_read_step a b) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ bytes_seq e j)) → ys_reads B (pAdd n j) (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)" (by exi x0 a v))
				(w #"is_set (pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)))" ym_pair_set)
				(x2 #"((a = pr mz (pr bytes_empty B) ∧ b = pr n (pr d h)) ∧ reaches ys_read_step a b) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ bytes_seq e j) → ys_reads B (pAdd n j) (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)" (ax_mp w (!! yi_val0 v (exp x1))))
				(x3 #"(∃ a ∃ b ((a = pr mz (pr bytes_empty B) ∧ b = pr n (pr d h)) ∧ reaches ys_read_step a b)) → (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ bytes_seq e j → ys_reads B (pAdd n j) (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)" (!! eex a (!! eex b (exp x2))))
				x3))
		# the loop: a `read` behind the n octets at S that gave something
		(theorem F ys_reads_got0 ((B M S N class) (n d h k j e z set) (bound a b v n1 d1 h1 k1 j1 e1 set))
			#"(((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M S n) h ∧ d = bytes_slice M S n) ∧ ((bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k)) → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)"
			(proof
				(g #"yi_got k z j e ↔ (linux_amd64_count k j ∧ e = bytes_slice z mz j) ∨ (linux_amd64_error j ∧ e = bytes_empty)" Lbiid)
				(c0 #"linux_amd64_count k j ↔ pNat j ∧ ¬ paLT k j" Lbiid)
				(f #"(((pNat S ∧ pNat n) ∧ (pNat k ∧ pNat j)) ∧ ¬ paLT k j) ∧ ((bytes_seq z k ∧ e = bytes_slice z mz j) ∧ N = seq_write M (pAdd S n) z k) → bytes_slice N S (pAdd n j) = bytes_cat (bytes_slice M S n) n e ∧ (bytes_seq e j ∧ bytes_slice N S n = bytes_slice M S n)" ys_read_first)
				(o #"d = bytes_slice M S n → bytes_cat d n e = bytes_cat (bytes_slice M S n) n e" (by congr))
				(q #"bytes_slice N S (pAdd n j) = bytes_cat (bytes_slice M S n) n e ∧ bytes_cat d n e = bytes_cat (bytes_slice M S n) n e → bytes_cat d n e = bytes_slice N S (pAdd n j)" (mEqTrd anr (opsSym anl)))
				(r #"ys_reads B n d h → (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ bytes_seq e j → ys_reads B (pAdd n j) (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)" (!! ys_reads_more a b v n1 d1 h1 k1 j1 e1))
				(s1 #"d = bytes_slice M S n → (ys_reads B n d h ↔ ys_reads B n (bytes_slice M S n) h)" (by congr))
				(s2 #"bytes_cat d n e = bytes_slice N S (pAdd n j) → (ys_reads B (pAdd n j) (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h) ↔ ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h))" (by congr))
				(k0 #"(((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M S n) h ∧ d = bytes_slice M S n) ∧ ((bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k)) → (((pNat S ∧ pNat n) ∧ (pNat k ∧ pNat j)) ∧ ¬ paLT k j) ∧ ((bytes_seq z k ∧ e = bytes_slice z mz j) ∧ N = seq_write M (pAdd S n) z k)" (by taut g c0))
				(by taut k0 f o q r s1 s2)))
		(theorem F pub ys_reads_got ((B M S N class) (n h k j e set) (bound d z a b v n1 d1 h1 k1 j1 e1 set))
			#"(((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M S n) h ∧ bytes_seq (bytes_slice M S n) n) ∧ yw_got M (pAdd S n) k N j e) → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)"
			(proof
				(w #"yw_got M (pAdd S n) k N j e → ∃ z ((bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k)" Lid)
				(m #"bytes_seq (bytes_slice M S n) n → ∃ d d = bytes_slice M S n" bytes_materialize)
				(t0 #"(((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M S n) h ∧ d = bytes_slice M S n) ∧ ((bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k)) → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)" (!! ys_reads_got0 a b v n1 d1 h1 k1 j1 e1))
				(t1 #"(bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k → d = bytes_slice M S n → (((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ys_reads B n (bytes_slice M S n) h → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)" (by taut t0))
				(t2 #"(∃ z ((bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k)) → d = bytes_slice M S n → (((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ys_reads B n (bytes_slice M S n) h → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)" (!! eex z t1))
				(t3 #"d = bytes_slice M S n → (∃ z ((bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k)) → (((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ys_reads B n (bytes_slice M S n) h → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)" (by taut t2))
				(t4 #"(∃ d d = bytes_slice M S n) → (∃ z ((bytes_seq z k ∧ yi_got k z j e) ∧ N = seq_write M (pAdd S n) z k)) → (((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ys_reads B n (bytes_slice M S n) h → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)" (!! eex d t3))
				(by taut w m t4)))
		(define mm0
			(decls-text F '("../../object/proof/octets.mm0" "contracts.mm0")
				"Written by `../tests/safe.sh`: memory behind a `read` and a `mmap`, for the blocks in front of `compile`"))
))
