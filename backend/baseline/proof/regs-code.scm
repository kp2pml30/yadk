# Octets of the old compiler's lists as the first ones of a word that is stored
(define-library (backend baseline proof regs-code)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof regs-octets) F) backend/baseline/proof/regs-octets:)
		(prefix (only (backend object proof leword) F) backend/object/proof/leword:)
		(prefix (only (backend amd64-baseline proof text) F) backend/amd64-baseline/proof/text:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/regs-code"))
		(import-unit F backend/baseline/proof/regs-octets:F)
		(import-unit F backend/object/proof/leword:F)
		(import-unit F backend/amd64-baseline/proof/text:F)

		(def F rl_starts ((K W N O class) (dummy i b set)) wff #"(sx_isList abs_byte O ∧ natv (list_len O) = N) ∧ ∀ i ∀ b (pr i b ∈ sxd_bytes O → pr i b ∈ mem_raw_le K W)")
		(theorem F rl_starts_open ((K W N O class) (bound i b set)) #"rl_starts K W N O → (sx_isList abs_byte O ∧ natv (list_len O) = N) ∧ ∀ i ∀ b (pr i b ∈ sxd_bytes O → pr i b ∈ mem_raw_le K W)" (proof Lid))
		(theorem F rl_starts_at_1 ((K W N O class) (i b set) (bound x y set)) #"rl_starts K W N O → pr i b ∈ sxd_bytes O → pr i b ∈ mem_raw_le K W"
			(proof
				(o #"rl_starts K W N O → ∀ x ∀ y (pr x y ∈ sxd_bytes O → pr x y ∈ mem_raw_le K W)" (yz_right (!! rl_starts_open x y)))
				(by inst o i b)))
		(theorem F rl_starts_at ((K W N O class) (i b set)) #"rl_starts K W N O → pr i b ∈ sxd_bytes O → pr i b ∈ mem_raw_le K W" (with-dummies (x y) 'rl_starts_at_1))
		(theorem F rl_starts_list ((K W N O class)) #"rl_starts K W N O → sx_isList abs_byte O ∧ natv (list_len O) = N" (with-dummies (i b) '(yz_left rl_starts_open)))
		(theorem F rl_starts_of ((Q wff) (K W N O class) (bound i b set) (n #"Q → sx_isList abs_byte O ∧ natv (list_len O) = N") (h #"Q → pr i b ∈ sxd_bytes O → pr i b ∈ mem_raw_le K W")) #"Q → rl_starts K W N O"
			(proof
				(a #"Q → ∀ i ∀ b (pr i b ∈ sxd_bytes O → pr i b ∈ mem_raw_le K W)" (!! iald i (!! iald b h)))
				(iand n a)))
		(theorem F rl_len_none () #"natv (list_len sx_Nil) = mz" (proof (e #"list_len sx_Nil = sx_Z" abs_lenNil) (mEqTr (ax_mp e natvEq) natv_Z)))
		(theorem F rl_starts_none_at ((K W class) (bound i b set)) #"T. → rl_starts K W mz sx_Nil"
			(proof
				(l #"sx_isList abs_byte sx_Nil" sx_isList_Nil)
				(z #"natv (list_len sx_Nil) = mz" rl_len_none)
				(n #"¬ pr i b ∈ sxd_bytes sx_Nil" rl_none_at)
				(a #"T. → sx_isList abs_byte sx_Nil ∧ natv (list_len sx_Nil) = mz" (by taut l z))
				(h #"T. → pr i b ∈ sxd_bytes sx_Nil → pr i b ∈ mem_raw_le K W" (by taut n))
				(!! rl_starts_of i b a h)))
		(theorem F pub rl_starts_none ((K W class)) #"rl_starts K W mz sx_Nil" (with-dummies (i b) '(ax_mp tru rl_starts_none_at)))

		# --1 more octet
		(theorem F rl_cons_sub ((G wff) (H S T class) (i b set) (bound j set) (h #"G → pr j b ∈ S → pr j b ∈ T")) #"G → pr i b ∈ seq_cons H S → pr i b ∈ seq_cons H T"
			(proof
				(a #"pr i b ∈ bytes_cat (bytes_one H) (ms mz) S ↔ bytes_at (bytes_one H) i b ∨ ∃ j (bytes_at S j b ∧ pAdd (ms mz) j = i)" (by member))
				(c #"pr i b ∈ bytes_cat (bytes_one H) (ms mz) T ↔ bytes_at (bytes_one H) i b ∨ ∃ j (bytes_at T j b ∧ pAdd (ms mz) j = i)" (by member))
				(xa #"bytes_at S j b ↔ pr j b ∈ S" xEdge)
				(xb #"bytes_at T j b ↔ pr j b ∈ T" xEdge)
				(k #"G → bytes_at S j b ∧ pAdd (ms mz) j = i → bytes_at T j b ∧ pAdd (ms mz) j = i" (by taut xa xb h))
				(k2 #"G → (∃ j (bytes_at S j b ∧ pAdd (ms mz) j = i)) → ∃ j (bytes_at T j b ∧ pAdd (ms mz) j = i)" (!! eximd j k))
				(r #"G → pr i b ∈ bytes_cat (bytes_one H) (ms mz) S → pr i b ∈ bytes_cat (bytes_one H) (ms mz) T" (by taut a c k2))
				r))
		(define more #"((pNat K ∧ pNat Q) ∧ (H ∈ abs_byte ∧ X = pAdd (pMul u100 Q) (natv H))) ∧ rl_starts K Q N O")
		(theorem F rl_starts_more_at ((K X Q H N O class) (bound i b j set)) #"((pNat K ∧ pNat Q) ∧ (H ∈ abs_byte ∧ X = pAdd (pMul u100 Q) (natv H))) ∧ rl_starts K Q N O → rl_starts (ms K) X (ms N) (sx_Cons H O)"
			`(:steps
				(l #"rl_starts K Q N O → sx_isList abs_byte O ∧ natv (list_len O) = N" rl_starts_list)
				(hb #"H ∈ abs_byte → sx_isNat H ∧ paLT (natv H) u100" abs_byteE)
				(hn #"sx_isNat H → pNat (natv H)" natvNat)
				(ol #"sx_isList abs_byte O → sx_isList sxt_Nat O ∧ bytes_seq (sxd_bytes O) (natv (list_len O))" abs_octSeq)
				(cl #"H ∈ abs_byte ∧ sx_isList abs_byte O → sx_isList abs_byte (sx_Cons H O)" (imp sx_isList_Cons))
				(ll #"sx_isNat H → sx_isList sxt_Nat O → natv (list_len (sx_Cons H O)) = ms (natv (list_len O))" abs_wLen)
				(ls #"natv (list_len (sx_Cons H O)) = ms (natv (list_len O)) ∧ natv (list_len O) = N → natv (list_len (sx_Cons H O)) = ms N" (mEqTrd anl (Lsyl Tsuceq anr)))
				(e1 #"sx_isNat H → sx_isList sxt_Nat O → sxd_bytes (sx_Cons H O) = seq_cons (natv H) (sxd_bytes O)" sxd_bytesCons)
				(e2 #"(pNat K ∧ pNat Q) ∧ ((pNat (natv H) ∧ paLT (natv H) u100) ∧ X = pAdd (pMul u100 Q) (natv H)) → mem_raw_le (ms K) X = seq_cons (natv H) (mem_raw_le K Q)" obl_leWord)
				(c1 #"sxd_bytes (sx_Cons H O) = seq_cons (natv H) (sxd_bytes O) → (pr i b ∈ sxd_bytes (sx_Cons H O) ↔ pr i b ∈ seq_cons (natv H) (sxd_bytes O))" (by congr))
				(c2 #"mem_raw_le (ms K) X = seq_cons (natv H) (mem_raw_le K Q) → (pr i b ∈ mem_raw_le (ms K) X ↔ pr i b ∈ seq_cons (natv H) (mem_raw_le K Q))" (by congr))
				(a #"rl_starts K Q N O → pr j b ∈ sxd_bytes O → pr j b ∈ mem_raw_le K Q" rl_starts_at)
				(s #"rl_starts K Q N O → pr i b ∈ seq_cons (natv H) (sxd_bytes O) → pr i b ∈ seq_cons (natv H) (mem_raw_le K Q)" (!! rl_cons_sub j a))
				(n ,(string-append more #" → sx_isList abs_byte (sx_Cons H O) ∧ natv (list_len (sx_Cons H O)) = ms N") (by taut l hb ol cl ll ls))
				(h ,(string-append more #" → pr i b ∈ sxd_bytes (sx_Cons H O) → pr i b ∈ mem_raw_le (ms K) X") (by taut l hb hn ol e1 e2 c1 c2 s))
				(!! rl_starts_of i b n h)))
		(theorem F pub rl_starts_more ((K X Q H N O class)) #"((pNat K ∧ pNat Q) ∧ (H ∈ abs_byte ∧ X = pAdd (pMul u100 Q) (natv H))) ∧ rl_starts K Q N O → rl_starts (ms K) X (ms N) (sx_Cons H O)"
			(with-dummies (i b j) 'rl_starts_more_at))

		# --What a store puts
		(define put #"(yw_low M P K W ∧ pNat K) ∧ (rl_starts u8 W N O ∧ ¬ paLT K N)")
		(theorem F rl_low_at_1 ((M P K W class) (i b set) (bound x y set)) #"yw_low M P K W → pNat P ∧ (word_below K i → (pr (pAdd P i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W))"
			(proof
				(o #"yw_low M P K W → pNat P ∧ ∀ x ∀ y (word_below K x → (pr (pAdd P x) y ∈ M ↔ pr x y ∈ mem_raw_le u8 W))" Lid)
				(o2 #"yw_low M P K W → ∀ x ∀ y (word_below K x → (pr (pAdd P x) y ∈ M ↔ pr x y ∈ mem_raw_le u8 W))" (yz_right o))
				(a #"yw_low M P K W → (word_below K i → (pr (pAdd P i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W))" (by inst o2 i b))
				(iand (yz_left o) a)))
		(theorem F rl_low_at ((M P K W class) (i b set)) #"yw_low M P K W → pNat P ∧ (word_below K i → (pr (pAdd P i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W))" (with-dummies (x y) 'rl_low_at_1))
		(theorem F rl_below_up ((L K I class)) #"(pNat L ∧ (pNat K ∧ pNat I)) ∧ ¬ paLT K L → paLT I L → paLT I K" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F rl_starts_put_at ((R M P K W N O class) (bound i b set)) #"(yw_low M P K W ∧ pNat K) ∧ (rl_starts u8 W N O ∧ ¬ paLT K N) → rl_octets R M P O"
			`(:steps
				(l #"rl_starts u8 W N O → sx_isList abs_byte O ∧ natv (list_len O) = N" rl_starts_list)
				(cn #"natv (list_len O) = N → (paLT K (natv (list_len O)) ↔ paLT K N)" (by congr))
				(a #"rl_starts u8 W N O → pr i b ∈ sxd_bytes O → pr i b ∈ mem_raw_le u8 W" rl_starts_at)
				(w #"yw_low M P K W → pNat P ∧ (word_below K i → (pr (pAdd P i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W))" rl_low_at)
				(z #"sx_isList abs_byte O → pr i b ∈ sxd_bytes O → word_below (natv (list_len O)) i" (!! rl_byte_in i b))
				(s #"sx_isList abs_byte O → sx_isList sxt_Nat O ∧ bytes_seq (sxd_bytes O) (natv (list_len O))" abs_octSeq)
				(sn #"bytes_seq (sxd_bytes O) (natv (list_len O)) → pNat (natv (list_len O))" bytes_nat)
				(nj #"word_below (natv (list_len O)) i → pNat i" (word_belowNat Lid))
				(u #"(pNat (natv (list_len O)) ∧ (pNat K ∧ pNat i)) ∧ ¬ paLT K (natv (list_len O)) → paLT i (natv (list_len O)) → paLT i K" rl_below_up)
				(n ,(string-append put #" → pNat P ∧ sx_isList abs_byte O") (by taut l w))
				(h ,(string-append put #" → pr i b ∈ sxd_bytes O → pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M") (by taut l cn a w z s sn nj u (word_below (natv (list_len O)) i) (word_below K i)))
				(!! rl_octets_of i b n h)))
		(theorem F pub rl_starts_put ((R M P K W N O class)) #"(yw_low M P K W ∧ pNat K) ∧ (rl_starts u8 W N O ∧ ¬ paLT K N) → rl_octets R M P O" (with-dummies (i b) 'rl_starts_put_at))
))
