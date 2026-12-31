(define-library (backend baseline proof raw-elf-storeedge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-forgetedge) F) backend/baseline/proof/raw-elf-forgetedge:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-storeedge"))
		(import-unit F backend/baseline/proof/raw-elf-forgetedge:F)

		(def F rbe_accessActions ((T P K L O Y D A C W N class) (dummy i v b x set)) wff
			#"(O = ord_na ∧ N = K ∧ W = relationClass i v (word_below K i ∧ ∃ b ∃ x (x = Y ∧ word_octet x i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C))) ∨ ((¬ O = ord_na ∧ L = K) ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O Y) D A C))")
		(theorem F pub rbe_accessCases ((T P K L O Y D A C W N class))
			#"ym_access P K L O ∧ ym_actions T P K O Y D A C W N → rbe_accessActions T P K L O Y D A C W N"
			(proof
				(access #"ym_access P K L O → (ym_size K ∧ ym_size L) ∧ (¬ O = ord_na → L = K) ∧ ∃ n (finiteNat n ∧ P = pMul L n) ∧ ¬ paLT word_mod64 (pAdd P K)" Lid)
				(align #"ym_access P K L O → ¬ O = ord_na → L = K" (Lsyl anlr (Lsyl anl access)))
				(acts #"ym_actions T P K O Y D A C W N → (O = ord_na ∧ N = K ∧ W = ym_octets T P K O Y D A C) ∨ (¬ O = ord_na ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O Y) D A C))" Lid)
				(out #"(O = ord_na ∧ N = K ∧ W = ym_octets T P K O Y D A C) ∨ ((¬ O = ord_na ∧ L = K) ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) O Y) D A C)) → rbe_accessActions T P K L O Y D A C W N" Lid)
				(by taut align acts out)))

		(def F rbe_storeFx ((M G D C A K L B O P Y W N class)) wff
			#"((yb_at G A (yb_bv u40) P ∧ yb_at G B (yb_bv (pMul u8 K)) Y) ∧ yb_bits (pMul u8 K) Y) ∧ (ym_access P K L O ∧ ym_mapped M P K ∧ ym_store_order O) ∧ (ym_actions kind_write P K O Y (ym_deps D B) (ym_deps D A) C W N ∧ rbe_accessActions kind_write P K L O Y (ym_deps D B) (ym_deps D A) C W N)")
		(theorem F rbe_storeUse ((M class) (u g d c e t n a k l b o j set) (bound p y w m set) (Q wff)
				(h #"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ yb_bits (pMul u8 k) y) ∧ (ym_access p k l o ∧ ym_mapped M p k ∧ ym_store_order o)) ∧ (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j) → Q"))
			#"ym_do_step M g d c e t n (ym_store a k l b o) j u → Q"
			(proof (by cases (open ym_do_step) h)))
		(theorem F rbe_storePack ((M class) (u g d c e t n a k l b o j p1 y1 w1 m1 set) (bound p y w m set))
			#"(((yb_at g a (yb_bv u40) p1 ∧ yb_at g b (yb_bv (pMul u8 k)) y1) ∧ yb_bits (pMul u8 k) y1) ∧ (ym_access p1 k l o ∧ ym_mapped M p1 k ∧ ym_store_order o)) ∧ (ym_actions kind_write p1 k o y1 (ym_deps d b) (ym_deps d a) c w1 m1 ∧ u = ym_state g d c e (bytes_cat t n w1) (pAdd n m1) j) → ∃ p ∃ y ∃ w ∃ m (rbe_storeFx M g d c a k l b o p y w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j)"
			(proof
				(one #"(((yb_at g a (yb_bv u40) p1 ∧ yb_at g b (yb_bv (pMul u8 k)) y1) ∧ yb_bits (pMul u8 k) y1) ∧ (ym_access p1 k l o ∧ ym_mapped M p1 k ∧ ym_store_order o)) ∧ (ym_actions kind_write p1 k o y1 (ym_deps d b) (ym_deps d a) c w1 m1 ∧ u = ym_state g d c e (bytes_cat t n w1) (pAdd n m1) j) → rbe_storeFx M g d c a k l b o p1 y1 w1 m1 ∧ u = ym_state g d c e (bytes_cat t n w1) (pAdd n m1) j" (iand (iand anl (iand anrl (Lsyl rbe_accessCases (iand (Lsyl anll anlr) anrl)))) anrr))
				(by exi one p1 y1 w1 m1)))
		(theorem F pub rbe_invertStore ((W L M class) (s u g d c e t n i a k l b o j set) (bound p y w m set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_do (ym_store a k l b o) j → ∃ p ∃ y ∃ w ∃ m (rbe_storeFx M g d c a k l b o p y w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j)"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_do (ym_store a k l b o) j → (related (ym_step W L M) s u ↔ yi_dos M g d c e t n (ym_store a k l b o) j u)" (rbe_doEdge ym_pair_set))
				(post #"yi_dos M g d c e t n (ym_store a k l b o) j u → ∃ p ∃ y ∃ w ∃ m (rbe_storeFx M g d c a k l b o p y w m ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n m) j)" (Lsyl (!! rbe_storeUse p1 y1 w1 m1 (!! rbe_storePack p y w m)) (yi_store_only set_is_set)))
				(by taut edge post)))
	))
