(define-library (backend baseline proof raw-elf-loadmatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-loadedge) F) backend/baseline/proof/raw-elf-loadedge:)
		(prefix (only (backend baseline proof raw-elf-storeedge) F) backend/baseline/proof/raw-elf-storeedge:)
		(prefix (only (model yair raw packing) F) model/yair/raw/packing:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-loadmatch"))
		(import-unit F backend/baseline/proof/raw-elf-loadedge:F)
		(import-unit F backend/baseline/proof/raw-elf-storeedge:F)
		(import-unit F model/yair/raw/packing:F)

		(theorem F rbe_loadWidth ((K class))
			#"mem_raw_size K → pNat K ∧ (pNat (pMul u8 K) ∧ paLT mz (pMul u8 K) ∧ ¬ paLT u40 (pMul u8 K))"
			(proof
				(s #"mem_raw_size K → K = u1 ∨ K = u8" Lid)
				(a #"pNat u1 ∧ (pNat (pMul u8 u1) ∧ paLT mz (pMul u8 u1) ∧ ¬ paLT u40 (pMul u8 u1))" (by lia))
				(b #"pNat u8 ∧ (pNat (pMul u8 u8) ∧ paLT mz (pMul u8 u8) ∧ ¬ paLT u40 (pMul u8 u8))" (by lia))
				(eq1 #"K = u1 → (pNat K ∧ (pNat (pMul u8 K) ∧ paLT mz (pMul u8 K) ∧ ¬ paLT u40 (pMul u8 K)) ↔ pNat u1 ∧ (pNat (pMul u8 u1) ∧ paLT mz (pMul u8 u1) ∧ ¬ paLT u40 (pMul u8 u1)))" (by congr))
				(eq #"K = u8 → (pNat K ∧ (pNat (pMul u8 K) ∧ paLT mz (pMul u8 K) ∧ ¬ paLT u40 (pMul u8 K)) ↔ pNat u8 ∧ (pNat (pMul u8 u8) ∧ paLT mz (pMul u8 u8) ∧ ¬ paLT u40 (pMul u8 u8)))" (by congr))
				(Lsyl (eor (mpbird eq1 (La1i a)) (mpbird eq (La1i b))) s)))
		(theorem F rbe_loadBits ((K class) (y set))
			#"mem_raw_size K ∧ word_below (word_pow word_mod8 K) y → yb_bits (pMul u8 K) y"
			(proof
				(l #"pNat K → (paLT y (pow2 (pMul u8 K)) ↔ paLT y (word_pow word_mod8 K))" (Lsyl ordLtCongR yp_pow))
				(n #"word_below (word_pow word_mod8 K) y → pNat y ∧ paLT y (word_pow word_mod8 K)" (iand (word_belowNat Lid) anr))
				(w #"mem_raw_size K → pNat K ∧ (pNat (pMul u8 K) ∧ paLT mz (pMul u8 K) ∧ ¬ paLT u40 (pMul u8 K))" rbe_loadWidth)
				(by taut l n w (yb_bits (pMul u8 K) y))))
		(theorem F pub rbe_loadValue ((M P K class) (bound y set))
			#"mem_raw_size K ∧ mem_raw_readable M P K → ∃ y mem_raw_loadRel M P K y"
			'(Lmpd (sylc (!! yp_pack y) (Lsyl anl (Lsyl rbe_loadWidth anl)) anr) @ !! eximd y @ exp
				@ iand anl (iand (Lsyl rbe_loadBits (iand anll anrl)) (opsSym anrr))))

		(theorem F rbe_readActions ((P K O Y A C W N class))
			#"(O = ord_na ∧ N = K ∧ W = ym_octets kind_read P K O Y empty_class A C) ∨ (¬ O = ord_na ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label kind_read (ym_word P K) O Y) empty_class A C)) → ym_actions kind_read P K O Y empty_class A C W N" 'Lid)
		(theorem F rbe_loadOctets ((P O A C class) (k y set) (bound m w set))
			#"O = ord_na ∧ (pNat k ∧ pNat y) → ∃ m ∃ w ym_actions kind_read P k O y empty_class A C w m"
			(proof
				(a #"(O = ord_na ∧ (pNat k ∧ pNat y)) ∧ w = ym_octets kind_read P k O y empty_class A C → ym_actions kind_read P k O y empty_class A C w k" (Lsyl rbe_readActions (orld (iand (iand anll (La1i mEqId)) anr))))
				(b #"O = ord_na ∧ (pNat k ∧ pNat y) → ∃ w ym_actions kind_read P k O y empty_class A C w k" (Lmpd (Lsyl (!! yi_octets_set w) anr) (!! eximd w (exp a))))
				(by exi b k)))
		(theorem F rbe_loadOrdered ((P K O Y A C class) (bound m w set))
			#"¬ O = ord_na → ∃ m ∃ w ym_actions kind_read P K O Y empty_class A C w m"
			(proof
				(setw #"∃ w w = bytes_one (ym_action (ym_label kind_read (ym_word P K) O Y) empty_class A C)" (ax_mp (ym_one_seq ym_action_set) (!! seq_materialize w)))
				(a #"(m = u1 ∧ ¬ O = ord_na) ∧ w = bytes_one (ym_action (ym_label kind_read (ym_word P K) O Y) empty_class A C) → ym_actions kind_read P K O Y empty_class A C w m" (Lsyl rbe_readActions (orrd (iand (iand anlr anll) anr))))
				(!! yi_made m yi_set1 (exp (Lmpd (La1i setw) (!! eximd w (exp a)))))))
		(theorem F rbe_loadActions ((P O A C class) (k y set) (bound m w set))
			#"pNat k ∧ pNat y → ∃ m ∃ w ym_actions kind_read P k O y empty_class A C w m"
			(proof
				(a #"O = ord_na ∧ (pNat k ∧ pNat y) → ∃ m ∃ w ym_actions kind_read P k O y empty_class A C w m" (!! rbe_loadOctets m w))
				(b #"¬ O = ord_na → ∃ m ∃ w ym_actions kind_read P k O y empty_class A C w m" (!! rbe_loadOrdered m w))
				(by taut a b)))

		(def F rbe_loadFx ((M D C A K L O P Y W N class)) wff
			#"mem_raw_loadRel M P K Y ∧ (ym_actions kind_read P K O Y empty_class (ym_deps D A) C W N ∧ rbe_accessActions kind_read P K L O Y empty_class (ym_deps D A) C W N)")
		(theorem F rbe_loadPost ((W L M class) (s g d c e t n i x a k l o j p y m w set) (bound u set))
			#"((s = ym_state g d c e t n i ∧ i = yb_let x (ym_load a k l o) j) ∧ rbe_loadArgs M g a k l o p) ∧ (mem_raw_loadRel M p k y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m) → ∃ u (related (ym_step W L M) s u ∧ (u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j ∧ rbe_loadFx M d c a k l o p y w m))"
			(let* ((bits '(Lsyl anrl anrl))
					(fx '(iand anrl (iand anrr (Lsyl rbe_accessCases (iand (Lsyl anlr anlr) anrr)))))
					(make `(iand anll (iand anlr (iand ,bits anrr)))))
				`(!! yi_made u ym_pair_set @ exp @ iand
					(Lsyl rbe_liftLoad (iand (Lsyl anl (Lsyl ,make anr)) (iand (Lsyl anr (Lsyl ,make anr)) anl))) (iand anl (Lsyl ,fx anr)))))
		(theorem F pub rbe_matchLoad ((W L M class) (s g d c e t n i x a k l o j p set) (bound y m w u set))
			#"((s = ym_state g d c e t n i ∧ i = yb_let x (ym_load a k l o) j) ∧ rbe_loadArgs M g a k l o p) ∧ (mem_raw_size k ∧ mem_raw_readable M p k) → ∃ y ∃ m ∃ w ∃ u (related (ym_step W L M) s u ∧ (u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j ∧ rbe_loadFx M d c a k l o p y w m))"
			'(Lmpd (Lsyl (!! rbe_loadValue y) anr) @ !! eximd y @ exp
				@ Lmpd (Lsyl (!! rbe_loadActions m w) (iand (Lsyl anl (Lsyl rbe_loadWidth (Lsyl anl anlr))) (Lsyl yi_word_nat (Lsyl anrl anr))))
				@ !! eximd m @ !! eximd w @ exp @ Lsyl (!! rbe_loadPost u) (iand (Lsyl anll anl) (iand anlr anr))))
	))
