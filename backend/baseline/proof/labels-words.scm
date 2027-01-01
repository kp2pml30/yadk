# The words of entries and of links, as the ops of the compiler give them
(define-library (backend baseline proof labels-words)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (backend baseline proof regs-words) for-width whole-width)
		(only (backend baseline proof regs-adds) rule stated-as)
		(prefix (only (backend baseline proof labels-file) F) backend/baseline/proof/labels-file:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/labels-words"))
		(import-unit F backend/baseline/proof/labels-file:F)
		(define cat string-append)
		(define F (for-width F 1 "u1" 'u1 "u2"))
		(define F (whole-width F 1 'u1))
		(define w64 "u10000000000000000")
		(define low "(yw_trunc u40 u1 E)")
		(define high "(yw_lshr u40 u1 E)")

		(def F ll_near ((O P class)) wff "paLT O P ∧ paLT (pAdd P P) (pAdd (pAdd O O) u100000000)")

		# --An entry with an address
		(theorem F ll_odd_sum ((E V class)) "pNat V ∧ E = pAdd (pAdd V V) u1 → pAdd (pMul V u2) u1 = E" (proof (by lia :cert ((0 -1)))))
		(rule F pub ll_cut_set ((E V class)) (cat "yb_bits u40 E ∧ ll_set E V → " low " = u1 ∧ " high " = V")
			`(:steps
				(s "ll_set E V → pNat V ∧ E = pAdd (pAdd V V) u1" Lid)
				(a "pNat V ∧ E = pAdd (pAdd V V) u1 → pAdd (pMul V u2) u1 = E" ll_odd_sum)
				(n "pNat u1 ∧ paLT u1 u2" (iani ,(bkM-nat 1) ,(bkM-lt 1 2)))
				(c ,(cat "(yb_bits u40 E ∧ (pNat V ∧ pNat u1)) ∧ (paLT u1 u2 ∧ pAdd (pMul V u2) u1 = E) → " high " = V ∧ " low " = u1") rl_cut_1)
				(by taut s a n c)))

		# --An entry that links
		(theorem F ll_zero_sum ((E class)) "E = mz → pAdd (pMul mz u2) mz = E" (proof (by lia :cert ((0 -1)))))
		(theorem F ll_one_not () "¬ mz = u1" (proof (by lia)))
		(rule F ll_cut_none ((E class)) (cat "yb_bits u40 E ∧ E = mz → ¬ " low " = u1 ∧ " high " = mz")
			`(:steps
				(a "E = mz → pAdd (pMul mz u2) mz = E" ll_zero_sum)
				(n "pNat mz ∧ paLT mz u2" (iani pZeroNat ,(bkM-lt 0 2)))
				(c ,(cat "(yb_bits u40 E ∧ (pNat mz ∧ pNat mz)) ∧ (paLT mz u2 ∧ pAdd (pMul mz u2) mz = E) → " high " = mz ∧ " low " = mz") rl_cut_1)
				(e ,(cat low " = mz → (" low " = u1 ↔ mz = u1)") (by congr)) (z "¬ mz = u1" ll_one_not)
				(by taut a n c e z)))
		(theorem F ll_link_double ((O E q class) (d set)) "((pNat O ∧ pNat E) ∧ pNat d) ∧ (pAdd (ms O) d = q ∧ pAdd E (pAdd O O) = pAdd q q) → pAdd (pMul (ms d) u2) mz = E" (proof (by lia :cert ((1 -1) (0 2)))))
		(theorem F ll_link_dist ((O q class) (d set)) "(pNat O ∧ pNat d) ∧ pAdd (ms O) d = q → pAdd O (ms d) = q" (proof (by lia :cert ((0 1)))))
		(rule F ll_cut_link_1 ((O E q class) (d set)) (cat "finiteNat d ∧ pAdd (ms O) d = q → ((yb_bits u40 E ∧ pNat O) ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q)) → ¬ " low " = u1 ∧ pAdd O " high " = q")
			`(:steps
				(f "finiteNat d → pNat d" indNatCv) (sd "pNat d → pNat (ms d)" pSuccNat)
				(a "((pNat O ∧ pNat E) ∧ pNat d) ∧ (pAdd (ms O) d = q ∧ pAdd E (pAdd O O) = pAdd q q) → pAdd (pMul (ms d) u2) mz = E" ll_link_double)
				(b "(pNat O ∧ pNat d) ∧ pAdd (ms O) d = q → pAdd O (ms d) = q" ll_link_dist)
				(n "pNat mz ∧ paLT mz u2" (iani pZeroNat ,(bkM-lt 0 2)))
				(c ,(cat "(yb_bits u40 E ∧ (pNat (ms d) ∧ pNat mz)) ∧ (paLT mz u2 ∧ pAdd (pMul (ms d) u2) mz = E) → " high " = ms d ∧ " low " = mz") rl_cut_1)
				(e ,(cat low " = mz → (" low " = u1 ↔ mz = u1)") (by congr)) (z "¬ mz = u1" ll_one_not)
				(g ,(cat high " = ms d → (pAdd O " high " = q ↔ pAdd O (ms d) = q)") (by congr))
				(by taut f sd a b n c e z g)))
		(rule F ll_cut_link_2 ((O E q class) (bound d set)) (cat "((yb_bits u40 E ∧ pNat O) ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q)) ∧ paLT O q → ¬ " low " = u1 ∧ pAdd O " high " = q")
			`(:steps
				(l "paLT O q → ∃ d (finiteNat d ∧ pAdd (ms O) d = q)" Lid)
				(k ,(cat "(∃ d (finiteNat d ∧ pAdd (ms O) d = q)) → ((yb_bits u40 E ∧ pNat O) ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q)) → ¬ " low " = u1 ∧ pAdd O " high " = q") (!! eex d ll_cut_link_1))
				(by taut l k)))
		# the last site of a label, from its entry
		(rule F pub ll_cut_link ((O E Q class)) (cat "((yb_bits u40 E ∧ pNat O) ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd Q Q)) ∧ paLT O Q → ¬ " low " = u1 ∧ pAdd O " high " = Q") '(!! ll_cut_link_2 d))
		(theorem F ll_no_dist_1 ((O E q class)) "(((pNat O ∧ pNat q) ∧ pNat E) ∧ ¬ paLT O q) ∧ pAdd E (pAdd O O) = pAdd q q → ¬ paLT mz E" (proof (by lia :cert ((0 1) (1 2)))))
		(theorem F ll_no_dist_2 ((E class)) "pNat E → ¬ paLT E mz" (proof (by lia)))
		(theorem F ll_no_dist ((O E q class)) "(((pNat O ∧ pNat q) ∧ pNat E) ∧ ¬ paLT O q) ∧ pAdd E (pAdd O O) = pAdd q q → E = mz"
			(proof
				(a "(((pNat O ∧ pNat q) ∧ pNat E) ∧ ¬ paLT O q) ∧ pAdd E (pAdd O O) = pAdd q q → ¬ paLT mz E" ll_no_dist_1) (b "pNat E → ¬ paLT E mz" ll_no_dist_2)
				(c "(pNat E ∧ pNat mz) ∧ (¬ paLT E mz ∧ ¬ paLT mz E) → E = mz" ll_same_number) (z "pNat mz" pZeroNat) (by taut a b c z)))
		(rule F ll_link_even_1 ((O R E class) (bound q r set)) (cat "(yb_bits u40 E ∧ pNat O) ∧ ll_link O R E → ¬ " low " = u1")
			`(:steps
				(o "ll_link O R E → (E = mz ∧ ∀ r ¬ r ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))" Lid)
				(z ,(cat "yb_bits u40 E ∧ E = mz → ¬ " low " = u1 ∧ " high " = mz") ll_cut_none)
				(c ,(cat "((yb_bits u40 E ∧ pNat O) ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q)) ∧ paLT O q → ¬ " low " = u1 ∧ pAdd O " high " = q") ll_cut_link)
				(t "ll_top R q → pNat q ∧ q ∈ R" ll_top_in)
				(n "(((pNat O ∧ pNat q) ∧ pNat E) ∧ ¬ paLT O q) ∧ pAdd E (pAdd O O) = pAdd q q → E = mz" ll_no_dist)
				(k ,(cat "ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → yb_bits u40 E ∧ pNat O → ¬ " low " = u1") (by taut z c t n))
				(k2 ,(cat "(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → yb_bits u40 E ∧ pNat O → ¬ " low " = u1") (!! eex q k))
				(by taut o z k2)))
		(rule F pub ll_link_even ((O R E class)) (cat "(yb_bits u40 E ∧ pNat O) ∧ ll_link O R E → ¬ " low " = u1") '(!! ll_link_even_1 q r))

		# --Links are of 32 bits where the output is below 2^31 octets
		(theorem F ll_link_less ((O E q P class)) "((pNat O ∧ pNat E) ∧ (pNat q ∧ pNat P)) ∧ ((paLT (pAdd P P) (pAdd (pAdd O O) u100000000) ∧ paLT q P) ∧ pAdd E (pAdd O O) = pAdd q q) → paLT (pAdd E u1) u100000000" (proof (by lia :cert ((0 1) (2 2) (1 1)))))
		(theorem F ll_zero_less ((E class)) "E = mz → paLT (pAdd E u1) u100000000" (proof (by lia :cert ((0 1)))))
		(rule F ll_link_small_1 ((Q wff) (O P R E class) (bound q r set) (n "Q → (pNat O ∧ pNat P) ∧ ll_near O P") (h "Q → ll_link O R E") (l "Q → q ∈ R → paLT q P")) "Q → pNat E ∧ paLT (pAdd E u1) u100000000"
			`(:steps
				(o "ll_link O R E → (E = mz ∧ ∀ r ¬ r ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))" Lid)
				(t "ll_top R q → pNat q ∧ q ∈ R" ll_top_in)
				(z "E = mz → paLT (pAdd E u1) u100000000" ll_zero_less) (nn "ll_link O R E → pNat E" ll_link_nat)
				(a "((pNat O ∧ pNat E) ∧ (pNat q ∧ pNat P)) ∧ ((paLT (pAdd P P) (pAdd (pAdd O O) u100000000) ∧ paLT q P) ∧ pAdd E (pAdd O O) = pAdd q q) → paLT (pAdd E u1) u100000000" ll_link_less)
				(n2 "Q → (pNat O ∧ pNat P) ∧ paLT (pAdd P P) (pAdd (pAdd O O) u100000000)" (by taut n (ll_near O P)))
				(k "ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → Q → paLT (pAdd E u1) u100000000" (by taut n2 l t a))
				(k2 "(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → Q → paLT (pAdd E u1) u100000000" (!! eex q k))
				(by taut h o z nn k2)))
		(rule F pub ll_link_small ((Q wff) (O P R E class) (bound q set) (n "Q → (pNat O ∧ pNat P) ∧ ll_near O P") (h "Q → ll_link O R E") (l "Q → q ∈ R → paLT q P")) "Q → pNat E ∧ paLT (pAdd E u1) u100000000"
			'(!! ll_link_small_1 q r n h l))

		# --The link to a new site
		(theorem F ll_new_room_1 ((O P class) (d set)) "((pNat O ∧ pNat P) ∧ pNat d) ∧ (paLT (pAdd P P) (pAdd (pAdd O O) u100000000) ∧ pAdd (ms O) d = P) → paLT (pMul (ms d) u2) u100000000" (proof (by lia :cert ((0 2) (1 1)))))
		(theorem F ll_new_room_2 ((d set)) (cat "pNat d ∧ paLT (pMul (ms d) u2) u100000000 → paLT (ms d) " w64 " ∧ paLT (pMul (ms d) u2) " w64) (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F ll_new_room_3 ((O P class) (d set)) "((pNat O ∧ pNat P) ∧ pNat d) ∧ pAdd (ms O) d = P → pAdd (ms d) O = P ∧ pAdd (pMul (ms d) u2) (pAdd O O) = pAdd P P" (proof (by lia :cert (((0 1)) ((0 2))))))
		(rule F ll_new_room ((O P class) (d set)) (cat "((pNat O ∧ pNat P) ∧ pNat d) ∧ (paLT (pAdd P P) (pAdd (pAdd O O) u100000000) ∧ pAdd (ms O) d = P) → paLT (ms d) " w64 " ∧ (paLT (pMul (ms d) u2) " w64 " ∧ (pAdd (ms d) O = P ∧ pAdd (pMul (ms d) u2) (pAdd O O) = pAdd P P))")
			`(:steps
				(a "((pNat O ∧ pNat P) ∧ pNat d) ∧ (paLT (pAdd P P) (pAdd (pAdd O O) u100000000) ∧ pAdd (ms O) d = P) → paLT (pMul (ms d) u2) u100000000" ll_new_room_1)
				(b ,(cat "pNat d ∧ paLT (pMul (ms d) u2) u100000000 → paLT (ms d) " w64 " ∧ paLT (pMul (ms d) u2) " w64) ll_new_room_2)
				(c "((pNat O ∧ pNat P) ∧ pNat d) ∧ pAdd (ms O) d = P → pAdd (ms d) O = P ∧ pAdd (pMul (ms d) u2) (pAdd O O) = pAdd P P" ll_new_room_3)
				(by taut a b c)))
		(define link "(yw_shl u40 u1 (yw_sub u40 P O))")
		(rule F ll_new_link_1 ((O P class) (d set)) (cat "finiteNat d ∧ pAdd (ms O) d = P → (yb_bits u40 O ∧ yb_bits u40 P) ∧ ll_near O P → pNat " link " ∧ pAdd " link " (pAdd O O) = pAdd P P")
			`(:steps
				(f "finiteNat d → pNat d" indNatCv) (sd "pNat d → pNat (ms d)" pSuccNat)
				(o "yb_bits u40 O → pNat O ∧ paLT O u10000000000000000" rl_word_lt) (p "yb_bits u40 P → pNat P ∧ paLT P u10000000000000000" rl_word_lt)
				(r ,(cat "((pNat O ∧ pNat P) ∧ pNat d) ∧ (paLT (pAdd P P) (pAdd (pAdd O O) u100000000) ∧ pAdd (ms O) d = P) → paLT (ms d) " w64 " ∧ (paLT (pMul (ms d) u2) " w64 " ∧ (pAdd (ms d) O = P ∧ pAdd (pMul (ms d) u2) (pAdd O O) = pAdd P P))") ll_new_room)
				(b ,(cat "pNat (ms d) ∧ paLT (ms d) " w64 " → yb_bits u40 (ms d)") rl_word)
				(s "(yb_bits u40 P ∧ yb_bits u40 O) ∧ (yb_bits u40 (ms d) ∧ pAdd (ms d) O = P) → yw_sub u40 P O = ms d" yw_sub_known)
				(h ,(cat "yb_bits u40 (ms d) ∧ paLT (pMul (ms d) u2) " w64 " → yw_shl u40 u1 (ms d) = pMul (ms d) u2") rl_shl_1)
				(c ,(cat "yw_sub u40 P O = ms d → " link " = yw_shl u40 u1 (ms d)") (by congr))
				(e ,(cat link " = yw_shl u40 u1 (ms d) ∧ yw_shl u40 u1 (ms d) = pMul (ms d) u2 → " link " = pMul (ms d) u2") (mEqTrd anl anr))
				(g ,(cat link " = pMul (ms d) u2 → (pNat " link " ∧ pAdd " link " (pAdd O O) = pAdd P P ↔ pNat (pMul (ms d) u2) ∧ pAdd (pMul (ms d) u2) (pAdd O O) = pAdd P P)") (by congr))
				(m "pNat (ms d) → pNat u2 → pNat (pMul (ms d) u2)" pMulNat) (n2 "pNat u2" ,(bkM-nat 2))
				(q1 ,(cat "(finiteNat d ∧ pAdd (ms O) d = P) ∧ ((yb_bits u40 O ∧ yb_bits u40 P) ∧ ll_near O P) → (yb_bits u40 (ms d) ∧ pNat (ms d)) ∧ (paLT (pMul (ms d) u2) " w64 " ∧ (pAdd (ms d) O = P ∧ pAdd (pMul (ms d) u2) (pAdd O O) = pAdd P P))") (by taut f sd o p r b (ll_near O P)))
				(by taut q1 s h c e g m n2)))
		(rule F ll_new_link_2 ((O P class) (bound d set)) (cat "(yb_bits u40 O ∧ yb_bits u40 P) ∧ ll_near O P → pNat " link " ∧ pAdd " link " (pAdd O O) = pAdd P P")
			`(:steps
				(l "paLT O P → ∃ d (finiteNat d ∧ pAdd (ms O) d = P)" Lid)
				(k ,(cat "(∃ d (finiteNat d ∧ pAdd (ms O) d = P)) → (yb_bits u40 O ∧ yb_bits u40 P) ∧ ll_near O P → pNat " link " ∧ pAdd " link " (pAdd O O) = pAdd P P") (!! eex d ll_new_link_1))
				(by taut l k (ll_near O P))))
		(rule F pub ll_new_link ((O P class)) (cat "(yb_bits u40 O ∧ yb_bits u40 P) ∧ ll_near O P → pNat " link " ∧ pAdd " link " (pAdd O O) = pAdd P P") '(!! ll_new_link_2 d))

		# --Where the entry of a block is
		(define at "(yw_add u40 C (yw_shl u40 (Tb1 u1) X))")
		(theorem F ll_entry_room ((C Z X class)) (cat "((pNat C ∧ pNat Z) ∧ pNat X) ∧ (paLT X Z ∧ paLT (pAdd C (pMul Z u8)) " w64 ") → (paLT C " w64 " ∧ paLT X " w64 ") ∧ (paLT (pMul X u8) " w64 " ∧ paLT (pAdd C (pMul X u8)) " w64 ")") (proof (by lia :cert ((((1 1)) ((0 1) (1 1))) (((0 8) (1 1)) ((0 8) (1 1)))))))
		(rule F pub ll_entry_at ((C Z X class)) (cat "((pNat C ∧ pNat Z) ∧ pNat X) ∧ (paLT X Z ∧ paLT (pAdd C (pMul Z u8)) " w64 ") → " at " = pAdd C (pMul X u8)")
			`(:steps
				(r ,(cat "((pNat C ∧ pNat Z) ∧ pNat X) ∧ (paLT X Z ∧ paLT (pAdd C (pMul Z u8)) " w64 ") → (paLT C " w64 " ∧ paLT X " w64 ") ∧ (paLT (pMul X u8) " w64 " ∧ paLT (pAdd C (pMul X u8)) " w64 ")") ll_entry_room)
				(b1 ,(cat "pNat C ∧ paLT C " w64 " → yb_bits u40 C") rl_word) (b2 ,(cat "pNat X ∧ paLT X " w64 " → yb_bits u40 X") rl_word)
				(b3 ,(cat "pNat (pMul X u8) ∧ paLT (pMul X u8) " w64 " → yb_bits u40 (pMul X u8)") rl_word)
				(m "pNat X → pNat u8 → pNat (pMul X u8)" pMulNat) (n "pNat u8" ,(bkM-nat 8))
				(s ,(cat "yb_bits u40 X ∧ paLT (pMul X u8) " w64 " → yw_shl u40 (Tb1 u1) X = pMul X u8") rl_shl_3)
				(c ,(cat "yw_shl u40 (Tb1 u1) X = pMul X u8 → " at " = yw_add u40 C (pMul X u8)") (by congr))
				(a ,(cat "(yb_bits u40 C ∧ yb_bits u40 (pMul X u8)) ∧ paLT (pAdd C (pMul X u8)) " w64 " → yw_add u40 C (pMul X u8) = pAdd C (pMul X u8)") rl_add_exact)
				(e ,(cat at " = yw_add u40 C (pMul X u8) ∧ yw_add u40 C (pMul X u8) = pAdd C (pMul X u8) → " at " = pAdd C (pMul X u8)") (mEqTrd anl anr))
				(by taut r b1 b2 b3 m n s c a e)))
))
