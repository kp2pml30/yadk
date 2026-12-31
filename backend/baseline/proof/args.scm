# The parameters of a block as the names of its body: the lists of `sxd_cons` that `code.mm0` and the jumps have
(define-library (backend baseline proof args)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/args"))
		(import-unit F backend/baseline/proof/calls:F)

		(def F yg_all ((dummy x y set)) class #"relationClass x y (x = x)")
		(theorem F yg_all_at ((x y set)) #"pr x y ∈ yg_all" (proof (m #"pr x y ∈ yg_all ↔ x = x" (by member)) (e #"x = x" mEqId) (by taut m e)))
		(theorem F yg_all_in ((X Y class) (hx #"is_set X") (hy #"is_set Y")) #"pr X Y ∈ yg_all"
			(proof
				(a #"pr x y ∈ yg_all" yg_all_at)
				(c #"x = X ∧ y = Y → (pr x y ∈ yg_all ↔ pr X Y ∈ yg_all)" (by congr))
				(k1 #"x = X → y = Y → pr X Y ∈ yg_all" (by taut a c))
				(k2 #"y = Y → pr X Y ∈ yg_all" (ax_mp hx (!! yi_val0 x k1)))
				(ax_mp hy (!! yi_val0 y k2))))
		# as the arguments of `yg_all` a list is one for which `lists` has the lemmas
		(def F yg_list ((A class)) wff #"yb_argsOk yg_all A ∧ yz_list A")
		(theorem F pub yg_none () #"yg_list mz" (proof (a #"yb_argsOk yg_all mz" yn_ok_none) (b #"yz_list mz" yz_list_none) (by taut a b (yg_list mz))))
		(theorem F pub yg_cons ((X A class) (x #"is_set X") (a #"yg_list A")) #"yg_list (sxd_cons X A)"
			(proof
				(v #"is_set mz" yi_set0)
				(p #"pr X mz ∈ yg_all" (yg_all_in x v))
				(o #"(yb_argsOk yg_all A ∧ yz_list A) ∧ pr X mz ∈ yg_all → yb_argsOk yg_all (sxd_cons X A) ∧ yz_list (sxd_cons X A)" (yz_ok_cons x v))
				(by taut a p o (yg_list A) (yg_list (sxd_cons X A)))))
		(theorem F pub yg_from1 ((A class) (a #"yg_list A")) #"yg_list (sxd_from1 A)"
			(proof
				(o #"yb_argsOk yg_all A ∧ yz_list A → yb_argsOk yg_all (sxd_from1 A) ∧ yz_list (sxd_from1 A)" yz_ok_from1)
				(by taut a o (yg_list A) (yg_list (sxd_from1 A)))))
		(theorem F pub yg_env ((Q wff) (A class) (a #"yg_list A")) #"Q → yi_env A"
			(proof
				(o #"yb_argsOk yg_all A → pr i x ∈ A → pr i y ∈ A → x = y" yn_ok_one)
				(k #"Q → pr i x ∈ A ∧ pr i y ∈ A → x = y" (by taut a o (yg_list A)))
				(!! yi_env_of i x y k)))

		# --Members
		(theorem F yg_first_at ((A class) (x set)) #"pr mz x ∈ sxd_cons x A"
			(proof
				(m #"pr i x ∈ sxd_cons x A ↔ (i = mz ∧ x = x ∨ ∃ j (i = ms j ∧ pr j x ∈ A))" (!! yz_cons_in j))
				(e #"x = x" mEqId)
				(c #"i = mz → (pr i x ∈ sxd_cons x A ↔ pr mz x ∈ sxd_cons x A)" (by congr))
				(k #"i = mz → pr mz x ∈ sxd_cons x A" (by taut m e c))
				(ax_mp yi_set0 (!! yi_val0 i k))))
		(theorem F pub yg_first ((X A class) (x #"is_set X")) #"pr mz X ∈ sxd_cons X A"
			(proof
				(a #"pr mz u ∈ sxd_cons u A" yg_first_at)
				(d #"u = X → sxd_cons u A = sxd_cons X A" (Lsyl (Lmpd (La1i mEqId) sxd_consEq) Lid))
				(c #"u = X ∧ sxd_cons u A = sxd_cons X A → (pr mz u ∈ sxd_cons u A ↔ pr mz X ∈ sxd_cons X A)" (by congr))
				(k #"u = X → pr mz X ∈ sxd_cons X A" (by taut a d c))
				(ax_mp x (!! yi_val0 u k))))
		(theorem F yg_more ((N K X A class) (i x set) (bound j set) (n #"pNat N") (k #"ms N = K") (h #"pr N X ∈ A")) #"i = K ∧ x = X → ∃ j (i = ms j ∧ pr j x ∈ A)"
			(proof
				(s #"is_set N" (ax_mp n yn_number))
				(c1 #"l = N → ms l = ms N" (by congr))
				(e #"(i = K ∧ ms N = K) ∧ ms l = ms N → i = ms l" (mEqTrd anll (mEqTrd (opsSym anlr) (opsSym anr))))
				(c2 #"l = N ∧ x = X → (pr l x ∈ A ↔ pr N X ∈ A)" (by congr))
				(a #"l = N → i = K ∧ x = X → i = ms l ∧ pr l x ∈ A" (by taut h k c1 e c2))
				(b #"l = N ∧ (i = K ∧ x = X) → i = ms l ∧ pr l x ∈ A" (by taut a))
				(g #"l = N ∧ (i = K ∧ x = X) → ∃ j (i = ms j ∧ pr j x ∈ A)" (by exi b l))
				(k1 #"l = N → i = K ∧ x = X → ∃ j (i = ms j ∧ pr j x ∈ A)" (by taut g))
				(ax_mp s (!! yi_val0 l k1))))
		(theorem F yg_number_set ((N K class) (n #"pNat N") (k #"ms N = K")) #"is_set K"
			(proof
				(a #"pNat N → pNat (ms N)" pSuccNat)
				(c #"ms N = K → (pNat (ms N) ↔ pNat K)" (by congr))
				(b #"pNat K" (by taut n k a c))
				(ax_mp b yn_number)))
		(theorem F pub yg_next ((N K X Y A class) (n #"pNat N") (k #"ms N = K") (x #"is_set X") (h #"pr N X ∈ A")) #"pr K X ∈ sxd_cons Y A"
			(proof
				(m #"pr i u ∈ sxd_cons Y A ↔ (i = mz ∧ u = Y ∨ ∃ j (i = ms j ∧ pr j u ∈ A))" (!! yz_cons_in j))
				(o #"i = K ∧ u = X → ∃ j (i = ms j ∧ pr j u ∈ A)" (!! yg_more j n k h))
				(c #"i = K ∧ u = X → (pr i u ∈ sxd_cons Y A ↔ pr K X ∈ sxd_cons Y A)" (by congr))
				(k1 #"i = K → u = X → pr K X ∈ sxd_cons Y A" (by taut m o c))
				(s #"is_set K" (yg_number_set n k))
				(k2 #"u = X → pr K X ∈ sxd_cons Y A" (ax_mp s (!! yi_val0 i k1)))
				(ax_mp x (!! yi_val0 u k2))))
		(theorem F pub yg_after ((N K X A class) (n #"pNat N") (k #"ms N = K") (x #"is_set X") (h #"pr N X ∈ A")) #"pr K X ∈ sxd_from1 A"
			(proof
				(m #"pr i u ∈ sxd_from1 A ↔ ∃ j (i = ms j ∧ pr j u ∈ A)" (!! yz_from1_in j))
				(o #"i = K ∧ u = X → ∃ j (i = ms j ∧ pr j u ∈ A)" (!! yg_more j n k h))
				(c #"i = K ∧ u = X → (pr i u ∈ sxd_from1 A ↔ pr K X ∈ sxd_from1 A)" (by congr))
				(k1 #"i = K → u = X → pr K X ∈ sxd_from1 A" (by taut m o c))
				(s #"is_set K" (yg_number_set n k))
				(k2 #"u = X → pr K X ∈ sxd_from1 A" (ax_mp s (!! yi_val0 i k1)))
				(ax_mp x (!! yi_val0 u k2))))
		(theorem F pub yg_is ((Q wff) (A N W X class) (h #"pr N (pr (yb_bv W) X) ∈ A") (b #"Q → yb_bits W X")) #"Q → yz_is A N W X"
			(proof (a #"yb_at A N (yb_bv W) X" h) (by taut a b (yz_is A N W X))))

		# --Types
		(theorem F pub yg_types_none () #"yb_types mz = mz" (proof yn_types_none))
		(theorem F pub yg_types_cons ((Q wff) (V S U T class) (s #"is_set S") (u #"Q → is_set U") (h #"Q → yb_types V = T")) #"Q → yb_types (sxd_cons (pr S U) V) = sxd_cons S T"
			(proof
				(a #"is_set U → yb_types (sxd_cons (pr S U) V) = sxd_cons S (yb_types V)" (yz_types_cons s))
				(q #"S = S → yb_types V = T → sxd_cons S (yb_types V) = sxd_cons S T" sxd_consEq)
				(e #"S = S" mEqId)
				(c #"yb_types V = T → sxd_cons S (yb_types V) = sxd_cons S T" (by taut q e))
				(mEqTrd (Lsyl a u) (Lsyl c h))))
		(theorem F pub yg_types_from1 ((Q wff) (V T class) (h #"Q → yb_types V = T")) #"Q → yb_types (sxd_from1 V) = sxd_from1 T"
			(proof
				(a #"Q → yb_types (sxd_from1 V) = sxd_from1 (yb_types V)" (La1i yz_types_from1))
				(c #"yb_types V = T → sxd_from1 (yb_types V) = sxd_from1 T" (by congr))
				(mEqTrd a (Lsyl c h))))
		(theorem F pub yg_bits_set ((Q wff) (W X class) (h #"Q → yb_bits W X")) #"Q → is_set X"
			(proof
				(a #"yb_bits W X → (is_set W ∧ is_set X) ∧ (pNat W ∧ pNat X)" yz_sets)
				(by taut h a)))

		# --States of blocks: a block, the values of its parameters, the memory and the trace
		(theorem F congr_sxd_cons ((V W M N class)) #"V = W ∧ M = N → sxd_cons V M = sxd_cons W N"
			(proof (a #"V = W → M = N → sxd_cons V M = sxd_cons W N" sxd_consEq) (by taut a)))
		(theorem F yg_put ((Q G wff) (A class) (bound x set) (R (wff x)) (q #"G → Q") (s #"Q → is_set A") (k #"G ∧ x = A → R")) #"G → ∃ x R"
			(proof
				(e #"is_set A → ∃ x x = A" Lid)
				(k1 #"G → x = A → R" (exp k))
				(k2 #"G → (∃ x x = A) → ∃ x R" (!! eximd x k1))
				(by taut q s e k2)))
		(theorem F yg_same_state ((E class) (y v w m h set) (e #"is_set E")) #"pair y (pair v w) = pair E (pair m h) → y = E ∧ (v = m ∧ w = h)"
			(proof
				(i #"pair y (pair v w) = pair x (pair m h) → y = x ∧ (v = m ∧ w = h)" (by cases))
				(c #"x = E → pair x (pair m h) = pair E (pair m h)" (by congr))
				(d #"x = E ∧ pair y (pair v w) = pair E (pair m h) → pair y (pair v w) = pair x (pair m h)" (mEqTrd anr (opsSym (Lsyl c anl))))
				(f #"y = x ∧ x = E → y = E" (mEqTrd anl anr))
				(k #"x = E → pair y (pair v w) = pair E (pair m h) → y = E ∧ (v = m ∧ w = h)" (by taut i d f))
				(ax_mp e (!! yi_val0 x k))))
		(theorem F yg_same_body ((S K class) (t set) (s #"is_set S") (k #"is_set K")) #"pr S t = pr S K → t = K"
			(proof
				(i #"pr a t = pr a d → t = d" (by cases))
				(c #"a = S ∧ d = K → (pr a t = pr a d ↔ pr S t = pr S K)" (by congr))
				(e #"t = d ∧ d = K → t = K" (mEqTrd anl anr))
				(k1 #"a = S → d = K → pr S t = pr S K → t = K" (by taut i c e))
				(k2 #"d = K → pr S t = pr S K → t = K" (ax_mp s (!! yi_val0 a k1)))
				(ax_mp k (!! yi_val0 d k2))))
		(theorem F yg_use ((R wff) (P L I F B S K E class) (q t y v w m h set) (b #"pr B (pr S K) ∈ P") (s #"is_set S") (k #"is_set K") (e #"is_set E") (ty #"R → yb_types E = S")
				(c #"R → yi_body P L I F E K m h"))
			#"pair y (pair v w) = pair E (pair m h) ∧ R → yi_env P → q = B → pr q (pr (yb_types y) t) ∈ P → yi_body P L I F y t v w"
			(proof
				(i #"pair y (pair v w) = pair E (pair m h) → y = E ∧ (v = m ∧ w = h)" (yg_same_state e))
				(u #"y = E → yb_types y = yb_types E" (by congr))
				(u2 #"y = E ∧ yb_types E = S → yb_types y = S" (mEqTrd (Lsyl u anl) anr))
				(p1 #"yb_types y = S → (pr q (pr (yb_types y) t) ∈ P ↔ pr q (pr S t) ∈ P)" (by congr))
				(p2 #"q = B → (pr q (pr S K) ∈ P ↔ pr B (pr S K) ∈ P)" (by congr))
				(o1 #"is_set (pr S t)" ym_pair_set) (o2 #"is_set (pr S K)" ym_pair_set)
				(o #"yi_env P ∧ (is_set (pr S t) ∧ is_set (pr S K)) → pr q (pr S t) ∈ P ∧ pr q (pr S K) ∈ P → pr S t = pr S K" yi_env_eq)
				(j #"pr S t = pr S K → t = K" (yg_same_body s k))
				(z #"(y = E ∧ t = K) ∧ (v = m ∧ w = h) → (yi_body P L I F y t v w ↔ yi_body P L I F E K m h)" (by congr))
				(by taut b ty c i u2 p1 p2 o1 o2 o j z)))
		(theorem F pub yg_end ((Q wff) (W M H class) (n #"pNat W")) #"Q → pair W (pair M H) ∈ yg_all"
			(proof
				(a #"pr W (pr M H) ∈ yg_all" (yg_all_in (ax_mp n yn_number) ym_pair_set))
				(La1i a)))
))
