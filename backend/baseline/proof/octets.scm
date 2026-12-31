# What is left of a word where a store has its last octets
(define-library (backend baseline proof octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/octets"))
		(import-unit F backend/baseline/proof/steps:F)

		# --An octet of a memory
		(theorem F yz_slice_at ((M P K class) (i b set) (bound j set)) #"pNat P → (pr i b ∈ bytes_slice M P K ↔ word_below K i ∧ pr (pAdd P i) b ∈ M)"
			(proof
				(m #"pr i b ∈ bytes_slice M P K ↔ word_below K i ∧ ∃ j (pAdd P i = j ∧ bytes_at M j b)" (!! yf_slice_at j))
				(x #"bytes_at M j b ↔ pr j b ∈ M" xEdge)
				(c #"pAdd P i = j → (pr (pAdd P i) b ∈ M ↔ pr j b ∈ M)" (by congr))
				(f1 #"pAdd P i = j ∧ bytes_at M j b → pr (pAdd P i) b ∈ M" (by taut x c))
				(f2 #"(∃ j (pAdd P i = j ∧ bytes_at M j b)) → pr (pAdd P i) b ∈ M" (!! eex j f1))
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(x1 #"bytes_at M a b ↔ pr a b ∈ M" xEdge)
				(c1 #"pAdd P i = a → (pr (pAdd P i) b ∈ M ↔ pr a b ∈ M)" (by congr))
				(s #"a = pAdd P i → pAdd P i = a" (opsSym Lid))
				(g1 #"((pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M) ∧ (finiteNat a ∧ a = pAdd P i) → pAdd P i = a ∧ bytes_at M a b" (by taut x1 c1 s))
				(g2 #"((pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M) ∧ (finiteNat a ∧ a = pAdd P i) → ∃ j (pAdd P i = j ∧ bytes_at M j b)" (by exi g1 a))
				(g3 #"(pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M → pNat (pAdd P i)" (by taut n1 n2))
				(g4 #"(pNat P ∧ word_below K i) ∧ pr (pAdd P i) b ∈ M → ∃ j (pAdd P i = j ∧ bytes_at M j b)" (!! opsUseNat a g3 g2))
				(by taut m f2 g4)))
		(theorem F yz_out_at ((S P K class) (a set)) #"ya_out S P K → a ∈ S → ¬ seq_win P K a" (proof (by inst (ya_out S P K) a)))
		(theorem F yz_same_at ((M N S class) (a b set)) #"ya_same_but M N S → ¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)"
			(proof
				(d #"ya_same_but M N S → ∀ x ∀ y (¬ x ∈ S → (pr x y ∈ N ↔ pr x y ∈ M)) ∧ ∀ x ∀ y (word_below word_mod8 y ∧ pr x y ∈ M → ∃ z (word_below word_mod8 z ∧ pr x z ∈ N))" Lid)
				(e #"ya_same_but M N S → ∀ x ∀ y (¬ x ∈ S → (pr x y ∈ N ↔ pr x y ∈ M))" (by taut d))
				(by inst e a b)))
		(theorem F yz_same_octet ((M N S P K class) (i b set) (bound a j set)) #"(ya_same_but M N S ∧ ya_out S P K) ∧ (pNat P ∧ word_below K i) → (pr (pAdd P i) b ∈ N ↔ pr (pAdd P i) b ∈ M)"
			(proof
				(o #"ya_out S P K → a ∈ S → ¬ seq_win P K a" yz_out_at)
				(s #"ya_same_but M N S → ¬ a ∈ S → (pr a b ∈ N ↔ pr a b ∈ M)" yz_same_at)
				(e #"a = pAdd P i → pAdd P i = a" (opsSym Lid))
				(w0 #"word_below K i ∧ pAdd P i = a → word_below K i ∧ pAdd P i = a" Lid)
				(w1 #"word_below K i ∧ pAdd P i = a → ∃ j (word_below K j ∧ pAdd P j = a)" (by exi w0 i))
				(w2 #"word_below K i ∧ pAdd P i = a → seq_win P K a" w1)
				(c1 #"a = pAdd P i → (pr a b ∈ N ↔ pr (pAdd P i) b ∈ N)" (by congr))
				(c2 #"a = pAdd P i → (pr a b ∈ M ↔ pr (pAdd P i) b ∈ M)" (by congr))
				(k #"((ya_same_but M N S ∧ ya_out S P K) ∧ (pNat P ∧ word_below K i)) ∧ (finiteNat a ∧ a = pAdd P i) → (pr (pAdd P i) b ∈ N ↔ pr (pAdd P i) b ∈ M)" (by taut o s e w2 c1 c2))
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(g #"(ya_same_but M N S ∧ ya_out S P K) ∧ (pNat P ∧ word_below K i) → pNat (pAdd P i)" (by taut n1 n2))
				(!! opsUseNat a g k)))

		# --The first octets of a word
		(def F yw_low ((M R K W class) (dummy i b set)) wff #"pNat R ∧ ∀ i ∀ b (word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W))")
		(theorem F yw_low_at ((M R K W class) (i b set)) #"yw_low M R K W → word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W)"
			(proof
				(d #"yw_low M R K W → ∀ x ∀ y (word_below K x → (pr (pAdd R x) y ∈ M ↔ pr x y ∈ mem_raw_le u8 W))" anr)
				(by inst d i b)))
		(theorem F yw_low_of ((Q wff) (M R K W class) (bound i b set) (n #"Q → pNat R") (h #"Q → word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W)")) #"Q → yw_low M R K W"
			(proof
				(a #"Q → ∀ i ∀ b (word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W))" (!! iald i (!! iald b h)))
				(iand n a)))
		(theorem F yw_below_less ((I K L class)) #"((pNat I ∧ pNat K) ∧ pNat L) ∧ (¬ paLT K L ∧ paLT I L) → paLT I K" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F yw_below ((K L class) (i set)) #"(pNat K ∧ pNat L) ∧ ¬ paLT K L → word_below L i → word_below K i"
			(proof
				(l #"((pNat i ∧ pNat K) ∧ pNat L) ∧ (¬ paLT K L ∧ paLT i L) → paLT i K" yw_below_less)
				(n #"word_below L i → pNat i" (word_belowNat Lid))
				(b1 #"word_below L i ↔ finiteNat i ∧ paLT i L" Lbiid)
				(b2 #"word_below K i ↔ finiteNat i ∧ paLT i K" Lbiid)
				(by taut l n b1 b2)))
		(theorem F yw_low_eight () #"pNat u8" (bkM-nat 8))
		(theorem F yw_low_nat ((M R K W class)) #"yw_low M R K W → pNat R"
			(proof
				(d #"yw_low M R K W → pNat R ∧ ∀ x ∀ y (word_below K x → (pr (pAdd R x) y ∈ M ↔ pr x y ∈ mem_raw_le u8 W))" Lid)
				(by taut d)))
		(theorem F pub yz_low ((Q wff) (M R K W class) (n #"pNat K") (k #"¬ paLT u8 K") (h #"Q → ya_word M R u8 W")) #"Q → yw_low M R K W"
			(proof
				(d #"ya_word M R u8 W → (pNat R ∧ yb_bits (pMul u8 u8) W) ∧ bytes_slice M R u8 = mem_raw_le u8 W" Lid)
				(s #"pNat R → (pr i b ∈ bytes_slice M R u8 ↔ word_below u8 i ∧ pr (pAdd R i) b ∈ M)" (!! yz_slice_at j))
				(c #"bytes_slice M R u8 = mem_raw_le u8 W → (pr i b ∈ bytes_slice M R u8 ↔ pr i b ∈ mem_raw_le u8 W)" (by congr))
				(e #"pNat u8" yw_low_eight)
				(l #"(pNat u8 ∧ pNat K) ∧ ¬ paLT u8 K → word_below K i → word_below u8 i" yw_below)
				(r #"Q → pNat R" (by taut h d))
				(g #"Q → word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W)" (by taut h d s c e l n k))
				(!! yw_low_of i b r g)))
		(theorem F pub yz_low_less ((Q wff) (M R K W L class) (n #"pNat K ∧ pNat L") (k #"¬ paLT K L") (h #"Q → yw_low M R K W")) #"Q → yw_low M R L W"
			(proof
				(d #"yw_low M R K W → pNat R" yw_low_nat)
				(a #"yw_low M R K W → word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W)" yw_low_at)
				(l #"(pNat K ∧ pNat L) ∧ ¬ paLT K L → word_below L i → word_below K i" yw_below)
				(r #"Q → pNat R" (Lsyl d h))
				(g #"Q → word_below L i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W)" (by taut h a l n k))
				(!! yw_low_of i b r g)))
		(theorem F pub yz_low_same ((Q wff) (M N S R K W class) (h #"Q → ya_same_but M N S") (o #"Q → ya_out S R K") (w #"Q → yw_low M R K W")) #"Q → yw_low N R K W"
			(proof
				(d #"yw_low M R K W → pNat R" yw_low_nat)
				(a #"yw_low M R K W → word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W)" yw_low_at)
				(s #"(ya_same_but M N S ∧ ya_out S R K) ∧ (pNat R ∧ word_below K i) → (pr (pAdd R i) b ∈ N ↔ pr (pAdd R i) b ∈ M)" (!! yz_same_octet x j))
				(r #"Q → pNat R" (Lsyl d w))
				(g #"Q → word_below K i → (pr (pAdd R i) b ∈ N ↔ pr i b ∈ mem_raw_le u8 W)" (by taut h o w d a s))
				(!! yw_low_of i b r g)))
		(theorem F pub yz_name_low ((Q wff) (M R K W class) (x set) (h #"Q → yw_low M R K W")) #"Q ∧ x = M → yw_low x R K W"
			(proof
				(d #"yw_low M R K W → pNat R" yw_low_nat)
				(a #"yw_low M R K W → word_below K i → (pr (pAdd R i) b ∈ M ↔ pr i b ∈ mem_raw_le u8 W)" yw_low_at)
				(c #"x = M → (pr (pAdd R i) b ∈ x ↔ pr (pAdd R i) b ∈ M)" (by congr))
				(r #"Q ∧ x = M → pNat R" (by taut h d))
				(g #"Q ∧ x = M → word_below K i → (pr (pAdd R i) b ∈ x ↔ pr i b ∈ mem_raw_le u8 W)" (by taut h a c))
				(!! yw_low_of i b r g)))))
