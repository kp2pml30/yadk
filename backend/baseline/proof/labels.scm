# The sites whose address isn't known yet, and the chains that link them
(define-library (backend baseline proof labels)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof regs-adds) rule stated-as)
		(prefix (only (backend baseline proof regs-labels) F) backend/baseline/proof/regs-labels:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/labels"))
		(import-unit F backend/baseline/proof/regs-labels:F)
		(define cat string-append)

		# --Classes with a member more or less
		(theorem F ll_ext ((Q wff) (A B class) (bound x set) (h #"Q → (x ∈ A ↔ x ∈ B)")) "Q → A = B"
			(proof
				(a #"Q → x ∈ A → x ∈ B" (by taut h)) (b #"Q → x ∈ B → x ∈ A" (by taut h))
				(s #"Q → A ⊆ B ∧ B ⊆ A" (iand (!! yk_sub x a) (!! yk_sub x b)))
				(Lsyl sub_antisym s)))
		(theorem F ll_in_add_at ((S A K class) (x set)) #"x = K → (K ∈ adjoin_class S A ↔ K ∈ S ∨ K = A)"
			(proof
				(m #"x ∈ adjoin_class S A ↔ x ∈ S ∨ x = A" in_adjoin)
				(c1 #"x = K → (x ∈ adjoin_class S A ↔ K ∈ adjoin_class S A)" (by congr))
				(c2 #"x = K → (x ∈ S ↔ K ∈ S)" (by congr))
				(c3 "x = K → (x = A ↔ K = A)" (by congr))
				(by taut m c1 c2 c3)))
		(theorem F ll_in_add ((S A K class)) #"is_set K → (K ∈ adjoin_class S A ↔ K ∈ S ∨ K = A)" '(!! yi_val0 x ll_in_add_at))
		(theorem F ll_in_but_at ((S A K class) (x set)) #"x = K → (K ∈ remove_class S A ↔ K ∈ S ∧ ¬ K = A)"
			(proof
				(m #"x ∈ remove_class S A ↔ x ∈ S ∧ ¬ x = A" in_remove)
				(c1 #"x = K → (x ∈ remove_class S A ↔ K ∈ remove_class S A)" (by congr))
				(c2 #"x = K → (x ∈ S ↔ K ∈ S)" (by congr))
				(c3 "x = K → (x = A ↔ K = A)" (by congr))
				(by taut m c1 c2 c3)))
		(theorem F ll_in_but ((S A K class)) #"is_set K → (K ∈ remove_class S A ↔ K ∈ S ∧ ¬ K = A)" '(!! yi_val0 x ll_in_but_at))
		(theorem F ll_add_set_at ((S A class) (x set)) #"x = A → is_set S → is_set (adjoin_class S A)"
			(proof
				(a #"is_set S → is_set (adjoin_class S x)" adjoin_is_set)
				(c "x = A → (is_set (adjoin_class S x) ↔ is_set (adjoin_class S A))" (by congr))
				(by taut a c)))
		(theorem F ll_add_set ((S A class)) #"is_set A → is_set S → is_set (adjoin_class S A)" '(!! yi_val0 x ll_add_set_at))
		(theorem F ll_but_set ((S A class)) #"is_set S → is_set (remove_class S A)"
			(proof (a #"is_set S → remove_class S A ⊆ S → is_set (remove_class S A)" sub_is_set) (b #"remove_class S A ⊆ S" remove_sub) (by taut a b)))
		(theorem F ll_same_site ((A B C P L K class)) #"((is_set A ∧ (is_set B ∧ is_set C)) ∧ (is_set P ∧ (is_set L ∧ is_set K))) ∧ pair A (pair B C) = pair P (pair L K) → A = P ∧ (B = L ∧ C = K)"
			(proof
				(a #"is_set A → is_set (pair B C) → is_set P → is_set (pair L K) → pair A (pair B C) = pair P (pair L K) → A = P ∧ pair B C = pair L K" pair_inj)
				(b #"is_set B → is_set C → is_set L → is_set K → pair B C = pair L K → B = L ∧ C = K" pair_inj)
				(s "is_set (pair B C)" ym_pair_set) (t "is_set (pair L K)" ym_pair_set)
				(by taut a b s t)))

		# --Sites and links
		(def F ll_site ((S L class) (dummy q f set)) class #"{q | pNat q ∧ ∃ f pair q (pair L f) ∈ S}")
		(def F ll_below ((R P class) (dummy q set)) class #"{q | q ∈ R ∧ paLT q P}")
		(def F ll_top ((R Q class) (dummy r set)) wff #"(pNat Q ∧ Q ∈ R) ∧ ∀ r (r ∈ R → ¬ paLT Q r)")
		(def F ll_link ((O R E class) (dummy q r set)) wff #"(E = mz ∧ ∀ r ¬ r ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))")
		(theorem F ll_site_at ((S L class) (q set) (bound f set)) #"q ∈ ll_site S L ↔ pNat q ∧ ∃ f pair q (pair L f) ∈ S" (proof (by member)))
		(theorem F ll_below_at ((R P class) (q set)) #"q ∈ ll_below R P ↔ q ∈ R ∧ paLT q P" (proof (by member)))
		(theorem F ll_site_in_at ((S L class) (q f set) (bound g set)) #"pNat q ∧ pair q (pair L f) ∈ S → q ∈ ll_site S L"
			(proof
				(i #"pNat q ∧ pair q (pair L f) ∈ S → pair q (pair L f) ∈ S" anr)
				(e #"pNat q ∧ pair q (pair L f) ∈ S → ∃ g pair q (pair L g) ∈ S" (by exi i f))
				(m #"q ∈ ll_site S L ↔ pNat q ∧ ∃ g pair q (pair L g) ∈ S" ll_site_at)
				(by taut e m)))
		(theorem F ll_site_in ((S L class) (q f set)) #"pNat q ∧ pair q (pair L f) ∈ S → q ∈ ll_site S L" (with-dummies (g) 'll_site_in_at))
		(theorem F ll_site_nat_at ((S L class) (q set) (bound f set)) #"q ∈ ll_site S L → pNat q"
			(proof (m #"q ∈ ll_site S L ↔ pNat q ∧ ∃ f pair q (pair L f) ∈ S" ll_site_at) (by taut m)))
		(theorem F ll_site_nat ((S L class) (q set)) #"q ∈ ll_site S L → pNat q" (with-dummies (f) 'll_site_nat_at))
		(theorem F ll_less_not ((A B class)) "pNat A ∧ pNat B → paLT A B → ¬ paLT B A" (proof (by lia :cert ((0 1)))))
		(theorem F ll_less_eq ((A B class)) "(pNat A ∧ pNat B) ∧ ¬ paLT B A → A = B ∨ paLT A B" (proof (by lia :cert ((0 1)))))
		(theorem F ll_less_if ((A B class)) "(pNat A ∧ pNat B) ∧ (¬ A = B ∧ ¬ paLT B A) → paLT A B"
			(proof (a "(pNat A ∧ pNat B) ∧ ¬ paLT B A → A = B ∨ paLT A B" ll_less_eq) (by taut a)))
		(theorem F ll_top_at ((R Q class) (r set)) #"ll_top R Q → r ∈ R → ¬ paLT Q r"
			(proof (d #"ll_top R Q → ∀ x (x ∈ R → ¬ paLT Q x)" anr) (by inst d r)))
		(theorem F ll_top_in_at ((R Q class) (bound x set)) "ll_top R Q → pNat Q ∧ Q ∈ R" (proof (d "ll_top R Q → (pNat Q ∧ Q ∈ R) ∧ ∀ x (x ∈ R → ¬ paLT Q x)" Lid) (yz_left d)))
		(theorem F ll_top_in ((R Q class)) "ll_top R Q → pNat Q ∧ Q ∈ R" (with-dummies (x) 'll_top_in_at))
		(theorem F ll_top_of ((Q wff) (R P class) (bound r set) (n #"Q → pNat P ∧ P ∈ R") (h #"Q → r ∈ R → ¬ paLT P r")) "Q → ll_top R P"
			(proof (a #"Q → ∀ r (r ∈ R → ¬ paLT P r)" (!! iald r h)) (iand n a)))
		(theorem F ll_link_0 ((R E class) (r set) (bound x set)) #"E = mz ∧ (∀ x ¬ x ∈ R) → ¬ r ∈ R"
			(proof (d #"E = mz ∧ (∀ x ¬ x ∈ R) → ∀ x ¬ x ∈ R" anr) (by inst d r)))

		# --A link is a function of the sites
		(theorem F ll_same_number ((A B class)) #"(pNat A ∧ pNat B) ∧ (¬ paLT A B ∧ ¬ paLT B A) → A = B"
			(proof (a #"(pNat A ∧ pNat B) ∧ ¬ paLT A B → B = A ∨ paLT B A" (by lia :cert ((0 1)))) (c "B = A → A = B" Teqcom) (by taut a c)))
		(theorem F ll_link_sum ((O E A Q R class)) #"((pNat O ∧ pNat E) ∧ (pNat A ∧ pNat R)) ∧ ((Q = R ∧ pAdd E (pAdd O O) = pAdd Q Q) ∧ pAdd A (pAdd O O) = pAdd R R) → E = A"
			(proof (by lia :cert ((0 2) (1 1) (2 -1)))))
		(theorem F ll_tops ((O R E A class) (q r set))
			#"(pNat O ∧ (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) ∧ (ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r)) → E = A"
			(proof
				(a #"ll_top R q → r ∈ R → ¬ paLT q r" ll_top_at) (b #"ll_top R r → q ∈ R → ¬ paLT r q" ll_top_at)
				(pq #"ll_top R q → pNat q ∧ q ∈ R" ll_top_in) (pr0 #"ll_top R r → pNat r ∧ r ∈ R" ll_top_in)
				(e #"(pNat q ∧ pNat r) ∧ (¬ paLT q r ∧ ¬ paLT r q) → q = r" ll_same_number)
				(s #"((pNat O ∧ pNat E) ∧ (pNat A ∧ pNat r)) ∧ ((q = r ∧ pAdd E (pAdd O O) = pAdd q q) ∧ pAdd A (pAdd O O) = pAdd r r) → E = A" ll_link_sum)
				(by taut a b pq pr0 e s)))
		(define top "(ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))")
		(theorem F ll_link_fun_at ((O R E A class) (bound q r x set)) #"pNat O ∧ (ll_link O R E ∧ ll_link O R A) → E = A"
			(proof
				(o1 #"ll_link O R E → (E = mz ∧ ∀ x ¬ x ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))" Lid)
				(o2 #"ll_link O R A → (A = mz ∧ ∀ x ¬ x ∈ R) ∨ ∃ r (ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r))" Lid)
				(z1 #"E = mz ∧ (∀ x ¬ x ∈ R) → ¬ r ∈ R" ll_link_0) (z2 #"A = mz ∧ (∀ x ¬ x ∈ R) → ¬ q ∈ R" ll_link_0)
				(pq #"ll_top R q → pNat q ∧ q ∈ R" ll_top_in) (pr0 #"ll_top R r → pNat r ∧ r ∈ R" ll_top_in)
				(t0"E = mz ∧ A = mz → E = A" (mEqTrd anl (opsSym anr)))
				(n1 #"ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → ¬ (A = mz ∧ ∀ x ¬ x ∈ R)" (by taut z2 pq))
				(n2 #"(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → ¬ (A = mz ∧ ∀ x ¬ x ∈ R)" (!! eex q n1))
				(n3 #"ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r) → ¬ (E = mz ∧ ∀ x ¬ x ∈ R)" (by taut z1 pr0))
				(n4 #"(∃ r (ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r))) → ¬ (E = mz ∧ ∀ x ¬ x ∈ R)" (!! eex r n3))
				(t #"(pNat O ∧ (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) ∧ (ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r)) → E = A" ll_tops)
				(t1 #"ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r) → pNat O → ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → E = A" (by taut t))
				(t2 #"(∃ r (ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r))) → pNat O → ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → E = A" (!! eex r t1))
				(t3 #"ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → pNat O → (∃ r (ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r))) → E = A" (by taut t2))
				(t4 #"(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → pNat O → (∃ r (ll_top R r ∧ (pNat A ∧ pAdd A (pAdd O O) = pAdd r r))) → E = A" (!! eex q t3))
				(by taut o1 o2 t0 n2 n4 t4)))
		(theorem F pub ll_link_fun ((O R E A class)) #"pNat O ∧ (ll_link O R E ∧ ll_link O R A) → E = A" (with-dummies (q r x) 'll_link_fun_at))
		(theorem F ll_link_nat_at ((O R E class) (bound q x set)) #"ll_link O R E → pNat E"
			(proof
				(o #"ll_link O R E → (E = mz ∧ ∀ x ¬ x ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))" Lid)
				(z "pNat mz" pZeroNat) (c "E = mz → (pNat E ↔ pNat mz)" (by congr))
				(k #"ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → pNat E" anrl)
				(k2 #"(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → pNat E" (!! eex q k))
				(by taut o z c k2)))
		(theorem F pub ll_link_nat ((O R E class)) #"ll_link O R E → pNat E" (with-dummies (q x) 'll_link_nat_at))
		# the way from the greatest site to the link, and back
		(theorem F ll_link_val ((O R E P class) (q set) (bound x set)) #"q = P → ll_top R P ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd P P) → ∃ x (ll_top R x ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd x x))"
			(proof
				(c #"q = P → ((ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q)) ↔ (ll_top R P ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd P P)))" (by congr))
				(i #"q = P ∧ (ll_top R P ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd P P)) → ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q)" (by taut c))
				(e #"q = P ∧ (ll_top R P ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd P P)) → ∃ x (ll_top R x ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd x x))" (by exi i q))
				(by taut e)))
		(theorem F ll_link_of_at ((O R E P class) (bound q x r set)) #"ll_top R P ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd P P) → ll_link O R E"
			(proof
				(n #"ll_top R P → pNat P ∧ P ∈ R" ll_top_in) (s "pNat P → is_set P" yn_number)
				(v #"is_set P → ll_top R P ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd P P) → ∃ x (ll_top R x ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd x x))" (!! yi_val0 q ll_link_val))
				(o #"(E = mz ∧ ∀ r ¬ r ∈ R) ∨ (∃ x (ll_top R x ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd x x))) → ll_link O R E" Lid)
				(by taut n s v o)))
		(theorem F pub ll_link_of ((O R E P class)) #"ll_top R P ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd P P) → ll_link O R E" (with-dummies (q x r) 'll_link_of_at))
		# a link that isn't 0 has its site
		(theorem F ll_link_use ((Q G wff) (O R E class) (bound q set) (e #"Q → ll_link O R E ∧ ¬ E = mz") (h #"Q ∧ (ll_top R q ∧ pAdd E (pAdd O O) = pAdd q q) → G")) "Q → G"
			(proof
				(o #"ll_link O R E → (E = mz ∧ ∀ x ¬ x ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))" Lid)
				(k #"ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → Q → G" (by taut h))
				(k2 #"(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → Q → G" (!! eex q k))
				(by taut e o k2)))
		(theorem F ll_none_sum ((O E Q class)) #"(pNat O ∧ pNat Q) ∧ (E = mz ∧ paLT O Q) → ¬ pAdd E (pAdd O O) = pAdd Q Q" (proof (by lia :cert (lt ((1 2) (0 1))))))
		(theorem F ll_link_none_at ((Q wff) (O R E class) (r set) (bound q s x set) (n "Q → pNat O") (e #"Q → ll_link O R E ∧ E = mz") (h #"Q → s ∈ R → paLT O s")) #"Q → ¬ r ∈ R"
			(proof
				(o #"ll_link O R E → (E = mz ∧ ∀ x ¬ x ∈ R) ∨ ∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))" Lid)
				(z #"E = mz ∧ (∀ x ¬ x ∈ R) → ¬ r ∈ R" ll_link_0)
				(a #"Q → ∀ s (s ∈ R → paLT O s)" (!! iald s h)) (b #"Q → q ∈ R → paLT O q" (by inst a q))
				(pq #"ll_top R q → pNat q ∧ q ∈ R" ll_top_in)
				(l #"(pNat O ∧ pNat q) ∧ (E = mz ∧ paLT O q) → ¬ pAdd E (pAdd O O) = pAdd q q" ll_none_sum)
				(k #"ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q) → ¬ Q" (by taut n e b pq l))
				(k2 #"(∃ q (ll_top R q ∧ (pNat E ∧ pAdd E (pAdd O O) = pAdd q q))) → ¬ Q" (!! eex q k))
				(by taut e o z k2)))
		(theorem F ll_link_none ((Q wff) (O R E class) (r set) (bound s set) (n "Q → pNat O") (e #"Q → ll_link O R E ∧ E = mz") (h #"Q → s ∈ R → paLT O s")) #"Q → ¬ r ∈ R"
			'(!! ll_link_none_at q s x n e h))

		# --1 site more or less
		(define added "(adjoin_class S (pair P (pair L K)))")
		(define without "(remove_class S (pair P (pair L K)))")
		(define nums "((pNat P ∧ (is_set L ∧ is_set K)) ∧ is_set M)")
		(define pq "pair q (pair M f)")
		(define this "pair P (pair L K)")
		(define site-parts
			`((ps ,(cat "is_set (" pq ")") ym_pair_set)
				(j ,(cat "((is_set q ∧ (is_set M ∧ is_set f)) ∧ (is_set P ∧ (is_set L ∧ is_set K))) ∧ " pq " = " this " → q = P ∧ (M = L ∧ f = K)") ll_same_site)
				(sq "is_set q" set_is_set) (sf "is_set f" set_is_set) (sp "pNat P → is_set P" yn_number)
				(m2 ,(cat "q ∈ ll_site S M ↔ pNat q ∧ ∃ f " pq " ∈ S") ll_site_at)
				(i ,(cat "pNat q ∧ " pq " ∈ S → q ∈ ll_site S M") ll_site_in)))
		(rule F ll_site_new_at ((S P L K M class) (q x set)) (cat "x = K → (" nums " ∧ (q = P ∧ M = L)) → q ∈ ll_site " added " M")
			`(:steps
				(a ,(cat "is_set (pair q (pair M x)) → (pair q (pair M x) ∈ " added " ↔ pair q (pair M x) ∈ S ∨ pair q (pair M x) = " this ")") ll_in_add)
				(ps "is_set (pair q (pair M x))" ym_pair_set)
				(e ,(cat "(q = P ∧ M = L) ∧ x = K → pair q (pair M x) = " this) (by congr))
				(c "q = P → (pNat q ↔ pNat P)" (by congr))
				(i ,(cat "pNat q ∧ pair q (pair M x) ∈ " added " → q ∈ ll_site " added " M") ll_site_in)
				(by taut a ps e c i)))
		(rule F ll_site_new ((S P L K M class) (q set) (bound x set)) (cat nums " ∧ (q = P ∧ M = L) → q ∈ ll_site " added " M")
			`(:steps
				(v ,(cat "is_set K → (" nums " ∧ (q = P ∧ M = L)) → q ∈ ll_site " added " M") (!! yi_val0 x ll_site_new_at))
				(by taut v)))
		(rule F ll_site_add_at ((S P L K M class) (q set) (bound f x set)) (cat nums " → (q ∈ ll_site " added " M ↔ q ∈ ll_site S M ∨ (q = P ∧ M = L))")
			`(:steps
				,@site-parts
				(m1 ,(cat "q ∈ ll_site " added " M ↔ pNat q ∧ ∃ f " pq " ∈ " added) ll_site_at)
				(a ,(cat "is_set (" pq ") → (" pq " ∈ " added " ↔ " pq " ∈ S ∨ " pq " = " this ")") ll_in_add)
				(i1 ,(cat "pNat q ∧ " pq " ∈ " added " → q ∈ ll_site " added " M") ll_site_in)
				(f1 ,(cat pq " ∈ " added " → pNat q → " nums " → q ∈ ll_site S M ∨ (q = P ∧ M = L)") (by taut a ps j sq sf sp i))
				(f2 ,(cat "(∃ f " pq " ∈ " added ") → pNat q → " nums " → q ∈ ll_site S M ∨ (q = P ∧ M = L)") (!! eex f f1))
				(g1 ,(cat pq " ∈ S → pNat q → q ∈ ll_site " added " M") (by taut a ps i1))
				(g2 ,(cat "(∃ f " pq " ∈ S) → pNat q → q ∈ ll_site " added " M") (!! eex f g1))
				(n ,(cat nums " ∧ (q = P ∧ M = L) → q ∈ ll_site " added " M") (!! ll_site_new x))
				(by taut m1 m2 f2 g2 n)))
		(rule F ll_site_add ((S P L K M class) (q set)) (cat nums " → (q ∈ ll_site " added " M ↔ q ∈ ll_site S M ∨ (q = P ∧ M = L))") '(!! ll_site_add_at f x))
		(rule F ll_site_but_at ((Q wff) (S P L K M class) (q set) (bound f set) (n ,(cat "Q → " nums)) (u "Q → pair P (pair L f) ∈ S → f = K"))
			(cat "Q → (q ∈ ll_site " without " M ↔ q ∈ ll_site S M ∧ ¬ (q = P ∧ M = L))")
			`(:steps
				,@site-parts
				(m1 ,(cat "q ∈ ll_site " without " M ↔ pNat q ∧ ∃ f " pq " ∈ " without) ll_site_at)
				(a ,(cat "is_set (" pq ") → (" pq " ∈ " without " ↔ " pq " ∈ S ∧ ¬ " pq " = " this ")") ll_in_but)
				(i1 ,(cat "pNat q ∧ " pq " ∈ " without " → q ∈ ll_site " without " M") ll_site_in)
				(e ,(cat "(q = P ∧ M = L) ∧ f = K → " pq " = " this) (by congr))
				(c ,(cat "q = P ∧ M = L → (" pq " ∈ S ↔ pair P (pair L f) ∈ S)") (by congr))
				(f1 ,(cat pq " ∈ " without " → pNat q → Q → q ∈ ll_site S M ∧ ¬ (q = P ∧ M = L)") (by taut a ps e c u i))
				(f2 ,(cat "(∃ f " pq " ∈ " without ") → pNat q → Q → q ∈ ll_site S M ∧ ¬ (q = P ∧ M = L)") (!! eex f f1))
				(g1 ,(cat pq " ∈ S → pNat q → Q → ¬ (q = P ∧ M = L) → q ∈ ll_site " without " M") (by taut a ps i1 j sq sf sp n))
				(g2 ,(cat "(∃ f " pq " ∈ S) → pNat q → Q → ¬ (q = P ∧ M = L) → q ∈ ll_site " without " M") (!! eex f g1))
				(by taut m1 m2 f2 g2)))

		# --What that leaves of the sites of a label
		(theorem F ll_below_same ((Q wff) (A B R class) (bound x set) (h #"Q ∧ paLT x R → (x ∈ A ↔ x ∈ B)")) "Q → ll_below A R = ll_below B R"
			(proof
				(a #"x ∈ ll_below A R ↔ x ∈ A ∧ paLT x R" ll_below_at) (b #"x ∈ ll_below B R ↔ x ∈ B ∧ paLT x R" ll_below_at)
				(k #"Q → (x ∈ ll_below A R ↔ x ∈ ll_below B R)" (by taut a b h))
				(!! ll_ext x k)))
		(theorem F ll_below_all ((Q wff) (R P class) (bound x set) (h #"Q ∧ x ∈ R → paLT x P")) "Q → ll_below R P = R"
			(proof
				(a #"x ∈ ll_below R P ↔ x ∈ R ∧ paLT x P" ll_below_at)
				(k #"Q → (x ∈ ll_below R P ↔ x ∈ R)" (by taut a h))
				(!! ll_ext x k)))
		(rule F ll_add_other ((S P L K M class) (bound x set)) (cat nums " ∧ ¬ M = L → ll_site " added " M = ll_site S M")
			`(:steps
				(a ,(cat nums " → (x ∈ ll_site " added " M ↔ x ∈ ll_site S M ∨ (x = P ∧ M = L))") ll_site_add)
				(k ,(cat nums " ∧ ¬ M = L → (x ∈ ll_site " added " M ↔ x ∈ ll_site S M)") (by taut a))
				(!! ll_ext x k)))
		(rule F ll_add_below ((S P L K M R class) (bound x set)) (cat nums " ∧ ¬ paLT P R → ll_below (ll_site " added " M) R = ll_below (ll_site S M) R")
			`(:steps
				(a ,(cat nums " → (x ∈ ll_site " added " M ↔ x ∈ ll_site S M ∨ (x = P ∧ M = L))") ll_site_add)
				(c "x = P → (paLT x R ↔ paLT P R)" (by congr))
				(k ,(cat "(" nums " ∧ ¬ paLT P R) ∧ paLT x R → (x ∈ ll_site " added " M ↔ x ∈ ll_site S M)") (by taut a c))
				(!! ll_below_same x k)))
		(rule F ll_add_top ((Q wff) (S P L K class) (bound x set) (n "Q → pNat P ∧ (is_set L ∧ is_set K)") (h #"Q ∧ x ∈ ll_site S L → paLT x P")) (cat "Q → ll_top (ll_site " added " L) P")
			`(:steps
				(s "pNat P → is_set P" yn_number) (e "L = L" mEqId) (r "pNat P → ¬ paLT P P" ordIrrefl)
				(a ,(cat "((pNat P ∧ (is_set L ∧ is_set K)) ∧ is_set L) → (x ∈ ll_site " added " L ↔ x ∈ ll_site S L ∨ (x = P ∧ L = L))") ll_site_add)
				(c1 ,(cat "x = P → (x ∈ ll_site " added " L ↔ P ∈ ll_site " added " L)") (by congr)) (c2 "x = P → (paLT P x ↔ paLT P P)" (by congr))
				(v0 ,(cat "x = P → Q → P ∈ ll_site " added " L") (by taut n a e c1))
				(v1 ,(cat "is_set P → Q → P ∈ ll_site " added " L") (!! yi_val0 x v0))
				(sn #"x ∈ ll_site S L → pNat x" ll_site_nat)
				(o "pNat x ∧ pNat P → paLT x P → ¬ paLT P x" ll_less_not)
				(k ,(cat "Q → x ∈ ll_site " added " L → ¬ paLT P x") (by taut n a h r c2 sn o))
				(m ,(cat "Q → pNat P ∧ P ∈ ll_site " added " L") (by taut n s v1))
				(!! ll_top_of x m k)))
		(rule F ll_but_other ((Q wff) (S P L K M class) (bound x f set) (n ,(cat "Q → " nums)) (u "Q → pair P (pair L f) ∈ S → f = K") (d "Q → ¬ M = L")) (cat "Q → ll_site " without " M = ll_site S M")
			`(:steps
				(a ,(cat "Q → (x ∈ ll_site " without " M ↔ x ∈ ll_site S M ∧ ¬ (x = P ∧ M = L))") (!! ll_site_but_at f n u))
				(k ,(cat "Q → (x ∈ ll_site " without " M ↔ x ∈ ll_site S M)") (by taut a d))
				(!! ll_ext x k)))
		(rule F ll_but_below ((Q wff) (S P L K R class) (bound x f set) (n "Q → pNat P ∧ (is_set L ∧ is_set K)") (u "Q → pair P (pair L f) ∈ S → f = K") (d "Q → ¬ paLT P R")) (cat "Q → ll_below (ll_site " without " L) R = ll_below (ll_site S L) R")
			`(:steps
				(n1 "Q → (pNat P ∧ (is_set L ∧ is_set K)) ∧ is_set L" (by taut n))
				(a ,(cat "Q → (x ∈ ll_site " without " L ↔ x ∈ ll_site S L ∧ ¬ (x = P ∧ L = L))") (!! ll_site_but_at f n1 u))
				(c "x = P → (paLT x R ↔ paLT P R)" (by congr))
				(k ,(cat "Q ∧ paLT x R → (x ∈ ll_site " without " L ↔ x ∈ ll_site S L)") (by taut a c d))
				(!! ll_below_same x k)))
		# those that are left are those below the greatest one
		(rule F ll_but_rest ((Q wff) (S P L K class) (bound x f set) (n "Q → pNat P ∧ (is_set L ∧ is_set K)") (u "Q → pair P (pair L f) ∈ S → f = K") (t "Q → ll_top (ll_site S L) P")) (cat "Q → ll_site " without " L = ll_below (ll_site S L) P")
			`(:steps
				(n1 "Q → (pNat P ∧ (is_set L ∧ is_set K)) ∧ is_set L" (by taut n))
				(a ,(cat "Q → (x ∈ ll_site " without " L ↔ x ∈ ll_site S L ∧ ¬ (x = P ∧ L = L))") (!! ll_site_but_at f n1 u))
				(b "x ∈ ll_below (ll_site S L) P ↔ x ∈ ll_site S L ∧ paLT x P" ll_below_at)
				(o "ll_top (ll_site S L) P → x ∈ ll_site S L → ¬ paLT P x" ll_top_at)
				(e "L = L" mEqId) (sn "x ∈ ll_site S L → pNat x" ll_site_nat)
				(w "(pNat x ∧ pNat P) ∧ (¬ x = P ∧ ¬ paLT P x) → paLT x P" ll_less_if)
				(c "x = P → (paLT x P ↔ paLT P P)" (by congr)) (r "pNat P → ¬ paLT P P" ordIrrefl)
				(k ,(cat "Q → (x ∈ ll_site " without " L ↔ x ∈ ll_below (ll_site S L) P)") (by taut a b o e sn w c r n t))
				(!! ll_ext x k)))
))
