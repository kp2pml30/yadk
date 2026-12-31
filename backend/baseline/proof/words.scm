# Terms for the words that ops give, and that they are what the ops give
(define-library (backend baseline proof words)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(only (model yair raw bodies) stated)
		(only (model yair raw tests raw) word-bits)
		(prefix (only (model yair raw eight) F) model/yair/raw/eight:)
		(prefix (only (model yair raw values) F) model/yair/raw/values:)
		(prefix (only (model yair raw names) F) model/yair/raw/names:))
	(export F is-one)
	(begin
		(define F (unit "backend/baseline/proof/words"))
		(import-unit F model/yair/raw/eight:F)
		(import-unit F model/yair/raw/values:F)
		(import-unit F model/yair/raw/names:F)
		(define cat string-append)
		(define (name . parts) (string->symbol (foldr string-append "" parts)))

		(def F yw_the ((P class) (dummy x y set)) class #"{y | ∃ x (x ∈ P ∧ y ∈ x)}")
		(def F yw_get ((M R class) (dummy z set)) class #"yw_the {z | ya_word M R u8 z}")
		(def F yw_add ((W X Y class) (dummy z set)) class #"yw_the {z | yb_bits W z ∧ yv_add W X Y z}")
		(def F yw_sub ((W X Y class) (dummy z set)) class #"yw_the {z | yb_bits W z ∧ yv_sub W X Y z}")
		(def F yw_eq ((W X Y class) (dummy z set)) class #"yw_the {z | yb_bits u1 z ∧ yv_eq W X Y z}")
		(def F yw_ltu ((W X Y class) (dummy z set)) class #"yw_the {z | yb_bits u1 z ∧ yv_ltu W X Y z}")
		(def F yw_shl ((W K X class) (dummy z set)) class #"yw_the {z | yb_bits W z ∧ yv_shl W K X z}")
		(def F yw_lshr ((W K X class) (dummy z set)) class #"yw_the {z | yb_bits W z ∧ yv_lshr W K X z}")
		(def F yw_trunc ((W K X class) (dummy z set)) class #"yw_the {z | yb_bits K z ∧ yv_trunc W K X z}")
		(def F yw_links ((P L class) (dummy b k w set)) wff #"(yi_env P ∧ yi_env L) ∧ ∀ b ∀ k (pr b k ∈ P → ∃ w (yb_bits u40 w ∧ pr b w ∈ L))")
		(def F yw_word ((L B class) (dummy z set)) class #"yw_the {z | yb_bits u40 z ∧ pr B z ∈ L}")

		# The only member of a class
		(theorem F yw_the_at ((P class) (a set) (bound v set)) #"a ∈ P ∧ ∀ v (v ∈ P → v = a) → yw_the P = a"
			(proof
				(m #"t ∈ yw_the P ↔ ∃ x (x ∈ P ∧ t ∈ x)" (by member))
				(i0 #"(∀ v (v ∈ P → v = a)) → ∀ v (v ∈ P → v = a)" Lid)
				(i #"(∀ v (v ∈ P → v = a)) → x ∈ P → x = a" (by inst i0 x))
				(c #"x = a → (t ∈ x ↔ t ∈ a)" (by congr))
				(k1 #"(a ∈ P ∧ ∀ v (v ∈ P → v = a)) ∧ (x ∈ P ∧ t ∈ x) → t ∈ a" (by taut i c))
				(k2 #"a ∈ P ∧ ∀ v (v ∈ P → v = a) → (∃ x (x ∈ P ∧ t ∈ x)) → t ∈ a" (!! opsElim x (exp k1)))
				(j0 #"a ∈ P ∧ t ∈ a → a ∈ P ∧ t ∈ a" Lid)
				(j1 #"a ∈ P ∧ t ∈ a → ∃ x (x ∈ P ∧ t ∈ x)" (by exi j0 a))
				(s1 #"t ∈ yw_the P ↔ t ∈_class yw_the P" set_mem)
				(s2 #"t ∈ a ↔ t ∈_class a" set_mem)
				(k3 #"a ∈ P ∧ ∀ v (v ∈ P → v = a) → (t ∈_class yw_the P ↔ t ∈_class a)" (by taut m k2 j1 s1 s2))
				(!! iald t k3)))

		# The theorem NAME: TERM, which stands for the z of PHI, is one, where CTX is. SOME are the steps of `CTX → ∃ z PHI`, the last without a name, ONE those of
		# `CTX ∧ (PHI ∧ PHI at u) → z = u`
		(define (is-one F vis tag binders ctx phi term some one)
			(define P (cat "{v | " (phi "v") "}"))
			(define some-name (name tag "_some"))
			(define one-name (name tag "_one"))
			(define all (cat "(" ctx ")"))
			(define F1 (stated F 'local some-name `(,@binders (bound z set)) (cat all " → ∃ z (" (phi "z") ")") some))
			(define F2 (stated F1 'local one-name `(,@binders (z u set)) (cat all " ∧ ((" (phi "z") ") ∧ (" (phi "u") ")) → z = u") one))
			(stated F2 vis (name tag "_is") binders (cat all " → " (phi term))
				(list
					(list 'm1 (cat "z ∈ " P " ↔ " (phi "z")) '(by member))
					(list 'm2 (cat "u ∈ " P " ↔ " (phi "u")) '(by member))
					(list 'o (cat all " ∧ ((" (phi "u") ") ∧ (" (phi "z") ")) → u = z") one-name)
					(list 'k1 (cat all " ∧ (" (phi "z") ") → u ∈ " P " → u = z") '(by taut m2 o))
					(list 'k2 (cat all " ∧ (" (phi "z") ") → ∀ u (u ∈ " P " → u = z)") '(!! iald u k1))
					(list 'a1 (cat "z ∈ " P " ∧ ∀ u (u ∈ " P " → u = z) → yw_the " P " = z") '(!! yw_the_at u))
					(list 'a2 (cat "z ∈ " P " ∧ ∀ u (u ∈ " P " → u = z) → " term " = z") 'a1)
					(list 'a3 (cat term " = z → ((" (phi term) ") ↔ (" (phi "z") "))") '(by congr))
					(list 'k3 (cat all " ∧ (" (phi "z") ") → " (phi term)) '(by taut m1 k2 a2 a3))
					(list 'k4 (cat all " → (∃ z (" (phi "z") ")) → " (phi term)) '(!! opsElim z (exp k3)))
					(list 's1 (cat all " → ∃ z (" (phi "z") ")") `(!! ,some-name z))
					'(by taut s1 k4))))

		(theorem F yw_eight () #"pMul u8 u8 = u40" (bkM-mul 8 8))
		(theorem F yw_one () #"pNat u1" (bkM-nat 1))
		(define F
			(is-one F 'pub "yw_get" '((M R class)) "yi_memory M ∧ ya_area M R u8" (λ (z) (cat "ya_word M R u8 " z)) "(yw_get M R)"
				'((o #"yi_memory M → ya_area M R u8 → bytes_seq (bytes_slice M R u8) u8" ya_area_octets)
					(w #"bytes_seq (bytes_slice M R u8) u8 → ∃ z (yb_bits u40 z ∧ bytes_slice M R u8 = mem_raw_le u8 z)" (!! ya_word_of z))
					(s #"ya_area M R u8 → (pNat R ∧ pNat u8) ∧ paLT (pAdd R u8) word_mod64" ya_area_size)
					(e #"pMul u8 u8 = u40" yw_eight)
					(c #"pMul u8 u8 = u40 → (yb_bits (pMul u8 u8) z ↔ yb_bits u40 z)" (by congr))
					(k1 #"pNat R → yb_bits u40 z ∧ bytes_slice M R u8 = mem_raw_le u8 z → ya_word M R u8 z" (by taut e c (ya_word M R u8 z)))
					(k2 #"pNat R → (∃ z (yb_bits u40 z ∧ bytes_slice M R u8 = mem_raw_le u8 z)) → ∃ z ya_word M R u8 z" (!! eximd z k1))
					(by taut o w s k2))
				`((n #"pNat u8" ,(bkM-nat 8))
					(j #"pNat u8 → yb_bits (pMul u8 u8) z → yb_bits (pMul u8 u8) u → mem_raw_le u8 z = mem_raw_le u8 u → z = u" yo_leInj)
					(t #"bytes_slice M R u8 = mem_raw_le u8 z ∧ bytes_slice M R u8 = mem_raw_le u8 u → mem_raw_le u8 z = mem_raw_le u8 u" (mEqTrd (opsSym anl) anr))
					(by taut n j t (ya_word M R u8 z) (ya_word M R u8 u)))))

		# --Remainders
		(theorem F yw_over ((X Q class)) #"(pNat X ∧ pNat Q) ∧ paLT X Q → paLT mz Q" (proof (word_posFromBound anll anr)))
		(theorem F yw_rem_some ((W T class) (bound z set)) #"(yb_bits W mz ∧ pNat T) ∧ paLT mz (pow2 W) → ∃ z (yb_bits W z ∧ paRem T (pow2 W) z)"
			(proof
				(p #"pNat (pow2 W)" word_powNat)
				(r #"pNat (pow2 W) → paLT mz (pow2 W) → pNat T → ∃ z (finiteNat z ∧ paRem T (pow2 W) z)" (!! word_remTotal z))
				(n #"finiteNat z → pNat z" indNatCv)
				(l #"paRem T (pow2 W) z → paLT z (pow2 W)" anl)
				(k1 #"yb_bits W mz → finiteNat z ∧ paRem T (pow2 W) z → yb_bits W z ∧ paRem T (pow2 W) z" (by taut n l (yb_bits W mz) (yb_bits W z)))
				(k2 #"yb_bits W mz → (∃ z (finiteNat z ∧ paRem T (pow2 W) z)) → ∃ z (yb_bits W z ∧ paRem T (pow2 W) z)" (!! eximd z k1))
				(by taut p r k2)))
		(theorem F yw_rem_one ((W T class) (z u set)) #"(yb_bits W z ∧ paRem T (pow2 W) z) ∧ (yb_bits W u ∧ paRem T (pow2 W) u) → z = u"
			(proof
				(p #"pNat (pow2 W)" word_powNat)
				(n #"pNat (pow2 W) → pNat z → pNat u → paRem T (pow2 W) z → paRem T (pow2 W) u → z = u" word_remUnique)
				(by taut p n (yb_bits W z) (yb_bits W u))))
		(theorem F yw_width ((W X class)) #"yb_bits W X → (yb_bits W mz ∧ pNat X) ∧ (paLT mz (pow2 W) ∧ pNat W)"
			(proof
				(p #"pNat (pow2 W)" word_powNat)
				(o #"(pNat X ∧ pNat (pow2 W)) ∧ paLT X (pow2 W) → paLT mz (pow2 W)" yw_over)
				(z #"pNat mz" pZeroNat)
				(by taut p o z (yb_bits W X) (yb_bits W mz))))
		(define F
			(is-one F 'pub "yw_add" '((W X Y class)) "yb_bits W X ∧ yb_bits W Y" (λ (z) (cat "yb_bits W " z " ∧ yv_add W X Y " z)) "(yw_add W X Y)"
				'((w1 #"yb_bits W X → (yb_bits W mz ∧ pNat X) ∧ (paLT mz (pow2 W) ∧ pNat W)" yw_width)
					(w2 #"yb_bits W Y → (yb_bits W mz ∧ pNat Y) ∧ (paLT mz (pow2 W) ∧ pNat W)" yw_width)
					(n #"pNat X → pNat Y → pNat (pAdd X Y)" pAddNat)
					(r0 #"(yb_bits W mz ∧ pNat (pAdd X Y)) ∧ paLT mz (pow2 W) → ∃ z (yb_bits W z ∧ paRem (pAdd X Y) (pow2 W) z)" (!! yw_rem_some z))
					(r #"(yb_bits W mz ∧ pNat (pAdd X Y)) ∧ paLT mz (pow2 W) → ∃ z (yb_bits W z ∧ yv_add W X Y z)" r0)
					(by taut w1 w2 n r))
				'((a #"(yb_bits W z ∧ paRem (pAdd X Y) (pow2 W) z) ∧ (yb_bits W u ∧ paRem (pAdd X Y) (pow2 W) u) → z = u" yw_rem_one)
					(b #"(yb_bits W z ∧ yv_add W X Y z) ∧ (yb_bits W u ∧ yv_add W X Y u) → z = u" a) (by taut b))))
		(define F
			(is-one F 'pub "yw_shl" '((W K X class)) "yb_bits W X ∧ pNat K" (λ (z) (cat "yb_bits W " z " ∧ yv_shl W K X " z)) "(yw_shl W K X)"
				'((w1 #"yb_bits W X → (yb_bits W mz ∧ pNat X) ∧ (paLT mz (pow2 W) ∧ pNat W)" yw_width)
					(p #"pNat (pow2 K)" word_powNat)
					(n #"pNat X → pNat (pow2 K) → pNat (pMul X (pow2 K))" pMulNat)
					(r0 #"(yb_bits W mz ∧ pNat (pMul X (pow2 K))) ∧ paLT mz (pow2 W) → ∃ z (yb_bits W z ∧ paRem (pMul X (pow2 K)) (pow2 W) z)" (!! yw_rem_some z))
					(r #"(yb_bits W mz ∧ pNat (pMul X (pow2 K))) ∧ paLT mz (pow2 W) → ∃ z (yb_bits W z ∧ yv_shl W K X z)" r0)
					(by taut w1 p n r))
				'((a #"(yb_bits W z ∧ paRem (pMul X (pow2 K)) (pow2 W) z) ∧ (yb_bits W u ∧ paRem (pMul X (pow2 K)) (pow2 W) u) → z = u" yw_rem_one)
					(b #"(yb_bits W z ∧ yv_shl W K X z) ∧ (yb_bits W u ∧ yv_shl W K X u) → z = u" a) (by taut b))))
		(define F
			(is-one F 'pub "yw_trunc" '((W K X class)) "(yb_bits W X ∧ yb_bits K mz) ∧ ¬ paLT W K" (λ (z) (cat "yb_bits K " z " ∧ yv_trunc W K X " z)) "(yw_trunc W K X)"
				'((w1 #"yb_bits W X → (yb_bits W mz ∧ pNat X) ∧ (paLT mz (pow2 W) ∧ pNat W)" yw_width)
					(w2 #"yb_bits K mz → (yb_bits K mz ∧ pNat mz) ∧ (paLT mz (pow2 K) ∧ pNat K)" yw_width)
					(r0 #"(yb_bits K mz ∧ pNat X) ∧ paLT mz (pow2 K) → ∃ z (yb_bits K z ∧ paRem X (pow2 K) z)" (!! yw_rem_some z))
					(k1 #"¬ paLT W K → yb_bits K z ∧ paRem X (pow2 K) z → yb_bits K z ∧ yv_trunc W K X z" (by taut (yv_trunc W K X z)))
					(k2 #"¬ paLT W K → (∃ z (yb_bits K z ∧ paRem X (pow2 K) z)) → ∃ z (yb_bits K z ∧ yv_trunc W K X z)" (!! eximd z k1))
					(by taut w1 w2 r0 k2))
				'((a #"(yb_bits K z ∧ paRem X (pow2 K) z) ∧ (yb_bits K u ∧ paRem X (pow2 K) u) → z = u" yw_rem_one)
					(by taut a (yv_trunc W K X z) (yv_trunc W K X u)))))

		# --Differences
		(theorem F yw_sub_sets ((W class) (x y set) (bound z set)) #"yb_bits W x ∧ yb_bits W y → ∃ z (yb_bits W z ∧ yv_sub W x y z)"
			(proof
				(p #"pNat (pow2 W)" word_powNat)
				(s #"pNat (pow2 W) → word_below (pow2 W) x → word_below (pow2 W) y → ∃ z word_subAt (pow2 W) x y z" (!! word_subTotal z))
				(n1 #"pNat x → finiteNat x" yi_fin)
				(n2 #"pNat y → finiteNat y" yi_fin)
				(n3 #"finiteNat z → pNat z" indNatCv)
				(b1 #"word_below (pow2 W) x ↔ finiteNat x ∧ paLT x (pow2 W)" Lbiid)
				(b2 #"word_below (pow2 W) y ↔ finiteNat y ∧ paLT y (pow2 W)" Lbiid)
				(b3 #"word_below (pow2 W) z ↔ finiteNat z ∧ paLT z (pow2 W)" Lbiid)
				(d #"word_subAt (pow2 W) x y z → word_below (pow2 W) y ∧ word_below (pow2 W) z ∧ word_below (pow2 W) x ∧ paRem (pAdd y z) (pow2 W) x" Lid)
				(e #"pNat y ∧ pNat z → pAdd y z = pAdd z y" (Daddcom anl anr))
				(c #"pAdd y z = pAdd z y → (paRem (pAdd y z) (pow2 W) x ↔ paRem (pAdd z y) (pow2 W) x)" (by congr))
				(k1 #"yb_bits W x ∧ yb_bits W y → word_subAt (pow2 W) x y z → yb_bits W z ∧ yv_sub W x y z"
					(by taut b1 b2 b3 n3 d e c (yb_bits W x) (yb_bits W y) (yb_bits W z) (yv_sub W x y z)))
				(k2 #"yb_bits W x ∧ yb_bits W y → (∃ z word_subAt (pow2 W) x y z) → ∃ z (yb_bits W z ∧ yv_sub W x y z)" (!! eximd z k1))
				(by taut p s n1 n2 b1 b2 k2 (yb_bits W x) (yb_bits W y))))
		(define F
			(is-one F 'pub "yw_sub" '((W X Y class)) "yb_bits W X ∧ yb_bits W Y" (λ (z) (cat "yb_bits W " z " ∧ yv_sub W X Y " z)) "(yw_sub W X Y)"
				'((a #"yb_bits W x ∧ yb_bits W y → ∃ z (yb_bits W z ∧ yv_sub W x y z)" (!! yw_sub_sets z))
					(c1 #"x = X → (yb_bits W x ↔ yb_bits W X)" (by congr))
					(c2 #"y = Y → (yb_bits W y ↔ yb_bits W Y)" (by congr))
					(c3 #"x = X ∧ y = Y → ((∃ z (yb_bits W z ∧ yv_sub W x y z)) ↔ (∃ z (yb_bits W z ∧ yv_sub W X Y z)))" (by congr))
					(k1 #"((yb_bits W X ∧ yb_bits W Y) ∧ (finiteNat x ∧ x = X)) ∧ (finiteNat y ∧ y = Y) → ∃ z (yb_bits W z ∧ yv_sub W X Y z)" (by taut a c1 c2 c3))
					(n1 #"(yb_bits W X ∧ yb_bits W Y) ∧ (finiteNat x ∧ x = X) → pNat Y" (by taut (yb_bits W Y)))
					(k2 #"(yb_bits W X ∧ yb_bits W Y) ∧ (finiteNat x ∧ x = X) → ∃ z (yb_bits W z ∧ yv_sub W X Y z)" (!! opsUseNat y n1 k1))
					(n2 #"yb_bits W X ∧ yb_bits W Y → pNat X" (by taut (yb_bits W X)))
					(!! opsUseNat x n2 k2))
				'((p #"pNat (pow2 W)" word_powNat)
					(w #"yb_bits W z → (yb_bits W mz ∧ pNat z) ∧ (paLT mz (pow2 W) ∧ pNat W)" yw_width)
					(q #"paRem (pAdd z Y) (pow2 W) X → paLT X (pow2 W)" anl)
					(n #"((pNat X ∧ pNat Y) ∧ (pNat z ∧ pNat u)) ∧ ((paLT z (pow2 W) ∧ paLT u (pow2 W)) ∧ (paRem (pAdd z Y) (pow2 W) X ∧ paRem (pAdd u Y) (pow2 W) X)) → z = u"
						(word_subUniqueD (La1i word_powNat) (Lsyl anl anll) (Lsyl anl anlr) (Lsyl anr anlr) (Lsyl anr anll) (Lsyl anl anrl) (Lsyl anr anrl) (Lsyl anl anrr) (Lsyl anr anrr)))
					(by taut p w q n (yb_bits W X) (yb_bits W Y) (yb_bits W z) (yb_bits W u) (yv_sub W X Y z) (yv_sub W X Y u)))))
		(theorem F yw_rem_here ((T M class)) #"((pNat M ∧ pNat T) ∧ paLT T M) → paRem T M T" (proof (a #"pNat M → pNat T → paLT T M → paRem T M T" word_remSmall) (by taut a)))
		(theorem F pub yw_sub_known ((W X Y Z class)) #"(yb_bits W X ∧ yb_bits W Y) ∧ (yb_bits W Z ∧ pAdd Z Y = X) → yw_sub W X Y = Z"
			(proof
				(p #"pNat (pow2 W)" word_powNat)
				(a #"yb_bits W X ∧ yb_bits W Y → yb_bits W (yw_sub W X Y) ∧ yv_sub W X Y (yw_sub W X Y)" yw_sub_is)
				(r #"((pNat (pow2 W) ∧ pNat X) ∧ paLT X (pow2 W)) → paRem X (pow2 W) X" yw_rem_here)
				(c #"pAdd Z Y = X → (paRem (pAdd Z Y) (pow2 W) X ↔ paRem X (pow2 W) X)" (by congr))
				(n #"((pNat X ∧ pNat Y) ∧ (pNat (yw_sub W X Y) ∧ pNat Z)) ∧ ((paLT (yw_sub W X Y) (pow2 W) ∧ paLT Z (pow2 W)) ∧ (paRem (pAdd (yw_sub W X Y) Y) (pow2 W) X ∧ paRem (pAdd Z Y) (pow2 W) X)) → yw_sub W X Y = Z"
					(word_subUniqueD (La1i word_powNat) (Lsyl anl anll) (Lsyl anl anlr) (Lsyl anr anlr) (Lsyl anr anll) (Lsyl anl anrl) (Lsyl anr anrl) (Lsyl anl anrr) (Lsyl anr anrr)))
				(by taut p a r c n (yb_bits W X) (yb_bits W Y) (yb_bits W Z) (yb_bits W (yw_sub W X Y)) (yv_sub W X Y (yw_sub W X Y)))))

		# --Quotients
		(theorem F yw_quo_less ((X Q R N M class)) #"(((pNat Q ∧ pNat R) ∧ (pNat N ∧ pNat M)) ∧ (pAdd M R = X ∧ paLT X N)) ∧ ¬ paLT M Q → paLT Q N" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F yw_mul_more ((Q M class)) #"(pNat Q ∧ pNat M) ∧ paLT mz M → ¬ paLT (pMul Q M) Q"
			(proof
				(a #"((pNat M ∧ pNat u1) ∧ pNat Q) ∧ ¬ paLT M u1 → ¬ paLT (pMul M Q) (pMul u1 Q)" ya_times)
				(o #"pNat u1" yw_one)
				(l #"pNat M ∧ paLT mz M → ¬ paLT M u1" (by lia :cert ((0 1))))
				(e1 #"pNat Q → pMul u1 Q = Q" (by lia))
				(e2 #"pNat Q ∧ pNat M → pMul M Q = pMul Q M" (Dmulcom anr anl))
				(c1 #"pMul M Q = pMul Q M → (paLT (pMul M Q) (pMul u1 Q) ↔ paLT (pMul Q M) (pMul u1 Q))" (by congr))
				(c2 #"pMul u1 Q = Q → (paLT (pMul Q M) (pMul u1 Q) ↔ paLT (pMul Q M) Q)" (by congr))
				(by taut a o l e1 e2 c1 c2)))
		(define F
			(is-one F 'pub "yw_lshr" '((W K X class)) "yb_bits W X ∧ (pNat K ∧ paLT mz (pow2 K))" (λ (z) (cat "yb_bits W " z " ∧ yv_lshr W K X " z)) "(yw_lshr W K X)"
				'((p #"pNat (pow2 K)" word_powNat)
					(p2 #"pNat (pow2 W)" word_powNat)
					(t #"pNat (pow2 K) → paLT mz (pow2 K) → pNat X → ∃ r (finiteNat r ∧ paRem X (pow2 K) r)" (!! word_remTotal r))
					(u #"paRem X (pow2 K) r → paLT r (pow2 K) ∧ ∃ z (finiteNat z ∧ pAdd (pMul z (pow2 K)) r = X)" Lid)
					(nz #"finiteNat z → pNat z" indNatCv)
					(nr #"finiteNat r → pNat r" indNatCv)
					(nm #"pNat z → pNat (pow2 K) → pNat (pMul z (pow2 K))" pMulNat)
					(l #"(((pNat z ∧ pNat r) ∧ (pNat (pow2 W) ∧ pNat (pMul z (pow2 K)))) ∧ (pAdd (pMul z (pow2 K)) r = X ∧ paLT X (pow2 W))) ∧ ¬ paLT (pMul z (pow2 K)) z → paLT z (pow2 W)" yw_quo_less)
					(m #"(pNat z ∧ pNat (pow2 K)) ∧ paLT mz (pow2 K) → ¬ paLT (pMul z (pow2 K)) z" yw_mul_more)
					(d0 #"finiteNat r ∧ paLT r (pow2 K) ∧ pAdd (pMul z (pow2 K)) r = X → finiteNat r ∧ paLT r (pow2 K) ∧ pAdd (pMul z (pow2 K)) r = X" Lid)
					(d1 #"finiteNat r ∧ paLT r (pow2 K) ∧ pAdd (pMul z (pow2 K)) r = X → ∃ s (finiteNat s ∧ paLT s (pow2 K) ∧ pAdd (pMul z (pow2 K)) s = X)" (by exi d0 r))
					(d2 #"finiteNat r ∧ paLT r (pow2 K) ∧ pAdd (pMul z (pow2 K)) r = X → yv_lshr W K X z" d1)
					(k1 #"(yb_bits W X ∧ (pNat K ∧ paLT mz (pow2 K))) ∧ (finiteNat r ∧ paLT r (pow2 K)) → finiteNat z ∧ pAdd (pMul z (pow2 K)) r = X → yb_bits W z ∧ yv_lshr W K X z"
						(by taut p p2 nz nr nm l m d2 (yb_bits W X) (yb_bits W z)))
					(k2 #"(yb_bits W X ∧ (pNat K ∧ paLT mz (pow2 K))) ∧ (finiteNat r ∧ paLT r (pow2 K)) → (∃ z (finiteNat z ∧ pAdd (pMul z (pow2 K)) r = X)) → ∃ z (yb_bits W z ∧ yv_lshr W K X z)" (!! eximd z k1))
					(k3 #"yb_bits W X ∧ (pNat K ∧ paLT mz (pow2 K)) → finiteNat r ∧ paRem X (pow2 K) r → ∃ z (yb_bits W z ∧ yv_lshr W K X z)" (by taut u k2))
					(k4 #"yb_bits W X ∧ (pNat K ∧ paLT mz (pow2 K)) → (∃ r (finiteNat r ∧ paRem X (pow2 K) r)) → ∃ z (yb_bits W z ∧ yv_lshr W K X z)" (!! opsElim r k3))
					(by taut p t k4 (yb_bits W X)))
				'((p #"pNat (pow2 K)" word_powNat)
					(n #"(pNat (pow2 K) ∧ (pNat z ∧ pNat u)) ∧ (word_div X (pow2 K) z ∧ word_div X (pow2 K) u) → z = u" (!! word_quoUniqueD r s anll (Lsyl anl anlr) (Lsyl anr anlr) anrl anrr))
					(b #"(pNat (pow2 K) ∧ (pNat z ∧ pNat u)) ∧ (yv_lshr W K X z ∧ yv_lshr W K X u) → z = u" n)
					(by taut p b (yb_bits W z) (yb_bits W u)))))

		# --Bits
		(define (bit-is F op rel)
			(define (rel-at z) (cat "yb_bits u1 " z " ∧ yv_" op " W X Y " z))
			(define F1 (is-one F 'local (cat "yw_" op "_bit") '((W X Y class)) "T." rel-at (cat "(yw_" op " W X Y)")
				(list
					'(b1 #"yb_bits u1 u1" yw_bit1)
					'(b0 #"yb_bits u1 mz" yw_bit0)
					'(e1 #"u1 = u1" mEqId)
					'(e0 #"mz = mz" mEqId)
					(list 'd1 (cat rel " → " (rel-at "u1")) `(by taut b1 e1 (,(name "yv_" op) W X Y u1)))
					(list 'd0 (cat "¬ " rel " → " (rel-at "mz")) `(by taut b0 e0 (,(name "yv_" op) W X Y mz)))
					(list 'x1 (cat rel " → ∃ z (" (rel-at "z") ")") `(Lsyl (,(name "yw_" op "_with") ,(bkM-nat 1)) d1))
					(list 'x0 (cat "¬ " rel " → ∃ z (" (rel-at "z") ")") `(Lsyl (,(name "yw_" op "_with") pZeroNat) d0))
					'(by taut x1 x0))
				(list
					'(n1 #"z = u1 ∧ u = u1 → z = u" (mEqTrd anl (opsSym anr)))
					'(n2 #"z = mz ∧ u = mz → z = u" (mEqTrd anl (opsSym anr)))
					`(by taut n1 n2 (,(name "yv_" op) W X Y z) (,(name "yv_" op) W X Y u)))))
			(define term (cat "(yw_" op " W X Y)"))
			(stated F1 'pub (name "yw_" op "_is") '((W X Y class)) (rel-at term)
				(list (list 'a (cat "T. → " (rel-at term)) (name "yw_" op "_bit_is")) '(by taut a))))
		(theorem F yw_bit1 () #"yb_bits u1 u1" (word-bits 1 1))
		(theorem F yw_bit0 () #"yb_bits u1 mz" (word-bits 1 0))
		(theorem F yw_with ((A class) (Q wff) (bound a set) (n #"pNat A") (h #"a = A → Q")) #"Q" (proof (s #"is_set A" (ax_mp n yn_number)) (ax_mp s (!! yi_val0 a h))))
		(define F
			(fold
				(λ (F op)
					(define (rel-at z) (cat "yb_bits u1 " z " ∧ yv_" op " W X Y " z))
					(stated F 'local (name "yw_" op "_with") '((W X Y A class) (bound z set) (n #"pNat A")) (cat (rel-at "A") " → ∃ z (" (rel-at "z") ")")
						(list
							(list 'c (cat "a = A → ((" (rel-at "a") ") ↔ (" (rel-at "A") "))") '(by congr))
							(list 'i0 (cat (rel-at "a") " → " (rel-at "a")) 'Lid)
							(list 'i1 (cat (rel-at "a") " → ∃ z (" (rel-at "z") ")") '(by exi i0 a))
							(list 'k (cat "a = A → " (rel-at "A") " → ∃ z (" (rel-at "z") ")") '(by taut c i1))
							'(!! yw_with a n k))))
				F '("eq" "ltu")))
		(define F (bit-is F "eq" "X = Y"))
		(define F (bit-is F "ltu" "paLT X Y"))

		# --The words of blocks
		(theorem F yw_links_at ((P L class) (b s set) (bound w set)) #"yw_links P L → pr b s ∈ P → ∃ w (yb_bits u40 w ∧ pr b w ∈ L)"
			(proof
				(d #"yw_links P L → (yi_env P ∧ yi_env L) ∧ ∀ b1 ∀ k (pr b1 k ∈ P → ∃ w (yb_bits u40 w ∧ pr b1 w ∈ L))" Lid)
				(e #"yw_links P L → ∀ b1 ∀ k (pr b1 k ∈ P → ∃ w (yb_bits u40 w ∧ pr b1 w ∈ L))" (by taut d))
				(by inst e b s)))
		(define F
			(is-one F 'local "yw_word_at" '((P L class) (b s set)) "yw_links P L ∧ pr b s ∈ P" (λ (z) (cat "yb_bits u40 " z " ∧ pr b " z " ∈ L")) "(yw_word L b)"
				'((a #"yw_links P L → pr b s ∈ P → ∃ z (yb_bits u40 z ∧ pr b z ∈ L)" (!! yw_links_at z)) (by taut a))
				'((d #"yw_links P L → (yi_env P ∧ yi_env L) ∧ ∀ b1 ∀ k (pr b1 k ∈ P → ∃ w (yb_bits u40 w ∧ pr b1 w ∈ L))" Lid)
					(o #"yi_env L → pr b z ∈ L ∧ pr b u ∈ L → z = u" yi_env_at)
					(by taut d o))))
		(theorem F pub yw_word_is ((P L B S class) (hb #"is_set B") (hs #"is_set S")) #"yw_links P L ∧ pr B S ∈ P → yb_bits u40 (yw_word L B) ∧ pr B (yw_word L B) ∈ L"
			(proof
				(a #"yw_links P L ∧ pr b s ∈ P → yb_bits u40 (yw_word L b) ∧ pr b (yw_word L b) ∈ L" yw_word_at_is)
				(c1 #"b = B ∧ s = S → (pr b s ∈ P ↔ pr B S ∈ P)" (by congr))
				(c2 #"b = B → (yb_bits u40 (yw_word L b) ∧ pr b (yw_word L b) ∈ L ↔ yb_bits u40 (yw_word L B) ∧ pr B (yw_word L B) ∈ L)" (by congr))
				(k1 #"s = S → b = B → yw_links P L ∧ pr B S ∈ P → yb_bits u40 (yw_word L B) ∧ pr B (yw_word L B) ∈ L" (by taut a c1 c2))
				(k2 #"b = B → yw_links P L ∧ pr B S ∈ P → yb_bits u40 (yw_word L B) ∧ pr B (yw_word L B) ∈ L" (ax_mp hs (!! yi_val0 s k1)))
				(ax_mp hb (!! yi_val0 b k2))))))
