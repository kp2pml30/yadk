(define-library (model yair raw locations)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw order) F) model/yair/raw/order:)
		(prefix (only (model yair raw backing) F) model/yair/raw/backing:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/locations"))
		(import-unit F model/yair/raw/order:F)
		(import-unit F model/yair/raw/backing:F)
		(theorem F yq_octet_inj ((a b set)) #"ym_octet a = ym_octet b → a = b"
			(proof
				(i #"pair mz a = pair mz b → mz = mz ∧ a = b" (pair_inj ym_no_set set_is_set ym_no_set set_is_set))
				(j #"ym_octet a = ym_octet b → mz = mz ∧ a = b" i)
				(by taut j)))
		(theorem F yq_word_inj ((p k q n set)) #"ym_word p k = ym_word q n → p = q ∧ k = n"
			(proof
				(i #"pair (ms mz) (pair p k) = pair (ms mz) (pair q n) → ms mz = ms mz ∧ pair p k = pair q n" (pair_inj ym_yes_set ym_pair_set ym_yes_set ym_pair_set))
				(j #"ym_word p k = ym_word q n → ms mz = ms mz ∧ pair p k = pair q n" i)
				(k1 #"pair p k = pair q n → p = q ∧ k = n" pair_inj_set)
				(by taut j k1)))
		(theorem F yq_tags ((A B C D class) (a #"pNat A") (c #"pNat C") (n #"¬ A = C")) #"¬ pair A B = pair C D"
			(proof
				(f #"pr A B = pr C D → A = C" (xFst (xSetN a) (xSetN c)))
				(g #"pair A B = pair C D → A = C" f)
				(by taut g n)))
		(theorem F yq_octet_no_word ((A P K class)) #"¬ ym_octet A = ym_word P K"
			(proof
				(n #"¬ mz = ms mz" (by lia))
				(k #"¬ pair mz A = pair (ms mz) (pair P K)" (yq_tags pZeroNat (pSuccNat pZeroNat) n)) k))
		(theorem F yq_octet_no_space ((A class)) #"¬ ym_octet A = ym_space"
			(proof
				(n #"¬ mz = ms (ms mz)" (by lia))
				(k #"¬ pair mz A = pair (ms (ms mz)) mz" (yq_tags pZeroNat (pSuccNat (pSuccNat pZeroNat)) n)) k))
		(theorem F yq_octet_no_io ((A class)) #"¬ ym_octet A = ym_io"
			(proof
				(n #"¬ mz = ms (ms (ms mz))" (by lia))
				(k #"¬ pair mz A = pair (ms (ms (ms mz))) mz" (yq_tags pZeroNat (pSuccNat (pSuccNat (pSuccNat pZeroNat))) n)) k))
		(theorem F yq_word_no_space ((P K class)) #"¬ ym_word P K = ym_space"
			(proof
				(n #"¬ ms mz = ms (ms mz)" (by lia))
				(k #"¬ pair (ms mz) (pair P K) = pair (ms (ms mz)) mz" (yq_tags (pSuccNat pZeroNat) (pSuccNat (pSuccNat pZeroNat)) n)) k))
		(theorem F yq_word_no_io ((P K class)) #"¬ ym_word P K = ym_io"
			(proof
				(n #"¬ ms mz = ms (ms (ms mz))" (by lia))
				(k #"¬ pair (ms mz) (pair P K) = pair (ms (ms (ms mz))) mz" (yq_tags (pSuccNat pZeroNat) (pSuccNat (pSuccNat (pSuccNat pZeroNat))) n)) k))
		(theorem F yq_space_no_io () #"¬ ym_space = ym_io"
			(proof
				(n #"¬ ms (ms mz) = ms (ms (ms mz))" (by lia))
				(k #"¬ pair (ms (ms mz)) mz = pair (ms (ms (ms mz))) mz" (yq_tags (pSuccNat (pSuccNat pZeroNat)) (pSuccNat (pSuccNat (pSuccNat pZeroNat))) n)) k))
		# What a location touches depends only on its address and size
		(def F local yq_hits ((L class) (i set) (dummy p k set)) wff #"L = ym_octet i ∨ ∃ p ∃ k (L = ym_word p k ∧ i ∈ ym_window p k)")
		(theorem F yq_hits_eq ((L M class) (i set)) #"L = M → (yq_hits L i ↔ yq_hits M i)" (proof (by congr)))
		(theorem F yq_touch_loc ((G class) (i w r set)) #"ex_loc G w = ex_loc G r → (ym_touches G i w ↔ ym_touches G i r)"
			(proof (h #"ex_loc G w = ex_loc G r → (yq_hits (ex_loc G w) i ↔ yq_hits (ex_loc G r) i)" yq_hits_eq) h))
		(theorem F yq_touch_at ((G L class) (i w set)) #"ex_loc G w = L → (ym_touches G i w ↔ yq_hits L i)"
			(proof (h #"ex_loc G w = L → (yq_hits (ex_loc G w) i ↔ yq_hits L i)" yq_hits_eq) h))
		(theorem F yq_no_hits ((L class) (i set) (bound p k set) (o #"¬ ym_octet i = L") (w #"¬ ym_word p k = L")) #"¬ yq_hits L i"
			(proof
				(a #"L = ym_octet i → ym_octet i = L" Teqcom)
				(b #"L = ym_word p k → ym_word p k = L" Teqcom)
				(c #"L = ym_word p k ∧ i ∈ ym_window p k → ¬ T." (by taut b w))
				(d #"∃ p ∃ k (L = ym_word p k ∧ i ∈ ym_window p k) → ¬ T." (!! eex p (!! eex k c)))
				(h #"yq_hits L i → L = ym_octet i ∨ ∃ p ∃ k (L = ym_word p k ∧ i ∈ ym_window p k)" Lid)
				(by taut a o d h)))
		(theorem F yq_touch_space ((G class) (i w set)) #"ex_loc G w = ym_space → ¬ ym_touches G i w"
			(proof
				(h #"ex_loc G w = ym_space → (ym_touches G i w ↔ yq_hits ym_space i)" yq_touch_at)
				(n #"¬ yq_hits ym_space i" (!! yq_no_hits p k yq_octet_no_space yq_word_no_space))
				(by taut h n)))
		(theorem F yq_touch_io ((G class) (i w set)) #"ex_loc G w = ym_io → ¬ ym_touches G i w"
			(proof
				(h #"ex_loc G w = ym_io → (ym_touches G i w ↔ yq_hits ym_io i)" yq_touch_at)
				(n #"¬ yq_hits ym_io i" (!! yq_no_hits p k yq_octet_no_io yq_word_no_io))
				(by taut h n)))
		(theorem F yq_touch_octet ((G class) (i w a set)) #"ex_loc G w = ym_octet a → (ym_touches G i w ↔ i = a)"
			(proof
				(t #"ex_loc G w = ym_octet a → (ym_touches G i w ↔ yq_hits (ym_octet a) i)" yq_touch_at)
				(h #"yq_hits (ym_octet a) i ↔ ym_octet a = ym_octet i ∨ ∃ p ∃ k (ym_octet a = ym_word p k ∧ i ∈ ym_window p k)" Lbiid)
				(n #"¬ ym_octet a = ym_word p k" yq_octet_no_word)
				(f #"ym_octet a = ym_word p k ∧ i ∈ ym_window p k → ¬ T." (by taut n))
				(g #"∃ p ∃ k (ym_octet a = ym_word p k ∧ i ∈ ym_window p k) → ¬ T." (!! eex p (!! eex k f)))
				(j #"ym_octet a = ym_octet i → a = i" yq_octet_inj)
				(c #"a = i → ym_octet a = ym_octet i" (by congr))
				(s #"a = i → i = a" Teqcom)
				(r #"i = a → a = i" Teqcom)
				(by taut t h g j c s r)))
		(theorem F yq_touch_word ((G class) (i w q n set)) #"ex_loc G w = ym_word q n → (ym_touches G i w ↔ i ∈ ym_window q n)"
			(proof
				(t #"ex_loc G w = ym_word q n → (ym_touches G i w ↔ yq_hits (ym_word q n) i)" yq_touch_at)
				(h #"yq_hits (ym_word q n) i ↔ ym_word q n = ym_octet i ∨ ∃ p ∃ k (ym_word q n = ym_word p k ∧ i ∈ ym_window p k)" Lbiid)
				(n1 #"¬ ym_octet i = ym_word q n" yq_octet_no_word)
				(s #"ym_word q n = ym_octet i → ym_octet i = ym_word q n" Teqcom)
				(j #"ym_word q n = ym_word p k → q = p ∧ n = k" yq_word_inj)
				(c #"q = p ∧ n = k → (i ∈ ym_window q n ↔ i ∈ ym_window p k)" (by congr))
				(f #"ym_word q n = ym_word p k ∧ i ∈ ym_window p k → i ∈ ym_window q n" (by taut j c))
				(g #"∃ p ∃ k (ym_word q n = ym_word p k ∧ i ∈ ym_window p k) → i ∈ ym_window q n" (!! eex p (!! eex k f)))
				(e #"ym_word q n = ym_word q n" mEqId)
				(a #"i ∈ ym_window q n → ym_word q n = ym_word q n ∧ i ∈ ym_window q n" (by taut e))
				(b #"i ∈ ym_window q n → ∃ p ∃ k (ym_word q n = ym_word p k ∧ i ∈ ym_window p k)" (by exi a q n))
				(by taut t h n1 s g b)))
		# The four possibilities for the location and value of an init write
		(def F local yq_first ((M L class) (v set) (dummy a k set)) wff
			#"∃ a (L = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (L = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ yq_agrees M a k v) ∨ (L = ym_space ∧ v = ym_domain M) ∨ (L = ym_io ∧ v = mz)")
		(theorem F yq_init_case ((G M class) (w set) (bound v a k set) (H wff)
				(o #"ex_val G w = v ∧ (ex_loc G w = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) → H")
				(r #"ex_val G w = v ∧ (ex_loc G w = ym_word a k ∧ yq_agrees M a k v) → H")
				(s #"ex_val G w = v ∧ (ex_loc G w = ym_space ∧ v = ym_domain M) → H")
				(t #"ex_val G w = v ∧ (ex_loc G w = ym_io ∧ v = mz) → H")) #"ym_init G M → w ∈ ex_init G → H"
			(proof
				(h #"ym_init G M → ∀ z (z ∈ ex_init G → ∃ v (ex_val G z = v ∧ yq_first M (ex_loc G z) v))" Lid)
				(j #"ym_init G M → w ∈ ex_init G → ∃ v (ex_val G w = v ∧ yq_first M (ex_loc G w) v)" (by inst h w))
				(o1 #"ex_val G w = v → ∃ a (ex_loc G w = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) → H" (!! opsElim a (exp o)))
				(r0 #"ex_val G w = v ∧ (ex_loc G w = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ yq_agrees M a k v) → H" (by taut r))
				(r1 #"ex_val G w = v → ∃ a ∃ k (ex_loc G w = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ yq_agrees M a k v) → H" (!! opsElim a (!! opsElim k (exp r0))))
				(f #"yq_first M (ex_loc G w) v → ∃ a (ex_loc G w = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (ex_loc G w = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ yq_agrees M a k v) ∨ (ex_loc G w = ym_space ∧ v = ym_domain M) ∨ (ex_loc G w = ym_io ∧ v = mz)" Lid)
				(g #"ex_val G w = v ∧ yq_first M (ex_loc G w) v → H" (by taut f o1 r1 s t))
				(e #"∃ v (ex_val G w = v ∧ yq_first M (ex_loc G w) v) → H" (!! eex v g))
				(by taut j e)))
		(theorem F yq_init_apart ((A B L class) (Q R H wff) (n #"¬ A = B")) #"Q ∧ (L = A ∧ R) → L = B → H"
			(proof (t #"L = A → L = B → A = B" Teqtr3) (by taut n t)))
		(theorem F yq_init_other ((A B L class) (Q R H wff) (n #"¬ B = A")) #"Q ∧ (L = A ∧ R) → L = B → H"
			(proof (t #"L = B → L = A → B = A" Teqtr3) (by taut n t)))
		(theorem F yq_init_value ((L V A B class) (v set)) #"V = v ∧ (L = A ∧ v = B) → L = A → V = B"
			(proof (t #"V = v → v = B → V = B" Teqtr) (by taut t)))
		(theorem F yq_init_space ((G M class) (w set)) #"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_space → ex_val G w = ym_domain M"
			'(!! yq_init_case v a k (yq_init_apart yq_octet_no_space) (yq_init_apart yq_word_no_space) yq_init_value (yq_init_other yq_space_no_io)))
		(theorem F yq_init_io ((G M class) (w set)) #"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_io → ex_val G w = mz"
			'(!! yq_init_case v a k (yq_init_apart yq_octet_no_io) (yq_init_apart yq_word_no_io) (yq_init_apart yq_space_no_io) yq_init_value))
		(theorem F yq_first_octet ((V M L class) (a v i x set))
			#"V = v ∧ (L = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) → L = ym_octet i → value_defined M i → V = x → bytes_at M i x"
			(proof
				(t #"L = ym_octet a → L = ym_octet i → ym_octet a = ym_octet i" Teqtr3)
				(j #"ym_octet a = ym_octet i → a = i" yq_octet_inj)
				(e #"V = v → V = x → v = x" Teqtr3)
				(d #"a = i → (value_defined M a ↔ value_defined M i)" (by congr))
				(c #"a = i ∧ v = x → (bytes_at M a v ↔ bytes_at M i x)" (by subst))
				(by taut t j e d c)))
		(theorem F yq_init_octet ((G M class) (w i x set))
			#"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_octet i → value_defined M i → ex_val G w = x → bytes_at M i x"
			'(!! yq_init_case v a k yq_first_octet (yq_init_other yq_octet_no_word) (yq_init_other yq_octet_no_space) (yq_init_other yq_octet_no_io)))
		(theorem F yq_first_word ((V M L class) (a k v p n x set))
			#"V = v ∧ (L = ym_word a k ∧ yq_agrees M a k v) → L = ym_word p n → V = x → yq_agrees M p n x"
			(proof
				(t #"L = ym_word a k → L = ym_word p n → ym_word a k = ym_word p n" Teqtr3)
				(j #"ym_word a k = ym_word p n → a = p ∧ k = n" yq_word_inj)
				(e #"V = v → V = x → v = x" Teqtr3)
				(c #"a = p ∧ k = n ∧ v = x → (yq_agrees M a k v ↔ yq_agrees M p n x)" (by subst))
				(by taut t j e c)))
		(theorem F yq_init_agrees ((G M class) (w p n x set))
			#"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_word p n → ex_val G w = x → yq_agrees M p n x"
			'(!! yq_init_case v a k (yq_init_apart yq_octet_no_word) yq_first_word (yq_init_other yq_word_no_space) (yq_init_other yq_word_no_io)))
		(theorem F yq_init_word ((G M class) (w p k x i a b set))
			#"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_word p k → ex_val G w = x → word_below k i ∧ pAdd p i = a ∧ bytes_at M a b → word_octet x i b"
			(proof
				(h #"ym_init G M → w ∈ ex_init G → ex_loc G w = ym_word p k → ex_val G w = x → yq_agrees M p k x" yq_init_agrees)
				(j #"yq_agrees M p k x → word_below k i ∧ pair (pAdd p i) b ∈ M → word_octet x i b" yq_agrees_at)
				(c #"pAdd p i = a → (pair (pAdd p i) b ∈ M ↔ pair a b ∈ M)" (by congr))
				(m #"bytes_at M a b ↔ pair a b ∈ M" yq_pair_at)
				(by taut h j c m)))
		# Only the bases and sizes of words have to be numbers
		(def F local yq_regular ((L class) (dummy a p k set)) wff #"∃ a L = ym_octet a ∨ ∃ p ∃ k (L = ym_word p k ∧ (pNat p ∧ pNat k))")
		(theorem F yq_regular_octet ((G class) (w a set)) #"ex_loc G w = ym_octet a → yq_regular (ex_loc G w)"
			(proof
				(i #"ex_loc G w = ym_octet a → ex_loc G w = ym_octet a" Lid)
				(e #"ex_loc G w = ym_octet a → ∃ b ex_loc G w = ym_octet b" (by exi i a))
				(r #"∃ b ex_loc G w = ym_octet b ∨ ∃ p ∃ k (ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k)) → yq_regular (ex_loc G w)" Lid)
				(by taut e r)))
		(theorem F yq_regular_word ((G class) (w p k set)) #"ex_loc G w = ym_word p k → pNat p ∧ pNat k → yq_regular (ex_loc G w)"
			(proof
				(i #"ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k) → ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k)" Lid)
				(e #"ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k) → ∃ q ∃ n (ex_loc G w = ym_word q n ∧ (pNat q ∧ pNat n))" (by exi i p k))
				(r #"∃ b ex_loc G w = ym_octet b ∨ ∃ q ∃ n (ex_loc G w = ym_word q n ∧ (pNat q ∧ pNat n)) → yq_regular (ex_loc G w)" Lid)
				(by taut e r)))
		(theorem F yq_regular_set ((L class)) #"yq_regular L → is_set L"
			(proof
				(o #"is_set (ym_octet a)" ym_octet_set)
				(w #"is_set (ym_word p k)" ym_word_set)
				(c #"L = ym_octet a → (is_set L ↔ is_set (ym_octet a))" (by congr))
				(d #"L = ym_word p k → (is_set L ↔ is_set (ym_word p k))" (by congr))
				(f #"L = ym_octet a → is_set L" (by taut o c))
				(g #"L = ym_word p k ∧ (pNat p ∧ pNat k) → is_set L" (by taut w d))
				(a1 #"∃ a L = ym_octet a → is_set L" (!! eex a f))
				(b1 #"∃ p ∃ k (L = ym_word p k ∧ (pNat p ∧ pNat k)) → is_set L" (!! eex p (!! eex k g)))
				(h #"yq_regular L → ∃ a L = ym_octet a ∨ ∃ p ∃ k (L = ym_word p k ∧ (pNat p ∧ pNat k))" Lid)
				(by taut h a1 b1)))
		(theorem F yq_window_bounds ((p k i set)) #"pNat p ∧ pNat k → i ∈ ym_window p k → pNat i ∧ (¬ paLT i p ∧ paLT i (pAdd p k))"
			(proof
				(w #"i ∈ ym_window p k ↔ seq_win p k i" yq_window_at)
				(s #"seq_win p k i → ∃ j (word_below k j ∧ pAdd p j = i)" Lid)
				(n #"word_below k j → pNat j" (word_belowNat Lid))
				(l #"word_below k j → paLT j k" anr)
				(a #"pNat p ∧ pNat j → pNat (pAdd p j)" (sylc pAddNat anl anr))
				(b #"pNat p ∧ pNat j → ¬ paLT (pAdd p j) p" (by lia))
				(c #"pNat p ∧ pNat j ∧ pNat k → paLT j k → paLT (pAdd p j) (pAdd p k)" (by lia :cert ((0 1))))
				(d #"pAdd p j = i → (pNat (pAdd p j) ∧ (¬ paLT (pAdd p j) p ∧ paLT (pAdd p j) (pAdd p k)) ↔ pNat i ∧ (¬ paLT i p ∧ paLT i (pAdd p k)))" (by congr))
				(f #"pNat p ∧ pNat k → word_below k j ∧ pAdd p j = i → pNat i ∧ (¬ paLT i p ∧ paLT i (pAdd p k))" (by taut n l a b c d))
				(g #"pNat p ∧ pNat k → ∃ j (word_below k j ∧ pAdd p j = i) → pNat i ∧ (¬ paLT i p ∧ paLT i (pAdd p k))" (!! opsElim j f))
				(by taut w s g)))
		(def F local yq_covers ((L class) (i p k set)) wff
			#"L = ym_word p k ∧ ((pNat p ∧ pNat k) ∧ (pNat i ∧ (¬ paLT i p ∧ paLT i (pAdd p k))))")
		(theorem F yq_touch_cases ((G class) (i w set) (bound q n set))
			#"yq_regular (ex_loc G w) ∧ ym_touches G i w → ex_loc G w = ym_octet i ∨ ∃ q ∃ n yq_covers (ex_loc G w) i q n"
			(proof
				(h #"yq_regular (ex_loc G w) → ∃ a ex_loc G w = ym_octet a ∨ ∃ p ∃ k (ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k))" Lid)
				(t #"ex_loc G w = ym_octet a → (ym_touches G i w ↔ i = a)" yq_touch_octet)
				(e #"i = a → (ex_loc G w = ym_octet i ↔ ex_loc G w = ym_octet a)" (by congr))
				(o #"ex_loc G w = ym_octet a → ym_touches G i w → ex_loc G w = ym_octet i" (by taut t e))
				(o1 #"∃ a ex_loc G w = ym_octet a → ym_touches G i w → ex_loc G w = ym_octet i" (!! eex a o))
				(r #"ex_loc G w = ym_word p k → (ym_touches G i w ↔ i ∈ ym_window p k)" yq_touch_word)
				(b #"pNat p ∧ pNat k → i ∈ ym_window p k → pNat i ∧ (¬ paLT i p ∧ paLT i (pAdd p k))" yq_window_bounds)
				(g #"ym_touches G i w → ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k) → yq_covers (ex_loc G w) i p k" (by taut r b (yq_covers (ex_loc G w) i p k)))
				(r1 #"yq_covers (ex_loc G w) i p k → yq_covers (ex_loc G w) i p k" Lid)
				(j #"yq_covers (ex_loc G w) i p k → ∃ q ∃ n yq_covers (ex_loc G w) i q n" (by exi r1 p k))
				(m #"ym_touches G i w → ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k) → ∃ q ∃ n yq_covers (ex_loc G w) i q n" (by taut g j))
				(u #"ym_touches G i w → ∃ p ∃ k (ex_loc G w = ym_word p k ∧ (pNat p ∧ pNat k)) → ∃ q ∃ n yq_covers (ex_loc G w) i q n" (!! opsElim p (!! opsElim k m)))
				(by taut h o1 u)))
		(theorem F yq_mixed_overlap ((L M class) (i p k set))
			#"(L = ym_octet i ∧ yq_covers M i p k) ∨ (yq_covers L i p k ∧ M = ym_octet i) → ym_overlap L M"
			(proof
				(h #"(L = ym_octet i ∧ yq_covers M i p k) ∨ (yq_covers L i p k ∧ M = ym_octet i) → ((L = ym_octet i ∧ M = ym_word p k) ∨ (L = ym_word p k ∧ M = ym_octet i)) ∧ (¬ paLT i p ∧ paLT i (pAdd p k))" (by taut (yq_covers M i p k) (yq_covers L i p k)))
				(e #"(L = ym_octet i ∧ yq_covers M i p k) ∨ (yq_covers L i p k ∧ M = ym_octet i) → ∃ a ∃ j ∃ b (((L = ym_octet b ∧ M = ym_word a j) ∨ (L = ym_word a j ∧ M = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a j)))" (by exi h p k i))
				(d #"∃ a ∃ j ∃ b (((L = ym_octet b ∧ M = ym_word a j) ∨ (L = ym_word a j ∧ M = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a j))) ∨ ∃ a ∃ j ∃ b ∃ n ((L = ym_word a j ∧ M = ym_word b n) ∧ (¬ L = M ∧ (paLT a (pAdd b n) ∧ paLT b (pAdd a j)))) → ym_overlap L M" Lid)
				(by taut d e)))
		(theorem F yq_word_overlap ((L M class) (i p k q n set))
			#"yq_covers L i p k ∧ yq_covers M i q n ∧ ¬ L = M → ym_overlap L M"
			(proof
				(l #"(pNat p ∧ pNat i ∧ pNat q ∧ pNat n) ∧ (¬ paLT i p ∧ paLT i (pAdd q n)) → paLT p (pAdd q n)" (by lia :cert ((0 1) (1 1))))
				(r #"(pNat q ∧ pNat i ∧ pNat p ∧ pNat k) ∧ (¬ paLT i q ∧ paLT i (pAdd p k)) → paLT q (pAdd p k)" (by lia :cert ((0 1) (1 1))))
				(h #"yq_covers L i p k ∧ yq_covers M i q n ∧ ¬ L = M → (L = ym_word p k ∧ M = ym_word q n) ∧ (¬ L = M ∧ (paLT p (pAdd q n) ∧ paLT q (pAdd p k)))" (by taut l r (yq_covers L i p k) (yq_covers M i q n)))
				(e #"yq_covers L i p k ∧ yq_covers M i q n ∧ ¬ L = M → ∃ a ∃ j ∃ b ∃ m ((L = ym_word a j ∧ M = ym_word b m) ∧ (¬ L = M ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a j))))" (by exi h p k q n))
				(d #"∃ a ∃ j ∃ b (((L = ym_octet b ∧ M = ym_word a j) ∨ (L = ym_word a j ∧ M = ym_octet b)) ∧ (¬ paLT b a ∧ paLT b (pAdd a j))) ∨ ∃ a ∃ j ∃ b ∃ m ((L = ym_word a j ∧ M = ym_word b m) ∧ (¬ L = M ∧ (paLT a (pAdd b m) ∧ paLT b (pAdd a j)))) → ym_overlap L M" Lid)
				(by taut d e)))
		(theorem F yq_covers_overlap ((L M class) (i set) (bound p k q n set))
			#"(L = ym_octet i ∨ ∃ p ∃ k yq_covers L i p k) ∧ (M = ym_octet i ∨ ∃ q ∃ n yq_covers M i q n) → ¬ L = M → ym_overlap L M"
			(proof
				(s #"L = ym_octet i → M = ym_octet i → L = M" (exp (mEqTrd anl (opsSym anr))))
				(m #"(L = ym_octet i ∧ yq_covers M i p k) ∨ (yq_covers L i p k ∧ M = ym_octet i) → ym_overlap L M" yq_mixed_overlap)
				(m1 #"(L = ym_octet i ∧ yq_covers M i q n) ∨ (yq_covers L i q n ∧ M = ym_octet i) → ym_overlap L M" yq_mixed_overlap)
				(l #"yq_covers M i q n → L = ym_octet i → ym_overlap L M" (by taut m1))
				(r #"yq_covers L i p k → M = ym_octet i → ym_overlap L M" (by taut m))
				(l1 #"∃ q ∃ n yq_covers M i q n → L = ym_octet i → ym_overlap L M" (!! eex q (!! eex n l)))
				(r1 #"∃ p ∃ k yq_covers L i p k → M = ym_octet i → ym_overlap L M" (!! eex p (!! eex k r)))
				(w #"yq_covers L i p k ∧ yq_covers M i q n ∧ ¬ L = M → ym_overlap L M" yq_word_overlap)
				(w1 #"yq_covers L i p k → yq_covers M i q n → ¬ L = M → ym_overlap L M" (by taut w))
				(w2 #"∃ p ∃ k yq_covers L i p k → ∃ q ∃ n yq_covers M i q n → ¬ L = M → ym_overlap L M" (!! eex p (!! eex k (!! opsElim q (!! opsElim n w1)))))
				(by taut s l1 r1 w2)))
		(theorem F yq_shared ((L M class)) #"is_set L ∧ is_set M → ym_overlap L M → related ym_shared L M"
			(proof
				(c #"x = l ∧ y = m → (ym_overlap x y ↔ ym_overlap l m)" (by congr))
				(h #"related ym_shared l m ↔ ym_overlap l m" (!! related_relation x y c))
				(a #"l = L ∧ m = M → (ym_overlap l m ↔ ym_overlap L M)" (by congr))
				(b #"l = L ∧ m = M → (related ym_shared l m ↔ related ym_shared L M)" (by congr))
				(g #"l = L ∧ m = M → ym_overlap L M → related ym_shared L M" (by taut h a b))
				(imp (!! eex l (!! opsElim m (exp g))))))
		(theorem F yq_touch_overlap ((G class) (w r i set))
			#"(yq_regular (ex_loc G w) ∧ yq_regular (ex_loc G r)) ∧ (ym_touches G i w ∧ ym_touches G i r) → ¬ ex_loc G w = ex_loc G r → raw_overlap ym_shared (ex_loc G w) (ex_loc G r)"
			(proof
				(a #"yq_regular (ex_loc G w) ∧ ym_touches G i w → ex_loc G w = ym_octet i ∨ ∃ p ∃ k yq_covers (ex_loc G w) i p k" (!! yq_touch_cases p k))
				(b #"yq_regular (ex_loc G r) ∧ ym_touches G i r → ex_loc G r = ym_octet i ∨ ∃ q ∃ n yq_covers (ex_loc G r) i q n" (!! yq_touch_cases q n))
				(h #"(ex_loc G w = ym_octet i ∨ ∃ p ∃ k yq_covers (ex_loc G w) i p k) ∧ (ex_loc G r = ym_octet i ∨ ∃ q ∃ n yq_covers (ex_loc G r) i q n) → ¬ ex_loc G w = ex_loc G r → ym_overlap (ex_loc G w) (ex_loc G r)" (!! yq_covers_overlap p k q n))
				(l #"yq_regular (ex_loc G w) → is_set (ex_loc G w)" yq_regular_set)
				(m #"yq_regular (ex_loc G r) → is_set (ex_loc G r)" yq_regular_set)
				(s #"is_set (ex_loc G w) ∧ is_set (ex_loc G r) → ym_overlap (ex_loc G w) (ex_loc G r) → related ym_shared (ex_loc G w) (ex_loc G r)" yq_shared)
				(by taut a b h l m s (raw_overlap ym_shared (ex_loc G w) (ex_loc G r)))))
		# If no other write touches the octet in between, the read takes this write
		(theorem F yq_touch_between ((G class) (w r i set) (bound v u set))
			#"ym_touches G i r → ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G r) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)) → ∃ u ((u ∈ ex_W G ∧ ym_touches G i u) ∧ (related (ex_po G) w u ∧ related (ex_po G) u r))"
			(proof
				(t #"ex_loc G v = ex_loc G r → (ym_touches G i v ↔ ym_touches G i r)" yq_touch_loc)
				(h #"ym_touches G i r ∧ ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G r) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)) → (v ∈ ex_W G ∧ ym_touches G i v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)" (by taut t))
				(e #"ym_touches G i r ∧ ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G r) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)) → ∃ u ((u ∈ ex_W G ∧ ym_touches G i u) ∧ (related (ex_po G) w u ∧ related (ex_po G) u r))" (by exi h v))
				(!! opsElim v (exp e))))
		(theorem F yq_touch_rf ((G class) (w r i set) (bound v set))
			#"single_consistent G ∧ imm_wf G → ¬ raw_reuse G ym_shared → ((raw_own G w ∧ w ∈ ex_W G) ∧ (raw_own G r ∧ r ∈ ex_R G)) ∧ related (ex_po G) w r → (yq_regular (ex_loc G w) ∧ yq_regular (ex_loc G r)) ∧ (ym_touches G i w ∧ ym_touches G i r) → ¬ ∃ v ((v ∈ ex_W G ∧ ym_touches G i v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r)) → related (ex_rf G) w r"
			(proof
				(t #"ym_touches G i r → ∃ u ((u ∈ ex_W G ∧ ex_loc G u = ex_loc G r) ∧ (related (ex_po G) w u ∧ related (ex_po G) u r)) → ∃ v ((v ∈ ex_W G ∧ ym_touches G i v) ∧ (related (ex_po G) w v ∧ related (ex_po G) v r))" (!! yq_touch_between u v))
				(o #"(yq_regular (ex_loc G w) ∧ yq_regular (ex_loc G r)) ∧ (ym_touches G i w ∧ ym_touches G i r) → ¬ ex_loc G w = ex_loc G r → raw_overlap ym_shared (ex_loc G w) (ex_loc G r)" yq_touch_overlap)
				(f #"single_consistent G ∧ imm_wf G → ¬ raw_reuse G ym_shared → ((raw_own G w ∧ w ∈ ex_W G) ∧ (raw_own G r ∧ r ∈ ex_R G)) ∧ raw_overlap ym_shared (ex_loc G w) (ex_loc G r) ∧ related (ex_po G) w r → ∃ u ((u ∈ ex_W G ∧ ex_loc G u = ex_loc G r) ∧ (related (ex_po G) w u ∧ related (ex_po G) u r))" (!! yq_fresh_between u))
				(l #"single_consistent G → (w ∈ ex_W G ∧ r ∈ ex_R G) ∧ ex_loc G w = ex_loc G r ∧ related (ex_po G) w r → ¬ ∃ u ((u ∈ ex_W G ∧ ex_loc G u = ex_loc G r) ∧ (related (ex_po G) w u ∧ related (ex_po G) u r)) → related (ex_rf G) w r" (!! yq_last_rf u))
				(by taut t o f l)))
	))
