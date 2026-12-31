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
	))
