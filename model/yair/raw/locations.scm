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
	))
