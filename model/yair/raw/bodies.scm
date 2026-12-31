(define-library (model yair raw bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw alone) F) model/yair/raw/alone:)
		(prefix (only (model yair raw leword) F) model/yair/raw/leword:)
		(prefix (only (model yair raw cases) F) model/yair/raw/cases:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/bodies"))
		(import-unit F model/yair/raw/alone:F)
		(import-unit F model/yair/raw/leword:F)
		(import-unit F model/yair/raw/cases:F)
		(def F yi_env ((G class) (dummy x v w set)) wff
			#"∀ x ∀ v ∀ w (pr x v ∈ G ∧ pr x w ∈ G → v = w)")
		(def F yi_pairs ((M class) (dummy p a v set)) wff
			#"∀ p (p ∈ M → ∃ a ∃ v p = pair a v)")
		(def F yi_memory ((M class)) wff
			#"yi_pairs M ∧ yi_env M")
		(def F yi_goes ((P L G K B A class) (dummy a j x w set)) wff
			#"∃ a ((yb_argsOk G a ∧ A = yb_args G a) ∧ ∃ j pr B (pr (yb_types A) j) ∈ P ∧ (K = yb_jump B a ∨ ∃ x ∃ w (K = yb_jumpInd x a ∧ (yb_at G x (yb_code (yb_types A)) w ∧ pr B w ∈ L))))")
		(def F yi_jumps ((X class) (dummy g d c e t n b a z set)) wff
			#"∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ b ∃ a ∃ z (X = pair (ym_state g d c e t n (yb_jump b a)) z ∨ X = pair (ym_state g d c e t n (yb_jumpInd b a)) z)")
		(def F yi_inner ((P L class) (dummy x y set)) class
			#"relation x y (related (yq_step P L) x y ∧ ¬ yi_jumps x)")
		(def F yi_fine ((P L I F X class) (dummy s g d c e t n k m h b a z y set)) wff
			#"∃ s ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k ∃ m ∃ h (((X = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))))")
		(def F yi_from ((P L I F class) (x set) (dummy y set)) wff
			#"∀ y (reaches (yi_inner P L) x y → yi_fine P L I F y)")
		(def F yi_body ((P L I F G K M H class) (dummy g k m h d c e t n s x set)) wff
			#"∀ g ∀ k ∀ m ∀ h ∀ d ∀ c ∀ e ∀ t ∀ n ∀ s ∀ x ( ((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x)")
		(def F yi_block ((P L S W class) (dummy k set)) wff
			#"∃ k yb_blockAt P L S W k")
		(def F yi_does ((S M H J N Q class) (dummy x y set)) wff
			#"∃ x ∃ y ((x = pair mz (pair M H) ∧ y = pair J (pair N Q)) ∧ reaches (yq_acts S) x y)")
		(def F yi_result ((K R class)) wff
			#"linux_amd64_count K R ∨ linux_amd64_error R")
		(def F yi_got ((K Z R D class)) wff
			#"(linux_amd64_count K R ∧ D = bytes_slice Z mz R) ∨ (linux_amd64_error R ∧ D = bytes_empty)")
		(def F yi_program ((P L I F class) (dummy b k a m h set)) wff
			#"∀ b ∀ k ∀ a ∀ m ∀ h ( pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h)")
		(define F (congr-lemmas F '((ym_step 3 #f) (yq_step 2 #f) (yq_acts 1 #f) (yq_act 5 #t) (yq_remap 2 #f) (ym_wrong 1 #t)
			(yb_set 3 #f) (yb_at 4 #t) (yb_args 2 #f) (yb_types 1 #f) (seq_write 4 #f) (bytes_cat 3 #f) (bytes_slice 3 #f) (mem_raw_le 2 #f) (ym_deps_set 3 #f)
			(yi_env 1 #t) (yi_memory 1 #t) (yi_block 4 #t) (yi_program 4 #t) (yi_result 2 #t) (yi_got 4 #t) (ym_actions 10 #t) (yi_goes 6 #t) (yi_jumps 1 #t) (yi_fine 5 #t) (yi_body 8 #t))))
		# --Points inside of a body
		(theorem F yi_reaches_first ((R class) (a b c set)) #"related R a b ∧ reaches R b c → reaches R a c"
			(proof
				(mb #"b ∈ {z | reaches R a z} ↔ reaches R a b" (by member))
				(mc #"c ∈ {z | reaches R a z} ↔ reaches R a c" (by member))
				(mx #"x ∈ {z | reaches R a z} ↔ reaches R a x" (by member))
				(my #"y ∈ {z | reaches R a z} ↔ reaches R a y" (by member))
				(r #"reaches R a a" reaches_refl)
				(s #"reaches R a a ∧ related R a b → reaches R a b" reaches_step)
				(t #"reaches R a x ∧ related R x y → reaches R a y" reaches_step)
				(k #"x ∈ {z | reaches R a z} ∧ related R x y → y ∈ {z | reaches R a z}" (by taut mx my t))
				(k2 #"∀ x ∀ y (x ∈ {z | reaches R a z} ∧ related R x y → y ∈ {z | reaches R a z})" (!! ax_gen x (!! ax_gen y k)))
				(i #"b ∈ {z | reaches R a z} → ∀ x ∀ y (x ∈ {z | reaches R a z} ∧ related R x y → y ∈ {z | reaches R a z}) → reaches R b c → c ∈ {z | reaches R a z}" (!! reaches_induction x y))
				(by taut mb mc r s k2 i)))
		(theorem F yi_env_at ((G class) (x v w set)) #"yi_env G → pr x v ∈ G ∧ pr x w ∈ G → v = w" (proof (by inst (yi_env G) x v w)))
		(theorem F yi_from_at ((P L I F class) (x y set)) #"yi_from P L I F x → reaches (yi_inner P L) x y → yi_fine P L I F y" (proof (by inst (yi_from P L I F x) y)))
		(theorem F yi_from_here ((P L I F class) (x set)) #"yi_from P L I F x → yi_fine P L I F x"
			(proof
				(a #"yi_from P L I F x → reaches (yi_inner P L) x x → yi_fine P L I F x" yi_from_at)
				(r #"reaches (yi_inner P L) x x" reaches_refl)
				(by taut a r)))
		(theorem F yi_from_next ((P L I F class) (x y set)) #"yi_from P L I F x → related (yi_inner P L) x y → yi_from P L I F y"
			(proof
				(a #"yi_from P L I F x → reaches (yi_inner P L) x z → yi_fine P L I F z" yi_from_at)
				(r #"related (yi_inner P L) x y ∧ reaches (yi_inner P L) y z → reaches (yi_inner P L) x z" yi_reaches_first)
				(k #"yi_from P L I F x ∧ related (yi_inner P L) x y → (reaches (yi_inner P L) y z → yi_fine P L I F z)" (by taut a r))
				(k2 #"yi_from P L I F x ∧ related (yi_inner P L) x y → ∀ z (reaches (yi_inner P L) y z → yi_fine P L I F z)" (!! iald z k))
				(exp k2)))
		(theorem F yi_from_by ((P L I F class) (x set) (bound y set)) #"yi_fine P L I F x → ∀ y (related (yi_inner P L) x y → yi_from P L I F y) → yi_from P L I F x"
			(proof
				(d #"∀ y (related (yi_inner P L) x y → yi_from P L I F y) → ∀ y (related (yi_inner P L) x y → yi_from P L I F y)" Lid)
				(mp #"p ∈ {z | z = x ∨ yi_from P L I F z} ↔ p = x ∨ yi_from P L I F p" (by member))
				(mq #"q ∈ {z | z = x ∨ yi_from P L I F z} ↔ q = x ∨ yi_from P L I F q" (by member))
				(mx #"x ∈ {z | z = x ∨ yi_from P L I F z} ↔ x = x ∨ yi_from P L I F x" (by member))
				(mw #"w ∈ {z | z = x ∨ yi_from P L I F z} ↔ w = x ∨ yi_from P L I F w" (by member))
				(e #"x = x" mEqId)
				(n #"yi_from P L I F p → related (yi_inner P L) p q → yi_from P L I F q" yi_from_next)
				(a #"∀ y (related (yi_inner P L) x y → yi_from P L I F y) → related (yi_inner P L) x q → yi_from P L I F q" (by inst d q))
				(c #"p = x → (related (yi_inner P L) p q ↔ related (yi_inner P L) x q)" (by congr))
				(k #"∀ y (related (yi_inner P L) x y → yi_from P L I F y) → (p ∈ {z | z = x ∨ yi_from P L I F z} ∧ related (yi_inner P L) p q → q ∈ {z | z = x ∨ yi_from P L I F z})" (by taut mp mq n a c))
				(k2 #"∀ y (related (yi_inner P L) x y → yi_from P L I F y) → ∀ p ∀ q (p ∈ {z | z = x ∨ yi_from P L I F z} ∧ related (yi_inner P L) p q → q ∈ {z | z = x ∨ yi_from P L I F z})" (!! iald p (!! iald q k)))
				(i #"x ∈ {z | z = x ∨ yi_from P L I F z} → ∀ p ∀ q (p ∈ {z | z = x ∨ yi_from P L I F z} ∧ related (yi_inner P L) p q → q ∈ {z | z = x ∨ yi_from P L I F z}) → reaches (yi_inner P L) x w → w ∈ {z | z = x ∨ yi_from P L I F z}" (!! reaches_induction p q))
				(h #"yi_from P L I F w → yi_fine P L I F w" yi_from_here)
				(f #"w = x → (yi_fine P L I F w ↔ yi_fine P L I F x)" (by congr))
				(r #"yi_fine P L I F x ∧ ∀ y (related (yi_inner P L) x y → yi_from P L I F y) → (reaches (yi_inner P L) x w → yi_fine P L I F w)" (by taut mx e k2 i mw h f))
				(r2 #"yi_fine P L I F x ∧ ∀ y (related (yi_inner P L) x y → yi_from P L I F y) → ∀ w (reaches (yi_inner P L) x w → yi_fine P L I F w)" (!! iald w r))
				(exp r2)))
		# --What the actions of a step do to the memory and the trace
		(theorem F yi_act_read ((D A C O class) (a p x m h n q set))
			#"a = ym_action (ym_label kind_read (ym_octet p) O x) D A C ∧ yq_act a m h n q → bytes_at m p x ∧ (n = m ∧ q = h)"
			(proof (by cases (open yq_act))))
		(theorem F yi_act_write ((D A C O X class) (a p m h n q set) (hx #"is_set X"))
			#"a = ym_action (ym_label kind_write (ym_octet p) O X) D A C ∧ yq_act a m h n q → n = seq_write m p (bytes_one X) u1 ∧ q = h"
			(proof (by cases (open yq_act))))
		(theorem F yi_act_space_read ((D A C O X class) (a m h n q set) (hx #"is_set X"))
			#"a = ym_action (ym_label_ex kind_read ym_space O X) D A C ∧ yq_act a m h n q → X = ym_domain m ∧ (n = m ∧ q = h)"
			(proof (by cases (open yq_act))))
		(theorem F yi_act_space_write ((D A C O X class) (a m h n q set) (hx #"is_set X"))
			#"a = ym_action (ym_label_ex kind_write ym_space O X) D A C ∧ yq_act a m h n q → n = yq_remap m X ∧ q = h"
			(proof (by cases (open yq_act))))
		(theorem F yi_act_io_read ((D A C O X class) (a m h n q set) (hx #"is_set X"))
			#"a = ym_action (ym_label_ex kind_read ym_io O X) D A C ∧ yq_act a m h n q → X = h ∧ (n = m ∧ q = h)"
			(proof (by cases (open yq_act))))
		(theorem F yi_act_io_write ((D A C O X class) (a m h n q set) (hx #"is_set X"))
			#"a = ym_action (ym_label_ex kind_write ym_io O X) D A C ∧ yq_act a m h n q → n = m ∧ q = X"
			(proof (by cases (open yq_act))))
		# --All actions of a step
		# From `v = A → .. → Q` for each (v . PROOF), PROOF of `is_set A`, a proof of Q
		(define (put-sets vs p) (fold (λ (p v) `(ax_mp ,(cdr v) (!! eex ,(car v) ,p))) p vs))
		(theorem F yi_acts_at ((S class) (x y set) (bound i a m h n q set))
			#"related (yq_acts S) x y ↔ ∃ i ∃ a ∃ m ∃ h ∃ n ∃ q ((x = pair i (pair m h) ∧ y = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q))"
			(proof (by member)))
		# In `Q`, a class of a number of actions, a memory and a trace, after the actions of `S` too
		(theorem F yi_acts_ind ((bound x y i j a m h n q set) (G wff) (S Q class) (u v set)
				(st #"G ∧ (((x = pair i (pair m h) ∧ y = pair j (pair n q)) ∧ (j = ms i ∧ x ∈ Q)) ∧ (bytes_at S i a ∧ yq_act a m h n q)) → y ∈ Q"))
			#"G ∧ u ∈ Q → reaches (yq_acts S) u v → v ∈ Q"
			(proof
				(s #"related (yq_acts S) x y ↔ ∃ i ∃ a ∃ m ∃ h ∃ n ∃ q ((x = pair i (pair m h) ∧ y = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q))" (!! yi_acts_at i a m h n q))
				(e #"j = ms i → pair j (pair n q) = pair (ms i) (pair n q)" (by congr))
				(e2 #"y = pair (ms i) (pair n q) → pair j (pair n q) = pair (ms i) (pair n q) → y = pair j (pair n q)" (exp (mEqTrd anl (opsSym anr))))
				(k #"j = ms i → G ∧ x ∈ Q → ((x = pair i (pair m h) ∧ y = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q)) → y ∈ Q" (by taut e e2 st))
				(z #"∃ j zSucc i j" successorExists)
				(z2 #"zSucc i j → j = ms i" mSuccBridge)
				(k2 #"G ∧ x ∈ Q → ((x = pair i (pair m h) ∧ y = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q)) → y ∈ Q" (ax_mp z (!! eex j (Lsyl k z2))))
				(k3 #"G ∧ x ∈ Q → (∃ i ∃ a ∃ m ∃ h ∃ n ∃ q ((x = pair i (pair m h) ∧ y = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q))) → y ∈ Q" (!! opsElim i (!! opsElim a (!! opsElim m (!! opsElim h (!! opsElim n (!! opsElim q k2)))))))
				(k4 #"G → (x ∈ Q ∧ related (yq_acts S) x y → y ∈ Q)" (by taut k3 s))
				(k5 #"G → ∀ x ∀ y (x ∈ Q ∧ related (yq_acts S) x y → y ∈ Q)" (!! iald x (!! iald y k4)))
				(r #"u ∈ Q → ∀ x ∀ y (x ∈ Q ∧ related (yq_acts S) x y → y ∈ Q) → reaches (yq_acts S) u v → v ∈ Q" (!! reaches_induction x y))
				(by taut k5 r)))
		# The first actions, which are all where these are some
		(def F local yi_moved ((W A M H class) (dummy z i m h p q j set)) class
			#"{z | ∃ j ∃ m ∃ h (z = pair j (pair m h) ∧ ∃ i ((finiteNat i ∧ pAdd A i = j) ∧ yi_does W M H i m h))}")
		(theorem F yi_moved_at ((W A M H class) (z j m h set) (bound i set))
			#"z = pair j (pair m h) → (z ∈ yi_moved W A M H ↔ ∃ i ((finiteNat i ∧ pAdd A i = j) ∧ yi_does W M H i m h))"
			(proof (by tuple)))
		(theorem F yi_fin ((n set)) #"pNat n → finiteNat n"
			(proof
				(a #"m = n → (finiteNat m ↔ finiteNat n)" (by subst))
				(b #"finiteNat m ∧ m = n → finiteNat n" (by taut a))
				(c #"∃ m (finiteNat m ∧ m = n) → finiteNat n" (!! eex m b))
				(Lsyl c Lid)))
		(theorem F yi_does_first ((S class) (m h i set)) #"i = mz → yi_does S m h i m h"
			(proof
				(r #"reaches (yq_acts S) x x" reaches_refl)
				(e #"i = mz → pair i (pair m h) = pair mz (pair m h)" (by congr))
				(a #"x = pair mz (pair m h) ∧ i = mz → ((x = pair mz (pair m h) ∧ x = pair i (pair m h)) ∧ reaches (yq_acts S) x x)" (iand (iand anl (mEqTrd anl (opsSym (Lsyl e anr)))) (La1i r)))
				(b #"x = pair mz (pair m h) ∧ i = mz → ∃ u ∃ y ((u = pair mz (pair m h) ∧ y = pair i (pair m h)) ∧ reaches (yq_acts S) u y)" (by exi a x x))
				(c #"x = pair mz (pair m h) ∧ i = mz → yi_does S m h i m h" (Lsyl Lid b))
				(ax_mp ym_pair_set (!! eex x (exp c)))))
		(theorem F yi_acts_of ((S class) (y z i a m h n q set))
			#"(y = pair i (pair m h) ∧ z = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q) → related (yq_acts S) y z"
			(proof
				(s1 #"(y = pair i (pair m h) ∧ z = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q) → (y = pair i (pair m h) ∧ z = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q)" Lid)
				(s2 #"(y = pair i (pair m h) ∧ z = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q) → ∃ i1 ∃ a1 ∃ m1 ∃ h1 ∃ n1 ∃ q1 ((y = pair i1 (pair m1 h1) ∧ z = pair (ms i1) (pair n1 q1)) ∧ (bytes_at S i1 a1 ∧ yq_act a1 m1 h1 n1 q1))" (by exi s1 i a m h n q))
				(s3 #"related (yq_acts S) y z ↔ ∃ i1 ∃ a1 ∃ m1 ∃ h1 ∃ n1 ∃ q1 ((y = pair i1 (pair m1 h1) ∧ z = pair (ms i1) (pair n1 q1)) ∧ (bytes_at S i1 a1 ∧ yq_act a1 m1 h1 n1 q1))" (!! yi_acts_at i1 a1 m1 h1 n1 q1))
				(by taut s2 s3)))
		(theorem F yi_does_step ((S M H class) (m h i j n q a set))
			#"(j = ms i ∧ yi_does S M H i m h) ∧ (bytes_at S i a ∧ yq_act a m h n q) → yi_does S M H j n q"
			(proof
				(s #"(y = pair i (pair m h) ∧ z = pair (ms i) (pair n q)) ∧ (bytes_at S i a ∧ yq_act a m h n q) → related (yq_acts S) y z" yi_acts_of)
				(r #"reaches (yq_acts S) x y ∧ related (yq_acts S) y z → reaches (yq_acts S) x z" reaches_step)
				(e #"j = ms i → pair j (pair n q) = pair (ms i) (pair n q)" (by congr))
				(e2 #"z = pair j (pair n q) → pair j (pair n q) = pair (ms i) (pair n q) → z = pair (ms i) (pair n q)" (exp (mEqTrd anl anr)))
				(k #"((z = pair j (pair n q) ∧ j = ms i) ∧ (bytes_at S i a ∧ yq_act a m h n q)) ∧ ((x = pair mz (pair M H) ∧ y = pair i (pair m h)) ∧ reaches (yq_acts S) x y) → ((x = pair mz (pair M H) ∧ z = pair j (pair n q)) ∧ reaches (yq_acts S) x z)" (by taut s r e e2))
				(b #"((z = pair j (pair n q) ∧ j = ms i) ∧ (bytes_at S i a ∧ yq_act a m h n q)) ∧ ((x = pair mz (pair M H) ∧ y = pair i (pair m h)) ∧ reaches (yq_acts S) x y) → ∃ u ∃ v ((u = pair mz (pair M H) ∧ v = pair j (pair n q)) ∧ reaches (yq_acts S) u v)" (by exi k x z))
				(c #"((z = pair j (pair n q) ∧ j = ms i) ∧ (bytes_at S i a ∧ yq_act a m h n q)) → (∃ x ∃ y ((x = pair mz (pair M H) ∧ y = pair i (pair m h)) ∧ reaches (yq_acts S) x y)) → yi_does S M H j n q" (!! opsElim x (!! opsElim y (exp b))))
				(d #"yi_does S M H i m h → ∃ x ∃ y ((x = pair mz (pair M H) ∧ y = pair i (pair m h)) ∧ reaches (yq_acts S) x y)" Lid)
				(f #"z = pair j (pair n q) → (j = ms i ∧ yi_does S M H i m h) ∧ (bytes_at S i a ∧ yq_act a m h n q) → yi_does S M H j n q" (by taut c d))
				(ax_mp ym_pair_set (!! eex z f))))
		(theorem F yi_shift ((S N W K class) (n m h k m1 h1 u v set) (bound i set))
			#"((seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ n = N) ∧ ((u = pair n (pair m h) ∧ v = pair k (pair m1 h1)) ∧ reaches (yq_acts (bytes_cat S N W)) u v) → ∃ i ((finiteNat i ∧ pAdd N i = k) ∧ yi_does W m h i m1 h1)"
			(proof
				(q0 #"u = pair n (pair m h) → (u ∈ yi_moved W N m h ↔ ∃ i ((finiteNat i ∧ pAdd N i = n) ∧ yi_does W m h i m h))" (!! yi_moved_at i))
				(q1 #"v = pair k (pair m1 h1) → (v ∈ yi_moved W N m h ↔ ∃ i ((finiteNat i ∧ pAdd N i = k) ∧ yi_does W m h i m1 h1))" (!! yi_moved_at i))
				(q2 #"x = pair j (pair m2 h2) → (x ∈ yi_moved W N m h ↔ ∃ i ((finiteNat i ∧ pAdd N i = j) ∧ yi_does W m h i m2 h2))" (!! yi_moved_at i))
				(q3 #"y = pair j2 (pair m3 h3) → (y ∈ yi_moved W N m h ↔ ∃ i ((finiteNat i ∧ pAdd N i = j2) ∧ yi_does W m h i m3 h3))" (!! yi_moved_at i))
				(nn #"seq_of S N seq_univ → pNat N" seq_nat)
				(f #"p = mz → yi_does W m h p m h" yi_does_first)
				(p0 #"pNat N ∧ p = mz → pAdd N p = N" (by lia :cert ((0 1))))
				(p1 #"p = mz → pNat p" (by lia))
				(p2 #"pNat p → finiteNat p" yi_fin)
				(p3 #"pAdd N p = N → n = N → pAdd N p = n" (exp (mEqTrd anl (opsSym anr))))
				(a1 #"p = mz ∧ (pNat N ∧ n = N) → ((finiteNat p ∧ pAdd N p = n) ∧ yi_does W m h p m h)" (by taut f p0 p1 p2 p3))
				(a2 #"p = mz ∧ (pNat N ∧ n = N) → ∃ i ((finiteNat i ∧ pAdd N i = n) ∧ yi_does W m h i m h)" (by exi a1 p))
				(z #"is_set mz" (yc_nat_set pZeroNat))
				(a3 #"pNat N ∧ n = N → ∃ i ((finiteNat i ∧ pAdd N i = n) ∧ yi_does W m h i m h)" (ax_mp z (!! eex p (exp a2))))
				(c #"seq_of S N seq_univ → seq_of W K seq_univ → finiteNat i → pAdd N i = j → (bytes_at (bytes_cat S N W) j a ↔ bytes_at W i a)" seq_catRightAt)
				(t #"(i2 = ms i ∧ yi_does W m h i m2 h2) ∧ (bytes_at W i a ∧ yq_act a m2 h2 m3 h3) → yi_does W m h i2 m3 h3" yi_does_step)
				(p4 #"((pNat N ∧ pNat i) ∧ i2 = ms i) ∧ (pAdd N i = j ∧ j2 = ms j) → pAdd N i2 = j2" (by lia :cert ((2 -1) (1 1) (0 1))))
				(p5 #"pNat i ∧ i2 = ms i → pNat i2" (by lia))
				(p6 #"pNat i2 → finiteNat i2" yi_fin)
				(p7 #"finiteNat i → pNat i" indNatCv)
				(b1 #"i2 = ms i ∧ ((((seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ j2 = ms j) ∧ (bytes_at (bytes_cat S N W) j a ∧ yq_act a m2 h2 m3 h3)) ∧ ((finiteNat i ∧ pAdd N i = j) ∧ yi_does W m h i m2 h2)) → ((finiteNat i2 ∧ pAdd N i2 = j2) ∧ yi_does W m h i2 m3 h3)" (by taut nn c t p4 p5 p6 p7))
				(b2 #"i2 = ms i ∧ ((((seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ j2 = ms j) ∧ (bytes_at (bytes_cat S N W) j a ∧ yq_act a m2 h2 m3 h3)) ∧ ((finiteNat i ∧ pAdd N i = j) ∧ yi_does W m h i m2 h2)) → ∃ i3 ((finiteNat i3 ∧ pAdd N i3 = j2) ∧ yi_does W m h i3 m3 h3)" (by exi b1 i2))
				(b3 #"∃ i2 zSucc i i2" successorExists)
				(b4 #"zSucc i i2 → i2 = ms i" mSuccBridge)
				(b5 #"(((seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ j2 = ms j) ∧ (bytes_at (bytes_cat S N W) j a ∧ yq_act a m2 h2 m3 h3)) ∧ ((finiteNat i ∧ pAdd N i = j) ∧ yi_does W m h i m2 h2) → ∃ i3 ((finiteNat i3 ∧ pAdd N i3 = j2) ∧ yi_does W m h i3 m3 h3)" (ax_mp b3 (!! eex i2 (Lsyl (exp b2) b4))))
				(b6 #"((seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ j2 = ms j) ∧ (bytes_at (bytes_cat S N W) j a ∧ yq_act a m2 h2 m3 h3) → (∃ i ((finiteNat i ∧ pAdd N i = j) ∧ yi_does W m h i m2 h2)) → ∃ i3 ((finiteNat i3 ∧ pAdd N i3 = j2) ∧ yi_does W m h i3 m3 h3)" (!! opsElim i (exp b5)))
				(q4 #"y = pair j2 (pair m3 h3) → (y ∈ yi_moved W N m h ↔ ∃ i3 ((finiteNat i3 ∧ pAdd N i3 = j2) ∧ yi_does W m h i3 m3 h3))" (!! yi_moved_at i3))
				(st #"(seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ (((x = pair j (pair m2 h2) ∧ y = pair j2 (pair m3 h3)) ∧ (j2 = ms j ∧ x ∈ yi_moved W N m h)) ∧ (bytes_at (bytes_cat S N W) j a ∧ yq_act a m2 h2 m3 h3)) → y ∈ yi_moved W N m h" (by taut q2 q4 b6))
				(r #"(seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ u ∈ yi_moved W N m h → reaches (yq_acts (bytes_cat S N W)) u v → v ∈ yi_moved W N m h" (!! yi_acts_ind x y j j2 a m2 h2 m3 h3 st))
				(by taut q0 q1 nn a3 r)))
		(theorem F yi_zero ((J class) (z set)) #"pNat J ∧ z = mz → paLT z J ∨ z = J"
			(proof
				(a #"pNat J → ¬ J = mz → paLT mz J" ordNonzero)
				(b #"z = mz → (paLT z J ↔ paLT mz J)" (by congr))
				(c #"z = mz ∧ J = mz → z = J" (mEqTrd anl (opsSym anr)))
				(by taut a b c)))
		(theorem F yi_next ((J class) (i j set)) #"(pNat J ∧ pNat i) ∧ (paLT i J ∧ j = ms i) → paLT j J ∨ j = J"
			(proof
				(a #"pNat d ∧ d = mz → paLT d mz ∨ d = mz" (orrd anr))
				(z #"pNat d → ¬ d = mz → paLT mz d" ordNonzero)
				(l1 #"((pNat i ∧ pNat d) ∧ (j = ms i ∧ pAdd (ms i) d = J)) ∧ d = mz → j = J" (by lia :cert ((1 1) (0 1) (2 -1))))
				(l2 #"((pNat i ∧ pNat d) ∧ (j = ms i ∧ pAdd (ms i) d = J)) ∧ paLT mz d → paLT j J" (by lia :cert ((0 1) (1 1) (2 1))))
				(n #"finiteNat d → pNat d" indNatCv)
				(k #"pNat i ∧ j = ms i → (finiteNat d ∧ pAdd (ms i) d = J) → paLT j J ∨ j = J" (by taut n z l1 l2))
				(k2 #"pNat i ∧ j = ms i → (∃ d (finiteNat d ∧ pAdd (ms i) d = J)) → paLT j J ∨ j = J" (!! opsElim d k))
				(l #"paLT i J → ∃ d (finiteNat d ∧ pAdd (ms i) d = J)" Lid)
				(by taut k2 l)))
		(theorem F yi_run ((S N W K class) (n m h k m1 h1 u v set))
			#"((seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ (n = N ∧ k = pAdd N K)) ∧ ((u = pair n (pair m h) ∧ v = pair k (pair m1 h1)) ∧ reaches (yq_acts (bytes_cat S N W)) u v) → yi_does W m h K m1 h1"
			(proof
				(a #"((seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ n = N) ∧ ((u = pair n (pair m h) ∧ v = pair k (pair m1 h1)) ∧ reaches (yq_acts (bytes_cat S N W)) u v) → ∃ i ((finiteNat i ∧ pAdd N i = k) ∧ yi_does W m h i m1 h1)" (!! yi_shift i))
				(n1 #"seq_of S N seq_univ → pNat N" seq_nat)
				(n2 #"seq_of W K seq_univ → pNat K" seq_nat)
				(n3 #"finiteNat i → pNat i" indNatCv)
				(l #"((pNat N ∧ pNat K) ∧ pNat i) ∧ (pAdd N i = k ∧ k = pAdd N K) → i = K" (by lia :cert ((1 1) (0 1))))
				(e #"i = K → (yi_does W m h i m1 h1 ↔ yi_does W m h K m1 h1)" (by congr))
				(b #"(seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ k = pAdd N K → ((finiteNat i ∧ pAdd N i = k) ∧ yi_does W m h i m1 h1) → yi_does W m h K m1 h1" (by taut n1 n2 n3 l e))
				(c #"(seq_of S N seq_univ ∧ seq_of W K seq_univ) ∧ k = pAdd N K → (∃ i ((finiteNat i ∧ pAdd N i = k) ∧ yi_does W m h i m1 h1)) → yi_does W m h K m1 h1" (!! opsElim i b))
				(by taut a c)))
		(theorem F yi_does_ind ((bound z s u x y i j a m1 h1 n1 q1 set) (G p1 wff) (S Q class) (m h k n q set)
				(c0 #"z = mz ∧ s = pair z (pair m h) → G → s ∈ Q") (c1 #"u = pair k (pair n q) → G → u ∈ Q → p1")
				(st #"G ∧ (((x = pair i (pair m1 h1) ∧ y = pair j (pair n1 q1)) ∧ (j = ms i ∧ x ∈ Q)) ∧ (bytes_at S i a ∧ yq_act a m1 h1 n1 q1)) → y ∈ Q"))
			#"G → yi_does S m h k n q → p1"
			(proof
				(e #"z = mz → pair z (pair m h) = pair mz (pair m h)" (by congr))
				(e2 #"s = pair mz (pair m h) → pair z (pair m h) = pair mz (pair m h) → s = pair z (pair m h)" (exp (mEqTrd anl (opsSym anr))))
				(b1 #"z = mz → s = pair mz (pair m h) → G → s ∈ Q" (by taut e e2 c0))
				(b2 #"s = pair mz (pair m h) → G → s ∈ Q" (ax_mp (yc_nat_set pZeroNat) (!! eex z b1)))
				(r #"G ∧ s ∈ Q → reaches (yq_acts S) s u → u ∈ Q" (!! yi_acts_ind x y i j a m1 h1 n1 q1 st))
				(k1 #"G → ((s = pair mz (pair m h) ∧ u = pair k (pair n q)) ∧ reaches (yq_acts S) s u) → p1" (by taut b2 r c1))
				(k2 #"G → (∃ s ∃ u ((s = pair mz (pair m h) ∧ u = pair k (pair n q)) ∧ reaches (yq_acts S) s u)) → p1" (!! opsElim s (!! opsElim u k1)))
				k2))
		(theorem F yi_does_set ((bound k set) (G P wff) (S K class) (m h n q set) (c #"k = K → G → yi_does S m h k n q → P"))
			#"pNat K → G → yi_does S m h K n q → P"
			(proof
				(e #"k = K → (yi_does S m h k n q ↔ yi_does S m h K n q)" (by congr))
				(a #"k = K → G → yi_does S m h K n q → P" (by taut e c))
				(b #"pNat K → ∃ k k = K" (Lsyl (!! eximi k anr) Lid))
				(Lsyl (!! eex k a) b)))
		# The actions `A`, `J` many, and then those of `B`
		(def F local yi_then ((A J B M H I N Q class) (dummy i m h set)) wff
			#"∃ i ∃ m ∃ h ((finiteNat i ∧ pAdd J i = I) ∧ (yi_does A M H J m h ∧ yi_does B m h i N Q))")
		(theorem F yi_then_start ((A J B M H class) (j m h set)) #"(yi_does A M H j m h ∧ pNat J) ∧ j = J → yi_then A J B M H j m h"
			(proof
				(f #"p = mz → yi_does B m h p m h" yi_does_first)
				(p0 #"((pNat J ∧ j = J) ∧ p = mz) → pAdd J p = j" (by lia :cert ((0 -1) (1 1))))
				(p1 #"p = mz → pNat p" (by lia))
				(p2 #"pNat p → finiteNat p" yi_fin)
				(e #"j = J → (yi_does A M H j m h ↔ yi_does A M H J m h)" (by congr))
				(a1 #"p = mz ∧ ((yi_does A M H j m h ∧ pNat J) ∧ j = J) → ((finiteNat p ∧ pAdd J p = j) ∧ (yi_does A M H J m h ∧ yi_does B m h p m h))" (by taut f p0 p1 p2 e))
				(a2 #"p = mz ∧ ((yi_does A M H j m h ∧ pNat J) ∧ j = J) → ∃ i ∃ m1 ∃ h1 ((finiteNat i ∧ pAdd J i = j) ∧ (yi_does A M H J m1 h1 ∧ yi_does B m1 h1 i m h))" (by exi a1 p m h))
				(a3 #"p = mz ∧ ((yi_does A M H j m h ∧ pNat J) ∧ j = J) → yi_then A J B M H j m h" (Lsyl Lid a2))
				(ax_mp (yc_nat_set pZeroNat) (!! eex p (exp a3)))))
		(theorem F yi_then_step ((A J B K M H class) (j k a m h n q set))
			#"((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ (k = ms j ∧ yi_then A J B M H j m h)) ∧ (bytes_at (bytes_cat A J B) j a ∧ yq_act a m h n q) → yi_then A J B M H k n q"
			(proof
				(nn #"seq_of A J seq_univ → pNat J" seq_nat)
				(c #"seq_of A J seq_univ → seq_of B K seq_univ → finiteNat i → pAdd J i = j → (bytes_at (bytes_cat A J B) j a ↔ bytes_at B i a)" seq_catRightAt)
				(t #"(i2 = ms i ∧ yi_does B m2 h2 i m h) ∧ (bytes_at B i a ∧ yq_act a m h n q) → yi_does B m2 h2 i2 n q" yi_does_step)
				(p4 #"((pNat J ∧ pNat i) ∧ i2 = ms i) ∧ (pAdd J i = j ∧ k = ms j) → pAdd J i2 = k" (by lia :cert ((2 -1) (1 1) (0 1))))
				(p5 #"pNat i ∧ i2 = ms i → pNat i2" (by lia))
				(p6 #"pNat i2 → finiteNat i2" yi_fin)
				(p7 #"finiteNat i → pNat i" indNatCv)
				(b1 #"i2 = ms i ∧ ((((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = ms j) ∧ (bytes_at (bytes_cat A J B) j a ∧ yq_act a m h n q)) ∧ ((finiteNat i ∧ pAdd J i = j) ∧ (yi_does A M H J m2 h2 ∧ yi_does B m2 h2 i m h))) → ((finiteNat i2 ∧ pAdd J i2 = k) ∧ (yi_does A M H J m2 h2 ∧ yi_does B m2 h2 i2 n q))" (by taut nn c t p4 p5 p6 p7))
				(b2 #"i2 = ms i ∧ ((((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = ms j) ∧ (bytes_at (bytes_cat A J B) j a ∧ yq_act a m h n q)) ∧ ((finiteNat i ∧ pAdd J i = j) ∧ (yi_does A M H J m2 h2 ∧ yi_does B m2 h2 i m h))) → ∃ i3 ∃ m3 ∃ h3 ((finiteNat i3 ∧ pAdd J i3 = k) ∧ (yi_does A M H J m3 h3 ∧ yi_does B m3 h3 i3 n q))" (by exi b1 i2 m2 h2))
				(b3 #"∃ i2 zSucc i i2" successorExists)
				(b4 #"zSucc i i2 → i2 = ms i" mSuccBridge)
				(b5 #"(((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = ms j) ∧ (bytes_at (bytes_cat A J B) j a ∧ yq_act a m h n q)) ∧ ((finiteNat i ∧ pAdd J i = j) ∧ (yi_does A M H J m2 h2 ∧ yi_does B m2 h2 i m h)) → ∃ i3 ∃ m3 ∃ h3 ((finiteNat i3 ∧ pAdd J i3 = k) ∧ (yi_does A M H J m3 h3 ∧ yi_does B m3 h3 i3 n q))" (ax_mp b3 (!! eex i2 (Lsyl (exp b2) b4))))
				(b6 #"((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = ms j) ∧ (bytes_at (bytes_cat A J B) j a ∧ yq_act a m h n q) → (∃ i ∃ m2 ∃ h2 ((finiteNat i ∧ pAdd J i = j) ∧ (yi_does A M H J m2 h2 ∧ yi_does B m2 h2 i m h))) → yi_then A J B M H k n q" (!! opsElim i (!! opsElim m2 (!! opsElim h2 (exp b5)))))
				(d #"yi_then A J B M H j m h → ∃ i ∃ m2 ∃ h2 ((finiteNat i ∧ pAdd J i = j) ∧ (yi_does A M H J m2 h2 ∧ yi_does B m2 h2 i m h))" Lid)
				(by taut b6 d)))
		(def F local yi_parted ((A J B M H class) (dummy z i m h j set)) class
			#"{z | ∃ j ∃ m ∃ h (z = pair j (pair m h) ∧ ((paLT j J ∧ yi_does A M H j m h) ∨ yi_then A J B M H j m h))}")
		(theorem F yi_parted_at ((A J B M H class) (z j m h set))
			#"z = pair j (pair m h) → (z ∈ yi_parted A J B M H ↔ (paLT j J ∧ yi_does A M H j m h) ∨ yi_then A J B M H j m h)"
			(proof (by tuple)))
		(theorem F yi_split ((A J B K class) (m h k n q set) (bound m1 h1 set))
			#"(seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = pAdd J K → yi_does (bytes_cat A J B) m h k n q → ∃ m1 ∃ h1 (yi_does A m h J m1 h1 ∧ yi_does B m1 h1 K n q)"
			(proof
				(n1 #"seq_of A J seq_univ → pNat J" seq_nat)
				(n2 #"seq_of B K seq_univ → pNat K" seq_nat)
				(q0 #"o = pair z (pair m h) → (o ∈ yi_parted A J B m h ↔ (paLT z J ∧ yi_does A m h z m h) ∨ yi_then A J B m h z m h)" yi_parted_at)
				(f #"z = mz → yi_does A m h z m h" yi_does_first)
				(s #"(yi_does A m h z m h ∧ pNat J) ∧ z = J → yi_then A J B m h z m h" yi_then_start)
				(l0 #"pNat J ∧ z = mz → paLT z J ∨ z = J" yi_zero)
				(c0 #"z = mz ∧ o = pair z (pair m h) → (seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = pAdd J K → o ∈ yi_parted A J B m h" (by taut n1 q0 f s l0))
				(q1 #"r = pair k (pair n q) → (r ∈ yi_parted A J B m h ↔ (paLT k J ∧ yi_does A m h k n q) ∨ yi_then A J B m h k n q)" yi_parted_at)
				(l1 #"(pNat J ∧ pNat K) ∧ k = pAdd J K → ¬ paLT k J" (by lia :cert ((0 -1))))
				(l2 #"((pNat J ∧ pNat K) ∧ pNat i) ∧ (k = pAdd J K ∧ pAdd J i = k) → i = K" (by lia :cert ((0 1) (1 1))))
				(n3 #"finiteNat i → pNat i" indNatCv)
				(e #"i = K → (yi_does B m2 h2 i n q ↔ yi_does B m2 h2 K n q)" (by congr))
				(g1 #"((pNat J ∧ pNat K) ∧ k = pAdd J K) ∧ ((finiteNat i ∧ pAdd J i = k) ∧ (yi_does A m h J m2 h2 ∧ yi_does B m2 h2 i n q)) → (yi_does A m h J m2 h2 ∧ yi_does B m2 h2 K n q)" (by taut l2 n3 e))
				(g2 #"((pNat J ∧ pNat K) ∧ k = pAdd J K) ∧ ((finiteNat i ∧ pAdd J i = k) ∧ (yi_does A m h J m2 h2 ∧ yi_does B m2 h2 i n q)) → ∃ m1 ∃ h1 (yi_does A m h J m1 h1 ∧ yi_does B m1 h1 K n q)" (by exi g1 m2 h2))
				(g3 #"(pNat J ∧ pNat K) ∧ k = pAdd J K → (∃ i ∃ m2 ∃ h2 ((finiteNat i ∧ pAdd J i = k) ∧ (yi_does A m h J m2 h2 ∧ yi_does B m2 h2 i n q))) → ∃ m1 ∃ h1 (yi_does A m h J m1 h1 ∧ yi_does B m1 h1 K n q)" (!! opsElim i (!! opsElim m2 (!! opsElim h2 (exp g2)))))
				(g4 #"yi_then A J B m h k n q → ∃ i ∃ m2 ∃ h2 ((finiteNat i ∧ pAdd J i = k) ∧ (yi_does A m h J m2 h2 ∧ yi_does B m2 h2 i n q))" Lid)
				(c1 #"r = pair k (pair n q) → (seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = pAdd J K → r ∈ yi_parted A J B m h → ∃ m1 ∃ h1 (yi_does A m h J m1 h1 ∧ yi_does B m1 h1 K n q)" (by taut n1 n2 q1 l1 g3 g4))
				(q2 #"x = pair i (pair m2 h2) → (x ∈ yi_parted A J B m h ↔ (paLT i J ∧ yi_does A m h i m2 h2) ∨ yi_then A J B m h i m2 h2)" yi_parted_at)
				(q3 #"y = pair j (pair m3 h3) → (y ∈ yi_parted A J B m h ↔ (paLT j J ∧ yi_does A m h j m3 h3) ∨ yi_then A J B m h j m3 h3)" yi_parted_at)
				(t1 #"((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ (j = ms i ∧ yi_then A J B m h i m2 h2)) ∧ (bytes_at (bytes_cat A J B) i a ∧ yq_act a m2 h2 m3 h3) → yi_then A J B m h j m3 h3" yi_then_step)
				(t2 #"(j = ms i ∧ yi_does A m h i m2 h2) ∧ (bytes_at A i a ∧ yq_act a m2 h2 m3 h3) → yi_does A m h j m3 h3" yi_does_step)
				(t3 #"(yi_does A m h j m3 h3 ∧ pNat J) ∧ j = J → yi_then A J B m h j m3 h3" yi_then_start)
				(ca #"seq_of B K seq_univ → word_below J i → (bytes_at (bytes_cat A J B) i a ↔ bytes_at A i a)" seq_catLeftAt)
				(b1 #"bytes_at (bytes_cat A J B) i a ↔ bytes_at A i a ∨ ∃ p (bytes_at B p a ∧ pAdd J p = i)" (!! bytes_catAt p))
				(b2 #"seq_of B K seq_univ → bytes_at B p a → word_below K p ∧ a ∈_class seq_univ" seq_bound)
				(b3 #"word_below K p → pNat p" (word_belowNat Lid))
				(b4 #"(pNat J ∧ pNat p) ∧ pAdd J p = i → pNat i" (by lia))
				(b5 #"seq_of A J seq_univ → bytes_at A i a → word_below J i ∧ a ∈_class seq_univ" seq_bound)
				(b6 #"word_below J i → pNat i" (word_belowNat Lid))
				(b7 #"seq_of A J seq_univ ∧ seq_of B K seq_univ → (bytes_at B p a ∧ pAdd J p = i) → pNat i" (by taut n1 b2 b3 b4))
				(b8 #"seq_of A J seq_univ ∧ seq_of B K seq_univ → (∃ p (bytes_at B p a ∧ pAdd J p = i)) → pNat i" (!! opsElim p b7))
				(b9 #"seq_of A J seq_univ ∧ seq_of B K seq_univ → bytes_at (bytes_cat A J B) i a → pNat i" (by taut b1 b5 b6 b8))
				(w1 #"pNat i → finiteNat i" yi_fin)
				(w2 #"finiteNat i ∧ paLT i J → word_below J i" Lid)
				(l3 #"(pNat J ∧ pNat i) ∧ (paLT i J ∧ j = ms i) → paLT j J ∨ j = J" yi_next)
				(st #"((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ k = pAdd J K) ∧ (((x = pair i (pair m2 h2) ∧ y = pair j (pair m3 h3)) ∧ (j = ms i ∧ x ∈ yi_parted A J B m h)) ∧ (bytes_at (bytes_cat A J B) i a ∧ yq_act a m2 h2 m3 h3)) → y ∈ yi_parted A J B m h"
					(by taut n1 q2 q3 t1 t2 t3 ca b9 w1 w2 l3))
				(!! yi_does_ind z o r x y i j a m2 h2 m3 h3 c0 c1 st)))
		# --Classes of pairs
		(theorem F yi_pairs_at ((M class) (p set) (bound a v set)) #"yi_pairs M → p ∈ M → ∃ a ∃ v p = pair a v" (proof (by inst (yi_pairs M) p)))
		(theorem F yi_pairs_eq ((A B class) (G wff) (bound x y set) (h #"G → (pair x y ∈ A ↔ pair x y ∈ B)")) #"yi_pairs A ∧ yi_pairs B → G → A = B"
			(proof
				(pa #"yi_pairs A → s ∈ A → ∃ x ∃ y s = pair x y" (!! yi_pairs_at x y))
				(pb #"yi_pairs B → s ∈ B → ∃ x ∃ y s = pair x y" (!! yi_pairs_at x y))
				(c1 #"s = pair x y → (s ∈ A ↔ pair x y ∈ A)" (by congr))
				(c2 #"s = pair x y → (s ∈ B ↔ pair x y ∈ B)" (by congr))
				(k1 #"s = pair x y → G → (s ∈ A ↔ s ∈ B)" (by taut c1 c2 h))
				(k2 #"∃ x ∃ y s = pair x y → G → (s ∈ A ↔ s ∈ B)" (!! eex x (!! eex y k1)))
				(e #"(yi_pairs A ∧ yi_pairs B) ∧ G → (s ∈ A ↔ s ∈ B)" (by taut pa pb k2))
				(exp (!! eq_of_mem s e))))
		(theorem F yi_rel_pairs ((bound x y set) (P (wff x y))) #"yi_pairs (relationClass x y P)"
			(proof
				(r #"t ∈_class relationClass x y P → ∃ x ∃ y zOp x y t" (Lsyl (!! eximi x (!! eximi y anl)) (bi1i (!! relationBit x y))))
				(m #"t ∈ relationClass x y P ↔ t ∈_class relationClass x y P" set_mem)
				(e #"zOp x y t → t = pair x y" (bi1i pair_op))
				(e2 #"zOp x y t → ∃ a ∃ v t = pair a v" (by exi e x y))
				(e3 #"∃ x ∃ y zOp x y t → ∃ a ∃ v t = pair a v" (!! eex x (!! eex y e2)))
				(k #"t ∈ relationClass x y P → ∃ a ∃ v t = pair a v" (by taut r m e3))
				(!! ax_gen t k)))
		(theorem F yi_seq_pairs ((S N V class)) #"seq_of S N V → yi_pairs S"
			(proof
				(m #"t ∈ S ↔ t ∈_class S" set_mem)
				(e #"zOp i b t → t = pair i b" (bi1i pair_op))
				(e2 #"zOp i b t → ∃ a ∃ v t = pair a v" (by exi e i b))
				(e3 #"∃ i ∃ b zOp i b t → ∃ a ∃ v t = pair a v" (!! eex i (!! eex b e2)))
				(u #"seq_of S N V → ((((pNat N ∧ ∀ t (t ∈_class S → ∃ i ∃ b zOp i b t)) ∧ ∀ i (word_below N i → ∃ b bytes_at S i b)) ∧ ∀ i ∀ b (bytes_at S i b → word_below N i ∧ b ∈_class V)) ∧ ∀ i ∀ b ∀ c (bytes_at S i b → bytes_at S i c → b =s c))" Lid)
				(r3 #"seq_of S N V → ∀ t (t ∈_class S → ∃ i ∃ b zOp i b t)" (by taut u))
				(r4 #"seq_of S N V → t ∈_class S → ∃ i ∃ b zOp i b t" (by inst r3 t))
				(k #"seq_of S N V → t ∈ S → ∃ a ∃ v t = pair a v" (by taut r4 m e3))
				(!! iald t k)))
		# --Loads
		(theorem F yi_last ((i p set)) #"(pNat i ∧ pNat p) ∧ paLT p (ms i) → paLT p i ∨ p = i"
			(proof
				(a #"(pNat (ms i) ∧ pNat p) ∧ (paLT p (ms i) ∧ q = ms p) → paLT q (ms i) ∨ q = ms i" yi_next)
				(b #"pNat i → pNat (ms i)" (by lia))
				(c1 #"((pNat i ∧ pNat p) ∧ q = ms p) ∧ paLT q (ms i) → paLT p i" (by lia :cert ((0 -1) (1 1))))
				(c2 #"((pNat i ∧ pNat p) ∧ q = ms p) ∧ q = ms i → p = i" (by lia :cert ((1 1) (0 -1))))
				(k #"q = ms p → (pNat i ∧ pNat p) ∧ paLT p (ms i) → paLT p i ∨ p = i" (by taut a b c1 c2))
				(b3 #"∃ q zSucc p q" successorExists)
				(b4 #"zSucc p q → q = ms p" mSuccBridge)
				(ax_mp b3 (!! eex q (Lsyl k b4)))))
		(theorem F yi_below_next ((i j p set)) #"finiteNat i ∧ j = ms i → (word_below j p ↔ word_below i p ∨ p = i)"
			(proof
				(q #"finiteNat i → pNat i" indNatCv)
				(q1 #"finiteNat p → pNat p" indNatCv)
				(a #"word_below j p ↔ finiteNat p ∧ paLT p j" Lbiid)
				(b #"word_below i p ↔ finiteNat p ∧ paLT p i" Lbiid)
				(c1 #"(pNat p ∧ pNat i) ∧ (j = ms i ∧ paLT p i) → paLT p j" (by lia :cert ((1 1) (0 -1))))
				(c2 #"(pNat p ∧ pNat i) ∧ (j = ms i ∧ p = i) → paLT p j" (by lia :cert ((1 1) (0 -1))))
				(c3 #"(pNat i ∧ pNat p) ∧ paLT p (ms i) → paLT p i ∨ p = i" yi_last)
				(c4 #"j = ms i → (paLT p j ↔ paLT p (ms i))" (by congr))
				(c5 #"p = i → (finiteNat p ↔ finiteNat i)" (by subst))
				(by taut q q1 a b c1 c2 c3 c4 c5)))
		# Each action of `W` is one of the kind `T` of the octet that `Z` has at the same place, at the address `P` and on
		(def F local yi_accesses ((T P Z W D A C class) (dummy i a b set)) wff
			#"∀ i ∀ a (bytes_at W i a → ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C))")
		(theorem F yi_accesses_at ((T P Z W D A C class) (i a set) (bound b set))
			#"yi_accesses T P Z W D A C → bytes_at W i a → ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C)"
			(proof (by inst (yi_accesses T P Z W D A C) i a)))
		# The first `J` octets of `Z` are those of the memory from `P` on
		(def F local yi_there ((M P Z J class) (dummy i b c set)) wff #"∀ i ∀ b (word_below J i ∧ bytes_at Z i b → ∃ c (pAdd P i = c ∧ bytes_at M c b))")
		(theorem F yi_there_at ((M P Z J class) (i b set) (bound c set)) #"yi_there M P Z J → word_below J i ∧ bytes_at Z i b → ∃ c (pAdd P i = c ∧ bytes_at M c b)"
			(proof (by inst (yi_there M P Z J) i b)))
		(theorem F yi_there_none ((M P Z class) (j set)) #"j = mz → yi_there M P Z j"
			(proof
				(a #"(pNat i ∧ j = mz) → ¬ paLT i j" (by lia :cert ((0 1))))
				(q #"finiteNat i → pNat i" indNatCv)
				(b #"word_below j i ↔ finiteNat i ∧ paLT i j" Lbiid)
				(k #"j = mz → (word_below j i ∧ bytes_at Z i b1 → ∃ c (pAdd P i = c ∧ bytes_at M c b1))" (by taut a q b))
				(k2 #"j = mz → ∀ i ∀ b1 (word_below j i ∧ bytes_at Z i b1 → ∃ c (pAdd P i = c ∧ bytes_at M c b1))" (!! iald i (!! iald b1 k)))
				k2))
		(theorem F yi_there_more ((M P Z N V class) (i j b c set))
			#"(seq_of Z N V ∧ yi_there M P Z i) ∧ (((finiteNat i ∧ j = ms i) ∧ c = pAdd P i) ∧ (bytes_at Z i b ∧ bytes_at M c b)) → yi_there M P Z j"
			(proof
				(w #"finiteNat i ∧ j = ms i → (word_below j p ↔ word_below i p ∨ p = i)" yi_below_next)
				(o #"yi_there M P Z i → word_below i p ∧ bytes_at Z p e → ∃ f (pAdd P p = f ∧ bytes_at M f e)" (!! yi_there_at f))
				(c1 #"p = i → (bytes_at Z p e ↔ bytes_at Z i e)" (by subst))
				(u #"seq_of Z N V → bytes_at Z i b → bytes_at Z i e → b =s e" seq_unique)
				(c2 #"b = e → (bytes_at M c b ↔ bytes_at M c e)" (by subst))
				(c3 #"b =s e → b = e" (bi2i mSetEq))
				(c4 #"p = i → pAdd P p = pAdd P i" (by congr))
				(c5 #"c = pAdd P i → pAdd P p = pAdd P i → pAdd P p = c" (exp (mEqTrd anr (opsSym anl))))
				(k1 #"((seq_of Z N V ∧ c = pAdd P i) ∧ (bytes_at Z i b ∧ bytes_at M c b)) ∧ (p = i ∧ bytes_at Z p e) → pAdd P p = c ∧ bytes_at M c e" (by taut c1 u c2 c3 c4 c5))
				(k2 #"((seq_of Z N V ∧ c = pAdd P i) ∧ (bytes_at Z i b ∧ bytes_at M c b)) ∧ (p = i ∧ bytes_at Z p e) → ∃ f (pAdd P p = f ∧ bytes_at M f e)" (by exi k1 c))
				(k3 #"(seq_of Z N V ∧ yi_there M P Z i) ∧ (((finiteNat i ∧ j = ms i) ∧ c = pAdd P i) ∧ (bytes_at Z i b ∧ bytes_at M c b)) → (word_below j p ∧ bytes_at Z p e → ∃ f (pAdd P p = f ∧ bytes_at M f e))" (by taut w o k2))
				(k4 #"(seq_of Z N V ∧ yi_there M P Z i) ∧ (((finiteNat i ∧ j = ms i) ∧ c = pAdd P i) ∧ (bytes_at Z i b ∧ bytes_at M c b)) → ∀ p ∀ e (word_below j p ∧ bytes_at Z p e → ∃ f (pAdd P p = f ∧ bytes_at M f e))" (!! iald p (!! iald e k3)))
				k4))
		(theorem F yi_there_all ((M P Z K V class)) #"(seq_of Z K V ∧ yi_there M P Z K) ∧ ym_mapped M P K → bytes_slice M P K = Z"
			(proof
				(s #"bytes_at (bytes_slice M P K) i b ↔ word_below K i ∧ ∃ j (pAdd P i = j ∧ bytes_at M j b)" (by member))
				(z1 #"seq_of Z K V → bytes_at Z i b → word_below K i ∧ b ∈_class V" seq_bound)
				(z2 #"yi_there M P Z K → word_below K i ∧ bytes_at Z i b → ∃ j (pAdd P i = j ∧ bytes_at M j b)" (!! yi_there_at j))
				(z3 #"seq_of Z K V → word_below K i → ∃ e bytes_at Z i e" (!! seq_total e))
				(z4 #"yi_there M P Z K → word_below K i ∧ bytes_at Z i e → ∃ f (pAdd P i = f ∧ bytes_at M f e)" (!! yi_there_at f))
				(m1 #"ym_mapped M P K → word_below K i → value_defined M (pAdd P i)" (by inst (ym_mapped M P K) i))
				(m2 #"pAdd P i = j → (value_defined M (pAdd P i) ↔ value_defined M j)" (by congr))
				(v1 #"value_defined M j → (pair j b ∈ M ↔ value M j = b)" value_at)
				(v2 #"value_defined M j → (pair j e ∈ M ↔ value M j = e)" value_at)
				(p1 #"bytes_at M j b ↔ pair j b ∈ M" xEdge)
				(p2 #"bytes_at M j e ↔ pair j e ∈ M" xEdge)
				(e1 #"value M j = b ∧ value M j = e → b = e" (mEqTrd (opsSym anl) anr))
				(e2 #"b = e → (bytes_at Z i b ↔ bytes_at Z i e)" (by subst))
				(e3 #"pAdd P i = j ∧ pAdd P i = f → j = f" (mEqTrd (opsSym anl) anr))
				(e4 #"j = f → (bytes_at M j e ↔ bytes_at M f e)" (by subst))
				(k1 #"(ym_mapped M P K ∧ word_below K i) ∧ ((pAdd P i = j ∧ bytes_at M j b) ∧ bytes_at Z i e) → pAdd P i = f ∧ bytes_at M f e → bytes_at Z i b" (by taut m1 m2 v1 v2 p1 p2 e1 e2 e3 e4))
				(k2 #"(ym_mapped M P K ∧ word_below K i) ∧ ((pAdd P i = j ∧ bytes_at M j b) ∧ bytes_at Z i e) → (∃ f (pAdd P i = f ∧ bytes_at M f e)) → bytes_at Z i b" (!! opsElim f k1))
				(k3 #"((seq_of Z K V ∧ yi_there M P Z K) ∧ (ym_mapped M P K ∧ word_below K i)) ∧ (pAdd P i = j ∧ bytes_at M j b) → bytes_at Z i e → bytes_at Z i b" (by taut k2 z4))
				(k4 #"((seq_of Z K V ∧ yi_there M P Z K) ∧ (ym_mapped M P K ∧ word_below K i)) ∧ (pAdd P i = j ∧ bytes_at M j b) → (∃ e bytes_at Z i e) → bytes_at Z i b" (!! opsElim e k3))
				(k5 #"(seq_of Z K V ∧ yi_there M P Z K) ∧ (ym_mapped M P K ∧ word_below K i) → pAdd P i = j ∧ bytes_at M j b → bytes_at Z i b" (by taut k4 z3))
				(k6 #"(seq_of Z K V ∧ yi_there M P Z K) ∧ (ym_mapped M P K ∧ word_below K i) → (∃ j (pAdd P i = j ∧ bytes_at M j b)) → bytes_at Z i b" (!! opsElim j k5))
				(k #"(seq_of Z K V ∧ yi_there M P Z K) ∧ ym_mapped M P K → (bytes_at (bytes_slice M P K) i b ↔ bytes_at Z i b)" (by taut s z1 z2 k6))
				(x1 #"bytes_at (bytes_slice M P K) i b ↔ pair i b ∈ bytes_slice M P K" xEdge)
				(x2 #"bytes_at Z i b ↔ pair i b ∈ Z" xEdge)
				(kk #"(seq_of Z K V ∧ yi_there M P Z K) ∧ ym_mapped M P K → (pair i b ∈ bytes_slice M P K ↔ pair i b ∈ Z)" (by taut k x1 x2))
				(r0 #"yi_pairs (relationClass i b (word_below K i ∧ ∃ j (pAdd P i = j ∧ bytes_at M j b)))" (!! yi_rel_pairs i b))
				(r1 #"yi_pairs (bytes_slice M P K)" r0)
				(r2 #"seq_of Z K V → yi_pairs Z" yi_seq_pairs)
				(r #"yi_pairs (bytes_slice M P K) ∧ yi_pairs Z → (seq_of Z K V ∧ yi_there M P Z K) ∧ ym_mapped M P K → bytes_slice M P K = Z" (!! yi_pairs_eq i b kk))
				(by taut r1 r2 r)))
		(def F local yi_loading ((M H P Z class) (dummy z j n q set)) class #"{z | ∃ j ∃ n ∃ q (z = pair j (pair n q) ∧ ((n = M ∧ q = H) ∧ yi_there M P Z j))}")
		(theorem F yi_loading_at ((M H P Z class) (z j n q set)) #"z = pair j (pair n q) → (z ∈ yi_loading M H P Z ↔ (n = M ∧ q = H) ∧ yi_there M P Z j)" (proof (by tuple)))
		(theorem F yi_octet_at ((P T O X D A C class) (p i set)) #"p = pAdd P i → ym_action (ym_label T (ym_octet (pAdd P i)) O X) D A C = ym_action (ym_label T (ym_octet p) O X) D A C"
			(proof
				(s #"p = pAdd P i → pAdd P i = p" Teqcom)
				(c #"pAdd P i = p → ym_action (ym_label T (ym_octet (pAdd P i)) O X) D A C = ym_action (ym_label T (ym_octet p) O X) D A C" (by congr))
				(Lsyl c s)))
		# `p = P + i` for a set p
		(theorem F yi_at_address ((P class) (i set) (Q wff) (bound p set) (h #"p = pAdd P i → Q")) #"pNat P ∧ pNat i → Q"
			(proof
				(a #"pNat P ∧ pNat i → pNat (pAdd P i)" (by lia))
				(b #"pNat (pAdd P i) → ∃ p p = pAdd P i" (Lsyl (!! eximi p anr) Lid))
				(Lsyl (!! eex p h) (Lsyl b a))))
		(theorem F yi_load_one ((D A C P Z W K V class) (m n h q i j a set))
			#"((seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P) ∧ ((j = ms i ∧ yi_there m P Z i) ∧ (bytes_at W i a ∧ yq_act a m h n q)) → (n = m ∧ q = h) ∧ yi_there m P Z j"
			(proof
				(w #"yi_accesses kind_read P Z W D A C → bytes_at W i a → ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C)" (!! yi_accesses_at b))
				(c #"p = pAdd P i → ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C" yi_octet_at)
				(r0 #"a = ym_action (ym_label kind_read (ym_octet p) o b) D A C ∧ yq_act a m h n q → bytes_at m p b ∧ (n = m ∧ q = h)" yi_act_read)
				(r1 #"o = ord_na → ym_action (ym_label kind_read (ym_octet p) o b) D A C = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C" (by congr))
				(r2 #"a = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C → ym_action (ym_label kind_read (ym_octet p) o b) D A C = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C → a = ym_action (ym_label kind_read (ym_octet p) o b) D A C" (exp (mEqTrd anl (opsSym anr))))
				(r3 #"o = ord_na → a = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C ∧ yq_act a m h n q → bytes_at m p b ∧ (n = m ∧ q = h)" (by taut r0 r1 r2))
				(r #"a = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C ∧ yq_act a m h n q → bytes_at m p b ∧ (n = m ∧ q = h)" (ax_mp (yc_nat_set pZeroNat) (!! eex o r3)))
				(t #"a = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C → ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C → a = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C" (exp (mEqTrd anl anr)))
				(s #"(seq_of Z K V ∧ yi_there m P Z i) ∧ (((finiteNat i ∧ j = ms i) ∧ p = pAdd P i) ∧ (bytes_at Z i b ∧ bytes_at m p b)) → yi_there m P Z j" yi_there_more)
				(k1 #"p = pAdd P i → finiteNat i ∧ (((seq_of Z K V ∧ j = ms i) ∧ yi_there m P Z i) ∧ yq_act a m h n q) → bytes_at Z i b ∧ a = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C → (n = m ∧ q = h) ∧ yi_there m P Z j" (by taut c r t s))
				(k2 #"pNat P ∧ pNat i → finiteNat i ∧ (((seq_of Z K V ∧ j = ms i) ∧ yi_there m P Z i) ∧ yq_act a m h n q) → bytes_at Z i b ∧ a = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C → (n = m ∧ q = h) ∧ yi_there m P Z j" (!! yi_at_address p k1))
				(z1 #"seq_of Z K V → bytes_at Z i b → word_below K i ∧ b ∈_class V" seq_bound)
				(z2 #"word_below K i → finiteNat i" (Lsyl anl Lid))
				(z3 #"finiteNat i → pNat i" indNatCv)
				(k3 #"pNat P ∧ (((seq_of Z K V ∧ j = ms i) ∧ yi_there m P Z i) ∧ yq_act a m h n q) → bytes_at Z i b ∧ a = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C → (n = m ∧ q = h) ∧ yi_there m P Z j" (by taut k2 z1 z2 z3))
				(k4 #"pNat P ∧ (((seq_of Z K V ∧ j = ms i) ∧ yi_there m P Z i) ∧ yq_act a m h n q) → (∃ b (bytes_at Z i b ∧ a = ym_action (ym_label kind_read (ym_octet (pAdd P i)) ord_na b) D A C)) → (n = m ∧ q = h) ∧ yi_there m P Z j" (!! opsElim b k3))
				(by taut w k4)))
		(theorem F yi_loads ((D A C P Z W K V class) (m n h q set))
			#"((seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P) ∧ ym_mapped m P K → yi_does W m h K n q → (n = m ∧ q = h) ∧ bytes_slice m P K = Z"
			(proof
				(q0 #"o = pair z (pair m h) → (o ∈ yi_loading m h P Z ↔ (m = m ∧ h = h) ∧ yi_there m P Z z)" yi_loading_at)
				(e1 #"m = m" mEqId)
				(e2 #"h = h" mEqId)
				(t0 #"z = mz → yi_there m P Z z" yi_there_none)
				(c0 #"z = mz ∧ o = pair z (pair m h) → (seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P → o ∈ yi_loading m h P Z" (by taut q0 e1 e2 t0))
				(q1 #"r = pair k (pair n q) → (r ∈ yi_loading m h P Z ↔ (n = m ∧ q = h) ∧ yi_there m P Z k)" yi_loading_at)
				(c1 #"r = pair k (pair n q) → (seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P → r ∈ yi_loading m h P Z → (n = m ∧ q = h) ∧ yi_there m P Z k" (by taut q1))
				(q2 #"x = pair i (pair m2 h2) → (x ∈ yi_loading m h P Z ↔ (m2 = m ∧ h2 = h) ∧ yi_there m P Z i)" yi_loading_at)
				(q3 #"y = pair j (pair m3 h3) → (y ∈ yi_loading m h P Z ↔ (m3 = m ∧ h3 = h) ∧ yi_there m P Z j)" yi_loading_at)
				(s #"((seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P) ∧ ((j = ms i ∧ yi_there m P Z i) ∧ (bytes_at W i a ∧ yq_act a m h m3 h3)) → (m3 = m ∧ h3 = h) ∧ yi_there m P Z j" yi_load_one)
				(c2 #"m2 = m ∧ h2 = h → (yq_act a m2 h2 m3 h3 ↔ yq_act a m h m3 h3)" (by subst))
				(st #"((seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P) ∧ (((x = pair i (pair m2 h2) ∧ y = pair j (pair m3 h3)) ∧ (j = ms i ∧ x ∈ yi_loading m h P Z)) ∧ (bytes_at W i a ∧ yq_act a m2 h2 m3 h3)) → y ∈ yi_loading m h P Z" (by taut q2 q3 s c2))
				(d #"(seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P → yi_does W m h k n q → (n = m ∧ q = h) ∧ yi_there m P Z k" (!! yi_does_ind z o r x y i j a m2 h2 m3 h3 c0 c1 st))
				(e #"k = K → (yi_there m P Z k ↔ yi_there m P Z K)" (by congr))
				(d2 #"k = K → (seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P → yi_does W m h k n q → (n = m ∧ q = h) ∧ yi_there m P Z K" (by taut d e))
				(d3 #"pNat K → (seq_of Z K V ∧ yi_accesses kind_read P Z W D A C) ∧ pNat P → yi_does W m h K n q → (n = m ∧ q = h) ∧ yi_there m P Z K" (!! yi_does_set k d2))
				(n1 #"seq_of Z K V → pNat K" seq_nat)
				(f #"(seq_of Z K V ∧ yi_there m P Z K) ∧ ym_mapped m P K → bytes_slice m P K = Z" yi_there_all)
				(by taut d3 n1 f)))
		# --Stores
		# The memory `N` has at `C` the octet `V` that the first `J` octets of `Z` give it when they are stored from `P` on
		(def F local yi_put ((P Z J class) (c v set) (dummy j set)) wff #"∃ j (word_below J j ∧ (pAdd P j = c ∧ bytes_at Z j v))")
		(theorem F yi_write_at ((M P Z J class) (c v set)) #"bytes_at (seq_write M P Z J) c v ↔ yi_put P Z J c v ∨ (¬ seq_win P J c ∧ bytes_at M c v)"
			(proof
				(a #"bytes_at (seq_write M P Z J) c v ↔ (∃ j (word_below J j ∧ pAdd P j = c ∧ bytes_at Z j v)) ∨ (¬ seq_win P J c ∧ bytes_at M c v)" (!! seq_writeAt j))
				(b #"T. → (word_below J j ∧ pAdd P j = c ∧ bytes_at Z j v ↔ word_below J j ∧ (pAdd P j = c ∧ bytes_at Z j v))" (by taut))
				(b2 #"T. → (∃ j (word_below J j ∧ pAdd P j = c ∧ bytes_at Z j v) ↔ ∃ j (word_below J j ∧ (pAdd P j = c ∧ bytes_at Z j v)))" (!! exeqd j b))
				(b3 #"yi_put P Z J c v ↔ ∃ j (word_below J j ∧ (pAdd P j = c ∧ bytes_at Z j v))" Lbiid)
				(by taut a b2 b3)))
		(theorem F yi_write_pairs ((M P Z J class)) #"yi_pairs (seq_write M P Z J)"
			(proof
				(r0 #"yi_pairs (relationClass i b ((∃ j (word_below J j ∧ pAdd P j = i ∧ bytes_at Z j b)) ∨ (¬ seq_win P J i ∧ bytes_at M i b)))" (!! yi_rel_pairs i b))
				r0))
		# `P` for a place of the first `ms i` is that for one of the first i, or for i
		(theorem F yi_some_next ((bound p set) (i j set) (P (wff p)) (q wff) (c #"p = i → (P ↔ q)") (u #"word_below j i ∧ q → ∃ p (word_below j p ∧ P)"))
			#"finiteNat i ∧ j = ms i → ((∃ p (word_below j p ∧ P)) ↔ (∃ p (word_below i p ∧ P)) ∨ q)"
			(proof
				(w #"finiteNat i ∧ j = ms i → (word_below j p ↔ word_below i p ∨ p = i)" yi_below_next)
				(w2 #"finiteNat i ∧ j = ms i → (word_below j i ↔ word_below i i ∨ i = i)" yi_below_next)
				(w3 #"i = i" mEqId)
				(k1 #"(finiteNat i ∧ j = ms i) ∧ ¬ q → word_below j p ∧ P → word_below i p ∧ P" (by taut w c))
				(k2 #"(finiteNat i ∧ j = ms i) ∧ ¬ q → (∃ p (word_below j p ∧ P)) → ∃ p (word_below i p ∧ P)" (!! eximd p k1))
				(k3 #"finiteNat i ∧ j = ms i → word_below i p ∧ P → word_below j p ∧ P" (by taut w))
				(k4 #"finiteNat i ∧ j = ms i → (∃ p (word_below i p ∧ P)) → ∃ p (word_below j p ∧ P)" (!! eximd p k3))
				(by taut k2 k4 w2 w3 u)))
		(theorem F yi_put_next ((P Z class) (i j c v set)) #"finiteNat i ∧ j = ms i → (yi_put P Z j c v ↔ yi_put P Z i c v ∨ (pAdd P i = c ∧ bytes_at Z i v))"
			(proof
				(e #"p = i → (pAdd P p = c ∧ bytes_at Z p v ↔ pAdd P i = c ∧ bytes_at Z i v)" (by subst))
				(u0 #"word_below j i ∧ (pAdd P i = c ∧ bytes_at Z i v) → word_below j i ∧ (pAdd P i = c ∧ bytes_at Z i v)" Lid)
				(u #"word_below j i ∧ (pAdd P i = c ∧ bytes_at Z i v) → ∃ p (word_below j p ∧ (pAdd P p = c ∧ bytes_at Z p v))" (by exi u0 i))
				(k #"finiteNat i ∧ j = ms i → ((∃ p (word_below j p ∧ (pAdd P p = c ∧ bytes_at Z p v))) ↔ (∃ p (word_below i p ∧ (pAdd P p = c ∧ bytes_at Z p v))) ∨ (pAdd P i = c ∧ bytes_at Z i v))" (!! yi_some_next p e u))
				k))
		(theorem F yi_win_next ((P class) (i j c set)) #"finiteNat i ∧ j = ms i → (seq_win P j c ↔ seq_win P i c ∨ pAdd P i = c)"
			(proof
				(e #"p = i → (pAdd P p = c ↔ pAdd P i = c)" (by subst))
				(u0 #"word_below j i ∧ pAdd P i = c → word_below j i ∧ pAdd P i = c" Lid)
				(u #"word_below j i ∧ pAdd P i = c → ∃ p (word_below j p ∧ pAdd P p = c)" (by exi u0 i))
				(k #"finiteNat i ∧ j = ms i → ((∃ p (word_below j p ∧ pAdd P p = c)) ↔ (∃ p (word_below i p ∧ pAdd P p = c)) ∨ pAdd P i = c)" (!! yi_some_next p e u))
				k))
		(theorem F yi_none_below ((i j set)) #"j = mz → ¬ word_below j i"
			(proof
				(a #"(pNat i ∧ j = mz) → ¬ paLT i j" (by lia :cert ((0 1))))
				(q #"finiteNat i → pNat i" indNatCv)
				(b #"word_below j i ↔ finiteNat i ∧ paLT i j" Lbiid)
				(by taut a q b)))
		(theorem F yi_write_none ((M P Z class) (j set)) #"yi_pairs M → j = mz → seq_write M P Z j = M"
			(proof
				(n #"j = mz → ¬ word_below j i" yi_none_below)
				(a1 #"j = mz → word_below j i ∧ (pAdd P i = c ∧ bytes_at Z i v) → ¬ T." (by taut n))
				(a2 #"j = mz → (∃ i (word_below j i ∧ (pAdd P i = c ∧ bytes_at Z i v))) → ¬ T." (!! opsElim i a1))
				(a3 #"yi_put P Z j c v → ∃ i (word_below j i ∧ (pAdd P i = c ∧ bytes_at Z i v))" Lid)
				(b1 #"j = mz → word_below j i ∧ pAdd P i = c → ¬ T." (by taut n))
				(b2 #"j = mz → (∃ i (word_below j i ∧ pAdd P i = c)) → ¬ T." (!! opsElim i b1))
				(b3 #"seq_win P j c → ∃ i (word_below j i ∧ pAdd P i = c)" Lid)
				(w #"bytes_at (seq_write M P Z j) c v ↔ yi_put P Z j c v ∨ (¬ seq_win P j c ∧ bytes_at M c v)" yi_write_at)
				(x1 #"bytes_at (seq_write M P Z j) c v ↔ pair c v ∈ seq_write M P Z j" xEdge)
				(x2 #"bytes_at M c v ↔ pair c v ∈ M" xEdge)
				(k #"j = mz → (pair c v ∈ seq_write M P Z j ↔ pair c v ∈ M)" (by taut a2 a3 b2 b3 w x1 x2))
				(r #"yi_pairs (seq_write M P Z j) ∧ yi_pairs M → j = mz → seq_write M P Z j = M" (!! yi_pairs_eq c v k))
				(p #"yi_pairs (seq_write M P Z j)" yi_write_pairs)
				(by taut r p)))
		# 1 octet more
		(theorem F yi_write_one ((M class) (p b c v set)) #"pNat p → (bytes_at (seq_write M p (bytes_one b) u1) c v ↔ (p = c ∧ v = b) ∨ (¬ p = c ∧ bytes_at M c v))"
			(proof
				(w #"bytes_at (seq_write M p (bytes_one b) u1) c v ↔ yi_put p (bytes_one b) u1 c v ∨ (¬ seq_win p u1 c ∧ bytes_at M c v)" yi_write_at)
				(o #"word_below u1 i → i = mz" ym_below_one)
				(oo #"bytes_at (bytes_one b) i v ↔ i = mz ∧ v = b" bytes_oneAt)
				(l #"pNat p ∧ i = mz → pAdd p i = p" (by lia :cert ((0 1))))
				(l1 #"i = mz → pNat i" (by lia))
				(l2 #"i = mz → paLT i u1" (by lia :cert ((0 1))))
				(l3 #"pNat i → finiteNat i" yi_fin)
				(l4 #"finiteNat i ∧ paLT i u1 → word_below u1 i" Lid)
				(e1 #"pAdd p i = p ∧ pAdd p i = c → p = c" (mEqTrd (opsSym anl) anr))
				(e2 #"pAdd p i = p ∧ p = c → pAdd p i = c" (mEqTrd anl anr))
				(a1 #"pNat p → word_below u1 i ∧ (pAdd p i = c ∧ bytes_at (bytes_one b) i v) → p = c ∧ v = b" (by taut o oo l e1))
				(a2 #"pNat p → (∃ i (word_below u1 i ∧ (pAdd p i = c ∧ bytes_at (bytes_one b) i v))) → p = c ∧ v = b" (!! opsElim i a1))
				(b1 #"pNat p → word_below u1 i ∧ pAdd p i = c → p = c" (by taut o l e1))
				(b2 #"pNat p → (∃ i (word_below u1 i ∧ pAdd p i = c)) → p = c" (!! opsElim i b1))
				(c1 #"i = mz ∧ (pNat p ∧ (p = c ∧ v = b)) → word_below u1 i ∧ (pAdd p i = c ∧ bytes_at (bytes_one b) i v)" (by taut oo l l1 l2 l3 l4 e2))
				(c2 #"i = mz ∧ (pNat p ∧ (p = c ∧ v = b)) → ∃ j (word_below u1 j ∧ (pAdd p j = c ∧ bytes_at (bytes_one b) j v))" (by exi c1 i))
				(c3 #"pNat p ∧ (p = c ∧ v = b) → ∃ j (word_below u1 j ∧ (pAdd p j = c ∧ bytes_at (bytes_one b) j v))" (ax_mp (yc_nat_set pZeroNat) (!! eex i (exp c2))))
				(d1 #"i = mz ∧ (pNat p ∧ p = c) → word_below u1 i ∧ pAdd p i = c" (by taut l l1 l2 l3 l4 e2))
				(d2 #"i = mz ∧ (pNat p ∧ p = c) → ∃ j (word_below u1 j ∧ pAdd p j = c)" (by exi d1 i))
				(d3 #"pNat p ∧ p = c → ∃ j (word_below u1 j ∧ pAdd p j = c)" (ax_mp (yc_nat_set pZeroNat) (!! eex i (exp d2))))
				(f1 #"yi_put p (bytes_one b) u1 c v ↔ ∃ i (word_below u1 i ∧ (pAdd p i = c ∧ bytes_at (bytes_one b) i v))" Lbiid)
				(f2 #"yi_put p (bytes_one b) u1 c v ↔ ∃ j (word_below u1 j ∧ (pAdd p j = c ∧ bytes_at (bytes_one b) j v))" Lbiid)
				(g1 #"seq_win p u1 c ↔ ∃ i (word_below u1 i ∧ pAdd p i = c)" Lbiid)
				(g2 #"seq_win p u1 c ↔ ∃ j (word_below u1 j ∧ pAdd p j = c)" Lbiid)
				(by taut w a2 b2 c3 d3 f1 f2 g1 g2)))
		(theorem F yi_write_next ((M P Z K V class) (i j p b set))
			#"((seq_of Z K V ∧ pNat P) ∧ (j = ms i ∧ p = pAdd P i)) ∧ bytes_at Z i b → seq_write (seq_write M P Z i) p (bytes_one b) u1 = seq_write M P Z j"
			(proof
				(z1 #"seq_of Z K V → bytes_at Z i b → word_below K i ∧ b ∈_class V" seq_bound)
				(z2 #"word_below K i → finiteNat i" (Lsyl anl Lid))
				(z3 #"finiteNat i → pNat i" indNatCv)
				(z4 #"seq_of Z K V → bytes_at Z i b → bytes_at Z i v → b =s v" seq_unique)
				(z5 #"b =s v → b = v" (bi2i mSetEq))
				(z6 #"b = v → v = b" Teqcom)
				(z7 #"v = b → (bytes_at Z i v ↔ bytes_at Z i b)" (by subst))
				(l0 #"(pNat P ∧ pNat i) ∧ p = pAdd P i → pNat p" (by lia))
				(w1 #"pNat p → (bytes_at (seq_write (seq_write M P Z i) p (bytes_one b) u1) c v ↔ (p = c ∧ v = b) ∨ (¬ p = c ∧ bytes_at (seq_write M P Z i) c v))" yi_write_one)
				(w2 #"bytes_at (seq_write M P Z i) c v ↔ yi_put P Z i c v ∨ (¬ seq_win P i c ∧ bytes_at M c v)" yi_write_at)
				(w3 #"bytes_at (seq_write M P Z j) c v ↔ yi_put P Z j c v ∨ (¬ seq_win P j c ∧ bytes_at M c v)" yi_write_at)
				(n1 #"finiteNat i ∧ j = ms i → (yi_put P Z j c v ↔ yi_put P Z i c v ∨ (pAdd P i = c ∧ bytes_at Z i v))" yi_put_next)
				(n2 #"finiteNat i ∧ j = ms i → (seq_win P j c ↔ seq_win P i c ∨ pAdd P i = c)" yi_win_next)
				(e1 #"p = pAdd P i ∧ pAdd P i = c → p = c" (mEqTrd anl anr))
				(e2 #"p = pAdd P i ∧ p = c → pAdd P i = c" (mEqTrd (opsSym anl) anr))
				(l1 #"(((pNat P ∧ pNat i) ∧ pNat t) ∧ paLT t i) ∧ (pAdd P t = c ∧ pAdd P i = c) → t = i" (by lia :cert ((1 -1) (0 1))))
				(l2 #"pNat t ∧ t = i → ¬ paLT t i" (by lia :cert ((0 -1))))
				(t1 #"word_below i t ↔ finiteNat t ∧ paLT t i" Lbiid)
				(t2 #"finiteNat t → pNat t" indNatCv)
				(u1s #"(pNat P ∧ pNat i) ∧ pAdd P i = c → word_below i t ∧ (pAdd P t = c ∧ bytes_at Z t v) → ¬ T." (by taut l1 l2 t1 t2))
				(u2s #"(pNat P ∧ pNat i) ∧ pAdd P i = c → (∃ t (word_below i t ∧ (pAdd P t = c ∧ bytes_at Z t v))) → ¬ T." (!! opsElim t u1s))
				(u3 #"yi_put P Z i c v → ∃ t (word_below i t ∧ (pAdd P t = c ∧ bytes_at Z t v))" Lid)
				(x1 #"bytes_at (seq_write (seq_write M P Z i) p (bytes_one b) u1) c v ↔ pair c v ∈ seq_write (seq_write M P Z i) p (bytes_one b) u1" xEdge)
				(x2 #"bytes_at (seq_write M P Z j) c v ↔ pair c v ∈ seq_write M P Z j" xEdge)
				(k #"((seq_of Z K V ∧ pNat P) ∧ (j = ms i ∧ p = pAdd P i)) ∧ bytes_at Z i b → (pair c v ∈ seq_write (seq_write M P Z i) p (bytes_one b) u1 ↔ pair c v ∈ seq_write M P Z j)" (by taut z1 z2 z3 z4 z5 z6 z7 l0 w1 w2 w3 n1 n2 e1 e2 u2s u3 x1 x2))
				(r #"yi_pairs (seq_write (seq_write M P Z i) p (bytes_one b) u1) ∧ yi_pairs (seq_write M P Z j) → ((seq_of Z K V ∧ pNat P) ∧ (j = ms i ∧ p = pAdd P i)) ∧ bytes_at Z i b → seq_write (seq_write M P Z i) p (bytes_one b) u1 = seq_write M P Z j" (!! yi_pairs_eq c v k))
				(p1 #"yi_pairs (seq_write (seq_write M P Z i) p (bytes_one b) u1)" yi_write_pairs)
				(p2 #"yi_pairs (seq_write M P Z j)" yi_write_pairs)
				(by taut r p1 p2)))
		(def F local yi_storing ((M H P Z class) (dummy z j n q set)) class #"{z | ∃ j ∃ n ∃ q (z = pair j (pair n q) ∧ (n = seq_write M P Z j ∧ q = H))}")
		(theorem F yi_storing_at ((M H P Z class) (z j n q set)) #"z = pair j (pair n q) → (z ∈ yi_storing M H P Z ↔ n = seq_write M P Z j ∧ q = H)" (proof (by tuple)))
		(theorem F yi_store_one ((M D A C P Z W K V class) (m n h q i j a set))
			#"((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ ((j = ms i ∧ m = seq_write M P Z i) ∧ (bytes_at W i a ∧ yq_act a m h n q)) → n = seq_write M P Z j ∧ q = h"
			(proof
				(w #"yi_accesses kind_write P Z W D A C → bytes_at W i a → ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C)" (!! yi_accesses_at b))
				(c #"p = pAdd P i → ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C" yi_octet_at)
				(r0 #"a = ym_action (ym_label kind_write (ym_octet p) o b) D A C ∧ yq_act a m h n q → n = seq_write m p (bytes_one b) u1 ∧ q = h" (yi_act_write set_is_set))
				(r1 #"o = ord_na → ym_action (ym_label kind_write (ym_octet p) o b) D A C = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C" (by congr))
				(r2 #"a = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C → ym_action (ym_label kind_write (ym_octet p) o b) D A C = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C → a = ym_action (ym_label kind_write (ym_octet p) o b) D A C" (exp (mEqTrd anl (opsSym anr))))
				(r3 #"o = ord_na → a = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C ∧ yq_act a m h n q → n = seq_write m p (bytes_one b) u1 ∧ q = h" (by taut r0 r1 r2))
				(r #"a = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C ∧ yq_act a m h n q → n = seq_write m p (bytes_one b) u1 ∧ q = h" (ax_mp (yc_nat_set pZeroNat) (!! eex o r3)))
				(t #"a = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C → ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C → a = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C" (exp (mEqTrd anl anr)))
				(s #"((seq_of Z K V ∧ pNat P) ∧ (j = ms i ∧ p = pAdd P i)) ∧ bytes_at Z i b → seq_write (seq_write M P Z i) p (bytes_one b) u1 = seq_write M P Z j" yi_write_next)
				(s1 #"m = seq_write M P Z i → seq_write m p (bytes_one b) u1 = seq_write (seq_write M P Z i) p (bytes_one b) u1" (by congr))
				(s2 #"(n = seq_write m p (bytes_one b) u1 ∧ seq_write m p (bytes_one b) u1 = seq_write (seq_write M P Z i) p (bytes_one b) u1) ∧ seq_write (seq_write M P Z i) p (bytes_one b) u1 = seq_write M P Z j → n = seq_write M P Z j" (mEqTrd (mEqTrd anll anlr) anr))
				(k1 #"p = pAdd P i → pNat P ∧ (((seq_of Z K V ∧ j = ms i) ∧ m = seq_write M P Z i) ∧ yq_act a m h n q) → bytes_at Z i b ∧ a = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C → n = seq_write M P Z j ∧ q = h" (by taut c r t s s1 s2))
				(k2 #"pNat P ∧ pNat i → pNat P ∧ (((seq_of Z K V ∧ j = ms i) ∧ m = seq_write M P Z i) ∧ yq_act a m h n q) → bytes_at Z i b ∧ a = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C → n = seq_write M P Z j ∧ q = h" (!! yi_at_address p k1))
				(z1 #"seq_of Z K V → bytes_at Z i b → word_below K i ∧ b ∈_class V" seq_bound)
				(z2 #"word_below K i → finiteNat i" (Lsyl anl Lid))
				(z3 #"finiteNat i → pNat i" indNatCv)
				(k3 #"pNat P ∧ (((seq_of Z K V ∧ j = ms i) ∧ m = seq_write M P Z i) ∧ yq_act a m h n q) → bytes_at Z i b ∧ a = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C → n = seq_write M P Z j ∧ q = h" (by taut k2 z1 z2 z3))
				(k4 #"pNat P ∧ (((seq_of Z K V ∧ j = ms i) ∧ m = seq_write M P Z i) ∧ yq_act a m h n q) → (∃ b (bytes_at Z i b ∧ a = ym_action (ym_label kind_write (ym_octet (pAdd P i)) ord_na b) D A C)) → n = seq_write M P Z j ∧ q = h" (!! opsElim b k3))
				(by taut w k4)))
		(theorem F yi_stores ((D A C P Z W K V class) (m n h q set))
			#"((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ yi_pairs m → yi_does W m h K n q → n = seq_write m P Z K ∧ q = h"
			(proof
				(q0 #"o = pair z (pair m h) → (o ∈ yi_storing m h P Z ↔ m = seq_write m P Z z ∧ h = h)" yi_storing_at)
				(e2 #"h = h" mEqId)
				(t0 #"yi_pairs m → z = mz → seq_write m P Z z = m" yi_write_none)
				(t1 #"seq_write m P Z z = m → m = seq_write m P Z z" Teqcom)
				(c0 #"z = mz ∧ o = pair z (pair m h) → ((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ yi_pairs m → o ∈ yi_storing m h P Z" (by taut q0 e2 t0 t1))
				(q1 #"r = pair k (pair n q) → (r ∈ yi_storing m h P Z ↔ n = seq_write m P Z k ∧ q = h)" yi_storing_at)
				(c1 #"r = pair k (pair n q) → ((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ yi_pairs m → r ∈ yi_storing m h P Z → n = seq_write m P Z k ∧ q = h" (by taut q1))
				(q2 #"x = pair i (pair m2 h2) → (x ∈ yi_storing m h P Z ↔ m2 = seq_write m P Z i ∧ h2 = h)" yi_storing_at)
				(q3 #"y = pair j (pair m3 h3) → (y ∈ yi_storing m h P Z ↔ m3 = seq_write m P Z j ∧ h3 = h)" yi_storing_at)
				(s #"((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ ((j = ms i ∧ m2 = seq_write m P Z i) ∧ (bytes_at W i a ∧ yq_act a m2 h2 m3 h3)) → m3 = seq_write m P Z j ∧ h3 = h2" yi_store_one)
				(c2 #"h3 = h2 ∧ h2 = h → h3 = h" (mEqTrd anl anr))
				(st #"(((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ yi_pairs m) ∧ (((x = pair i (pair m2 h2) ∧ y = pair j (pair m3 h3)) ∧ (j = ms i ∧ x ∈ yi_storing m h P Z)) ∧ (bytes_at W i a ∧ yq_act a m2 h2 m3 h3)) → y ∈ yi_storing m h P Z" (by taut q2 q3 s c2))
				(d #"((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ yi_pairs m → yi_does W m h k n q → n = seq_write m P Z k ∧ q = h" (!! yi_does_ind z o r x y i j a m2 h2 m3 h3 c0 c1 st))
				(e #"k = K → (n = seq_write m P Z k ↔ n = seq_write m P Z K)" (by congr))
				(d2 #"k = K → ((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ yi_pairs m → yi_does W m h k n q → n = seq_write m P Z K ∧ q = h" (by taut d e))
				(d3 #"pNat K → ((seq_of Z K V ∧ yi_accesses kind_write P Z W D A C) ∧ pNat P) ∧ yi_pairs m → yi_does W m h K n q → n = seq_write m P Z K ∧ q = h" (!! yi_does_set k d2))
				(n1 #"seq_of Z K V → pNat K" seq_nat)
				(by taut d3 n1)))
		# --1 and 2 actions
		(theorem F yi_put_one ((P Z K V class) (c v w set)) #"seq_of Z K V ∧ pNat P → yi_put P Z K c v ∧ yi_put P Z K c w → v = w"
			(proof
				(l #"((pNat P ∧ pNat i) ∧ pNat j) ∧ (pAdd P i = c ∧ pAdd P j = c) → i = j" (by lia :cert ((1 -1) (0 1))))
				(q1 #"word_below K i → pNat i" (word_belowNat Lid))
				(q2 #"word_below K j → pNat j" (word_belowNat Lid))
				(cc #"i = j → (bytes_at Z i v ↔ bytes_at Z j v)" (by subst))
				(u #"seq_of Z K V → bytes_at Z j v → bytes_at Z j w → v =s w" seq_unique)
				(e #"v =s w → v = w" (bi2i mSetEq))
				(k1 #"(seq_of Z K V ∧ pNat P) ∧ (word_below K i ∧ (pAdd P i = c ∧ bytes_at Z i v)) → word_below K j ∧ (pAdd P j = c ∧ bytes_at Z j w) → v = w" (by taut l q1 q2 cc u e))
				(k2 #"(seq_of Z K V ∧ pNat P) ∧ (word_below K i ∧ (pAdd P i = c ∧ bytes_at Z i v)) → (∃ j (word_below K j ∧ (pAdd P j = c ∧ bytes_at Z j w))) → v = w" (!! opsElim j k1))
				(k3 #"seq_of Z K V ∧ pNat P → word_below K i ∧ (pAdd P i = c ∧ bytes_at Z i v) → (∃ j (word_below K j ∧ (pAdd P j = c ∧ bytes_at Z j w))) → v = w" (exp k2))
				(k4 #"seq_of Z K V ∧ pNat P → (∃ i (word_below K i ∧ (pAdd P i = c ∧ bytes_at Z i v))) → (∃ j (word_below K j ∧ (pAdd P j = c ∧ bytes_at Z j w))) → v = w" (!! opsElim i k3))
				(d1 #"yi_put P Z K c v → ∃ i (word_below K i ∧ (pAdd P i = c ∧ bytes_at Z i v))" Lid)
				(d2 #"yi_put P Z K c w → ∃ j (word_below K j ∧ (pAdd P j = c ∧ bytes_at Z j w))" Lid)
				(by taut k4 d1 d2)))
		(theorem F yi_put_win ((P Z K class) (c v set)) #"yi_put P Z K c v → seq_win P K c"
			(proof
				(a #"word_below K j ∧ (pAdd P j = c ∧ bytes_at Z j v) → word_below K j ∧ pAdd P j = c" (by taut))
				(b #"∃ j (word_below K j ∧ (pAdd P j = c ∧ bytes_at Z j v)) → ∃ j (word_below K j ∧ pAdd P j = c)" (!! eximi j a))
				b))
		(theorem F yi_env_of ((G class) (H wff) (bound x v w set) (h #"H → pr x v ∈ G ∧ pr x w ∈ G → v = w")) #"H → yi_env G"
			(proof (a #"H → ∀ x ∀ v ∀ w (pr x v ∈ G ∧ pr x w ∈ G → v = w)" (!! iald x (!! iald v (!! iald w h)))) a))
		(theorem F yi_write_env ((M P Z K V class)) #"yi_env M ∧ (seq_of Z K V ∧ pNat P) → yi_env (seq_write M P Z K)"
			(proof
				(w1 #"bytes_at (seq_write M P Z K) c v ↔ yi_put P Z K c v ∨ (¬ seq_win P K c ∧ bytes_at M c v)" yi_write_at)
				(w2 #"bytes_at (seq_write M P Z K) c w ↔ yi_put P Z K c w ∨ (¬ seq_win P K c ∧ bytes_at M c w)" yi_write_at)
				(x1 #"bytes_at (seq_write M P Z K) c v ↔ pr c v ∈ seq_write M P Z K" xEdge)
				(x2 #"bytes_at (seq_write M P Z K) c w ↔ pr c w ∈ seq_write M P Z K" xEdge)
				(y1 #"bytes_at M c v ↔ pr c v ∈ M" xEdge)
				(y2 #"bytes_at M c w ↔ pr c w ∈ M" xEdge)
				(e #"yi_env M → pr c v ∈ M ∧ pr c w ∈ M → v = w" yi_env_at)
				(o #"seq_of Z K V ∧ pNat P → yi_put P Z K c v ∧ yi_put P Z K c w → v = w" yi_put_one)
				(p1 #"yi_put P Z K c v → seq_win P K c" yi_put_win)
				(p2 #"yi_put P Z K c w → seq_win P K c" yi_put_win)
				(k #"yi_env M ∧ (seq_of Z K V ∧ pNat P) → pr c v ∈ seq_write M P Z K ∧ pr c w ∈ seq_write M P Z K → v = w" (by taut w1 w2 x1 x2 y1 y2 e o p1 p2))
				(!! yi_env_of c v w k)))
		# --2 actions
		(def F local yi_second ((R W M H class) (dummy z j n q m h set)) class
			#"{z | ∃ j ∃ n ∃ q (z = pair j (pair n q) ∧ (((j = mz ∧ (n = M ∧ q = H)) ∨ (j = u1 ∧ yq_act R M H n q)) ∨ (j = u2 ∧ ∃ m ∃ h (yq_act R M H m h ∧ yq_act W m h n q))))}")
		(theorem F yi_second_at ((R W M H class) (z j n q set) (bound m h set))
			#"z = pair j (pair n q) → (z ∈ yi_second R W M H ↔ ((j = mz ∧ (n = M ∧ q = H)) ∨ (j = u1 ∧ yq_act R M H n q)) ∨ (j = u2 ∧ ∃ m ∃ h (yq_act R M H m h ∧ yq_act W m h n q)))"
			(proof (by tuple)))
		(theorem F yi_twice ((R W class) (m h n q set) (bound m1 h1 set)) #"yi_does (ym_two R W) m h u2 n q → ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 n q)"
			(proof
				(q0 #"o = pair z (pair m h) → (o ∈ yi_second R W m h ↔ ((z = mz ∧ (m = m ∧ h = h)) ∨ (z = u1 ∧ yq_act R m h m h)) ∨ (z = u2 ∧ ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 m h)))" (!! yi_second_at m1 h1))
				(e1 #"m = m" mEqId)
				(e2 #"h = h" mEqId)
				(c0 #"z = mz ∧ o = pair z (pair m h) → T. → o ∈ yi_second R W m h" (by taut q0 e1 e2))
				(q1 #"r = pair k (pair n q) → (r ∈ yi_second R W m h ↔ ((k = mz ∧ (n = m ∧ q = h)) ∨ (k = u1 ∧ yq_act R m h n q)) ∨ (k = u2 ∧ ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 n q)))" (!! yi_second_at m1 h1))
				(c1 #"r = pair k (pair n q) → T. → r ∈ yi_second R W m h → ((k = mz ∧ (n = m ∧ q = h)) ∨ (k = u1 ∧ yq_act R m h n q)) ∨ (k = u2 ∧ ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 n q))" (by taut q1))
				(q2 #"x = pair i (pair m2 h2) → (x ∈ yi_second R W m h ↔ ((i = mz ∧ (m2 = m ∧ h2 = h)) ∨ (i = u1 ∧ yq_act R m h m2 h2)) ∨ (i = u2 ∧ ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 m2 h2)))" (!! yi_second_at m1 h1))
				(q3 #"y = pair j (pair m3 h3) → (y ∈ yi_second R W m h ↔ ((j = mz ∧ (m3 = m ∧ h3 = h)) ∨ (j = u1 ∧ yq_act R m h m3 h3)) ∨ (j = u2 ∧ ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 m3 h3)))" (!! yi_second_at m1 h1))
				(b #"bytes_at (ym_two R W) i a ↔ (i = mz ∧ a = R) ∨ (i = u1 ∧ a = W)" ym_two_at)
				(d1 #"i = mz → ¬ i = u1" (by lia :cert (lt ((0 1)))))
				(d2 #"i = mz → ¬ i = u2" (by lia :cert (lt ((0 1)))))
				(d3 #"i = u1 → ¬ i = u2" (by lia :cert (lt ((0 1)))))
				(l1 #"i = mz ∧ j = ms i → j = u1" (by lia :cert ((1 1) (0 1))))
				(l2 #"i = u1 ∧ j = ms i → j = u2" (by lia :cert ((1 1) (0 1))))
				(s1 #"a = R ∧ (m2 = m ∧ h2 = h) → (yq_act a m2 h2 m3 h3 ↔ yq_act R m h m3 h3)" (by congr))
				(s2 #"a = W → (yq_act a m2 h2 m3 h3 ↔ yq_act W m2 h2 m3 h3)" (by congr))
				(w0 #"yq_act R m h m2 h2 ∧ yq_act W m2 h2 m3 h3 → yq_act R m h m2 h2 ∧ yq_act W m2 h2 m3 h3" Lid)
				(w #"yq_act R m h m2 h2 ∧ yq_act W m2 h2 m3 h3 → ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 m3 h3)" (by exi w0 m2 h2))
				(st #"T. ∧ (((x = pair i (pair m2 h2) ∧ y = pair j (pair m3 h3)) ∧ (j = ms i ∧ x ∈ yi_second R W m h)) ∧ (bytes_at (ym_two R W) i a ∧ yq_act a m2 h2 m3 h3)) → y ∈ yi_second R W m h" (by taut q2 q3 b d1 d2 d3 l1 l2 s1 s2 w))
				(d #"T. → yi_does (ym_two R W) m h k n q → ((k = mz ∧ (n = m ∧ q = h)) ∨ (k = u1 ∧ yq_act R m h n q)) ∨ (k = u2 ∧ ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 n q))" (!! yi_does_ind z o r x y i j a m2 h2 m3 h3 c0 c1 st))
				(n1 #"k = u2 → ¬ k = mz" (by lia :cert (gt ((0 -1)))))
				(n2 #"k = u2 → ¬ k = u1" (by lia :cert (gt ((0 -1)))))
				(e #"k = u2 → T. → yi_does (ym_two R W) m h k n q → ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 n q)" (by taut d n1 n2))
				(p #"pNat u2 → T. → yi_does (ym_two R W) m h u2 n q → ∃ m1 ∃ h1 (yq_act R m h m1 h1 ∧ yq_act W m1 h1 n q)" (!! yi_does_set k e))
				(ax_mp tru (ax_mp tu2 p))))
		(theorem F yi_act_is ((bound a set) (X class) (P wff) (m h n q set) (hx #"is_set X") (r #"a = X ∧ yq_act a m h n q → P")) #"yq_act X m h n q → P"
			(proof
				(s #"a = X → (yq_act a m h n q ↔ yq_act X m h n q)" (by congr))
				(k #"a = X → yq_act X m h n q → P" (by taut r s))
				(ax_mp hx (!! eex a k))))
		(theorem F yi_io_reads ((D A C O Y class) (m h n q set) (hy #"is_set Y")) #"yq_act (ym_action (ym_label_ex kind_read ym_io O Y) D A C) m h n q → Y = h ∧ (n = m ∧ q = h)"
			(proof
				(r #"a = ym_action (ym_label_ex kind_read ym_io O Y) D A C ∧ yq_act a m h n q → Y = h ∧ (n = m ∧ q = h)" (yi_act_io_read hy))
				(!! yi_act_is a ym_action_set r)))
		(theorem F yi_io_writes ((D A C O Y class) (m h n q set) (hy #"is_set Y")) #"yq_act (ym_action (ym_label_ex kind_write ym_io O Y) D A C) m h n q → n = m ∧ q = Y"
			(proof
				(r #"a = ym_action (ym_label_ex kind_write ym_io O Y) D A C ∧ yq_act a m h n q → n = m ∧ q = Y" (yi_act_io_write hy))
				(!! yi_act_is a ym_action_set r)))
		(theorem F yi_space_reads ((D A C O Y class) (m h n q set) (hy #"is_set Y")) #"yq_act (ym_action (ym_label_ex kind_read ym_space O Y) D A C) m h n q → Y = ym_domain m ∧ (n = m ∧ q = h)"
			(proof
				(r #"a = ym_action (ym_label_ex kind_read ym_space O Y) D A C ∧ yq_act a m h n q → Y = ym_domain m ∧ (n = m ∧ q = h)" (yi_act_space_read hy))
				(!! yi_act_is a ym_action_set r)))
		(theorem F yi_space_writes ((D A C O Y class) (m h n q set) (hy #"is_set Y")) #"yq_act (ym_action (ym_label_ex kind_write ym_space O Y) D A C) m h n q → n = yq_remap m Y ∧ q = h"
			(proof
				(r #"a = ym_action (ym_label_ex kind_write ym_space O Y) D A C ∧ yq_act a m h n q → n = yq_remap m Y ∧ q = h" (yi_act_space_write hy))
				(!! yi_act_is a ym_action_set r)))
		(theorem F yi_emits ((E D C class) (y m h n q set)) #"yi_does (ym_emit y E D C) m h u2 n q → y = h ∧ (n = m ∧ q = pr E h)"
			(proof
				(t #"yi_does (ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class C)) m h u2 n q → ∃ m1 ∃ h1 (yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) m h m1 h1 ∧ yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class C) m1 h1 n q)" (!! yi_twice m1 h1))
				(a #"yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) m h m1 h1 → y = h ∧ (m1 = m ∧ h1 = h)" (yi_io_reads set_is_set))
				(b #"yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class C) m1 h1 n q → n = m1 ∧ q = pr E y" (yi_io_writes ym_pair_set))
				(e1 #"n = m1 ∧ m1 = m → n = m" (mEqTrd anl anr))
				(e2 #"y = h → pr E y = pr E h" (by congr))
				(e3 #"q = pr E y ∧ pr E y = pr E h → q = pr E h" (mEqTrd anl anr))
				(k #"yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) m h m1 h1 ∧ yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr E y)) D empty_class C) m1 h1 n q → y = h ∧ (n = m ∧ q = pr E h)" (by taut a b e1 e2 e3))
				(Lsyl (!! eex m1 (!! eex h1 k)) t)))
		(theorem F yi_spaces ((A B C class) (y z m h n q set)) #"yi_does (ym_two (ym_space_load y A C) (ym_space_store z B C)) m h u2 n q → y = ym_domain m ∧ (n = yq_remap m z ∧ q = h)"
			(proof
				(t #"yi_does (ym_two (ym_space_load y A C) (ym_space_store z B C)) m h u2 n q → ∃ m1 ∃ h1 (yq_act (ym_space_load y A C) m h m1 h1 ∧ yq_act (ym_space_store z B C) m1 h1 n q)" (!! yi_twice m1 h1))
				(a0 #"yq_act (ym_action (ym_label_ex kind_read ym_space ord_acq y) empty_class A C) m h m1 h1 → y = ym_domain m ∧ (m1 = m ∧ h1 = h)" (yi_space_reads set_is_set))
				(a #"yq_act (ym_space_load y A C) m h m1 h1 → y = ym_domain m ∧ (m1 = m ∧ h1 = h)" a0)
				(b0 #"yq_act (ym_action (ym_label_ex kind_write ym_space ord_rel z) empty_class B C) m1 h1 n q → n = yq_remap m1 z ∧ q = h1" (yi_space_writes set_is_set))
				(b #"yq_act (ym_space_store z B C) m1 h1 n q → n = yq_remap m1 z ∧ q = h1" b0)
				(e1 #"m1 = m → yq_remap m1 z = yq_remap m z" (by congr))
				(e2 #"n = yq_remap m1 z ∧ yq_remap m1 z = yq_remap m z → n = yq_remap m z" (mEqTrd anl anr))
				(e3 #"q = h1 ∧ h1 = h → q = h" (mEqTrd anl anr))
				(k #"yq_act (ym_space_load y A C) m h m1 h1 ∧ yq_act (ym_space_store z B C) m1 h1 n q → y = ym_domain m ∧ (n = yq_remap m z ∧ q = h)" (by taut a b e1 e2 e3))
				(Lsyl (!! eex m1 (!! eex h1 k)) t)))
		# --States with a memory and a trace
		(theorem F yi_step_at ((P L class) (x y set) (bound s m h u n j w i q z g d c e v k set))
			#"related (yq_step P L) x y ↔ ∃ s ∃ m ∃ h ∃ u ∃ n ∃ j (((x = pair s (pair m h) ∧ y = pair u (pair n j)) ∧ related (ym_step P L m) s u) ∧ ∃ w ∃ i ∃ q ∃ z (((∃ g ∃ d ∃ c ∃ e ∃ v ∃ k s = ym_state g d c e v i k) ∧ (∃ g ∃ d ∃ c ∃ e ∃ v ∃ k (u = ym_state g d c e w v k ∧ z = pair v (pair n j)))) ∧ (q = pair i (pair m h) ∧ reaches (yq_acts w) q z)))"
			(proof (by member)))
		# A step of the state `s` with `m` and `h` to `u` with `n` and `q`, all of them known
		(def F local yi_moves ((P L class) (s m h i u g d c e t v k n q set) (dummy o r set)) wff
			#"(related (ym_step P L m) s u ∧ u = ym_state g d c e t v k) ∧ ∃ o ∃ r ((o = pair i (pair m h) ∧ r = pair v (pair n q)) ∧ reaches (yq_acts t) o r)")
		(theorem F yi_step_use ((P L class) (Q wff) (x y s g d c e t n k m h set) (bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r set)
				(a #"(y = pair u (pair m2 h2) ∧ (related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → Q"))
			#"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ related (yq_step P L) x y → Q"
			(proof
				(is #"related (yq_step P L) x y ↔ ∃ ss ∃ mm ∃ hh ∃ uu ∃ nn ∃ jj (((x = pair ss (pair mm hh) ∧ y = pair uu (pair nn jj)) ∧ related (ym_step P L mm) ss uu) ∧ ∃ w ∃ i ∃ q ∃ z (((∃ gg ∃ dd ∃ cc ∃ ee ∃ v ∃ kk ss = ym_state gg dd cc ee v i kk) ∧ (∃ gg ∃ dd ∃ cc ∃ ee ∃ v ∃ kk (uu = ym_state gg dd cc ee w v kk ∧ z = pair v (pair nn jj)))) ∧ (q = pair i (pair mm hh) ∧ reaches (yq_acts w) q z)))" (!! yi_step_at ss mm hh uu nn jj w i q z gg dd cc ee v kk))
				(j #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ related (yq_step P L) x y → ∃ ss ∃ mm ∃ hh ∃ uu ∃ nn ∃ jj (((x = pair ss (pair mm hh) ∧ y = pair uu (pair nn jj)) ∧ related (ym_step P L mm) ss uu) ∧ ∃ w ∃ i ∃ q ∃ z (((∃ gg ∃ dd ∃ cc ∃ ee ∃ v ∃ kk ss = ym_state gg dd cc ee v i kk) ∧ (∃ gg ∃ dd ∃ cc ∃ ee ∃ v ∃ kk (uu = ym_state gg dd cc ee w v kk ∧ z = pair v (pair nn jj)))) ∧ (q = pair i (pair mm hh) ∧ reaches (yq_acts w) q z)))" (by taut is))
				(by cases (use j) a)))
		(theorem F yi_body_at ((P L I F G K M H class) (g d c e t n k m h s x set))
			#"yi_body P L I F G K M H → ((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x"
			(proof (by inst (yi_body P L I F G K M H) g k m h d c e t n s x)))
		(theorem F yi_body_of ((bound d c e t n s x set) (P L I F class) (g k m h set) (H wff)
				(a #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x"))
			#"H → yi_body P L I F g k m h"
			(proof
				(c1 #"((g1 = g ∧ k1 = k) ∧ (m1 = m ∧ h1 = h)) → ((((s = ym_state g1 d c e t n k1 ∧ x = pair s (pair m1 h1)) ∧ (((ym_inv s ∧ yi_env g1) ∧ yi_memory m1) ∧ ¬ e = u1))) ↔ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)))" (by subst))
				(b #"H → ((g1 = g ∧ k1 = k) ∧ (m1 = m ∧ h1 = h)) ∧ ((s = ym_state g1 d c e t n k1 ∧ x = pair s (pair m1 h1)) ∧ (((ym_inv s ∧ yi_env g1) ∧ yi_memory m1) ∧ ¬ e = u1)) → yi_from P L I F x" (by taut a c1))
				(l #"H → ∀ g1 ∀ k1 ∀ m1 ∀ h1 ∀ d ∀ c ∀ e ∀ t ∀ n ∀ s ∀ x (((g1 = g ∧ k1 = k) ∧ (m1 = m ∧ h1 = h)) ∧ ((s = ym_state g1 d c e t n k1 ∧ x = pair s (pair m1 h1)) ∧ (((ym_inv s ∧ yi_env g1) ∧ yi_memory m1) ∧ ¬ e = u1)) → yi_from P L I F x)" (!! iald g1 (!! iald k1 (!! iald m1 (!! iald h1 (!! iald d (!! iald c (!! iald e (!! iald t (!! iald n (!! iald s (!! iald x b))))))))))))
				l))
		(theorem F yi_not_wrong ((g d c e t n k s set)) #"s = ym_state g d c e t n k ∧ ym_wrong s → e = u1" (proof (by cases (open ym_wrong))))
		(theorem F yi_goes_none ((bound v a set) (P L G K B A class) (H wff) (nb #"H → ¬ K = yb_jump B a") (ni #"H → ¬ K = yb_jumpInd v a")) #"H → ¬ yi_goes P L G K B A"
			(proof
				(a1 #"H → (K = yb_jumpInd v a ∧ (yb_at G v (yb_code (yb_types A)) w ∧ pr B w ∈ L)) → ¬ T." (by taut ni))
				(a2 #"H → (∃ v ∃ w (K = yb_jumpInd v a ∧ (yb_at G v (yb_code (yb_types A)) w ∧ pr B w ∈ L))) → ¬ T." (!! opsElim v (!! opsElim w a1)))
				(a3 #"H → ((yb_argsOk G a ∧ A = yb_args G a) ∧ ∃ j pr B (pr (yb_types A) j) ∈ P ∧ (K = yb_jump B a ∨ ∃ v ∃ w (K = yb_jumpInd v a ∧ (yb_at G v (yb_code (yb_types A)) w ∧ pr B w ∈ L)))) → ¬ T." (by taut nb a2))
				(a4 #"H → (∃ a ((yb_argsOk G a ∧ A = yb_args G a) ∧ ∃ j pr B (pr (yb_types A) j) ∈ P ∧ (K = yb_jump B a ∨ ∃ v ∃ w (K = yb_jumpInd v a ∧ (yb_at G v (yb_code (yb_types A)) w ∧ pr B w ∈ L))))) → ¬ T." (!! opsElim a a3))
				(a5 #"yi_goes P L G K B A → ∃ a ((yb_argsOk G a ∧ A = yb_args G a) ∧ ∃ j pr B (pr (yb_types A) j) ∈ P ∧ (K = yb_jump B a ∨ ∃ v ∃ w (K = yb_jumpInd v a ∧ (yb_at G v (yb_code (yb_types A)) w ∧ pr B w ∈ L))))" Lid)
				(by taut a4 a5)))
		(theorem F yi_fine_of ((P L I F class) (H wff) (x s g d c e t n k m h set) (bound b a z y set)
				(ff #"H → (((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))))"))
			#"H → yi_fine P L I F x"
			(proof
				(aa #"H → ∃ ss ∃ gg ∃ dd ∃ cc ∃ ee ∃ tt ∃ nn ∃ kk ∃ mm ∃ hh (((x = pair ss (pair mm hh) ∧ ss = ym_state gg dd cc ee tt nn kk) ∧ ((ym_inv ss ∧ yi_env gg) ∧ yi_memory mm)) ∧ ((¬ ym_stuck P L mm ss ∧ ¬ ym_wrong ss) ∧ ∀ b ∀ a (yi_goes P L gg kk b a → pair b (pair a (pair mm hh)) ∈ I) ∧ (kk = mz → ∃ z ∃ y (hh = pr (linux_amd64_exitEvent z) y ∧ pair z (pair mm y) ∈ F))))" (by exi ff s g d c e t n k m h))
				aa))
		(theorem F yi_by ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a set) (P L I F class) (g k m h set) (H wff)
				(nb #"H → ¬ k = yb_jump b a") (ni #"H → ¬ k = yb_jumpInd v a") (nz #"H → ¬ k = mz")
				(some #"H ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) → ∃ u related (ym_step P L m) s u")
				(next #"(H ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"))
			#"H → yi_body P L I F g k m h"
			(proof
				(w #"s = ym_state g d c e t n k ∧ ym_wrong s → e = u1" yi_not_wrong)
				(sk0 #"ym_stuck P L m s → ¬ (∃ u related (ym_step P L m) s u) ∧ ¬ (∃ gx ∃ dx ∃ cx ∃ ex ∃ tx ∃ nx s = ym_state gx dx cx ex tx nx mz)" Lid)
				(sk #"ym_stuck P L m s → ¬ ∃ u related (ym_step P L m) s u" (by taut sk0))
				(go #"H → ¬ yi_goes P L g k b p" (!! yi_goes_none v a nb ni))
				(g0 #"H → yi_goes P L g k b p → pair b (pair p (pair m h)) ∈ I" (by taut go))
				(g1 #"H → ∀ b ∀ p (yi_goes P L g k b p → pair b (pair p (pair m h)) ∈ I)" (!! iald b (!! iald p g0)))
				(f0 #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → (((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ p (yi_goes P L g k b p → pair b (pair p (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))))" (by taut some w sk g1 nz))
				(f #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_fine P L I F x" (!! yi_fine_of b p z y f0))
				(iv #"ym_inv s ∧ related (ym_step P L m) s u → ym_inv u" ym_inv_step)
				(e1 #"g2 = g2" mEqId)
				(e2b #"k2 = k2" mEqId)
				(e3 #"m2 = m2" mEqId)
				(e4 #"h2 = h2" mEqId)
				(e5 #"e2 = e ∧ e2 = u1 → e = u1" (mEqTrd (opsSym anl) anr))
				(b2 #"yi_body P L I F g2 k2 m2 h2 → ((g2 = g2 ∧ k2 = k2) ∧ (m2 = m2 ∧ h2 = h2)) ∧ ((u = ym_state g2 d2 c2 e2 t2 n2 k2 ∧ y = pair u (pair m2 h2)) ∧ (((ym_inv u ∧ yi_env g2) ∧ yi_memory m2) ∧ ¬ e2 = u1)) → yi_from P L I F y" yi_body_at)
				(st #"(y = pair u (pair m2 h2) ∧ (related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F y" (by taut next iv e1 e2b e3 e4 e5 b2))
				(us #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ related (yq_step P L) x y → H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F y" (!! yi_step_use u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r st))
				(inn #"related (yi_inner P L) x y ↔ related (yq_step P L) x y ∧ ¬ yi_jumps x" (by member))
				(n1 #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → related (yi_inner P L) x y → yi_from P L I F y" (by taut us inn))
				(n2b #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → ∀ y (related (yi_inner P L) x y → yi_from P L I F y)" (!! iald y n1))
				(by1 #"yi_fine P L I F x → ∀ y (related (yi_inner P L) x y → yi_from P L I F y) → yi_from P L I F x" (!! yi_from_by y))
				(all #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" (by taut f n2b by1))
				(!! yi_body_of d c e t n s x all)))
		# --The steps of 1 op
		(def F local yi_lets ((P L M G D C E S N X F J U class)) wff
			#"((ym_let_step P L M G D C E S N X F J U ∨ ym_update_step M G D C E S N X F J U) ∨ (ym_mmap_step G D C E S N X F J U ∨ ym_munmap_step G D C E S N X F J U) ∨ (ym_read_step M G D C E S N X F J U ∨ ym_write_step M G D C E S N X F J U))")
		(def F local yi_dos ((M G D C E S N F J U class)) wff
			#"((ym_do_step M G D C E S N F J U ∨ ym_fence_step G D C E S N F J U) ∨ ym_forget_step M G D C E S N F J U)")
		(def F local yi_step_let ((P L M G D C E S N K U class) (dummy x f j set)) wff #"∃ x ∃ f ∃ j (K = yb_let x f j ∧ yi_lets P L M G D C E S N x f j U)")
		(def F local yi_step_do ((M G D C E S N K U class) (dummy f j set)) wff #"∃ f ∃ j (K = yb_do f j ∧ yi_dos M G D C E S N f j U)")
		(def F local yi_step_branch ((G D C E S N K U class) (dummy x i j z set)) wff
			#"∃ x ∃ i ∃ j (K = yb_branch x i j ∧ ∃ z ((yb_at G x (yb_bv u1) u1 ∧ z = i ∨ yb_at G x (yb_bv u1) mz ∧ z = j) ∧ U = ym_state G D (union_class C (ym_deps D x)) E S N z))")
		(def F local yi_step_jump ((P L G D C E S N K U class) (dummy x j a b w set)) wff
			#"∃ a ∃ j (yb_argsOk G a ∧ (∃ b (K = yb_jump b a ∧ pr b (pr (yb_types (yb_args G a)) j) ∈ P ∧ U = ym_state (yb_args G a) (ym_deps_args D a) C E S N j) ∨ ∃ x ∃ w (K = yb_jumpInd x a ∧ (yb_at G x (yb_code (yb_types (yb_args G a))) w ∧ yb_blockAt P L (yb_types (yb_args G a)) w j) ∧ U = ym_state (yb_args G a) (ym_deps_args D a) (union_class C (ym_deps D x)) E S N j)))")
		(def F local yi_step_case ((P L M G D C E S N K U class)) wff
			#"yi_step_let P L M G D C E S N K U ∨ ym_exit_step G D C E S N K U ∨ yi_step_do M G D C E S N K U ∨ yi_step_branch G D C E S N K U ∨ yi_step_jump P L G D C E S N K U")
		(define F (congr-lemmas F '((yi_step_let 11 #true) (yi_step_do 9 #true) (yi_step_branch 8 #true) (yi_step_jump 10 #true) (yi_step_case 11 #true))))
		(theorem F yi_step_is ((P L M class) (s u set) (bound g d c e t n k set))
			#"related (ym_step P L M) s u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u)"
			(proof
				(r #"p = s ∧ q = u → (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k q) ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u))" (by subst))
				(mm #"related (relation p q (∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (p = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k q))) s u ↔ ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k (s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u)" (!! related_relation p q r))
				mm))
		(theorem F yi_step_of ((P L M class) (s u g d c e t n k set)) #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → related (ym_step P L M) s u"
			(proof
				(i #"related (ym_step P L M) s u ↔ ∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 ∃ k1 (s = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ yi_step_case P L M g1 d1 c1 e1 t1 n1 k1 u)" (!! yi_step_is g1 d1 c1 e1 t1 n1 k1))
				(a #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u" Lid)
				(b #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → ∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 ∃ k1 (s = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ yi_step_case P L M g1 d1 c1 e1 t1 n1 k1 u)" (by exi a g d c e t n k))
				(by taut i b)))
		(theorem F yi_case_of ((P L M class) (s u g d c e t n k set)) #"s = ym_state g d c e t n k ∧ related (ym_step P L M) s u → yi_step_case P L M g d c e t n k u"
			(proof
				(i #"related (ym_step P L M) s u ↔ ∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 ∃ k1 (s = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ yi_step_case P L M g1 d1 c1 e1 t1 n1 k1 u)" (!! yi_step_is g1 d1 c1 e1 t1 n1 k1))
				(a #"s = ym_state g d c e t n k ∧ related (ym_step P L M) s u → ∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 ∃ k1 (s = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ yi_step_case P L M g1 d1 c1 e1 t1 n1 k1 u)" (by taut i))
				(by cases (use a))))
		(theorem F yi_lets_of ((P L M class) (u g d c e t n x f j set)) #"yi_step_case P L M g d c e t n (yb_let x f j) u → yi_lets P L M g d c e t n x f j u"
			(proof (by cases (open yi_step_case yi_step_let yi_step_do yi_step_branch yi_step_jump ym_exit_step))))
		(theorem F yi_dos_of ((P L M class) (u g d c e t n f j set)) #"yi_step_case P L M g d c e t n (yb_do f j) u → yi_dos M g d c e t n f j u"
			(proof (by cases (open yi_step_case yi_step_let yi_step_do yi_step_branch yi_step_jump ym_exit_step))))
		(theorem F yi_exit_jump ((P L class) (Q wff) (u g d c e t n x set)) #"yi_step_jump P L g d c e t n (linux_amd64_exit x) u → Q" (proof (by cases (open yi_step_jump))))
		(theorem F yi_exit_branch ((Q wff) (u g d c e t n x set)) #"yi_step_branch g d c e t n (linux_amd64_exit x) u → Q" (proof (by cases (open yi_step_branch))))
		(theorem F yi_exit_of ((P L M class) (u g d c e t n x set)) #"yi_step_case P L M g d c e t n (linux_amd64_exit x) u → ym_exit_step g d c e t n (linux_amd64_exit x) u"
			(proof
				(a #"ym_exit_step g d c e t n (linux_amd64_exit x) u → ym_exit_step g d c e t n (linux_amd64_exit x) u" Lid)
				(b #"yi_step_let P L M g d c e t n (linux_amd64_exit x) u → ym_exit_step g d c e t n (linux_amd64_exit x) u" (by cases (open yi_step_let)))
				(c2 #"yi_step_do M g d c e t n (linux_amd64_exit x) u → ym_exit_step g d c e t n (linux_amd64_exit x) u" (by cases (open yi_step_do)))
				(d2 #"yi_step_branch g d c e t n (linux_amd64_exit x) u → ym_exit_step g d c e t n (linux_amd64_exit x) u" yi_exit_branch)
				(e2 #"yi_step_jump P L g d c e t n (linux_amd64_exit x) u → ym_exit_step g d c e t n (linux_amd64_exit x) u" yi_exit_jump)
				(by taut a b c2 d2 e2 (yi_step_case P L M g d c e t n (linux_amd64_exit x) u))))
		(theorem F yi_let_some ((P L M class) (s g d c e t n x f j set) (bound u set)) #"s = ym_state g d c e t n (yb_let x f j) ∧ ∃ u yi_lets P L M g d c e t n x f j u → ∃ u related (ym_step P L M) s u"
			(proof
				(a #"k = yb_let x f j ∧ yi_lets P L M g d c e t n x f j u → k = yb_let x f j ∧ yi_lets P L M g d c e t n x f j u" Lid)
				(b #"k = yb_let x f j ∧ yi_lets P L M g d c e t n x f j u → ∃ x1 ∃ f1 ∃ j1 (k = yb_let x1 f1 j1 ∧ yi_lets P L M g d c e t n x1 f1 j1 u)" (by exi a x f j))
				(b2 #"k = yb_let x f j ∧ yi_lets P L M g d c e t n x f j u → yi_step_let P L M g d c e t n k u" b)
				(c1 #"k = yb_let x f j → ym_state g d c e t n k = ym_state g d c e t n (yb_let x f j)" (by congr))
				(c2 #"s = ym_state g d c e t n (yb_let x f j) → ym_state g d c e t n k = ym_state g d c e t n (yb_let x f j) → s = ym_state g d c e t n k" (exp (mEqTrd anl (opsSym anr))))
				(o #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → related (ym_step P L M) s u" yi_step_of)
				(k1 #"k = yb_let x f j → s = ym_state g d c e t n (yb_let x f j) ∧ yi_lets P L M g d c e t n x f j u → related (ym_step P L M) s u" (by taut b2 c1 c2 o (yi_step_case P L M g d c e t n k u)))
				(k2 #"s = ym_state g d c e t n (yb_let x f j) ∧ yi_lets P L M g d c e t n x f j u → related (ym_step P L M) s u" (ax_mp ym_pair_set (!! eex k k1)))
				(k3 #"s = ym_state g d c e t n (yb_let x f j) → (∃ u yi_lets P L M g d c e t n x f j u) → ∃ u related (ym_step P L M) s u" (!! eximd u (exp k2)))
				(imp k3)))
		(theorem F yi_do_some ((P L M class) (s g d c e t n f j set) (bound u set)) #"s = ym_state g d c e t n (yb_do f j) ∧ ∃ u yi_dos M g d c e t n f j u → ∃ u related (ym_step P L M) s u"
			(proof
				(a #"k = yb_do f j ∧ yi_dos M g d c e t n f j u → k = yb_do f j ∧ yi_dos M g d c e t n f j u" Lid)
				(b #"k = yb_do f j ∧ yi_dos M g d c e t n f j u → ∃ f1 ∃ j1 (k = yb_do f1 j1 ∧ yi_dos M g d c e t n f1 j1 u)" (by exi a f j))
				(b2 #"k = yb_do f j ∧ yi_dos M g d c e t n f j u → yi_step_do M g d c e t n k u" b)
				(c1 #"k = yb_do f j → ym_state g d c e t n k = ym_state g d c e t n (yb_do f j)" (by congr))
				(c2 #"s = ym_state g d c e t n (yb_do f j) → ym_state g d c e t n k = ym_state g d c e t n (yb_do f j) → s = ym_state g d c e t n k" (exp (mEqTrd anl (opsSym anr))))
				(o #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → related (ym_step P L M) s u" yi_step_of)
				(k1 #"k = yb_do f j → s = ym_state g d c e t n (yb_do f j) ∧ yi_dos M g d c e t n f j u → related (ym_step P L M) s u" (by taut b2 c1 c2 o (yi_step_case P L M g d c e t n k u)))
				(k2 #"s = ym_state g d c e t n (yb_do f j) ∧ yi_dos M g d c e t n f j u → related (ym_step P L M) s u" (ax_mp ym_pair_set (!! eex k k1)))
				(k3 #"s = ym_state g d c e t n (yb_do f j) → (∃ u yi_dos M g d c e t n f j u) → ∃ u related (ym_step P L M) s u" (!! eximd u (exp k2)))
				(imp k3)))
		# --What the op of each kind does
		(theorem F yi_no_update ((T M Y class) (Q wff) (g d c e t n x j u set) (ht #"is_set T") (hy #"is_set Y") (q #"T = u2 → Q")) #"ym_update_step M g d c e t n x (pr T Y) j u → Q"
			(proof (by cases (open ym_update_step) q)))
		(theorem F yi_no_mmap ((T Y class) (Q wff) (g d c e t n x j u set) (ht #"is_set T") (hy #"is_set Y") (q #"T = u4 → Q")) #"ym_mmap_step g d c e t n x (pr T Y) j u → Q"
			(proof (by cases (open ym_mmap_step) q)))
		(theorem F yi_no_munmap ((T Y class) (Q wff) (g d c e t n x j u set) (ht #"is_set T") (hy #"is_set Y") (q #"T = u4 → Q")) #"ym_munmap_step g d c e t n x (pr T Y) j u → Q"
			(proof (by cases (open ym_munmap_step) q)))
		(theorem F yi_no_read ((T M Y class) (Q wff) (g d c e t n x j u set) (ht #"is_set T") (hy #"is_set Y") (q #"T = u4 → Q")) #"ym_read_step M g d c e t n x (pr T Y) j u → Q"
			(proof (by cases (open ym_read_step) q)))
		(theorem F yi_no_write ((T M Y class) (Q wff) (g d c e t n x j u set) (ht #"is_set T") (hy #"is_set Y") (q #"T = u4 → Q")) #"ym_write_step M g d c e t n x (pr T Y) j u → Q"
			(proof (by cases (open ym_write_step) q)))
		(theorem F yi_only_let ((T P L M Y class) (g d c e t n x j u set) (ht #"is_set T") (hy #"is_set Y") (n2 #"¬ T = u2") (n4 #"¬ T = u4"))
			#"yi_lets P L M g d c e t n x (pr T Y) j u → ym_let_step P L M g d c e t n x (pr T Y) j u"
			(proof
				(q2 #"T = u2 → ym_let_step P L M g d c e t n x (pr T Y) j u" (by taut n2))
				(q4 #"T = u4 → ym_let_step P L M g d c e t n x (pr T Y) j u" (by taut n4))
				(b #"ym_update_step M g d c e t n x (pr T Y) j u → ym_let_step P L M g d c e t n x (pr T Y) j u" (yi_no_update ht hy q2))
				(c2 #"ym_mmap_step g d c e t n x (pr T Y) j u → ym_let_step P L M g d c e t n x (pr T Y) j u" (yi_no_mmap ht hy q4))
				(d2 #"ym_munmap_step g d c e t n x (pr T Y) j u → ym_let_step P L M g d c e t n x (pr T Y) j u" (yi_no_munmap ht hy q4))
				(e2 #"ym_read_step M g d c e t n x (pr T Y) j u → ym_let_step P L M g d c e t n x (pr T Y) j u" (yi_no_read ht hy q4))
				(f2 #"ym_write_step M g d c e t n x (pr T Y) j u → ym_let_step P L M g d c e t n x (pr T Y) j u" (yi_no_write ht hy q4))
				(by taut b c2 d2 e2 f2 (yi_lets P L M g d c e t n x (pr T Y) j u))))
		(theorem F yi_set1 () #"is_set u1" (proof (yc_nat_set tu1)))
		(theorem F yi_set2 () #"is_set u2" (proof (yc_nat_set tu2)))
		(theorem F yi_set3 () #"is_set (Tb1 u1)" (proof (yc_nat_set (gd1 tu1))))
		(theorem F yi_set4 () #"is_set u4" (proof (yc_nat_set tu4)))
		(theorem F yi_set0 () #"is_set mz" (proof (yc_nat_set pZeroNat)))
		(theorem F yi_cat_none ((A N class)) #"seq_of A N seq_univ → bytes_cat A N bytes_empty = A"
			(proof
				(c1 #"bytes_at (bytes_cat A N bytes_empty) i b ↔ bytes_at A i b ∨ ∃ j (bytes_at bytes_empty j b ∧ pAdd N j = i)" (!! bytes_catAt j))
				(c2 #"¬ bytes_at bytes_empty j b" bytes_emptyAt)
				(c3 #"bytes_at bytes_empty j b ∧ pAdd N j = i → bytes_at A i b" (by taut c2))
				(c4 #"(∃ j (bytes_at bytes_empty j b ∧ pAdd N j = i)) → bytes_at A i b" (!! eex j c3))
				(c5 #"∀ i ∀ b (bytes_at (bytes_cat A N bytes_empty) i b ↔ bytes_at A i b)" (!! ax_gen i (!! ax_gen b (by taut c1 c4))))
				(z #"seq_of bytes_empty mz seq_univ" seq_emptySeq)
				(k #"seq_of A N seq_univ → seq_of bytes_empty mz seq_univ → seq_of (bytes_cat A N bytes_empty) (pAdd N mz) seq_univ" seq_catSeq)
				(x #"seq_of (bytes_cat A N bytes_empty) (pAdd N mz) seq_univ → seq_of A N seq_univ → ∀ i ∀ b (bytes_at (bytes_cat A N bytes_empty) i b ↔ bytes_at A i b) → bytes_cat A N bytes_empty = A" (!! seq_ext i b))
				(by taut c5 z k x)))
		# The actions behind those that s has already
		(theorem F yi_new ((W K class) (s g d c e t n k t2 n2 m h m2 h2 o r set))
			#"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (seq_of W K seq_univ ∧ (t2 = bytes_cat t n W ∧ n2 = pAdd n K)) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → yi_does W m h K m2 h2"
			(proof
				(i1 #"ym_inv s → s = ym_state g d c e t n k → ym_deps_ok d c t n" ym_inv_at)
				(i2 #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(c1 #"t2 = bytes_cat t n W → (reaches (yq_acts t2) o r ↔ reaches (yq_acts (bytes_cat t n W)) o r)" (by congr))
				(n1 #"n = n" mEqId)
				(q #"((seq_of t n seq_univ ∧ seq_of W K seq_univ) ∧ (n = n ∧ n2 = pAdd n K)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts (bytes_cat t n W)) o r) → yi_does W m h K m2 h2" yi_run)
				(by taut i1 i2 c1 n1 q)))
		(theorem F yi_same ((s g d c e t n k t2 n2 m h m2 h2 o r set))
			#"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (t2 = t ∧ n2 = n) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → m2 = m ∧ h2 = h"
			(proof
				(i1 #"ym_inv s → s = ym_state g d c e t n k → ym_deps_ok d c t n" ym_inv_at)
				(i2 #"ym_deps_ok d c t n → seq_of t n seq_univ ∧ (range_class d ⊆ ym_loads t ∧ c ⊆ ym_loads t)" ym_ok_seq)
				(i3 #"seq_of t n seq_univ → bytes_cat t n bytes_empty = t" yi_cat_none)
				(i7 #"seq_of t n seq_univ → pNat n" seq_nat)
				(i4 #"pNat n → pAdd n mz = n" pAdd0)
				(i5 #"t2 = t ∧ bytes_cat t n bytes_empty = t → t2 = bytes_cat t n bytes_empty" (mEqTrd anl (opsSym anr)))
				(i6 #"pAdd n mz = n ∧ n2 = n → n2 = pAdd n mz" (mEqTrd anr (opsSym anl)))
				(z #"seq_of bytes_empty mz seq_univ" seq_emptySeq)
				(w #"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (seq_of bytes_empty mz seq_univ ∧ (t2 = bytes_cat t n bytes_empty ∧ n2 = pAdd n mz)) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → yi_does bytes_empty m h mz m2 h2" yi_new)
				(a0 #"¬ bytes_at bytes_empty i a" bytes_emptyAt)
				(a1 #"bytes_at bytes_empty i a → ∃ b (bytes_at bytes_empty i b ∧ a = ym_action (ym_label kind_read (ym_octet (pAdd mz i)) ord_na b) mz mz mz)" (by taut a0))
				(a2 #"∀ i ∀ a (bytes_at bytes_empty i a → ∃ b (bytes_at bytes_empty i b ∧ a = ym_action (ym_label kind_read (ym_octet (pAdd mz i)) ord_na b) mz mz mz))" (!! ax_gen i (!! ax_gen a a1)))
				(a3 #"yi_accesses kind_read mz bytes_empty bytes_empty mz mz mz" a2)
				(b0 #"¬ word_below mz i" bytes_noZeroIndex)
				(b1 #"word_below mz i → value_defined m (pAdd mz i)" (by taut b0))
				(b2 #"∀ i (word_below mz i → value_defined m (pAdd mz i))" (!! ax_gen i b1))
				(b3 #"ym_mapped m mz mz" b2)
				(l #"((seq_of bytes_empty mz seq_univ ∧ yi_accesses kind_read mz bytes_empty bytes_empty mz mz mz) ∧ pNat mz) ∧ ym_mapped m mz mz → yi_does bytes_empty m h mz m2 h2 → (m2 = m ∧ h2 = h) ∧ bytes_slice m mz mz = bytes_empty" yi_loads)
				(p0 #"pNat mz" pZeroNat)
				(by taut i1 i2 i3 i4 i7 i5 i6 z w a3 b3 l p0)))
		# --Classes that are sets
		(theorem F yi_one ((bound x y z w set) (p (wff y z)) (q (wff y w)) (c #"w = z → (q ↔ p)") (u #"q ∧ p → z =s w")) #"∃ x ∀ z (p → z =s x)"
			(proof
				(a1 #"q → ∀ z (p → z =s w)" (!! iald z (exp u)))
				(a2 #"x = w → (∀ z (p → z =s x) ↔ ∀ z (p → z =s w))" (!! aleqd z (imeq2d (Lsyl eqeq2 (bi1i mSetEq)))))
				(a3 #"q → ∃ x ∀ z (p → z =s x)" (!! tc_exi x a2 a1))
				(a4 #"(∃ w q) → ∃ x ∀ z (p → z =s x)" (!! eex w a3))
				(b1 #"p → ∃ w q" (!! tc_exi w c Lid))
				(b2 #"¬ (∃ w q) → p → z =s x" (by taut b1))
				(b3 #"¬ (∃ w q) → ∀ z (p → z =s x)" (!! iald z b2))
				(b4 #"¬ (∃ w q) → ∃ x ∀ z (p → z =s x)" (Lsyl (!! iex x) b3))
				(by taut a4 b4)))
		(theorem F yi_range_one ((bound x y z w b c set)) #"∃ x ∀ z ((∃ b y = pair b z) → z =s x)"
			(proof
				(e #"w = z → ((∃ c y = pair c w) ↔ (∃ c y = pair c z))" (by congr))
				(r1 #"c = b → (y = pair c z ↔ y = pair b z)" (by congr))
				(r2 #"y = pair b z → ∃ c y = pair c z" (!! tc_exi c r1 Lid))
				(p1 #"y = pair c w ∧ y = pair b z → w = z" (by cases))
				(s1 #"w = z → z =s w" (Lsyl (bi1i mSetEq) (opsSym Lid)))
				(p2 #"y = pair b z → y = pair c w → z =s w" (by taut p1 s1))
				(p3 #"y = pair b z → (∃ c y = pair c w) → z =s w" (!! opsElim c p2))
				(p4 #"(∃ b y = pair b z) → (∃ c y = pair c w) → z =s w" (!! eex b p3))
				(q1 #"c = b → (y = pair c w ↔ y = pair b w)" (by congr))
				(q2 #"(∃ b y = pair b w) → (∃ c y = pair c w)" (!! eex b (!! tc_exi c q1 Lid)))
				(u #"(∃ b y = pair b w) ∧ (∃ b y = pair b z) → z =s w" (by taut p4 q2))
				(e2 #"w = z → ((∃ b y = pair b w) ↔ (∃ b y = pair b z))" (by congr))
				(!! yi_one x y z w e2 u)))
		(theorem F yi_range_set ((d set)) #"is_set (range_class d)"
			(proof
				(r #"∀ y ∃ x ∀ z ((∃ b y = pair b z) → z =s x) → ∃ x ∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z))" (!! ax_rep x y z))
				(r1 #"∃ x ∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z))" (ax_mp (!! ax_gen y (!! yi_range_one x y z w b c)) r))
				(k0 #"∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z)) → ∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z))" Lid)
				(k1 #"∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z)) → (i ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b i))" (by inst k0 i))
				(m1 #"v ∈ d ↔ v ∈_set d" (bitr set_mem mMember))
				(m2 #"i ∈ x ↔ i ∈_set x" (bitr set_mem mMember))
				(c1 #"v = pair a i → (v ∈ d ↔ pair a i ∈ d)" (by congr))
				(c2 #"b = a → (v = pair b i ↔ v = pair a i)" (by congr))
				(c3 #"v = pair a i → ∃ b v = pair b i" (!! tc_exi b c2 Lid))
				(c4 #"v = pair a i ∧ pair a i ∈ d → v ∈_set d ∧ ∃ b v = pair b i" (by taut c1 c3 m1))
				(m0 #"y ∈ d ↔ y ∈_set d" (bitr set_mem mMember))
				(cc #"y = v → ((y ∈ d ∧ ∃ b y = pair b i) ↔ (v ∈ d ∧ ∃ b v = pair b i))" (by congr))
				(c0 #"y = v → ((y ∈_set d ∧ ∃ b y = pair b i) ↔ (v ∈_set d ∧ ∃ b v = pair b i))" (by taut m0 m1 cc))
				(c5 #"v = pair a i ∧ pair a i ∈ d → ∃ y (y ∈_set d ∧ ∃ b y = pair b i)" (!! tc_exi y c0 c4))
				(c6 #"pair a i ∈ d → ∃ y (y ∈_set d ∧ ∃ b y = pair b i)" (ax_mp ym_pair_set (!! eex v (exp c5))))
				(k2 #"∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z)) → (pair a i ∈ d → i ∈ x)" (by taut k1 c6 m2))
				(k3 #"∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z)) → range_class d ⊆ x" (!! ym_range_sub a i k2))
				(k4 #"is_set x → range_class d ⊆ x → is_set (range_class d)" sub_is_set)
				(k6 #"is_set x" set_is_set)
				(k5 #"∀ z (z ∈_set x ↔ ∃ y (y ∈_set d ∧ ∃ b y = pair b z)) → is_set (range_class d)" (by taut k3 k4 k6))
				(ax_mp r1 (!! eex x k5))))
		(theorem F yi_names_set ((d set) (bound a i r set) (p (wff a))) #"∃ r r = {i | ∃ a (p ∧ pair a i ∈ d)}"
			(proof
				(s #"{i | ∃ a (p ∧ pair a i ∈ d)} ⊆ range_class d" (!! ym_names_range a i))
				(t #"is_set (range_class d) → {i | ∃ a (p ∧ pair a i ∈ d)} ⊆ range_class d → is_set {i | ∃ a (p ∧ pair a i ∈ d)}" sub_is_set)
				(q #"is_set (range_class d)" yi_range_set)
				(k #"is_set {i | ∃ a (p ∧ pair a i ∈ d)}" (by taut s t q))
				k))
		# --Rules from what the op does
		(theorem F yi_set_env ((G V class) (x set)) #"yi_env G → yi_env (yb_set G x V)"
			(proof
				(a #"yi_env G → pr y v ∈ G ∧ pr y w ∈ G → v = w" yi_env_at)
				(q1 #"i = y ∧ z = v → ((i = x ∧ z = V ∨ ¬ i = x ∧ pr i z ∈ G) ↔ (y = x ∧ v = V ∨ ¬ y = x ∧ pr y v ∈ G))" (by congr))
				(q2 #"i = y ∧ z = w → ((i = x ∧ z = V ∨ ¬ i = x ∧ pr i z ∈ G) ↔ (y = x ∧ w = V ∨ ¬ y = x ∧ pr y w ∈ G))" (by congr))
				(m1 #"pr y v ∈ yb_set G x V ↔ (y = x ∧ v = V ∨ ¬ y = x ∧ pr y v ∈ G)" (!! ym_rel_class i z q1))
				(m2 #"pr y w ∈ yb_set G x V ↔ (y = x ∧ w = V ∨ ¬ y = x ∧ pr y w ∈ G)" (!! ym_rel_class i z q2))
				(e #"v = V ∧ w = V → v = w" (mEqTrd anl (opsSym anr)))
				(k #"yi_env G → pr y v ∈ yb_set G x V ∧ pr y w ∈ yb_set G x V → v = w" (by taut a m1 m2 e))
				(!! yi_env_of y v w k)))
		(theorem F yi_state_body ((K class) (s g d c e t n k set)) #"s = ym_state g d c e t n k ∧ k = K → s = ym_state g d c e t n K"
			(proof (c1 #"k = K → ym_state g d c e t n k = ym_state g d c e t n K" (by congr)) (mEqTrd anl (Lsyl c1 anr))))
		(theorem F yi_let_by ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k set) (P L I F class) (g x f j m h set) (H wff)
				(some #"H → ∃ u yi_lets P L m g d c e t n x f j u")
				(next #"(H ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((yi_lets P L m g d c e t n x f j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"))
			#"H → yi_body P L I F g (yb_let x f j) m h"
			(proof
				(nb0 #"k = yb_let x f j ∧ k = yb_jump b a → ¬ T." (by cases))
				(nb #"k = yb_let x f j ∧ H → ¬ k = yb_jump b a" (by taut nb0))
				(ni0 #"k = yb_let x f j ∧ k = yb_jumpInd v a → ¬ T." (by cases))
				(ni #"k = yb_let x f j ∧ H → ¬ k = yb_jumpInd v a" (by taut ni0))
				(nz0 #"k = yb_let x f j ∧ k = mz → ¬ T." (by cases))
				(nz #"k = yb_let x f j ∧ H → ¬ k = mz" (by taut nz0))
				(sb #"s = ym_state g d c e t n k ∧ k = yb_let x f j → s = ym_state g d c e t n (yb_let x f j)" yi_state_body)
				(so #"s = ym_state g d c e t n (yb_let x f j) ∧ ∃ u yi_lets P L m g d c e t n x f j u → ∃ u related (ym_step P L m) s u" (!! yi_let_some u))
				(s2 #"(k = yb_let x f j ∧ H) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) → ∃ u related (ym_step P L m) s u" (by taut sb so some))
				(co #"s = ym_state g d c e t n k ∧ related (ym_step P L m) s u → yi_step_case P L m g d c e t n k u" yi_case_of)
				(cc #"k = yb_let x f j → (yi_step_case P L m g d c e t n k u ↔ yi_step_case P L m g d c e t n (yb_let x f j) u)" (by congr))
				(lo #"yi_step_case P L m g d c e t n (yb_let x f j) u → yi_lets P L m g d c e t n x f j u" yi_lets_of)
				(n2b #"((k = yb_let x f j ∧ H) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut co cc lo next))
				(z #"k = yb_let x f j ∧ H → yi_body P L I F g k m h" (!! yi_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a nb ni nz s2 n2b))
				(z2 #"k = yb_let x f j → (yi_body P L I F g k m h ↔ yi_body P L I F g (yb_let x f j) m h)" (by congr))
				(z3 #"k = yb_let x f j → H → yi_body P L I F g (yb_let x f j) m h" (by taut z z2))
				(ax_mp ym_pair_set (!! eex k z3))))
		(theorem F yi_do_by ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k set) (P L I F class) (g f j m h set) (H wff)
				(some #"H → ∃ u yi_dos m g d c e t n f j u")
				(next #"(H ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((yi_dos m g d c e t n f j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"))
			#"H → yi_body P L I F g (yb_do f j) m h"
			(proof
				(nb0 #"k = yb_do f j ∧ k = yb_jump b a → ¬ T." (by cases))
				(nb #"k = yb_do f j ∧ H → ¬ k = yb_jump b a" (by taut nb0))
				(ni0 #"k = yb_do f j ∧ k = yb_jumpInd v a → ¬ T." (by cases))
				(ni #"k = yb_do f j ∧ H → ¬ k = yb_jumpInd v a" (by taut ni0))
				(nz0 #"k = yb_do f j ∧ k = mz → ¬ T." (by cases))
				(nz #"k = yb_do f j ∧ H → ¬ k = mz" (by taut nz0))
				(sb #"s = ym_state g d c e t n k ∧ k = yb_do f j → s = ym_state g d c e t n (yb_do f j)" yi_state_body)
				(so #"s = ym_state g d c e t n (yb_do f j) ∧ ∃ u yi_dos m g d c e t n f j u → ∃ u related (ym_step P L m) s u" (!! yi_do_some u))
				(s2 #"(k = yb_do f j ∧ H) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) → ∃ u related (ym_step P L m) s u" (by taut sb so some))
				(co #"s = ym_state g d c e t n k ∧ related (ym_step P L m) s u → yi_step_case P L m g d c e t n k u" yi_case_of)
				(cc #"k = yb_do f j → (yi_step_case P L m g d c e t n k u ↔ yi_step_case P L m g d c e t n (yb_do f j) u)" (by congr))
				(lo #"yi_step_case P L m g d c e t n (yb_do f j) u → yi_dos m g d c e t n f j u" yi_dos_of)
				(n2b #"((k = yb_do f j ∧ H) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut co cc lo next))
				(z #"k = yb_do f j ∧ H → yi_body P L I F g k m h" (!! yi_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a nb ni nz s2 n2b))
				(z2 #"k = yb_do f j → (yi_body P L I F g k m h ↔ yi_body P L I F g (yb_do f j) m h)" (by congr))
				(z3 #"k = yb_do f j → H → yi_body P L I F g (yb_do f j) m h" (by taut z z2))
				(ax_mp ym_pair_set (!! eex k z3))))
		# An op without actions gives a v with the property R
		(theorem F yi_pure_by ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k y set) (P L I F class) (g x f j m h set) (H wff) (R (wff y))
				(some #"H → ∃ u yi_lets P L m g d c e t n x f j u")
				(way #"H → yi_lets P L m g d c e t n x f j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ∃ y (R ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))")
				(body #"H → R → yi_body P L I F (yb_set g x y) j m h"))
			#"H → yi_body P L I F g (yb_let x f j) m h"
			(proof
				(sa #"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (t2 = t ∧ n2 = n) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → m2 = m ∧ h2 = h" yi_same)
				(en #"yi_env g → yi_env (yb_set g x y)" yi_set_env)
				(c1 #"g2 = yb_set g x y → (yi_env g2 ↔ yi_env (yb_set g x y))" (by congr))
				(c2b #"m2 = m → (yi_memory m2 ↔ yi_memory m)" (by congr))
				(c3 #"((g2 = yb_set g x y ∧ k2 = j) ∧ (m2 = m ∧ h2 = h)) → (yi_body P L I F g2 k2 m2 h2 ↔ yi_body P L I F (yb_set g x y) j m h)" (by congr))
				(k1 #"(H ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → (R ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut sa en c1 c2b c3 body))
				(k2b #"(H ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → (∃ y (R ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (!! opsElim y k1))
				(!! yi_let_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k some (by taut way k2b))))
		# --Ops without actions
		(theorem F yi_made ((bound u set) (T class) (G wff) (P (wff u)) (s #"is_set T") (h #"u = T → G → P")) #"G → ∃ u P"
			(proof
				(x #"∃ u u = T" s)
				(a #"G → u = T → P" (by taut h))
				(b #"G → (∃ u u = T) → ∃ u P" (!! eximd u a))
				(by taut x b)))
		(theorem F yi_pure_some ((P L M F class) (g d c e t n x j y r set) (bound u set)) #"ym_pure P L F g d y r → ∃ u yi_lets P L M g d c e t n x F j u"
			(proof
				(a #"u = ym_state (yb_set g x y) (ym_deps_set d x r) c e t n j ∧ ym_pure P L F g d y r → ym_let_step P L M g d c e t n x F j u" (by builds (open ym_let_step)))
				(b #"u = ym_state (yb_set g x y) (ym_deps_set d x r) c e t n j → ym_pure P L F g d y r → yi_lets P L M g d c e t n x F j u" (by taut a (yi_lets P L M g d c e t n x F j u)))
				(!! yi_made u ym_pair_set b)))
		(theorem F yi_const_some ((P L M class) (g d c e t n x j k w set) (bound u set)) #"yb_bits k w → ∃ u yi_lets P L M g d c e t n x (yb_const k w) j u"
			(proof
				(a #"(y = pr (yb_bv k) w ∧ r = empty_class) ∧ yb_bits k w → ym_pure P L (yb_const k w) g d y r" (by builds (open ym_pure)))
				(s #"ym_pure P L (yb_const k w) g d y r → ∃ u yi_lets P L M g d c e t n x (yb_const k w) j u" (!! yi_pure_some u))
				(b #"r = empty_class → y = pr (yb_bv k) w → yb_bits k w → ∃ u yi_lets P L M g d c e t n x (yb_const k w) j u" (by taut a s))
				(b2 #"y = pr (yb_bv k) w → yb_bits k w → ∃ u yi_lets P L M g d c e t n x (yb_const k w) j u" (ax_mp empty_is_set (!! eex r b)))
				(ax_mp ym_pair_set (!! eex y b2))))
		(theorem F yi_addr_some ((P L M class) (g d c e t n x j b s k w set) (bound u set)) #"pr b (pr s k) ∈ P ∧ pr b w ∈ L → ∃ u yi_lets P L M g d c e t n x (yb_addr b) j u"
			(proof
				(a #"(y = pr (yb_code s) w ∧ r = empty_class) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L) → ym_pure P L (yb_addr b) g d y r" (by builds (open ym_pure)))
				(s1 #"ym_pure P L (yb_addr b) g d y r → ∃ u yi_lets P L M g d c e t n x (yb_addr b) j u" (!! yi_pure_some u))
				(b1 #"r = empty_class → y = pr (yb_code s) w → pr b (pr s k) ∈ P ∧ pr b w ∈ L → ∃ u yi_lets P L M g d c e t n x (yb_addr b) j u" (by taut a s1))
				(b2 #"y = pr (yb_code s) w → pr b (pr s k) ∈ P ∧ pr b w ∈ L → ∃ u yi_lets P L M g d c e t n x (yb_addr b) j u" (ax_mp empty_is_set (!! eex r b1)))
				(ax_mp ym_pair_set (!! eex y b2))))
		(theorem F yi_pure_is ((P L F G D V R class) (bound n x b s k w i a set)) #"ym_pure P L F G D V R ↔ (∃ n ∃ x (F = yb_const n x ∧ (yb_bits n x ∧ V = pr (yb_bv n) x)) ∧ R = empty_class) ∨
    (∃ b ∃ s ∃ k ∃ w (F = yb_addr b ∧ ((pr b (pr s k) ∈ P ∧ pr b w ∈ L) ∧ V = pr (yb_code s) w)) ∧ R = empty_class) ∨
    (yb_int F G V ∧ R = {i | ∃ a (ym_int_name F a ∧ pair a i ∈ D)}) ∨
    (code_ptr_op P L F G V ∧ R = {i | ∃ a (ym_ptr_name F a ∧ pair a i ∈ D)})" (proof Lbiid))
		(theorem F yi_pure_int_of ((P L F G D V R class) (bound i a set)) #"R = {i | ∃ a (ym_int_name F a ∧ pair a i ∈ D)} ∧ yb_int F G V → ym_pure P L F G D V R"
			(proof (pd #"ym_pure P L F G D V R <-> E. n E. x (F = yb_const n x /\ (yb_bits n x /\ V = pr (yb_bv n) x)) /\ R = empty_class \/ E. b E. s E. k E. w (F = yb_addr b /\ (pr b (pr s k) e. P /\ pr b w e. L /\ V = pr (yb_code s) w)) /\ R = empty_class \/ yb_int F G V /\ R = {i | E. a (ym_int_name F a /\ pair a i e. D)} \/ code_ptr_op P L F G V /\ R = {i | E. a (ym_ptr_name F a /\ pair a i e. D)}" (! yi_pure_is P L F G D V R n x b s k w i a)) (by taut pd)))
		(theorem F yi_pure_ptr_of ((P L F G D V R class) (bound i a set)) #"R = {i | ∃ a (ym_ptr_name F a ∧ pair a i ∈ D)} ∧ code_ptr_op P L F G V → ym_pure P L F G D V R"
			(proof (pd #"ym_pure P L F G D V R <-> E. n E. x (F = yb_const n x /\ (yb_bits n x /\ V = pr (yb_bv n) x)) /\ R = empty_class \/ E. b E. s E. k E. w (F = yb_addr b /\ (pr b (pr s k) e. P /\ pr b w e. L /\ V = pr (yb_code s) w)) /\ R = empty_class \/ yb_int F G V /\ R = {i | E. a (ym_int_name F a /\ pair a i e. D)} \/ code_ptr_op P L F G V /\ R = {i | E. a (ym_ptr_name F a /\ pair a i e. D)}" (! yi_pure_is P L F G D V R n x b s k w i a)) (by taut pd)))
		(theorem F yi_int_some ((P L M class) (g d c e t n x f j v set) (bound u set)) #"yb_int f g v → ∃ u yi_lets P L M g d c e t n x f j u"
			(proof
				(a0 #"r = {i | ∃ a (ym_int_name f a ∧ pair a i ∈ d)} ∧ yb_int f g v → ym_pure P L f g d v r" (!! yi_pure_int_of i a))
				(s1 #"ym_pure P L f g d v r → ∃ u yi_lets P L M g d c e t n x f j u" (!! yi_pure_some u))
				(b1 #"r = {i | ∃ a (ym_int_name f a ∧ pair a i ∈ d)} → yb_int f g v → ∃ u yi_lets P L M g d c e t n x f j u" (by taut a0 s1))
				(ax_mp (!! yi_names_set a i r) (!! eex r b1))))
		(theorem F yi_ptr_some ((P L M class) (g d c e t n x f j v set) (bound u set)) #"code_ptr_op P L f g v → ∃ u yi_lets P L M g d c e t n x f j u"
			(proof
				(a0 #"r = {i | ∃ a (ym_ptr_name f a ∧ pair a i ∈ d)} ∧ code_ptr_op P L f g v → ym_pure P L f g d v r" (!! yi_pure_ptr_of i a))
				(s1 #"ym_pure P L f g d v r → ∃ u yi_lets P L M g d c e t n x f j u" (!! yi_pure_some u))
				(b1 #"r = {i | ∃ a (ym_ptr_name f a ∧ pair a i ∈ d)} → code_ptr_op P L f g v → ∃ u yi_lets P L M g d c e t n x f j u" (by taut a0 s1))
				(ax_mp (!! yi_names_set a i r) (!! eex r b1))))
		(theorem F yi_head_int2 ((T Y class) (g n z set) (hs #"is_set T") (hy #"is_set Y")) #"yb_int2 (pr T Y) g n z → T = u1" (proof (by cases (open yb_int2))))
		(theorem F yi_head_int1 ((T Y class) (g n z set) (hs #"is_set T") (hy #"is_set Y")) #"yb_int1 (pr T Y) g n z → T = u1" (proof (by cases (open yb_int1))))
		(theorem F yi_head_wide2 ((T Y class) (g n z set) (hs #"is_set T") (hy #"is_set Y")) #"yb_wide2 (pr T Y) g n z → T = u1" (proof (by cases (open yb_wide2))))
		(theorem F yi_head_wide1 ((T Y class) (g n z set) (hs #"is_set T") (hy #"is_set Y")) #"yb_wide1 (pr T Y) g n z → T = u1" (proof (by cases (open yb_wide1))))
		(theorem F yi_head_int ((T Y class) (g v set) (hs #"is_set T") (hy #"is_set Y")) #"yb_int (pr T Y) g v → T = u1"
			(proof
				(a1 #"yb_int2 (pr T Y) g n z → T = u1" (yi_head_int2 hs hy))
				(a2 #"yb_int1 (pr T Y) g n z → T = u1" (yi_head_int1 hs hy))
				(a3 #"yb_wide2 (pr T Y) g n z → T = u1" (yi_head_wide2 hs hy))
				(a4 #"yb_wide1 (pr T Y) g n z → T = u1" (yi_head_wide1 hs hy))
				(by cases (open yb_int) a1 a2 a3 a4)))
		(theorem F yi_head_ptr ((T P L Y class) (g v set) (hs #"is_set T") (hy #"is_set Y")) #"code_ptr_op P L (pr T Y) g v → T = Tb1 u1" (proof (by cases (open code_ptr_op))))
		(theorem F yi_head_false ((T P L Y class) (g v set) (hs #"is_set T") (hy #"is_set Y")) #"ym_false P L (pr T Y) g v → T = u1 ∨ T = Tb1 u1"
			(proof
				(a1 #"T = u1 → T = u1 ∨ T = Tb1 u1" orl)
				(a2 #"T = Tb1 u1 → T = u1 ∨ T = Tb1 u1" orr)
				(by cases (open ym_false) a1 a2)))
		# The steps of an op that is no load
		(theorem F yi_way ((T Y P L M class) (u g d c e t n x j g2 d2 c2 e2 t2 n2 k2 set) (bound v r set) (Q wff) (hs #"is_set T") (hy #"is_set Y") (nl #"¬ T = u2")
				(h #"ym_pure P L (pr T Y) g d v r ∧ (((g2 = yb_set g x v ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q") (f #"ym_false P L (pr T Y) g v → Q"))
			#"ym_let_step P L M g d c e t n x (pr T Y) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof (l #"T = u2 → Q" (by taut nl)) (by cases (open ym_let_step) h f l)))
		(theorem F yi_ne01 () #"¬ mz = u1" (proof (a #"mz = u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne02 () #"¬ mz = u2" (proof (a #"mz = u2 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne12 () #"¬ u1 = u2" (proof (a #"u1 = u2 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne13 () #"¬ u1 = Tb1 u1" (proof (a #"u1 = Tb1 u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne03 () #"¬ mz = Tb1 u1" (proof (a #"mz = Tb1 u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne31 () #"¬ Tb1 u1 = u1" (proof (a #"Tb1 u1 = u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne32 () #"¬ Tb1 u1 = u2" (proof (a #"Tb1 u1 = u2 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_pure_const ((P L class) (g d v r k w set)) #"ym_pure P L (yb_const k w) g d v r → v = pr (yb_bv k) w"
			(proof
				(a0 #"yb_int (pr mz (pr mz (pr k w))) g v → mz = u1" (yi_head_int yi_set0 ym_pair_set))
				(b0 #"code_ptr_op P L (pr mz (pr mz (pr k w))) g v → mz = Tb1 u1" (yi_head_ptr yi_set0 ym_pair_set))
				(n1 #"¬ mz = u1" yi_ne01)
				(n2 #"¬ mz = Tb1 u1" yi_ne03)
				(a1 #"yb_int (pr mz (pr mz (pr k w))) g v → v = pr (yb_bv k) w" (by taut a0 n1))
				(b1 #"code_ptr_op P L (pr mz (pr mz (pr k w))) g v → v = pr (yb_bv k) w" (by taut b0 n2))
				(a2 #"yb_int (yb_const k w) g v → v = pr (yb_bv k) w" a1)
				(b2 #"code_ptr_op P L (yb_const k w) g v → v = pr (yb_bv k) w" b1)
				(by cases (open ym_pure) a2 b2)))
		(theorem F yi_pure_addr ((P L class) (g d v r b set) (bound s k w set) (Q wff) (h #"(pr b (pr s k) ∈ P ∧ pr b w ∈ L) ∧ v = pr (yb_code s) w → Q")) #"ym_pure P L (yb_addr b) g d v r → Q"
			(proof
				(a0 #"yb_int (pr mz (pr u1 b)) g v → mz = u1" (yi_head_int yi_set0 ym_pair_set))
				(b0 #"code_ptr_op P L (pr mz (pr u1 b)) g v → mz = Tb1 u1" (yi_head_ptr yi_set0 ym_pair_set))
				(n1 #"¬ mz = u1" yi_ne01)
				(n2 #"¬ mz = Tb1 u1" yi_ne03)
				(a1 #"yb_int (pr mz (pr u1 b)) g v → Q" (by taut a0 n1))
				(b1 #"code_ptr_op P L (pr mz (pr u1 b)) g v → Q" (by taut b0 n2))
				(a2 #"yb_int (yb_addr b) g v → Q" a1)
				(b2 #"code_ptr_op P L (yb_addr b) g v → Q" b1)
				(by cases (open ym_pure) a2 b2 h)))
		(theorem F yi_pure_int ((P L Y class) (g d v r set) (hy #"is_set Y")) #"ym_pure P L (pr u1 Y) g d v r → yb_int (pr u1 Y) g v"
			(proof
				(b0 #"code_ptr_op P L (pr u1 Y) g v → u1 = Tb1 u1" (yi_head_ptr yi_set1 hy))
				(n2 #"¬ u1 = Tb1 u1" yi_ne13)
				(b1 #"code_ptr_op P L (pr u1 Y) g v → yb_int (pr u1 Y) g v" (by taut b0 n2))
				(i #"yb_int (pr u1 Y) g v → yb_int (pr u1 Y) g v" Lid)
				(by cases (open ym_pure) b1 i)))
		(theorem F yi_pure_ptr ((P L Y class) (g d v r set) (hy #"is_set Y")) #"ym_pure P L (pr (Tb1 u1) Y) g d v r → code_ptr_op P L (pr (Tb1 u1) Y) g v"
			(proof
				(b0 #"yb_int (pr (Tb1 u1) Y) g v → Tb1 u1 = u1" (yi_head_int yi_set3 hy))
				(n2 #"¬ Tb1 u1 = u1" yi_ne31)
				(b1 #"yb_int (pr (Tb1 u1) Y) g v → code_ptr_op P L (pr (Tb1 u1) Y) g v" (by taut b0 n2))
				(i #"code_ptr_op P L (pr (Tb1 u1) Y) g v → code_ptr_op P L (pr (Tb1 u1) Y) g v" Lid)
				(by cases (open ym_pure) b1 i)))
		(theorem F yi_pure_word ((P L class) (g d v r a set) (bound s w set) (Q wff) (h #"yb_at g a (yb_code s) w ∧ v = pr (yb_bv u40) w → Q")) #"ym_pure P L (code_ptr_word a) g d v r → Q"
			(proof
				(o1 #"ym_pure P L (pr (Tb1 u1) (pr mz a)) g d v r → code_ptr_op P L (pr (Tb1 u1) (pr mz a)) g v" (yi_pure_ptr ym_pair_set))
				(o2 #"ym_pure P L (code_ptr_word a) g d v r → code_ptr_op P L (code_ptr_word a) g v" o1)
				(o3 #"code_ptr_op P L (code_ptr_word a) g v → Q" (by cases (open code_ptr_op) h))
				(by taut o2 o3)))
		(theorem F yi_pure_code ((P L class) (g d v r s a set) (bound w k set) (Q wff) (h #"yb_at g a (yb_bv u40) w ∧ v = pr (yb_code s) w → Q")) #"ym_pure P L (code_ptr_code s a) g d v r → Q"
			(proof
				(o1 #"ym_pure P L (pr (Tb1 u1) (pr u1 (pr s a))) g d v r → code_ptr_op P L (pr (Tb1 u1) (pr u1 (pr s a))) g v" (yi_pure_ptr ym_pair_set))
				(o2 #"ym_pure P L (code_ptr_code s a) g d v r → code_ptr_op P L (code_ptr_code s a) g v" o1)
				(o3 #"code_ptr_op P L (code_ptr_code s a) g v → Q" (by cases (open code_ptr_op) h))
				(by taut o2 o3)))
		(theorem F yi_false_is ((P L F G V class) (bound a b w x y z s k v set))
			#"ym_false P L F G V → ∃ a ∃ b ∃ w ∃ x ∃ y ∃ z ((F = yb_divu a b ∨ F = yb_remu a b ∨ (yb_wide w ∧ (F = yb_divs a b ∨ F = yb_rems a b))) ∧ (yb_at G a (yb_bv w) x ∧ yb_at G b (yb_bv w) y) ∧ ¬ (∃ v yb_int F G v) ∧ (yb_bits w z ∧ V = pr (yb_bv w) z)) ∨ ∃ a ∃ s ∃ w (F = code_ptr_code s a ∧ yb_at G a (yb_bv u40) w ∧ ¬ (∃ k yb_blockAt P L s w k) ∧ V = pr (yb_code s) w)"
			(proof Lid))
		(theorem F yi_false_code ((P L class) (g v s a set) (bound w set) (Q wff) (hb #"yb_at g a (yb_bv u40) w ∧ ¬ yi_block P L s w → Q")) #"ym_false P L (code_ptr_code s a) g v → Q"
			(proof (h #"yb_at g a (yb_bv u40) w ∧ ¬ (∃ k yb_blockAt P L s w k) → Q" hb) (e (! yi_false_is P L (code_ptr_code s a) g v a1 b w x y z s1 k v1)) (by cases (use e) h)))
		(theorem F yi_false_int ((P L Y class) (g v set) (bound w set) (hy #"is_set Y")) #"ym_false P L (pr u1 Y) g v → ¬ (∃ w yb_int (pr u1 Y) g w)"
			(proof
				(e (! yi_false_is P L (pr u1 Y) g v a b w1 x y z s k w))
				(h #"¬ (∃ w yb_int (pr u1 Y) g w) → ¬ (∃ w yb_int (pr u1 Y) g w)" Lid)
				(by cases (use e) h)))
		# An op that is no access of memory and no system call, from its values
		(theorem F yi_op_by ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k y i f set) (T Y P L I F class) (g x j m h set) (H wff)
				(hs #"is_set T") (hy #"is_set Y") (n1 #"¬ T = u2") (n4 #"¬ T = u4")
				(some #"H → ∃ u yi_lets P L m g d c e t n x (pr T Y) j u") (nf #"H → ym_false P L (pr T Y) g v → ¬ T.")
				(body #"H → ym_pure P L (pr T Y) g d v r → yi_body P L I F (yb_set g x v) j m h"))
			#"H → yi_body P L I F g (yb_let x (pr T Y) j) m h"
			(proof
				(lo #"yi_lets P L m g d c e t n x (pr T Y) j u → ym_let_step P L m g d c e t n x (pr T Y) j u" (yi_only_let hs hy n1 n4))
				(cv0 #"y = v → ((yi_body P L I F (yb_set g x y) j m h ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e)) ↔ (yi_body P L I F (yb_set g x v) j m h ∧ (((g2 = yb_set g x v ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e)))" (by congr))
				(h1 #"(H ∧ (ym_pure P L (pr T Y) g d v r ∧ (((g2 = yb_set g x v ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))) → yi_body P L I F (yb_set g x v) j m h ∧ (((g2 = yb_set g x v ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e)" (by taut body))
				(h2b #"(H ∧ (ym_pure P L (pr T Y) g d v r ∧ (((g2 = yb_set g x v ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))) → ∃ y (yi_body P L I F (yb_set g x y) j m h ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))" (!! tc_exi y cv0 h1))
				(h3 #"ym_pure P L (pr T Y) g d v r ∧ (((g2 = yb_set g x v ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → H → ∃ y (yi_body P L I F (yb_set g x y) j m h ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))" (by taut h2b))
				(f3 #"ym_false P L (pr T Y) g v → H → ∃ y (yi_body P L I F (yb_set g x y) j m h ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))" (by taut nf))
				(w #"ym_let_step P L m g d c e t n x (pr T Y) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → H → ∃ y (yi_body P L I F (yb_set g x y) j m h ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))" (!! yi_way v r hs hy n1 h3 f3))
				(cf #"f = pr T Y → (yi_lets P L m g d c e t n x f j u ↔ yi_lets P L m g d c e t n x (pr T Y) j u)" (by congr))
				(cg #"f = pr T Y → ((∃ u yi_lets P L m g d c e t n x f j u) ↔ (∃ u yi_lets P L m g d c e t n x (pr T Y) j u))" (by congr))
				(so #"f = pr T Y ∧ H → ∃ u yi_lets P L m g d c e t n x f j u" (by taut cg some))
				(wa #"f = pr T Y ∧ H → yi_lets P L m g d c e t n x f j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ∃ y (yi_body P L I F (yb_set g x y) j m h ∧ (((g2 = yb_set g x y ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e))" (by taut cf lo w))
				(bo #"f = pr T Y ∧ H → yi_body P L I F (yb_set g x y) j m h → yi_body P L I F (yb_set g x y) j m h" (a1i Lid))
				(z #"f = pr T Y ∧ H → yi_body P L I F g (yb_let x f j) m h" (!! yi_pure_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k y so wa bo))
				(z2 #"f = pr T Y → (yi_body P L I F g (yb_let x f j) m h ↔ yi_body P L I F g (yb_let x (pr T Y) j) m h)" (by congr))
				(z3 #"f = pr T Y → H → yi_body P L I F g (yb_let x (pr T Y) j) m h" (by taut z z2))
				(ax_mp ym_pair_set (!! eex f z3))))
		# --From sets to classes
		(theorem F yi_set_of ((a set) (A class)) #"a = A → is_set A"
			(proof
				(e #"b = a → (b = A ↔ a = A)" (by congr))
				(c #"a = A → ∃ b b = A" (!! tc_exi b e Lid))
				c))
		(theorem F yi_none_of ((P L I F G K M H class)) #"¬ (is_set G ∧ (is_set M ∧ is_set H)) → yi_body P L I F G K M H"
			(proof
				(a1 #"g = G → is_set G" yi_set_of)
				(a2 #"m = M → is_set M" yi_set_of)
				(a3 #"h = H → is_set H" yi_set_of)
				(b #"¬ (is_set G ∧ (is_set M ∧ is_set H)) → ((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" (by taut a1 a2 a3))
				(l #"¬ (is_set G ∧ (is_set M ∧ is_set H)) → ∀ g ∀ k ∀ m ∀ h ∀ d ∀ c ∀ e ∀ t ∀ n ∀ s ∀ x (((g = G ∧ k = K) ∧ (m = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x)" (!! iald g (!! iald k (!! iald m (!! iald h (!! iald d (!! iald c (!! iald e (!! iald t (!! iald n (!! iald s (!! iald x b))))))))))))
				l))
		(theorem F yi_val0 ((bound p set) (A class) (q wff) (k #"p = A → q")) #"is_set A → q" (proof (a #"(∃ p p = A) → q" (!! eex p k)) a))
		(theorem F yi_val ((bound p set) (A class) (G q wff) (k #"G → p = A → q")) #"G ∧ is_set A → q"
			(proof (a #"p = A → G → q" (by taut k)) (b #"is_set A → G → q" (!! yi_val0 p a)) (by taut b)))
		(theorem F yi_free ((bound g m h set) (P L I F G K M H class) (q wff) (k #"g = G → m = M → h = H → q") (n #"yi_body P L I F G K M H → q")) #"q"
			(proof
				(a1 #"is_set G → m = M → h = H → q" (!! yi_val0 g k))
				(a2 #"is_set G ∧ is_set M → h = H → q" (!! yi_val m a1))
				(a3 #"(is_set G ∧ is_set M) ∧ is_set H → q" (!! yi_val h a2))
				(o #"¬ (is_set G ∧ (is_set M ∧ is_set H)) → yi_body P L I F G K M H" yi_none_of)
				(by taut a3 o n)))
		# S with the names of SUB, ((NAME . NEW) ..)
		(define (renamed s sub)
			(define (word cs) (let ((w (list->string (reverse cs)))) (let ((v (find (λ (p) (string=? (symbol->string (car p)) w)) sub))) (if v (symbol->string (cdr v)) w))))
			(define (letter? c) (or (<= #\a c #\z) (<= #\A c #\Z) (<= #\0 c #\9) (= c #\_)))
			(let loop ((cs (string->list s)) (w '()) (out ""))
				(cond
					((null? cs) (string-append out (word w)))
					((letter? (car cs)) (loop (cdr cs) (cons (car cs) w) out))
					(else (loop (cdr cs) '() (string-append out (word w) (list->string (list (car cs)))))))))
		# The theorem NAME, S for classes, from AT, which says it for sets: each (x . X) of `names` has the hypothesis `is_set X`, each of `vals` has it in front of S,
		# and what S says ends in a `yi_body` of the names G, the memory M and the trace H, which need no such thing
		(define (classed F name at names vals consts s)
			(define free '((g . G) (m . M) (h . H)))
			(define all (append names free vals))
			(define (conj xs) (fold (λ (s x) (string-append "(" s " ∧ " x ")")) (car xs) (cdr xs)))
			(define (eq p) (string-append (symbol->string (car p)) " = " (symbol->string (cdr p))))
			(define (chain ps) (foldr (λ (p s) (string-append (eq p) " → " s)) (string-append "(" s ")") ps))
			(define sets (map (λ (v) (string-append "is_set " (symbol->string (cdr v)))) vals))
			(define binders
				(append (map (λ (c) (if (pair? c) c (list c 'class))) (append consts (map cdr all)))
					(map (λ (p) (list (string->symbol (string-append "h" (symbol->string (cdr p)))) (string-append "is_set " (symbol->string (cdr p))))) names)))
			(define stmt (if (null? vals) s (string-append (conj sets) " → (" s ")")))
			# what s says after its last →
			(define tail (let loop ((cs (reverse (string->list s))) (out '())) (if (= (car cs) #\→) (list->string out) (loop (cdr cs) (cons (car cs) out)))))
			(define small (renamed s (map (λ (p) (cons (cdr p) (car p))) all)))
			(define items
				(list
					(list 'z0 small at)
					(list 'z1 (string-append (conj (map eq all)) " → ((" small ") ↔ (" s "))") '(by congr))
					(list 'z2 (chain all) '(by taut z0 z1))
					(list 'z3 (chain (append free vals)) (fold (λ (p v) `(ax_mp ,(string->symbol (string-append "h" (symbol->string (cdr v)))) (!! yi_val0 ,(car v) ,p))) 'z2 names))
					(list 'zt (string-append tail " → " (chain vals)) '(by taut))
					(list 'z4 (chain vals) '(!! yi_free g m h z3 zt))
					(if (null? vals) 'z4 (fold (λ (p v) `(!! yi_val ,(car v) ,p)) `(!! yi_val0 ,(car (car vals)) z4) (cdr vals)))))
			(put F 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons (cons ':steps items) binders)) (get F 'decls '()))))
		# --The rules of the ops without actions
		(theorem F yi_ne04 () #"¬ mz = u4" (proof (a #"mz = u4 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_const_at ((P L I F class) (g x j m h k w set)) #"yb_bits k w → yi_body P L I F (yb_set g x (pr (yb_bv k) w)) j m h → yi_body P L I F g (yb_let x (yb_const k w) j) m h"
			(proof
				(s1 #"yb_bits k w → ∃ u yi_lets P L m g d c e t n x (yb_const k w) j u" (!! yi_const_some u))
				(s2 #"yb_bits k w → ∃ u yi_lets P L m g d c e t n x (pr mz (pr mz (pr k w))) j u" s1)
				(f1 #"ym_false P L (pr mz (pr mz (pr k w))) g v → mz = u1 ∨ mz = Tb1 u1" (yi_head_false yi_set0 ym_pair_set))
				(ne1 #"¬ mz = u1" yi_ne01)
				(ne2 #"¬ mz = Tb1 u1" yi_ne03)
				(b1 #"ym_pure P L (yb_const k w) g d v r → v = pr (yb_bv k) w" yi_pure_const)
				(b2 #"ym_pure P L (pr mz (pr mz (pr k w))) g d v r → v = pr (yb_bv k) w" b1)
				(b3 #"v = pr (yb_bv k) w → (yi_body P L I F (yb_set g x v) j m h ↔ yi_body P L I F (yb_set g x (pr (yb_bv k) w)) j m h)" (by congr))
				(some #"yb_bits k w ∧ yi_body P L I F (yb_set g x (pr (yb_bv k) w)) j m h → ∃ u yi_lets P L m g d c e t n x (pr mz (pr mz (pr k w))) j u" (by taut s2))
				(nf #"yb_bits k w ∧ yi_body P L I F (yb_set g x (pr (yb_bv k) w)) j m h → ym_false P L (pr mz (pr mz (pr k w))) g v → ¬ T." (by taut f1 ne1 ne2))
				(bo #"yb_bits k w ∧ yi_body P L I F (yb_set g x (pr (yb_bv k) w)) j m h → ym_pure P L (pr mz (pr mz (pr k w))) g d v r → yi_body P L I F (yb_set g x v) j m h" (by taut b2 b3))
				(z #"yb_bits k w ∧ yi_body P L I F (yb_set g x (pr (yb_bv k) w)) j m h → yi_body P L I F g (yb_let x (pr mz (pr mz (pr k w))) j) m h" (!! yi_op_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k3 y i f yi_set0 ym_pair_set yi_ne02 yi_ne04 some nf bo))
				(exp z)))
		(define F (classed F 'yi_const 'yi_const_at '((x . X) (j . J)) '((k . K) (w . W)) '(P L I F) "yb_bits K W → yi_body P L I F (yb_set G X (pr (yb_bv K) W)) J M H → yi_body P L I F G (yb_let X (yb_const K W) J) M H"))
		(theorem F yi_with_env ((P L I F class) (g k m h set)) #"(yi_env g ∧ yi_memory m → yi_body P L I F g k m h) → yi_body P L I F g k m h"
			(proof
				(a #"yi_body P L I F g k m h → ((g = g ∧ k = k) ∧ (m = m ∧ h = h)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" yi_body_at)
				(e1 #"g = g" mEqId)
				(e2 #"k = k" mEqId)
				(e3 #"m = m" mEqId)
				(e4 #"h = h" mEqId)
				(b #"(yi_env g ∧ yi_memory m → yi_body P L I F g k m h) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" (by taut a e1 e2 e3 e4))
				(!! yi_body_of d c e t n s x b)))
		(theorem F yi_env_pair ((G class) (x a b c d set)) #"yi_env G → pr x (pr a b) ∈ G ∧ pr x (pr c d) ∈ G → a = c ∧ b = d"
			(proof
				(e #"yi_env G → pr x v ∈ G ∧ pr x w ∈ G → v = w" yi_env_at)
				(c1 #"v = pr a b → (pr x v ∈ G ↔ pr x (pr a b) ∈ G)" (by congr))
				(c2 #"w = pr c d → (pr x w ∈ G ↔ pr x (pr c d) ∈ G)" (by congr))
				(i1 #"(v = pr a b ∧ w = pr c d) ∧ v = w → pr a b = pr c d" (mEqTrd (opsSym anll) (mEqTrd anr anlr)))
				(i2 #"pr a b = pr c d → a = c ∧ b = d" (by cases))
				(k #"w = pr c d → v = pr a b → yi_env G → pr x (pr a b) ∈ G ∧ pr x (pr c d) ∈ G → a = c ∧ b = d" (by taut e c1 c2 i1 i2))
				(k2 #"v = pr a b → yi_env G → pr x (pr a b) ∈ G ∧ pr x (pr c d) ∈ G → a = c ∧ b = d" (ax_mp ym_pair_set (!! eex w k)))
				(ax_mp ym_pair_set (!! eex v k2))))
		(theorem F yi_addr_at ((P L I F class) (g x j m h b s k w set))
			#"(yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L) → yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → yi_body P L I F g (yb_let x (yb_addr b) j) m h"
			(proof
				(hdef #"((yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L)) ∧ yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → pr b (pr s k) ∈ P ∧ pr b w ∈ L" (by taut))
				(sm #"pr b (pr s k) ∈ P ∧ pr b w ∈ L → ∃ u yi_lets P L m g d c e t n x (yb_addr b) j u" (!! yi_addr_some u))
				(some #"((yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L)) ∧ yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → ∃ u yi_lets P L m g d c e t n x (pr mz (pr u1 b)) j u" (Lsyl sm hdef))
				(f1 #"ym_false P L (pr mz (pr u1 b)) g v → mz = u1 ∨ mz = Tb1 u1" (yi_head_false yi_set0 ym_pair_set))
				(ne1 #"¬ mz = u1" yi_ne01)
				(ne2 #"¬ mz = Tb1 u1" yi_ne03)
				(nf #"((yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L)) ∧ yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → ym_false P L (pr mz (pr u1 b)) g v → ¬ T." (by taut f1 ne1 ne2))
				(p1 #"yi_env P → pr b (pr s7 k7) ∈ P ∧ pr b (pr s k) ∈ P → s7 = s ∧ k7 = k" yi_env_pair)
				(p2 #"yi_env L → pr b w7 ∈ L ∧ pr b w ∈ L → w7 = w" yi_env_at)
				(p5 #"s7 = s ∧ w7 = w → pr (yb_code s7) w7 = pr (yb_code s) w" (by congr))
				(p3 #"(s7 = s ∧ w7 = w) ∧ v = pr (yb_code s7) w7 → v = pr (yb_code s) w" (mEqTrd anr (Lsyl p5 anl)))
				(p4 #"(pr b (pr s7 k7) ∈ P ∧ pr b w7 ∈ L) ∧ v = pr (yb_code s7) w7 → (yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L) → v = pr (yb_code s) w" (by taut p1 p2 p3))
				(q1 #"ym_pure P L (yb_addr b) g d v r → (yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L) → v = pr (yb_code s) w" (!! yi_pure_addr s7 k7 w7 p4))
				(q2 #"ym_pure P L (pr mz (pr u1 b)) g d v r → (yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L) → v = pr (yb_code s) w" q1)
				(b3 #"v = pr (yb_code s) w → (yi_body P L I F (yb_set g x v) j m h ↔ yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h)" (by congr))
				(bo #"((yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L)) ∧ yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → ym_pure P L (pr mz (pr u1 b)) g d v r → yi_body P L I F (yb_set g x v) j m h" (by taut q2 b3))
				(z #"((yi_env P ∧ yi_env L) ∧ (pr b (pr s k) ∈ P ∧ pr b w ∈ L)) ∧ yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → yi_body P L I F g (yb_let x (pr mz (pr u1 b)) j) m h" (!! yi_op_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s9 v b9 a k3 y i f yi_set0 ym_pair_set yi_ne02 yi_ne04 some nf bo))
				(exp z)))
		(define F (classed F 'yi_addr 'yi_addr_at '((x . X) (j . J) (b . B)) '((s . S) (k . K) (w . W)) '(P L I F)
			"(yi_env P ∧ yi_env L) ∧ (pr B (pr S K) ∈ P ∧ pr B W ∈ L) → yi_body P L I F (yb_set G X (pr (yb_code S) W)) J M H → yi_body P L I F G (yb_let X (yb_addr B) J) M H"))
		(theorem F yi_ne34 () #"¬ Tb1 u1 = u4" (proof (a #"Tb1 u1 = u4 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne14 () #"¬ u1 = u4" (proof (a #"u1 = u4 → ¬ T." (by cases)) (by taut a)))
		# `yi_op_by` where each name has 1 value
		(theorem F yi_op_env ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k y i f set) (T Y P L I F class) (g x j m h set) (H wff)
				(hs #"is_set T") (hy #"is_set Y") (n1 #"¬ T = u2") (n4 #"¬ T = u4")
				(some #"H → ∃ u yi_lets P L m g d c e t n x (pr T Y) j u") (nf #"H ∧ yi_env g → ym_false P L (pr T Y) g v → ¬ T.")
				(body #"H ∧ yi_env g → ym_pure P L (pr T Y) g d v r → yi_body P L I F (yb_set g x v) j m h"))
			#"H → yi_body P L I F g (yb_let x (pr T Y) j) m h"
			(proof
				(z #"H ∧ yi_env g → yi_body P L I F g (yb_let x (pr T Y) j) m h" (!! yi_op_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k y i f hs hy n1 n4 (Lsyl some anl) nf body))
				(q0 #"(yi_env g ∧ yi_memory m → yi_body P L I F g k m h) → yi_body P L I F g k m h" yi_with_env)
				(q1 #"k = yb_let x (pr T Y) j → (yi_body P L I F g k m h ↔ yi_body P L I F g (yb_let x (pr T Y) j) m h)" (by congr))
				(q2 #"k = yb_let x (pr T Y) j → H → yi_body P L I F g (yb_let x (pr T Y) j) m h" (by taut q0 q1 z))
				(ax_mp ym_pair_set (!! eex k q2))))
		(theorem F yi_ptr_sets ((P L Y V class) (T wff) (g d c e t n x j m set) (bound u set) (hv #"is_set V") (ok #"T → code_ptr_op P L (pr (Tb1 u1) Y) g V"))
			#"T → ∃ u yi_lets P L m g d c e t n x (pr (Tb1 u1) Y) j u"
			(proof
				(cc1 #"v = V → (code_ptr_op P L (pr (Tb1 u1) Y) g v ↔ code_ptr_op P L (pr (Tb1 u1) Y) g V)" (by congr))
				(so #"f = pr (Tb1 u1) Y → code_ptr_op P L f g v → ∃ u yi_lets P L m g d c e t n x f j u" (a1i (!! yi_ptr_some u)))
				(cc2 #"f = pr (Tb1 u1) Y → ((code_ptr_op P L f g v → ∃ u yi_lets P L m g d c e t n x f j u) ↔ (code_ptr_op P L (pr (Tb1 u1) Y) g v → ∃ u yi_lets P L m g d c e t n x (pr (Tb1 u1) Y) j u))" (by congr))
				(s1 #"f = pr (Tb1 u1) Y → code_ptr_op P L (pr (Tb1 u1) Y) g v → ∃ u yi_lets P L m g d c e t n x (pr (Tb1 u1) Y) j u" (by taut so cc2))
				(s2 #"code_ptr_op P L (pr (Tb1 u1) Y) g v → ∃ u yi_lets P L m g d c e t n x (pr (Tb1 u1) Y) j u" (ax_mp ym_pair_set (!! eex f s1)))
				(s3 #"v = V → T → ∃ u yi_lets P L m g d c e t n x (pr (Tb1 u1) Y) j u" (by taut s2 cc1 ok))
				(ax_mp hv (!! yi_val0 v s3))))
		# A code_ptr op y that has 1 value V for these names
		(theorem F yi_ptr_by ((bound v r d set) (P L I F Y class) (g x j m h set) (T wff) (V class) (hy #"is_set Y") (hv #"is_set V")
				(ok #"T → code_ptr_op P L (pr (Tb1 u1) Y) g V") (nf #"T ∧ yi_env g → ym_false P L (pr (Tb1 u1) Y) g v → ¬ T.") (one #"T ∧ yi_env g → ym_pure P L (pr (Tb1 u1) Y) g d v r → v = V"))
			#"T → yi_body P L I F (yb_set g x V) j m h → yi_body P L I F g (yb_let x (pr (Tb1 u1) Y) j) m h"
			(proof
				(s4 #"T → ∃ u yi_lets P L m g d c e t n x (pr (Tb1 u1) Y) j u" (!! yi_ptr_sets u hv ok))
				(some #"T ∧ yi_body P L I F (yb_set g x V) j m h → ∃ u yi_lets P L m g d c e t n x (pr (Tb1 u1) Y) j u" (Lsyl s4 anl))
				(nf2 #"(T ∧ yi_body P L I F (yb_set g x V) j m h) ∧ yi_env g → ym_false P L (pr (Tb1 u1) Y) g v → ¬ T." (by taut nf))
				(b3 #"v = V → (yi_body P L I F (yb_set g x v) j m h ↔ yi_body P L I F (yb_set g x V) j m h)" (by congr))
				(bo #"(T ∧ yi_body P L I F (yb_set g x V) j m h) ∧ yi_env g → ym_pure P L (pr (Tb1 u1) Y) g d v r → yi_body P L I F (yb_set g x v) j m h" (by taut one b3))
				(z #"T ∧ yi_body P L I F (yb_set g x V) j m h → yi_body P L I F g (yb_let x (pr (Tb1 u1) Y) j) m h" (!! yi_op_env u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k y i f yi_set3 hy yi_ne32 yi_ne34 some nf2 bo))
				(exp z)))
		(theorem F yi_env_eq ((G A B class) (x set)) #"yi_env G ∧ (is_set A ∧ is_set B) → pr x A ∈ G ∧ pr x B ∈ G → A = B"
			(proof
				(e #"yi_env G → pr x v ∈ G ∧ pr x w ∈ G → v = w" yi_env_at)
				(c1 #"v = A → (pr x v ∈ G ↔ pr x A ∈ G)" (by congr))
				(c2 #"w = B → (pr x w ∈ G ↔ pr x B ∈ G)" (by congr))
				(i1 #"(v = A ∧ w = B) ∧ v = w → A = B" (mEqTrd (opsSym anll) (mEqTrd anr anlr)))
				(k #"yi_env G ∧ v = A → w = B → pr x A ∈ G ∧ pr x B ∈ G → A = B" (by taut e c1 c2 i1))
				(k2 #"(yi_env G ∧ v = A) ∧ is_set B → pr x A ∈ G ∧ pr x B ∈ G → A = B" (!! yi_val w k))
				(k3 #"yi_env G ∧ is_set B → v = A → pr x A ∈ G ∧ pr x B ∈ G → A = B" (by taut k2))
				(k4 #"(yi_env G ∧ is_set B) ∧ is_set A → pr x A ∈ G ∧ pr x B ∈ G → A = B" (!! yi_val v k3))
				(by taut k4)))
		(theorem F yi_at_code ((G class) (a s w s1 w1 set)) #"yi_env G → yb_at G a (yb_code s) w ∧ yb_at G a (yb_code s1) w1 → w1 = w"
			(proof
				(e #"yi_env G ∧ (is_set (pr (yb_code s) w) ∧ is_set (pr (yb_code s1) w1)) → pr a (pr (yb_code s) w) ∈ G ∧ pr a (pr (yb_code s1) w1) ∈ G → pr (yb_code s) w = pr (yb_code s1) w1" yi_env_eq)
				(p1 #"is_set (pr (yb_code s) w)" ym_pair_set)
				(p2 #"is_set (pr (yb_code s1) w1)" ym_pair_set)
				(i #"pr (yb_code s) w = pr (yb_code s1) w1 → w1 = w" (Lsyl (opsSym Lid) (by cases)))
				(by taut e p1 p2 i (yb_at G a (yb_code s) w) (yb_at G a (yb_code s1) w1))))
		(theorem F yi_at_bits ((G class) (a s w s1 w1 set)) #"yi_env G → yb_at G a (yb_bv s) w ∧ yb_at G a (yb_bv s1) w1 → s1 = s ∧ w1 = w"
			(proof
				(e #"yi_env G ∧ (is_set (pr (yb_bv s) w) ∧ is_set (pr (yb_bv s1) w1)) → pr a (pr (yb_bv s) w) ∈ G ∧ pr a (pr (yb_bv s1) w1) ∈ G → pr (yb_bv s) w = pr (yb_bv s1) w1" yi_env_eq)
				(p1 #"is_set (pr (yb_bv s) w)" ym_pair_set)
				(p2 #"is_set (pr (yb_bv s1) w1)" ym_pair_set)
				(i #"pr (yb_bv s) w = pr (yb_bv s1) w1 → s = s1 ∧ w = w1" (by cases))
				(i2 #"s = s1 ∧ w = w1 → s1 = s ∧ w1 = w" (iand (opsSym anl) (opsSym anr)))
				(by taut e p1 p2 i i2 (yb_at G a (yb_bv s) w) (yb_at G a (yb_bv s1) w1))))
		(theorem F yi_at_word ((G class) (a w w1 set)) #"yi_env G → yb_at G a (yb_bv u40) w ∧ yb_at G a (yb_bv u40) w1 → w1 = w"
			(proof
				(e #"yi_env G ∧ (is_set (pr (yb_bv u40) w) ∧ is_set (pr (yb_bv u40) w1)) → pr a (pr (yb_bv u40) w) ∈ G ∧ pr a (pr (yb_bv u40) w1) ∈ G → pr (yb_bv u40) w = pr (yb_bv u40) w1" yi_env_eq)
				(p1 #"is_set (pr (yb_bv u40) w)" ym_pair_set)
				(p2 #"is_set (pr (yb_bv u40) w1)" ym_pair_set)
				(i #"pr (yb_bv u40) w = pr (yb_bv u40) w1 → w = w1" (by cases))
				(i2 #"w = w1 → w1 = w" (opsSym Lid))
				(by taut e p1 p2 i i2 (yb_at G a (yb_bv u40) w) (yb_at G a (yb_bv u40) w1))))
		(theorem F yi_false_word ((P L class) (g v a set)) #"ym_false P L (code_ptr_word a) g v → ¬ T." (proof (by cases (open ym_false))))
		(theorem F yi_word_at ((P L I F class) (g x j m h a s w set))
			#"yb_at g a (yb_code s) w → yi_body P L I F (yb_set g x (pr (yb_bv u40) w)) j m h → yi_body P L I F g (yb_let x (code_ptr_word a) j) m h"
			(proof
				(ok #"yb_at g a (yb_code s) w → code_ptr_op P L (code_ptr_word a) g (pr (yb_bv u40) w)" (by builds (open code_ptr_op)))
				(ok2 #"yb_at g a (yb_code s) w → code_ptr_op P L (pr (Tb1 u1) (pr mz a)) g (pr (yb_bv u40) w)" ok)
				(f1 #"ym_false P L (code_ptr_word a) g v → ¬ T." yi_false_word)
				(f2 #"yb_at g a (yb_code s) w ∧ yi_env g → ym_false P L (pr (Tb1 u1) (pr mz a)) g v → ¬ T." (a1i f1))
				(e #"yi_env g → yb_at g a (yb_code s) w ∧ yb_at g a (yb_code s1) w1 → w1 = w" yi_at_code)
				(c1 #"w1 = w → pr (yb_bv u40) w1 = pr (yb_bv u40) w" (by congr))
				(c2 #"v = pr (yb_bv u40) w1 ∧ w1 = w → v = pr (yb_bv u40) w" (mEqTrd anl (Lsyl c1 anr)))
				(h1 #"yb_at g a (yb_code s1) w1 ∧ v = pr (yb_bv u40) w1 → yb_at g a (yb_code s) w ∧ yi_env g → v = pr (yb_bv u40) w" (by taut e c2))
				(o1 #"ym_pure P L (code_ptr_word a) g d v r → yb_at g a (yb_code s) w ∧ yi_env g → v = pr (yb_bv u40) w" (!! yi_pure_word s1 w1 h1))
				(o2 #"ym_pure P L (pr (Tb1 u1) (pr mz a)) g d v r → yb_at g a (yb_code s) w ∧ yi_env g → v = pr (yb_bv u40) w" o1)
				(o3 #"yb_at g a (yb_code s) w ∧ yi_env g → ym_pure P L (pr (Tb1 u1) (pr mz a)) g d v r → v = pr (yb_bv u40) w" (by taut o2))
				(z #"yb_at g a (yb_code s) w → yi_body P L I F (yb_set g x (pr (yb_bv u40) w)) j m h → yi_body P L I F g (yb_let x (pr (Tb1 u1) (pr mz a)) j) m h" (!! yi_ptr_by v r d ym_pair_set ym_pair_set ok2 f2 o3))
				z))
		(define F (classed F 'yi_ptr_word 'yi_word_at '((x . X) (j . J) (a . A)) '((s . S) (w . W)) '(P L I F)
			"yb_at G A (yb_code S) W → yi_body P L I F (yb_set G X (pr (yb_bv u40) W)) J M H → yi_body P L I F G (yb_let X (code_ptr_word A) J) M H"))
		(theorem F yi_code_at ((P L I F class) (g x j m h a s w set))
			#"yb_at g a (yb_bv u40) w ∧ yi_block P L s w → yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → yi_body P L I F g (yb_let x (code_ptr_code s a) j) m h"
			(proof
				(ok0 #"yb_at g a (yb_bv u40) w ∧ yb_blockAt P L s w k → code_ptr_op P L (code_ptr_code s a) g (pr (yb_code s) w)" (by builds (open code_ptr_op)))
				(ok1 #"yb_blockAt P L s w k → yb_at g a (yb_bv u40) w → code_ptr_op P L (code_ptr_code s a) g (pr (yb_code s) w)" (by taut ok0))
				(ok2 #"(yi_block P L s w) → yb_at g a (yb_bv u40) w → code_ptr_op P L (code_ptr_code s a) g (pr (yb_code s) w)" (!! eex k ok1))
				(ok3 #"yb_at g a (yb_bv u40) w ∧ yi_block P L s w → code_ptr_op P L (code_ptr_code s a) g (pr (yb_code s) w)" (by taut ok2))
				(ok4 #"yb_at g a (yb_bv u40) w ∧ yi_block P L s w → code_ptr_op P L (pr (Tb1 u1) (pr u1 (pr s a))) g (pr (yb_code s) w)" ok3)
				(e #"yi_env g → yb_at g a (yb_bv u40) w ∧ yb_at g a (yb_bv u40) w1 → w1 = w" yi_at_word)
				(f1 #"w1 = w → (yi_block P L s w1 ↔ (yi_block P L s w))" (by congr))
				(f2 #"yb_at g a (yb_bv u40) w1 ∧ ¬ yi_block P L s w1 → (yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → ¬ T." (by taut e f1))
				(f3 #"ym_false P L (code_ptr_code s a) g v → (yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → ¬ T." (!! yi_false_code w1 f2))
				(f4 #"ym_false P L (pr (Tb1 u1) (pr u1 (pr s a))) g v → (yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → ¬ T." f3)
				(f5 #"(yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → ym_false P L (pr (Tb1 u1) (pr u1 (pr s a))) g v → ¬ T." (by taut f4))
				(c1 #"w1 = w → pr (yb_code s) w1 = pr (yb_code s) w" (by congr))
				(c2 #"v = pr (yb_code s) w1 ∧ w1 = w → v = pr (yb_code s) w" (mEqTrd anl (Lsyl c1 anr)))
				(h1 #"yb_at g a (yb_bv u40) w1 ∧ v = pr (yb_code s) w1 → (yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → v = pr (yb_code s) w" (by taut e c2))
				(o1 #"ym_pure P L (code_ptr_code s a) g d v r → (yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → v = pr (yb_code s) w" (!! yi_pure_code w1 k h1))
				(o2 #"ym_pure P L (pr (Tb1 u1) (pr u1 (pr s a))) g d v r → (yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → v = pr (yb_code s) w" o1)
				(o3 #"(yb_at g a (yb_bv u40) w ∧ yi_block P L s w) ∧ yi_env g → ym_pure P L (pr (Tb1 u1) (pr u1 (pr s a))) g d v r → v = pr (yb_code s) w" (by taut o2))
				(z #"yb_at g a (yb_bv u40) w ∧ yi_block P L s w → yi_body P L I F (yb_set g x (pr (yb_code s) w)) j m h → yi_body P L I F g (yb_let x (pr (Tb1 u1) (pr u1 (pr s a))) j) m h" (!! yi_ptr_by v r d ym_pair_set ym_pair_set ok4 f5 o3))
				z))
		(define F (classed F 'yi_ptr_code 'yi_code_at '((x . X) (j . J) (a . A)) '((s . S) (w . W)) '(P L I F)
			"yb_at G A (yb_bv u40) W ∧ yi_block P L S W → yi_body P L I F (yb_set G X (pr (yb_code S) W)) J M H → yi_body P L I F G (yb_let X (code_ptr_code S A) J) M H"))
		(theorem F yi_int_ex ((P L class) (g d c e t n x y j m set) (bound u v set)) #"(∃ v yb_int (pr u1 y) g v) → ∃ u yi_lets P L m g d c e t n x (pr u1 y) j u"
			(proof
				(so #"f = pr u1 y → yb_int f g v → ∃ u yi_lets P L m g d c e t n x f j u" (a1i (!! yi_int_some u)))
				(cc #"f = pr u1 y → ((yb_int f g v → ∃ u yi_lets P L m g d c e t n x f j u) ↔ (yb_int (pr u1 y) g v → ∃ u yi_lets P L m g d c e t n x (pr u1 y) j u))" (by congr))
				(s1 #"f = pr u1 y → yb_int (pr u1 y) g v → ∃ u yi_lets P L m g d c e t n x (pr u1 y) j u" (by taut so cc))
				(s2 #"yb_int (pr u1 y) g v → ∃ u yi_lets P L m g d c e t n x (pr u1 y) j u" (ax_mp ym_pair_set (!! eex f s1)))
				(!! eex v s2)))
		(theorem F yi_int_at ((P L I F class) (g x j m h y set) (bound v set))
			#"(∃ v yb_int (pr u1 y) g v) → ∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h) → yi_body P L I F g (yb_let x (pr u1 y) j) m h"
			(proof
				(s1 #"(∃ v yb_int (pr u1 y) g v) → ∃ u yi_lets P L m g d c e t n x (pr u1 y) j u" (!! yi_int_ex u v))
				(some #"(∃ v yb_int (pr u1 y) g v) ∧ ∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h) → ∃ u yi_lets P L m g d c e t n x (pr u1 y) j u" (Lsyl s1 anl))
				(f2 #"ym_false P L (pr u1 y) g w → ¬ (∃ v yb_int (pr u1 y) g v)" (!! yi_false_int v set_is_set))
				(nf #"((∃ v yb_int (pr u1 y) g v) ∧ ∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h)) ∧ yi_env g → ym_false P L (pr u1 y) g w → ¬ T." (by taut f2))
				(p1 #"ym_pure P L (pr u1 y) g d w r → yb_int (pr u1 y) g w" (yi_pure_int set_is_set))
				(a0 #"∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h) → ∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h)" Lid)
				(a1 #"∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h) → yb_int (pr u1 y) g w → yi_body P L I F (yb_set g x w) j m h" (by inst a0 w))
				(bo #"((∃ v yb_int (pr u1 y) g v) ∧ ∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h)) ∧ yi_env g → ym_pure P L (pr u1 y) g d w r → yi_body P L I F (yb_set g x w) j m h" (by taut p1 a1))
				(z #"(∃ v yb_int (pr u1 y) g v) ∧ ∀ v (yb_int (pr u1 y) g v → yi_body P L I F (yb_set g x v) j m h) → yi_body P L I F g (yb_let x (pr u1 y) j) m h" (!! yi_op_env u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s w b a k y1 i f yi_set1 set_is_set yi_ne12 yi_ne14 some nf bo))
				(exp z)))
		(define F (classed F 'yi_int 'yi_int_at '((x . X) (j . J) (y . Y)) '() '(P L I F (bound v set))
			"(∃ v yb_int (pr u1 Y) G v) → ∀ v (yb_int (pr u1 Y) G v → yi_body P L I F (yb_set G X v) J M H) → yi_body P L I F G (yb_let X (pr u1 Y) J) M H"))
		# --Loads and stores of octets
		(theorem F yi_octet_one ((y i e f set)) #"word_octet y i e ∧ word_octet y i f → e = f"
			(proof
				(u0 #"word_octet y j e ∧ word_octet y j f → e =s f" (!! xOctetOne j))
				(uc #"j = i → ((word_octet y j e ∧ word_octet y j f → e =s f) ↔ (word_octet y i e ∧ word_octet y i f → e =s f))" (by subst))
				(u1 #"j = i → (word_octet y i e ∧ word_octet y i f → e =s f)" (by taut u0 uc))
				(u #"word_octet y i e ∧ word_octet y i f → e =s f" (ax_mp set_is_set (!! eex j u1)))
				(k #"e = f ↔ e =s f" mSetEq)
				(by taut u k)))
		(theorem F yi_octet_some ((K class) (y i set) (bound e set)) #"pNat y → word_below K i → ∃ e word_octet y i e"
			(proof
				(o0 #"finiteNat y ∧ finiteNat j → ∃ e word_octet y j e" (!! xOctet j e))
				(oc #"j = i → ((finiteNat y ∧ finiteNat j → ∃ e word_octet y j e) ↔ (finiteNat y ∧ finiteNat i → ∃ e word_octet y i e))" (by subst))
				(o1 #"j = i → (finiteNat y ∧ finiteNat i → ∃ e word_octet y i e)" (by taut o0 oc))
				(o #"finiteNat y ∧ finiteNat i → ∃ e word_octet y i e" (ax_mp set_is_set (!! eex j o1)))
				(fy #"pNat y → finiteNat y" lit_fin)
				(fi #"word_below K i → finiteNat i" anl)
				(by taut o fy fi)))
		(theorem F yi_le_at ((K class) (y i b set)) #"bytes_at (mem_raw_le K y) i b ↔ word_below K i ∧ word_octet y i b"
			(proof
				(c1 #"x = y → (word_octet x i b ↔ word_octet y i b)" (by subst))
				(f1 #"x = y ∧ word_octet x i b → word_octet y i b" (by taut c1))
				(f2 #"(∃ x (x = y ∧ word_octet x i b)) → word_octet y i b" (!! eex x f1))
				(r0 #"y = y" mEqId)
				(g #"word_octet y i b → y = y ∧ word_octet y i b" (by taut r0))
				(g2 #"word_octet y i b → ∃ x (x = y ∧ word_octet x i b)" (by exi g y))
				(r #"j = i ∧ d = b → ((word_below K j ∧ ∃ x (x = y ∧ word_octet x j d)) ↔ (word_below K i ∧ ∃ x (x = y ∧ word_octet x i b)))" (by subst))
				(k1 #"pair i b ∈ relationClass j d (word_below K j ∧ ∃ x (x = y ∧ word_octet x j d)) ↔ word_below K i ∧ ∃ x (x = y ∧ word_octet x i b)" (!! ym_rel_class j d r))
				(k2 #"pair i b ∈ mem_raw_le K y ↔ word_below K i ∧ ∃ x (x = y ∧ word_octet x i b)" k1)
				(k3 #"bytes_at (mem_raw_le K y) i b ↔ pair i b ∈ mem_raw_le K y" xEdge)
				(by taut f2 g2 k2 k3)))
		(theorem F yi_le_seq ((K class) (y set)) #"pNat K ∧ pNat y → seq_of (mem_raw_le K y) K seq_univ"
			(proof
				(s0 #"t ∈_class relationClass i b (word_below K i ∧ ∃ x (x = y ∧ word_octet x i b)) → ∃ i ∃ b zOp i b t" (!! lit_relPairs i b))
				(s1 #"t ∈_class mem_raw_le K y → ∃ i ∃ b zOp i b t" s0)
				(s2 #"pNat K ∧ pNat y → ∀ t (t ∈_class mem_raw_le K y → ∃ i ∃ b zOp i b t)" (La1i (!! ax_gen t s1)))
				(at #"bytes_at (mem_raw_le K y) i b ↔ word_below K i ∧ word_octet y i b" yi_le_at)
				(at2 #"bytes_at (mem_raw_le K y) i c ↔ word_below K i ∧ word_octet y i c" yi_le_at)
				(o #"pNat y → word_below K i → ∃ b word_octet y i b" (!! yi_octet_some b))
				(oa #"word_below K i → word_octet y i b → bytes_at (mem_raw_le K y) i b" (by taut at))
				(ob #"word_below K i → (∃ b word_octet y i b) → ∃ b bytes_at (mem_raw_le K y) i b" (!! eximd b oa))
				(o1 #"pNat K ∧ pNat y → (word_below K i → ∃ b bytes_at (mem_raw_le K y) i b)" (by taut o ob))
				(o2 #"pNat K ∧ pNat y → ∀ i (word_below K i → ∃ b bytes_at (mem_raw_le K y) i b)" (!! iald i o1))
				(v #"b ∈_class seq_univ" seq_univAt)
				(b1 #"pNat K ∧ pNat y → (bytes_at (mem_raw_le K y) i b → word_below K i ∧ b ∈_class seq_univ)" (by taut at v))
				(b2 #"pNat K ∧ pNat y → ∀ i ∀ b (bytes_at (mem_raw_le K y) i b → word_below K i ∧ b ∈_class seq_univ)" (!! iald i (!! iald b b1)))
				(u0 #"word_octet y i b ∧ word_octet y i c → b = c" yi_octet_one)
				(se #"b = c ↔ b =s c" mSetEq)
				(u #"pNat K ∧ pNat y → (bytes_at (mem_raw_le K y) i b → bytes_at (mem_raw_le K y) i c → b =s c)" (by taut at at2 u0 se))
				(u2 #"pNat K ∧ pNat y → ∀ i ∀ b ∀ c (bytes_at (mem_raw_le K y) i b → bytes_at (mem_raw_le K y) i c → b =s c)" (!! iald i (!! iald b (!! iald c u))))
				(e #"pNat K ∧ ∀ t (t ∈_class mem_raw_le K y → ∃ i ∃ b zOp i b t) ∧ ∀ i (word_below K i → ∃ b bytes_at (mem_raw_le K y) i b) ∧ ∀ i ∀ b (bytes_at (mem_raw_le K y) i b → word_below K i ∧ b ∈_class seq_univ) ∧ ∀ i ∀ b ∀ c (bytes_at (mem_raw_le K y) i b → bytes_at (mem_raw_le K y) i c → b =s c) → seq_of (mem_raw_le K y) K seq_univ" Lid)
				(by taut s2 o2 b2 u2 e)))
		(theorem F yi_octets_do ((T P K D A C class) (y set)) #"yi_accesses T P (mem_raw_le K y) (ym_octets T P K ord_na y D A C) D A C"
			(proof
				(a #"bytes_at (ym_octets T P K ord_na y D A C) i v ↔ word_below K i ∧ ∃ b (word_octet y i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C)" (!! ym_octets_at b))
				(at #"bytes_at (mem_raw_le K y) i b ↔ word_below K i ∧ word_octet y i b" yi_le_at)
				(c #"word_below K i → word_octet y i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C → bytes_at (mem_raw_le K y) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C" (by taut at))
				(d #"word_below K i → (∃ b (word_octet y i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C)) → ∃ b (bytes_at (mem_raw_le K y) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C)" (!! eximd b c))
				(e #"bytes_at (ym_octets T P K ord_na y D A C) i v → ∃ b (bytes_at (mem_raw_le K y) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C)" (by taut a d))
				(f #"∀ i ∀ v (bytes_at (ym_octets T P K ord_na y D A C) i v → ∃ b (bytes_at (mem_raw_le K y) i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C))" (!! ax_gen i (!! ax_gen v e)))
				f))
		(theorem F yi_filled_do ((T P K Z A C class)) #"yi_accesses T P Z (ym_filled T P K Z A C) empty_class A C"
			(proof
				(a #"bytes_at (ym_filled T P K Z A C) i v ↔ word_below K i ∧ ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (!! ym_filled_at b))
				(e #"bytes_at (ym_filled T P K Z A C) i v → ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C)" (by taut a))
				(f #"∀ i ∀ v (bytes_at (ym_filled T P K Z A C) i v → ∃ b (bytes_at Z i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) empty_class A C))" (!! ax_gen i (!! ax_gen v e)))
				f))
		(theorem F yi_acc_eq ((T P Z W U D A C class)) #"W = U ∧ yi_accesses T P Z U D A C → yi_accesses T P Z W D A C"
			(proof
				(c #"W = U → (∀ i ∀ a (bytes_at W i a → ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C)) ↔ ∀ i ∀ a (bytes_at U i a → ∃ b (bytes_at Z i b ∧ a = ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C)))" (by congr))
				(c2 #"W = U → (yi_accesses T P Z W D A C ↔ yi_accesses T P Z U D A C)" c)
				(by taut c2)))
		(theorem F yi_seq_eq ((W U K V class)) #"W = U ∧ seq_of U K V → seq_of W K V" (proof (c #"W = U → (seq_of W K V ↔ seq_of U K V)" (by congr)) (by taut c)))
		# The actions of an access that is not atomic
		(theorem F yi_na ((T P K D A C class) (y w n set))
			#"ym_actions T P K ord_na y D A C w n → n = K ∧ w = ym_octets T P K ord_na y D A C"
			(proof
				(e #"ord_na = ord_na" mEqId)
				(a #"(ord_na = ord_na ∧ n = K ∧ w = ym_octets T P K ord_na y D A C) ∨ (¬ ord_na = ord_na ∧ n = u1 ∧ w = bytes_one (ym_action (ym_label T (ym_word P K) ord_na y) D A C)) → n = K ∧ w = ym_octets T P K ord_na y D A C" (by taut e))
				a))
		(theorem F yi_na_of ((T P K D A C W N class) (y set))
			#"N = K ∧ W = ym_octets T P K ord_na y D A C → ym_actions T P K ord_na y D A C W N"
			(proof
				(e #"ord_na = ord_na" mEqId)
				(a #"N = K ∧ W = ym_octets T P K ord_na y D A C → (ord_na = ord_na ∧ N = K ∧ W = ym_octets T P K ord_na y D A C) ∨ (¬ ord_na = ord_na ∧ N = u1 ∧ W = bytes_one (ym_action (ym_label T (ym_word P K) ord_na y) D A C))" (by taut e))
				a))
		(theorem F yi_na_does ((T P K D A C class) (y w n set))
			#"(pNat K ∧ pNat y) ∧ ym_actions T P K ord_na y D A C w n → n = K ∧ ((seq_of w K seq_univ ∧ seq_of (mem_raw_le K y) K seq_univ) ∧ yi_accesses T P (mem_raw_le K y) w D A C)"
			(proof
				(a #"ym_actions T P K ord_na y D A C w n → n = K ∧ w = ym_octets T P K ord_na y D A C" yi_na)
				(b #"pNat K ∧ pNat y → seq_of (ym_octets T P K ord_na y D A C) K seq_univ" ym_octets_seq)
				(c #"pNat K ∧ pNat y → seq_of (mem_raw_le K y) K seq_univ" yi_le_seq)
				(d #"yi_accesses T P (mem_raw_le K y) (ym_octets T P K ord_na y D A C) D A C" yi_octets_do)
				(e #"w = ym_octets T P K ord_na y D A C ∧ yi_accesses T P (mem_raw_le K y) (ym_octets T P K ord_na y D A C) D A C → yi_accesses T P (mem_raw_le K y) w D A C" yi_acc_eq)
				(f #"w = ym_octets T P K ord_na y D A C ∧ seq_of (ym_octets T P K ord_na y D A C) K seq_univ → seq_of w K seq_univ" yi_seq_eq)
				(by taut a b c d e f)))
		(theorem F yi_ne24 () #"¬ u2 = u4" (proof (a #"u2 = u4 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne21 () #"¬ u2 = u1" (proof (a #"u2 = u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne23 () #"¬ u2 = Tb1 u1" (proof (a #"u2 = Tb1 u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_load_no_pure ((P L O class) (Q wff) (g d a k l v r set) (ho #"is_set O")) #"ym_pure P L (ym_load a k l O) g d v r → Q"
			(proof
				(a1 #"yb_int (pr u2 (pr mz (pr a (pr k (pr l O))))) g v → u2 = u1" (yi_head_int yi_set2 ym_pair_set))
				(a2 #"code_ptr_op P L (pr u2 (pr mz (pr a (pr k (pr l O))))) g v → u2 = Tb1 u1" (yi_head_ptr yi_set2 ym_pair_set))
				(n1 #"¬ u2 = u1" yi_ne21)
				(n2 #"¬ u2 = Tb1 u1" yi_ne23)
				(b1 #"yb_int (pr u2 (pr mz (pr a (pr k (pr l O))))) g v → Q" (by taut a1 n1))
				(b2 #"code_ptr_op P L (pr u2 (pr mz (pr a (pr k (pr l O))))) g v → Q" (by taut a2 n2))
				(c1 #"yb_int (ym_load a k l O) g v → Q" b1)
				(c2 #"code_ptr_op P L (ym_load a k l O) g v → Q" b2)
				(by cases (open ym_pure) c1 c2)))
		(theorem F yi_load_no_false ((P L O class) (Q wff) (g a k l v set) (ho #"is_set O")) #"ym_false P L (ym_load a k l O) g v → Q"
			(proof (by cases (open ym_false))))
		(theorem F yi_load_only ((P L M class) (u g d c e t n x a k l o j set)) #"yi_lets P L M g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u"
			(proof
				(n4 #"¬ u2 = u4" yi_ne24)
				(b #"ym_update_step M g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u" (by cases (open ym_update_step)))
				(q4 #"u2 = u4 → ym_let_step P L M g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u" (by taut n4))
				(c1 #"ym_mmap_step g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u → ym_let_step P L M g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u" (yi_no_mmap yi_set2 ym_pair_set q4))
				(d1 #"ym_munmap_step g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u → ym_let_step P L M g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u" (yi_no_munmap yi_set2 ym_pair_set q4))
				(e1 #"ym_read_step M g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u → ym_let_step P L M g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u" (yi_no_read yi_set2 ym_pair_set q4))
				(f1 #"ym_write_step M g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u → ym_let_step P L M g d c e t n x (pr u2 (pr mz (pr a (pr k (pr l o))))) j u" (yi_no_write yi_set2 ym_pair_set q4))
				(c2 #"ym_mmap_step g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u" c1)
				(d2 #"ym_munmap_step g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u" d1)
				(e2 #"ym_read_step M g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u" e1)
				(f2 #"ym_write_step M g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u" f1)
				(by taut b c2 d2 e2 f2 (yi_lets P L M g d c e t n x (ym_load a k l o) j u))))
		(theorem F yi_load_way ((P L M O class) (u g d c e t n x a k l j g2 d2 c2 e2 t2 n2 k2 set) (bound p y w i set) (Q wff) (ho #"is_set O")
				(h #"(((yb_at g a (yb_bv u40) p ∧ yb_bits (pMul u8 k) y) ∧ ym_actions kind_read p k O y empty_class (ym_deps d a) c w i)) ∧ (((g2 = yb_set g x (pr (yb_bv (pMul u8 k)) y) ∧ k2 = j) ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n i)) ∧ e2 = e) → Q"))
			#"ym_let_step P L M g d c e t n x (ym_load a k l O) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof
				(a1 #"ym_pure P L (ym_load a k l O) g d v r → Q" (yi_load_no_pure ho))
				(a2 #"ym_false P L (ym_load a k l O) g v → Q" (yi_load_no_false ho))
				(by cases (open ym_let_step) a1 a2 h)))
		(theorem F yi_word_nat ((K X class)) #"yb_bits K X → pNat X" (proof (a #"(pNat K ∧ paLT mz K ∧ ¬ paLT u40 K) ∧ (pNat X ∧ paLT X (pow2 K)) → pNat X" anrl) a))
		# What a step of a plain load finds and does
		(theorem F yi_load_does ((P L M class) (Q wff) (u g d c e t n x a k l j g2 d2 c2 e2 t2 n2 k2 s m h m2 h2 o r p v set) (bound y set)
				(q #"((yb_bits (pMul u8 k) y ∧ bytes_slice m p k = mem_raw_le k y) ∧ (m2 = m ∧ h2 = h)) ∧ ((g2 = yb_set g x (pr (yb_bv (pMul u8 k)) y) ∧ k2 = j) ∧ e2 = e) → Q"))
			#"(((yb_at g a (yb_bv u40) p ∧ (pNat p ∧ pNat k)) ∧ (ym_mapped m p k ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_let_step P L M g d c e t n x (ym_load a k l ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof
				(e1 #"yi_env g → yb_at g a (yb_bv u40) p ∧ yb_at g a (yb_bv u40) p1 → p1 = p" yi_at_word)
				(nt #"yb_bits (pMul u8 k) y → pNat y" yi_word_nat)
				(d1 #"(pNat k ∧ pNat y) ∧ ym_actions kind_read p1 k ord_na y empty_class (ym_deps d a) c w i → i = k ∧ ((seq_of w k seq_univ ∧ seq_of (mem_raw_le k y) k seq_univ) ∧ yi_accesses kind_read p1 (mem_raw_le k y) w empty_class (ym_deps d a) c)" yi_na_does)
				(c1 #"p1 = p → (yi_accesses kind_read p1 (mem_raw_le k y) w empty_class (ym_deps d a) c ↔ yi_accesses kind_read p (mem_raw_le k y) w empty_class (ym_deps d a) c)" (by congr))
				(ca #"i = k → pAdd n i = pAdd n k" (by congr))
				(c3 #"n2 = pAdd n i ∧ i = k → n2 = pAdd n k" (mEqTrd anl (Lsyl ca anr)))
				(w1 #"(ym_inv s ∧ s = ym_state g d c e t n v) ∧ (seq_of w k seq_univ ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n k)) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → yi_does w m h k m2 h2" yi_new)
				(l1 #"((seq_of (mem_raw_le k y) k seq_univ ∧ yi_accesses kind_read p (mem_raw_le k y) w empty_class (ym_deps d a) c) ∧ pNat p) ∧ ym_mapped m p k → yi_does w m h k m2 h2 → (m2 = m ∧ h2 = h) ∧ bytes_slice m p k = mem_raw_le k y" yi_loads)
				(z #"(((yb_at g a (yb_bv u40) p1 ∧ yb_bits (pMul u8 k) y) ∧ ym_actions kind_read p1 k ord_na y empty_class (ym_deps d a) c w i)) ∧ (((g2 = yb_set g x (pr (yb_bv (pMul u8 k)) y) ∧ k2 = j) ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n i)) ∧ e2 = e) → (((yb_at g a (yb_bv u40) p ∧ (pNat p ∧ pNat k)) ∧ (ym_mapped m p k ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → Q" (by taut e1 nt d1 c1 c3 w1 l1 q))
				(way #"ym_let_step P L M g d c e t n x (ym_load a k l ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → (((yb_at g a (yb_bv u40) p ∧ (pNat p ∧ pNat k)) ∧ (ym_mapped m p k ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → Q" (!! yi_load_way p1 y w i yi_set0 z))
				(by taut way)))
		(theorem F yi_octets_set ((T P K O D A C class) (y set) (bound w set)) #"pNat K ∧ pNat y → ∃ w w = ym_octets T P K O y D A C"
			(proof
				(a #"pNat K ∧ pNat y → seq_of (ym_octets T P K O y D A C) K seq_univ" ym_octets_seq)
				(b #"seq_of (ym_octets T P K O y D A C) K seq_univ → ∃ w w = ym_octets T P K O y D A C" (!! seq_materialize w))
				(by taut a b)))
		(theorem F yi_load_make ((P L M class) (u g d c e t n x a k l o j p y w set))
			#"(((yb_at g a (yb_bv u40) p ∧ ym_access p k l o) ∧ (ym_mapped M p k ∧ ym_load_order o)) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w k)) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n k)) c e (bytes_cat t n w) (pAdd n k) j → ym_let_step P L M g d c e t n x (ym_load a k l o) j u"
			(proof (by builds (open ym_let_step))))
		(theorem F yi_load_ways ((P L M class) (g d c e t n x a k l o j p y w set) (bound u set))
			#"((yb_at g a (yb_bv u40) p ∧ ym_access p k l o) ∧ (ym_mapped M p k ∧ ym_load_order o)) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w k) → ∃ u yi_lets P L M g d c e t n x (ym_load a k l o) j u"
			(proof
				(a1 #"(((yb_at g a (yb_bv u40) p ∧ ym_access p k l o) ∧ (ym_mapped M p k ∧ ym_load_order o)) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w k)) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n k)) c e (bytes_cat t n w) (pAdd n k) j → ym_let_step P L M g d c e t n x (ym_load a k l o) j u" yi_load_make)
				(a2 #"u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n k)) c e (bytes_cat t n w) (pAdd n k) j → ((yb_at g a (yb_bv u40) p ∧ ym_access p k l o) ∧ (ym_mapped M p k ∧ ym_load_order o)) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w k) → yi_lets P L M g d c e t n x (ym_load a k l o) j u" (by taut a1 (yi_lets P L M g d c e t n x (ym_load a k l o) j u)))
				(!! yi_made u ym_pair_set a2)))
		(theorem F yi_load_some ((P L M class) (g d c e t n x a k l j p y set) (bound u set))
			#"((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ ym_mapped M p k) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u"
			(proof
				(nt #"yb_bits (pMul u8 k) y → pNat y" yi_word_nat)
				(m1 #"k = k ∧ w = ym_octets kind_read p k ord_na y empty_class (ym_deps d a) c → ym_actions kind_read p k ord_na y empty_class (ym_deps d a) c w k" yi_na_of)
				(ke #"k = k" mEqId)
				(c1 #"o = ord_na → (ym_actions kind_read p k o y empty_class (ym_deps d a) c w k ↔ ym_actions kind_read p k ord_na y empty_class (ym_deps d a) c w k)" (by congr))
				(cc2 #"o = ord_na → (ym_access p k l o ↔ ym_access p k l ord_na)" (by congr))
				(or1 #"o = ord_na → ym_load_order o" (by taut (ym_load_order o)))
				(c3 #"o = ord_na → ((∃ u yi_lets P L M g d c e t n x (ym_load a k l o) j u) ↔ (∃ u yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u))" (by congr))
				(wy #"((yb_at g a (yb_bv u40) p ∧ ym_access p k l o) ∧ (ym_mapped M p k ∧ ym_load_order o)) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w k) → ∃ u yi_lets P L M g d c e t n x (ym_load a k l o) j u" (!! yi_load_ways u))
				(k1 #"o = ord_na → w = ym_octets kind_read p k ord_na y empty_class (ym_deps d a) c → ((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ ym_mapped M p k) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u" (by taut m1 ke c1 cc2 or1 c3 wy))
				(k2 #"w = ym_octets kind_read p k ord_na y empty_class (ym_deps d a) c → ((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ ym_mapped M p k) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u" (ax_mp yi_set0 (!! yi_val0 o k1)))
				(k3 #"(∃ w w = ym_octets kind_read p k ord_na y empty_class (ym_deps d a) c) → ((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ ym_mapped M p k) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u" (!! eex w k2))
				(s #"pNat k ∧ pNat y → ∃ w w = ym_octets kind_read p k ord_na y empty_class (ym_deps d a) c" (!! yi_octets_set w))
				(by taut k3 s nt)))
		(theorem F yi_size_nat ((P K L O class)) #"ym_access P K L O → pNat K"
			(proof
				(a #"ym_access P K L O → (ym_size K ∧ ym_size L) ∧ (¬ O = ord_na → L = K) ∧ ∃ n (finiteNat n ∧ P = pMul L n) ∧ ¬ paLT word_mod64 (pAdd P K)" Lid)
				(b #"ym_size K → K = u1 ∨ K = u2 ∨ K = u4 ∨ K = u8" Lid)
				(c1 #"K = u1 → (pNat K ↔ pNat u1)" (by congr))
				(c2 #"K = u2 → (pNat K ↔ pNat u2)" (by congr))
				(c3 #"K = u4 → (pNat K ↔ pNat u4)" (by congr))
				(c4 #"K = u8 → (pNat K ↔ pNat u8)" (by congr))
				(n1 #"pNat u1" tu1)
				(n2 #"pNat u2" tu2)
				(n4 #"pNat u4" tu4)
				(n8 #"pNat u8" tu8)
				(by taut a b c1 c2 c3 c4 n1 n2 n4 n8)))
		(theorem F yi_na_only ((P L M class) (u g d c e t n x a k l j set)) #"yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u → ym_let_step P L M g d c e t n x (ym_load a k l ord_na) j u"
			(proof
				(a1 #"yi_lets P L M g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u" yi_load_only)
				(c1 #"o = ord_na → ((yi_lets P L M g d c e t n x (ym_load a k l o) j u → ym_let_step P L M g d c e t n x (ym_load a k l o) j u) ↔ (yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u → ym_let_step P L M g d c e t n x (ym_load a k l ord_na) j u))" (by congr))
				(q #"o = ord_na → (yi_lets P L M g d c e t n x (ym_load a k l ord_na) j u → ym_let_step P L M g d c e t n x (ym_load a k l ord_na) j u)" (by taut a1 c1))
				(ax_mp yi_set0 (!! yi_val0 o q))))
		(theorem F yi_let_op ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k f set) (O P L I F class) (g x j m h set) (H wff) (ho #"is_set O")
				(some #"H → ∃ u yi_lets P L m g d c e t n x O j u")
				(next #"((H ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → yi_lets P L m g d c e t n x O j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"))
			#"H → yi_body P L I F g (yb_let x O j) m h"
			(proof
				(c1 #"f = O → (yi_lets P L m g d c e t n x f j u ↔ yi_lets P L m g d c e t n x O j u)" (by congr))
				(cc2 #"f = O → ((∃ u yi_lets P L m g d c e t n x f j u) ↔ (∃ u yi_lets P L m g d c e t n x O j u))" (by congr))
				(so #"f = O ∧ H → ∃ u yi_lets P L m g d c e t n x f j u" (by taut cc2 some))
				(ne #"((f = O ∧ H) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((yi_lets P L m g d c e t n x f j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut c1 next))
				(z #"f = O ∧ H → yi_body P L I F g (yb_let x f j) m h" (!! yi_let_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k so ne))
				(c3 #"f = O → (yi_body P L I F g (yb_let x f j) m h ↔ yi_body P L I F g (yb_let x O j) m h)" (by congr))
				(z2 #"f = O → H → yi_body P L I F g (yb_let x O j) m h" (by taut z c3))
				(ax_mp ho (!! yi_val0 f z2))))
		(theorem F yi_do_op ((bound u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k f set) (O P L I F class) (g j m h set) (H wff) (ho #"is_set O")
				(some #"H → ∃ u yi_dos m g d c e t n O j u")
				(next #"((H ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → yi_dos m g d c e t n O j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"))
			#"H → yi_body P L I F g (yb_do O j) m h"
			(proof
				(c1 #"f = O → (yi_dos m g d c e t n f j u ↔ yi_dos m g d c e t n O j u)" (by congr))
				(cc2 #"f = O → ((∃ u yi_dos m g d c e t n f j u) ↔ (∃ u yi_dos m g d c e t n O j u))" (by congr))
				(so #"f = O ∧ H → ∃ u yi_dos m g d c e t n f j u" (by taut cc2 some))
				(ne #"((f = O ∧ H) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k)) ∧ ((yi_dos m g d c e t n f j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut c1 next))
				(z #"f = O ∧ H → yi_body P L I F g (yb_do f j) m h" (!! yi_do_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a k so ne))
				(c3 #"f = O → (yi_body P L I F g (yb_do f j) m h ↔ yi_body P L I F g (yb_do O j) m h)" (by congr))
				(z2 #"f = O → H → yi_body P L I F g (yb_do O j) m h" (by taut z c3))
				(ax_mp ho (!! yi_val0 f z2))))
		(theorem F yi_load_next ((P L I F class) (g x j m h a k l p w u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v set))
			#"(((((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ (ym_mapped m p k ∧ pNat p)) ∧ (yb_bits (pMul u8 k) w ∧ bytes_slice m p k = mem_raw_le k w)) ∧ yi_body P L I F (yb_set g x (pr (yb_bv (pMul u8 k)) w)) j m h) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → yi_lets P L m g d c e t n x (ym_load a k l ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"
			(proof
				(sn #"ym_access p k l ord_na → pNat k" yi_size_nat)
				(i1 #"pNat k → yb_bits (pMul u8 k) y → yb_bits (pMul u8 k) w → mem_raw_le k y = mem_raw_le k w → y = w" yo_leInj)
				(i2 #"bytes_slice m p k = mem_raw_le k y ∧ bytes_slice m p k = mem_raw_le k w → mem_raw_le k y = mem_raw_le k w" (mEqTrd (opsSym anl) anr))
				(c1 #"y = w → yb_set g x (pr (yb_bv (pMul u8 k)) y) = yb_set g x (pr (yb_bv (pMul u8 k)) w)" (by congr))
				(cc2 #"g2 = yb_set g x (pr (yb_bv (pMul u8 k)) y) ∧ y = w → g2 = yb_set g x (pr (yb_bv (pMul u8 k)) w)" (mEqTrd anl (Lsyl c1 anr)))
				(en #"yi_env g → yi_env (yb_set g x (pr (yb_bv (pMul u8 k)) w))" yi_set_env)
				(c3 #"g2 = yb_set g x (pr (yb_bv (pMul u8 k)) w) → (yi_env g2 ↔ yi_env (yb_set g x (pr (yb_bv (pMul u8 k)) w)))" (by congr))
				(c4 #"m2 = m → (yi_memory m2 ↔ yi_memory m)" (by congr))
				(c5 #"((g2 = yb_set g x (pr (yb_bv (pMul u8 k)) w) ∧ k2 = j) ∧ (m2 = m ∧ h2 = h)) → (yi_body P L I F g2 k2 m2 h2 ↔ yi_body P L I F (yb_set g x (pr (yb_bv (pMul u8 k)) w)) j m h)" (by congr))
				(q #"((yb_bits (pMul u8 k) y ∧ bytes_slice m p k = mem_raw_le k y) ∧ (m2 = m ∧ h2 = h)) ∧ ((g2 = yb_set g x (pr (yb_bv (pMul u8 k)) y) ∧ k2 = j) ∧ e2 = e) → (((((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ (ym_mapped m p k ∧ pNat p)) ∧ (yb_bits (pMul u8 k) w ∧ bytes_slice m p k = mem_raw_le k w)) ∧ yi_body P L I F (yb_set g x (pr (yb_bv (pMul u8 k)) w)) j m h) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n v)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut sn i1 i2 cc2 en c3 c4 c5))
				(w0 #"(((yb_at g a (yb_bv u40) p ∧ (pNat p ∧ pNat k)) ∧ (ym_mapped m p k ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_let_step P L m g d c e t n x (ym_load a k l ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → (((((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ (ym_mapped m p k ∧ pNat p)) ∧ (yb_bits (pMul u8 k) w ∧ bytes_slice m p k = mem_raw_le k w)) ∧ yi_body P L I F (yb_set g x (pr (yb_bv (pMul u8 k)) w)) j m h) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n v)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (!! yi_load_does y q))
				(on #"yi_lets P L m g d c e t n x (ym_load a k l ord_na) j u → ym_let_step P L m g d c e t n x (ym_load a k l ord_na) j u" yi_na_only)
				(by taut w0 on sn)))
		(theorem F yi_load_at ((P L I F class) (g x j m h a k l p w set))
			#"((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ (ym_mapped m p k ∧ pNat p)) ∧ (yb_bits (pMul u8 k) w ∧ bytes_slice m p k = mem_raw_le k w) → yi_body P L I F (yb_set g x (pr (yb_bv (pMul u8 k)) w)) j m h → yi_body P L I F g (yb_let x (ym_load a k l ord_na) j) m h"
			(proof
				(sn #"ym_access p k l ord_na → pNat k" yi_size_nat)
				(s1 #"((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ ym_mapped m p k) ∧ (yb_bits (pMul u8 k) w ∧ pNat k) → ∃ u yi_lets P L m g d c e t n x (ym_load a k l ord_na) j u" (!! yi_load_some u))
				(some #"(((yb_at g a (yb_bv u40) p ∧ ym_access p k l ord_na) ∧ (ym_mapped m p k ∧ pNat p)) ∧ (yb_bits (pMul u8 k) w ∧ bytes_slice m p k = mem_raw_le k w)) ∧ yi_body P L I F (yb_set g x (pr (yb_bv (pMul u8 k)) w)) j m h → ∃ u yi_lets P L m g d c e t n x (ym_load a k l ord_na) j u" (by taut sn s1))
				(exp (!! yi_let_op u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v b a1 k1 f ym_pair_set some yi_load_next))))
		(define F (classed F 'yi_load 'yi_load_at '((x . X) (j . J) (a . A)) '((k . K) (l . N) (p . R) (w . W)) '(P L I F)
			"((yb_at G A (yb_bv u40) R ∧ ym_access R K N ord_na) ∧ (ym_mapped M R K ∧ pNat R)) ∧ (yb_bits (pMul u8 K) W ∧ bytes_slice M R K = mem_raw_le K W) → yi_body P L I F (yb_set G X (pr (yb_bv (pMul u8 K)) W)) J M H → yi_body P L I F G (yb_let X (ym_load A K N ord_na) J) M H"))
		(theorem F yi_place_nat ((P K L O class)) #"ym_access P K L O → pNat P"
			(proof
				(a #"ym_access P K L O → (ym_size K ∧ ym_size L) ∧ (¬ O = ord_na → L = K) ∧ ∃ n (finiteNat n ∧ P = pMul L n) ∧ ¬ paLT word_mod64 (pAdd P K)" Lid)
				(b #"ym_size L → L = u1 ∨ L = u2 ∨ L = u4 ∨ L = u8" Lid)
				(c1 #"L = u1 → (pNat L ↔ pNat u1)" (by congr))
				(c2 #"L = u2 → (pNat L ↔ pNat u2)" (by congr))
				(c3 #"L = u4 → (pNat L ↔ pNat u4)" (by congr))
				(c4 #"L = u8 → (pNat L ↔ pNat u8)" (by congr))
				(n1 #"pNat u1" tu1)
				(n2 #"pNat u2" tu2)
				(n4 #"pNat u4" tu4)
				(n8 #"pNat u8" tu8)
				(l #"ym_size L → pNat L" (by taut b c1 c2 c3 c4 n1 n2 n4 n8))
				(m1 #"pNat L → pNat n → pNat (pMul L n)" pMulNat)
				(m2 #"finiteNat n → pNat n" indNatCv)
				(m3 #"P = pMul L n → (pNat P ↔ pNat (pMul L n))" (by congr))
				(m4 #"finiteNat n ∧ P = pMul L n → pNat L → pNat P" (by taut m1 m2 m3))
				(m5 #"(∃ n (finiteNat n ∧ P = pMul L n)) → pNat L → pNat P" (!! eex n m4))
				(by taut a l m5)))
		(theorem F yi_at_wide ((G K class) (a w w1 set)) #"yi_env G → yb_at G a (yb_bv K) w ∧ yb_at G a (yb_bv K) w1 → w1 = w"
			(proof
				(e #"yi_env G ∧ (is_set (pr (yb_bv K) w) ∧ is_set (pr (yb_bv K) w1)) → pr a (pr (yb_bv K) w) ∈ G ∧ pr a (pr (yb_bv K) w1) ∈ G → pr (yb_bv K) w = pr (yb_bv K) w1" yi_env_eq)
				(p1 #"is_set (pr (yb_bv K) w)" ym_pair_set)
				(p2 #"is_set (pr (yb_bv K) w1)" ym_pair_set)
				(i #"pr (yb_bv K) w = pr (yb_bv K) w1 → w = w1" (by cases))
				(i2 #"w = w1 → w1 = w" (opsSym Lid))
				(by taut e p1 p2 i i2 (yb_at G a (yb_bv K) w) (yb_at G a (yb_bv K) w1))))
		(theorem F yi_store_only ((M O class) (u g d c e t n a k l b j set) (ho #"is_set O")) #"yi_dos M g d c e t n (ym_store a k l b O) j u → ym_do_step M g d c e t n (ym_store a k l b O) j u"
			(proof
				(b1 #"ym_fence_step g d c e t n (ym_store a k l b O) j u → ym_do_step M g d c e t n (ym_store a k l b O) j u" (by cases (open ym_fence_step)))
				(b2 #"ym_forget_step M g d c e t n (ym_store a k l b O) j u → ym_do_step M g d c e t n (ym_store a k l b O) j u" (by cases (open ym_forget_step)))
				(by taut b1 b2 (yi_dos M g d c e t n (ym_store a k l b O) j u))))
		(theorem F yi_store_way ((M O class) (u g d c e t n a k l b j g2 d2 c2 e2 t2 n2 k2 set) (bound p y w i set) (Q wff) (ho #"is_set O")
				(h #"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_write p k O y (ym_deps d b) (ym_deps d a) c w i)) ∧ (((g2 = g ∧ k2 = j) ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n i)) ∧ e2 = e) → Q"))
			#"ym_do_step M g d c e t n (ym_store a k l b O) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof (by cases (open ym_do_step) h)))
		(theorem F yi_store_does ((M class) (u g d c e t n a k l b j g2 d2 c2 e2 t2 n2 k2 s m h m2 h2 o r p y v set))
			#"((((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (pNat p ∧ pNat k)) ∧ (yi_pairs m ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_do_step M g d c e t n (ym_store a k l b ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → (m2 = seq_write m p (mem_raw_le k y) k ∧ h2 = h) ∧ ((g2 = g ∧ k2 = j) ∧ e2 = e)"
			(proof
				(e1 #"yi_env g → yb_at g a (yb_bv u40) p ∧ yb_at g a (yb_bv u40) p1 → p1 = p" yi_at_word)
				(ey #"yi_env g → yb_at g b (yb_bv (pMul u8 k)) y ∧ yb_at g b (yb_bv (pMul u8 k)) y1 → y1 = y" yi_at_wide)
				(nt #"yb_bits (pMul u8 k) y1 → pNat y1" yi_word_nat)
				(d1 #"(pNat k ∧ pNat y1) ∧ ym_actions kind_write p1 k ord_na y1 (ym_deps d b) (ym_deps d a) c w i → i = k ∧ ((seq_of w k seq_univ ∧ seq_of (mem_raw_le k y1) k seq_univ) ∧ yi_accesses kind_write p1 (mem_raw_le k y1) w (ym_deps d b) (ym_deps d a) c)" yi_na_does)
				(c1 #"p1 = p → (yi_accesses kind_write p1 (mem_raw_le k y1) w (ym_deps d b) (ym_deps d a) c ↔ yi_accesses kind_write p (mem_raw_le k y1) w (ym_deps d b) (ym_deps d a) c)" (by congr))
				(ca #"i = k → pAdd n i = pAdd n k" (by congr))
				(c3 #"n2 = pAdd n i ∧ i = k → n2 = pAdd n k" (mEqTrd anl (Lsyl ca anr)))
				(cy #"y1 = y → seq_write m p (mem_raw_le k y1) k = seq_write m p (mem_raw_le k y) k" (by congr))
				(cz #"m2 = seq_write m p (mem_raw_le k y1) k ∧ y1 = y → m2 = seq_write m p (mem_raw_le k y) k" (mEqTrd anl (Lsyl cy anr)))
				(w1 #"(ym_inv s ∧ s = ym_state g d c e t n v) ∧ (seq_of w k seq_univ ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n k)) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → yi_does w m h k m2 h2" yi_new)
				(l1 #"((seq_of (mem_raw_le k y1) k seq_univ ∧ yi_accesses kind_write p (mem_raw_le k y1) w (ym_deps d b) (ym_deps d a) c) ∧ pNat p) ∧ yi_pairs m → yi_does w m h k m2 h2 → m2 = seq_write m p (mem_raw_le k y1) k ∧ h2 = h" yi_stores)
				(z #"((yb_at g a (yb_bv u40) p1 ∧ yb_at g b (yb_bv (pMul u8 k)) y1) ∧ (yb_bits (pMul u8 k) y1 ∧ ym_actions kind_write p1 k ord_na y1 (ym_deps d b) (ym_deps d a) c w i)) ∧ (((g2 = g ∧ k2 = j) ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n i)) ∧ e2 = e) → ((((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (pNat p ∧ pNat k)) ∧ (yi_pairs m ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → (m2 = seq_write m p (mem_raw_le k y) k ∧ h2 = h) ∧ ((g2 = g ∧ k2 = j) ∧ e2 = e)" (by taut e1 ey nt d1 c1 c3 cz w1 l1))
				(way #"ym_do_step M g d c e t n (ym_store a k l b ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (pNat p ∧ pNat k)) ∧ (yi_pairs m ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → (m2 = seq_write m p (mem_raw_le k y) k ∧ h2 = h) ∧ ((g2 = g ∧ k2 = j) ∧ e2 = e)" (!! yi_store_way p1 y1 w i yi_set0 z))
				(by taut way)))
		(theorem F yi_store_make ((M class) (u g d c e t n a k l b o j p y w set))
			#"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l o ∧ (ym_mapped M p k ∧ ym_store_order o))) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w k)) ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ym_do_step M g d c e t n (ym_store a k l b o) j u"
			(proof (by builds (open ym_do_step))))
		(theorem F yi_store_ways ((M class) (g d c e t n a k l b o j p y w set) (bound u set))
			#"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l o ∧ (ym_mapped M p k ∧ ym_store_order o))) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w k) → ∃ u yi_dos M g d c e t n (ym_store a k l b o) j u"
			(proof
				(a1 #"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l o ∧ (ym_mapped M p k ∧ ym_store_order o))) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w k)) ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ym_do_step M g d c e t n (ym_store a k l b o) j u" yi_store_make)
				(a2 #"u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l o ∧ (ym_mapped M p k ∧ ym_store_order o))) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w k) → yi_dos M g d c e t n (ym_store a k l b o) j u" (by taut a1 (yi_dos M g d c e t n (ym_store a k l b o) j u)))
				(!! yi_made u ym_pair_set a2)))
		(theorem F yi_store_some ((M class) (g d c e t n a k l b j p y set) (bound u set))
			#"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped M p k)) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_dos M g d c e t n (ym_store a k l b ord_na) j u"
			(proof
				(nt #"yb_bits (pMul u8 k) y → pNat y" yi_word_nat)
				(m1 #"k = k ∧ w = ym_octets kind_write p k ord_na y (ym_deps d b) (ym_deps d a) c → ym_actions kind_write p k ord_na y (ym_deps d b) (ym_deps d a) c w k" yi_na_of)
				(ke #"k = k" mEqId)
				(c1 #"o = ord_na → (ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w k ↔ ym_actions kind_write p k ord_na y (ym_deps d b) (ym_deps d a) c w k)" (by congr))
				(cc2 #"o = ord_na → (ym_access p k l o ↔ ym_access p k l ord_na)" (by congr))
				(or1 #"o = ord_na → ym_store_order o" (by taut (ym_store_order o)))
				(c3 #"o = ord_na → ((∃ u yi_dos M g d c e t n (ym_store a k l b o) j u) ↔ (∃ u yi_dos M g d c e t n (ym_store a k l b ord_na) j u))" (by congr))
				(wy #"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l o ∧ (ym_mapped M p k ∧ ym_store_order o))) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_write p k o y (ym_deps d b) (ym_deps d a) c w k) → ∃ u yi_dos M g d c e t n (ym_store a k l b o) j u" (!! yi_store_ways u))
				(k1 #"o = ord_na → w = ym_octets kind_write p k ord_na y (ym_deps d b) (ym_deps d a) c → ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped M p k)) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_dos M g d c e t n (ym_store a k l b ord_na) j u" (by taut m1 ke c1 cc2 or1 c3 wy))
				(k2 #"w = ym_octets kind_write p k ord_na y (ym_deps d b) (ym_deps d a) c → ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped M p k)) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_dos M g d c e t n (ym_store a k l b ord_na) j u" (ax_mp yi_set0 (!! yi_val0 o k1)))
				(k3 #"(∃ w w = ym_octets kind_write p k ord_na y (ym_deps d b) (ym_deps d a) c) → ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped M p k)) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_dos M g d c e t n (ym_store a k l b ord_na) j u" (!! eex w k2))
				(s #"pNat k ∧ pNat y → ∃ w w = ym_octets kind_write p k ord_na y (ym_deps d b) (ym_deps d a) c" (!! yi_octets_set w))
				(by taut k3 s nt)))
		# A write of a sequence keeps a memory one
		(theorem F yi_write_memory ((M P Z K V class)) #"yi_memory M ∧ (seq_of Z K V ∧ pNat P) → yi_memory (seq_write M P Z K)"
			(proof
				(a #"yi_pairs (seq_write M P Z K)" yi_write_pairs)
				(b #"yi_env M ∧ (seq_of Z K V ∧ pNat P) → yi_env (seq_write M P Z K)" yi_write_env)
				(by taut a b (yi_memory M) (yi_memory (seq_write M P Z K)))))
		(theorem F yi_store_at ((P L I F class) (g j m h a k l b p y set))
			#"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped m p k)) ∧ yb_bits (pMul u8 k) y → yi_body P L I F g j (seq_write m p (mem_raw_le k y) k) h → yi_body P L I F g (yb_do (ym_store a k l b ord_na) j) m h"
			(proof
				(sn #"ym_access p k l ord_na → pNat k" yi_size_nat)
				(sp #"ym_access p k l ord_na → pNat p" yi_place_nat)
				(nt #"yb_bits (pMul u8 k) y → pNat y" yi_word_nat)
				(s1 #"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped m p k)) ∧ (yb_bits (pMul u8 k) y ∧ pNat k) → ∃ u yi_dos m g d c e t n (ym_store a k l b ord_na) j u" (!! yi_store_some u))
				(some #"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped m p k)) ∧ yb_bits (pMul u8 k) y) ∧ yi_body P L I F g j (seq_write m p (mem_raw_le k y) k) h → ∃ u yi_dos m g d c e t n (ym_store a k l b ord_na) j u" (by taut sn s1))
				(mp #"yi_memory m → yi_pairs m" anl)
				(sq #"pNat k ∧ pNat y → seq_of (mem_raw_le k y) k seq_univ" yi_le_seq)
				(wm #"yi_memory m ∧ (seq_of (mem_raw_le k y) k seq_univ ∧ pNat p) → yi_memory (seq_write m p (mem_raw_le k y) k)" yi_write_memory)
				(cm #"m2 = seq_write m p (mem_raw_le k y) k → (yi_memory m2 ↔ yi_memory (seq_write m p (mem_raw_le k y) k))" (by congr))
				(cg #"g2 = g → (yi_env g2 ↔ yi_env g)" (by congr))
				(cb #"((g2 = g ∧ k2 = j) ∧ (m2 = seq_write m p (mem_raw_le k y) k ∧ h2 = h)) → (yi_body P L I F g2 k2 m2 h2 ↔ yi_body P L I F g j (seq_write m p (mem_raw_le k y) k) h)" (by congr))
				(do #"((((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (pNat p ∧ pNat k)) ∧ (yi_pairs m ∧ yi_env g)) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_do_step m g d c e t n (ym_store a k l b ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → (m2 = seq_write m p (mem_raw_le k y) k ∧ h2 = h) ∧ ((g2 = g ∧ k2 = j) ∧ e2 = e)" yi_store_does)
				(on #"yi_dos m g d c e t n (ym_store a k l b ord_na) j u → ym_do_step m g d c e t n (ym_store a k l b ord_na) j u" (yi_store_only yi_set0))
				(next #"(((((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv (pMul u8 k)) y) ∧ (ym_access p k l ord_na ∧ ym_mapped m p k)) ∧ yb_bits (pMul u8 k) y) ∧ yi_body P L I F g j (seq_write m p (mem_raw_le k y) k) h) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → yi_dos m g d c e t n (ym_store a k l b ord_na) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut sn sp nt mp sq wm cm cg cb do on))
				(exp (!! yi_do_op u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v2 b9 a1 v f ym_pair_set some next))))
		(define F (classed F 'yi_store 'yi_store_at '((j . J) (a . A) (b . B)) '((k . K) (l . N) (p . R) (y . W)) '(P L I F)
			"((yb_at G A (yb_bv u40) R ∧ yb_at G B (yb_bv (pMul u8 K)) W) ∧ (ym_access R K N ord_na ∧ ym_mapped M R K)) ∧ yb_bits (pMul u8 K) W → yi_body P L I F G J (seq_write M R (mem_raw_le K W) K) H → yi_body P L I F G (yb_do (ym_store A K N B ord_na) J) M H"))
		# --Stores of octets that a call or `ym_forget` makes
		(theorem F yi_fill_is ((P K Z A C W class)) #"ym_fill P K Z A C W ↔ bytes_seq Z K ∧ W = ym_filled kind_write P K Z A C" (proof Lbiid))
		(theorem F yi_take_is ((P K Z A C W class)) #"ym_take P K Z A C W ↔ bytes_seq Z K ∧ W = ym_filled kind_read P K Z A C" (proof Lbiid))
		(theorem F yi_filled_by ((T P K Z A C W class)) #"bytes_seq Z K ∧ W = ym_filled T P K Z A C → (seq_of W K seq_univ ∧ seq_of Z K seq_octets) ∧ yi_accesses T P Z W empty_class A C"
			(proof
				(b #"bytes_seq Z K → seq_of (ym_filled T P K Z A C) K seq_univ" ym_filled_seq)
				(c #"bytes_seq Z K ↔ seq_of Z K seq_octets" seq_bytes)
				(d #"yi_accesses T P Z (ym_filled T P K Z A C) empty_class A C" yi_filled_do)
				(e #"W = ym_filled T P K Z A C ∧ yi_accesses T P Z (ym_filled T P K Z A C) empty_class A C → yi_accesses T P Z W empty_class A C" yi_acc_eq)
				(f #"W = ym_filled T P K Z A C ∧ seq_of (ym_filled T P K Z A C) K seq_univ → seq_of W K seq_univ" yi_seq_eq)
				(by taut b c d e f)))
		(theorem F yi_filled_set ((T P K Z A C class) (bound w set)) #"bytes_seq Z K → ∃ w w = ym_filled T P K Z A C"
			(proof
				(a #"bytes_seq Z K → seq_of (ym_filled T P K Z A C) K seq_univ" ym_filled_seq)
				(b #"seq_of (ym_filled T P K Z A C) K seq_univ → ∃ w w = ym_filled T P K Z A C" (!! seq_materialize w))
				(by taut a b)))
		(theorem F yi_zero_octet ((x set)) #"x = mz → word_below word_mod8 x"
			(proof
				(a #"paLT mz word_mod8" (by lia))
				(b #"x = mz → (paLT x word_mod8 ↔ paLT mz word_mod8)" (by congr))
				(c #"x = mz → (pNat x ↔ pNat mz)" (by congr))
				(d #"pNat x → finiteNat x" lit_fin)
				(z #"pNat mz" pZeroNat)
				(e #"finiteNat x ∧ paLT x word_mod8 → word_below word_mod8 x" Lid)
				(by taut a b c d z e)))
		(theorem F yi_zeros ((K class)) #"pNat K → bytes_seq (seq_rep mz K) K"
			(proof
				(a #"pNat K → x ∈_class seq_octets → seq_of (seq_rep x K) K seq_octets" seq_repSeq)
				(b #"x ∈_class seq_octets ↔ word_below word_mod8 x" seq_octetsAt)
				(c #"bytes_seq (seq_rep x K) K ↔ seq_of (seq_rep x K) K seq_octets" seq_bytes)
				(d #"x = mz → word_below word_mod8 x" yi_zero_octet)
				(e #"x = mz → (bytes_seq (seq_rep x K) K ↔ bytes_seq (seq_rep mz K) K)" (by congr))
				(f #"x = mz → pNat K → bytes_seq (seq_rep mz K) K" (by taut a b c d e))
				(ax_mp yi_set0 (!! yi_val0 x f))))
		(theorem F yi_zeros_set ((K class) (bound z set)) #"pNat K → ∃ z bytes_seq z K"
			(proof
				(a #"pNat K → bytes_seq (seq_rep mz K) K" yi_zeros)
				(b #"seq_of (seq_rep mz K) K seq_octets → ∃ z z = seq_rep mz K" (!! seq_materialize z))
				(c #"bytes_seq (seq_rep mz K) K ↔ seq_of (seq_rep mz K) K seq_octets" seq_bytes)
				(d #"z = seq_rep mz K → (bytes_seq z K ↔ bytes_seq (seq_rep mz K) K)" (by congr))
				(e #"pNat K → z = seq_rep mz K → bytes_seq z K" (by taut a d))
				(f #"pNat K → (∃ z z = seq_rep mz K) → ∃ z bytes_seq z K" (!! eximd z e))
				(by taut a b c f)))
		(theorem F yi_forget_only ((M class) (u g d c e t n a b j set)) #"yi_dos M g d c e t n (ym_forget a b) j u → ym_forget_step M g d c e t n (ym_forget a b) j u"
			(proof
				(b1 #"ym_fence_step g d c e t n (ym_forget a b) j u → ym_forget_step M g d c e t n (ym_forget a b) j u" (by cases (open ym_fence_step)))
				(b2 #"ym_do_step M g d c e t n (ym_forget a b) j u → ym_forget_step M g d c e t n (ym_forget a b) j u" (by cases (open ym_do_step)))
				(by taut b1 b2 (yi_dos M g d c e t n (ym_forget a b) j u))))
		(theorem F yi_forget_way ((M class) (u g d c e t n a b j g2 d2 c2 e2 t2 n2 k2 set) (bound p k z w set) (Q wff)
				(h #"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ ym_fill p k z empty_class c w) ∧ (((g2 = g ∧ k2 = j) ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n k)) ∧ e2 = e) → Q"))
			#"ym_forget_step M g d c e t n (ym_forget a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof (by cases (open ym_forget_step) h)))
		(theorem F yi_forget_does ((M class) (Q wff) (u g d c e t n a b j g2 d2 c2 e2 t2 n2 k2 s m h m2 h2 o r p k v set) (bound z set)
				(q #"(bytes_seq z k ∧ (m2 = seq_write m p z k ∧ h2 = h)) ∧ ((g2 = g ∧ k2 = j) ∧ e2 = e) → Q"))
			#"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ ((pNat p ∧ pNat k) ∧ (yi_pairs m ∧ yi_env g))) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_forget_step M g d c e t n (ym_forget a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof
				(e1 #"yi_env g → yb_at g a (yb_bv u40) p ∧ yb_at g a (yb_bv u40) p1 → p1 = p" yi_at_word)
				(e2b #"yi_env g → yb_at g b (yb_bv u40) k ∧ yb_at g b (yb_bv u40) k1 → k1 = k" yi_at_word)
				(cf #"p1 = p ∧ k1 = k → (ym_fill p1 k1 z empty_class c w ↔ ym_fill p k z empty_class c w)" (by congr))
				(cn #"k1 = k → pAdd n k1 = pAdd n k" (by congr))
				(c3 #"n2 = pAdd n k1 ∧ k1 = k → n2 = pAdd n k" (mEqTrd anl (Lsyl cn anr)))
				(f1 #"ym_fill p k z empty_class c w ↔ bytes_seq z k ∧ w = ym_filled kind_write p k z empty_class c" yi_fill_is)
				(f2 #"bytes_seq z k ∧ w = ym_filled kind_write p k z empty_class c → (seq_of w k seq_univ ∧ seq_of z k seq_octets) ∧ yi_accesses kind_write p z w empty_class empty_class c" yi_filled_by)
				(w1 #"(ym_inv s ∧ s = ym_state g d c e t n v) ∧ (seq_of w k seq_univ ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n k)) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → yi_does w m h k m2 h2" yi_new)
				(l1 #"((seq_of z k seq_octets ∧ yi_accesses kind_write p z w empty_class empty_class c) ∧ pNat p) ∧ yi_pairs m → yi_does w m h k m2 h2 → m2 = seq_write m p z k ∧ h2 = h" yi_stores)
				(z0 #"((yb_at g a (yb_bv u40) p1 ∧ yb_at g b (yb_bv u40) k1) ∧ ym_fill p1 k1 z empty_class c w) ∧ (((g2 = g ∧ k2 = j) ∧ (t2 = bytes_cat t n w ∧ n2 = pAdd n k1)) ∧ e2 = e) → (((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ ((pNat p ∧ pNat k) ∧ (yi_pairs m ∧ yi_env g))) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → Q" (by taut e1 e2b cf c3 f1 f2 w1 l1 q))
				(way #"ym_forget_step M g d c e t n (ym_forget a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → (((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ ((pNat p ∧ pNat k) ∧ (yi_pairs m ∧ yi_env g))) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → Q" (!! yi_forget_way p1 k1 z w z0))
				(by taut way)))
		(theorem F yi_forget_make ((M class) (u g d c e t n a b j p k z w set))
			#"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ym_fill p k z empty_class c w) ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ym_forget_step M g d c e t n (ym_forget a b) j u"
			(proof (by builds (open ym_forget_step))))
		(theorem F yi_forget_some ((M class) (g d c e t n a b j p k set) (bound u set))
			#"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u yi_dos M g d c e t n (ym_forget a b) j u"
			(proof
				(a1 #"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ym_fill p k z empty_class c w) ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ym_forget_step M g d c e t n (ym_forget a b) j u" yi_forget_make)
				(a2 #"u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ym_fill p k z empty_class c w → yi_dos M g d c e t n (ym_forget a b) j u" (by taut a1 (yi_dos M g d c e t n (ym_forget a b) j u)))
				(a3 #"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ym_fill p k z empty_class c w → ∃ u yi_dos M g d c e t n (ym_forget a b) j u" (!! yi_made u ym_pair_set a2))
				(f1 #"ym_fill p k z empty_class c w ↔ bytes_seq z k ∧ w = ym_filled kind_write p k z empty_class c" yi_fill_is)
				(a4 #"w = ym_filled kind_write p k z empty_class c → bytes_seq z k → (yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) → ∃ u yi_dos M g d c e t n (ym_forget a b) j u" (by taut a3 f1))
				(a5 #"(∃ w w = ym_filled kind_write p k z empty_class c) → bytes_seq z k → (yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) → ∃ u yi_dos M g d c e t n (ym_forget a b) j u" (!! eex w a4))
				(s1 #"bytes_seq z k → ∃ w w = ym_filled kind_write p k z empty_class c" (!! yi_filled_set w))
				(a6 #"bytes_seq z k → (yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) → ∃ u yi_dos M g d c e t n (ym_forget a b) j u" (by taut a5 s1))
				(a7 #"(∃ z bytes_seq z k) → (yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) → ∃ u yi_dos M g d c e t n (ym_forget a b) j u" (!! eex z a6))
				(s2 #"pNat k → ∃ z bytes_seq z k" (!! yi_zeros_set z))
				(by taut a7 s2)))
		(theorem F yi_forget_at ((P L I F class) (g j m h a b p k set) (bound z set))
			#"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k) → ∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h) → yi_body P L I F g (yb_do (ym_forget a b) j) m h"
			(proof
				(s1 #"((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ pNat k → ∃ u yi_dos m g d c e t n (ym_forget a b) j u" (!! yi_forget_some u))
				(some #"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k)) ∧ ∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h) → ∃ u yi_dos m g d c e t n (ym_forget a b) j u" (by taut s1))
				(mp #"yi_memory m → yi_pairs m" anl)
				(sq #"bytes_seq z1 k ↔ seq_of z1 k seq_octets" seq_bytes)
				(wm #"yi_memory m ∧ (seq_of z1 k seq_octets ∧ pNat p) → yi_memory (seq_write m p z1 k)" yi_write_memory)
				(cm #"m2 = seq_write m p z1 k → (yi_memory m2 ↔ yi_memory (seq_write m p z1 k))" (by congr))
				(cg #"g2 = g → (yi_env g2 ↔ yi_env g)" (by congr))
				(cb #"((g2 = g ∧ k2 = j) ∧ (m2 = seq_write m p z1 k ∧ h2 = h)) → (yi_body P L I F g2 k2 m2 h2 ↔ yi_body P L I F g j (seq_write m p z1 k) h)" (by congr))
				(al0 #"∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h) → ∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h)" Lid)
				(al #"∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h) → bytes_seq z1 k → yi_body P L I F g j (seq_write m p z1 k) h" (by inst al0 z1))
				(q #"(bytes_seq z1 k ∧ (m2 = seq_write m p z1 k ∧ h2 = h)) ∧ ((g2 = g ∧ k2 = j) ∧ e2 = e) → (pNat p ∧ (yi_env g ∧ yi_memory m)) ∧ ∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut sq wm cm cg cb al))
				(do #"(((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ ((pNat p ∧ pNat k) ∧ (yi_pairs m ∧ yi_env g))) ∧ (ym_inv s ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_forget_step m g d c e t n (ym_forget a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → (pNat p ∧ (yi_env g ∧ yi_memory m)) ∧ ∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (!! yi_forget_does z1 q))
				(on #"yi_dos m g d c e t n (ym_forget a b) j u → ym_forget_step m g d c e t n (ym_forget a b) j u" yi_forget_only)
				(next #"((((((yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k)) ∧ ∀ z (bytes_seq z k → yi_body P L I F g j (seq_write m p z k) h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n v)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → yi_dos m g d c e t n (ym_forget a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut do on mp))
				(exp (!! yi_do_op u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v2 b9 a1 v f ym_pair_set some next))))
		(define F (classed F 'yi_forget 'yi_forget_at '((j . J) (a . A) (b . B)) '((p . R) (k . K)) '(P L I F (bound z set))
			"((yb_at G A (yb_bv u40) R ∧ yb_at G B (yb_bv u40) K) ∧ (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K)) ∧ (pNat R ∧ pNat K) → ∀ z (bytes_seq z K → yi_body P L I F G J (seq_write M R z K) H) → yi_body P L I F G (yb_do (ym_forget A B) J) M H"))
		# --The ends of a body
		(theorem F yi_branch_let ((P L M class) (Q wff) (u g d c e t n x i j set)) #"yi_step_let P L M g d c e t n (yb_branch x i j) u → Q" (proof (by cases (open yi_step_let))))
		(theorem F yi_branch_do ((M class) (Q wff) (u g d c e t n x i j set)) #"yi_step_do M g d c e t n (yb_branch x i j) u → Q" (proof (by cases (open yi_step_do))))
		(theorem F yi_branch_exit ((Q wff) (u g d c e t n x i j set)) #"ym_exit_step g d c e t n (yb_branch x i j) u → Q" (proof (by cases (open ym_exit_step))))
		(theorem F yi_branch_jump ((P L class) (Q wff) (u g d c e t n x i j set)) #"yi_step_jump P L g d c e t n (yb_branch x i j) u → Q" (proof (by cases (open yi_step_jump))))
		(theorem F yi_branch_way ((P L M class) (Q wff) (u g d c e t n x i j g2 d2 c2 e2 t2 n2 k2 set)
				(h1 #"yb_at g x (yb_bv u1) u1 ∧ (((g2 = g ∧ k2 = i) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q") (h2 #"yb_at g x (yb_bv u1) mz ∧ (((g2 = g ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q"))
			#"yi_step_case P L M g d c e t n (yb_branch x i j) u → u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof
				(a1 #"yi_step_let P L M g d c e t n (yb_branch x i j) u → u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q" yi_branch_let)
				(a2 #"yi_step_do M g d c e t n (yb_branch x i j) u → u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q" yi_branch_do)
				(a3 #"ym_exit_step g d c e t n (yb_branch x i j) u → u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q" yi_branch_exit)
				(a4 #"yi_step_jump P L g d c e t n (yb_branch x i j) u → u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q" yi_branch_jump)
				(a5 #"yi_step_branch g d c e t n (yb_branch x i j) u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q" (by cases (open yi_step_branch) h1 h2))
				(by taut a1 a2 a3 a4 a5 (yi_step_case P L M g d c e t n (yb_branch x i j) u))))
		(theorem F yi_branch_some ((P L M class) (s g d c e t n x i j k set) (bound u set))
			#"(s = ym_state g d c e t n k ∧ k = yb_branch x i j) ∧ (yb_at g x (yb_bv u1) u1 ∨ yb_at g x (yb_bv u1) mz) → ∃ u related (ym_step P L M) s u"
			(proof
				(b1 #"(k = yb_branch x i j ∧ yb_at g x (yb_bv u1) u1) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n i → yi_step_branch g d c e t n k u" (by builds (open yi_step_branch)))
				(b2 #"(k = yb_branch x i j ∧ yb_at g x (yb_bv u1) mz) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n j → yi_step_branch g d c e t n k u" (by builds (open yi_step_branch)))
				(o #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → related (ym_step P L M) s u" yi_step_of)
				(k1 #"u = ym_state g d (union_class c (ym_deps d x)) e t n i → (s = ym_state g d c e t n k ∧ k = yb_branch x i j) ∧ yb_at g x (yb_bv u1) u1 → related (ym_step P L M) s u" (by taut b1 o (yi_step_case P L M g d c e t n k u)))
				(k2 #"u = ym_state g d (union_class c (ym_deps d x)) e t n j → (s = ym_state g d c e t n k ∧ k = yb_branch x i j) ∧ yb_at g x (yb_bv u1) mz → related (ym_step P L M) s u" (by taut b2 o (yi_step_case P L M g d c e t n k u)))
				(m1 #"(s = ym_state g d c e t n k ∧ k = yb_branch x i j) ∧ yb_at g x (yb_bv u1) u1 → ∃ u related (ym_step P L M) s u" (!! yi_made u ym_pair_set k1))
				(m2 #"(s = ym_state g d c e t n k ∧ k = yb_branch x i j) ∧ yb_at g x (yb_bv u1) mz → ∃ u related (ym_step P L M) s u" (!! yi_made u ym_pair_set k2))
				(by taut m1 m2)))
		# A body k that is no jump, no exit and not its end, and has no actions of its own
		(theorem F yi_branch_set ((P L I F class) (g m h x i j k v set))
			#"(k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h)) → yi_body P L I F g k m h"
			(proof
				(cv1 #"v = u1 → (yb_at g x (yb_bv u1) v ↔ yb_at g x (yb_bv u1) u1)" (by congr))
				(cv0 #"v = mz → (yb_at g x (yb_bv u1) v ↔ yb_at g x (yb_bv u1) mz)" (by congr))
				(w1 #"w = u1 → (yb_at g x (yb_bv u1) w ↔ yb_at g x (yb_bv u1) u1)" (by congr))
				(w0 #"w = mz → (yb_at g x (yb_bv u1) w ↔ yb_at g x (yb_bv u1) mz)" (by congr))
				(on #"yi_env g → yb_at g x (yb_bv u1) v ∧ yb_at g x (yb_bv u1) w → w = v" yi_at_wide)
				(t1 #"w = u1 ∧ w = v → v = u1" (mEqTrd (opsSym anr) anl))
				(t0 #"w = mz ∧ w = v → v = mz" (mEqTrd (opsSym anr) anl))
				(r1 #"w = u1 → yi_env g → yb_at g x (yb_bv u1) v → yb_at g x (yb_bv u1) u1 → v = u1" (by taut on w1 t1))
				(r0 #"w = mz → yi_env g → yb_at g x (yb_bv u1) v → yb_at g x (yb_bv u1) mz → v = mz" (by taut on w0 t0))
				(q1 #"yi_env g → yb_at g x (yb_bv u1) v → yb_at g x (yb_bv u1) u1 → v = u1" (ax_mp yi_set1 (!! yi_val0 w r1)))
				(q0 #"yi_env g → yb_at g x (yb_bv u1) v → yb_at g x (yb_bv u1) mz → v = mz" (ax_mp yi_set0 (!! yi_val0 w r0)))
				(so #"(s = ym_state g d c e t n k ∧ k = yb_branch x i j) ∧ (yb_at g x (yb_bv u1) u1 ∨ yb_at g x (yb_bv u1) mz) → ∃ u related (ym_step P L m) s u" (!! yi_branch_some u))
				(some #"((k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h))) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) → ∃ u related (ym_step P L m) s u" (by taut so cv1 cv0))
				(co #"s = ym_state g d c e t n k ∧ related (ym_step P L m) s u → yi_step_case P L m g d c e t n k u" yi_case_of)
				(cc #"k = yb_branch x i j → (yi_step_case P L m g d c e t n k u ↔ yi_step_case P L m g d c e t n (yb_branch x i j) u)" (by congr))
				(sa #"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (t2 = t ∧ n2 = n) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → m2 = m ∧ h2 = h" yi_same)
				(ce #"g2 = g → (yi_env g2 ↔ yi_env g)" (by congr))
				(cm #"m2 = m → (yi_memory m2 ↔ yi_memory m)" (by congr))
				(cbi #"((g2 = g ∧ k2 = i) ∧ (m2 = m ∧ h2 = h)) → (yi_body P L I F g2 k2 m2 h2 ↔ yi_body P L I F g i m h)" (by congr))
				(cbj #"((g2 = g ∧ k2 = j) ∧ (m2 = m ∧ h2 = h)) → (yi_body P L I F g2 k2 m2 h2 ↔ yi_body P L I F g j m h)" (by congr))
				(y1 #"yb_at g x (yb_bv u1) u1 ∧ (((g2 = g ∧ k2 = i) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → (((k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h))) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut q1 sa ce cm cbi))
				(y0 #"yb_at g x (yb_bv u1) mz ∧ (((g2 = g ∧ k2 = j) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → (((k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h))) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut q0 sa ce cm cbj))
				(way #"yi_step_case P L m g d c e t n (yb_branch x i j) u → u = ym_state g2 d2 c2 e2 t2 n2 k2 → (((k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h))) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (yi_branch_way y1 y0))
				(next #"(((k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h))) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut co cc way))
				(nb0 #"k = yb_branch x i j ∧ k = yb_jump b a → ¬ T." (by cases))
				(ni0 #"k = yb_branch x i j ∧ k = yb_jumpInd v2 a → ¬ T." (by cases))
				(nz0 #"k = yb_branch x i j ∧ k = mz → ¬ T." (by cases))
				(nb #"(k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h)) → ¬ k = yb_jump b a" (by taut nb0))
				(ni #"(k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h)) → ¬ k = yb_jumpInd v2 a" (by taut ni0))
				(nz #"(k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h)) → ¬ k = mz" (by taut nz0))
				(!! yi_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v2 b a nb ni nz some next)))
		(theorem F yi_branch_at ((P L I F class) (g i j m h x v set))
			#"yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz) → (v = u1 → yi_body P L I F g i m h) → (v = mz → yi_body P L I F g j m h) → yi_body P L I F g (yb_branch x i j) m h"
			(proof
				(a #"(k = yb_branch x i j ∧ (yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz))) ∧ ((v = u1 → yi_body P L I F g i m h) ∧ (v = mz → yi_body P L I F g j m h)) → yi_body P L I F g k m h" yi_branch_set)
				(b #"k = yb_branch x i j → (yi_body P L I F g k m h ↔ yi_body P L I F g (yb_branch x i j) m h)" (by congr))
				(c0 #"k = yb_branch x i j → yb_at g x (yb_bv u1) v ∧ (v = u1 ∨ v = mz) → (v = u1 → yi_body P L I F g i m h) → (v = mz → yi_body P L I F g j m h) → yi_body P L I F g (yb_branch x i j) m h" (by taut a b))
				(ax_mp ym_pair_set (!! eex k c0))))
		(define F (classed F 'yi_branch 'yi_branch_at '((i . J) (j . K) (x . X)) '((v . W)) '(P L I F)
			"yb_at G X (yb_bv u1) W ∧ (W = u1 ∨ W = mz) → (W = u1 → yi_body P L I F G J M H) → (W = mz → yi_body P L I F G K M H) → yi_body P L I F G (yb_branch X J K) M H"))
		# A body with no step inside of it
		(theorem F yi_stop ((bound d c e t n s x y b a z p set) (P L I F class) (g k m h set) (H wff)
				(go #"H → yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I")
				(en #"H → k = mz → ∃ z ∃ p (h = pr (linux_amd64_exitEvent z) p ∧ pair z (pair m p) ∈ F)")
				(some #"H ∧ s = ym_state g d c e t n k → ¬ ym_stuck P L m s")
				(no #"H ∧ (s = ym_state g d c e t n k ∧ x = pair s (pair m h)) → related (yi_inner P L) x y → yi_from P L I F y"))
			#"H → yi_body P L I F g k m h"
			(proof
				(w #"s = ym_state g d c e t n k ∧ ym_wrong s → e = u1" yi_not_wrong)
				(g1 #"H → ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)" (!! iald b (!! iald a go)))
				(f0 #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → (((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ p (h = pr (linux_amd64_exitEvent z) p ∧ pair z (pair m p) ∈ F))))" (by taut some w g1 en))
				(f #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_fine P L I F x" (!! yi_fine_of b a z p f0))
				(n1 #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → related (yi_inner P L) x y → yi_from P L I F y" (by taut no))
				(n2b #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → ∀ y (related (yi_inner P L) x y → yi_from P L I F y)" (!! iald y n1))
				(by1 #"yi_fine P L I F x → ∀ y (related (yi_inner P L) x y → yi_from P L I F y) → yi_from P L I F x" (!! yi_from_by y))
				(all #"H ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" (by taut f n2b by1))
				(!! yi_body_of d c e t n s x all)))
		# --Behind an exit
		(theorem F yi_end_case ((P L M class) (Q wff) (u g d c e t n k set)) #"yi_step_case P L M g d c e t n k u → k = mz → Q"
			(proof
				(a1 #"yi_step_let P L M g d c e t n k u ∧ k = mz → Q" (by cases (open yi_step_let)))
				(a2 #"yi_step_do M g d c e t n k u ∧ k = mz → Q" (by cases (open yi_step_do)))
				(a3 #"ym_exit_step g d c e t n k u ∧ k = mz → Q" (by cases (open ym_exit_step)))
				(a4 #"yi_step_jump P L g d c e t n k u ∧ k = mz → Q" (by cases (open yi_step_jump)))
				(a5 #"yi_step_branch g d c e t n k u ∧ k = mz → Q" (by cases (open yi_step_branch)))
				(by taut a1 a2 a3 a4 a5 (yi_step_case P L M g d c e t n k u))))
		(theorem F yi_end_ok ((P L M class) (g d c e t n s k set)) #"s = ym_state g d c e t n k ∧ k = mz → ¬ ym_stuck P L M s"
			(proof
				(a #"s = ym_state g d c e t n k ∧ k = mz → s = ym_state g d c e t n mz" yi_state_body)
				(b #"s = ym_state g d c e t n k ∧ k = mz → ∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 s = ym_state g1 d1 c1 e1 t1 n1 mz" (by exi a g d c e t n))
				(sk #"ym_stuck P L M s → ¬ (∃ u related (ym_step P L M) s u) ∧ ¬ (∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ n1 s = ym_state g1 d1 c1 e1 t1 n1 mz)" Lid)
				(by taut b sk)))
		(theorem F yi_end ((P L I F class) (g k m h z y set)) #"(k = mz ∧ h = pr (linux_amd64_exitEvent z) y) ∧ pair z (pair m y) ∈ F → yi_body P L I F g k m h"
			(proof
				(nb0 #"k = mz ∧ k = yb_jump b a → ¬ T." (by cases))
				(ni0 #"k = mz ∧ k = yb_jumpInd v a → ¬ T." (by cases))
				(nb #"k = mz → ¬ k = yb_jump b a" (by taut nb0))
				(ni #"k = mz → ¬ k = yb_jumpInd v a" (by taut ni0))
				(go0 #"k = mz → ¬ yi_goes P L g k b f9" (!! yi_goes_none v a nb ni))
				(go #"(k = mz ∧ h = pr (linux_amd64_exitEvent z) y) ∧ pair z (pair m y) ∈ F → yi_goes P L g k b f9 → pair b (pair f9 (pair m h)) ∈ I" (by taut go0))
				(e00 #"h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F → h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F" Lid)
				(e0 #"h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ F)" (by exi e00 z y))
				(en #"(k = mz ∧ h = pr (linux_amd64_exitEvent z) y) ∧ pair z (pair m y) ∈ F → k = mz → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ F)" (by taut e0))
				(sk #"s = ym_state g d c e t n k ∧ k = mz → ¬ ym_stuck P L m s" yi_end_ok)
				(some #"((k = mz ∧ h = pr (linux_amd64_exitEvent z) y) ∧ pair z (pair m y) ∈ F) ∧ s = ym_state g d c e t n k → ¬ ym_stuck P L m s" (by taut sk))
				(ca #"s = ym_state g d c e t n k ∧ related (ym_step P L m) s u → yi_step_case P L m g d c e t n k u" yi_case_of)
				(cb #"yi_step_case P L m g d c e t n k u → k = mz → yi_from P L I F p" yi_end_case)
				(st #"(p = pair u (pair m2 h2) ∧ (related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → k = mz ∧ s = ym_state g d c e t n k → yi_from P L I F p" (by taut ca cb))
				(us #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ related (yq_step P L) x p → k = mz ∧ s = ym_state g d c e t n k → yi_from P L I F p" (!! yi_step_use u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r st))
				(inn #"related (yi_inner P L) x p ↔ related (yq_step P L) x p ∧ ¬ yi_jumps x" (by member))
				(no #"((k = mz ∧ h = pr (linux_amd64_exitEvent z) y) ∧ pair z (pair m y) ∈ F) ∧ (s = ym_state g d c e t n k ∧ x = pair s (pair m h)) → related (yi_inner P L) x p → yi_from P L I F p" (by taut us inn))
				(!! yi_stop d c e t n s x p b f9 z1 y1 go en some no)))
		(theorem F yi_running_mz ((y set)) #"y = mz → ym_running y"
			(proof
				(a #"y = mz ∧ y = pr (linux_amd64_exitEvent c) t → ¬ T." (by cases))
				(b #"y = mz → y = pr (linux_amd64_exitEvent c) t → ¬ T." (by taut a))
				(d #"y = mz → (∃ c ∃ t y = pr (linux_amd64_exitEvent c) t) → ¬ T." (!! opsElim c (!! opsElim t b)))
				(e #"y = mz → ¬ ∃ c ∃ t y = pr (linux_amd64_exitEvent c) t" (by taut d))
				e))
		(theorem F yi_exit_make ((g d c e t n k x z y u set)) #"((k = linux_amd64_exit x ∧ yb_at g x (yb_bv u40) z) ∧ ym_running y) ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent z) (ym_deps d x) c)) (pAdd n u2) mz → ym_exit_step g d c e t n k u"
			(proof (by builds (open ym_exit_step))))
		(theorem F yi_exit_some ((P L M class) (s g d c e t n k x z set) (bound u set)) #"(s = ym_state g d c e t n k ∧ k = linux_amd64_exit x) ∧ yb_at g x (yb_bv u40) z → ∃ u related (ym_step P L M) s u"
			(proof
				(r #"y = mz → ym_running y" yi_running_mz)
				(b1 #"((k = linux_amd64_exit x ∧ yb_at g x (yb_bv u40) z) ∧ ym_running y) ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent z) (ym_deps d x) c)) (pAdd n u2) mz → ym_exit_step g d c e t n k u" yi_exit_make)
				(o #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → related (ym_step P L M) s u" yi_step_of)
				(k1 #"u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent z) (ym_deps d x) c)) (pAdd n u2) mz → y = mz ∧ ((s = ym_state g d c e t n k ∧ k = linux_amd64_exit x) ∧ yb_at g x (yb_bv u40) z) → related (ym_step P L M) s u" (by taut r b1 o (yi_step_case P L M g d c e t n k u)))
				(k2 #"y = mz ∧ ((s = ym_state g d c e t n k ∧ k = linux_amd64_exit x) ∧ yb_at g x (yb_bv u40) z) → ∃ u related (ym_step P L M) s u" (!! yi_made u ym_pair_set k1))
				(k3 #"y = mz → (s = ym_state g d c e t n k ∧ k = linux_amd64_exit x) ∧ yb_at g x (yb_bv u40) z → ∃ u related (ym_step P L M) s u" (exp k2))
				(ax_mp yi_set0 (!! eex y k3))))
		(theorem F yi_exit_way ((Q wff) (u g d c e t n x g2 d2 c2 e2 t2 n2 k2 set) (bound z y set)
				(q #"(yb_at g x (yb_bv u40) z ∧ ym_running y) ∧ (((g2 = g ∧ k2 = mz) ∧ (t2 = bytes_cat t n (ym_emit y (linux_amd64_exitEvent z) (ym_deps d x) c) ∧ n2 = pAdd n u2)) ∧ e2 = e) → Q"))
			#"ym_exit_step g d c e t n (linux_amd64_exit x) u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof (by cases (open ym_exit_step) q)))
		(theorem F yi_emit_new ((E D C class) (s g d c e t n k t2 n2 m h m2 h2 o r y set))
			#"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (t2 = bytes_cat t n (ym_emit y E D C) ∧ n2 = pAdd n u2) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → m2 = m ∧ h2 = pr E h"
			(proof
				(sq #"seq_of (ym_emit y E D C) u2 seq_univ" (ym_two_seq ym_pair_set ym_pair_set))
				(w1 #"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (seq_of (ym_emit y E D C) u2 seq_univ ∧ (t2 = bytes_cat t n (ym_emit y E D C) ∧ n2 = pAdd n u2)) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → yi_does (ym_emit y E D C) m h u2 m2 h2" yi_new)
				(l #"yi_does (ym_emit y E D C) m h u2 m2 h2 → y = h ∧ (m2 = m ∧ h2 = pr E h)" yi_emits)
				(by taut sq w1 l)))
		(theorem F yi_exit_does ((P L I F class) (u g d c e t n x g2 d2 c2 e2 t2 n2 k2 s m h m2 h2 o r v z set))
			#"((yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) ∧ ((yi_env g ∧ yi_memory m) ∧ (ym_inv s ∧ s = ym_state g d c e t n v))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_exit_step g d c e t n (linux_amd64_exit x) u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"
			(proof
				(e1 #"yi_env g → yb_at g x (yb_bv u40) z ∧ yb_at g x (yb_bv u40) z1 → z1 = z" yi_at_word)
				(emi #"(ym_inv s ∧ s = ym_state g d c e t n v) ∧ (t2 = bytes_cat t n (ym_emit y (linux_amd64_exitEvent z1) (ym_deps d x) c) ∧ n2 = pAdd n u2) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → m2 = m ∧ h2 = pr (linux_amd64_exitEvent z1) h" yi_emit_new)
				(cf #"z1 = z ∧ m2 = m → (pair z1 (pair m2 h) ∈ F ↔ pair z (pair m h) ∈ F)" (by congr))
				(ce #"g2 = g → (yi_env g2 ↔ yi_env g)" (by congr))
				(cm #"m2 = m → (yi_memory m2 ↔ yi_memory m)" (by congr))
				(en #"(k2 = mz ∧ h2 = pr (linux_amd64_exitEvent z1) h) ∧ pair z1 (pair m2 h) ∈ F → yi_body P L I F g2 k2 m2 h2" yi_end)
				(q #"(yb_at g x (yb_bv u40) z1 ∧ ym_running y) ∧ (((g2 = g ∧ k2 = mz) ∧ (t2 = bytes_cat t n (ym_emit y (linux_amd64_exitEvent z1) (ym_deps d x) c) ∧ n2 = pAdd n u2)) ∧ e2 = e) → ((yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) ∧ ((yi_env g ∧ yi_memory m) ∧ (ym_inv s ∧ s = ym_state g d c e t n v))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut e1 emi cf ce cm en))
				(way #"ym_exit_step g d c e t n (linux_amd64_exit x) u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) ∧ ((yi_env g ∧ yi_memory m) ∧ (ym_inv s ∧ s = ym_state g d c e t n v))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (!! yi_exit_way z1 y q))
				(by taut way)))
		(theorem F yi_exit_at ((P L I F class) (g x m h z set)) #"yb_at g x (yb_bv u40) z → pair z (pair m h) ∈ F → yi_body P L I F g (linux_amd64_exit x) m h"
			(proof
				(nb0 #"k = linux_amd64_exit x ∧ k = yb_jump b a → ¬ T." (by cases))
				(ni0 #"k = linux_amd64_exit x ∧ k = yb_jumpInd v2 a → ¬ T." (by cases))
				(nz0 #"k = linux_amd64_exit x ∧ k = mz → ¬ T." (by cases))
				(nb #"k = linux_amd64_exit x ∧ (yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) → ¬ k = yb_jump b a" (by taut nb0))
				(ni #"k = linux_amd64_exit x ∧ (yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) → ¬ k = yb_jumpInd v2 a" (by taut ni0))
				(nz #"k = linux_amd64_exit x ∧ (yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) → ¬ k = mz" (by taut nz0))
				(so #"(s = ym_state g d c e t n k ∧ k = linux_amd64_exit x) ∧ yb_at g x (yb_bv u40) z → ∃ u related (ym_step P L m) s u" (!! yi_exit_some u))
				(some #"(k = linux_amd64_exit x ∧ (yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F)) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) → ∃ u related (ym_step P L m) s u" (by taut so))
				(co #"s = ym_state g d c e t n k ∧ related (ym_step P L m) s u → yi_step_case P L m g d c e t n k u" yi_case_of)
				(cc #"k = linux_amd64_exit x → (yi_step_case P L m g d c e t n k u ↔ yi_step_case P L m g d c e t n (linux_amd64_exit x) u)" (by congr))
				(ex #"yi_step_case P L m g d c e t n (linux_amd64_exit x) u → ym_exit_step g d c e t n (linux_amd64_exit x) u" yi_exit_of)
				(do #"((yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) ∧ ((yi_env g ∧ yi_memory m) ∧ (ym_inv s ∧ s = ym_state g d c e t n k))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_exit_step g d c e t n (linux_amd64_exit x) u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" yi_exit_does)
				(next #"((k = linux_amd64_exit x ∧ (yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F)) ∧ (s = ym_state g d c e t n k ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut co cc ex do))
				(z1 #"k = linux_amd64_exit x ∧ (yb_at g x (yb_bv u40) z ∧ pair z (pair m h) ∈ F) → yi_body P L I F g k m h" (!! yi_by u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v2 b a nb ni nz some next))
				(z2 #"k = linux_amd64_exit x → (yi_body P L I F g k m h ↔ yi_body P L I F g (linux_amd64_exit x) m h)" (by congr))
				(z3 #"k = linux_amd64_exit x → yb_at g x (yb_bv u40) z → pair z (pair m h) ∈ F → yi_body P L I F g (linux_amd64_exit x) m h" (by taut z1 z2))
				(ax_mp ym_pair_set (!! eex k z3))))
		(define F (classed F 'yi_exit 'yi_exit_at '((x . X)) '((z . W)) '(P L I F)
			"yb_at G X (yb_bv u40) W → pair W (pair M H) ∈ F → yi_body P L I F G (linux_amd64_exit X) M H"))
		# --Jumps
		(theorem F yi_jumps_of ((x s g d c e t n k b a z set)) #"(x = pair s z ∧ s = ym_state g d c e t n k) ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → yi_jumps x"
			(proof
				(cj #"k = yb_jump b a → pair (ym_state g d c e t n k) z = pair (ym_state g d c e t n (yb_jump b a)) z" (by congr))
				(ck #"k = yb_jumpInd b a → pair (ym_state g d c e t n k) z = pair (ym_state g d c e t n (yb_jumpInd b a)) z" (by congr))
				(cs #"s = ym_state g d c e t n k → pair s z = pair (ym_state g d c e t n k) z" (by congr))
				(b1 #"(x = pair s z ∧ s = ym_state g d c e t n k) ∧ k = yb_jump b a → x = pair (ym_state g d c e t n (yb_jump b a)) z ∨ x = pair (ym_state g d c e t n (yb_jumpInd b a)) z" (orld (mEqTrd anll (mEqTrd (Lsyl cs anlr) (Lsyl cj anr)))))
				(b2 #"(x = pair s z ∧ s = ym_state g d c e t n k) ∧ k = yb_jumpInd b a → x = pair (ym_state g d c e t n (yb_jump b a)) z ∨ x = pair (ym_state g d c e t n (yb_jumpInd b a)) z" (orrd (mEqTrd anll (mEqTrd (Lsyl cs anlr) (Lsyl ck anr)))))
				(e1 #"(x = pair s z ∧ s = ym_state g d c e t n k) ∧ k = yb_jump b a → yi_jumps x" (by exi b1 g d c e t n b a z))
				(e2b #"(x = pair s z ∧ s = ym_state g d c e t n k) ∧ k = yb_jumpInd b a → yi_jumps x" (by exi b2 g d c e t n b a z))
				(by taut e1 e2b)))
		(theorem F yi_jumps_not ((P L class) (Q wff) (x y s g d c e t n k b a m h set)) #"(s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → related (yi_inner P L) x y → Q"
			(proof
				(j #"(x = pair s z ∧ s = ym_state g d c e t n k) ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → yi_jumps x" yi_jumps_of)
				(pc #"z = pair m h → pair s z = pair s (pair m h)" (by congr))
				(px #"x = pair s (pair m h) ∧ z = pair m h → x = pair s z" (mEqTrd anl (opsSym (Lsyl pc anr))))
				(j2 #"z = pair m h → (s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → yi_jumps x" (by taut j px))
				(j3 #"(s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → yi_jumps x" (ax_mp ym_pair_set (!! eex z j2)))
				(inn #"related (yi_inner P L) x y ↔ related (yq_step P L) x y ∧ ¬ yi_jumps x" (by member))
				(by taut j3 inn)))
		(theorem F yi_jump_goes ((P L class) (g k b a b1 a1 set) (A class)) #"yi_goes P L g k b1 A ∧ k = yb_jump b a → b1 = b ∧ A = yb_args g a"
			(proof (by cases (open yi_goes))))
		(theorem F yi_jump_make ((P L class) (g d c e t n k b a j u set)) #"((k = yb_jump b a ∧ yb_argsOk g a) ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j → yi_step_jump P L g d c e t n k u"
			(proof (by builds (open yi_step_jump))))
		(theorem F yi_jump_some ((P L M class) (s g d c e t n k b a j set) (bound u set)) #"(s = ym_state g d c e t n k ∧ k = yb_jump b a) ∧ (yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) → ∃ u related (ym_step P L M) s u"
			(proof
				(b1 #"((k = yb_jump b a ∧ yb_argsOk g a) ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j → yi_step_jump P L g d c e t n k u" yi_jump_make)
				(o #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → related (ym_step P L M) s u" yi_step_of)
				(k1 #"u = ym_state (yb_args g a) (ym_deps_args d a) c e t n j → (s = ym_state g d c e t n k ∧ k = yb_jump b a) ∧ (yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) → related (ym_step P L M) s u" (by taut b1 o (yi_step_case P L M g d c e t n k u)))
				(!! yi_made u ym_pair_set k1)))
		(theorem F yi_not_stuck ((P L M class) (s set) (bound u set)) #"(∃ u related (ym_step P L M) s u) → ¬ ym_stuck P L M s"
			(proof
				(sk #"ym_stuck P L M s → ¬ (∃ u related (ym_step P L M) s u) ∧ ¬ (∃ gx ∃ dx ∃ cx ∃ ex ∃ tx ∃ nx s = ym_state gx dx cx ex tx nx mz)" Lid)
				(by taut sk)))
		(theorem F yi_jump_at ((P L I F class) (g b a m h j set))
			#"yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I → yi_body P L I F g (yb_jump b a) m h"
			(proof
				(gs #"yi_goes P L g k b1 a1 ∧ k = yb_jump b a → b1 = b ∧ a1 = yb_args g a" (! yi_jump_goes P L g k b a b1 a1 a1))
				(cg #"b1 = b ∧ a1 = yb_args g a → (pair b1 (pair a1 (pair m h)) ∈ I ↔ pair b (pair (yb_args g a) (pair m h)) ∈ I)" (by congr))
				(go #"k = yb_jump b a ∧ ((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) ∧ pair b (pair (yb_args g a) (pair m h)) ∈ I) → yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ I" (by taut gs cg))
				(nz0 #"k = yb_jump b a ∧ k = mz → ¬ T." (by cases))
				(ne1 #"k = yb_jump b a ∧ ((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) ∧ pair b (pair (yb_args g a) (pair m h)) ∈ I) → k = mz → ∃ z ∃ p (h = pr (linux_amd64_exitEvent z) p ∧ pair z (pair m p) ∈ F)" (by taut nz0))
				(so #"(s = ym_state g d c e t n k ∧ k = yb_jump b a) ∧ (yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) → ∃ u related (ym_step P L m) s u" (!! yi_jump_some u))
				(ns #"(∃ u related (ym_step P L m) s u) → ¬ ym_stuck P L m s" (!! yi_not_stuck u))
				(some #"(k = yb_jump b a ∧ ((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) ∧ pair b (pair (yb_args g a) (pair m h)) ∈ I)) ∧ s = ym_state g d c e t n k → ¬ ym_stuck P L m s" (by taut so ns))
				(nj #"(s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → related (yi_inner P L) x y → yi_from P L I F y" yi_jumps_not)
				(no #"(k = yb_jump b a ∧ ((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) ∧ pair b (pair (yb_args g a) (pair m h)) ∈ I)) ∧ (s = ym_state g d c e t n k ∧ x = pair s (pair m h)) → related (yi_inner P L) x y → yi_from P L I F y" (by taut nj))
				(z1 #"k = yb_jump b a ∧ ((yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P) ∧ pair b (pair (yb_args g a) (pair m h)) ∈ I) → yi_body P L I F g k m h" (!! yi_stop d c e t n s x y b1 a1 z p go ne1 some no))
				(z2 #"k = yb_jump b a → (yi_body P L I F g k m h ↔ yi_body P L I F g (yb_jump b a) m h)" (by congr))
				(z3 #"k = yb_jump b a → yb_argsOk g a ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I → yi_body P L I F g (yb_jump b a) m h" (by taut z1 z2))
				(ax_mp ym_pair_set (!! eex k z3))))
		(define F (classed F 'yi_jump 'yi_jump_at '((b . B) (a . A) (j . J)) '() '(P L I F)
			"yb_argsOk G A ∧ pr B (pr (yb_types (yb_args G A)) J) ∈ P → pair B (pair (yb_args G A) (pair M H)) ∈ I → yi_body P L I F G (yb_jump B A) M H"))
		(theorem F yi_at_same ((G K class) (a w w1 set)) #"yi_env G → yb_at G a (yb_code K) w ∧ yb_at G a (yb_code K) w1 → w1 = w"
			(proof
				(e #"yi_env G ∧ (is_set (pr (yb_code K) w) ∧ is_set (pr (yb_code K) w1)) → pr a (pr (yb_code K) w) ∈ G ∧ pr a (pr (yb_code K) w1) ∈ G → pr (yb_code K) w = pr (yb_code K) w1" yi_env_eq)
				(p1 #"is_set (pr (yb_code K) w)" ym_pair_set)
				(p2 #"is_set (pr (yb_code K) w1)" ym_pair_set)
				(i #"pr (yb_code K) w = pr (yb_code K) w1 → w = w1" (by cases))
				(i2 #"w = w1 → w1 = w" (opsSym Lid))
				(by taut e p1 p2 i i2 (yb_at G a (yb_code K) w) (yb_at G a (yb_code K) w1))))
		(theorem F yi_ind_goes ((P L class) (Q wff) (g k x a b1 set) (A class) (bound w1 j1 set)
				(h #"(A = yb_args g a ∧ yb_at g x (yb_code (yb_types A)) w1) ∧ (pr b1 w1 ∈ L ∧ pr b1 (pr (yb_types A) j1) ∈ P) → Q"))
			#"yi_goes P L g k b1 A ∧ k = yb_jumpInd x a → Q"
			(proof (by cases (open yi_goes) h)))
		(theorem F yi_ind_make ((P L class) (g d c e t n k x a w j u set)) #"((k = yb_jumpInd x a ∧ yb_argsOk g a) ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j → yi_step_jump P L g d c e t n k u"
			(proof (by builds (open yi_step_jump))))
		(theorem F yi_ind_some ((P L M class) (s g d c e t n k x a w set) (bound u set)) #"(s = ym_state g d c e t n k ∧ k = yb_jumpInd x a) ∧ ((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) → ∃ u related (ym_step P L M) s u"
			(proof
				(b1 #"((k = yb_jumpInd x a ∧ yb_argsOk g a) ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w j)) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j → yi_step_jump P L g d c e t n k u" yi_ind_make)
				(o #"s = ym_state g d c e t n k ∧ yi_step_case P L M g d c e t n k u → related (ym_step P L M) s u" yi_step_of)
				(k1 #"u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t n j → yb_blockAt P L (yb_types (yb_args g a)) w j ∧ ((s = ym_state g d c e t n k ∧ k = yb_jumpInd x a) ∧ (yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w)) → related (ym_step P L M) s u" (by taut b1 o (yi_step_case P L M g d c e t n k u)))
				(k2 #"yb_blockAt P L (yb_types (yb_args g a)) w j ∧ ((s = ym_state g d c e t n k ∧ k = yb_jumpInd x a) ∧ (yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w)) → ∃ u related (ym_step P L M) s u" (!! yi_made u ym_pair_set k1))
				(k3 #"yb_blockAt P L (yb_types (yb_args g a)) w j → (s = ym_state g d c e t n k ∧ k = yb_jumpInd x a) ∧ (yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) → ∃ u related (ym_step P L M) s u" (exp k2))
				(k4 #"(∃ j yb_blockAt P L (yb_types (yb_args g a)) w j) → (s = ym_state g d c e t n k ∧ k = yb_jumpInd x a) ∧ (yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) → ∃ u related (ym_step P L M) s u" (!! eex j k3))
				(k5 #"yi_block P L (yb_types (yb_args g a)) w → ∃ j yb_blockAt P L (yb_types (yb_args g a)) w j" Lid)
				(by taut k4 k5)))
		(theorem F yi_ind_at ((P L I F class) (g x a m h w set) (bound b j set))
			#"(yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w → ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I) → yi_body P L I F g (yb_jumpInd x a) m h"
			(proof
				(al0 #"∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I) → ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I)" Lid)
				(al #"∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I) → pr b1 w ∈ L ∧ pr b1 (pr (yb_types (yb_args g a)) j1) ∈ P → pair b1 (pair (yb_args g a) (pair m h)) ∈ I" (by inst al0 b1 j1))
				(eo #"yi_env g → yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w1 → w1 = w" yi_at_same)
				(cw #"w1 = w → (pr b1 w1 ∈ L ↔ pr b1 w ∈ L)" (by congr))
				(ca #"a1 = yb_args g a → (yb_at g x (yb_code (yb_types a1)) w1 ↔ yb_at g x (yb_code (yb_types (yb_args g a))) w1)" (by congr))
				(cp #"a1 = yb_args g a → (pr b1 (pr (yb_types a1) j1) ∈ P ↔ pr b1 (pr (yb_types (yb_args g a)) j1) ∈ P)" (by congr))
				(cg #"a1 = yb_args g a → (pair b1 (pair a1 (pair m h)) ∈ I ↔ pair b1 (pair (yb_args g a) (pair m h)) ∈ I)" (by congr))
				(g0 #"(a1 = yb_args g a ∧ yb_at g x (yb_code (yb_types a1)) w1) ∧ (pr b1 w1 ∈ L ∧ pr b1 (pr (yb_types a1) j1) ∈ P) → (yi_env g ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I) → pair b1 (pair a1 (pair m h)) ∈ I" (by taut al eo cw ca cp cg))
				(gs #"yi_goes P L g k b1 a1 ∧ k = yb_jumpInd x a → (yi_env g ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I) → pair b1 (pair a1 (pair m h)) ∈ I" (! yi_ind_goes P L _ g k x a b1 a1 w1 j1 g0))
				(go #"(k = yb_jumpInd x a ∧ yi_env g) ∧ (((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I)) → yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ I" (by taut gs))
				(nz0 #"k = yb_jumpInd x a ∧ k = mz → ¬ T." (by cases))
				(ne1 #"(k = yb_jumpInd x a ∧ yi_env g) ∧ (((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I)) → k = mz → ∃ z ∃ p (h = pr (linux_amd64_exitEvent z) p ∧ pair z (pair m p) ∈ F)" (by taut nz0))
				(so #"(s = ym_state g d c e t n k ∧ k = yb_jumpInd x a) ∧ ((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) → ∃ u related (ym_step P L m) s u" (!! yi_ind_some u))
				(ns #"(∃ u related (ym_step P L m) s u) → ¬ ym_stuck P L m s" (!! yi_not_stuck u))
				(some #"((k = yb_jumpInd x a ∧ yi_env g) ∧ (((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I))) ∧ s = ym_state g d c e t n k → ¬ ym_stuck P L m s" (by taut so ns))
				(nj #"(s = ym_state g d c e t n k ∧ v = pair s (pair m h)) ∧ (k = yb_jump x a ∨ k = yb_jumpInd x a) → related (yi_inner P L) v y → yi_from P L I F y" yi_jumps_not)
				(no #"((k = yb_jumpInd x a ∧ yi_env g) ∧ (((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I))) ∧ (s = ym_state g d c e t n k ∧ v = pair s (pair m h)) → related (yi_inner P L) v y → yi_from P L I F y" (by taut nj))
				(z1 #"(k = yb_jumpInd x a ∧ yi_env g) ∧ (((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I)) → yi_body P L I F g k m h" (!! yi_stop d c e t n s v y b1 a1 z p go ne1 some no))
				(z4 #"yi_env g → k = yb_jumpInd x a ∧ (((yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w) ∧ ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I)) → yi_body P L I F g k m h" (by taut z1))
				(z6 #"(yi_env g ∧ yi_memory m → yi_body P L I F g k m h) → yi_body P L I F g k m h" yi_with_env)
				(z2 #"k = yb_jumpInd x a → (yi_body P L I F g k m h ↔ yi_body P L I F g (yb_jumpInd x a) m h)" (by congr))
				(z3 #"k = yb_jumpInd x a → (yb_argsOk g a ∧ yb_at g x (yb_code (yb_types (yb_args g a))) w) ∧ yi_block P L (yb_types (yb_args g a)) w → ∀ b ∀ j (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) j) ∈ P → pair b (pair (yb_args g a) (pair m h)) ∈ I) → yi_body P L I F g (yb_jumpInd x a) m h" (by taut z4 z6 z2))
				(ax_mp ym_pair_set (!! eex k z3))))
		(define F (classed F 'yi_jump_ind 'yi_ind_at '((x . X) (a . A)) '((w . W)) '(P L I F (bound b set) (bound j set))
			"(yb_argsOk G A ∧ yb_at G X (yb_code (yb_types (yb_args G A))) W) ∧ yi_block P L (yb_types (yb_args G A)) W → ∀ b ∀ j (pr b W ∈ L ∧ pr b (pr (yb_types (yb_args G A)) j) ∈ P → pair b (pair (yb_args G A) (pair M H)) ∈ I) → yi_body P L I F G (yb_jumpInd X A) M H"))
		# --The rule for a program
		(theorem F yi_args_at ((G A class) (i v set) (bound x set)) #"pr i v ∈ yb_args G A ↔ ∃ x (pr i x ∈ A ∧ pr x v ∈ G)" (proof (by member)))
		(theorem F yi_args_env ((G A class)) #"yi_env G ∧ yb_argsOk G A → yi_env (yb_args G A)"
			(proof
				(a1 #"pr i v ∈ yb_args G A ↔ ∃ x1 (pr i x1 ∈ A ∧ pr x1 v ∈ G)" (!! yi_args_at x1))
				(a2 #"pr i w ∈ yb_args G A ↔ ∃ y1 (pr i y1 ∈ A ∧ pr y1 w ∈ G)" (!! yi_args_at y1))
				(ok0 #"yb_argsOk G A → ∀ i ∀ x (pr i x ∈ A → ∃ v pr x v ∈ G) ∧ ∀ i ∀ x ∀ y (pr i x ∈ A → pr i y ∈ A → x = y)" Lid)
				(ok1 #"yb_argsOk G A → ∀ i ∀ x ∀ y (pr i x ∈ A → pr i y ∈ A → x = y)" (by taut ok0))
				(ok2 #"yb_argsOk G A → pr i x1 ∈ A → pr i y1 ∈ A → x1 = y1" (by inst ok1 i x1 y1))
				(e #"yi_env G → pr y1 v ∈ G ∧ pr y1 w ∈ G → v = w" yi_env_at)
				(c1 #"x1 = y1 → (pr x1 v ∈ G ↔ pr y1 v ∈ G)" (by congr))
				(k1 #"pr i x1 ∈ A ∧ pr x1 v ∈ G → pr i y1 ∈ A ∧ pr y1 w ∈ G → yi_env G ∧ yb_argsOk G A → v = w" (by taut ok2 e c1))
				(k2 #"(∃ x1 (pr i x1 ∈ A ∧ pr x1 v ∈ G)) → pr i y1 ∈ A ∧ pr y1 w ∈ G → yi_env G ∧ yb_argsOk G A → v = w" (!! eex x1 k1))
				(k3 #"pr i y1 ∈ A ∧ pr y1 w ∈ G → (∃ x1 (pr i x1 ∈ A ∧ pr x1 v ∈ G)) → yi_env G ∧ yb_argsOk G A → v = w" (by taut k2))
				(k4 #"(∃ y1 (pr i y1 ∈ A ∧ pr y1 w ∈ G)) → (∃ x1 (pr i x1 ∈ A ∧ pr x1 v ∈ G)) → yi_env G ∧ yb_argsOk G A → v = w" (!! eex y1 k3))
				(k5 #"yi_env G ∧ yb_argsOk G A → pr i v ∈ yb_args G A ∧ pr i w ∈ yb_args G A → v = w" (by taut k4 a1 a2))
				(l #"yi_env G ∧ yb_argsOk G A → ∀ i ∀ v ∀ w (pr i v ∈ yb_args G A ∧ pr i w ∈ yb_args G A → v = w)" (!! iald i (!! iald v (!! iald w k5))))
				l))
		(theorem F yi_program_at ((P L I F class) (b k a m h set)) #"yi_program P L I F → pr b (pr (yb_types a) k) ∈ P ∧ pair b (pair a (pair m h)) ∈ I → yi_body P L I F a k m h"
			(proof (by inst (yi_program P L I F) b k a m h)))
		(theorem F yi_wrong_of ((g d c e t n k s set)) #"s = ym_state g d c e t n k ∧ e = u1 → ym_wrong s"
			(proof
				(cc1 #"e = u1 → ym_state g d c e t n k = ym_state g d c u1 t n k" (by congr))
				(a #"s = ym_state g d c e t n k ∧ e = u1 → s = ym_state g d c u1 t n k" (mEqTrd anl (Lsyl cc1 anr)))
				(b #"s = ym_state g d c e t n k ∧ e = u1 → ∃ g1 ∃ d1 ∃ c1 ∃ t1 ∃ n1 ∃ k1 s = ym_state g1 d1 c1 u1 t1 n1 k1" (by exi a g d c t n k))
				b))
		# A jump is a step to a body, whose names are the arguments
		(theorem F yi_case_branch ((Q wff) (u g d c e t n k b a set)) #"yi_step_branch g d c e t n k u ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → Q" (proof (by cases (open yi_step_branch))))
		(theorem F yi_case_jump ((P L M class) (Q wff) (u g d c e t n k b a set)
				(h #"yi_step_jump P L g d c e t n k u → Q"))
			#"yi_step_case P L M g d c e t n k u ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → Q"
			(proof
				(a1 #"yi_step_let P L M g d c e t n k u ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → Q" (by cases (open yi_step_let)))
				(a2 #"yi_step_do M g d c e t n k u ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → Q" (by cases (open yi_step_do)))
				(a3 #"ym_exit_step g d c e t n k u ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → Q" (by cases (open ym_exit_step)))
				(a4 #"yi_step_branch g d c e t n k u ∧ (k = yb_jump b a ∨ k = yb_jumpInd b a) → Q" yi_case_branch)
				(by taut h a1 a2 a3 a4 (yi_step_case P L M g d c e t n k u))))
		(theorem F yi_goes_jump ((P L class) (g k b a a1 j set)) #"((k = yb_jump b a ∧ yb_argsOk g a) ∧ a1 = yb_args g a) ∧ pr b (pr (yb_types a1) j) ∈ P → yi_goes P L g k b a1"
			(proof (by builds (open yi_goes))))
		(theorem F yi_goes_ind ((P L class) (g k x b a a1 j w set)) #"((k = yb_jumpInd x a ∧ yb_argsOk g a) ∧ a1 = yb_args g a) ∧ (pr b (pr (yb_types a1) j) ∈ P ∧ (yb_at g x (yb_code (yb_types a1)) w ∧ pr b w ∈ L)) → yi_goes P L g k b a1"
			(proof (by builds (open yi_goes))))
		(theorem F yi_jump_way ((P L class) (Q wff) (u g d c e t n k g2 d2 c2 e2 t2 n2 k2 set) (bound b a x w set)
				(h1 #"((k = yb_jump b a ∧ yb_argsOk g a) ∧ pr b (pr (yb_types (yb_args g a)) k2) ∈ P) ∧ ((g2 = yb_args g a ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q")
				(h2 #"((k = yb_jumpInd x a ∧ yb_argsOk g a) ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) k2) ∈ P))) ∧ ((g2 = yb_args g a ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q"))
			#"yi_step_jump P L g d c e t n k u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof (by cases (open yi_step_jump yb_blockAt) h1 h2)))
		(theorem F yi_jump_to ((P L class) (Q wff) (u g d c e t n k g2 d2 c2 e2 t2 n2 k2 set) (bound b set)
				(q #"(yi_goes P L g k b g2 ∧ pr b (pr (yb_types g2) k2) ∈ P) ∧ (((yi_env g → yi_env g2) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q"))
			#"yi_step_jump P L g d c e t n k u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof
				(cp #"g2 = yb_args g a → (pr b (pr (yb_types g2) k2) ∈ P ↔ pr b (pr (yb_types (yb_args g a)) k2) ∈ P)" (by congr))
				(ca #"g2 = yb_args g a → (yb_at g x (yb_code (yb_types g2)) w ↔ yb_at g x (yb_code (yb_types (yb_args g a))) w)" (by congr))
				(ce #"g2 = yb_args g a → (yi_env g2 ↔ yi_env (yb_args g a))" (by congr))
				(ae #"yi_env g ∧ yb_argsOk g a → yi_env (yb_args g a)" yi_args_env)
				(gj #"((k = yb_jump b a ∧ yb_argsOk g a) ∧ g2 = yb_args g a) ∧ pr b (pr (yb_types g2) k2) ∈ P → yi_goes P L g k b g2" yi_goes_jump)
				(gi #"((k = yb_jumpInd x a ∧ yb_argsOk g a) ∧ g2 = yb_args g a) ∧ (pr b (pr (yb_types g2) k2) ∈ P ∧ (yb_at g x (yb_code (yb_types g2)) w ∧ pr b w ∈ L)) → yi_goes P L g k b g2" yi_goes_ind)
				(h1 #"((k = yb_jump b a ∧ yb_argsOk g a) ∧ pr b (pr (yb_types (yb_args g a)) k2) ∈ P) ∧ ((g2 = yb_args g a ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q" (by taut cp ce ae gj q))
				(h2 #"((k = yb_jumpInd x a ∧ yb_argsOk g a) ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ (pr b w ∈ L ∧ pr b (pr (yb_types (yb_args g a)) k2) ∈ P))) ∧ ((g2 = yb_args g a ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → Q" (by taut cp ca ce ae gi q))
				(!! yi_jump_way b a x w h1 h2)))
		(theorem F yi_fine_use ((P L I F class) (Q wff) (x set) (bound s g d c e t n k m h b a z y set)
				(q #"((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))) → Q"))
			#"yi_fine P L I F x → Q"
			(proof
				(al #"(∃ s ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k ∃ m ∃ h (((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))))) → Q"
					(!! eex s (!! eex g (!! eex d (!! eex c (!! eex e (!! eex t (!! eex n (!! eex k (!! eex m (!! eex h q)))))))))))
				(b1 #"yi_fine P L I F x → ∃ s ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n ∃ k ∃ m ∃ h (((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))))" Lid)
				(by taut al b1)))
		(theorem F yi_jumps_is ((x s g d c e t n k m h set) (Q wff) (bound b a set) (q #"k = yb_jump b a ∨ k = yb_jumpInd b a → Q"))
			#"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_jumps x → Q"
			(proof
				(q1 #"k = yb_jump b a → Q" (by taut q))
				(q2 #"k = yb_jumpInd b a → Q" (by taut q))
				(by cases (open yi_jumps) q1 q2)))
		# What a program does from the body it comes to
		(theorem F yi_enters ((P L I F class) (g2 d2 c2 e2 t2 n2 k2 m h m2 h2 b u y set))
			#"((yi_program P L I F ∧ pair b (pair g2 (pair m h)) ∈ I) ∧ (pr b (pr (yb_types g2) k2) ∈ P ∧ (m2 = m ∧ h2 = h))) ∧ ((u = ym_state g2 d2 c2 e2 t2 n2 k2 ∧ y = pair u (pair m2 h2)) ∧ (((ym_inv u ∧ yi_env g2) ∧ yi_memory m2) ∧ ¬ e2 = u1)) → yi_from P L I F y"
			(proof
				(p2 #"yi_program P L I F → pr b (pr (yb_types g2) k2) ∈ P ∧ pair b (pair g2 (pair m h)) ∈ I → yi_body P L I F g2 k2 m h" yi_program_at)
				(e1 #"g2 = g2" mEqId)
				(e2b #"k2 = k2" mEqId)
				(b2 #"yi_body P L I F g2 k2 m h → ((g2 = g2 ∧ k2 = k2) ∧ (m2 = m ∧ h2 = h)) ∧ ((u = ym_state g2 d2 c2 e2 t2 n2 k2 ∧ y = pair u (pair m2 h2)) ∧ (((ym_inv u ∧ yi_env g2) ∧ yi_memory m2) ∧ ¬ e2 = u1)) → yi_from P L I F y" yi_body_at)
				(by taut p2 e1 e2b b2)))
		(theorem F yi_over_jump ((P L I F class) (x y s g d c e t n k m h b3 a3 set) (bound b a set))
			#"(yi_program P L I F ∧ ((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) ∧ (k = yb_jump b3 a3 ∨ k = yb_jumpInd b3 a3)) → related (yq_step P L) x y → yi_from P L I F y"
			(proof
				(w #"s = ym_state g d c e t n k ∧ e = u1 → ym_wrong s" yi_wrong_of)
				(ee #"e2 = e ∧ e2 = u1 → e = u1" (mEqTrd (opsSym anl) anr))
				(iv #"ym_inv s ∧ related (ym_step P L m) s u → ym_inv u" ym_inv_step)
				(al0 #"∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) → ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)" Lid)
				(al #"∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) → yi_goes P L g k b1 g2 → pair b1 (pair g2 (pair m h)) ∈ I" (by inst al0 b1 g2))
				(sa #"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (t2 = t ∧ n2 = n) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → m2 = m ∧ h2 = h" yi_same)
				(cm #"m2 = m → (yi_memory m2 ↔ yi_memory m)" (by congr))
				(en #"((yi_program P L I F ∧ pair b1 (pair g2 (pair m h)) ∈ I) ∧ (pr b1 (pr (yb_types g2) k2) ∈ P ∧ (m2 = m ∧ h2 = h))) ∧ ((u = ym_state g2 d2 c2 e2 t2 n2 k2 ∧ y = pair u (pair m2 h2)) ∧ (((ym_inv u ∧ yi_env g2) ∧ yi_memory m2) ∧ ¬ e2 = u1)) → yi_from P L I F y" yi_enters)
				(q #"(yi_goes P L g k b1 g2 ∧ pr b1 (pr (yb_types g2) k2) ∈ P) ∧ (((yi_env g → yi_env g2) ∧ (t2 = t ∧ n2 = n)) ∧ e2 = e) → (yi_program P L I F ∧ ((s = ym_state g d c e t n k ∧ related (ym_step P L m) s u) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) ∧ ((y = pair u (pair m2 h2) ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r))) → yi_from P L I F y" (by taut w ee iv al sa cm en))
				(js #"yi_step_jump P L g d c e t n k u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → (yi_program P L I F ∧ ((s = ym_state g d c e t n k ∧ related (ym_step P L m) s u) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) ∧ ((y = pair u (pair m2 h2) ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r))) → yi_from P L I F y" (!! yi_jump_to b1 q))
				(jc #"yi_step_case P L m g d c e t n k u ∧ (k = yb_jump b3 a3 ∨ k = yb_jumpInd b3 a3) → yi_step_jump P L g d c e t n k u" (yi_case_jump Lid))
				(co #"s = ym_state g d c e t n k ∧ related (ym_step P L m) s u → yi_step_case P L m g d c e t n k u" yi_case_of)
				(st #"(y = pair u (pair m2 h2) ∧ (related (ym_step P L m) s u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → (yi_program P L I F ∧ ((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) ∧ (k = yb_jump b3 a3 ∨ k = yb_jumpInd b3 a3)) → yi_from P L I F y" (by taut js jc co))
				(us #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ related (yq_step P L) x y → (yi_program P L I F ∧ ((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) ∧ (k = yb_jump b3 a3 ∨ k = yb_jumpInd b3 a3)) → yi_from P L I F y" (!! yi_step_use u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r st))
				(by taut us)))
		(theorem F yi_over ((P L I F class) (x y set)) #"yi_program P L I F ∧ yi_from P L I F x → related (yq_step P L) x y → yi_from P L I F y"
			(proof
				(oj #"(yi_program P L I F ∧ ((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ ((¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) ∧ (k = yb_jump b1 a1 ∨ k = yb_jumpInd b1 a1)) → related (yq_step P L) x y → yi_from P L I F y" (!! yi_over_jump b a))
				(j1 #"k = yb_jump b1 a1 ∨ k = yb_jumpInd b1 a1 → (yi_program P L I F ∧ ((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ (¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) → related (yq_step P L) x y → yi_from P L I F y" (by taut oj))
				(j2 #"(x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ yi_jumps x → (yi_program P L I F ∧ ((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m))) ∧ (¬ ym_wrong s ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)) → related (yq_step P L) x y → yi_from P L I F y" (!! yi_jumps_is b1 a1 j1))
				(q #"((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ w (h = pr (linux_amd64_exitEvent z) w ∧ pair z (pair m w) ∈ F))) → yi_program P L I F ∧ yi_jumps x → related (yq_step P L) x y → yi_from P L I F y" (by taut j2))
				(fu #"yi_fine P L I F x → yi_program P L I F ∧ yi_jumps x → related (yq_step P L) x y → yi_from P L I F y" (!! yi_fine_use s g d c e t n k m h b a z w q))
				(fh #"yi_from P L I F x → yi_fine P L I F x" yi_from_here)
				(nx #"yi_from P L I F x → related (yi_inner P L) x y → yi_from P L I F y" yi_from_next)
				(inn #"related (yi_inner P L) x y ↔ related (yq_step P L) x y ∧ ¬ yi_jumps x" (by member))
				(by taut fu fh nx inn)))
		(theorem F yi_run_from ((P L I F class) (x y set)) #"yi_program P L I F ∧ yi_from P L I F x → reaches (yq_step P L) x y → yi_from P L I F y"
			(proof
				(ov #"yi_program P L I F ∧ yi_from P L I F v → related (yq_step P L) v w → yi_from P L I F w" yi_over)
				(mx #"v ∈ {z | yi_from P L I F z} ↔ yi_from P L I F v" (by member))
				(my #"w ∈ {z | yi_from P L I F z} ↔ yi_from P L I F w" (by member))
				(m1 #"x ∈ {z | yi_from P L I F z} ↔ yi_from P L I F x" (by member))
				(m2 #"y ∈ {z | yi_from P L I F z} ↔ yi_from P L I F y" (by member))
				(s1 #"yi_program P L I F → v ∈ {z | yi_from P L I F z} ∧ related (yq_step P L) v w → w ∈ {z | yi_from P L I F z}" (by taut ov mx my))
				(s2 #"yi_program P L I F → ∀ v ∀ w (v ∈ {z | yi_from P L I F z} ∧ related (yq_step P L) v w → w ∈ {z | yi_from P L I F z})" (!! iald v (!! iald w s1)))
				(ri #"x ∈ {z | yi_from P L I F z} → ∀ v ∀ w (v ∈ {z | yi_from P L I F z} ∧ related (yq_step P L) v w → w ∈ {z | yi_from P L I F z}) → reaches (yq_step P L) x y → y ∈ {z | yi_from P L I F z}" (!! reaches_induction v w))
				(by taut ri s2 m1 m2)))
		(theorem F yi_empty_mz () #"mz = empty_class"
			(proof
				(e1 #"x ∈ empty_class ↔ x ∈_class empty_class" set_mem)
				(e2 #"x ∈ mz ↔ x ∈_class mz" set_mem)
				(e3 #"¬ x ∈ empty_class" in_empty)
				(e4 #"¬ x ∈_class mz" mNoBits)
				(e5 #"T. → (x ∈ mz ↔ x ∈ empty_class)" (by taut e2 e3 e4))
				(ax_mp tru (!! eq_of_mem x e5))))
		(theorem F yi_set_empty () #"is_set empty_class"
			(proof
				(a #"mz = empty_class" yi_empty_mz)
				(b #"mz = empty_class → (is_set mz ↔ is_set empty_class)" (by congr))
				(c #"is_set mz" yi_set0)
				(by taut a b c)))
		# No names, no types
		(theorem F yi_no_el ((A class) (q wff)) #"A e. mz -> q" '(Lsyl (!! eex x (sylc absurd (La1i mNoBits) anr)) (bi1i (!! df_clel x))))
		(theorem F yi_types_mz () #"yb_types mz = mz"
			'(!! ax_gen t (ibii (Lsyl (!! eex i (!! eex v (Lsyl (!! eex x yi_no_el) anr))) (bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		(theorem F yi_types_empty () #"yb_types empty_class = mz"
			(proof
				(a #"mz = empty_class" yi_empty_mz)
				(b #"mz = empty_class → (yb_types mz = mz ↔ yb_types empty_class = mz)" (by congr))
				(c #"yb_types mz = mz" yi_types_mz)
				(by taut a b c)))
		(theorem F yi_env_empty () #"yi_env empty_class"
			(proof
				(n #"¬ pr x v ∈ empty_class" not_in_empty)
				(a #"T. → pr x v ∈ empty_class ∧ pr x w ∈ empty_class → v = w" (by taut n))
				(l #"T. → ∀ x ∀ v ∀ w (pr x v ∈ empty_class ∧ pr x w ∈ empty_class → v = w)" (!! iald x (!! iald v (!! iald w a))))
				(r #"T. → yi_env empty_class" l)
				(ax_mp tru r)))
		(theorem F yi_start_env ((g set)) #"g = empty_class → yi_env g ∧ yb_types g = mz"
			(proof
				(a #"yi_env empty_class" yi_env_empty)
				(b #"yb_types empty_class = mz" yi_types_empty)
				(c1 #"g = empty_class → (yi_env g ↔ yi_env empty_class)" (by congr))
				(c2 #"g = empty_class → (yb_types g = mz ↔ yb_types empty_class = mz)" (by congr))
				(by taut a b c1 c2)))
		# The start
		(theorem F yi_first ((P L I F class) (b k g m h x set))
			#"(yi_program P L I F ∧ yi_memory m) ∧ ((g = empty_class ∧ h = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I)) → x = pair (ym_start k) (pair m h) → yi_from P L I F x"
			(proof
				(ge #"g = empty_class → yi_env g ∧ yb_types g = mz" yi_start_env)
				(cp #"yb_types g = mz → (pr b (pr (yb_types g) k) ∈ P ↔ pr b (pr mz k) ∈ P)" (by congr))
				(p #"yi_program P L I F → pr b (pr (yb_types g) k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I → yi_body P L I F g k m h" yi_program_at)
				(iv #"s = ym_start k → ym_inv s" ym_inv_start)
				(cs #"g = empty_class ∧ (d = empty_class ∧ (c = empty_class ∧ (e = mz ∧ (t = empty_class ∧ n = mz)))) → ym_state g d c e t n k = ym_state empty_class empty_class empty_class mz empty_class mz k" (by congr))
				(cs2 #"g = empty_class ∧ (d = empty_class ∧ (c = empty_class ∧ (e = mz ∧ (t = empty_class ∧ n = mz)))) → ym_state g d c e t n k = ym_start k" cs)
				(sg #"s = ym_start k ∧ (g = empty_class ∧ (d = empty_class ∧ (c = empty_class ∧ (e = mz ∧ (t = empty_class ∧ n = mz))))) → s = ym_state g d c e t n k" (mEqTrd anl (opsSym (Lsyl cs2 anr))))
				(xx #"s = ym_start k → pair s (pair m h) = pair (ym_start k) (pair m h)" (by congr))
				(xs #"s = ym_start k ∧ x = pair (ym_start k) (pair m h) → x = pair s (pair m h)" (mEqTrd anr (opsSym (Lsyl xx anl))))
				(ne #"¬ mz = u1" yi_ne01)
				(ee #"e = mz ∧ e = u1 → mz = u1" (mEqTrd (opsSym anl) anr))
				(e1 #"g = g" mEqId)
				(e2 #"k = k" mEqId)
				(e3 #"m = m" mEqId)
				(e4 #"h = h" mEqId)
				(b2 #"yi_body P L I F g k m h → ((g = g ∧ k = k) ∧ (m = m ∧ h = h)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ ¬ e = u1)) → yi_from P L I F x" yi_body_at)
				(k0 #"s = ym_start k → n = mz → t = empty_class → e = mz → c = empty_class → d = empty_class → (yi_program P L I F ∧ yi_memory m) ∧ ((g = empty_class ∧ h = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I)) → x = pair (ym_start k) (pair m h) → yi_from P L I F x" (by taut ge cp p iv sg xs ne ee e1 e2 e3 e4 b2))
				(k1 #"n = mz → t = empty_class → e = mz → c = empty_class → d = empty_class → (yi_program P L I F ∧ yi_memory m) ∧ ((g = empty_class ∧ h = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I)) → x = pair (ym_start k) (pair m h) → yi_from P L I F x" (ax_mp ym_pair_set (!! yi_val0 s k0)))
				(k2 #"t = empty_class → e = mz → c = empty_class → d = empty_class → (yi_program P L I F ∧ yi_memory m) ∧ ((g = empty_class ∧ h = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I)) → x = pair (ym_start k) (pair m h) → yi_from P L I F x" (ax_mp yi_set0 (!! yi_val0 n k1)))
				(k3 #"e = mz → c = empty_class → d = empty_class → (yi_program P L I F ∧ yi_memory m) ∧ ((g = empty_class ∧ h = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I)) → x = pair (ym_start k) (pair m h) → yi_from P L I F x" (ax_mp yi_set_empty (!! yi_val0 t k2)))
				(k4 #"c = empty_class → d = empty_class → (yi_program P L I F ∧ yi_memory m) ∧ ((g = empty_class ∧ h = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I)) → x = pair (ym_start k) (pair m h) → yi_from P L I F x" (ax_mp yi_set0 (!! yi_val0 e k3)))
				(k5 #"d = empty_class → (yi_program P L I F ∧ yi_memory m) ∧ ((g = empty_class ∧ h = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair m h)) ∈ I)) → x = pair (ym_start k) (pair m h) → yi_from P L I F x" (ax_mp yi_set_empty (!! yi_val0 c k4)))
				(ax_mp yi_set_empty (!! yi_val0 d k5))))
		(theorem F yi_reached ((P L I F class) (b n s m h set) (bound y set))
			#"(yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → yq_at P L b n s m h → ∃ y (y = pair s (pair m h) ∧ yi_fine P L I F y)"
			(proof
				(f1 #"(yi_program P L I F ∧ yi_memory n) ∧ ((g = empty_class ∧ w = mz) ∧ (pr b (pr mz k) ∈ P ∧ pair b (pair g (pair n w)) ∈ I)) → x = pair (ym_start k) (pair n w) → yi_from P L I F x" yi_first)
				(c1 #"g = empty_class ∧ w = mz → (pair b (pair g (pair n w)) ∈ I ↔ pair b (pair empty_class (pair n mz)) ∈ I)" (by congr))
				(cc2 #"w = mz → pair (ym_start k) (pair n w) = pair (ym_start k) (pair n mz)" (by congr))
				(c3 #"x = pair (ym_start k) (pair n mz) ∧ w = mz → x = pair (ym_start k) (pair n w)" (mEqTrd anl (opsSym (Lsyl cc2 anr))))
				(rr #"yi_program P L I F ∧ yi_from P L I F x → reaches (yq_step P L) x y → yi_from P L I F y" yi_run_from)
				(fh #"yi_from P L I F y → yi_fine P L I F y" yi_from_here)
				(k0 #"g = empty_class → w = mz → (pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y) → (yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → y = pair s (pair m h) ∧ yi_fine P L I F y" (by taut f1 c1 c3 rr fh))
				(k1 #"w = mz → (pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y) → (yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → y = pair s (pair m h) ∧ yi_fine P L I F y" (ax_mp yi_set_empty (!! yi_val0 g k0)))
				(k2 #"(pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y) → (yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → y = pair s (pair m h) ∧ yi_fine P L I F y" (ax_mp yi_set0 (!! yi_val0 w k1)))
				(k3 #"(yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → (pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y) → y = pair s (pair m h) ∧ yi_fine P L I F y" (by taut k2))
				(k4 #"(yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → (∃ y ((pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y))) → ∃ y (y = pair s (pair m h) ∧ yi_fine P L I F y)" (!! eximd y k3))
				(k5 #"(∃ y ((pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y))) → (yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → ∃ y (y = pair s (pair m h) ∧ yi_fine P L I F y)" (by taut k4))
				(k6 #"(∃ k ∃ x ∃ y ((pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y))) → (yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → ∃ y (y = pair s (pair m h) ∧ yi_fine P L I F y)" (!! eex k (!! eex x k5)))
				(d #"yq_at P L b n s m h → ∃ k ∃ x ∃ y ((pr b (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair n mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y))" Lid)
				(by taut k6 d)))
		(theorem F yi_fine_says ((P L I F class) (s m h x set) (bound z y g d c e t n set))
			#"yi_fine P L I F x → x = pair s (pair m h) → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ n s = ym_state g d c e t n mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))"
			(proof
				(i1 #"x = pair s1 (pair m1 h1) ∧ x = pair s (pair m h) → s1 = s ∧ (m1 = m ∧ h1 = h)" (by cases))
				(cc1 #"s1 = s ∧ (m1 = m ∧ h1 = h) → (ym_stuck P L m1 s1 ↔ ym_stuck P L m s)" (by congr))
				(cc2 #"s1 = s ∧ (m1 = m ∧ h1 = h) → (ym_wrong s1 ↔ ym_wrong s)" (by congr))
				(ck0 #"s1 = s ∧ (m1 = m ∧ h1 = h) → ((h1 = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m1 y1) ∈ F) ↔ (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ F))" (by congr))
				(ck1 #"(s1 = s ∧ (m1 = m ∧ h1 = h)) ∧ (h1 = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m1 y1) ∈ F) → h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ F" (by taut ck0))
				(ck2 #"(s1 = s ∧ (m1 = m ∧ h1 = h)) ∧ (h1 = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m1 y1) ∈ F) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)" (by exi ck1 z1 y1))
				(ck3 #"s1 = s ∧ (m1 = m ∧ h1 = h) → h1 = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m1 y1) ∈ F → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)" (exp ck2))
				(cc3 #"s1 = s ∧ (m1 = m ∧ h1 = h) → (∃ z1 ∃ y1 (h1 = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m1 y1) ∈ F)) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)" (!! opsElim z1 (!! opsElim y1 ck3)))
				(ia0 #"s = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s = ym_state g d c e t n k → k1 = k" (by cases))
				(ia1 #"s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s1 = s → s = ym_state g1 d1 c1 e1 t1 n1 k1" (mEqTrd (opsSym anr) anl))
				(ia #"(s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s1 = s) ∧ s = ym_state g d c e t n k → k1 = k" (by taut ia0 ia1))
				(ib #"k = mz → ym_state g d c e t n k = ym_state g d c e t n mz" (by congr))
				(ic #"s = ym_state g d c e t n mz ∧ k = mz → s = ym_state g d c e t n k" (mEqTrd anl (opsSym (Lsyl ib anr))))
				(kz #"k1 = k ∧ k = mz → k1 = mz" (mEqTrd anl anr))
				(ie #"k = mz → (s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s1 = s) ∧ s = ym_state g d c e t n mz → k1 = mz" (by taut ia ic kz))
				(i2 #"((s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s1 = s) ∧ s = ym_state g d c e t n mz) → k1 = mz" (ax_mp yi_set0 (!! yi_val0 k ie)))
				(i3 #"s = ym_state g d c e t n mz → s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s1 = s → k1 = mz" (by taut i2))
				(i4 #"(∃ g ∃ d ∃ c ∃ e ∃ t ∃ n s = ym_state g d c e t n mz) → s1 = ym_state g1 d1 c1 e1 t1 n1 k1 ∧ s1 = s → k1 = mz" (!! eex g (!! eex d (!! eex c (!! eex e (!! eex t (!! eex n i3)))))))
				(q #"((x = pair s1 (pair m1 h1) ∧ s1 = ym_state g1 d1 c1 e1 t1 n1 k1) ∧ ((ym_inv s1 ∧ yi_env g1) ∧ yi_memory m1)) ∧ ((¬ ym_stuck P L m1 s1 ∧ ¬ ym_wrong s1) ∧ ∀ b ∀ a (yi_goes P L g1 k1 b a → pair b (pair a (pair m1 h1)) ∈ I) ∧ (k1 = mz → ∃ z1 ∃ y1 (h1 = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m1 y1) ∈ F))) → x = pair s (pair m h) → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ n s = ym_state g d c e t n mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (by taut i1 cc1 cc2 cc3 i4))
				(!! yi_fine_use s1 g1 d1 c1 e1 t1 n1 k1 m1 h1 b a z1 y1 q)))
		(theorem F yi_says_at ((P L I F class) (b n s m h set) (bound z y g d c e t i set))
			#"(yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → yq_at P L b n s m h → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))"
			(proof
				(r #"(yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → yq_at P L b n s m h → ∃ x (x = pair s (pair m h) ∧ yi_fine P L I F x)" (!! yi_reached x))
				(f #"yi_fine P L I F x → x = pair s (pair m h) → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (!! yi_fine_says z y g d c e t i))
				(f2 #"x = pair s (pair m h) ∧ yi_fine P L I F x → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (by taut f))
				(f3 #"(∃ x (x = pair s (pair m h) ∧ yi_fine P L I F x)) → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (!! eex x f2))
				(by taut r f3)))
		(theorem F yi_says ((P L I F B M class) (s m h set) (bound z y g d c e t i set))
			#"is_set B ∧ is_set M → (yi_program P L I F ∧ yi_memory M) ∧ pair B (pair empty_class (pair M mz)) ∈ I → yq_at P L B M s m h → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))"
			(proof
				(a #"(yi_program P L I F ∧ yi_memory n) ∧ pair b (pair empty_class (pair n mz)) ∈ I → yq_at P L b n s m h → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (!! yi_says_at z y g d c e t i))
				(c1 #"b = B ∧ n = M → (yq_at P L b n s m h ↔ yq_at P L B M s m h)" (by congr))
				(cc2 #"b = B ∧ n = M → (pair b (pair empty_class (pair n mz)) ∈ I ↔ pair B (pair empty_class (pair M mz)) ∈ I)" (by congr))
				(cc3 #"n = M → (yi_memory n ↔ yi_memory M)" (by congr))
				(k0 #"b = B → n = M → (yi_program P L I F ∧ yi_memory M) ∧ pair B (pair empty_class (pair M mz)) ∈ I → yq_at P L B M s m h → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (by taut a c1 cc2 cc3))
				(!! yi_val n (!! yi_val0 b k0))))
		(theorem F pub yi_safe ((P L I F B M class) (s m h set)) #"(yi_program P L I F ∧ (is_set B ∧ (is_set M ∧ yi_memory M))) ∧ pair B (pair empty_class (pair M mz)) ∈ I → yq_at P L B M s m h → ¬ ym_stuck P L m s ∧ ¬ ym_wrong s"
			(proof
				(a #"is_set B ∧ is_set M → (yi_program P L I F ∧ yi_memory M) ∧ pair B (pair empty_class (pair M mz)) ∈ I → yq_at P L B M s m h → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g ∃ d ∃ c ∃ e ∃ t ∃ i s = ym_state g d c e t i mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (!! yi_says z y g d c e t i))
				(by taut a)))
		(theorem F pub yi_exits ((P L I F B M class) (g d c e t n s m h set) (bound z y set)) #"(yi_program P L I F ∧ (is_set B ∧ (is_set M ∧ yi_memory M))) ∧ pair B (pair empty_class (pair M mz)) ∈ I → yq_at P L B M s m h ∧ s = ym_state g d c e t n mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)"
			(proof
				(a #"is_set B ∧ is_set M → (yi_program P L I F ∧ yi_memory M) ∧ pair B (pair empty_class (pair M mz)) ∈ I → yq_at P L B M s m h → (¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ((∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ i1 s = ym_state g1 d1 c1 e1 t1 i1 mz) → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))" (!! yi_says z y g1 d1 c1 e1 t1 i1))
				(b0 #"s = ym_state g d c e t n mz → s = ym_state g d c e t n mz" Lid)
				(b #"s = ym_state g d c e t n mz → ∃ g1 ∃ d1 ∃ c1 ∃ e1 ∃ t1 ∃ i1 s = ym_state g1 d1 c1 e1 t1 i1 mz" (by exi b0 g d c e t n))
				(by taut a b)))
		# --Consequence and equality
		(theorem F yi_fine_more ((P L I J F E class) (x set)) #"I ⊆ J ∧ F ⊆ E → yi_fine P L I F x → yi_fine P L J E x"
			(proof
				(si #"I ⊆ J → pair b1 (pair a1 (pair m h)) ∈ I → pair b1 (pair a1 (pair m h)) ∈ J" sub_mem)
				(sf #"F ⊆ E → pair z (pair m y) ∈ F → pair z (pair m y) ∈ E" sub_mem)
				(g0 #"(I ⊆ J ∧ F ⊆ E) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) → ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I)" anr)
				(g1 #"(I ⊆ J ∧ F ⊆ E) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) → yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ I" (by inst g0 b1 a1))
				(g3 #"(I ⊆ J ∧ F ⊆ E) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) → yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ J" (by taut g1 si))
				(g2 #"(I ⊆ J ∧ F ⊆ E) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) → ∀ b1 ∀ a1 (yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ J)" (!! iald b1 (!! iald a1 g3)))
				(f0 #"(h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F) ∧ F ⊆ E → h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ E" (by taut sf))
				(f1 #"(h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F) ∧ F ⊆ E → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E)" (by exi f0 z y))
				(f3 #"h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F → F ⊆ E → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E)" (exp f1))
				(f2 #"(∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)) → F ⊆ E → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E)" (!! eex z (!! eex y f3)))
				(o0 #"(((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)))) ∧ (I ⊆ J ∧ F ⊆ E) → (((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b1 ∀ a1 (yi_goes P L g k b1 a1 → pair b1 (pair a1 (pair m h)) ∈ J) ∧ (k = mz → ∃ z1 ∃ y1 (h = pr (linux_amd64_exitEvent z1) y1 ∧ pair z1 (pair m y1) ∈ E))))" (by taut g2 f2))
				(o1 #"(((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F)))) ∧ (I ⊆ J ∧ F ⊆ E) → yi_fine P L J E x" (!! yi_fine_of b1 a1 z1 y1 o0))
				(o2 #"((x = pair s (pair m h) ∧ s = ym_state g d c e t n k) ∧ ((ym_inv s ∧ yi_env g) ∧ yi_memory m)) ∧ ((¬ ym_stuck P L m s ∧ ¬ ym_wrong s) ∧ ∀ b ∀ a (yi_goes P L g k b a → pair b (pair a (pair m h)) ∈ I) ∧ (k = mz → ∃ z ∃ y (h = pr (linux_amd64_exitEvent z) y ∧ pair z (pair m y) ∈ F))) → I ⊆ J ∧ F ⊆ E → yi_fine P L J E x" (exp o1))
				(o3 #"yi_fine P L I F x → I ⊆ J ∧ F ⊆ E → yi_fine P L J E x" (!! yi_fine_use s g d c e t n k m h b a z y o2))
				(by taut o3)))
		(theorem F yi_from_more ((P L I J F E class) (x set)) #"I ⊆ J ∧ F ⊆ E → yi_from P L I F x → yi_from P L J E x"
			(proof
				(m #"I ⊆ J ∧ F ⊆ E → yi_fine P L I F y → yi_fine P L J E y" yi_fine_more)
				(u #"I ⊆ J ∧ F ⊆ E → (reaches (yi_inner P L) x y → yi_fine P L I F y) → reaches (yi_inner P L) x y → yi_fine P L J E y" (by taut m))
				(a #"I ⊆ J ∧ F ⊆ E → ∀ y (reaches (yi_inner P L) x y → yi_fine P L I F y) → ∀ y (reaches (yi_inner P L) x y → yi_fine P L J E y)" (!! alimd y u))
				a))
		(theorem F pub yi_more ((P L I J F E G K M H class)) #"I ⊆ J ∧ F ⊆ E → yi_body P L I F G K M H → yi_body P L J E G K M H"
			(proof
				(m #"I ⊆ J ∧ F ⊆ E → yi_from P L I F x → yi_from P L J E x" yi_from_more)
				(b #"yi_body P L I F G K M H → ((g = G ∧ k = K) ∧ (m1 = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m1 h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m1) ∧ ¬ e = u1)) → yi_from P L I F x" yi_body_at)
				(a #"(I ⊆ J ∧ F ⊆ E) ∧ yi_body P L I F G K M H → ((g = G ∧ k = K) ∧ (m1 = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m1 h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m1) ∧ ¬ e = u1)) → yi_from P L J E x" (by taut m b))
				(l #"(I ⊆ J ∧ F ⊆ E) ∧ yi_body P L I F G K M H → ∀ g ∀ k ∀ m1 ∀ h ∀ d ∀ c ∀ e ∀ t ∀ n ∀ s ∀ x (((g = G ∧ k = K) ∧ (m1 = M ∧ h = H)) ∧ ((s = ym_state g d c e t n k ∧ x = pair s (pair m1 h)) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m1) ∧ ¬ e = u1)) → yi_from P L J E x)" (!! iald g (!! iald k (!! iald m1 (!! iald h (!! iald d (!! iald c (!! iald e (!! iald t (!! iald n (!! iald s (!! iald x a))))))))))))
				(r #"(I ⊆ J ∧ F ⊆ E) ∧ yi_body P L I F G K M H → yi_body P L J E G K M H" l)
				(exp r)))
		(theorem F pub yi_equal ((P L I F G A K M N H class)) #"G = A ∧ M = N → (yi_body P L I F G K M H ↔ yi_body P L I F A K N H)" (proof (by congr)))
		# --Calls of Linux
		(theorem F yi_ne41 () #"¬ u4 = u1" (proof (a #"u4 = u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne42 () #"¬ u4 = u2" (proof (a #"u4 = u2 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_ne43 () #"¬ u4 = Tb1 u1" (proof (a #"u4 = Tb1 u1 → ¬ T." (by cases)) (by taut a)))
		(theorem F yi_call_let ((P L M Y class) (Q wff) (u g d c e t n x j set) (hy #"is_set Y")) #"ym_let_step P L M g d c e t n x (pr u4 Y) j u → Q"
			(proof
				(a1 #"yb_int (pr u4 Y) g v → u4 = u1" (yi_head_int yi_set4 hy))
				(a2 #"code_ptr_op P L (pr u4 Y) g v → u4 = Tb1 u1" (yi_head_ptr yi_set4 hy))
				(a3 #"ym_false P L (pr u4 Y) g v → u4 = u1 ∨ u4 = Tb1 u1" (yi_head_false yi_set4 hy))
				(n1 #"¬ u4 = u1" yi_ne41)
				(n2 #"¬ u4 = Tb1 u1" yi_ne43)
				(n3 #"¬ u4 = u2" yi_ne42)
				(b1 #"yb_int (pr u4 Y) g v → Q" (by taut a1 n1))
				(b2 #"code_ptr_op P L (pr u4 Y) g v → Q" (by taut a2 n2))
				(b3 #"ym_false P L (pr u4 Y) g v → Q" (by taut a3 n1 n2))
				(b4 #"ym_pure P L (pr u4 Y) g d v r → Q" (by cases (open ym_pure) b1 b2))
				(l #"u4 = u2 → Q" (by taut n3))
				(by cases (open ym_let_step) b4 b3 l)))
		# A value for the name x, and the memory and the trace that come with it
		(theorem F yi_named_next ((P L I F V N E class) (g x j g2 k2 m2 h2 set))
			#"(((g2 = yb_set g x V ∧ k2 = j) ∧ (m2 = N ∧ h2 = E)) ∧ (yi_env g ∧ yi_memory N)) ∧ yi_body P L I F (yb_set g x V) j N E → (yi_env g2 ∧ yi_memory m2) ∧ yi_body P L I F g2 k2 m2 h2"
			(proof
				(en #"yi_env g → yi_env (yb_set g x V)" yi_set_env)
				(c1 #"g2 = yb_set g x V → (yi_env g2 ↔ yi_env (yb_set g x V))" (by congr))
				(cc2 #"m2 = N → (yi_memory m2 ↔ yi_memory N)" (by congr))
				(c3 #"((g2 = yb_set g x V ∧ k2 = j) ∧ (m2 = N ∧ h2 = E)) → (yi_body P L I F g2 k2 m2 h2 ↔ yi_body P L I F (yb_set g x V) j N E)" (by congr))
				(by taut en c1 cc2 c3)))
		# 2 sequences of new actions
		(theorem F yi_new2 ((A J B K class) (Q wff) (s g d c e t n k t2 n2 m h m2 h2 o r set) (bound m1 h1 set) (q #"yi_does A m h J m1 h1 ∧ yi_does B m1 h1 K m2 h2 → Q"))
			#"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ ((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ (t2 = bytes_cat t n (bytes_cat A J B) ∧ n2 = pAdd n (pAdd J K))) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → Q"
			(proof
				(sc #"seq_of A J seq_univ → seq_of B K seq_univ → seq_of (bytes_cat A J B) (pAdd J K) seq_univ" seq_catSeq)
				(w1 #"(ym_inv s ∧ s = ym_state g d c e t n k) ∧ (seq_of (bytes_cat A J B) (pAdd J K) seq_univ ∧ (t2 = bytes_cat t n (bytes_cat A J B) ∧ n2 = pAdd n (pAdd J K))) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → yi_does (bytes_cat A J B) m h (pAdd J K) m2 h2" yi_new)
				(sn #"seq_of (bytes_cat A J B) (pAdd J K) seq_univ → pNat (pAdd J K)" seq_nat)
				(nn #"(seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ yi_does (bytes_cat A J B) m h (pAdd J K) m2 h2 → pNat (pAdd J K)" (by taut sc sn))
				(sp #"(seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ z = pAdd J K → yi_does (bytes_cat A J B) m h z m2 h2 → ∃ m1 ∃ h1 (yi_does A m h J m1 h1 ∧ yi_does B m1 h1 K m2 h2)" (!! yi_split m1 h1))
				(cz #"z = pAdd J K → (yi_does (bytes_cat A J B) m h z m2 h2 ↔ yi_does (bytes_cat A J B) m h (pAdd J K) m2 h2)" (by congr))
				(q2 #"(∃ m1 ∃ h1 (yi_does A m h J m1 h1 ∧ yi_does B m1 h1 K m2 h2)) → Q" (!! eex m1 (!! eex h1 q)))
				(k1 #"((seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ yi_does (bytes_cat A J B) m h (pAdd J K) m2 h2) ∧ (finiteNat z ∧ z = pAdd J K) → Q" (by taut sp cz q2))
				(k2 #"(seq_of A J seq_univ ∧ seq_of B K seq_univ) ∧ yi_does (bytes_cat A J B) m h (pAdd J K) m2 h2 → Q" (!! opsUseNat z nn k1))
				(by taut sc w1 k2)))
		# --The steps that these calls have
		(theorem F yi_put_mmap ((Q wff) (u g d c e t n x a b f j set)) #"ym_mmap_step g d c e t n x (linux_amd64_write f a b) j u → Q" (proof (by cases (open ym_mmap_step))))
		(theorem F yi_put_munmap ((Q wff) (u g d c e t n x a b f j set)) #"ym_munmap_step g d c e t n x (linux_amd64_write f a b) j u → Q" (proof (by cases (open ym_munmap_step))))
		(theorem F yi_put_read ((M class) (Q wff) (u g d c e t n x a b f j set)) #"ym_read_step M g d c e t n x (linux_amd64_write f a b) j u → Q" (proof (by cases (open ym_read_step))))
		(theorem F yi_put_only ((P L M class) (Q wff) (u g d c e t n x a b f j set) (q #"ym_write_step M g d c e t n x (linux_amd64_write f a b) j u → Q"))
			#"yi_lets P L M g d c e t n x (linux_amd64_write f a b) j u → Q"
			(proof
				(nu #"¬ u4 = u2" yi_ne42)
				(nq #"u4 = u2 → Q" (by taut nu))
				(b0 #"ym_let_step P L M g d c e t n x (pr u4 (pr u1 (pr f (pr a b)))) j u → Q" (yi_call_let ym_pair_set))
				(b1 #"ym_let_step P L M g d c e t n x (linux_amd64_write f a b) j u → Q" b0)
				(b2 #"ym_update_step M g d c e t n x (pr u4 (pr u1 (pr f (pr a b)))) j u → Q" (yi_no_update yi_set4 ym_pair_set nq))
				(b3 #"ym_update_step M g d c e t n x (linux_amd64_write f a b) j u → Q" b2)
				(o1 #"ym_mmap_step g d c e t n x (linux_amd64_write f a b) j u → Q" yi_put_mmap)
				(o2 #"ym_munmap_step g d c e t n x (linux_amd64_write f a b) j u → Q" yi_put_munmap)
				(o3 #"ym_read_step M g d c e t n x (linux_amd64_write f a b) j u → Q" yi_put_read)
				(by taut b1 b3 o1 o2 o3 q (yi_lets P L M g d c e t n x (linux_amd64_write f a b) j u))))
		(theorem F yi_get_mmap ((Q wff) (u g d c e t n x a b f j set)) #"ym_mmap_step g d c e t n x (linux_amd64_read f a b) j u → Q" (proof (by cases (open ym_mmap_step))))
		(theorem F yi_get_munmap ((Q wff) (u g d c e t n x a b f j set)) #"ym_munmap_step g d c e t n x (linux_amd64_read f a b) j u → Q" (proof (by cases (open ym_munmap_step))))
		(theorem F yi_get_write ((M class) (Q wff) (u g d c e t n x a b f j set)) #"ym_write_step M g d c e t n x (linux_amd64_read f a b) j u → Q" (proof (by cases (open ym_write_step))))
		(theorem F yi_get_only ((P L M class) (Q wff) (u g d c e t n x a b f j set) (q #"ym_read_step M g d c e t n x (linux_amd64_read f a b) j u → Q"))
			#"yi_lets P L M g d c e t n x (linux_amd64_read f a b) j u → Q"
			(proof
				(nu #"¬ u4 = u2" yi_ne42)
				(nq #"u4 = u2 → Q" (by taut nu))
				(b0 #"ym_let_step P L M g d c e t n x (pr u4 (pr mz (pr f (pr a b)))) j u → Q" (yi_call_let ym_pair_set))
				(b1 #"ym_let_step P L M g d c e t n x (linux_amd64_read f a b) j u → Q" b0)
				(b2 #"ym_update_step M g d c e t n x (pr u4 (pr mz (pr f (pr a b)))) j u → Q" (yi_no_update yi_set4 ym_pair_set nq))
				(b3 #"ym_update_step M g d c e t n x (linux_amd64_read f a b) j u → Q" b2)
				(o1 #"ym_mmap_step g d c e t n x (linux_amd64_read f a b) j u → Q" yi_get_mmap)
				(o2 #"ym_munmap_step g d c e t n x (linux_amd64_read f a b) j u → Q" yi_get_munmap)
				(o3 #"ym_write_step M g d c e t n x (linux_amd64_read f a b) j u → Q" yi_get_write)
				(by taut b1 b3 o1 o2 o3 q (yi_lets P L M g d c e t n x (linux_amd64_read f a b) j u))))
		(theorem F yi_map_munmap ((Q wff) (u g d c e t n x a j set)) #"ym_munmap_step g d c e t n x (linux_amd64_mmap a) j u → Q" (proof (by cases (open ym_munmap_step))))
		(theorem F yi_map_read ((M class) (Q wff) (u g d c e t n x a j set)) #"ym_read_step M g d c e t n x (linux_amd64_mmap a) j u → Q" (proof (by cases (open ym_read_step))))
		(theorem F yi_map_write ((M class) (Q wff) (u g d c e t n x a j set)) #"ym_write_step M g d c e t n x (linux_amd64_mmap a) j u → Q" (proof (by cases (open ym_write_step))))
		(theorem F yi_map_only ((P L M class) (Q wff) (u g d c e t n x a j set) (q #"ym_mmap_step g d c e t n x (linux_amd64_mmap a) j u → Q"))
			#"yi_lets P L M g d c e t n x (linux_amd64_mmap a) j u → Q"
			(proof
				(nu #"¬ u4 = u2" yi_ne42)
				(nq #"u4 = u2 → Q" (by taut nu))
				(b0 #"ym_let_step P L M g d c e t n x (pr u4 (pr u2 a)) j u → Q" (yi_call_let ym_pair_set))
				(b1 #"ym_let_step P L M g d c e t n x (linux_amd64_mmap a) j u → Q" b0)
				(b2 #"ym_update_step M g d c e t n x (pr u4 (pr u2 a)) j u → Q" (yi_no_update yi_set4 ym_pair_set nq))
				(b3 #"ym_update_step M g d c e t n x (linux_amd64_mmap a) j u → Q" b2)
				(o1 #"ym_munmap_step g d c e t n x (linux_amd64_mmap a) j u → Q" yi_map_munmap)
				(o2 #"ym_read_step M g d c e t n x (linux_amd64_mmap a) j u → Q" yi_map_read)
				(o3 #"ym_write_step M g d c e t n x (linux_amd64_mmap a) j u → Q" yi_map_write)
				(by taut b1 b3 o1 o2 o3 q (yi_lets P L M g d c e t n x (linux_amd64_mmap a) j u))))
		# --`write`
		(theorem F yi_put_way ((M class) (Q wff) (u g d c e t n x a b f j g2 d2 c2 e2 t2 n2 k2 set) (bound v p k r y z w q h set)
				(h1 #"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (linux_amd64_count k r ∧ ym_take p k z h c w)) ∧ (((g2 = yb_set g x (pr (yb_bv u40) r) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c)) ∧ n2 = pAdd n (pAdd k u2))) ∧ e2 = e) → Q")
				(h2 #"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (linux_amd64_error r ∧ ym_take p k z h c w)) ∧ (((g2 = yb_set g x (pr (yb_bv u40) r) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c)) ∧ n2 = pAdd n (pAdd k u2))) ∧ e2 = e) → Q"))
			#"ym_write_step M g d c e t n x (linux_amd64_write f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof (by cases (open ym_write_step) h1 h2)))
		# What the actions of `write` do
		(theorem F yi_put_does ((D E C class) (Q wff) (s g d c e t n v t2 n2 m h m2 h2 o r p k z w q y set)
				(q0 #"bytes_slice m p k = z ∧ (m2 = m ∧ h2 = pr E h) → Q"))
			#"((ym_inv s ∧ s = ym_state g d c e t n v) ∧ ((ym_take p k z q c w ∧ (pNat p ∧ ym_mapped m p k)) ∧ (t2 = bytes_cat t n (bytes_cat w k (ym_emit y E D C)) ∧ n2 = pAdd n (pAdd k u2)))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → Q"
			(proof
				(f1 #"ym_take p k z q c w ↔ bytes_seq z k ∧ w = ym_filled kind_read p k z q c" yi_take_is)
				(f2 #"bytes_seq z k ∧ w = ym_filled kind_read p k z q c → (seq_of w k seq_univ ∧ seq_of z k seq_octets) ∧ yi_accesses kind_read p z w empty_class q c" yi_filled_by)
				(sq #"seq_of (ym_emit y E D C) u2 seq_univ" (ym_two_seq ym_pair_set ym_pair_set))
				(l1 #"((seq_of z k seq_octets ∧ yi_accesses kind_read p z w empty_class q c) ∧ pNat p) ∧ ym_mapped m p k → yi_does w m h k m1 h1 → (m1 = m ∧ h1 = h) ∧ bytes_slice m p k = z" yi_loads)
				(l2 #"yi_does (ym_emit y E D C) m1 h1 u2 m2 h2 → y = h1 ∧ (m2 = m1 ∧ h2 = pr E h1)" yi_emits)
				(cc1 #"h1 = h → pr E h1 = pr E h" (by congr))
				(cc2 #"h2 = pr E h1 ∧ h1 = h → h2 = pr E h" (mEqTrd anl (Lsyl cc1 anr)))
				(cc3 #"m2 = m1 ∧ m1 = m → m2 = m" (mEqTrd anl anr))
				(q1 #"yi_does w m h k m1 h1 ∧ yi_does (ym_emit y E D C) m1 h1 u2 m2 h2 → ((seq_of z k seq_octets ∧ yi_accesses kind_read p z w empty_class q c) ∧ pNat p) ∧ ym_mapped m p k → Q" (by taut l1 l2 cc2 cc3 q0))
				(nn #"(ym_inv s ∧ s = ym_state g d c e t n v) ∧ ((seq_of w k seq_univ ∧ seq_of (ym_emit y E D C) u2 seq_univ) ∧ (t2 = bytes_cat t n (bytes_cat w k (ym_emit y E D C)) ∧ n2 = pAdd n (pAdd k u2))) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → ((seq_of z k seq_octets ∧ yi_accesses kind_read p z w empty_class q c) ∧ pNat p) ∧ ym_mapped m p k → Q" (!! yi_new2 m1 h1 q1))
				(by taut f1 f2 sq nn)))
		(theorem F yi_put_finds ((M class) (Q wff) (u g d c e t n x a b f j g2 d2 c2 e2 t2 n2 k2 v p k set) (bound r y z w q h set)
				(q0 #"(yi_result k r ∧ ym_take p k z h c w) ∧ (((g2 = yb_set g x (pr (yb_bv u40) r) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c)) ∧ n2 = pAdd n (pAdd k u2))) ∧ e2 = e) → Q"))
			#"((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → ym_write_step M g d c e t n x (linux_amd64_write f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof
				(e1 #"yi_env g → yb_at g f (yb_bv u40) v ∧ yb_at g f (yb_bv u40) v1 → v1 = v" yi_at_word)
				(e2b #"yi_env g → yb_at g a (yb_bv u40) p ∧ yb_at g a (yb_bv u40) p1 → p1 = p" yi_at_word)
				(e3 #"yi_env g → yb_at g b (yb_bv u40) k ∧ yb_at g b (yb_bv u40) k1 → k1 = k" yi_at_word)
				(ct #"p1 = p ∧ k1 = k → (ym_take p1 k1 z h c w ↔ ym_take p k z h c w)" (by congr))
				(cc1 #"k1 = k → (linux_amd64_count k1 r ↔ linux_amd64_count k r)" (by congr))
				(cw #"v1 = v ∧ k1 = k → bytes_cat t n (bytes_cat w k1 (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new n k1)) c)) = bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))" (by congr))
				(cn #"k1 = k → pAdd n (pAdd k1 u2) = pAdd n (pAdd k u2)" (by congr))
				(wt #"t2 = bytes_cat t n (bytes_cat w k1 (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new n k1)) c)) ∧ (v1 = v ∧ k1 = k) → t2 = bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))" (mEqTrd anl (Lsyl cw anr)))
				(wn #"n2 = pAdd n (pAdd k1 u2) ∧ k1 = k → n2 = pAdd n (pAdd k u2)" (mEqTrd anl (Lsyl cn anr)))
				(h1 #"(((yb_at g f (yb_bv u40) v1 ∧ yb_at g a (yb_bv u40) p1) ∧ yb_at g b (yb_bv u40) k1) ∧ (linux_amd64_count k1 r ∧ ym_take p1 k1 z h c w)) ∧ (((g2 = yb_set g x (pr (yb_bv u40) r) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat w k1 (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new n k1)) c)) ∧ n2 = pAdd n (pAdd k1 u2))) ∧ e2 = e) → ((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → Q" (by taut e1 e2b e3 ct cc1 wt wn q0 (yi_result k r)))
				(h2 #"(((yb_at g f (yb_bv u40) v1 ∧ yb_at g a (yb_bv u40) p1) ∧ yb_at g b (yb_bv u40) k1) ∧ (linux_amd64_error r ∧ ym_take p1 k1 z h c w)) ∧ (((g2 = yb_set g x (pr (yb_bv u40) r) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat w k1 (ym_emit y (linux_amd64_writeEvent v1 z r) (union_class q (ym_new n k1)) c)) ∧ n2 = pAdd n (pAdd k1 u2))) ∧ e2 = e) → ((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → Q" (by taut e1 e2b e3 ct wt wn q0 (yi_result k r)))
				(way #"ym_write_step M g d c e t n x (linux_amd64_write f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → Q" (!! yi_put_way v1 p1 k1 r y z w q h h1 h2))
				(by taut way)))
		(theorem F yi_put_step ((P L I F class) (g x a b f j m h v p k u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s w set) (bound i set))
			#"(((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (pNat p ∧ ym_mapped m p k)) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n w)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_write_step m g d c e t n x (linux_amd64_write f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2"
			(proof
				(al0 #"∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h)) → ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h))" Lid)
				(al #"∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h)) → yi_result k i1 → yi_body P L I F (yb_set g x (pr (yb_bv u40) i1)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i1) h)" (by inst al0 i1))
				(ce #"bytes_slice m p k = z → pr (linux_amd64_writeEvent v (bytes_slice m p k) i1) h = pr (linux_amd64_writeEvent v z i1) h" (by congr))
				(eh #"h2 = pr (linux_amd64_writeEvent v z i1) h ∧ bytes_slice m p k = z → h2 = pr (linux_amd64_writeEvent v (bytes_slice m p k) i1) h" (mEqTrd anl (opsSym (Lsyl ce anr))))
				(nx #"(((g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j) ∧ (m2 = m ∧ h2 = pr (linux_amd64_writeEvent v (bytes_slice m p k) i1) h)) ∧ (yi_env g ∧ yi_memory m)) ∧ yi_body P L I F (yb_set g x (pr (yb_bv u40) i1)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i1) h) → (yi_env g2 ∧ yi_memory m2) ∧ yi_body P L I F g2 k2 m2 h2" yi_named_next)
				(q1 #"bytes_slice m p k = z ∧ (m2 = m ∧ h2 = pr (linux_amd64_writeEvent v z i1) h) → (((yi_result k i1 ∧ (g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j)) ∧ e2 = e) ∧ (yi_env g ∧ yi_memory m)) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut al eh nx))
				(do #"((ym_inv s ∧ s = ym_state g d c e t n w) ∧ ((ym_take p k z h1 c w1 ∧ (pNat p ∧ ym_mapped m p k)) ∧ (t2 = bytes_cat t n (bytes_cat w1 k (ym_emit y (linux_amd64_writeEvent v z i1) (union_class q (ym_new n k)) c)) ∧ n2 = pAdd n (pAdd k u2)))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → (((yi_result k i1 ∧ (g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j)) ∧ e2 = e) ∧ (yi_env g ∧ yi_memory m)) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (yi_put_does q1))
				(q2 #"(yi_result k i1 ∧ ym_take p k z h1 c w1) ∧ (((g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat w1 k (ym_emit y (linux_amd64_writeEvent v z i1) (union_class q (ym_new n k)) c)) ∧ n2 = pAdd n (pAdd k u2))) ∧ e2 = e) → ((((pNat p ∧ ym_mapped m p k) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n w)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut do))
				(fi #"((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → ym_write_step m g d c e t n x (linux_amd64_write f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((((pNat p ∧ ym_mapped m p k) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n w)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (!! yi_put_finds i1 y z w1 q h1 q2))
				(by taut fi)))
		(theorem F yi_error_of ((x e set)) #"(pNat x ∧ pAdd x u1 = word_mod64) ∧ e = u1 → linux_amd64_error x"
			(proof
				(n1 #"pNat u1" tu1)
				(c1 #"e = u1 → (pNat e ↔ pNat u1)" (by congr))
				(cc2 #"e = u1 → (paLT e u1000 ↔ paLT u1 u1000)" (by congr))
				(cc3 #"e = u1 → (paLT mz e ↔ paLT mz u1)" (by congr))
				(cc4 #"e = u1 → pAdd x e = pAdd x u1" (by congr))
				(l1 #"paLT u1 u1000" (by lia))
				(l2 #"paLT mz u1" (by lia))
				(f #"pNat e → finiteNat e" lit_fin)
				(s #"pAdd x u1 = word_mod64 ∧ e = u1 → pAdd x e = word_mod64" (mEqTrd (Lsyl cc4 anr) anl))
				(w #"finiteNat e ∧ paLT e u1000 → word_below u1000 e" Lid)
				(b #"(pNat x ∧ pAdd x u1 = word_mod64) ∧ e = u1 → word_below u1000 e ∧ paLT mz e ∧ pAdd x e = word_mod64" (by taut n1 c1 cc2 cc3 l1 l2 f s w))
				(b1 #"(pNat x ∧ pAdd x u1 = word_mod64) ∧ e = u1 → ∃ i (word_below u1000 i ∧ paLT mz i ∧ pAdd x i = word_mod64)" (by exi b e))
				(b2 #"(pNat x ∧ pAdd x u1 = word_mod64) ∧ e = u1 → pNat x ∧ ∃ i (word_below u1000 i ∧ paLT mz i ∧ pAdd x i = word_mod64)" (by taut b1))
				b2))
		# 2^64 - 1
		(define top (let loop ((i 63) (s "u1")) (if (= i 0) s (loop (- i 1) (string-append "(Tb1 " s ")")))))
		(theorem F yi_top_nat () (string-append "pNat " top) (bkM-nat (- (expt 2 64) 1)))
		(theorem F yi_top_next () (string-append "pAdd " top " u1 = word_mod64") (bkM-add (- (expt 2 64) 1) 1))
		(theorem F yi_error_some ((bound z set)) #"∃ z linux_amd64_error z"
			(proof
				(a #"(pNat x ∧ pAdd x u1 = word_mod64) ∧ e = u1 → linux_amd64_error x" yi_error_of)
				(a1 #"e = u1 → pNat x ∧ pAdd x u1 = word_mod64 → linux_amd64_error x" (by taut a))
				(a2 #"pNat x ∧ pAdd x u1 = word_mod64 → linux_amd64_error x" (ax_mp yi_set1 (!! yi_val0 e a1)))
				(a3 #"pNat x ∧ pAdd x u1 = word_mod64 → ∃ z linux_amd64_error z" (by exi a2 x))
				(k #"T. → ∃ z linux_amd64_error z" (!! opsUseNat x (La1i yi_top_nat) (Lsyl a3 (iand (mpbird (Lsyl bNatCong (Lsyl anr anr)) (La1i yi_top_nat)) (mEqTrd (Lsyl Taddeq1 (Lsyl anr anr)) (La1i yi_top_next))))))
				(ax_mp tru k)))
		(theorem F yi_put_make ((M class) (u g d c e t n x a b f j v p k r y z w q h set))
			#"((((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ((linux_amd64_error r ∧ ym_running y) ∧ ym_take p k z h c w)) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))) ∧ h = ym_deps d f) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j → ym_write_step M g d c e t n x (linux_amd64_write f a b) j u"
			(proof (by builds (open ym_write_step))))
		(theorem F yi_three_set ((d a b f set)) #"is_set (union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)))"
			(proof
				(a1 #"is_set (union_class (ym_deps d a) (ym_deps d b))" ym_deps_both_set)
				(a2 #"is_set (union_class (ym_deps d a) (ym_deps d b)) → is_set (union_class q (union_class (ym_deps d a) (ym_deps d b)))" ym_union_set)
				(c #"q = ym_deps d f → (is_set (union_class q (union_class (ym_deps d a) (ym_deps d b))) ↔ is_set (union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))))" (by congr))
				(k #"q = ym_deps d f → is_set (union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)))" (by taut a1 a2 c))
				(ax_mp ym_deps_set_is_set (!! yi_val0 q k))))
		(theorem F yi_put_some ((M class) (g d c e t n x a b f j v p k set) (bound u set))
			#"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u"
			(proof
				(m #"((((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ((linux_amd64_error r ∧ ym_running y) ∧ ym_take p k z h c w)) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))) ∧ h = ym_deps d f) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j → ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" yi_put_make)
				(ry #"y = mz → ym_running y" yi_running_mz)
				(tk #"ym_take p k z h c w ↔ bytes_seq z k ∧ w = ym_filled kind_read p k z h c" yi_take_is)
				(k0 #"u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j → w = ym_filled kind_read p k z h c ∧ (bytes_seq z k ∧ (linux_amd64_error r ∧ (y = mz ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))))) → ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (by taut m ry tk))
				(k1 #"w = ym_filled kind_read p k z h c ∧ (bytes_seq z k ∧ (linux_amd64_error r ∧ (y = mz ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))))) → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (!! yi_made u ym_pair_set k0))
				(k2 #"(∃ w w = ym_filled kind_read p k z h c) → bytes_seq z k ∧ (linux_amd64_error r ∧ (y = mz ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)))))) → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (!! eex w (exp k1)))
				(ws #"bytes_seq z k → ∃ w w = ym_filled kind_read p k z h c" (!! yi_filled_set w))
				(k3 #"bytes_seq z k → linux_amd64_error r ∧ (y = mz ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))) → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (by taut k2 ws))
				(k4 #"(∃ z bytes_seq z k) → linux_amd64_error r ∧ (y = mz ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))) → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (!! eex z k3))
				(zs #"pNat k → ∃ z bytes_seq z k" (!! yi_zeros_set z))
				(k5 #"linux_amd64_error r → y = mz → q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (by taut k4 zs))
				(k6 #"y = mz → q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (ax_mp (!! yi_error_some r) (!! eex r k5)))
				(k7 #"q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (ax_mp yi_set0 (!! yi_val0 y k6)))
				(k8 #"h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_write_step M g d c e t n x (linux_amd64_write f a b) j u" (ax_mp yi_three_set (!! yi_val0 q k7)))
				(ax_mp ym_deps_set_is_set (!! yi_val0 h k8))))
		(theorem F yi_put_at ((P L I F class) (g x a b f j m h v p k set) (bound i set))
			#"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k) → ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h)) → yi_body P L I F g (yb_let x (linux_amd64_write f a b) j) m h"
			(proof
				(s1 #"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ pNat k → ∃ u ym_write_step m g d c e t n x (linux_amd64_write f a b) j u" (!! yi_put_some u))
				(s2 #"ym_write_step m g d c e t n x (linux_amd64_write f a b) j u → yi_lets P L m g d c e t n x (linux_amd64_write f a b) j u" (by taut (yi_lets P L m g d c e t n x (linux_amd64_write f a b) j u)))
				(s3 #"(∃ u ym_write_step m g d c e t n x (linux_amd64_write f a b) j u) → ∃ u yi_lets P L m g d c e t n x (linux_amd64_write f a b) j u" (!! eximi u s2))
				(some #"((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k)) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h)) → ∃ u yi_lets P L m g d c e t n x (linux_amd64_write f a b) j u" (by taut s1 s3))
				(st #"(((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (pNat p ∧ ym_mapped m p k)) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k1)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_write_step m g d c e t n x (linux_amd64_write f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" yi_put_step)
				(on #"yi_lets P L m g d c e t n x (linux_amd64_write f a b) j u → ym_write_step m g d c e t n x (linux_amd64_write f a b) j u" (yi_put_only Lid))
				(next #"(((((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k)) ∧ ∀ i (yi_result k i → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j m (pr (linux_amd64_writeEvent v (bytes_slice m p k) i) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e t n k1)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r)) → yi_lets P L m g d c e t n x (linux_amd64_write f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e) ∧ yi_body P L I F g2 k2 m2 h2" (by taut st on))
				(exp (!! yi_let_op u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e t n s v2 b9 a9 k1 f9 ym_pair_set some next))))
		(define F (classed F 'yi_write 'yi_put_at '((x . X) (j . J) (a . A) (b . B) (f . D)) '((v . V) (p . R) (k . K)) '(P L I F (bound i set))
			"(((yb_at G D (yb_bv u40) V ∧ yb_at G A (yb_bv u40) R) ∧ yb_at G B (yb_bv u40) K) ∧ (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K)) ∧ (pNat R ∧ pNat K) → ∀ i (yi_result K i → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J M (pr (linux_amd64_writeEvent V (bytes_slice M R K) i) H)) → yi_body P L I F G (yb_let X (linux_amd64_write D A B) J) M H"))
		# --`read`
		(theorem F yi_get_way ((M class) (Q wff) (u g d c e t n x a b f j g2 d2 c2 e2 t2 n2 k2 set) (bound v p k i y z l w q h s set)
				(h1 #"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ ((bytes_seq z k ∧ (linux_amd64_count k i ∧ s = bytes_slice z mz i)) ∧ (l = linux_amd64_readEvent v k i s ∧ ym_fill p k z (union_class h (ym_new n u1)) c w))) ∧ (((g2 = yb_set g x (pr (yb_bv u40) i) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w) ∧ n2 = pAdd n (pAdd u2 k))) ∧ e2 = e) → Q")
				(h2 #"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ ((bytes_seq z k ∧ (linux_amd64_error i ∧ s = bytes_empty)) ∧ (l = linux_amd64_readEvent v k i s ∧ ym_fill p k z (union_class h (ym_new n u1)) c w))) ∧ (((g2 = yb_set g x (pr (yb_bv u40) i) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w) ∧ n2 = pAdd n (pAdd u2 k))) ∧ e2 = e) → Q"))
			#"ym_read_step M g d c e t n x (linux_amd64_read f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof (by cases (open ym_read_step) h1 h2)))
		(theorem F yi_get_finds ((M class) (Q wff) (u g d c e t n x a b f j g2 d2 c2 e2 t2 n2 k2 v p k set) (bound i y z l w q h s set)
				(q0 #"((bytes_seq z k ∧ yi_got k z i s) ∧ (l = linux_amd64_readEvent v k i s ∧ ym_fill p k z (union_class h (ym_new n u1)) c w)) ∧ (((g2 = yb_set g x (pr (yb_bv u40) i) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w) ∧ n2 = pAdd n (pAdd u2 k))) ∧ e2 = e) → Q"))
			#"((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → ym_read_step M g d c e t n x (linux_amd64_read f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → Q"
			(proof
				(e1 #"yi_env g → yb_at g f (yb_bv u40) v ∧ yb_at g f (yb_bv u40) v1 → v1 = v" yi_at_word)
				(e2b #"yi_env g → yb_at g a (yb_bv u40) p ∧ yb_at g a (yb_bv u40) p1 → p1 = p" yi_at_word)
				(e3 #"yi_env g → yb_at g b (yb_bv u40) k ∧ yb_at g b (yb_bv u40) k1 → k1 = k" yi_at_word)
				(ct #"p1 = p ∧ k1 = k → (ym_fill p1 k1 z (union_class h (ym_new n u1)) c w ↔ ym_fill p k z (union_class h (ym_new n u1)) c w)" (by congr))
				(cc1 #"k1 = k → (linux_amd64_count k1 i ↔ linux_amd64_count k i)" (by congr))
				(cc2 #"k1 = k → (bytes_seq z k1 ↔ bytes_seq z k)" (by congr))
				(cw #"v1 = v ∧ k1 = k → (l = linux_amd64_readEvent v1 k1 i s ↔ l = linux_amd64_readEvent v k i s)" (by congr))
				(cn #"k1 = k → (n2 = pAdd n (pAdd u2 k1) ↔ n2 = pAdd n (pAdd u2 k))" (by congr))
				(h1 #"(((yb_at g f (yb_bv u40) v1 ∧ yb_at g a (yb_bv u40) p1) ∧ yb_at g b (yb_bv u40) k1) ∧ ((bytes_seq z k1 ∧ (linux_amd64_count k1 i ∧ s = bytes_slice z mz i)) ∧ (l = linux_amd64_readEvent v1 k1 i s ∧ ym_fill p1 k1 z (union_class h (ym_new n u1)) c w))) ∧ (((g2 = yb_set g x (pr (yb_bv u40) i) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w) ∧ n2 = pAdd n (pAdd u2 k1))) ∧ e2 = e) → ((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → Q" (by taut e1 e2b e3 ct cc1 cc2 cw cn q0 (yi_got k z i s)))
				(h2 #"(((yb_at g f (yb_bv u40) v1 ∧ yb_at g a (yb_bv u40) p1) ∧ yb_at g b (yb_bv u40) k1) ∧ ((bytes_seq z k1 ∧ (linux_amd64_error i ∧ s = bytes_empty)) ∧ (l = linux_amd64_readEvent v1 k1 i s ∧ ym_fill p1 k1 z (union_class h (ym_new n u1)) c w))) ∧ (((g2 = yb_set g x (pr (yb_bv u40) i) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w) ∧ n2 = pAdd n (pAdd u2 k1))) ∧ e2 = e) → ((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → Q" (by taut e1 e2b e3 ct cc2 cw cn q0 (yi_got k z i s)))
				(way #"ym_read_step M g d c e t n x (linux_amd64_read f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → Q" (!! yi_get_way v1 p1 k1 i y z l w q h s h1 h2))
				(by taut way)))
		(theorem F yi_get_does ((D X C class) (Q wff) (s g d c e t n v t2 n2 m h m2 h2 o r p k z w l y set)
				(q0 #"m2 = seq_write m p z k ∧ h2 = pr l h → Q"))
			#"((ym_inv s ∧ s = ym_state g d c e t n v) ∧ (((bytes_seq z k ∧ ym_fill p k z X c w) ∧ (pNat p ∧ yi_pairs m)) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l D C) u2 w) ∧ n2 = pAdd n (pAdd u2 k)))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → Q"
			(proof
				(f1 #"ym_fill p k z X c w ↔ bytes_seq z k ∧ w = ym_filled kind_write p k z X c" yi_fill_is)
				(f2 #"bytes_seq z k ∧ w = ym_filled kind_write p k z X c → (seq_of w k seq_univ ∧ seq_of z k seq_octets) ∧ yi_accesses kind_write p z w empty_class X c" yi_filled_by)
				(sq #"seq_of (ym_emit y l D C) u2 seq_univ" (ym_two_seq ym_pair_set ym_pair_set))
				(l1 #"((seq_of z k seq_octets ∧ yi_accesses kind_write p z w empty_class X c) ∧ pNat p) ∧ yi_pairs m1 → yi_does w m1 h1 k m2 h2 → m2 = seq_write m1 p z k ∧ h2 = h1" yi_stores)
				(l2 #"yi_does (ym_emit y l D C) m h u2 m1 h1 → y = h ∧ (m1 = m ∧ h1 = pr l h)" yi_emits)
				(cc1 #"m1 = m → seq_write m1 p z k = seq_write m p z k" (by congr))
				(cc2 #"m2 = seq_write m1 p z k ∧ m1 = m → m2 = seq_write m p z k" (mEqTrd anl (Lsyl cc1 anr)))
				(cc3 #"h2 = h1 ∧ h1 = pr l h → h2 = pr l h" (mEqTrd anl anr))
				(cp #"m1 = m → (yi_pairs m1 ↔ yi_pairs m)" (by congr))
				(q1 #"yi_does (ym_emit y l D C) m h u2 m1 h1 ∧ yi_does w m1 h1 k m2 h2 → ((seq_of z k seq_octets ∧ yi_accesses kind_write p z w empty_class X c) ∧ pNat p) ∧ yi_pairs m → Q" (by taut l1 l2 cc2 cc3 cp q0))
				(nn #"(ym_inv s ∧ s = ym_state g d c e t n v) ∧ ((seq_of (ym_emit y l D C) u2 seq_univ ∧ seq_of w k seq_univ) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l D C) u2 w) ∧ n2 = pAdd n (pAdd u2 k))) → (o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r → ((seq_of z k seq_octets ∧ yi_accesses kind_write p z w empty_class X c) ∧ pNat p) ∧ yi_pairs m → Q" (!! yi_new2 m1 h1 q1))
				(by taut f1 f2 sq nn)))
		# The state after it is that of some octets, result and event
		(theorem F yi_get_next ((P L I F class) (g x j m h v p k g2 k2 m2 h2 y z l s set) (bound i e w set))
			#"((yi_env g ∧ yi_memory m) ∧ (pNat p ∧ ∀ i ∀ w ∀ e (bytes_seq w k ∧ yi_got k w i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p w k) (pr (linux_amd64_readEvent v k i e) h)))) ∧ ((bytes_seq z k ∧ yi_got k z y s) ∧ ((g2 = yb_set g x (pr (yb_bv u40) y) ∧ k2 = j) ∧ (l = linux_amd64_readEvent v k y s ∧ (m2 = seq_write m p z k ∧ h2 = pr l h)))) → (yi_env g2 ∧ yi_memory m2) ∧ yi_body P L I F g2 k2 m2 h2"
			(proof
				(al0 #"∀ i ∀ w ∀ e (bytes_seq w k ∧ yi_got k w i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p w k) (pr (linux_amd64_readEvent v k i e) h)) → ∀ i ∀ w ∀ e (bytes_seq w k ∧ yi_got k w i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p w k) (pr (linux_amd64_readEvent v k i e) h))" Lid)
				(al #"∀ i ∀ w ∀ e (bytes_seq w k ∧ yi_got k w i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p w k) (pr (linux_amd64_readEvent v k i e) h)) → bytes_seq z k ∧ yi_got k z y s → yi_body P L I F (yb_set g x (pr (yb_bv u40) y)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k y s) h)" (by inst al0 y z s))
				(ce #"l = linux_amd64_readEvent v k y s → pr l h = pr (linux_amd64_readEvent v k y s) h" (by congr))
				(eh #"h2 = pr l h ∧ l = linux_amd64_readEvent v k y s → h2 = pr (linux_amd64_readEvent v k y s) h" (mEqTrd anl (Lsyl ce anr)))
				(sq #"bytes_seq z k ↔ seq_of z k seq_octets" seq_bytes)
				(wm #"yi_memory m ∧ (seq_of z k seq_octets ∧ pNat p) → yi_memory (seq_write m p z k)" yi_write_memory)
				(nx #"(((g2 = yb_set g x (pr (yb_bv u40) y) ∧ k2 = j) ∧ (m2 = seq_write m p z k ∧ h2 = pr (linux_amd64_readEvent v k y s) h)) ∧ (yi_env g ∧ yi_memory (seq_write m p z k))) ∧ yi_body P L I F (yb_set g x (pr (yb_bv u40) y)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k y s) h) → (yi_env g2 ∧ yi_memory m2) ∧ yi_body P L I F g2 k2 m2 h2" yi_named_next)
				(by taut al eh sq wm nx)))
		(theorem F yi_get_step ((P L I F class) (g x a b f j m h v p k u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e9 t n s v2 set) (bound i z e set))
			#"(((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ pNat p) ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e9 t n v2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_read_step m g d c e9 t n x (linux_amd64_read f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e9) ∧ yi_body P L I F g2 k2 m2 h2"
			(proof
				(nx #"((yi_env g ∧ yi_memory m) ∧ (pNat p ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h)))) ∧ ((bytes_seq z1 k ∧ yi_got k z1 i1 s1) ∧ ((g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j) ∧ (l = linux_amd64_readEvent v k i1 s1 ∧ (m2 = seq_write m p z1 k ∧ h2 = pr l h)))) → (yi_env g2 ∧ yi_memory m2) ∧ yi_body P L I F g2 k2 m2 h2" (!! yi_get_next i e z))
				(q1 #"m2 = seq_write m p z1 k ∧ h2 = pr l h → (((yi_env g ∧ yi_memory m) ∧ (pNat p ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h)))) ∧ ((bytes_seq z1 k ∧ yi_got k z1 i1 s1) ∧ ((g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j) ∧ l = linux_amd64_readEvent v k i1 s1))) ∧ e2 = e9 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e9) ∧ yi_body P L I F g2 k2 m2 h2" (by taut nx))
				(do #"((ym_inv s ∧ s = ym_state g d c e9 t n v2) ∧ (((bytes_seq z1 k ∧ ym_fill p k z1 (union_class h1 (ym_new n u1)) c w) ∧ (pNat p ∧ yi_pairs m)) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w) ∧ n2 = pAdd n (pAdd u2 k)))) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → (((yi_env g ∧ yi_memory m) ∧ (pNat p ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h)))) ∧ ((bytes_seq z1 k ∧ yi_got k z1 i1 s1) ∧ ((g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j) ∧ l = linux_amd64_readEvent v k i1 s1))) ∧ e2 = e9 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e9) ∧ yi_body P L I F g2 k2 m2 h2" (yi_get_does q1))
				(mp #"yi_memory m → yi_pairs m" anl)
				(q2 #"((bytes_seq z1 k ∧ yi_got k z1 i1 s1) ∧ (l = linux_amd64_readEvent v k i1 s1 ∧ ym_fill p k z1 (union_class h1 (ym_new n u1)) c w)) ∧ (((g2 = yb_set g x (pr (yb_bv u40) i1) ∧ k2 = j) ∧ (t2 = bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w) ∧ n2 = pAdd n (pAdd u2 k))) ∧ e2 = e9) → ((pNat p ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e9 t n v2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e9) ∧ yi_body P L I F g2 k2 m2 h2" (by taut do mp))
				(fi #"((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ yi_env g → ym_read_step m g d c e9 t n x (linux_amd64_read f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((pNat p ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e9 t n v2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e9) ∧ yi_body P L I F g2 k2 m2 h2" (!! yi_get_finds i1 y z1 l w q h1 s1 q2))
				(by taut fi)))
		(theorem F yi_get_make ((M class) (u g d c e t n x a b f j v p k i y z l w q h s set))
			#"((((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ((linux_amd64_error i ∧ (ym_running y ∧ bytes_seq z k)) ∧ ym_fill p k z (union_class h (ym_new n u1)) c w)) ∧ (s = bytes_empty ∧ l = linux_amd64_readEvent v k i s)) ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ h = ym_deps d f)) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) i)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w)) (pAdd n (pAdd u2 k)) j → ym_read_step M g d c e t n x (linux_amd64_read f a b) j u"
			(proof (by builds (open ym_read_step))))
		(theorem F yi_get_some ((M class) (g d c e t n x a b f j v p k set) (bound u set))
			#"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u"
			(proof
				(m #"((((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ ((linux_amd64_error i ∧ (ym_running y ∧ bytes_seq z k)) ∧ ym_fill p k z (union_class h (ym_new n u1)) c w)) ∧ (s = bytes_empty ∧ l = linux_amd64_readEvent v k i s)) ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ h = ym_deps d f)) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) i)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w)) (pAdd n (pAdd u2 k)) j → ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" yi_get_make)
				(ry #"y = mz → ym_running y" yi_running_mz)
				(tk #"ym_fill p k z (union_class h (ym_new n u1)) c w ↔ bytes_seq z k ∧ w = ym_filled kind_write p k z (union_class h (ym_new n u1)) c" yi_fill_is)
				(k0 #"u = ym_state (yb_set g x (pr (yb_bv u40) i)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w)) (pAdd n (pAdd u2 k)) j → w = ym_filled kind_write p k z (union_class h (ym_new n u1)) c ∧ (bytes_seq z k ∧ (linux_amd64_error i ∧ (y = mz ∧ (l = linux_amd64_readEvent v k i s ∧ (s = bytes_empty ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))))))) → ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (by taut m ry tk))
				(k1 #"w = ym_filled kind_write p k z (union_class h (ym_new n u1)) c ∧ (bytes_seq z k ∧ (linux_amd64_error i ∧ (y = mz ∧ (l = linux_amd64_readEvent v k i s ∧ (s = bytes_empty ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))))))) → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (!! yi_made u ym_pair_set k0))
				(k2 #"(∃ w w = ym_filled kind_write p k z (union_class h (ym_new n u1)) c) → bytes_seq z k ∧ (linux_amd64_error i ∧ (y = mz ∧ (l = linux_amd64_readEvent v k i s ∧ (s = bytes_empty ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)))))))) → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (!! eex w (exp k1)))
				(ws #"bytes_seq z k → ∃ w w = ym_filled kind_write p k z (union_class h (ym_new n u1)) c" (!! yi_filled_set w))
				(k3 #"bytes_seq z k → linux_amd64_error i ∧ (y = mz ∧ (l = linux_amd64_readEvent v k i s ∧ (s = bytes_empty ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))))) → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (by taut k2 ws))
				(k4 #"(∃ z bytes_seq z k) → linux_amd64_error i ∧ (y = mz ∧ (l = linux_amd64_readEvent v k i s ∧ (s = bytes_empty ∧ (q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) ∧ (h = ym_deps d f ∧ (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k))))))) → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (!! eex z k3))
				(zs #"pNat k → ∃ z bytes_seq z k" (!! yi_zeros_set z))
				(k5 #"l = linux_amd64_readEvent v k i s → linux_amd64_error i → y = mz → s = bytes_empty → q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (by taut k4 zs))
				(k6 #"linux_amd64_error i → y = mz → s = bytes_empty → q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (ax_mp ym_pair_set (!! yi_val0 l k5)))
				(k7 #"y = mz → s = bytes_empty → q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (ax_mp (!! yi_error_some i) (!! eex i k6)))
				(k8 #"s = bytes_empty → q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (ax_mp yi_set0 (!! yi_val0 y k7)))
				(k9 #"q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (ax_mp yi_set0 (!! yi_val0 s k8)))
				(ka #"h = ym_deps d f → (((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k)) ∧ pNat k → ∃ u ym_read_step M g d c e t n x (linux_amd64_read f a b) j u" (ax_mp yi_three_set (!! yi_val0 q k9)))
				(ax_mp ym_deps_set_is_set (!! yi_val0 h ka))))
		(theorem F yi_get_at ((P L I F class) (g x a b f j m h v p k set) (bound i z e set))
			#"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k) → ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h)) → yi_body P L I F g (yb_let x (linux_amd64_read f a b) j) m h"
			(proof
				(s1 #"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ pNat k → ∃ u ym_read_step m g d c e9 t n x (linux_amd64_read f a b) j u" (!! yi_get_some u))
				(s2 #"ym_read_step m g d c e9 t n x (linux_amd64_read f a b) j u → yi_lets P L m g d c e9 t n x (linux_amd64_read f a b) j u" (by taut (yi_lets P L m g d c e9 t n x (linux_amd64_read f a b) j u)))
				(s3 #"(∃ u ym_read_step m g d c e9 t n x (linux_amd64_read f a b) j u) → ∃ u yi_lets P L m g d c e9 t n x (linux_amd64_read f a b) j u" (!! eximi u s2))
				(some #"((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k)) ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h)) → ∃ u yi_lets P L m g d c e9 t n x (linux_amd64_read f a b) j u" (by taut s1 s3))
				(st #"(((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ pNat p) ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e9 t n v2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → ym_read_step m g d c e9 t n x (linux_amd64_read f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e9) ∧ yi_body P L I F g2 k2 m2 h2" (!! yi_get_step i z e))
				(on #"yi_lets P L m g d c e9 t n x (linux_amd64_read f a b) j u → ym_read_step m g d c e9 t n x (linux_amd64_read f a b) j u" (yi_get_only Lid))
				(next #"((((((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p) ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k)) ∧ (pNat p ∧ pNat k)) ∧ ∀ i ∀ z ∀ e (bytes_seq z k ∧ yi_got k z i e → yi_body P L I F (yb_set g x (pr (yb_bv u40) i)) j (seq_write m p z k) (pr (linux_amd64_readEvent v k i e) h))) ∧ (((ym_inv s ∧ yi_env g) ∧ yi_memory m) ∧ s = ym_state g d c e9 t n v2)) ∧ ((o = pair n (pair m h) ∧ r = pair n2 (pair m2 h2)) ∧ reaches (yq_acts t2) o r) → yi_lets P L m g d c e9 t n x (linux_amd64_read f a b) j u ∧ u = ym_state g2 d2 c2 e2 t2 n2 k2 → ((yi_env g2 ∧ yi_memory m2) ∧ e2 = e9) ∧ yi_body P L I F g2 k2 m2 h2" (by taut st on))
				(exp (!! yi_let_op u g2 d2 c2 e2 t2 n2 k2 m2 h2 o r d c e9 t n s v3 b9 a9 v2 f9 ym_pair_set some next))))
		(define F (classed F 'yi_read 'yi_get_at '((x . X) (j . J) (a . A) (b . B) (f . D)) '((v . V) (p . R) (k . K)) '(P L I F (bound i set) (bound z set) (bound e set))
			"(((yb_at G D (yb_bv u40) V ∧ yb_at G A (yb_bv u40) R) ∧ yb_at G B (yb_bv u40) K) ∧ (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K)) ∧ (pNat R ∧ pNat K) → ∀ i ∀ z ∀ e (bytes_seq z K ∧ yi_got K z i e → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J (seq_write M R z K) (pr (linux_amd64_readEvent V K i e) H)) → yi_body P L I F G (yb_let X (linux_amd64_read D A B) J) M H"))
		))
