(define-library (model yair raw detpath)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw detact) F) model/yair/raw/detact:)
		(prefix (only (model yair raw simulate) F) model/yair/raw/simulate:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/detpath"))
		(import-unit F model/yair/raw/detact:F)
		(import-unit F model/yair/raw/simulate:F)
		# Each action increases the index of the cut by one
		(def F local yd_index ((X class) (dummy u i p set)) class #"{u | ∃ i ∃ p (X = pair i p ∧ u ∈_class i)}")
		(theorem F yd_index_pair ((i p set)) #"yd_index (pair i p) = i"
			(proof
				(b #"u ∈_class yd_index (pair i p) ↔ ∃ j ∃ q (pair i p = pair j q ∧ u ∈_class j)" (!! mBeta z (!! exeqd j (!! exeqd q (aneq2d mem_at)))))
				(e #"pair i p = pair j q → i = j" ym_pair_left)
				(c #"i = j → (u ∈_class i ↔ u ∈_class j)" bCEval)
				(f #"pair i p = pair j q ∧ u ∈_class j → u ∈_class i" (by taut e c))
				(g #"∃ j ∃ q (pair i p = pair j q ∧ u ∈_class j) → u ∈_class i" (!! eex j (!! eex q f)))
				(d #"pair i p = pair i p" mEqId)
				(s #"u ∈_class i → pair i p = pair i p ∧ u ∈_class i" (by taut d))
				(t #"u ∈_class i → ∃ j ∃ q (pair i p = pair j q ∧ u ∈_class j)" (by exi s i p))
				(h #"u ∈_class yd_index (pair i p) ↔ u ∈_class i" (by taut b g t))
				(!! ax_gen u h)))
		(theorem F yd_index_of ((X I M H class)) #"is_set I → X = pair I (pair M H) → yd_index X = I"
			(proof
				(a #"yd_index (pair i p) = i" yd_index_pair)
				(c #"i = I ∧ p = pair M H → (yd_index (pair i p) = i ↔ yd_index (pair I (pair M H)) = I)" (by congr))
				(b #"X = pair I (pair M H) → (yd_index X = I ↔ yd_index (pair I (pair M H)) = I)" (by congr))
				(f #"p = pair M H → i = I → X = pair I (pair M H) → yd_index X = I" (by taut a b c))
				(!! eex i (ax_mp ym_pair_set (!! eex p f)))))
		(theorem F yd_edge_elim ((W class) (x y set) (bound i a m h n j set) (Q wff)
				(f #"(x = pair i (pair m h) ∧ y = pair (ms i) (pair n j)) ∧ (bytes_at W i a ∧ yq_act a m h n j) → Q"))
			#"related (yq_acts W) x y → Q"
			(proof
				(b #"related (yq_acts W) x y ↔ ∃ i ∃ a ∃ m ∃ h ∃ n ∃ j ((x = pair i (pair m h) ∧ y = pair (ms i) (pair n j)) ∧ (bytes_at W i a ∧ yq_act a m h n j))" (!! q_acts_is u v i a m h n j))
				(Lsyl (!! eex i (!! eex a (!! eex m (!! eex h (!! eex n (!! eex j f)))))) (bi1i b))))
		(theorem F yd_index_step ((W N class) (x y set))
			#"seq_of W N seq_univ → related (yq_acts W) x y → pNat (yd_index x) ∧ yd_index y = ms (yd_index x)"
			(proof
				(b #"seq_of W N seq_univ → bytes_at W i a → word_below N i ∧ a ∈_class seq_univ" seq_bound)
				(c #"word_below N i → pNat i" (word_belowNat Lid))
				(n #"pNat i → pNat (ms i)" pSuccNat)
				(s #"pNat (ms i) → is_set (ms i)" (!! eximi u anr))
				(f #"x = pair i (pair m h) → yd_index x = i" (ax_mp set_is_set yd_index_of))
				(g #"is_set (ms i) → y = pair (ms i) (pair p j) → yd_index y = ms i" yd_index_of)
				(e #"yd_index x = i → (pNat (yd_index x) ∧ yd_index y = ms (yd_index x) ↔ pNat i ∧ yd_index y = ms i)" (by congr))
				(t #"(x = pair i (pair m h) ∧ y = pair (ms i) (pair p j)) ∧ (bytes_at W i a ∧ yq_act a m h p j) → seq_of W N seq_univ → pNat (yd_index x) ∧ yd_index y = ms (yd_index x)" (by taut b c n s f g e))
				(Lcom12 (!! yd_edge_elim i a m h p j t))))
		# Two edges from the same cut use the same action
		(theorem F yd_same_source ((x i m h b u r set))
			#"x = pair i (pair m h) → x = pair b (pair u r) → i = b ∧ m = u ∧ h = r"
			(proof
				(e #"x = pair i (pair m h) → x = pair b (pair u r) → pair i (pair m h) = pair b (pair u r)" Teqtr3)
				(p #"pair i (pair m h) = pair b (pair u r) → i = b ∧ pair m h = pair u r" (ym_pair_sets ym_pair_set ym_pair_set))
				(q #"pair m h = pair u r → m = u ∧ h = r" pair_inj_set)
				(by taut e p q)))
		(theorem F yd_edge_unique ((W N class) (x y z set))
			#"seq_of W N seq_univ → related (yq_acts W) x y → related (yq_acts W) x z → y = z"
			(proof
				(e #"x = pair i (pair m h) → x = pair b (pair u r) → i = b ∧ m = u ∧ h = r" yd_same_source)
				(c #"i = b → (bytes_at W i d ↔ bytes_at W b d)" (by subst))
				(s #"seq_of W N seq_univ → bytes_at W i a → bytes_at W i d → a =s d" seq_unique)
				(t #"a = d ↔ a =s d" mSetEq)
				(g #"a = d ∧ m = u ∧ h = r → (yq_act a m h v k ↔ yq_act d u r v k)" (by congr))
				(a1 #"yq_act a m h n j → yq_act a m h v k → n = v ∧ j = k" yd_act_unique)
				(f #"i = b ∧ n = v ∧ j = k → (y = pair (ms i) (pair n j) ↔ y = pair (ms b) (pair v k))" (by congr))
				(l #"y = pair (ms b) (pair v k) → z = pair (ms b) (pair v k) → y = z" Teqtr4)
				(p #"(x = pair b (pair u r) ∧ z = pair (ms b) (pair v k)) ∧ (bytes_at W b d ∧ yq_act d u r v k) → (x = pair i (pair m h) ∧ y = pair (ms i) (pair n j)) ∧ (bytes_at W i a ∧ yq_act a m h n j) → seq_of W N seq_univ → y = z" (by taut e c s t g a1 f l))
				(q #"(x = pair i (pair m h) ∧ y = pair (ms i) (pair n j)) ∧ (bytes_at W i a ∧ yq_act a m h n j) → related (yq_acts W) x z → seq_of W N seq_univ → y = z" (Lcom12 (!! yd_edge_elim b d u r v k p)))
				(o #"related (yq_acts W) x y → related (yq_acts W) x z → seq_of W N seq_univ → y = z" (!! yd_edge_elim i a m h n j q))
				(by taut o)))
		# A nonempty path ends with an edge and strictly advances the index
		(def F local yd_forward ((W class) (q z set) (dummy u set)) wff
			#"reaches (yq_acts W) q z ∧ (z = q ∨ (paLT (yd_index q) (yd_index z) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u z)))")
		(theorem F yd_advances ((W N class) (q x y set))
			#"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_forward W q x ∧ related (yq_acts W) x y → paLT (yd_index q) (yd_index y)"
			(proof
				(p #"yd_forward W q x → x = q ∨ (paLT (yd_index q) (yd_index x) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u x))" anr)
				(b #"yd_forward W q x → x = q ∨ paLT (yd_index q) (yd_index x)" (by taut p))
				(e #"seq_of W N seq_univ → related (yq_acts W) x y → pNat (yd_index x) ∧ yd_index y = ms (yd_index x)" yd_index_step)
				(l #"pNat (yd_index x) → paLT (yd_index x) (ms (yd_index x))" ordLtSuccSelf)
				(c #"yd_index y = ms (yd_index x) → (paLT (yd_index x) (yd_index y) ↔ paLT (yd_index x) (ms (yd_index x)))" (by congr))
				(d #"x = q → (paLT (yd_index x) (yd_index y) ↔ paLT (yd_index q) (yd_index y))" (by congr))
				(t #"pNat (yd_index q) → paLT (yd_index q) (yd_index x) → paLT (yd_index x) (yd_index y) → paLT (yd_index q) (yd_index y)" ordTrans)
				(by taut b e l c d t)))
		(theorem F yd_forward_step ((W N class) (q x y set))
			#"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_forward W q x ∧ related (yq_acts W) x y → yd_forward W q y"
			(proof
				(d #"yd_forward W q x → reaches (yq_acts W) q x ∧ (x = q ∨ (paLT (yd_index q) (yd_index x) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u x)))" Lid)
				(r #"yd_forward W q x → reaches (yq_acts W) q x" (Lsyl anl d))
				(a #"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_forward W q x ∧ related (yq_acts W) x y → paLT (yd_index q) (yd_index y)" yd_advances)
				(s #"reaches (yq_acts W) q x ∧ related (yq_acts W) x y → reaches (yq_acts W) q y" reaches_step)
				(h #"reaches (yq_acts W) q x ∧ related (yq_acts W) x y → reaches (yq_acts W) q x ∧ related (yq_acts W) x y" Lid)
				(p #"reaches (yq_acts W) q x ∧ related (yq_acts W) x y → ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u y)" (by exi h x))
				(f #"reaches (yq_acts W) q y ∧ (y = q ∨ (paLT (yd_index q) (yd_index y) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u y))) → yd_forward W q y" Lid)
				(by taut r a s p f)))
		(theorem F yd_last ((W N class) (q z set) (bound u set))
			#"seq_of W N seq_univ ∧ pNat (yd_index q) → reaches (yq_acts W) q z → z = q ∨ (paLT (yd_index q) (yd_index z) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u z))"
			(proof
				(b #"reaches (yq_acts W) q q" reaches_refl)
				(e #"q = q" mEqId)
				(d #"reaches (yq_acts W) q q ∧ (q = q ∨ (paLT (yd_index q) (yd_index q) ∧ ∃ w (reaches (yq_acts W) q w ∧ related (yq_acts W) w q))) → yd_forward W q q" Lid)
				(a #"yd_forward W q q" (by taut b e d))
				(mq #"q ∈ {v | yd_forward W q v} ↔ yd_forward W q q" (!! in_abs v (by subst)))
				(mx #"x ∈ {v | yd_forward W q v} ↔ yd_forward W q x" (!! in_abs v (by subst)))
				(my #"y ∈ {v | yd_forward W q v} ↔ yd_forward W q y" (!! in_abs v (by subst)))
				(mz1 #"z ∈ {v | yd_forward W q v} ↔ yd_forward W q z" (!! in_abs v (by subst)))
				(s #"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_forward W q x ∧ related (yq_acts W) x y → yd_forward W q y" yd_forward_step)
				(f #"seq_of W N seq_univ ∧ pNat (yd_index q) → x ∈ {v | yd_forward W q v} ∧ related (yq_acts W) x y → y ∈ {v | yd_forward W q v}" (by taut mx my s))
				(g #"seq_of W N seq_univ ∧ pNat (yd_index q) → ∀ x ∀ y (x ∈ {v | yd_forward W q v} ∧ related (yq_acts W) x y → y ∈ {v | yd_forward W q v})" (!! iald x (!! iald y f)))
				(i #"q ∈ {v | yd_forward W q v} → ∀ x ∀ y (x ∈ {v | yd_forward W q v} ∧ related (yq_acts W) x y → y ∈ {v | yd_forward W q v}) → reaches (yq_acts W) q z → z ∈ {v | yd_forward W q v}" (!! reaches_induction x y))
				(l #"yd_forward W q z → z = q ∨ (paLT (yd_index q) (yd_index z) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u z))" anr)
				(by taut a mq mz1 g i l)))
		# Every path to the same index has the same endpoint
		(def F local yd_unique ((W class) (q x set) (dummy z set)) wff
			#"reaches (yq_acts W) q x ∧ ∀ z (reaches (yq_acts W) q z → yd_index x = yd_index z → x = z)")
		(theorem F yd_compare ((W class) (q x z set))
			#"yd_unique W q x → reaches (yq_acts W) q z → yd_index x = yd_index z → x = z"
			(proof
				(a #"yd_unique W q x → ∀ v (reaches (yq_acts W) q v → yd_index x = yd_index v → x = v)" anr)
				(by inst a z)))
		(theorem F yd_unique_start ((W N class) (q set))
			#"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_unique W q q"
			(proof
				(b #"reaches (yq_acts W) q q" reaches_refl)
				(l #"seq_of W N seq_univ ∧ pNat (yd_index q) → reaches (yq_acts W) q z → z = q ∨ (paLT (yd_index q) (yd_index z) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u z))" (!! yd_last u))
				(n #"pNat (yd_index q) → ¬ paLT (yd_index q) (yd_index q)" ordIrrefl)
				(e #"yd_index q = yd_index z → (paLT (yd_index q) (yd_index q) ↔ paLT (yd_index q) (yd_index z))" ordLtCongR)
				(s #"z = q → q = z" Teqcom)
				(f #"seq_of W N seq_univ ∧ pNat (yd_index q) → reaches (yq_acts W) q z → yd_index q = yd_index z → q = z" (by taut l n e s))
				(iand (La1i b) (!! iald z f))))
		(theorem F yd_compare_edge ((W N class) (q x y u z set))
			#"reaches (yq_acts W) q u ∧ related (yq_acts W) u z → seq_of W N seq_univ → yd_unique W q x ∧ related (yq_acts W) x y → yd_index y = yd_index z → y = z"
			(proof
				(a #"seq_of W N seq_univ → related (yq_acts W) x y → pNat (yd_index x) ∧ yd_index y = ms (yd_index x)" yd_index_step)
				(b #"seq_of W N seq_univ → related (yq_acts W) u z → pNat (yd_index u) ∧ yd_index z = ms (yd_index u)" yd_index_step)
				(c #"yd_index y = yd_index z → yd_index y = ms (yd_index x) → yd_index z = ms (yd_index x)" Teqtr3)
				(d #"yd_index z = ms (yd_index x) → yd_index z = ms (yd_index u) → ms (yd_index x) = ms (yd_index u)" Teqtr3)
				(n #"pNat (yd_index x) → pNat (yd_index u) → (ms (yd_index x) = ms (yd_index u) ↔ yd_index x = yd_index u)" pPeano2)
				(i #"yd_unique W q x → reaches (yq_acts W) q u → yd_index x = yd_index u → x = u" yd_compare)
				(e #"x = u → (related (yq_acts W) x z ↔ related (yq_acts W) u z)" (by congr))
				(j #"seq_of W N seq_univ → related (yq_acts W) x y → related (yq_acts W) x z → y = z" yd_edge_unique)
				(by taut a b c d n i e j)))
		(theorem F yd_unique_step ((W N class) (q x y set))
			#"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_unique W q x ∧ related (yq_acts W) x y → yd_unique W q y"
			(proof
				(t #"yd_unique W q x → reaches (yq_acts W) q x ∧ ∀ u (reaches (yq_acts W) q u → yd_index x = yd_index u → x = u)" Lid)
				(r #"yd_unique W q x → reaches (yq_acts W) q x" (Lsyl anl t))
				(s #"reaches (yq_acts W) q x ∧ related (yq_acts W) x y → reaches (yq_acts W) q y" reaches_step)
				(g #"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_unique W q q" yd_unique_start)
				(h #"yd_unique W q q → reaches (yq_acts W) q y → yd_index q = yd_index y → q = y" yd_compare)
				(l #"seq_of W N seq_univ ∧ pNat (yd_index q) → reaches (yq_acts W) q z → z = q ∨ (paLT (yd_index q) (yd_index z) ∧ ∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u z))" (!! yd_last u))
				(c #"z = q → (yd_index y = yd_index z ↔ yd_index y = yd_index q)" (by congr))
				(d #"yd_index y = yd_index q → yd_index q = yd_index y" Teqcom)
				(e #"q = y → z = q → y = z" (exp (mEqTrd (opsSym anl) (opsSym anr))))
				(p #"∃ u (reaches (yq_acts W) q u ∧ related (yq_acts W) u z) → seq_of W N seq_univ → yd_unique W q x ∧ related (yq_acts W) x y → yd_index y = yd_index z → y = z" (!! eex u yd_compare_edge))
				(j #"(seq_of W N seq_univ ∧ pNat (yd_index q)) ∧ (yd_unique W q x ∧ related (yq_acts W) x y) → reaches (yq_acts W) q z → yd_index y = yd_index z → y = z" (by taut r s g h l c d e p))
				(exp (iand (by taut r s) (!! iald z j)))))
		(theorem F yd_path_unique ((W N class) (q r z set))
			#"seq_of W N seq_univ ∧ pNat (yd_index q) → reaches (yq_acts W) q r → reaches (yq_acts W) q z → yd_index r = yd_index z → r = z"
			(proof
				(a #"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_unique W q q" yd_unique_start)
				(mq #"q ∈ {v | yd_unique W q v} ↔ yd_unique W q q" (!! in_abs v (by subst)))
				(mx #"x ∈ {v | yd_unique W q v} ↔ yd_unique W q x" (!! in_abs v (by subst)))
				(my #"y ∈ {v | yd_unique W q v} ↔ yd_unique W q y" (!! in_abs v (by subst)))
				(mr #"r ∈ {v | yd_unique W q v} ↔ yd_unique W q r" (!! in_abs v (by subst)))
				(s #"seq_of W N seq_univ ∧ pNat (yd_index q) → yd_unique W q x ∧ related (yq_acts W) x y → yd_unique W q y" yd_unique_step)
				(f #"seq_of W N seq_univ ∧ pNat (yd_index q) → x ∈ {v | yd_unique W q v} ∧ related (yq_acts W) x y → y ∈ {v | yd_unique W q v}" (by taut mx my s))
				(g #"seq_of W N seq_univ ∧ pNat (yd_index q) → ∀ x ∀ y (x ∈ {v | yd_unique W q v} ∧ related (yq_acts W) x y → y ∈ {v | yd_unique W q v})" (!! iald x (!! iald y f)))
				(i #"q ∈ {v | yd_unique W q v} → ∀ x ∀ y (x ∈ {v | yd_unique W q v} ∧ related (yq_acts W) x y → y ∈ {v | yd_unique W q v}) → reaches (yq_acts W) q r → r ∈ {v | yd_unique W q v}" (!! reaches_induction x y))
				(k #"yd_unique W q r → reaches (yq_acts W) q z → yd_index r = yd_index z → r = z" yd_compare)
				(by taut a mq mr g i k)))
		(theorem F yd_cut_unique ((W N M class) (q r z i m h v j set))
			#"seq_of W N seq_univ → q = pair mz (pair M mz) → r = pair i (pair m h) → z = pair i (pair v j) → reaches (yq_acts W) q r → reaches (yq_acts W) q z → m = v ∧ h = j"
			(proof
				(a #"q = pair mz (pair M mz) → yd_index q = mz" (ax_mp ym_no_set yd_index_of))
				(b #"yd_index q = mz → (pNat (yd_index q) ↔ pNat mz)" (by congr))
				(c #"pNat mz" pZeroNat)
				(e #"r = pair i (pair m h) → yd_index r = i" (ax_mp set_is_set yd_index_of))
				(f #"z = pair i (pair v j) → yd_index z = i" (ax_mp set_is_set yd_index_of))
				(t #"yd_index r = i → yd_index z = i → yd_index r = yd_index z" Teqtr4)
				(u #"seq_of W N seq_univ ∧ pNat (yd_index q) → reaches (yq_acts W) q r → reaches (yq_acts W) q z → yd_index r = yd_index z → r = z" yd_path_unique)
				(p #"r = z → z = pair i (pair v j) → r = pair i (pair v j)" Teqtr)
				(s #"r = pair i (pair m h) → r = pair i (pair v j) → i = i ∧ m = v ∧ h = j" yd_same_source)
				(by taut a b c e f t u p s)))
		(theorem F yd_target_reaches ((P L B M class) (s w n m h q z set) (hm #"is_set M"))
			#"yq_target s w n → q = pair mz (pair M mz) → z = pair n (pair m h) → yq_at P L B M s m h → reaches (yq_acts w) q z"
			(proof
				(r #"q = pair mz (pair M mz) → z = pair n (pair m h) → s = ym_state g d c e w n k → yq_at P L B M s m h → reaches (yq_acts w) q z" (yq_at_reaches hm))
				(f #"q = pair mz (pair M mz) → s = ym_state g d c e w n k → z = pair n (pair m h) → yq_at P L B M s m h → reaches (yq_acts w) q z" (by taut r))
				(Lcom12 (!! yq_target_elim g d c e k f))))
		(theorem F yd_at_unique ((P L B M class) (s w n m h v j set) (hm #"is_set M"))
			#"yq_target s w n → seq_of w n seq_univ → yq_at P L B M s m h → yq_at P L B M s v j → m = v ∧ h = j"
			(proof
				(a #"yq_target s w n → q = pair mz (pair M mz) → r = pair n (pair m h) → yq_at P L B M s m h → reaches (yq_acts w) q r" (yd_target_reaches hm))
				(b #"yq_target s w n → q = pair mz (pair M mz) → z = pair n (pair v j) → yq_at P L B M s v j → reaches (yq_acts w) q z" (yd_target_reaches hm))
				(c #"seq_of w n seq_univ → q = pair mz (pair M mz) → r = pair n (pair m h) → z = pair n (pair v j) → reaches (yq_acts w) q r → reaches (yq_acts w) q z → m = v ∧ h = j" yd_cut_unique)
				(d #"q = pair mz (pair M mz) → r = pair n (pair m h) → z = pair n (pair v j) → yq_target s w n → seq_of w n seq_univ → yq_at P L B M s m h → yq_at P L B M s v j → m = v ∧ h = j" (by taut a b c))
				(ax_mp ym_pair_set (!! eex z (ax_mp ym_pair_set (!! eex r (ax_mp ym_pair_set (!! eex q d))))))))
	))
