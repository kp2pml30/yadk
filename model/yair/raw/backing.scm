(define-library (model yair raw backing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw actions) F) model/yair/raw/actions:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/backing"))
		(import-unit F model/yair/raw/actions:F)
		# Every address that has an octet has just one
		(def F local yq_functional ((M class) (dummy i b set)) wff #"∀ i ∀ b (bytes_at M i b → value_defined M i)")
		(theorem F yq_pair_at ((M class) (i b set)) #"bytes_at M i b ↔ pair i b ∈ M"
			(proof (e #"bytes_at M i b ↔ pr i b ∈ M" xEdge) e))
		(theorem F yq_functional_at ((M class) (i b set)) #"yq_functional M → bytes_at M i b → value_defined M i"
			(proof (h #"yq_functional M → ∀ j ∀ v (bytes_at M j v → value_defined M j)" Lid) (by inst h i b)))
		(theorem F yq_wf_at ((P T M class) (i b set)) #"ym_wf P T M → bytes_at M i b → value_defined M i"
			(proof
				(m0 #"ym_wf P T M → ∀ q (q ∈ T → ∃ t ∃ y (q = pair t y ∧ ¬ t = tid_init ∧ value T t = y ∧ value_defined T t ∧ ∃ k0 pr y (pr mz k0) ∈ P)) ∧ ∀ q (q ∈ M → ∃ a ∃ v (q = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)) ∧ ∃ l yb_layout P l" Lid)
				(m #"ym_wf P T M → ∀ q (q ∈ M → ∃ a ∃ v (q = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a))" (by taut m0))
				(w #"ym_wf P T M → p ∈ M → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a)" (by inst m p))
				(e #"p = pair i b → p = pair a v → pair i b = pair a v" Teqtr3)
				(j #"pair i b = pair a v → i = a ∧ b = v" pair_inj_set)
				(c #"i = a → (value_defined M i ↔ value_defined M a)" (by congr))
				(f #"p = pair i b → (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a → value_defined M i)" (by taut e j c))
				(g #"p = pair i b → (∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined M a) → value_defined M i)" (!! opsElim a (!! opsElim v f)))
				(d #"p = pair i b → (p ∈ M ↔ pair i b ∈ M)" (by congr))
				(r #"bytes_at M i b ↔ pair i b ∈ M" yq_pair_at)
				(k #"p = pair i b → ym_wf P T M → bytes_at M i b → value_defined M i" (by taut w g d r))
				(!! pair_name p k)))
		(theorem F yq_wf_functional ((P T M class)) #"ym_wf P T M → yq_functional M"
			'(!! iald i (!! iald b yq_wf_at)))
		(theorem F yq_domain_at ((M class) (i set)) #"i ∈ ym_domain M ↔ value_defined M i"
			(proof (c #"a = i → (value_defined M a ↔ value_defined M i)" (by congr)) (!! in_abs a c)))
		(theorem F yq_defined_some ((M class) (i set) (bound b set)) #"value_defined M i → ∃ b bytes_at M i b"
			(proof
				(a #"value_defined M i → (pair i v ∈ M ↔ value M i = v)" value_at)
				(p #"bytes_at M i v ↔ pair i v ∈ M" yq_pair_at)
				(s #"v = value M i → value M i = v" Teqcom)
				(f #"value_defined M i ∧ v = value M i → bytes_at M i v" (by taut a p s))
				(g #"value_defined M i ∧ v = value M i → ∃ b bytes_at M i b" (by exi f v))
				(!! opsUse v value_is_set g)))
		(theorem F yq_defined_copy ((bound b set) (G wff) (M N class) (i j set) (h #"G → (bytes_at M i b ↔ bytes_at N j b)"))
			#"G → (value_defined M i ↔ value_defined N j)"
			(proof
				(p #"bytes_at M i b ↔ pair i b ∈ M" yq_pair_at)
				(q #"bytes_at N j b ↔ pair j b ∈ N" yq_pair_at)
				(k #"G → (pair i b ∈ M ↔ pair j b ∈ N)" (by taut h p q))
				(!! exeqd w (!! aleqd b (bieq1d k)))))
		(theorem F yq_defined_one ((bound b set) (G wff) (M class) (i x set) (h #"G → (bytes_at M i b ↔ b = x)")) #"G → value_defined M i"
			(proof
				(p #"bytes_at M i b ↔ pair i b ∈ M" yq_pair_at)
				(e #"b = x ↔ b =s x" mSetEq)
				(k #"G → (pair i b ∈ M ↔ b =s x)" (by taut h p e))
				(r #"G → ∀ b (pair i b ∈ M ↔ b =s x)" (!! iald b k))
				(g #"G → ∃ v ∀ b (pair i b ∈ M ↔ b =s v)" (by exi r x))
				g))
		(def F local yq_pairs ((M class) (dummy s i b set)) wff #"∀ s (s ∈ M → ∃ i ∃ b s = pair i b)")
		(theorem F yq_rel_pairs ((bound x y set) (P (wff x y))) #"yq_pairs (relationClass x y P)"
			(proof
				(q #"s ∈ relationClass x y P ↔ s ∈_class relationClass x y P" set_mem)
				(c #"s ∈_class relationClass x y P → ∃ x ∃ y zOp x y s" bytes_cleanRel)
				(e #"zOp x y s → s = pair x y" (bi1i pair_op))
				(f #"zOp x y s → ∃ i ∃ b s = pair i b" (by exi e x y))
				(g #"∃ x ∃ y zOp x y s → ∃ i ∃ b s = pair i b" (!! eex x (!! eex y f)))
				(r #"s ∈ relationClass x y P → ∃ i ∃ b s = pair i b" (by taut q c g))
				(!! ax_gen s r)))
		(theorem F yq_pairs_sub ((bound i b set) (G wff) (M N class) (p #"yq_pairs M") (h #"G → bytes_at M i b → pair i b ∈ N")) #"G → M ⊆ N"
			(proof
				(a #"yq_pairs M → ∀ t (t ∈ M → ∃ i ∃ b t = pair i b)" Lid)
				(m #"yq_pairs M → s ∈ M → ∃ i ∃ b s = pair i b" (by inst a s))
				(d #"s = pair i b → (s ∈ M ↔ pair i b ∈ M)" (by congr))
				(e #"s = pair i b → (s ∈ N ↔ pair i b ∈ N)" (by congr))
				(r #"bytes_at M i b ↔ pair i b ∈ M" yq_pair_at)
				(f #"s = pair i b → G → s ∈ M → s ∈ N" (by taut d e r h))
				(j #"∃ i ∃ b s = pair i b → G → s ∈ M → s ∈ N" (!! eex i (!! eex b f)))
				(k #"G → s ∈ M → s ∈ N" (by taut p m j))
				(!! iald s k)))
		# A change of the mapping keeps the octets that stay mapped
		(theorem F yq_remap_at ((M Z class) (i b set))
			#"bytes_at (yq_remap M Z) i b ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz))"
			(proof
				(c #"a = i ∧ v = b → (a ∈ Z ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ v = mz)) ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz)))" (by subst))
				(r #"pair i b ∈ yq_remap M Z ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz))" (!! ym_rel_class a v c))
				(bitr yq_pair_at r)))
		(theorem F yq_remap_keeps ((M Z class) (i b set)) #"i ∈ Z ∧ value_defined M i → (bytes_at (yq_remap M Z) i b ↔ bytes_at M i b)"
			(proof
				(a #"bytes_at (yq_remap M Z) i b ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz))" yq_remap_at)
				(by taut a)))
		(theorem F yq_remap_new ((M Z class) (i b set)) #"yq_functional M ∧ i ∈ Z ∧ ¬ value_defined M i → (bytes_at (yq_remap M Z) i b ↔ b = mz)"
			(proof
				(a #"bytes_at (yq_remap M Z) i b ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz))" yq_remap_at)
				(f #"yq_functional M → bytes_at M i b → value_defined M i" yq_functional_at)
				(by taut a f)))
		(theorem F yq_remap_defined ((M Z class) (i set)) #"yq_functional M → (value_defined (yq_remap M Z) i ↔ i ∈ Z)"
			(proof
				(a #"bytes_at (yq_remap M Z) i b ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz))" yq_remap_at)
				(f #"bytes_at (yq_remap M Z) i b → i ∈ Z" (by taut a))
				(g #"value_defined (yq_remap M Z) i → i ∈ Z" (Lsyl (!! eex b f) (!! yq_defined_some b)))
				(d #"i ∈ Z ∧ value_defined M i → (value_defined (yq_remap M Z) i ↔ value_defined M i)" (!! yq_defined_copy b yq_remap_keeps))
				(z #"v = mz → (b = v ↔ b = mz)" (by congr))
				(n #"yq_functional M ∧ i ∈ Z ∧ ¬ value_defined M i → (bytes_at (yq_remap M Z) i b ↔ b = mz)" yq_remap_new)
				(k #"v = mz ∧ (yq_functional M ∧ i ∈ Z ∧ ¬ value_defined M i) → (bytes_at (yq_remap M Z) i b ↔ b = v)" (by taut n z))
				(r #"yq_functional M ∧ i ∈ Z ∧ ¬ value_defined M i → value_defined (yq_remap M Z) i" (ax_mp ym_no_set (!! eex v (exp (!! yq_defined_one b k)))))
				(by taut g d r)))
		(theorem F yq_remap_domain ((M Z class)) #"yq_functional M → ym_domain (yq_remap M Z) = Z"
			'(!! eq_of_mem i (bitrd (La1i yq_domain_at) yq_remap_defined)))
		(theorem F yq_remap_functional ((M Z class)) #"yq_functional M → yq_functional (yq_remap M Z)"
			(proof
				(a #"bytes_at (yq_remap M Z) i b ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz))" yq_remap_at)
				(d #"yq_functional M → (value_defined (yq_remap M Z) i ↔ i ∈ Z)" yq_remap_defined)
				(f #"yq_functional M → bytes_at (yq_remap M Z) i b → value_defined (yq_remap M Z) i" (by taut a d))
				(!! iald i (!! iald b f))))
		(theorem F yq_zero_set ((Z class)) #"is_set Z → is_set (cross_class Z (single_class mz))"
			(proof
				(a #"i ∈ adjoin_class Z mz ↔ i ∈ Z ∨ i = mz" in_adjoin)
				(b0 #"b ∈ adjoin_class Z mz ↔ b ∈ Z ∨ b = mz" in_adjoin)
				(c #"b ∈ single_class mz ↔ b = mz" in_single)
				(f #"is_set Z ∧ (i ∈ Z ∧ b ∈ single_class mz) → i ∈ adjoin_class Z mz ∧ b ∈ adjoin_class Z mz" (by taut a b0 c))
				(r #"is_set Z → relation_on (adjoin_class Z mz) (cross_class Z (single_class mz))" (!! relation_on_relation i b f))
				(s #"is_set Z → is_set (adjoin_class Z mz)" ym_adjoin_set)
				(k #"is_set (adjoin_class Z mz) → relation_on (adjoin_class Z mz) (cross_class Z (single_class mz)) → is_set (cross_class Z (single_class mz))" relation_on_is_set)
				(by taut s r k)))
		(theorem F yq_union_set ((M N class)) #"is_set M → is_set N → is_set (union_class M N)"
			(proof
				(s #"is_set N → is_set (union_class m N)" ym_union_set)
				(c #"m = M → (is_set (union_class m N) ↔ is_set (union_class M N))" (by congr))
				(k #"m = M → is_set N → is_set (union_class M N)" (by taut s c))
				(!! eex m k)))
		(theorem F yq_remap_set ((M Z class)) #"is_set M → is_set Z → is_set (yq_remap M Z)"
			(proof
				(a #"bytes_at (yq_remap M Z) i b ↔ i ∈ Z ∧ (bytes_at M i b ∨ (¬ value_defined M i ∧ b = mz))" yq_remap_at)
				(p #"bytes_at M i b ↔ related M i b" yq_pair_at)
				(c #"b ∈ single_class mz ↔ b = mz" in_single)
				(z #"related (cross_class Z (single_class mz)) i b ↔ i ∈ Z ∧ b ∈ single_class mz" related_cross)
				(u #"related (union_class M (cross_class Z (single_class mz))) i b ↔ related M i b ∨ related (cross_class Z (single_class mz)) i b" related_union)
				(f #"T. → bytes_at (yq_remap M Z) i b → related (union_class M (cross_class Z (single_class mz))) i b" (by taut a p c z u))
				(g #"T. → bytes_at (yq_remap M Z) i b → pair i b ∈ union_class M (cross_class Z (single_class mz))" f)
				(r #"yq_pairs (relationClass x y (x ∈ Z ∧ (bytes_at M x y ∨ (¬ value_defined M x ∧ y = mz))))" (!! yq_rel_pairs x y))
				(k #"yq_remap M Z ⊆ union_class M (cross_class Z (single_class mz))" (ax_mp tru (!! yq_pairs_sub i b r g)))
				(s #"is_set Z → is_set (cross_class Z (single_class mz))" yq_zero_set)
				(t #"is_set M → is_set (cross_class Z (single_class mz)) → is_set (union_class M (cross_class Z (single_class mz)))" yq_union_set)
				(v #"is_set (union_class M (cross_class Z (single_class mz))) → yq_remap M Z ⊆ union_class M (cross_class Z (single_class mz)) → is_set (yq_remap M Z)" sub_is_set)
				(by taut s t k v)))
		# A write to a mapped window leaves the domain unchanged
		(theorem F yq_window_at ((A K class) (i set)) #"i ∈ ym_window A K ↔ seq_win A K i"
			(proof (c #"j = i → (seq_win A K j ↔ seq_win A K i)" (by subst)) (!! in_abs j c)))
		(theorem F yq_write_out ((M A W K class) (i b set)) #"¬ i ∈ ym_window A K → (bytes_at (seq_write M A W K) i b ↔ bytes_at M i b)"
			(proof
				(w #"i ∈ ym_window A K ↔ seq_win A K i" yq_window_at)
				(s #"¬ seq_win A K i → (bytes_at (seq_write M A W K) i b ↔ bytes_at M i b)" seq_writeOut)
				(by taut w s)))
		(theorem F yq_write_functional ((bound i set) (G wff) (M A W K class) (h #"G → seq_win A K i → value_defined (seq_write M A W K) i"))
			#"G → yq_functional M → yq_functional (seq_write M A W K)"
			(proof
				(s #"¬ seq_win A K i → (bytes_at (seq_write M A W K) i b ↔ bytes_at M i b)" seq_writeOut)
				(d #"¬ seq_win A K i → (value_defined (seq_write M A W K) i ↔ value_defined M i)" (!! yq_defined_copy v seq_writeOut))
				(m #"yq_functional M → bytes_at M i b → value_defined M i" yq_functional_at)
				(k #"G ∧ yq_functional M → bytes_at (seq_write M A W K) i b → value_defined (seq_write M A W K) i" (by taut s d m h))
				(exp (!! iald i (!! iald b k)))))
		(theorem F yq_write_domain ((bound i set) (G wff) (M A W K class) (h #"G → seq_win A K i → value_defined (seq_write M A W K) i")
				(m #"G → seq_win A K i → value_defined M i")) #"G → ym_domain (seq_write M A W K) = ym_domain M"
			(proof
				(d #"¬ seq_win A K i → (value_defined (seq_write M A W K) i ↔ value_defined M i)" (!! yq_defined_copy b seq_writeOut))
				(a #"i ∈ ym_domain (seq_write M A W K) ↔ value_defined (seq_write M A W K) i" yq_domain_at)
				(b0 #"i ∈ ym_domain M ↔ value_defined M i" yq_domain_at)
				(k #"G → (i ∈ ym_domain (seq_write M A W K) ↔ i ∈ ym_domain M)" (by taut h m d a b0))
				(!! eq_of_mem i k)))
		# An octet address need not be a number
		(theorem F yq_add_zero ((A class)) #"is_set A → pAdd A mz = A"
			'(!! eex x (!! opsUseZero z (!! opsUsePlus z c (Lsyl finiteZero anr) (!! opsAddBase x z c anll anlr anr)))))
		(theorem F yq_add_set ((A I class)) #"is_set A → pNat I → is_set (pAdd A I)"
			(proof
				(k #"(x = A ∧ (finiteNat i ∧ i = I)) ∧ zPlus x i c → c = pAdd A I" (!! opsAddPick x i c anll (anwl anrr) (anwl anrl) anr))
				(r #"(x = A ∧ (finiteNat i ∧ i = I)) ∧ zPlus x i c → is_set (pAdd A I)" (Lsyl (!! iex c) k))
				(s #"x = A ∧ (finiteNat i ∧ i = I) → is_set (pAdd A I)" (!! opsUsePlus i c anrl r))
				(!! eex x (!! opsElim i (exp s)))))
		(theorem F yq_add_octet ((a j set)) #"word_below u1 j → pAdd a j = a"
			'(mEqTrd (Lsyl Taddeq2 ym_below_one) (La1i (ax_mp set_is_set yq_add_zero))))
		(theorem F yq_win_octet ((a i set)) #"seq_win a u1 i → i = a"
			'(!! eex j (mEqTrd (opsSym anr) (Lsyl yq_add_octet anl))))
		(theorem F yq_octet_in ((M class) (a x i b set)) #"i = a → (bytes_at (seq_write M a (bytes_one x) u1) i b ↔ b = x)"
			(proof
				(lt #"paLT mz u1" (by lia))
				(z #"j = mz → word_below u1 j" (lit_belowRep (La1i pZeroNat) (La1i lt) Lid))
				(p #"word_below u1 j → pAdd a j = a" yq_add_octet)
				(e #"pAdd a j = a → i = a → pAdd a j = i" (exp (mEqTrd anl (opsSym anr))))
				(o #"bytes_at (bytes_one x) j b ↔ j = mz ∧ b = x" bytes_oneAt)
				(q #"bytes_at (seq_write M a (bytes_one x) u1) i b ↔ ∃ v (word_below u1 v ∧ pAdd a v = i ∧ bytes_at (bytes_one x) v b) ∨ (¬ seq_win a u1 i ∧ bytes_at M i b)" (!! seq_writeAt v))
				(w #"j = mz ∧ i = a → word_below u1 j ∧ pAdd a j = i" (by taut z p e))
				(w1 #"j = mz ∧ i = a → seq_win a u1 i" (by exi w j))
				(l1 #"∃ v (word_below u1 v ∧ pAdd a v = i ∧ bytes_at (bytes_one x) v b) → b = x" (!! eex v (Lsyl (Lsyl anr (bi1i bytes_oneAt)) anr)))
				(r #"j = mz ∧ i = a ∧ b = x → word_below u1 j ∧ pAdd a j = i ∧ bytes_at (bytes_one x) j b" (by taut w o))
				(r1 #"j = mz ∧ i = a ∧ b = x → ∃ v (word_below u1 v ∧ pAdd a v = i ∧ bytes_at (bytes_one x) v b)" (by exi r j))
				(k #"j = mz → i = a → (bytes_at (seq_write M a (bytes_one x) u1) i b ↔ b = x)" (by taut q w1 l1 r1))
				(ax_mp ym_no_set (!! eex j k))))
		(theorem F yq_octet_out ((M class) (a x i b set)) #"¬ i = a → (bytes_at (seq_write M a (bytes_one x) u1) i b ↔ bytes_at M i b)"
			'(Lsyl seq_writeOut (ax_mp yq_win_octet con3)))
		(theorem F yq_octet_defined ((M class) (a x i set)) #"seq_win a u1 i → value_defined (seq_write M a (bytes_one x) u1) i"
			'(Lsyl (!! yq_defined_one b yq_octet_in) yq_win_octet))
		(theorem F yq_octet_functional ((M class) (a x set)) #"yq_functional M → yq_functional (seq_write M a (bytes_one x) u1)"
			'(ax_mp tru (!! yq_write_functional i (La1i yq_octet_defined))))
		(theorem F yq_octet_domain ((M class) (a x set)) #"value_defined M a → ym_domain (seq_write M a (bytes_one x) u1) = ym_domain M"
			(proof
				(w #"seq_win a u1 i → i = a" yq_win_octet)
				(c #"i = a → (value_defined M i ↔ value_defined M a)" (by congr))
				(m #"value_defined M a → seq_win a u1 i → value_defined M i" (by taut w c))
				(!! yq_write_domain i (La1i yq_octet_defined) m)))
		(theorem F yq_write_pairs ((M A W K class)) #"yq_pairs (seq_write M A W K)"
			(proof
				(r #"yq_pairs (relationClass i b (∃ j (word_below K j ∧ pAdd A j = i ∧ bytes_at W j b) ∨ (¬ seq_win A K i ∧ bytes_at M i b)))" (!! yq_rel_pairs i b))
				r))
		(theorem F yq_octet_set ((M class) (a x set)) #"is_set M → is_set (seq_write M a (bytes_one x) u1)"
			(proof
				(l #"i = a → (bytes_at (seq_write M a (bytes_one x) u1) i b ↔ b = x)" yq_octet_in)
				(r #"¬ i = a → (bytes_at (seq_write M a (bytes_one x) u1) i b ↔ bytes_at M i b)" yq_octet_out)
				(e #"bytes_at M i b ↔ pair i b ∈ M" yq_pair_at)
				(p #"i = a → b = x → pair i b = pair a x" pair_eq)
				(m #"q ∈ adjoin_class M (pair a x) ↔ q ∈ M ∨ q = pair a x" in_adjoin)
				(c #"q = pair i b → ((q ∈ adjoin_class M (pair a x) ↔ q ∈ M ∨ q = pair a x) ↔ (pair i b ∈ adjoin_class M (pair a x) ↔ pair i b ∈ M ∨ pair i b = pair a x))" (by congr))
				(f #"q = pair i b → T. → bytes_at (seq_write M a (bytes_one x) u1) i b → pair i b ∈ adjoin_class M (pair a x)" (by taut l r e p m c))
				(s #"seq_write M a (bytes_one x) u1 ⊆ adjoin_class M (pair a x)" (ax_mp tru (!! yq_pairs_sub i b yq_write_pairs (!! pair_name q f))))
				(t #"is_set M → is_set (adjoin_class M (pair a x))" ym_adjoin_set)
				(u #"is_set (adjoin_class M (pair a x)) → seq_write M a (bytes_one x) u1 ⊆ adjoin_class M (pair a x) → is_set (seq_write M a (bytes_one x) u1)" sub_is_set)
				(by taut s t u)))
		# The address of an atomic access is a number
		(theorem F yq_access_base ((A K L O class)) #"ym_access A K L O → pNat A"
			(proof
				(h #"ym_access A K L O → (ym_size K ∧ ym_size L) ∧ (¬ O = ord_na → L = K) ∧ ∃ n (finiteNat n ∧ A = pMul L n) ∧ ¬ paLT word_mod64 (pAdd A K)" Lid)
				(s #"ym_size L → pNat L" ym_size_nat)
				(f #"finiteNat n → pNat n" indNatCv)
				(p #"pNat L → pNat n → pNat (pMul L n)" pMulNat)
				(c #"A = pMul L n → (pNat A ↔ pNat (pMul L n))" (by congr))
				(k #"pNat L → finiteNat n ∧ A = pMul L n → pNat A" (by taut f p c))
				(g #"pNat L → ∃ n (finiteNat n ∧ A = pMul L n) → pNat A" (!! opsElim n k))
				(by taut h s g)))
		(theorem F yq_bits_nat ((N X class)) #"yb_bits N X → pNat X" 'anrl)
		(theorem F yq_mapped_at ((M A K class) (i set)) #"ym_mapped M A K → word_below K i → value_defined M (pAdd A i)"
			(proof (h #"ym_mapped M A K → ∀ j (word_below K j → value_defined M (pAdd A j))" Lid) (by inst h i)))
		(theorem F yq_mapped_window ((M A K class) (i set)) #"ym_mapped M A K → seq_win A K i → value_defined M i"
			(proof
				(m #"ym_mapped M A K → word_below K j → value_defined M (pAdd A j)" yq_mapped_at)
				(c #"pAdd A j = i → (value_defined M (pAdd A j) ↔ value_defined M i)" (by congr))
				(k #"ym_mapped M A K → word_below K j ∧ pAdd A j = i → value_defined M i" (by taut m c))
				(!! opsElim j k)))
		(theorem F yq_seq_defined ((W K V class) (i set)) #"seq_of W K V → word_below K i → value_defined W i"
			(proof
				(t #"seq_of W K V → word_below K i → ∃ x bytes_at W i x" (!! seq_total x))
				(u #"seq_of W K V → bytes_at W i b → bytes_at W i x → b =s x" seq_unique)
				(e #"b = x ↔ b =s x" mSetEq)
				(c #"b = x → (bytes_at W i b ↔ bytes_at W i x)" (by subst))
				(k #"seq_of W K V ∧ bytes_at W i x → (bytes_at W i b ↔ b = x)" (by taut u e c))
				(s #"seq_of W K V → ∃ x bytes_at W i x → value_defined W i" (!! opsElim x (exp (!! yq_defined_one b k))))
				(by taut s t)))
		(theorem F yq_seq_write_defined ((M A W K class) (i set)) #"pNat A ∧ bytes_seq W K → seq_win A K i → value_defined (seq_write M A W K) i"
			(proof
				(t #"bytes_seq W K ↔ seq_of W K seq_octets" seq_bytes)
				(u #"seq_of W K seq_octets → word_below K j → value_defined W j" yq_seq_defined)
				(w #"pNat A → word_below K j → pAdd A j = i → (bytes_at (seq_write M A W K) i b ↔ bytes_at W j b)" seq_writeIn)
				(c #"(pNat A ∧ bytes_seq W K) ∧ (word_below K j ∧ pAdd A j = i) → (bytes_at (seq_write M A W K) i b ↔ bytes_at W j b)" (by taut w))
				(d #"(pNat A ∧ bytes_seq W K) ∧ (word_below K j ∧ pAdd A j = i) → (value_defined (seq_write M A W K) i ↔ value_defined W j)" (!! yq_defined_copy b c))
				(k #"pNat A ∧ bytes_seq W K → word_below K j ∧ pAdd A j = i → value_defined (seq_write M A W K) i" (by taut t u d))
				(!! opsElim j k)))
		# The little-endian sequence works at all four widths
		(theorem F yq_word_seq ((K X class)) #"pNat K ∧ pNat X → bytes_seq (mem_raw_le K X) K"
			'(!! opsUseNat y anr (Lsyl xLeSeq (iand (iand anll anrl) anrr))))
		(theorem F yq_word_at ((K class) (x j b set)) #"bytes_at (mem_raw_le K x) j b ↔ word_below K j ∧ word_octet x j b"
			(proof
				(h #"x = x → (iterEdge j b (mem_raw_le K x) ↔ word_below K j ∧ word_octet x j b)" xLeAt)
				(ax_mp mEqId h)))
		(theorem F yq_word_in ((M A K class) (x i j b set))
			#"pNat A → word_below K j → pAdd A j = i → (bytes_at (seq_write M A (mem_raw_le K x) K) i b ↔ word_octet x j b)"
			(proof
				(s #"pNat A → word_below K j → pAdd A j = i → (bytes_at (seq_write M A (mem_raw_le K x) K) i b ↔ bytes_at (mem_raw_le K x) j b)" seq_writeIn)
				(w #"bytes_at (mem_raw_le K x) j b ↔ word_below K j ∧ word_octet x j b" yq_word_at)
				(by taut s w)))
		(theorem F yq_word_functional ((M A K X class)) #"pNat A ∧ pNat K ∧ pNat X → yq_functional M → yq_functional (seq_write M A (mem_raw_le K X) K)"
			(proof
				(s #"pNat K ∧ pNat X → bytes_seq (mem_raw_le K X) K" yq_word_seq)
				(r #"pNat A ∧ bytes_seq (mem_raw_le K X) K → yq_functional M → yq_functional (seq_write M A (mem_raw_le K X) K)" (!! yq_write_functional i yq_seq_write_defined))
				(by taut s r)))
		(theorem F yq_word_domain ((M A K X class)) #"pNat A ∧ pNat K ∧ pNat X → ym_mapped M A K → ym_domain (seq_write M A (mem_raw_le K X) K) = ym_domain M"
			(proof
				(s #"pNat K ∧ pNat X → bytes_seq (mem_raw_le K X) K" yq_word_seq)
				(w #"pNat A ∧ bytes_seq (mem_raw_le K X) K → seq_win A K i → value_defined (seq_write M A (mem_raw_le K X) K) i" yq_seq_write_defined)
				(h #"pNat A ∧ pNat K ∧ pNat X ∧ ym_mapped M A K → seq_win A K i → value_defined (seq_write M A (mem_raw_le K X) K) i" (by taut s w))
				(exp (!! yq_write_domain i h (Lsyl yq_mapped_window anr)))))
		# A new pair consists of two numbers
		(theorem F yq_cross_set ((o set)) #"is_set (cross_class o o)"
			(proof
				(h #"T. ∧ (i ∈ o ∧ b ∈ o) → i ∈ o ∧ b ∈ o" anr)
				(r #"T. → relation_on o (cross_class o o)" (!! relation_on_relation i b h))
				(ax_mp (ax_mp tru r) (ax_mp set_is_set relation_on_is_set))))
		(theorem F yq_number ((o i set)) #"zOmega o → (i ∈ o ↔ finiteNat i)"
			(proof
				(c #"zOmega o → (j ∈ o ↔ finiteNat j)" (bitrd (La1i (bitr set_mem mMember)) (!! omegaFinite j)))
				(d #"zOmega o → ∀ j (j ∈ o ↔ finiteNat j)" (!! iald j c))
				(by inst d i)))
		(theorem F yq_write_bound ((M A W K class) (o i b set))
			#"pNat A ∧ bytes_seq W K ∧ zOmega o → bytes_at (seq_write M A W K) i b → pair i b ∈ union_class M (cross_class o o)"
			(proof
				(w #"bytes_at (seq_write M A W K) i b ↔ ∃ j (word_below K j ∧ pAdd A j = i ∧ bytes_at W j b) ∨ (¬ seq_win A K i ∧ bytes_at M i b)" (!! seq_writeAt j))
				(f #"pNat A ∧ word_below K j ∧ pAdd A j = i → finiteNat i" (bytes_catFin (sylc pAddNat anll (word_belowNat anlr)) anr))
				(t #"seq_of W K seq_octets → bytes_at W j b → word_below K j ∧ b ∈_class seq_octets" seq_bound)
				(y #"bytes_seq W K ↔ seq_of W K seq_octets" seq_bytes)
				(d #"b ∈_class seq_octets → finiteNat b" (Lsyl anl (bi1i seq_octetsAt)))
				(a #"zOmega o → (i ∈ o ↔ finiteNat i)" yq_number)
				(c #"zOmega o → (b ∈ o ↔ finiteNat b)" yq_number)
				(x #"related (cross_class o o) i b ↔ i ∈ o ∧ b ∈ o" related_cross)
				(k #"pNat A ∧ bytes_seq W K ∧ zOmega o → word_below K j ∧ pAdd A j = i ∧ bytes_at W j b → related (cross_class o o) i b" (by taut f t y d a c x))
				(g #"pNat A ∧ bytes_seq W K ∧ zOmega o → ∃ j (word_below K j ∧ pAdd A j = i ∧ bytes_at W j b) → related (cross_class o o) i b" (!! opsElim j k))
				(p #"bytes_at M i b ↔ related M i b" yq_pair_at)
				(u #"related (union_class M (cross_class o o)) i b ↔ related M i b ∨ related (cross_class o o) i b" related_union)
				(r #"pNat A ∧ bytes_seq W K ∧ zOmega o → bytes_at (seq_write M A W K) i b → related (union_class M (cross_class o o)) i b" (by taut w g p u))
				r))
		(theorem F yq_word_set ((M A K X class)) #"is_set M → pNat A ∧ pNat K ∧ pNat X → is_set (seq_write M A (mem_raw_le K X) K)"
			(proof
				(s #"pNat K ∧ pNat X → bytes_seq (mem_raw_le K X) K" yq_word_seq)
				(k #"pNat A ∧ bytes_seq (mem_raw_le K X) K ∧ zOmega o → seq_write M A (mem_raw_le K X) K ⊆ union_class M (cross_class o o)" (!! yq_pairs_sub i b yq_write_pairs yq_write_bound))
				(c #"is_set (cross_class o o)" yq_cross_set)
				(u #"is_set M → is_set (cross_class o o) → is_set (union_class M (cross_class o o))" yq_union_set)
				(v #"is_set (union_class M (cross_class o o)) → seq_write M A (mem_raw_le K X) K ⊆ union_class M (cross_class o o) → is_set (seq_write M A (mem_raw_le K X) K)" sub_is_set)
				(f #"zOmega o → is_set M → pNat A ∧ pNat K ∧ pNat X → is_set (seq_write M A (mem_raw_le K X) K)" (by taut s k c u v))
				(ax_mp (!! omegaExists o) (!! eex o f))))
		# A word agrees with every octet in its mapped window
		(def F local yq_agrees ((M A K class) (x set) (dummy i b set)) wff
			#"∀ i ∀ b (word_below K i ∧ pair (pAdd A i) b ∈ M → word_octet x i b)")
		(theorem F yq_agrees_at ((M A K class) (x i b set)) #"yq_agrees M A K x → word_below K i ∧ pair (pAdd A i) b ∈ M → word_octet x i b"
			(proof
				(h #"yq_agrees M A K x → ∀ j ∀ v (word_below K j ∧ pair (pAdd A j) v ∈ M → word_octet x j v)" Lid)
				(by inst h i b)))
		(theorem F yq_word_one ((x i b c set)) #"word_octet x i b ∧ word_octet x i c → b = c"
			(proof
				(h #"word_octet x j b ∧ word_octet x j c → b = c" (Lsyl (bi2i mSetEq) (!! xOctetOne j)))
				(k #"T. → ∀ j (word_octet x j b ∧ word_octet x j c → b = c)" (La1i (!! ax_gen j h)))
				(r #"T. → word_octet x i b ∧ word_octet x i c → b = c" (by inst k i))
				(ax_mp tru r)))
		(theorem F yq_agrees_byte ((M A K class) (x i b j set))
			#"ym_mapped M A K ∧ yq_agrees M A K x → word_below K i ∧ j = pAdd A i → (bytes_at M j b ↔ word_octet x i b)"
			(proof
				(m #"ym_mapped M A K → word_below K i → value_defined M (pAdd A i)" yq_mapped_at)
				(d #"j = pAdd A i → (value_defined M j ↔ value_defined M (pAdd A i))" (by congr))
				(v #"value_defined M j → ∃ c bytes_at M j c" (!! yq_defined_some c))
				(a #"yq_agrees M A K x → word_below K i ∧ pair (pAdd A i) b ∈ M → word_octet x i b" yq_agrees_at)
				(p #"bytes_at M j b ↔ pair j b ∈ M" yq_pair_at)
				(e #"j = pAdd A i → (pair j b ∈ M ↔ pair (pAdd A i) b ∈ M)" (by congr))
				(a1 #"yq_agrees M A K x → word_below K i ∧ pair (pAdd A i) c ∈ M → word_octet x i c" yq_agrees_at)
				(p1 #"bytes_at M j c ↔ pair j c ∈ M" yq_pair_at)
				(e1 #"j = pAdd A i → (pair j c ∈ M ↔ pair (pAdd A i) c ∈ M)" (by congr))
				(u #"word_octet x i b ∧ word_octet x i c → b = c" yq_word_one)
				(t #"b = c → (bytes_at M j b ↔ bytes_at M j c)" (by subst))
				(k #"bytes_at M j c → yq_agrees M A K x → word_below K i ∧ j = pAdd A i → word_octet x i b → bytes_at M j b" (by taut a1 p1 e1 u t))
				(g #"∃ c bytes_at M j c → yq_agrees M A K x → word_below K i ∧ j = pAdd A i → word_octet x i b → bytes_at M j b" (!! eex c k))
				(by taut m d v a p e g)))
		(theorem F yq_agrees_slice ((M A K class) (x i b set))
			#"is_set A ∧ ym_mapped M A K ∧ yq_agrees M A K x → (bytes_at (bytes_slice M A K) i b ↔ bytes_at (mem_raw_le K x) i b)"
			(proof
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(s #"is_set A → pNat i → is_set (pAdd A i)" yq_add_set)
				(w #"bytes_at (mem_raw_le K x) i b ↔ word_below K i ∧ word_octet x i b" yq_word_at)
				(o #"bytes_at (bytes_slice M A K) i b ↔ word_below K i ∧ ∃ j (pAdd A i = j ∧ bytes_at M j b)" (!! bytes_sliceAt j))
				(r #"pAdd A i = j → (bytes_at (bytes_slice M A K) i b ↔ word_below K i ∧ bytes_at M j b)" (!! bytes_sliceIndex j))
				(e #"j = pAdd A i → pAdd A i = j" Teqcom)
				(a #"ym_mapped M A K ∧ yq_agrees M A K x → word_below K i ∧ j = pAdd A i → (bytes_at M j b ↔ word_octet x i b)" yq_agrees_byte)
				(k #"j = pAdd A i → ym_mapped M A K ∧ yq_agrees M A K x → (bytes_at (bytes_slice M A K) i b ↔ bytes_at (mem_raw_le K x) i b)" (by taut r e a w))
				(g #"is_set (pAdd A i) → ym_mapped M A K ∧ yq_agrees M A K x → (bytes_at (bytes_slice M A K) i b ↔ bytes_at (mem_raw_le K x) i b)" (!! eex j k))
				(by taut n s w o g)))
		(theorem F yq_word_slice ((M A K class) (x set)) #"is_set A ∧ ym_mapped M A K ∧ yq_agrees M A K x → bytes_slice M A K = mem_raw_le K x"
			'(!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (bitrd (La1i (bicom (!! bytes_sliceAt j))) (bitrd yq_agrees_slice (La1i (!! xLeRaw y)))))))))
	))
