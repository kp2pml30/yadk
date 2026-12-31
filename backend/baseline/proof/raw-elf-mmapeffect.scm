(define-library (backend baseline proof raw-elf-mmapeffect)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rweffect) F) backend/baseline/proof/raw-elf-rweffect:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-mmapeffect"))
		(import-unit F backend/baseline/proof/raw-elf-rweffect:F)

		# Every address in the domain has a byte, even without a functional memory premise
		(theorem F rbe_domainSome ((M class) (i set) (bound b set)) #"i ∈ ym_domain M → ∃ b bytes_at M i b"
			(proof
				(d #"i ∈ ym_domain M ↔ value_defined M i" (by member))
				(a #"value_defined M i → (pair i v ∈ M ↔ value M i = v)" value_at)
				(p #"bytes_at M i v ↔ pair i v ∈ M" xEdge)
				(s #"v = value M i → value M i = v" Teqcom)
				(f #"value_defined M i ∧ v = value M i → bytes_at M i v" (by taut a p s))
				(g #"value_defined M i ∧ v = value M i → ∃ b bytes_at M i b" (by exi f v))
				(Lsyl (!! opsUse v value_is_set g) (bi1i d))))
		(theorem F rbe_domainBound ((s u v set)) #"ym_union_in u s ∧ ym_union_in v u → ym_domain s ⊆ v"
			(proof
				(m #"i ∈ ym_domain s → ∃ z bytes_at s i z" (!! rbe_domainSome z))
				(b #"bytes_at s i z ↔ pr i z ∈ s" xEdge)
				(b1 #"bytes_at s i z → pair i z ∈ s" (bi1i b))
				(q0 #"p = pair i z → (p ∈ s ↔ pair i z ∈ s)" (by congr))
				(pm #"p ∈ s ↔ p ∈_set s" (bitr set_mem mMember))
				(o #"q ∈_class pair i z ↔ upair i i q ∨ upair i z q" pair_at)
				(oe #"p = pair i z → (q ∈_class p ↔ q ∈_class pair i z)" bCEval)
				(om #"q ∈_class p ↔ q ∈_set p" mMember)
				(ur #"upair i z q → i ∈_set q" upLeft)
				(u1 #"ym_union_in u s → q ∈_set p ∧ p ∈_set s → q ∈_set u" ym_union_at)
				(u2 #"ym_union_in v u → i ∈_set q ∧ q ∈_set u → i ∈_set v" ym_union_at)
				(k1 #"upair i z q → p = pair i z → ym_union_in u s ∧ ym_union_in v u → pair i z ∈ s → i ∈_set v" (by taut q0 pm o oe om ur u1 u2))
				(k2 #"p = pair i z → ym_union_in u s ∧ ym_union_in v u → pair i z ∈ s → i ∈_set v" (ax_mp pairExists (!! eex q k1)))
				(k3 #"ym_union_in u s ∧ ym_union_in v u → pair i z ∈ s → i ∈_set v" (!! pair_name p k2))
				(vm #"i ∈ v ↔ i ∈_set v" (bitr set_mem mMember))
				(l #"ym_union_in u s ∧ ym_union_in v u → (bytes_at s i z → i ∈ v)" (by taut b1 k3 vm))
				(l2 #"ym_union_in u s ∧ ym_union_in v u → (∃ z (bytes_at s i z) → i ∈ v)" (!! opsElim z l))
				(k4 #"ym_union_in u s ∧ ym_union_in v u → (i ∈ ym_domain s → i ∈ v)" (by taut m l2))
				(!! iald i k4)))
		(theorem F rbe_domainSet ((m set)) #"is_set (ym_domain m)" '(!! ym_bound_set u v rbe_domainBound))
		(theorem F rbe_windowSet ((R K class)) #"pNat R → is_set (ym_window R K)"
			(proof
				(n #"zOmega o → (i ∈ o ↔ finiteNat i)" (bitrd (La1i (bitr set_mem mMember)) (!! omegaFinite i)))
				(f #"pNat R ∧ word_below K j ∧ pAdd R j = i → finiteNat i" (bytes_catFin (sylc pAddNat anll (word_belowNat anlr)) anr))
				(g #"zOmega o ∧ pNat R → word_below K j ∧ pAdd R j = i → i ∈ o" (by taut f n))
				(h #"zOmega o ∧ pNat R → seq_win R K i → i ∈ o" (!! opsElim j g))
				(w #"i ∈ ym_window R K ↔ seq_win R K i" (by member))
				(k #"zOmega o ∧ pNat R → i ∈ ym_window R K → i ∈ o" (by taut h w))
				(l #"zOmega o ∧ pNat R → ym_window R K ⊆ o" (!! iald i k))
				(t #"zOmega o → pNat R → is_set (ym_window R K)" (exp (Lsyl (ax_mp set_is_set sub_is_set) l)))
				(ax_mp (!! omegaExists o) (!! eex o t))))
		(theorem F rbe_fresh ((M R K Y class) (bound i b set))
			#"∀ i ∀ b (bytes_at M i b → ¬ seq_win R K i) ∧ Y = ym_domain M → inter_class Y (ym_window R K) = empty_class"
			(proof
				(all #"∀ i ∀ b (bytes_at M i b → ¬ seq_win R K i) → ∀ i ∀ b (bytes_at M i b → ¬ seq_win R K i)" Lid)
				(at #"∀ i ∀ b (bytes_at M i b → ¬ seq_win R K i) → bytes_at M j v → ¬ seq_win R K j" (by inst all j v))
				(no #"∀ i ∀ b (bytes_at M i b → ¬ seq_win R K i) → ∃ v bytes_at M j v → ¬ seq_win R K j" (!! opsElim v at))
				(d #"j ∈ ym_domain M → ∃ v bytes_at M j v" (!! rbe_domainSome v))
				(e #"Y = ym_domain M → (j ∈ Y ↔ j ∈ ym_domain M)" (by congr))
				(w #"j ∈ ym_window R K ↔ seq_win R K j" (by member))
				(u #"j ∈ inter_class Y (ym_window R K) ↔ j ∈ Y ∧ j ∈ ym_window R K" in_inter)
				(n #"¬ j ∈ empty_class" in_empty)
				(k #"∀ i ∀ b (bytes_at M i b → ¬ seq_win R K i) ∧ Y = ym_domain M → (j ∈ inter_class Y (ym_window R K) ↔ j ∈ empty_class)" (by taut no d e w u n))
				(!! eq_of_mem j k)))
		(theorem F rbe_mmapPage ((R class)) #"linux_amd64_page R → ym_page R"
			'(!! eximi j (iand (Lsyl yi_fin anl) anr)))

		(def F rbe_mmapEffect ((g d c e t n x j a k r m m2 u class) (dummy y z w set)) wff
			#"(linux_amd64_error r ∧ m2 = m ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) ∨ ∃ y ∃ z ∃ w (((y = ym_domain m ∧ m2 = seq_write m r (seq_rep mz k) k) ∧ ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k))) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j)")
		(theorem F rbe_mmapError ((g d c e t n x j a k r m m2 u set))
			#"yb_at g a (yb_bv u40) k ∧ (linux_amd64_error r ∧ m2 = m ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) → ym_mmap_step g d c e t n x (linux_amd64_mmap a) j u"
			(proof (by builds (open ym_mmap_step))))
		(theorem F rbe_mmapSuccess ((g d c e t n x j a k r m m2 u y z w set))
			#"yb_at g a (yb_bv u40) k ∧ (((y = ym_domain m ∧ m2 = seq_write m r (seq_rep mz k) k) ∧ ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k))) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j) → ym_mmap_step g d c e t n x (linux_amd64_mmap a) j u"
			(proof (by builds (open ym_mmap_step))))
		(theorem F rbe_mmapIntro ((g d c e t n x j a k r m m2 u set))
			#"yb_at g a (yb_bv u40) k ∧ rbe_mmapEffect g d c e t n x j a k r m m2 u → ym_mmap_step g d c e t n x (linux_amd64_mmap a) j u"
			'(imp (eord (exp rbe_mmapError) (!! opsElim y (!! opsElim z (!! opsElim w (exp rbe_mmapSuccess)))))))
		(theorem F rbe_mmapSpace ((g d c e t n x j a k r m m2 u y z w set) (bound i b set))
			#"((((pNat k ∧ (((pNat r ∧ linux_amd64_page r) ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ (∀ i ∀ b (bytes_at m i b → ¬ seq_win r k i) ∧ m2 = seq_write m r (seq_rep mz k) k))) ∧ y = ym_domain m) ∧ z = union_class y (ym_window r k)) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j → (((y = ym_domain m ∧ m2 = seq_write m r (seq_rep mz k) k) ∧ ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k))) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j)"
			(proof
				(p #"linux_amd64_page r → ym_page r" rbe_mmapPage)
				(f #"∀ i ∀ b (bytes_at m i b → ¬ seq_win r k i) ∧ y = ym_domain m → inter_class y (ym_window r k) = empty_class" (!! rbe_fresh i b))
				(by taut p f)))
		(theorem F rbe_mmapFailed ((g d c e t n x j a k r m m2 u set))
			#"(linux_amd64_error r ∧ m2 = m ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) → rbe_mmapEffect g d c e t n x j a k r m m2 u"
			(proof (by builds (open rbe_mmapEffect))))
		(theorem F rbe_mmapDone ((g d c e t n x j a k r m m2 u y z w set))
			#"(((y = ym_domain m ∧ m2 = seq_write m r (seq_rep mz k) k) ∧ ((ym_page r ∧ ¬ paLT u800000000000 (pAdd r k)) ∧ inter_class y (ym_window r k) = empty_class ∧ z = union_class y (ym_window r k))) ∧ ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j) → rbe_mmapEffect g d c e t n x j a k r m m2 u"
			(proof (by builds (open rbe_mmapEffect))))
		(theorem F rbe_mmapData ((g d c e t n x j a k r m m2 set) (bound u set))
			#"pNat k ∧ linux_amd64_mmapRel m k r m2 → ∃ u rbe_mmapEffect g d c e t n x j a k r m m2 u"
			'(imp @ eorda
				(!! xPut u ym_pair_set (Lsyl rbe_mmapFailed (iand anlr anr)))
				(!! opsUse y (La1i rbe_domainSet)
					@ !! opsUse z (Lsyl ym_union_set (Lsyl rbe_windowSet (Lsyl anl (Lsyl anll anlr))))
					@ !! opsUse w (Lsyl (!! rbe_fill w) (Lsyl yi_zeros (Lsyl anl anll)))
					@ !! xPut u ym_pair_set @ Lsyl rbe_mmapDone @ !! rbe_mmapSpace i b)))
		(theorem F pub rbe_makeMmap ((g d c e t n x j a k r m m2 set) (bound u set))
			#"yb_at g a (yb_bv u40) k ∧ (pNat k ∧ linux_amd64_mmapRel m k r m2) → ∃ u ( ym_mmap_step g d c e t n x (linux_amd64_mmap a) j u ∧ rbe_mmapEffect g d c e t n x j a k r m m2 u)"
			'(Lmpd (Lsyl (!! rbe_mmapData u) anr) (!! eximd u (exp (iand (Lsyl rbe_mmapIntro (iand anll anr)) anr)))))
	))
