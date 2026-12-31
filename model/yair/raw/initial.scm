(define-library (model yair raw initial)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw padded) F) model/yair/raw/padded:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/initial"))
		(import-unit F model/yair/raw/padded:F)
		# Only word addresses have to be numbers
		(def F local yc_typed ((L X class) (dummy a k set)) wff
			#"∃ a (L = ym_octet a ∧ (pNat X ∧ paLT X word_mod8)) ∨ ∃ a ∃ k (L = ym_word a k ∧ ((pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X)) ∨ L = ym_space ∨ L = ym_io")
		(theorem F yc_typed_case ((L X class) (bound a k set) (H wff)
				(o #"L = ym_octet a ∧ (pNat X ∧ paLT X word_mod8) → H")
				(w #"L = ym_word a k ∧ ((pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X) → H")
				(s #"L = ym_space → H") (i #"L = ym_io → H")) #"yc_typed L X → H"
			'(eori (eori (eori (!! eex a o) (!! eex a (!! eex k w))) s) i))
		(theorem F yc_typed_octet ((a set) (X class)) #"pNat X ∧ paLT X word_mod8 → yc_typed (ym_octet a) X"
			(proof
				(h #"pNat X ∧ paLT X word_mod8 → ym_octet a = ym_octet a ∧ (pNat X ∧ paLT X word_mod8)" (iand (La1i mEqId) Lid))
				(e #"pNat X ∧ paLT X word_mod8 → ∃ j (ym_octet a = ym_octet j ∧ (pNat X ∧ paLT X word_mod8))" (by exi h a))
				(r #"pNat X ∧ paLT X word_mod8 → ∃ j (ym_octet a = ym_octet j ∧ (pNat X ∧ paLT X word_mod8)) ∨ ∃ j ∃ n (ym_octet a = ym_word j n ∧ ((pNat j ∧ pNat n) ∧ yb_bits (pMul u8 n) X))" (orld e))
				(orld (orld r))))
		(theorem F yc_typed_octet_at ((A X class)) #"is_set A → pNat X ∧ paLT X word_mod8 → yc_typed (ym_octet A) X"
			(proof
				(h #"pNat X ∧ paLT X word_mod8 → yc_typed (ym_octet a) X" yc_typed_octet)
				(c #"a = A → (yc_typed (ym_octet a) X ↔ yc_typed (ym_octet A) X)" (by congr))
				(f #"a = A → pNat X ∧ paLT X word_mod8 → yc_typed (ym_octet A) X" (by taut c h))
				(!! eex a f)))
		(theorem F yc_typed_word_at ((a k set) (X class)) #"(pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X → yc_typed (ym_word a k) X"
			(proof
				(h #"(pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X → ym_word a k = ym_word a k ∧ ((pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X)" (iand (La1i mEqId) Lid))
				(e #"(pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X → ∃ j ∃ n (ym_word a k = ym_word j n ∧ ((pNat j ∧ pNat n) ∧ yb_bits (pMul u8 n) X))" (by exi h a k))
				(orld (orld (orrd e)))))
		(theorem F yc_typed_word ((A K X class)) #"pNat A ∧ pNat K → yb_bits (pMul u8 K) X → yc_typed (ym_word A K) X"
			(proof
				(h #"(pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X → yc_typed (ym_word a k) X" yc_typed_word_at)
				(c #"a = A ∧ k = K → (((pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X → yc_typed (ym_word a k) X) ↔ ((pNat A ∧ pNat K) ∧ yb_bits (pMul u8 K) X → yc_typed (ym_word A K) X))" (by congr))
				(f #"((pNat A ∧ pNat K) ∧ yb_bits (pMul u8 K) X ∧ (finiteNat a ∧ a = A)) ∧ (finiteNat k ∧ k = K) → yc_typed (ym_word A K) X" (by taut c h))
				(exp (!! opsUseNat a anll (!! opsUseNat k anllr f)))))
		(theorem F yc_typed_space ((X class)) #"yc_typed ym_space X"
			(with-dummies (a k) '(ax_mp mEqId (orld orr))))
		(theorem F yc_typed_io ((X class)) #"yc_typed ym_io X"
			(with-dummies (a k) '(ax_mp mEqId orr)))
		(theorem F yc_typed_set ((L X class)) #"yc_typed L X → is_set L"
			(proof
				(o #"L = ym_octet a → (is_set L ↔ is_set (ym_octet a))" (by congr))
				(w #"L = ym_word a k → (is_set L ↔ is_set (ym_word a k))" (by congr))
				(s #"L = ym_space → (is_set L ↔ is_set ym_space)" (by congr))
				(i #"L = ym_io → (is_set L ↔ is_set ym_io)" (by congr))
				(!! yc_typed_case a k (Lsyl (mpbird o (La1i ym_octet_set)) anl) (Lsyl (mpbird w (La1i ym_word_set)) anl)
					(mpbird s (La1i ym_space_set)) (mpbird i (La1i ym_io_set)))))
		(theorem F yc_apart ((A B class) (R H wff) (n #"¬ A = B")) #"A = B ∧ R → H" (proof (by taut n)))
		(theorem F yc_other ((A B class) (R H wff) (n #"¬ B = A")) #"A = B ∧ R → H"
			(proof (s #"A = B → B = A" Teqcom) (by taut n s)))
		(theorem F yc_octet_typed ((a set) (X class)) #"yc_typed (ym_octet a) X → pNat X ∧ paLT X word_mod8"
			(proof
				(s #"¬ ym_octet a = ym_space" yq_octet_no_space)
				(i #"¬ ym_octet a = ym_io" yq_octet_no_io)
				(!! yc_typed_case p k anr (yc_apart yq_octet_no_word) (by taut s) (by taut i))))
		(theorem F yc_word_typed ((a k set) (X class)) #"yc_typed (ym_word a k) X → (pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X"
			(proof
				(s #"¬ ym_word a k = ym_space" yq_word_no_space)
				(i #"¬ ym_word a k = ym_io" yq_word_no_io)
				(j #"ym_word a k = ym_word p n → a = p ∧ k = n" yq_word_inj)
				(c #"a = p ∧ k = n → ((pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X ↔ (pNat p ∧ pNat n) ∧ yb_bits (pMul u8 n) X)" (by congr))
				(w #"ym_word a k = ym_word p n ∧ ((pNat p ∧ pNat n) ∧ yb_bits (pMul u8 n) X) → (pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X" (by taut c j))
				(!! yc_typed_case p n (yc_other yq_octet_no_word) w (by taut s) (by taut i))))
		# Choose one init value for each read location
		(def F local yc_initial ((M L X class) (dummy a k set)) wff
			#"∃ a (L = ym_octet a ∧ yc_byte M a X) ∨ ∃ a ∃ k (L = ym_word a k ∧ yc_word M a k X) ∨ (L = ym_space ∧ X = ym_domain M) ∨ (L = ym_io ∧ X = mz)")
		(theorem F yc_initial_case ((M L X class) (bound a k set) (H wff)
				(o #"L = ym_octet a ∧ yc_byte M a X → H") (w #"L = ym_word a k ∧ yc_word M a k X → H")
				(s #"L = ym_space ∧ X = ym_domain M → H") (i #"L = ym_io ∧ X = mz → H")) #"yc_initial M L X → H"
			'(eori (eori (eori (!! eex a o) (!! eex a (!! eex k w))) s) i))
		(theorem F yc_initial_octet ((M X class) (a set)) #"yc_byte M a X → yc_initial M (ym_octet a) X"
			(proof
				(h #"yc_byte M a X → ym_octet a = ym_octet a ∧ yc_byte M a X" (iand (La1i mEqId) Lid))
				(e #"yc_byte M a X → ∃ j (ym_octet a = ym_octet j ∧ yc_byte M j X)" (by exi h a))
				(r #"yc_byte M a X → ∃ j (ym_octet a = ym_octet j ∧ yc_byte M j X) ∨ ∃ j ∃ n (ym_octet a = ym_word j n ∧ yc_word M j n X)" (orld e))
				(orld (orld r))))
		(theorem F yc_initial_word ((M X class) (a k set)) #"yc_word M a k X → yc_initial M (ym_word a k) X"
			(proof
				(h #"yc_word M a k X → ym_word a k = ym_word a k ∧ yc_word M a k X" (iand (La1i mEqId) Lid))
				(e #"yc_word M a k X → ∃ j ∃ n (ym_word a k = ym_word j n ∧ yc_word M j n X)" (by exi h a k))
				(orld (orld (orrd e)))))
		(theorem F yc_initial_space ((M class)) #"yc_initial M ym_space (ym_domain M)"
			(with-dummies (a k) '(ax_mp (iani mEqId mEqId) (orld orr))))
		(theorem F yc_initial_io ((M class)) #"yc_initial M ym_io mz"
			(with-dummies (a k) '(ax_mp (iani mEqId mEqId) orr)))
		(theorem F yc_octet_initial ((M X class) (a set)) #"yc_initial M (ym_octet a) X → yc_byte M a X"
			(proof
				(j #"ym_octet a = ym_octet p → a = p" yq_octet_inj)
				(c #"a = p → (yc_byte M a X ↔ yc_byte M p X)" (by congr))
				(o #"ym_octet a = ym_octet p ∧ yc_byte M p X → yc_byte M a X" (by taut c j))
				(!! yc_initial_case p k o (yc_apart yq_octet_no_word) (yc_apart yq_octet_no_space) (yc_apart yq_octet_no_io))))
		(theorem F yc_word_initial ((M X class) (a k set)) #"yc_initial M (ym_word a k) X → yc_word M a k X"
			(proof
				(j #"ym_word a k = ym_word p n → a = p ∧ k = n" yq_word_inj)
				(c #"a = p ∧ k = n → (yc_word M a k X ↔ yc_word M p n X)" (by congr))
				(w #"ym_word a k = ym_word p n ∧ yc_word M p n X → yc_word M a k X" (by taut c j))
				(!! yc_initial_case p n (yc_other yq_octet_no_word) w (yc_apart yq_word_no_space) (yc_apart yq_word_no_io))))
		(theorem F yc_space_initial ((M X class)) #"yc_initial M ym_space X → X = ym_domain M"
			'(!! yc_initial_case a k (yc_other yq_octet_no_space) (yc_other yq_word_no_space) anr (yc_apart yq_space_no_io)))
		(theorem F yc_io_initial ((M X class)) #"yc_initial M ym_io X → X = mz"
			'(!! yc_initial_case a k (yc_other yq_octet_no_io) (yc_other yq_word_no_io) (yc_other yq_space_no_io) anr))
		(theorem F yc_initial_typed ((M L X class)) #"yc_initial M L X → yc_typed L X"
			(proof
				(o #"L = ym_octet a ∧ yc_byte M a X → L = ym_octet a ∧ (pNat X ∧ paLT X word_mod8)" (iand anl anrl))
				(w #"L = ym_word a k ∧ yc_word M a k X → L = ym_word a k ∧ ((pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X)" (iand anl (iand anrl (Lsyl anrl anr))))
				(ax_mp tru (orimd (orimd (orimd (La1i (!! eximi a o)) (La1i (!! eximi a (!! eximi k w)))) (La1i anl)) (La1i anl)))))
		(theorem F yc_initial_first ((P T M L class) (v set)) #"ym_wf P T M → yc_initial M L v → yq_first M L v"
			(proof
				(o #"L = ym_octet a ∧ yc_byte M a v → L = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))" (iand anl (Lsyl yc_byte_first anr)))
				(w #"ym_wf P T M → yc_word M a k v → yq_agrees M a k v" yc_word_agrees)
				(b #"yc_word M a k v → yb_bits (pMul u8 k) v" anrl)
				(f #"ym_wf P T M → L = ym_word a k ∧ yc_word M a k v → L = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ yq_agrees M a k v" (by taut b w))
				(orim1d (orim1d (orimd (La1i (!! eximi a o)) (!! eximd a (!! eximd k f)))))))
		(theorem F yc_initial_one ((M L X Y class)) #"yc_initial M L X → yc_initial M L Y → X = Y"
			(proof
				(co #"L = ym_octet a → (yc_initial M L Y ↔ yc_initial M (ym_octet a) Y)" (by congr))
				(cw #"L = ym_word a k → (yc_initial M L Y ↔ yc_initial M (ym_word a k) Y)" (by congr))
				(cs #"L = ym_space → (yc_initial M L Y ↔ yc_initial M ym_space Y)" (by congr))
				(ci #"L = ym_io → (yc_initial M L Y ↔ yc_initial M ym_io Y)" (by congr))
				(bo #"yc_initial M (ym_octet a) Y → yc_byte M a Y" yc_octet_initial)
				(bw #"yc_initial M (ym_word a k) Y → yc_word M a k Y" yc_word_initial)
				(bs #"yc_initial M ym_space Y → Y = ym_domain M" yc_space_initial)
				(bi #"yc_initial M ym_io Y → Y = mz" yc_io_initial)
				(uo #"yc_byte M a X → yc_byte M a Y → X = Y" yc_byte_one)
				(uw #"yc_word M a k X → yc_word M a k Y → X = Y" yc_word_one)
				(us #"X = ym_domain M → Y = ym_domain M → X = Y" Teqtr4)
				(ui #"X = mz → Y = mz → X = Y" Teqtr4)
				(!! yc_initial_case a k (by taut co bo uo) (by taut cw bw uw) (by taut cs bs us) (by taut ci bi ui))))
		# A typed read supplies the width bound for packing a word
		(def F local yc_has_initial ((M L class) (dummy x set)) wff #"∃ x yc_initial M L x")
		(theorem F yc_initial_some ((P T M L Y class) (bound x set))
			#"ym_wf P T M → yc_typed L Y → ∃ x yc_initial M L x"
			(proof
				(o #"ym_wf P T M → yc_has_initial M (ym_octet a)" (Lsyl (!! eximi x yc_initial_octet) (!! yc_byte_some x)))
				(w #"ym_wf P T M → pNat a ∧ pNat k → yb_bits (pMul u8 k) Y → ∃ x yc_word M a k x" (!! yc_word_some x))
				(b #"∃ x yc_word M a k x → yc_has_initial M (ym_word a k)" (!! eximi x yc_initial_word))
				(cs #"x = ym_domain M → (yc_initial M ym_space x ↔ yc_initial M ym_space (ym_domain M))" (by congr))
				(ci #"x = mz → (yc_initial M ym_io x ↔ yc_initial M ym_io mz)" (by congr))
				(s #"ym_wf P T M → yc_has_initial M ym_space" (Lsyl (!! eximi x (mpbird cs (La1i yc_initial_space))) yc_domain_set))
				(i #"yc_has_initial M ym_io" (ax_mp ym_no_set (!! eximi x (mpbird ci (La1i yc_initial_io)))))
				(doct #"L = ym_octet a → (yc_has_initial M L ↔ yc_has_initial M (ym_octet a))" (by congr))
				(dw #"L = ym_word a k → (yc_has_initial M L ↔ yc_has_initial M (ym_word a k))" (by congr))
				(ds #"L = ym_space → (yc_has_initial M L ↔ yc_has_initial M ym_space)" (by congr))
				(di #"L = ym_io → (yc_has_initial M L ↔ yc_has_initial M ym_io)" (by congr))
				(h #"yc_typed L Y → ym_wf P T M → yc_has_initial M L" (!! yc_typed_case a k (by taut o doct) (by taut w b dw) (by taut s ds) (by taut i di)))
				(Lcom12 h)))
		(theorem F yc_initial_set ((P T M L X class)) #"ym_wf P T M → yc_initial M L X → is_set X"
			(proof
				(t #"yc_initial M L X → yc_typed L X" yc_initial_typed)
				(e #"ym_wf P T M → yc_typed L X → ∃ x yc_initial M L x" (!! yc_initial_some x))
				(u #"yc_initial M L X → ∃ x yc_initial M L x → is_set X" (!! eximd x (Lcom12 yc_initial_one)))
				(by taut t e u)))
	))
