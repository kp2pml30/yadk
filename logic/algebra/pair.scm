(define-library (logic algebra pair)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat pairfun) F) logic/nat/pairfun:)
		(prefix (only (logic nat peano ops ops) F) logic/nat/peano/ops/ops:)
		(prefix (only (logic nat peano binders binders) F) logic/nat/peano/binders/binders:)
		(prefix (only (logic nat peano transport class) F) logic/nat/peano/transport/class:)
		(prefix (only (logic zf symbols) F) logic/zf/symbols:))
	(export F)
	(begin
		(define F (unit "logic/algebra/pair"))
		(import-unit F logic/nat/pairfun:F)
		(import-unit F logic/nat/peano/ops/ops:F)
		(import-unit F logic/nat/peano/binders/binders:F)
		(import-unit F logic/nat/peano/transport/class:F)
		(import-unit F logic/zf/symbols:F)
		(def F pair ((A B class) (dummy x y set)) class
			#"{x | ∀ y (y ∈_set x ↔ y = A) ∨ ∀ y (y ∈_set x ↔ (y = A ∨ y = B))}")
		(def F is_set ((A class) (dummy a set)) wff #"∃ a a = A")
		(theorem F flip ((a b c set)) #"a =s b → (c ∈_set a ↔ c ∈_set b)" '(ibid ax_9 (Lsyl ax_9 eqcom)))
		(theorem F single_at ((a x set) (bound y set)) #"upair a a x ↔ ∀ y (y ∈_set x ↔ y = a)"
			'(aleqi (bieq2 (bitr oridm (bicom mSetEq)))))
		(theorem F double_at ((a b x set) (bound y set)) #"upair a b x ↔ ∀ y (y ∈_set x ↔ (y = a ∨ y = b))"
			'(aleqi (bieq2 (oreqi (bicom mSetEq) (bicom mSetEq)))))
		(theorem F pair_mem ((bound y set) (A B class) (s set))
			#"s ∈_class pair A B ↔ ∀ y (y ∈_set s ↔ y = A) ∨ ∀ y (y ∈_set s ↔ (y = A ∨ y = B))"
			'(!! mBeta x (oreqd (!! aleqd y (bieq1d flip)) (!! aleqd y (bieq1d flip)))))
		(theorem F pair_at ((a b x set)) #"x ∈_class pair a b ↔ upair a a x ∨ upair a b x"
			'(bitr (!! pair_mem y) (oreqi (bicom (!! single_at y)) (bicom (!! double_at y)))))
		(theorem F upair_congr ((a b u w set)) #"u =s w → (upair a b u ↔ upair a b w)" '(!! aleqd z (bieq1d flip)))
		(theorem F upair_is ((a b s x set)) #"upair a b s → (x =s s ↔ upair a b x)"
			'(ibid (Lcom12 (bi2d upair_congr)) (Lcom12 upUnique)))
		(theorem F upair_pair ((a b s t p set) (bound x set))
			#"upair a a s ∧ upair a b t → (upair s t p ↔ ∀ x (x ∈_set p ↔ upair a a x ∨ upair a b x))"
			'(!! aleqd x (bieq2d (bitrd (oreq1d (Lsyl upair_is anl)) (oreq2d (Lsyl upair_is anr))))))
		(theorem F pair_op ((a b p set)) #"zOp a b p ↔ p = pair a b"
			'(bitr4
				(ibii (!! eex s (!! eex t (impbi upair_pair)))
					(Lmpd (La1i pairExists) (!! eximd s (exp (Lmpd (La1i pairExists) (!! eximd t (exp
						(iand (iand anlr anr) (mpbird (Lsyl upair_pair (iand anlr anr)) anll)))))))))
				(bitr df_cleq (!! aleqi x (bieq mMember pair_at)))))
		(theorem F pub pair_eq ((A B C D class)) #"A = C → B = D → pair A B = pair C D"
			'(exp (!! mAbsCond x (oreqd (!! aleqd y (bieq2d (Lsyl Teqeq2 anl)))
				(!! aleqd y (bieq2d (oreqd (Lsyl Teqeq2 anl) (Lsyl Teqeq2 anr))))))))
		(theorem F pair_eq1 ((A B C class)) #"A = B → pair A C = pair B C" '(sylc pair_eq Lid (La1i mEqId)))
		(theorem F pair_eq2 ((A B C class)) #"B = C → pair A B = pair A C" '(sylc pair_eq (La1i mEqId) Lid))
		(theorem F pair_inj_set ((a b c d set)) #"pair a b = pair c d → a = c ∧ b = d"
			'(!! opsUse p (La1i orderedPairExists) (Lsyl (anim (bi2i mSetEq) (bi2i mSetEq)) (sylc opInject anr
				(Lsyl (bi2i pair_op) (mEqTrd (Lsyl (bi1i pair_op) anr) anl))))))
		(theorem F set_is_set ((a set)) #"is_set a" '(!! put x (a1d (bi2i mSetEq)) (! mEqId (cv a))))
		(theorem F pair_is_set ((A B class) (ha #"is_set A") (hb #"is_set B")) #"is_set (pair A B)"
			'(ax_mp tru (!! opsUse a (La1i ha) (!! opsUse b (La1i hb) (!! opsUse p (La1i orderedPairExists)
				(Lsyl (!! iex p) (mEqTrd (Lsyl (bi1i pair_op) anr) (sylc pair_eq anllr anlr))))))))
		(theorem F pair_injd ((G wff) (A B C D class) (ha #"G → is_set A") (hb #"G → is_set B") (hc #"G → is_set C") (hd #"G → is_set D")
				(e #"G → pair A B = pair C D"))
			#"G → A = C ∧ B = D"
			(proof
				(in #"(((G ∧ a1 = A) ∧ b1 = B) ∧ c1 = C) ∧ d1 = D → a1 = c1 ∧ b1 = d1"
					(Lsyl pair_inj_set (mEqTrd (sylc pair_eq an3lr anllr) (mEqTrd (Lsyl e an4l) (opsSym (sylc pair_eq anlr anr))))))
				(!! opsUse a1 ha (!! opsUse b1 (anwl hb) (!! opsUse c1 (anwll hc) (!! opsUse d1 (anw3l hd)
					(iand (mEqTrd (opsSym an3lr) (mEqTrd (Lsyl anl in) anlr)) (mEqTrd (opsSym anllr) (mEqTrd (Lsyl anr in) anr)))))))))
		(theorem F pub pair_inj ((A B C D class)) #"is_set A → is_set B → is_set C → is_set D → pair A B = pair C D → A = C ∧ B = D"
			'(exp (exp (exp (exp (pair_injd an4l an3lr anllr anlr anr))))))
		(theorem F mem_eq1 ((A B C class)) #"A = B → A ∈ C → B ∈ C" '(!! eximd x (anim1d (bi1d Teqeq2))))
		(theorem F mem_is_set ((A C class)) #"A ∈ C → is_set A" '(Lsyl (!! eximi x anl) (bi1i (!! df_clel x))))
		(theorem F set_mem ((a set) (C class)) #"a ∈ C ↔ a ∈_class C" '(!! mem_class x))))
