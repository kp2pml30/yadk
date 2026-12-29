(define-library (logic zf symbols)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic zf logic) F) logic/zf/logic:))
	(export F)
	(begin
		(define F (unit "logic/zf/symbols"))
		(import-unit F logic/zf/logic:F)
		(prefix F wal #"∀" 41)
		(prefix F wex #"∃" 41)
		(prefix F weu #"∃!" 41)
		(prefix F wn #"¬" 41)
		(infixl F wa #"∧" 34)
		(infixl F or #"∨" 30)
		(infixr F wi #"→" 25)
		(infixl F wb #"↔" 20)
		(infixl F wel #"∈_set" 50)
		(infixl F welc #"∈_class" 50)
		(infixl F wcel #"∈" 50)
		(theorem F put_at ((bound x set) (t set) (p (wff x)) (q wff) (h #"x =s t → q → p")) #"q → ∃ x p" '(mpi ax_6 @ eximd @ Lcom12 h))
		(theorem F get_at ((bound x set) (t set) (p (wff x)) (q wff) (h #"x =s t → p → q")) #"∀ x p → q"
			'(ax_3 @ sylib exnal @ put_at @ con3d h))
		(theorem F eval_at ((t set) (bound x set) (p (wff x)) (q wff) (h #"x =s t → (p ↔ q)")) #"(∀ x (x =s t → p)) ↔ q"
			'(ibii (get_at @ syld Lmpcom (bi1d h)) (iald @ Lcom12 @ bi2d h)))
		(theorem F sub_at ((t set) (bound x set) (p (wff x)) (q wff) (h #"x =s t → (p ↔ q)")) #"t ∈_class {x | p} ↔ q"
			'(bitr ax_clab (bitr (!! eval_at y @ !! aleqd x @ imeq1d eqeq2) (eval_at h))))
		(theorem F elem_eq ((a b c set)) #"a =s b → (a ∈_set c ↔ b ∈_set c)" (quote (ibid ax_8 (Lsyl ax_8 eqcom))))
		(theorem F mem_same ((i a set)) #"i ∈_class a ↔ i ∈_set a" '(!! sub_at x elem_eq))
		(theorem F eq_same ((i a set)) #"i = a ↔ i =s a"
			'(bitr (!! aleqi j @ bieq mem_same mem_same) (ibii ax_ext (!! iald j @ ibid ax_9 (Lsyl ax_9 eqcom)))))
		(theorem F mem_at ((a b set) (A class)) #"a =s b → (a ∈_class A ↔ b ∈_class A)" '(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F pub mem_class ((bound x set) (a set) (A class)) #"a ∈ A ↔ a ∈_class A"
			'(ibii (Lsyl (!! eex x (mpbid (Lsyl mem_at (Lsyl (bi1i eq_same) anl)) anr)) (bi1i (!! df_clel x)))
				(Lsyl (bi2i (!! df_clel x)) (!! put_at x (exp (iand (Lsyl (bi2i eq_same) anl) (mpbird (Lsyl mem_at anl) anr)))))))
		(theorem F pub mem_set ((bound x set) (a b set)) #"a ∈ b ↔ a ∈_set b"
			'(bitr (!! mem_class x) mem_same))))
