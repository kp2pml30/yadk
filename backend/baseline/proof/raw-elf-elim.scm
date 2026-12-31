(define-library (backend baseline proof raw-elf-elim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-mono) F) backend/baseline/proof/raw-elf-mono:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-elim"))
		(import-unit F backend/baseline/proof/raw-elf-mono:F)
		(define same '(La1i mEqId))
		(define (under names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		(define (of3 eq a b c) `(sxn_syl3 ,eq ,a ,b ,c))

		# Transport the header and the starting offset of a chunk
		(theorem F rbe_regsEq ((S T class)) #"S = T → (abl_regsOk S ↔ abl_regsOk T)" (proof (by congr)))
		(theorem F rbe_elemsEq ((S T A class)) #"S = T → (A ∈ sxd_elems S ↔ A ∈ sxd_elems T)"
			'(Lsyl (ibid xElR (Lsyl xElR (opsSym Lid))) sxb_spEq))
		(theorem F rbe_queueEq ((S T class)) #"S = T → (rbe_queue S ↔ rbe_queue T)"
			'(aneqd (aneqd (Lsyl Teqeq1 (Lsyl natvEq list_lenEq))
				(!! aleqd i @ !! aleqd s @ imeqd rbe_elemsEq @ aneq2d @ !! aleqd j @ !! aleqd t @ imeq1d @ aneq1d rbe_elemsEq))
				(!! aleqd i @ !! aleqd d @ imeq2d @ !! exeqd j @ !! exeqd s @ aneq1d rbe_elemsEq)))
		(theorem F rbe_boundsEq ((E I J class)) #"I = J → (pNat I ∧ paLT I (x_len E) ∧ paLT (x_addr I) elf_codeEnd ↔ pNat J ∧ paLT J (x_len E) ∧ paLT (x_addr J) elf_codeEnd)"
			(proof (by congr)))
		(theorem F rbe_headEq ((E S D I T C J class)) #"S = T ∧ (D = C ∧ I = J) → (rbe_head E S D I ↔ rbe_head E T C J)"
			'(aneqd (aneqd (Lsyl (aneqd rbe_regsEq (Lsyl rbe_queueEq sxx_arg2Eq)) anl) (Lsyl sx_indCong anrl)) (Lsyl rbe_boundsEq anrr)))
		(theorem F rbe_startEq ((E Ls I J X H class)) #"I = J → (rbe_Chunk E Ls I X H ↔ rbe_Chunk E Ls J X H)" (proof (by congr)))
		(theorem F rbe_chunkEq ((E Ls I J X Y H class)) #"I = J ∧ X = Y → (rbe_Chunk E Ls I X H ↔ rbe_Chunk E Ls J Y H)"
			`(bitrd (Lsyl rbe_startEq anl) (aneq2d (aneqd (Lsyl sx_indCong anr) (Lsyl abl_textEq ,(of3 'ab_putsEq 'anr same same))))))

		# Each recursive premise uses the same support on both sides
		(theorem F rbe_childEq ((R K S D I T C class)) #"S = T ∧ D = C → (rbe_node K S D I ∈ R ↔ rbe_node K T C I ∈ R)"
			`(Lsyl (ibid xElL (Lsyl xElL (opsSym Lid))) (sylc pair_eq ,same (sylc pair_eq anl (sylc pair_eq anr ,same)))))
		(theorem F rbe_fitEq ((Z F D C class)) #"D = C → (rbe_fit Z D F ↔ rbe_fit Z C F)"
			`(aneq2d (Lsyl Teqeq1 ,(of3 'ab_fits_opEq same same 'Lid))))
		(define term '(Lsyl Teqeq1 anll))
		(theorem F rbe_letOpEq ((W L Ls Z D C F G class))
			#"D = C → (rbe_letOp W L Ls Z D F G ↔ rbe_letOp W L Ls Z C F G)"
			'(aneqd rbe_fitEq (oreqd (oreqd (aneq2d (oreq2d (aneq2d (!! exeqd t biidd)))) (!! exeqd a @ !! exeqd k @ !! exeqd l @ !! exeqd o biidd))
				(!! exeqd t @ !! exeqd a @ !! exeqd s biidd))))
		(theorem F rbe_doOpEq ((Z D C F G class))
			#"D = C → (rbe_doOp Z D F G ↔ rbe_doOp Z C F G)"
			'(aneqd rbe_fitEq (oreqd (!! exeqd a @ !! exeqd k @ !! exeqd v @ !! exeqd l @ !! exeqd o biidd) (!! exeqd a @ !! exeqd v biidd))))
		(define binding `(aneqd (aneq1d ,term) (Lsyl rbe_letOpEq anrl)))
		(define chunk `(Lsyl rbe_chunkEq (iand anrr (sylc bl_opEq anlr ,same))))
		(theorem F rbe_letEq ((W E L Ls Z R K S D I A T C J class))
			#"(K = A ∧ S = T) ∧ (D = C ∧ I = J) → (rbe_let W E L Ls Z R K S D I ↔ rbe_let W E L Ls Z R A T C J)"
			(under '(x f g b j) `(aneqd ,binding (aneqd ,chunk (Lsyl rbe_childEq (iand ,(of3 'bl_afterEq 'anlr same same)
				(sylc sx_Cons_eq (sylc sx_bind_eq ,same (sylc ab_tyEq ,same anrl)) anrl)))))))
		(theorem F rbe_doEq ((E Ls Z R K S D I A T C J class))
			#"(K = A ∧ S = T) ∧ (D = C ∧ I = J) → (rbe_do E Ls Z R K S D I ↔ rbe_do E Ls Z R A T C J)"
			(under '(f g b j) `(aneqd (aneqd ,term (Lsyl rbe_doOpEq anrl)) (aneqd ,chunk (Lsyl rbe_childEq (iand anlr anrl))))))
		(theorem F rbe_armsEq ((E Ls R S I F O U V A B D T J M N C class))
			#"(S = T ∧ I = J) ∧ (A = M ∧ B = N ∧ D = C) → (rbe_arms E Ls R S I F O U V A B D ↔ rbe_arms E Ls R T J F O U V M N C)"
			(under '(j k) `(aneqd (aneq1d (aneq1d (Lsyl rbe_chunkEq (iand anlr (sylc bl_testEq anll ,same)))))
				(aneqd (Lsyl rbe_childEq (iand (Lsyl anl anrl) anrr)) (Lsyl rbe_childEq (iand (Lsyl anr anrl) anrr))))))
		(define (arms regs widths) `(Lsyl rbe_armsEq (iand (iand anlr anrr) (iand (iand ,regs ,regs) ,widths))))
		(theorem F rbe_branchEq ((E Ls R K S D I A T C J class))
			#"(K = A ∧ S = T) ∧ (D = C ∧ I = J) → (rbe_branch E Ls R K S D I ↔ rbe_branch E Ls R A T C J)"
			(under '(x u v) `(aneqd (aneq1d ,term) ,(arms 'anlr 'anrl))))
		(theorem F rbe_fusedEq ((W E L Ls Z R K S D I A T C J class))
			#"(K = A ∧ S = T) ∧ (D = C ∧ I = J) → (rbe_fused W E L Ls Z R K S D I ↔ rbe_fused W E L Ls Z R A T C J)"
			(under '(x f g o u v) `(aneqd (aneq1d ,binding) ,(arms (of3 'bl_setEq 'anlr same same) `(sylc sx_Cons_eq ,same anrl)))))

		(define (move tail) `(Lmpd ,tail ,(of3 'bl_movEq '(Lsyl sxx_arg1Eq anlr) same same)))
		(theorem F rbe_jumpEq ((W E L Ls Z K S I A T J class))
			#"(K = A ∧ S = T) ∧ I = J → (rbe_jump W E L Ls Z K S I ↔ rbe_jump W E L Ls Z A T J)"
			(let ((args (of3 'bl_argsEq '(Lsyl sxx_arg1Eq anlr) same same)))
				(under '(xs x j) `(aneq2d (oreqd
					(!! exeqd t (aneqd (aneq1d ,term) (aneq1d (Lsyl rbe_chunkEq (iand anr ,args)))))
					(aneq1d (aneqd (aneq1d ,term) (Lsyl rbe_chunkEq (iand anr ,(move args))))))))))
		(theorem F rbe_exitEq ((E Ls K S I A T J class))
			#"(K = A ∧ S = T) ∧ I = J → (rbe_exit E Ls K S I ↔ rbe_exit E Ls A T J)"
			(under '(x j) `(aneqd (aneq1d ,term) (Lsyl rbe_chunkEq (iand anr ,(move same))))))
		(theorem F rbe_stepEq ((W E L Ls Z R K S D I A T C J class))
			#"(K = A ∧ S = T) ∧ (D = C ∧ I = J) → (rbe_head E S D I ∧ rbe_cases W E L Ls Z R K S D I ↔ rbe_head E T C J ∧ rbe_cases W E L Ls Z R A T C J)"
			'(aneqd (Lsyl rbe_headEq (iand anlr anr)) (oreqd (oreqd (oreqd rbe_letEq rbe_doEq) (oreqd rbe_branchEq rbe_fusedEq))
				(Lsyl (oreqd rbe_jumpEq rbe_exitEq) (iand anl anrr)))))
		(theorem F pub rbe_CodeE ((W E L Ls Z K S D I class) (k #"is_set K") (s #"is_set S") (d #"is_set D") (i #"is_set I"))
			#"rbe_Code W E L Ls Z K S D I → rbe_head E S D I ∧ rbe_cases W E L Ls Z (rbe_Derived W E L Ls Z) K S D I"
			'(Lsyl (!! eex a @ !! eex b @ !! eex c @ !! eex j @ mpbid
				(Lsyl rbe_stepEq (Lsyl (rbe_nodeInj k s d i) (opsSym anll))) (iand anlr anr)) (!! rbe_unroll a b c j)))
	))
