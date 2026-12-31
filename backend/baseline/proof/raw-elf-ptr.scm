(define-library (backend baseline proof raw-elf-ptr)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at)
		(prefix (only (backend baseline proof raw-elf-ptredge) F) backend/baseline/proof/raw-elf-ptredge:)
		(prefix (only (backend baseline proof raw-elf-noncall) F) backend/baseline/proof/raw-elf-noncall:)
		(prefix (only (backend baseline proof raw-elf-rows) F) backend/baseline/proof/raw-elf-rows:)
		(prefix (only (backend amd64-bootstrap proof ops) F) backend/amd64-bootstrap/proof/ops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-ptr"))
		(import-unit F backend/baseline/proof/raw-elf-ptredge:F)
		(import-unit F backend/baseline/proof/raw-elf-noncall:F)
		(import-unit F backend/baseline/proof/raw-elf-rows:F)
		(import-unit F backend/amd64-bootstrap/proof/ops:F)

		(theorem F pub rbe_addrOk ((W V L Ls Z class) (bound i b w set))
			#"yb_layout W L ∧ rbe_rows W V L Ls Z → abl_addrOk W L Ls"
			'(Lsyl (bi2i (!! abl_addrIs i b w)) @ !! iald i @ !! iald b @ !! ialda w @ Lsyl anr rbe_addrAt))

		(theorem F rbe_wordOpEq ((a Y class)) #"a = natv Y → sxd_op (sx_bWord Y) = code_ptr_word a"
			(proof
				(eq #"a = natv Y → code_ptr_word a = code_ptr_word (natv Y)" (by congr))
				(mEqTrd (La1i sxd_opWord) (opsSym eq))))
		(theorem F rbe_addrOpEq ((a Y class)) #"a = natv Y → sxd_op (sx_bAddr Y) = yb_addr a"
			(proof
				(eq #"a = natv Y → yb_addr a = yb_addr (natv Y)" (by congr))
				(mEqTrd (La1i sxd_opAddr) (opsSym eq))))
		(theorem F rbe_wordAt ((g d a z w h class) (bound j l set))
			#"rbe_wordFx g d a z w h ↔ yb_at g a (yb_code z) w ∧ h = {j | ∃ l (ym_ptr_name (code_ptr_word a) l ∧ pair l j ∈ d)}" 'biid)
		(theorem F rbe_wordOp ((W L g d M Y class) (a z w h set))
			#"a = natv Y ∧ rbe_wordFx g d a z w h → yb_op W L (sxd_op (sx_bWord Y)) g M (pr (yb_bv u40) w) M mz"
			'(mpbird (Lsyl abl_opOf (Lsyl rbe_wordOpEq anl)) (Lsyl abp_opWord (Lsyl anl (Lsyl (bi1i (!! rbe_wordAt j l)) anr)))))
		(theorem F rbe_addrOp ((W L g M Y class) (a z f w set))
			#"a = natv Y ∧ rbe_addrFx W L a z f w → yb_op W L (sxd_op (sx_bAddr Y)) g M (pr (yb_code z) w) M mz"
			'(mpbird (Lsyl abl_opOf (Lsyl rbe_addrOpEq anl)) (Lsyl abp_opAddr anr)))

		(theorem F rbe_ptrLetEq ((X A Y B b class))
			#"X = Y ∧ A = B → yb_let X A b = yb_let Y B b" (proof (by congr)))
		(theorem F rbe_ptrStateEq ((u g d c e t n b v h x X class))
			#"x = natv X → (u = ym_state (yb_set g x v) (ym_deps_set d x h) c e t n b ↔ u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) c e t n b)" (proof (by congr)))
		(theorem F rbe_ptrFit ((Z D F class))
			#"sx_isBOp F ∧ ab_fits_op F Z D = sx_True → rbe_fit Z D F" 'Lid)
		(theorem F rbe_ptrStep ((N C V J Ls S X Z D g M F R K W L U class))
			#"abl_atOp N V Ls S X Z D g M F R K ∧ (yb_op W L (sxd_op F) g M U M mz ∧ abl_cont N C V J Ls sx_Nil (sx_arg1 (bl_after S X F)) (yb_set g (natv X) U) M) → abl_atStep N C V J Ls sx_Nil S X Z D g M F R K W L U M mz" 'Lid)

		# Name the destination and operand once, then use the witnesses of the actual edge
		(define (cut decode inv middle last syntax effect named leaf guard)
			(let* ((body `(mEqTrd (Lsyl (Lsyl anl hi) anll) (Lsyl rbe_ptrLetEq (iand (opsSym anlr) (Lsyl ,decode anr)))))
					(old (λ (p) `(Lsyl ,p ,(up 3))))
					(fit `(Lsyl rbe_ptrFit (iand (Lsyl ,syntax ht) hfit)))
					(fx `(iand ,(at 3 2) anrr))
					(post `(mpbid (Lsyl rbe_ptrStateEq ,(at 3 1)) anrl))
					(op `(Lsyl ,effect ,fx))
					(value `(Lsyl ,named (iand ,(old 'ht) (iand ,(old '(iand hw hfit)) ,op))))
					(step `(Lsyl rbe_ptrStep (iand anrl (iand (anwl ,op) anrr)))))
				`(!! opsUse x (La1i sxd_natvSet) @ !! opsUse a (La1i sxd_natvSet)
					@ Lmpd (Lsyl (!! ,inv z ,middle ,last) (iand (Lsyl hs anll) ,body))
					@ !! opsElim z @ !! opsElim ,middle @ !! opsElim ,last @ exp
					@ !! rbe_noncallLet r k p q y ,(old 'hs) ,(old 'hi) ,(old fit) ,(old 'hc) ,(old 'hr) ,(old 'hw) ,(old 'hf)
					(iand ,post ,fx) (iand ,value (Lsyl abp_opNarrow ,op))
					(Lsyl ,leaf (iand (anwl ,(old guard)) ,step))
					(Lsyl hchild (iand (iand (Lsyl ,(up 3) anll) anlr) anr)))))

		(theorem F pub rbe_cutWord ((G wff) (W L M N C V Ls Z I J S D X Y class) (s u g d c e t n i b R K set) (bound x a z w h r k p q y set)
				(hs #"G → s = ym_state g d c e t n i ∧ related (ym_step W L M) s u")
				(hi #"G → i = yb_let (natv X) (sxd_op (sx_bWord Y)) b ∧ rbe_name X")
				(ht #"G → sx_isNat Y")
				(hfit #"G → ab_fits_op (sx_bWord Y) Z D = sx_True")
				(hc #"G → rbe_Chunk V Ls I (bl_op S (sx_bWord Y)) J ∧ rbe_Code W V L Ls Z b (bl_after S X (sx_bWord Y)) (sx_Cons (sx_bind X (ab_ty (sx_bWord Y) D)) D) J")
				(hr #"G → abl_regsOk S ∧ abl_now N V Ls (sx_arg1 S) g M R K")
				(hw #"G → sx_isList sxt_Bind D ∧ abl_widths D g")
				(hf #"G → abl_set N V Ls sx_Nil K")
				(hchild #"(G ∧ (((related (ym_step W L M) s u ∧ ((s = ym_state g d c e t n i ∧ i = yb_let (natv X) (sxd_op (sx_bWord Y)) b) ∧ (a = natv Y ∧ rbe_wordFx g d a z w h))) ∧ (u = ym_state (yb_set g (natv X) (pr (yb_bv u40) w)) (ym_deps_set d (natv X) h) c e t n b ∧ rbe_Code W V L Ls Z b (bl_after S X (sx_bWord Y)) (sx_Cons (sx_bind X (ab_ty (sx_bWord Y) D)) D) J)) ∧ (abl_regsOk (bl_after S X (sx_bWord Y)) ∧ (sx_isList sxt_Bind (sx_Cons (sx_bind X (ab_ty (sx_bWord Y) D)) D) ∧ abl_widths (sx_Cons (sx_bind X (ab_ty (sx_bWord Y) D)) D) (yb_set g (natv X) (pr (yb_bv u40) w)))))) ∧ (abl_now N V Ls (sx_arg1 (bl_after S X (sx_bWord Y))) (yb_set g (natv X) (pr (yb_bv u40) w)) M r k ∧ (abl_set N V Ls sx_Nil k ∧ (pNat p ∧ p = x_addr J))) → abl_go N C p r k"))
			#"G → abl_go N C (x_addr I) R K"
			(cut 'rbe_wordOpEq 'rbe_invertWord 'w 'h 'sx_isBOp_bWord '(! rbe_wordOp W L g d M Y a z w h)
				'abl_namedWord 'abl_letWord 'ht))

		(theorem F pub rbe_cutAddr ((G wff) (W L M N C V Ls Z I J S D X Y class) (s u g d c e t n i b R K set) (bound x a z f w r k p q y i1 b1 w1 set)
				(hs #"G → s = ym_state g d c e t n i ∧ related (ym_step W L M) s u")
				(hi #"G → i = yb_let (natv X) (sxd_op (sx_bAddr Y)) b ∧ rbe_name X")
				(ht #"G → sx_isNat Y")
				(hfit #"G → ab_fits_op (sx_bAddr Y) Z D = sx_True")
				(hl #"G → yb_layout W L ∧ rbe_rows W V L Ls Z")
				(hc #"G → rbe_Chunk V Ls I (bl_op S (sx_bAddr Y)) J ∧ rbe_Code W V L Ls Z b (bl_after S X (sx_bAddr Y)) (sx_Cons (sx_bind X (ab_ty (sx_bAddr Y) D)) D) J")
				(hr #"G → abl_regsOk S ∧ abl_now N V Ls (sx_arg1 S) g M R K")
				(hw #"G → sx_isList sxt_Bind D ∧ abl_widths D g")
				(hf #"G → abl_set N V Ls sx_Nil K")
				(hchild #"(G ∧ (((related (ym_step W L M) s u ∧ ((s = ym_state g d c e t n i ∧ i = yb_let (natv X) (sxd_op (sx_bAddr Y)) b) ∧ (a = natv Y ∧ rbe_addrFx W L a z f w))) ∧ (u = ym_state (yb_set g (natv X) (pr (yb_code z) w)) (ym_deps_set d (natv X) empty_class) c e t n b ∧ rbe_Code W V L Ls Z b (bl_after S X (sx_bAddr Y)) (sx_Cons (sx_bind X (ab_ty (sx_bAddr Y) D)) D) J)) ∧ (abl_regsOk (bl_after S X (sx_bAddr Y)) ∧ (sx_isList sxt_Bind (sx_Cons (sx_bind X (ab_ty (sx_bAddr Y) D)) D) ∧ abl_widths (sx_Cons (sx_bind X (ab_ty (sx_bAddr Y) D)) D) (yb_set g (natv X) (pr (yb_code z) w)))))) ∧ (abl_now N V Ls (sx_arg1 (bl_after S X (sx_bAddr Y))) (yb_set g (natv X) (pr (yb_code z) w)) M r k ∧ (abl_set N V Ls sx_Nil k ∧ (pNat p ∧ p = x_addr J))) → abl_go N C p r k"))
			#"G → abl_go N C (x_addr I) R K"
			(cut 'rbe_addrOpEq 'rbe_invertAddr 'f 'w 'sx_isBOp_bAddr '(! rbe_addrOp W L g M Y a z f w)
				'abl_namedAddr 'abl_letAddr '(iand ht (Lsyl (!! rbe_addrOk i1 b1 w1) hl))))
	))
