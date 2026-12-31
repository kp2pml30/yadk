(define-library (backend baseline proof raw-elf-cast)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up)
		(prefix (only (backend baseline proof raw-elf-castedge) F) backend/baseline/proof/raw-elf-castedge:)
		(prefix (only (backend baseline proof raw-elf-castcopy) F) backend/baseline/proof/raw-elf-castcopy:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-cast"))
		(import-unit F backend/baseline/proof/raw-elf-castedge:F)
		(import-unit F backend/baseline/proof/raw-elf-castcopy:F)

		(theorem F rbe_castBody ((x a X Y A b class))
			#"x = natv X ∧ a = natv Y → yb_let x (code_ptr_code A a) b = yb_let (natv X) (code_ptr_code A (natv Y)) b" (proof (by congr)))
		(theorem F rbe_castState ((u g d c e t n b v h x X class))
			#"x = natv X → (u = ym_state (yb_set g x v) (ym_deps_set d x h) c e t n b ↔ u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) c e t n b)" (proof (by congr)))
		(theorem F rbe_castFit ((Z D T Y class))
			#"(sx_isList sxt_BTy T ∧ sx_isNat Y) ∧ ab_fits_op (sx_bCode T Y) Z D = sx_True → rbe_fit Z D (sx_bCode T Y)"
			'(iand (sylc sx_isBOp_bCode anll anlr) anr))
		(theorem F rbe_castAt ((W L A a g d w h Y class))
			#"a = natv Y ∧ rbe_castFx W L A a g d w h → yb_at g (natv Y) (yb_bv u40) w"
			(proof
				(eq #"a = natv Y → (yb_at g a (yb_bv u40) w ↔ yb_at g (natv Y) (yb_bv u40) w)" (by congr))
				(parts #"rbe_castFx W L A a g d w h ↔ (yb_at g a (yb_bv u40) w ∧ yi_block W L A w) ∧ h = {j | ∃ l (ym_ptr_name (code_ptr_code A a) l ∧ pair l j ∈ d)}" biid)
				(fx #"rbe_castFx W L A a g d w h → yb_at g a (yb_bv u40) w" (Lsyl anll (bi1i parts)))
				(mpbid (Lsyl eq anl) (Lsyl fx anr))))

		(theorem F pub rbe_cutCode ((G wff) (W L M N C V Ls Z I J S D X T Y class) (s u g d c e t n i A b R K set) (bound x a w h v f r k p q y set)
				(hs #"G → s = ym_state g d c e t n i ∧ related (ym_step W L M) s u")
				(hi #"G → i = yb_let (natv X) (code_ptr_code A (natv Y)) b ∧ rbe_name X")
				(ht #"G → sx_isList sxt_BTy T ∧ sx_isNat Y")
				(hfit #"G → ab_fits_op (sx_bCode T Y) Z D = sx_True")
				(hc #"G → rbe_Chunk V Ls I (bl_op S (sx_bCode T Y)) J ∧
    rbe_Code W V L Ls Z b (bl_after S X (sx_bCode T Y)) (sx_Cons (sx_bind X (ab_ty (sx_bCode T Y) D)) D) J")
				(hr #"G → abl_regsOk S ∧ abl_now N V Ls (sx_arg1 S) g M R K")
				(hw #"G → sx_isList sxt_Bind D ∧ abl_widths D g")
				(hf #"G → abl_set N V Ls sx_Nil K")
				(hsafe #"G ∧ (related (ym_step W L M) s u ∧ ((a = natv Y ∧ rbe_falseFx W L (code_ptr_code A a) g d v f) ∧
    u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) f) c u1 t n b)) → ¬ ym_wrong u")
				(hchild #"(G ∧ (((related (ym_step W L M) s u ∧
    ((s = ym_state g d c e t n i ∧ i = yb_let (natv X) (code_ptr_code A (natv Y)) b) ∧ (a = natv Y ∧ rbe_castFx W L A a g d w h))) ∧
    (u = ym_state (yb_set g (natv X) (pr (yb_code A) w)) (ym_deps_set d (natv X) h) c e t n b ∧
      rbe_Code W V L Ls Z b (bl_after S X (sx_bCode T Y)) (sx_Cons (sx_bind X (ab_ty (sx_bCode T Y) D)) D) J)) ∧
    (abl_regsOk (bl_after S X (sx_bCode T Y)) ∧ (sx_isList sxt_Bind (sx_Cons (sx_bind X (ab_ty (sx_bCode T Y) D)) D) ∧
      abl_widths (sx_Cons (sx_bind X (ab_ty (sx_bCode T Y) D)) D) (yb_set g (natv X) (pr (yb_code A) w)))))) ∧
    (abl_now N V Ls (sx_arg1 (bl_after S X (sx_bCode T Y))) (yb_set g (natv X) (pr (yb_code A) w)) M r k ∧
      (abl_set N V Ls sx_Nil k ∧ (pNat p ∧ p = x_addr J))) → abl_go N C p r k"))
			#"G → abl_go N C (x_addr I) R K"
			(let* ((body '(mEqTrd (Lsyl (Lsyl anl hi) anll) (opsSym (Lsyl rbe_castBody (iand anlr anr)))))
					(old (λ (p) `(Lsyl ,p ,(up 3))))
					(fit '(Lsyl rbe_castFit (iand ht hfit)))
					(dest `(Lsyl rbe_castState ,(at 3 1)))
					(fx `(iand ,(at 3 2) anrr))
					(copy `(iand ,(old 'ht) (Lsyl rbe_castAt ,fx)))
					(bad `(iand (iand ,(at 3 2) (Lsyl anll anr)) (mpbid ,dest (Lsyl anlr anr))))
					(safe `(Lsyl hsafe (iand ,(up 3) (iand (Lsyl anr ,(old 'hs)) ,bad)))))
				`(!! opsUse x (La1i sxd_natvSet) @ !! opsUse a (La1i sxd_natvSet)
					@ Lmpd (Lsyl (!! rbe_invertCast w h v f) (iand (Lsyl hs anll) ,body)) @ eord
					(!! opsElim w @ !! opsElim h @ exp
						@ !! rbe_noncallLet r k p q y ,(old 'hs) ,(old 'hi) ,(old fit) ,(old 'hc) ,(old 'hr) ,(old 'hw) ,(old 'hf)
						(iand (mpbid ,dest anrl) ,fx) (La1i rbe_castValue)
						(Lsyl rbe_castCopy (iand (anwl ,copy) anr))
						(Lsyl hchild (iand (iand (Lsyl ,(up 3) anll) anlr) anr)))
					(!! opsElim v @ !! opsElim f @ exp (sylc absurd ,safe anrr)))))
	))
