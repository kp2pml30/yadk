(define-library (backend baseline proof raw-elf-armchild)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst pth)
		(prefix (only (backend baseline proof raw-elf-child) F) backend/baseline/proof/raw-elf-child:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-armchild"))
		(import-unit F backend/baseline/proof/raw-elf-child:F)

		(theorem F rbe_armDeps ((X class) (c d set))
			#"is_set (union_class c (ym_deps d (natv X)))"
			(proof
				(eq #"x = natv X → (is_set (union_class c (ym_deps d x)) ↔ is_set (union_class c (ym_deps d (natv X))))" (by congr))
				(ax_mp (! sxd_natvSet X) (!! eex x @ mpbid eq (La1i (ax_mp ym_deps_set_is_set ym_union_set))))))
		(theorem F rbe_armStateEq ((C class) (u g d c e t n b set))
			#"c = C → (u = ym_state g d c e t n b ↔ u = ym_state g d C e t n b)" (proof (by congr)))
		(theorem F pub rbe_armChild ((W E L Ls Z P S D I X class) (s c e k p set) (bound u g d t n b m h R K set))
			#"((P ⊆ rbe_Good W E L Ls Z ∧ rbe_node b S D I ∈ P) ∧ (rbe_Basis W E L Ls Z ∧ rbe_Raw W L s g d c t n k m h)) ∧ ((e = mz ∧ (related (ym_step W L m) s u ∧ u = ym_state g d (union_class c (ym_deps d (natv X))) e t n b)) ∧ ((xSet I ∧ (abl_regsOk S ∧ (sx_isList sxt_Bind D ∧ abl_widths D g))) ∧ (abl_now (x_len E) E Ls (sx_arg1 S) g m R K ∧ (abl_set (x_len E) E Ls sx_Nil K ∧ (pNat p ∧ p = x_addr I))))) → abl_go (x_len E) (rbe_Cut W E L Ls Z h) p R K"
			(let* ((edge (pth 'anl 'anrl))
					(state `(mpbird (Lsyl rbe_armStateEq anr) ,(pth edge 'anrr)))
					(next `(mpbid (Lsyl rbe_setFlag ,(fst edge)) ,state))
					(raw `(Lsyl rbe_rawQuiet (iand (iand ,(pth 'anl 'anlr 'anr) ,(pth edge 'anrl)) ,next))))
				`(!! opsUse c2 (La1i rbe_armDeps) @ Lsyl (!! rbe_childGo u g d c2 t n b m h R K)
					(iand (iand (anwl anll) (iand ,(pth 'anl 'anlr 'anl) ,raw)) (anwl anrr)))))
	))
