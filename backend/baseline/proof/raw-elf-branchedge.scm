(define-library (backend baseline proof raw-elf-branchedge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-branchedge"))
		(import-unit F model/yair/raw/bodies:F)

		(theorem F rbe_branchUse ((W L M class) (Q wff) (u g d c e t n x i j set)
				(ht #"yb_at g x (yb_bv u1) u1 ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n i → Q")
				(hf #"yb_at g x (yb_bv u1) mz ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n j → Q"))
			#"yi_step_case W L M g d c e t n (yb_branch x i j) u → Q"
			(proof
				(a #"yi_step_let W L M g d c e t n (yb_branch x i j) u → Q" yi_branch_let)
				(b #"yi_step_do M g d c e t n (yb_branch x i j) u → Q" yi_branch_do)
				(f #"ym_exit_step g d c e t n (yb_branch x i j) u → Q" yi_branch_exit)
				(h #"yi_step_jump W L g d c e t n (yb_branch x i j) u → Q" yi_branch_jump)
				(v #"yi_step_branch g d c e t n (yb_branch x i j) u → Q" (by cases (open yi_step_branch) ht hf))
				(by taut a b f h v (yi_step_case W L M g d c e t n (yb_branch x i j) u))))
		(theorem F pub rbe_invertBranch ((W L M class) (s u g d c e t n b x i j set))
			#"(s = ym_state g d c e t n b ∧ related (ym_step W L M) s u) ∧ b = yb_branch x i j → (yb_at g x (yb_bv u1) u1 ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n i) ∨ (yb_at g x (yb_bv u1) mz ∧ u = ym_state g d (union_class c (ym_deps d x)) e t n j)"
			(proof
				(eq #"b = yb_branch x i j → (yi_step_case W L M g d c e t n b u ↔ yi_step_case W L M g d c e t n (yb_branch x i j) u)" (by congr))
				(Lsyl (rbe_branchUse (orld Lid) (orrd Lid)) (mpbid (Lsyl eq anr) (Lsyl yi_case_of anl)))))
	))
