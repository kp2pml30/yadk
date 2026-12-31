(define-library (backend baseline proof raw-elf-dispatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-code) F) backend/baseline/proof/raw-elf-code:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-dispatch"))
		(import-unit F backend/baseline/proof/raw-elf-code:F)

		(theorem F pub rbe_jumpE ((G A wff) (W E L Ls Z K S I class) (bound xs x h w set)
				(hj #"G → rbe_jump W E L Ls Z K S I")
				(hd #"G ∧ ((sx_isList sxt_Nat xs ∧ ab_args xs = sx_True) ∧ ((K = yb_jump (natv x) (sxd_from1 (sxd_nats xs)) ∧ rbe_target W L Ls Z x w) ∧ (rbe_Chunk E Ls I (bl_args (sx_arg1 S) xs sx_Nil) h ∧ (a64_at E (x_addr h) mz cpu_xE9 ∧ rbe_Rel E (x_addr h) u1 w)))) → A")
				(hi #"G ∧ ((sx_isList sxt_Nat xs ∧ ab_args xs = sx_True) ∧ ((K = yb_jumpInd (natv x) (sxd_from1 (sxd_nats xs)) ∧ rbe_name x) ∧ rbe_Chunk E Ls I (bl_mov (sx_arg1 S) (sx_B1 sx_Z) x (bl_args (sx_arg1 S) xs sx_Nil)) h ∧ ((a64_at E (x_addr h) mz cpu_xFF ∧ a64_at E (x_addr h) u1 cpu_xE1) ∧ (¬ paLT (x_len E) (pAdd h u2) ∧ paLT (x_addr (pAdd h u2)) elf_codeEnd)))) → A"))
			#"G → A"
			'(Lmpd hj @ !! opsElim xs @ !! opsElim x @ !! opsElim h @ impd @ exp @ eord
				(!! opsElim w @ exp @ sylbi anass hd)
				(exp @ sylbi anass hi)))
	))
