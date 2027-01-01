(define-library (backend baseline proof loop-end-nullary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rows) F) backend/baseline/proof/raw-elf-rows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-nullary"))
		(import-unit F backend/baseline/proof/raw-elf-rows:F)

		(theorem F lce_sig_cover ((U T class) (bound r j h v set))
			#"rbe_sig U T → r ∈ T → ∃ j ∃ h ∃ v (pr j h ∈ sxd_elems U ∧ r = pr (ms j) v ∧ rbe_kind h v)"
			(with-dummies (w) '(Lsyl (!! eal r) anlr)))
		(theorem F pub lce_sig_nil ((U T class))
			#"rbe_sig U T ∧ U = sx_Nil → T = mz"
			(proof
				(n #"U = sx_Nil → sxd_elems U = mz" (mEqTrd sxb_spEq (La1i sxd_elemsNil)))
				(e #"(rbe_sig U T ∧ U = sx_Nil) ∧ r ∈ T → ∃ j ∃ h ∃ v (pr j h ∈ sxd_elems U ∧ r = pr (ms j) v ∧ rbe_kind h v)" (sylc (!! lce_sig_cover r j h v) anll anr))
				(f #"(rbe_sig U T ∧ U = sx_Nil) ∧ r ∈ T → pr j h ∈ sxd_elems U ∧ r = pr (ms j) v ∧ rbe_kind h v → r ∈ mz"
					(exp (Lsyl xNone (iand (Lsyl n (Lsyl anlr anl)) (Lsyl anll anr)))))
				(a #"rbe_sig U T ∧ U = sx_Nil → r ∈ T → r ∈ mz" (exp (Lmpd e (!! opsElim j (!! opsElim h (!! opsElim v f))))))
				(b #"r ∈ mz → r ∈ T" (Lsyl xNone (iand (La1i mEqId) Lid)))
				(c #"rbe_sig U T ∧ U = sx_Nil → (r ∈ T ↔ r ∈ mz)" (by taut a b))
				(!! eq_of_mem r c)))

		(theorem F lce_nil_payload ((W D V U T K class))
			#"(pr mz D ∈ W ∧ (rbe_sig U T ∧ (V = mz → U = sx_Nil))) ∧ (mz = V ∧ D = pr T K) → pr mz (pr mz K) ∈ W"
			(proof
				(n #"rbe_sig U T ∧ U = sx_Nil → T = mz" lce_sig_nil)
				(s #"mz = V → V = mz" (opsSym Lid))
				(c #"D = pr T K → (pr mz D ∈ W ↔ pr mz (pr T K) ∈ W)" (by congr))
				(z #"T = mz → (pr mz (pr T K) ∈ W ↔ pr mz (pr mz K) ∈ W)" (by congr))
				(by taut n s c z)))
		(theorem F pub lce_nullary ((W E L Ls Z class) (d set) (bound k set))
			#"(yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ (pr mz d ∈ W ∧ pr mz (pAdd elf_entry (Tb0 (Tb1 u2))) ∈ L) → ∃ k pr mz (pr mz k) ∈ W"
			'(Lmpd (!! rbe_rowAt l u t k i (ax_mp pZeroNat ws_natSet) xSetS rbe_pcSet)
				(!! opsElim l (!! opsElim u (!! opsElim t (!! eximd k (!! opsElim i
					(exp (Lsyl lce_nil_payload (iand (iand (Lsyl anrl anl) (Lsyl anlr (Lsyl anl anr))) (Lsyl anlr anr)))))))))))
	))
