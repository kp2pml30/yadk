(define-library (backend baseline proof raw-elf-mmapfacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(prefix (only (backend baseline proof raw-elf-mmapeffect) F) backend/baseline/proof/raw-elf-mmapeffect:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-mmapfacts"))
		(import-unit F backend/baseline/proof/raw-elf-mmapeffect:F)

		(theorem F pub rbe_mmapFacts ((G A wff) (g d c e t n x j a k r m m2 u class) (bound y z w set)
				(hk #"G → pNat k")
				(he #"G → rbe_mmapEffect g d c e t n x j a k r m m2 u")
				(herr #"G ∧ ((linux_amd64_error r ∧ m2 = m) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x empty_class) c e t n j) → A")
				(hok #"G ∧ ((((y = ym_domain m ∧ z = union_class y (ym_window r k)) ∧ (pNat r ∧ pNat k ∧ ¬ paLT u800000000000 (pAdd r k))) ∧ (ym_fill r k (seq_rep mz k) (ym_new n u1) c w ∧ m2 = seq_write m r (seq_rep mz k) k)) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_two (ym_space_load y (ym_deps d a) c) (ym_space_store z (ym_deps d a) c)) u2 w)) (pAdd n (pAdd u2 k)) j) → A"))
			#"G → A"
			(let* ((mapping (pth 'anrl 'anll)) (window (pth 'anrl 'anlr))
					(domain `(iand ,(fst mapping) ,(snd window)))
					(bounds `(iand (iand (Lsyl yi_page_nat ,(pth window 'anll 'anl)) (anwl hk)) ,(pth window 'anll 'anr)))
					(fill `(iand ,(snd 'anrl) ,(snd mapping))))
				`(Lmpd he @ eord (exp herr) @ !! opsElim y @ !! opsElim z @ !! opsElim w @ exp
					@ Lsyl hok (iand anl (iand (iand (iand ,domain ,bounds) ,fill) anrr)))))
	))
