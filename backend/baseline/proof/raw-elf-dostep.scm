(define-library (backend baseline proof raw-elf-dostep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-storestep) F) backend/baseline/proof/raw-elf-storestep:)
		(prefix (only (backend baseline proof raw-elf-forgetstep) F) backend/baseline/proof/raw-elf-forgetstep:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-dostep"))
		(import-unit F backend/baseline/proof/raw-elf-storestep:F)
		(import-unit F backend/baseline/proof/raw-elf-forgetstep:F)

		(theorem F pub rbe_stepDo ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ rbe_do E ls Z r k S D I)) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(let* ((names '(l ls Z r s g d c t n k m h S D I a R K f v b j))
					(site '(iand (anrd anll) (iand anlr anr)))
					(branch `(iand (iand (Lsyl anll an3l) (iand (Lsyl (anld anlr) an3l) ,site)) (anrd an3l))))
				`(!! rbe_openDo f v b j (anrd anlr) @ imp @ impd @ exp @ impd @ exp @ eord
					(!! opsElim Y @ !! opsElim A @ !! opsElim X @ !! opsElim T @ !! opsElim O @ exp @ Lsyl (!! rbe_stepStore ,@names Y A X T O) ,branch)
					(!! opsElim Y @ !! opsElim X @ exp @ Lsyl (!! rbe_stepForget ,@names Y X) ,branch))))
	))
