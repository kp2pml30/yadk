(define-library (backend baseline proof raw-elf-initial)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-entry) F) backend/baseline/proof/raw-elf-entry:)
		(prefix (only (backend baseline proof raw-elf-cutinv) F) backend/baseline/proof/raw-elf-cutinv:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-initial"))
		(import-unit F backend/baseline/proof/raw-elf-entry:F)
		(import-unit F backend/baseline/proof/raw-elf-cutinv:F)

		(theorem F pub rbe_seedReady ((W E L Ls Z class) (k i S D s z h b set))
			#"b ∈ rbe_Seed W E L Ls Z k i S D s z h → b ∈ rbe_Ready W E L Ls Z h"
			'(Lsyl (!! eex R @ !! eex K @ Lsyl rbe_liveReady anr) (bi1i (!! rbe_seedIs R K))))
		(theorem F pub rbe_seedInv ((W E L Ls Z class) (k i S D s z h a set))
			#"(rbe_Closed W E L Ls Z ∧ rbe_Nullary W E L Ls Z k i S D s z h) ∧ abp_simSure (elf_regStep (x_len E)) (rbe_Seed W E L Ls Z k i S D s z h) a → rbe_Inv W E L Ls Z a h"
			(let* ((raw '(anld (Lsyl rbe_nullaryBody anlr)))
					(reached `(Lsyl rbe_reachedI (anld (Lsyl rbe_rawReached ,raw))))
					(ready '(Lsyl rbe_seedReady (Lsyl (bi2i set_mem) anr)))
					(sure `(!! abl_sureVia b anr (Lsyl abl_sureNow (Lsyl (bi1i set_mem) ,ready)))))
				`(Lsyl rbe_viaReady (iand anll (iand ,reached ,sure)))))
		(theorem F pub rbe_initial ((W E L Ls Z class) (k i S D s z h set) (bound a set))
			#"(rbe_Closed W E L Ls Z ∧ rbe_Nullary W E L Ls Z k i S D s z h) ∧ ∀ a (a ∈ elf_start E → abp_simSure (elf_regStep (x_len E)) (rbe_Seed W E L Ls Z k i S D s z h) a) → h = mz ∧ ∀ a (a ∈ elf_start E → rbe_Inv W E L Ls Z a h)"
			'(iand (Lsyl anrr (Lsyl rbe_nullaryStart anlr)) @ imp @ !! alimd a @ exp @ exp
				@ Lsyl rbe_seedInv (iand anll (Lmpd anr anlr))))
	))
