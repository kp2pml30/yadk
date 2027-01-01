(define-library (backend baseline proof raw-elf-iowindow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-window) F) backend/baseline/proof/raw-elf-window:)
		(prefix (only (backend baseline proof raw-elf-rwopen) F) backend/baseline/proof/raw-elf-rwopen:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-iowindow"))
		(import-unit F backend/baseline/proof/raw-elf-window:F)
		(import-unit F backend/baseline/proof/raw-elf-rwopen:F)

		(theorem F pub rbe_ioRegion ((M G D X Y A B x f a b v p k q class))
			#"rbe_ioArgs M G D X Y A B x f a b v p k q → ym_mapped M p k ∧ (pNat p ∧ pNat k)"
			'(iand (Lsyl anrr (Lsyl anl anlr)) (Lsyl (iand anl (anld anr)) anrr)))
		(theorem F pub rbe_ioWindow ((W L X Y A B x f a b v p k q class) (s g d c t n i m h set))
			#"rbe_Raw W L s g d c t n i m h ∧ rbe_ioArgs m g d X Y A B x f a b v p k q → mem_raw_readable m p k ∧ mem_raw_writable m p k"
			'(Lsyl rbe_window @ Lsyl (iand (iand anl anrl) anrr) (iand (anld (Lsyl rbe_rawMemory anl)) (Lsyl rbe_ioRegion anr))))
	))
