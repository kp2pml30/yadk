(define-library (backend baseline proof raw-elf-loadwindow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-window) F) backend/baseline/proof/raw-elf-window:)
		(prefix (only (backend baseline proof raw-elf-loadedge) F) backend/baseline/proof/raw-elf-loadedge:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-loadwindow"))
		(import-unit F backend/baseline/proof/raw-elf-window:F)
		(import-unit F backend/baseline/proof/raw-elf-loadedge:F)

		(theorem F pub rbe_accessNat ((P K T O class))
			#"ym_access P K T O → pNat P ∧ pNat K" '(iand yq_access_base ym_access_nat))
		(theorem F pub rbe_rawWindow ((W L P K T O class) (s g d c t n i m h set))
			#"rbe_Raw W L s g d c t n i m h ∧ (ym_access P K T O ∧ ym_mapped m P K) → mem_raw_readable m P K ∧ mem_raw_writable m P K"
			'(Lsyl rbe_window (iand (iand (anld (Lsyl rbe_rawMemory anl)) anrr) (Lsyl rbe_accessNat anrl))))
		(theorem F pub rbe_loadAccess ((M G A K T O P class))
			#"rbe_loadArgs M G A K T O P → ym_access P K T O ∧ ym_mapped M P K" '(iand anlr anrl))
		(theorem F pub rbe_loadWindow ((W L A K T O P class) (s g d c t n i m h set))
			#"rbe_Raw W L s g d c t n i m h ∧ rbe_loadArgs m g A K T O P → mem_raw_readable m P K"
			'(anld (Lsyl rbe_rawWindow (iand anl (Lsyl rbe_loadAccess anr)))))
	))
