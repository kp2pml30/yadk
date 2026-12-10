# Transpiled from R1.2.1/bytes/empty.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 bytes empty)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes lookup) F) R1.2.1/bytes/lookup:)
		(prefix (only (hello R1.1.1 order order) F) R1.1.1/order/order:))
	(export F)
	(begin
		(define F (unit "R1.2.1/bytes/empty.mm1"))
		(import-unit F R1.2.1/bytes/lookup:F)
		(import-unit F R1.1.1/order/order:F)
		(theorem F pub bytes_emptyAt ((i b set)) #"~ bytes_at bytes_empty i b"
			(fresh '(!! nexi t @ mt anr mNoBits)))
		(theorem F pub bytes_noZeroIndex ((i set)) #"~ word_below mz i"
			'(mpbir notan2 (Lsyl ordZeroLeast indNatCv)))
		(theorem F pub bytes_emptySeq () #"bytes_seq bytes_empty mz"
			(fresh
				'(iani
					(iani
						(iani (iani pZeroNat (!! ax_gen t @ absurd mNoBits))
							(!! ax_gen i @ absurd bytes_noZeroIndex))
						(!! ax_gen i @ !! ax_gen b @ absurd bytes_emptyAt))
					(!! ax_gen i @ !! ax_gen b @ !! ax_gen c @ absurd bytes_emptyAt))))))
