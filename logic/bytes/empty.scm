# Transpiled once from R1.2.1/bytes/empty.mm1 at b4bcc39179ce; this is the source
(define-library (logic bytes empty)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic bytes lookup) F) logic/bytes/lookup:)
		(prefix (only (logic word order order) F) logic/word/order/order:))
	(export F)
	(begin
		(define F (unit "logic/bytes/empty"))
		(import-unit F logic/bytes/lookup:F)
		(import-unit F logic/word/order/order:F)
		(theorem F pub bytes_emptyAt ((i b set)) #"~ bytes_at bytes_empty i b"
			'(!! nexi t @ mt anr mNoBits))
		(theorem F pub bytes_noZeroIndex ((i set)) #"~ word_below mz i"
			'(mpbir notan2 (Lsyl ordZeroLeast indNatCv)))
		(theorem F pub bytes_emptySeq () #"bytes_seq bytes_empty mz"
			'(iani
				(iani
					(iani (iani pZeroNat (!! ax_gen t @ absurd mNoBits))
						(!! ax_gen i @ absurd bytes_noZeroIndex))
					(!! ax_gen i @ !! ax_gen b @ absurd bytes_emptyAt))
				(!! ax_gen i @ !! ax_gen b @ !! ax_gen c @ absurd bytes_emptyAt)))))
