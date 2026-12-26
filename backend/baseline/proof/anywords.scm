# The words of names that may all be any value are those of the rows that start a body
(define-library (backend baseline proof anywords)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend baseline proof numbering) F) backend/baseline/proof/numbering:)
		(prefix (only (backend baseline proof anys) F) backend/baseline/proof/anys:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/anywords"))
		(import-unit F backend/baseline/proof/numbering:F)
		(import-unit F backend/baseline/proof/anys:F)
		(theorem F pub blp_anyWordsAre ((E class)) "blp_anyWords E = blr_anyTypes E" 'mEqId)
		(theorem F pub blp_anyWordsSet ((E class)) "xSet (blp_anyWords E)" 'blr_anySet)
	))
