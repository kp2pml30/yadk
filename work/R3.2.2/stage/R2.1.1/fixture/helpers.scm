# Transpiled once from R3.2.2/stage/R2.1.1/fixture/helpers.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.1.1 fixture helpers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 loader loader) F) R3.2.2/stage/R2.1.1/loader/loader:)
		(prefix (only (R1.2.1 bytes closure) F) R1.2.1/bytes/closure:)
		(prefix (only (R1.2.1 literals helpers) F) R1.2.1/literals/helpers:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R2.1.1/fixture/helpers"))
		(import-unit F R3.2.2/stage/R2.1.1/loader/loader:F)
		(import-unit F R1.2.1/bytes/closure:F)
		(import-unit F R1.2.1/literals/helpers:F)
		(theorem F fxRead
			((M N I V class) (s #"bytes_seq M N") (iN #"pNat I") (vN #"pNat V") (h #"lit_hit M I V"))
			#"x_at M I = V"
			(fresh
				'(ax_mp tru @ !! opsUseNat i (La1i iN) @ !! opsUseNat b (La1i vN) @ mEqTrd
					(Lsyl x_atCong (opsSym (anwl anrr))) @ mEqTrd
					(Lmpd (sylc (!! lit_get i b h) (anwl anrr) anrr) (La1i (x_atRead s))) anrr)))
		(theorem F fxPlus ((A B C D E class) (h #"A = B") (j #"C = D") (k #"pAdd B D = E")) #"pAdd A C = E"
			'(Teqtr (pAddEq h j) k))
		(theorem F fxTimes ((A B C D E class) (h #"A = B") (j #"C = D") (k #"pMul B D = E")) #"pMul A C = E"
			'(Teqtr (pMulEq h j) k))
		(theorem F fxLt ((A B C D class) (h #"A = B") (j #"C = D") (k #"paLT B D")) #"paLT A C"
			'(bi2i (word_ltCongL h) (bi2i (ordLtCongR j) k)))))
