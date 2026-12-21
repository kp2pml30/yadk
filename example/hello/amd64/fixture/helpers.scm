# Transpiled once from R3.2.1/stage/R2.1.1/fixture/helpers.mm1 at 970aedb02225; this is the source
(define-library (example hello amd64 fixture helpers)
	(import (owl toplevel)
		(core file)
		(prefix (only (example hello amd64 loader loader) F) example/hello/amd64/loader/loader:)
		(prefix (only (logic bytes closure) F) logic/bytes/closure:)
		(prefix (only (logic bytes literal helpers) F) logic/bytes/literal/helpers:))
	(export F)
	(begin
		(define F (unit "example/hello/amd64/fixture/helpers"))
		(import-unit F example/hello/amd64/loader/loader:F)
		(import-unit F logic/bytes/closure:F)
		(import-unit F logic/bytes/literal/helpers:F)
		(theorem F fxRead
			((M N I V class) (s #"bytes_seq M N") (iN #"pNat I") (vN #"pNat V") (h #"lit_hit M I V"))
			#"x_at M I = V"
			'(ax_mp tru @ !! opsUseNat i (La1i iN) @ !! opsUseNat b (La1i vN) @ mEqTrd
				(Lsyl x_atCong (opsSym (anwl anrr))) @ mEqTrd
				(Lmpd (sylc (!! lit_get i b h) (anwl anrr) anrr) (La1i (x_atRead s))) anrr))
		(theorem F fxPlus ((A B C D E class) (h #"A = B") (j #"C = D") (k #"pAdd B D = E")) #"pAdd A C = E"
			'(Teqtr (pAddEq h j) k))
		(theorem F fxTimes ((A B C D E class) (h #"A = B") (j #"C = D") (k #"pMul B D = E")) #"pMul A C = E"
			'(Teqtr (pMulEq h j) k))
		(theorem F fxLt ((A B C D class) (h #"A = B") (j #"C = D") (k #"paLT B D")) #"paLT A C"
			'(bi2i (word_ltCongL h) (bi2i (ordLtCongR j) k)))))
