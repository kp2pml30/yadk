# Transpiled once from R3.2.2/stage/R2.1.1/shared.mm1 at eb542aff0297; this is the source
(define-library (model amd64 shared)
	(import (owl toplevel)
		(core file)
		(prefix (only (model amd64 sequence) F) model/amd64/sequence:)
		(prefix (only (model amd64 address) F) model/amd64/address:))
	(export F)
	(begin
		(define F (unit "model/amd64/shared"))
		(import-unit F model/amd64/sequence:F)
		(import-unit F model/amd64/address:F)
		(def F x_byte ((M A class)) class #"x_at M (x_offset A)")
		(def F x_rx ((M A class)) wff #"x_addr (x_offset A) = A /\ paLT (x_offset A) (x_len M)")
		(theorem F pub x_atMapped ((M I class)) #"pNat I -> x_byte M (x_addr I) = x_at M I"
			'(Lsyl x_atCong x_offsetAddr))
		(theorem F pub x_mapped ((M I class)) #"pNat I -> paLT I (x_len M) -> x_rx M (x_addr I)"
			'(exp @ iand (Lsyl Taddeq2 (Lsyl x_offsetAddr anl))
				(mpbird (Lsyl word_ltCongL (Lsyl x_offsetAddr anl)) anr)))))
