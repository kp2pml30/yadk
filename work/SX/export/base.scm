# What the exported declarations stand on: the encoding (SX enc ind) and the lemmas the export's
# proofs use
(define-library (SX export base)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX enc ind) F) SX/enc/ind:))
	(export F)
	(begin
		(define F (unit "SX/export/base"))
		(import-unit F SX/enc/ind:F)
		(theorem F pub sxx_elSet ((A B class)) #"A e. B -> ws_isSet A"
			'(!! eximi x anl))
		(theorem F pub sxx_elI ((a set) (T class) (bound w set)) #"a ec. T -> a e. T"
			'(Lsyl (bi2i (!! df_clel w)) (!! put w (exp (iand (Lsyl (bi2i mSetEq) anl) (mpbird (Lsyl ws_elCong anl) anr))))))))
