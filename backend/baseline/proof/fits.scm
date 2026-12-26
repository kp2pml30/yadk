# What the ELF needs of the blocks that it shows, and the items don't say
(define-library (backend baseline proof fits)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend baseline proof shows) F) backend/baseline/proof/shows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/fits"))
		(import-unit F backend/baseline/proof/shows:F)
		(def F blt_fits ((X class) (dummy b i x h set)) wff
			(string-append #"E. b ((sx_isList sxt_BBlock b /\ (ab_start b = sx_True /\ ab_fits_all b (list_len b) = sx_True)) /\ "
				#"A. i A. x (pr i x e. X <-> E. h (pr i h e. sxd_elems b /\ x = pr (sx_arg1 h) (sx_arg2 h))))"))))
