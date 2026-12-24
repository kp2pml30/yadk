# What is to be proved of each body of the program but a `ref_new`
(define-library (backend collector proof sims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/sims"))
		(import-unit F backend/collector/proof/state:F)
		(define str string-append)
		(def F cgm_meets ((P D Q R class) (a b set) (dummy e c d set)) wff (str #"~ run_ub (yb_step P D) a /\ "
			#"A. e A. c (pr a (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) R))"))
		(def F cgm_at ((R Y L E class) (dummy a z set)) class "relationClass a z (cgm_states R Y L E a z)")
		(def F cgm_sims ((P D Q R Y L S class) (dummy w a z e m t i n g v p q r set)) wff (str
			"A. w A. a A. z A. e A. m A. t A. i A. n A. g A. v A. p A. q A. r ("
				#"((obl_inBody S e g /\ cg_fits (sx_arg2 Y) S = sx_True) /\ "
					#"((obl_store m n i L v p q /\ obl_env L v g t p q) /\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)) /\ "
				#"(a = yb_state m t (sxd_term (cg_term Y S e)) /\ z = yo_state i n g (yod_term S)) -> "
					"pr z r e. yo_step Q -> cgm_meets P D Q (cgm_at R Y L w) a z)"))
		))
