# The induction over the codes of the pushing
(define-library (frontend lisp push codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp push coded) F) frontend/lisp/push/coded:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/codes"))
		(import-unit F frontend/lisp/push/coded:F)
		(theorem F pub lpc_codes ((D class)) #"sx_isLDatum D -> lpc_good D" 'Lid)
		(theorem F pub lpc_only ((M D S G K F N T B class))
			#"(sx_isLMode M /\ sx_isLDatum D) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N))) -> lps_code M D S G K F N = sx_lCode T B \/ lps_code M D S G K F N = sx_lLams T B -> lpg_only (lpd_prog B) /\ lpc_within (lpd_prog B) D N"
			'Lid)
		(theorem F pub lpc_program ((D Q class) (bound e set))
			#"sx_isLDatum D -> lps_push D = sx_Some Q -> E. e (lt_forms (lpd_datum D) e /\ lpg_program (lpd_prog Q) e)" 'Lid)))
