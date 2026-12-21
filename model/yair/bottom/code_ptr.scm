(define-library (model yair bottom code_ptr)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom value) F) model/yair/bottom/value:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/code_ptr"))
		(import-unit F model/yair/bottom/value:F)
		(def F yb_layout ((P L class) (dummy b c d e w set)) wff
			#"(A. b A. d (pr b d e. P -> E. w (pr b w e. L /\ word_below word_mod64 w))) /\ (A. b A. c A. d (pr b c e. L -> pr b d e. L -> c = d)) /\ A. b A. c A. w A. d A. e (pr b w e. L -> pr c w e. L -> pr b d e. P -> pr c e e. P -> d = e)")
		(def F yb_blockAt ((P L S W K class) (dummy b set)) wff #"E. b (pr b W e. L /\ pr b (pr S K) e. P)")
		(def F code_ptr_word ((A class)) class #"pr (Tb1 u1) (pr mz A)")
		(def F code_ptr_code ((S A class)) class #"pr (Tb1 u1) (pr u1 (pr S A))")
		(def F code_ptr_op ((P L F G V class) (dummy a s w k set)) wff
			#"E. a E. s E. w (F = code_ptr_word a /\ (yb_at G a (yb_code s) w /\ V = pr (yb_bv u40) w) \/ F = code_ptr_code s a /\ (yb_at G a (yb_bv u40) w /\ (E. k yb_blockAt P L s w k /\ V = pr (yb_code s) w)))")))
