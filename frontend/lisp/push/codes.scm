# The induction over the codes of the pushing
(define-library (frontend lisp push codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp push words) F) frontend/lisp/push/words:)
		(prefix (only (frontend lisp push eqs) F) frontend/lisp/push/eqs:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/codes"))
		(import-unit F frontend/lisp/push/words:F)
		(import-unit F frontend/lisp/push/eqs:F)
		(def F lpc_in ((D N B class)) wff #"pNat B /\ (~ paLT B (natv N) /\ paLT B (pAdd (natv N) (natv (lps_size D))))")
		(def F lpc_within ((U D N class) (dummy b w set)) wff #"A. b A. w (pr b w e. U -> lpc_in D N b)")
		(def F lpc_agrees ((M U D N class) (dummy b w set)) wff #"A. b A. w (lpc_in D N b -> (pr b w e. M <-> pr b w e. U))")
		(def F lpc_here ((P M U D N B S Z class) (dummy b set)) wff
			#"(lpc_agrees M U D N /\ A. b (b ec. lpd_prog B -> b ec. P)) /\ lpn_scope M S Z")
		(def F lpc_lambdas ((P M U class) (dummy b u n q e s j set)) wff
			#"A. b A. u (pr b u e. U -> lpr_only M b u /\ E. n E. q E. e E. s E. j ((u = lpr_lambda n q e s /\ lpg_arity q n) /\ (pr b (pr lpd_body j) e. P /\ lpg_expr P M e (lpr_args q s) mz u1 u2 j)))")
		(def F lpc_namesRule ((dummy i y l a x set)) class
			#"relationClass i y (y = pr mz sx_Nil \/ E. l E. a E. x ((pr l a e. i /\ sx_isNat x) /\ y = pr (pr l (natv x)) (list_append a (sx_Cons x sx_Nil))))")
		(def F lpc_names ((L A class)) wff #"sx_ind lpc_namesRule (pr L A)")
		(def F lpc_isLambda ((D class) (dummy a r set)) wff #"E. a E. r (D = sx_ldPair a r /\ lps_word a = sx_lwLambda)")
		(def F lpc_expr ((D S G K F N T B class) (dummy c e z u m p set)) wff
			#"E. e ((A. c (lpn_binds S c -> lt_expr c (lpd_datum D) e) /\ (lt_isLam e -> lpc_isLambda D)) /\ A. z E. u (lpc_within u D N /\ A. m A. p (lpc_here p m u D N B S z -> lpc_lambdas p m u /\ lpg_expr p m e z (natv G) (natv K) (natv F) (lpd_term T))))")
		(def F lpc_rest ((L D S G K F N T B class) (dummy c e z u m p l set)) wff
			#"E. e (A. c (lpn_binds S c -> sx_ind lt_exprRule (lt_isA c (lpd_datum D) e)) /\ A. z E. u (lpc_within u D N /\ A. m A. p (lpc_here p m u D N B S z -> lpc_lambdas p m u /\ A. l (lpc_names l L -> lpg_spine p m e z (natv G) (natv K) (natv F) l (lpd_term T)))))")
		(def F lpc_forms ((D S G K F N T B class) (dummy c e z u m p set)) wff
			#"E. e (A. c (lpn_binds S c -> sx_ind lt_formsRule (pr c (pr (lpd_datum D) e))) /\ A. z E. u (lpc_within u D N /\ A. m A. p (lpc_here p m u D N B S z /\ lpn_sys m S z -> lpc_lambdas p m u /\ lpg_expr p m e z (natv G) (natv K) (natv F) (lpd_term T))))")
		(def F lpc_group ((H D S N L B class) (dummy c t z u m p set)) wff
			#"E. t ((A. c (lpn_binds S c -> sx_ind lt_exprRule (lt_isR c (lpd_datum D) t)) /\ lpn_keys H t) /\ A. z E. u ((lpc_within u D N /\ A. m (lpc_agrees m u D N -> lpn_group m H (lpd_lams L) t z)) /\ A. m A. p (lpc_here p m u D N B S z -> lpc_lambdas p m u)))")
		(def F lpc_good ((D class) (dummy s g k f n t b l h set)) wff
			#"A. s A. g A. k A. f A. n A. t A. b (lpn_isScope s /\ ((sx_isNat g /\ sx_isNat k) /\ (sx_isNat f /\ sx_isNat n)) -> ((lps_code sx_lmExpr D s g k f n = sx_lCode t b -> lpc_expr D s g k f n t b) /\ A. l (sx_isList sxt_Nat l /\ lps_code (sx_lmRest l) D s g k f n = sx_lCode t b -> lpc_rest l D s g k f n t b)) /\ ((lps_code sx_lmForms D s g k f n = sx_lCode t b -> lpc_forms D s g k f n t b) /\ A. h (lps_names (lps_firsts D) sx_Nil = sx_Some h /\ lps_code sx_lmGroup D s g k f n = sx_lLams t b -> lpc_group h D s n t b)))")
		(theorem F pub lpc_codes ((D class)) #"sx_isLDatum D -> lpc_good D" 'Lid)
		(theorem F pub lpc_only ((M D S G K F N T B class))
			#"(sx_isLMode M /\ sx_isLDatum D) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N))) -> lps_code M D S G K F N = sx_lCode T B \/ lps_code M D S G K F N = sx_lLams T B -> lpg_only (lpd_prog B) /\ lpc_within (lpd_prog B) D N"
			'Lid)
		(theorem F pub lpc_program ((D Q class) (bound e set))
			#"sx_isLDatum D -> lps_push D = sx_Some Q -> E. e (lt_forms (lpd_datum D) e /\ lpg_program (lpd_prog Q) e)" 'Lid)))
