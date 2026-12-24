# What the pushing knows of names
(define-library (frontend lisp push words)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp push good) F) frontend/lisp/push/good:)
		(prefix (only (frontend lisp push export push) F) frontend/lisp/push/export/push:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/words"))
		(import-unit F frontend/lisp/push/good:F)
		(import-unit F frontend/lisp/push/export/push:F)
		(def F lpn_isScope ((S class)) wff #"sx_isList (sxt_List (sxt_Option (sxt_List sxt_Nat))) S")
		(def F lpn_name ((W class)) class #"lp_sym (lpd_chars W)")
		(def F lpn_binds ((S T class) (dummy w set)) wff #"A. w (sx_isList sxt_Nat w -> (lps_place w S sx_Z = sx_lpNone <-> ~ lpn_name w e. T))")
		(def F lpn_scope ((M S Z class) (dummy w i j set)) wff
			#"A. w A. i A. j (sx_isList sxt_Nat w /\ lps_place w S sx_Z = sx_lpAt i j -> lpg_var M Z (lpn_name w) (natv i) (natv j))")
		(def F lpn_sys ((M S Z class)) wff #"~ S = sx_Nil /\ lpg_var M Z mz (natv (nat_pred (list_len S))) mz")
		(theorem F pub lpn_none ((bound m set)) #"lpn_binds sx_Nil mz /\ A. m lpn_scope m sx_Nil mz" 'Lid)
		(theorem F pub lpn_unnamed ((S T class) (bound x m z set))
			#"(lpn_isScope S /\ ~ lt_isSymbol x) /\ lpn_binds S T -> lpn_binds (sx_Cons (sx_Cons sx_None sx_Nil) S) T /\ A. m A. z ((lpn_scope m S z -> lpn_scope m (sx_Cons (sx_Cons sx_None sx_Nil) S) (lpr_args (lm_qArg x lm_qEnd) z)) /\ (~ x = mz /\ lpn_sys m S z -> lpn_sys m (sx_Cons (sx_Cons sx_None sx_Nil) S) (lpr_args (lm_qArg x lm_qEnd) z)))"
			'Lid)
		(theorem F pub lpn_sysFirst ((M class)) #"lpn_sys M (sx_Cons (sx_Cons sx_None sx_Nil) sx_Nil) (lpr_args (lm_qArg mz lm_qEnd) mz)" 'Lid)
		(theorem F pub lpn_word ((D class))
			#"sx_isLDatum D -> (lps_word D = sx_lwNone <-> ~ lt_keyword (lpd_datum D)) /\ (((lps_word D = sx_lwQuote <-> lpd_datum D = lr_quote) /\ (lps_word D = sx_lwIf <-> lpd_datum D = lt_if)) /\ (((lps_word D = sx_lwLambda <-> lpd_datum D = lt_lambda) /\ (lps_word D = sx_lwLetrec <-> lpd_datum D = lt_letrec)) /\ ((lps_word D = sx_lwDefine <-> lpd_datum D = lt_define) /\ (lps_word D = sx_lwRecord <-> lpd_datum D = lt_recordType))))"
			'Lid)
		(theorem F pub lpn_params ((D L class) (bound q t m s z c set))
			#"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> E. q E. t ((lt_params (lpd_datum D) q t /\ lpg_arity q (natv (list_len L))) /\ A. s (lpn_isScope s -> A. c (lpn_binds s c -> lpn_binds (sx_Cons L s) (lt_both c t)) /\ A. m A. z ((lpn_scope m s z -> lpn_scope m (sx_Cons L s) (lpr_args q z)) /\ (lpn_sys m s z -> lpn_sys m (sx_Cons L s) (lpr_args q z)))))"
			'Lid)
		(theorem F pub lpn_namesInv ((D L class) (bound w r k set))
			#"sx_isLDatum D /\ lps_names D sx_Nil = sx_Some L -> D = sx_ldNil /\ L = sx_Nil \/ E. w E. r E. k ((D = sx_ldPair (sx_ldSym w) r /\ L = sx_Cons (sx_Some w) k) /\ ((sx_isList sxt_Nat w /\ lt_free (lpn_name w)) /\ (lps_names r sx_Nil = sx_Some k /\ lps_index w k sx_Z = sx_None)))"
			'Lid)
		(def F lpn_keys ((L T class) (dummy w set)) wff #"A. w (sx_isList sxt_Nat w -> (lps_index w L sx_Z = sx_None <-> ~ lpn_name w e. lt_names T))")
		(theorem F pub lpn_groupBinds ((S L C T class))
			#"(lpn_isScope S /\ sx_isList (sxt_Option (sxt_List sxt_Nat)) L) /\ (lpn_keys L T /\ lpn_binds S C) -> lpn_binds (sx_Cons L S) (lt_both C (lt_names T))"
			'Lid)
		(def F lpn_group ((M L R T Z class) (dummy w j n b q e k i set)) wff
			#"A. w A. j (sx_isList sxt_Nat w /\ lps_index w L sx_Z = sx_Some j -> E. n E. b E. q E. e (A. k (pr (natv j) k e. R <-> k = pr n b) /\ (A. k (pr (lpn_name w) k e. T <-> k = pr q e) /\ lpr_only M b (lpr_lambda n q e Z)))) /\ A. i A. n A. b (pr i (pr n b) e. R -> E. q E. e lpr_only M b (lpr_lambda n q e Z))")
		(theorem F pub lpn_groupScope ((M S L class) (r t z set))
			#"(lpn_isScope S /\ sx_isList (sxt_Option (sxt_List sxt_Nat)) L) /\ ((lpn_keys L t /\ lpn_group M L r t (lpr_group r t z)) /\ lpn_scope M S z) -> lpn_scope M (sx_Cons L S) (lpr_group r t z)"
			'Lid)
		(theorem F pub lpn_simple ((D S G O class) (bound e m z c set))
			#"((sx_isLDatum D /\ lpn_isScope S) /\ sx_isNat G) /\ (lps_simple__p D = sx_True /\ lps_simple D S G = sx_Some O) -> E. e ((~ lt_isLam e /\ A. c (lpn_binds S c -> lt_expr c (lpd_datum D) e)) /\ A. m A. z (lpn_scope m S z -> lpg_op m z e (natv G) (lpd_op O)))"
			'Lid)))
