# What `apply` needs of the primitives
(define-library (frontend lisp lower proof prims)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp lower proof joined) F) frontend/lisp/lower/proof/joined:)
		(prefix (only (frontend lisp lower proof primitive) F) frontend/lisp/lower/proof/primitive:)
		(prefix (only (frontend lisp lower proof octet-count) F) frontend/lisp/lower/proof/octet-count:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/prims"))
		(import-unit F frontend/lisp/lower/proof/joined:F)
		(import-unit F frontend/lisp/lower/proof/primitive:F)
		(import-unit F frontend/lisp/lower/proof/octet-count:F)
		(theorem F pub lz_listsHold ((U I T P Y C L W class)) #"lz_ready U I T P Y C L W -> lz_lists U I T P Y C L W"
			'(!! lz_listsFrom h m s z x v k c i y u (!! lz_ofList y u xSetS xSetS xSetS xSetS)))
		(theorem F lzPrimsAll ((U I T P Y C L O D class))
			#"(lz_ready U I T P Y C L (ll_step lp_table O D) /\ (lz_texts U I T P Y C L (ll_step lp_table O D) /\ lz_lists U I T P Y C L (ll_step lp_table O D))) /\ lz_linked Y C L -> lz_prims U I T P Y C L"
			'(!! lz_primsFrom h j m z x a k e r n s lz_primitive))
		(theorem F pub lz_primsHold ((U I T P Y C L O D class))
			#"(lz_ready U I T P Y C L (ll_step lp_table O D) /\ lz_texts U I T P Y C L (ll_step lp_table O D)) /\ lz_linked Y C L -> lz_prims U I T P Y C L"
			'(Lsyl lzPrimsAll (iand (iand (Lsyl anl anl) (iand (Lsyl anr anl) (Lsyl lz_listsHold (Lsyl anl anl)))) anr)))
))
