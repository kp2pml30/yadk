# What the values of a target are to the roots of a collection
(define-library (backend collector proof rooted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof both) F) backend/collector/proof/both:)
		(prefix (only (backend collector proof envs) F) backend/collector/proof/envs:)
		(prefix (only (backend collector proof loads) F) backend/collector/proof/loads:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/rooted"))
		(import-unit F backend/collector/proof/both:F)
		(import-unit F backend/collector/proof/envs:F)
		(import-unit F backend/collector/proof/loads:F)
		(def F cgr_shown ((L A E H class) (dummy j v w set)) wff
			#"A. j A. v (pr j v e. E -> E. w (obl_val L A v w /\ pr j w e. H)) /\ A. j A. w (pr j w e. H -> E. v (obl_val L A v w /\ pr j v e. E))")
		(def F cgr_others ((L A E H class) (dummy j v x w set)) wff #"A. j A. v (pr j v e. E /\ ~ E. x v = pr yo_any x -> E. w (obl_val L A v w /\ pr j w e. H))")
		(def F cgr_rooted ((Z J F E class) (dummy j x k set)) wff #"A. j A. x A. k (pr j (pr yo_any x) e. E /\ pr j k e. F -> pr (pAdd J k) x e. Z)")
		(def F cgr_covers ((T F class) (dummy j t k set)) wff #"A. j A. t (pr j t e. T -> E. k pr j k e. F)")
		(def F cgr_inside ((O T K Q Y class) (dummy j t x set)) wff
			#"A. j A. t A. x ((pr j t e. T /\ t e. cgr_notAny) /\ pr j x e. K -> obl_within (pAdd O (pMul u8 x)) u8 Q Y)")
		))
