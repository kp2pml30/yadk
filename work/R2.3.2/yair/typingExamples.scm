# Transpiled once from R2.3.2/yair/typingExamples.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair typingExamples)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair typing) F) R2.3.2/yair/typing:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/typingExamples"))
		(import-unit F R2.3.2/yair/typing:F)
		# A table element carries the destination signature, not just a generic code tag
		(theorem F pub typing_tableCall ((W class))
			#"tyValidated (tyIndirect (tyGet W (tyCodeTag (tyCons (tyWord W) tyNil)) (tyTable W (tyCodeTag (tyCons (tyWord W) tyNil))) (tyWord W)) (tyCons (tyWord W) tyNil))"
			'(tyValidI @ tyGetI eqcid eqcid))
		(theorem F pub typing_boundAdd ((W class))
			#"tyValidated (tyBind (tyAdd W (tyWord W) (tyWord W)) (tyExit (tyConst c1)))"
			'(tyValidI @ iani (tyProduced (tyGateI (iani eqcid eqcid))) (tyValidI eqcid)))
		(theorem F pub typing_setAndCall ((W class))
			#"tyValidated (tySet W (tyCodeTag (tyCons (tyWord W) tyNil)) (tyTable W (tyCodeTag (tyCons (tyWord W) tyNil))) (tyWord W) (tyAddr (tyCons (tyWord W) tyNil)) (tyIndirect (tyGet W (tyCodeTag (tyCons (tyWord W) tyNil)) (tyTable W (tyCodeTag (tyCons (tyWord W) tyNil))) (tyWord W)) (tyCons (tyWord W) tyNil)))"
			'(tyValidI @ iani (iani (iani eqcid eqcid) eqcid) typing_tableCall))))
