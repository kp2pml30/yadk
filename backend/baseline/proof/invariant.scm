# What holds at the start of each block, as definitions made from the tables of shape.scm
(define-library (backend baseline proof invariant)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) invariant-defs decls-text)
		(core mm1)
		(prefix (only (backend baseline proof ops) F) backend/baseline/proof/ops:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/invariant"))
		(import-unit F backend/baseline/proof/ops:F)
		(define F (invariant-defs F))
		(theorem F pub yv_op_at ((Q wff) (X Y class) (e #"Q → X = Y") (h #"Q → yv_op X")) #"Q → yv_op Y" (proof (c #"X = Y → (yv_op X ↔ yv_op Y)" (by congr)) (by taut c e h)))
		(define mm0 (decls-text F '("ops.mm0") "Written by `../tests/safe.sh` from the tables of shape.scm: what holds at the start of each block"))))
