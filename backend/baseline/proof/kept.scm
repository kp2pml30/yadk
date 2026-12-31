# What no block writes, and what only few do: the definitions of `record-forms.scm`
(define-library (backend baseline proof kept)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof formulas) add-decls decls-text)
		(only (backend baseline proof number-proofs) num)
		(backend baseline proof record-forms)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/kept"))
		(import-unit F backend/baseline/proof/invariant:F)
		(define (definition t body) (list 'def (car t) 'pub (def-text (car t) (list (append (map (λ (x) (if (symbol? x) x (caddr x))) (cdr t)) '(class))) 'wff (term->text body)) #false))
		(define F
			(add-decls F
				(list (definition (tables-term 'N) (tables-body 'N)) (definition (records-term 'N) (records-body 'N)) (definition (same-term 'N) (same-body 'N)) (definition '(yj_rows L M A) rows-body))))

		(theorem F yv_alike_self0 ((Q wff) (M P J class) (bound r set)) #"Q → yv_alike M M P J"
			(proof (e #"yw_get M r = yw_get M r" mEqId) (a #"∀ r (yv_inside r u8 P J → yw_get M r = yw_get M r)" (!! ax_gen r (by taut e))) (La1i a)))
		(theorem F pub yv_alike_self ((Q wff) (M P J class)) #"Q → yv_alike M M P J" (proof (!! yv_alike_self0 r)))
		(theorem F pub yj_tables_self ((Q wff) (M A class)) #"Q → yj_tables M M A" (proof (iand yv_alike_self (iand yv_alike_self (iand yv_alike_self yv_alike_self)))))
		(theorem F pub yj_same_self ((Q wff) (M A Opens Out class)) #"Q → yj_same M M A Opens Out"
			(proof
				(e1 #"Q → yj_tables M M A" yj_tables_self)
				(e2 #"Q → yj_records M M A Opens Out" (iand (La1i mEqId) (iand (La1i mEqId) yv_alike_self)))
				(iand e1 e2)))
		(theorem F pub yj_tables_then ((Q wff) (L M N A class) (h #"Q → yj_tables L M A") (k #"Q → yj_tables M N A")) #"Q → yj_tables L N A"
			(proof
				(iand (yv_alike_then (anld h) (anld k))
					(iand (yv_alike_then (anld (anrd h)) (anld (anrd k)))
						(iand (yv_alike_then (anld (anrd (anrd h))) (anld (anrd (anrd k)))) (yv_alike_then (anrd (anrd (anrd h))) (anrd (anrd (anrd k)))))))))
		(define mm0 (decls-text F '("invariant.mm0") "Written by `../tests/safe.sh`: `yj_tables`, the parts of the arena that are only read; `yj_records`, the open branches and the changes; `yj_rows`, the table `rows`"))
))
