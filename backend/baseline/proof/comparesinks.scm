# The rows of `eq` and `ltu` as the induction takes them: `blr_sinkCompare` for each of the 2 ops
(define-library (backend baseline proof comparesinks)
	(import (owl toplevel)
		(core file)
		(only (core form) assert-text)
		(only (core mm1) with-dummies)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof comparehold) compare-most run-sets)
		(prefix (only (backend baseline proof comparehold) F) backend/baseline/proof/comparehold:))
	(export F compare-most)
	(begin
		(define F (unit "backend/baseline/proof/comparesinks"))
		(import-unit F backend/baseline/proof/comparehold:F)
		(define str string-append)
		(define same '(La1i mEqId))
		(define (add-public F name binders text proof)
			(put F 'decls (cons (list 'theorem name 'pub (assert-text "theorem" name binders text) (cons proof binders)) (get F 'decls '()))))

		# each row is (NAME OP TERM SIDE), where SIDE proves `blt_compares` of the op and its term
		(define F
			(fold (λ (F row)
				(let ((op (str "blc_op_" (cadr row))))
					(add-public F (car row)
						`((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Ni Cx Yx Zx Di Vi E X P L R N class) (b set) ,@run-sets (hNi "xSet Ni") (hDi "xSet Di") (hVi "xSet Vi"))
						(str #"blt_isName Cx /\ (blt_isName Yx /\ blt_isName Zx) -> blr_holds J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K (blt_put " op " Ni (natv Cx) (natv Yx) (natv Zx) Di Vi) E X Cx ("
							(caddr row) " Yx Zx) " (number-text compare-most) " bln_sink_compare P L R N b")
						(with-dummies (m p t) `(Lsyl (blr_sinkCompare ,@(map car run-sets) ,(num (offset (str "blc_op-" (cadr row)))) hNi hDi hVi) (iand Lid (,(cadddr row) (iand ,same ,same))))))))
				F '((blr_sinkEq "eq" "sx_bEq" orld) (blr_sinkLtu "ltu" "sx_bLtu" orrd))))
))
