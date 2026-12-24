# The 2 theorems of an op in a let and a do: AT, that it is met with any text after it, by the proof PF from PREMISE; and the public
# NAME, that at the lowered rest. ARGS are the name, the op and the rest
(define-library (backend object proof met)
	(import (owl toplevel) (only (core form) assert-text))
	(export met-let met-do)
	(begin
		(define (add-theorem f name vis binders stmt pf)
			(put f 'decls (cons (list 'theorem name vis (assert-text "theorem" name binders stmt) (cons pf binders)) (get f 'decls '()))))
		(define (add-met f name at binders premise args pf op head by)
			(add-theorem (add-theorem f at 'local binders (string-append premise " -> " op " P D Q L " args) pf)
				name 'pub binders (string-append premise " -> obl_sims P D Q L (" head " " args ")") (list 'Lsyl by at)))
		(define-syntax met-let
			(syntax-rules ()
				((met-let f name at binders premise args pf)
					(define f (add-met f 'name 'at 'binders premise args pf "obl_lets" "sx_oLet" 'obl_letsSims)))))
		(define-syntax met-do
			(syntax-rules ()
				((met-do f name at binders premise args pf)
					(define f (add-met f 'name 'at 'binders premise args pf "obl_dos" "sx_oDo" 'obl_dosSims)))))))
