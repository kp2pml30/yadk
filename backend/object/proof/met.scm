# The 2 theorems of an op in a let and a do: AT, that it is met with any text after it, by PF from PREMISE; and NAME, that at the
# lowered rest. ARGS are the name, the op and the rest
(define-library (backend object proof met)
	(import (owl toplevel) (core file))
	(export met-let met-do)
	(begin
		(define-syntax met-let
			(syntax-rules ()
				((met-let f name at binders premise args pf)
					(begin
						(theorem f at binders (string-append premise " -> obl_lets P D Q L " args) pf)
						(theorem f pub name binders (string-append premise " -> obl_sims P D Q L (sx_oLet " args ")") '(Lsyl obl_letsSims at))))))
		(define-syntax met-do
			(syntax-rules ()
				((met-do f name at binders premise args pf)
					(begin
						(theorem f at binders (string-append premise " -> obl_dos P D Q L " args) pf)
						(theorem f pub name binders (string-append premise " -> obl_sims P D Q L (sx_oDo " args ")") '(Lsyl obl_dosSims at))))))))
