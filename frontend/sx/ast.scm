# The input of the SX frontend: SX functions of a program (docs/spec/frontend/sx.yamd) with arguments, scrutinees and results
# that are variables, a function's parameters for functions specialized away. Variables, constructors and functions are
# numbers; a binder hides no variable in scope. Constructor 0 is 'False and 1 is 'True

(define-library (frontend sx ast)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx))
	(export sx-fs-ast)
	(begin
		(define-sx sx-fs-ast (sx-yair-sx)
			# `pVar y`: any value, bound to y; `pCon t PS`: constructor t with the fields PS, a spine of `pArg` and `pSkip`
			# ending in `pNil`, the fields after it of any value; `pArg y P PS`: a field, bound to y, that matches P; `pSkip PS`:
			# a field of any value; `pOr`: alternatives binding the same
			(define-type Pat (or 'pAny ('pVar Nat) ('pCon Nat Pat) ('pArg Nat Pat Pat) ('pSkip Pat) 'pNil ('pOr Pat Pat)))
			# `eVar x`; `eCall f XS`; `eEqual x y`: structural equality, a Bool; `eLet x E E`
			# `eCon x t XS E`, `eLit x T E`: E with x a new tree, a closed tree
			# `eMatch x P A B`: A if x matches P, else B; `eLast x P A`: A, x being known to match P
			# `eSame x y A B`: A if x and y have the same tag, else B
			(define-type Expr
				(or ('eVar Nat) ('eCall Nat (List Nat)) ('eEqual Nat Nat) ('eLet Nat Expr Expr)
					('eCon Nat Nat (List Nat) Expr) ('eLit Nat Tree Expr) ('eMatch Nat Pat Expr Expr) ('eLast Nat Pat Expr)
					('eSame Nat Nat Expr Expr)))
			# `fun XS E`
			(define-type Fun (or ('fun (List Nat) Expr)))
			# `prog NS FS`: the number of fields per constructor, the functions; function 0 has no parameter, a Bool
			(define-type Prog (or ('prog (List Nat) (List Fun)))))))
