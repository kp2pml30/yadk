# A program of SX functions as SX data, the input of the baseline compiler; machine.mm0 has its meaning. Variables,
# constructors and functions are numbers, function parameters are specialized away, a numeral is its constructors, `if` is a
# match, and the alternatives of an `or` pattern are rows with 1 body

(define-library (frontend sx source syntax)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export sx-source)
	(begin
		(define-sx sx-source (sx-cc-base)
			# the fields of a `pCon` are a spine of `pArg` ending in `pNil`
			(define-type SPat (or 'pAny ('pVar Nat) ('pCon Nat SPat) 'pNil ('pArg SPat SPat)))
			# `row P J`: a value that matches P goes to body J
			(define-type SRow (or ('row SPat Nat)))
			# the arguments of an `eCon` and an `eCall` and the bodies of an `eMatch` are spines of `eArg` ending in `eNil`
			(define-type SExp
				(or ('eVar Nat) ('eLet Nat SExp SExp) ('eCon Nat SExp) ('eCall Nat SExp) ('eMatch SExp (List SRow) SExp)
					'eNil ('eArg SExp SExp)))
			# the parameters, a spine, and the body. A program is its functions, function 0 its main, from octets to a result
			(define-type SFun (or ('fun SPat SExp))))))
