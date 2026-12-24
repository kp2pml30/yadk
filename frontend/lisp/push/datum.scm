# The data of the pushing: the datums of a text, and the blocks of `../dialect/machine.mm0` that are made of them

(define-library (frontend lisp push datum)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export lisp-datum)
	(begin
		(define-sx lisp-datum (sx-cc-base)
			# a name is its code points, bytes their octets; `(ldNeg N)` is -1 - N, and `(ldTyped N X)` is X of the type with the name N
			(define-type LDatum
				(or 'ldNil 'ldTrue 'ldFalse ('ldInt Nat) ('ldNeg Nat) ('ldSym (List Nat)) ('ldBytes (List Nat)) ('ldTyped (List Nat) LDatum)
					('ldPair LDatum LDatum)))
			# a datum, or a primitive by its number in primitives.mm0
			(define-type LConst (or ('lvDatum LDatum) ('lvPrim Nat)))
			# how many arguments a lambda takes, and whether any others too
			(define-type LCount (or ('lCount Bool Nat)))
			# a lambda, by the block of its body
			(define-type LLam (or ('lLam LCount Nat)))
			# in the order of the dialect. A frame saves the names of its list as the parameters 1, 2, ... of its block
			(define-type LOp
				(or ('loConst LConst) ('loVar Nat Nat Nat) ('loClosure LCount Nat Nat) ('loRec (List LLam) Nat) ('loFrame Nat (List Nat))
					('loIsFalse Nat)))
			(define-type LTerm (or ('ltLet Nat LOp LTerm) ('ltBranch Nat LTerm LTerm) ('ltReturn Nat Nat) ('ltApply Nat (List Nat) Nat)))
			# the first field is the block's number. The body of a lambda, whose parameters are an environment and a continuation; what
			# goes on with a value, whose parameters are the value, an environment, a continuation and a value for each of the list
			(define-type LBlock (or ('lbBody Nat LTerm) ('lbRest Nat (List Nat) LTerm))))))
