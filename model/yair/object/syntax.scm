# Programs of YAIR with objects (machine.mm0) as SX data, as model/yair/bottom/syntax.scm has those of the bottom subset. The
# ops of `int`, `mem_raw` and `linux_amd64` are the bottom's own. There is no `code_ptr`

(define-library (model yair object syntax)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax))
	(export sx-yair-object)
	(begin
		(define-sx sx-yair-object (sx-yair-bottom)
			(define-type OTy (or ('oBv Nat) ('oCodeOf (List OTy)) 'oAny))
			(define-type OOp
				(or
					# an op of the bottom, but none of `code_ptr` and not `bAddr`
					('oB BOp) ('oAddr Nat)
					# to-any x; cast to `code` of these types; any-get-kind; any-eq; any-num-slots, any-num-octets
					('oToAny Nat) ('oCast (List OTy) Nat) ('oKind Nat) ('oSame Nat Nat) ('oSlots Nat) ('oOctets Nat)
					# slot i of x, y into it; k octets of x at i, y there
					('oGet Nat Nat) ('oSet Nat Nat Nat) ('oLoad Nat Nat Nat) ('oStore Nat Nat Nat Nat)
					'oEmpty))
			# `oNew r b l xs m ys`: ref_new of r slots and b octets, to block l with the object at position 1 and XS from 2 on, or
			# to block m with YS
			(define-type OTerm
				(or ('oLet Nat OOp OTerm) ('oDo OOp OTerm) ('oBranch Nat OTerm OTerm) ('oJump Nat (List Nat)) ('oJumpInd Nat (List Nat))
					('oExit Nat) ('oNew Nat Nat Nat (List Nat) Nat (List Nat))))
			(define-type OBlock (or ('oBlock (List OTy) OTerm))))))
