# Programs of the bottom subset (machine.mm0) as SX data. A name and a constant is a Nat, a program the list of its
# blocks, block i named i. The constructors take the operands of the definitions of int, mem_raw, code_ptr and linux_amd64
# in their order. `bAdd`, `bSub`, `bMul`, `bShl`, `bShlBy`, `bLshrBy`, `bAshrBy`, `bAshr`, `bLts`, `bDivs` and `bRems` have the
# width of their operands first, which the model finds in the types

(define-library (model yair bottom syntax)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export sx-yair-bottom)
	(begin
		(define-sx sx-yair-bottom (sx-cc-base)
			# `yb_bv N`; `yb_code S`
			(define-type BTy (or ('bBv Nat) ('bCodeOf (List BTy))))
			(define-type BOp
				(or ('bConst Nat Nat) ('bAddr Nat)
					('bAdd Nat Nat Nat) ('bSub Nat Nat Nat) ('bEq Nat Nat) ('bLtu Nat Nat)
					('bZext Nat Nat) ('bTrunc Nat Nat) ('bShl Nat Nat Nat) ('bLshr Nat Nat)
					('bMul Nat Nat Nat) ('bDivu Nat Nat) ('bRemu Nat Nat)
					('bAnd Nat Nat) ('bOr Nat Nat) ('bXor Nat Nat)
					('bShlBy Nat Nat Nat) ('bLshrBy Nat Nat Nat) ('bAshrBy Nat Nat Nat) ('bAshr Nat Nat Nat)
					('bLts Nat Nat Nat) ('bSext Nat Nat) ('bDivs Nat Nat Nat) ('bRems Nat Nat Nat)
					('bWord Nat) ('bCode (List BTy) Nat)
					('bLoad Nat Nat) ('bStore Nat Nat Nat) ('bForget Nat Nat)
					('bRead Nat Nat Nat) ('bWrite Nat Nat Nat) ('bMmap Nat)
					('bFdRead Nat Nat Nat) ('bFdWrite Nat Nat Nat)
					('bAsk Nat Nat Nat Nat Nat) ('bList Nat Nat Nat)))
			# the arguments X1, X2, ... of a jump go to the positions 1, 2, ...: no block has a parameter at position 0
			(define-type BTerm
				(or ('bLet Nat BOp BTerm) ('bDo BOp BTerm) ('bBranch Nat BTerm BTerm) ('bJump Nat (List Nat)) ('bJumpInd Nat (List Nat))
					('bExit Nat)))
			# the types of the positions 1, 2, ... and the body
			(define-type BBlock (or ('bBlock (List BTy) BTerm))))))
