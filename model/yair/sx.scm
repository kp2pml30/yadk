# The dialect `sx` of YAIR (docs/spec/yair/core.yamd Y10): opaque references to immutable trees, a tree a tag and its fields,
# and a stack of call frames. Data types only, in SX; a transition per operation comes with the proofs. The terms are
# YAIR's (de Bruijn indices, a block's last parameter is index 0) with the operations and the types as parameters

(define-library (model yair sx)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair))
	(export sx-yair-sx lab-eq)
	(begin
		(define-sx sx-yair-sx (sx-cc-yair)
			# a block's name: function n's entry, a part of another block, the run's start and its end, the failure
			(define-type Lab (or ('lFn Nat) ('lSub Nat Lab) 'lStart 'lDone 'lAbort))
			(define-type (DTerm o e)
				(or ('dOp o (IrList Idx) (DTerm o e)) ('dEff e (IrList Idx) (DTerm o e)) ('dBr Idx (DTerm o e) (DTerm o e))
					('dJmp Idx (IrList Idx)) ('dExit Idx)))
			# the signature with the last parameter first, as in `block`
			(define-type (DBlock c y t) (or ('dBlock c (IrList y) t)))
			# a word, a reference, a code value taking parameters
			(define-type DTy (or ('dtWord Width) 'dtSx ('dtCode (IrList DTy))))
			# a closed tree: a tag and the spine of its fields, `tArg` or `tNil`
			(define-type Tree (or ('tNode Nat Tree) ('tArg Tree Tree) 'tNil))
			# `dBit`, `dWord`: constants; `dEq`: equality of 2 (bv 64); `dAddr`: a block's code value
			# `dLit T`: the tree T; `dCell t`: a new tree of tag t, its fields the arguments
			# `dTag`: the tag of a tree, a (bv 64); `dField i`: its field i, which it has
			# `dSlot i`: value i of the top frame; `dKont`: the top frame's return point, a (code sx)
			(define-type (SxOp c)
				(or ('dBit Nat) ('dWord Nat) 'dEq ('dAddr c (IrList DTy)) ('dLit Tree) ('dCell Nat) 'dTag ('dField Nat)
					('dSlot Nat) 'dKont))
			# `dPush L`: a new frame with the return point L, its values the arguments; `dDrop n`: the top frame, of n
			# values, goes
			(define-type (SxEff c) (or ('dPush c) ('dDrop Nat)))
			(define-fn (lab-eq (a Lab) (b Lab)) Bool (sx-equal? a b)))))
