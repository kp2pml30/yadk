# Copied from R3.4a/a64fwdBank.scm; this is the source
(define-library (backend amd64 forward base a64fwdBank)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward base a64fwdISA) F) backend/amd64/forward/base/a64fwdISA:)
		(prefix (only (backend amd64 forward base a64fwdISA) xic-tab) a64fwdISA:)
		(only (backend amd64 block xiLib) xic-w))
	(export F)
	(begin
		(define F (unit "backend/amd64/forward/base/a64fwdBank"))
		# a64fwdISA's table, the last in the import closure
		(define xic-tab a64fwdISA:xic-tab)
		(import-unit F backend/amd64/forward/base/a64fwdISA:F)
		(theorem F a64f_putElt ((R J V class) (z set) (bound i b set))
			#"z ec. x_put R J V <-> E. i E. b (zOp i b z /\ ((i = J /\ b = V) \/ (~ i = J /\ bytes_at R i b)))"
			'(!! mBeta aux1 @ !! exeqd i @ !! exeqd b @ aneq1d opCongP))
		(theorem F a64f_pairHit ((i b j v z p set)) #"zOp i b z -> (i = j /\ b = v) -> zOp j v p -> z =s p"
			'(exp @ exp @ sylc opUnique
				(mpbid (Lsyl opCongB (Lsyl (bi1i mSetEq) (Lsyl anr anlr)))
					(mpbid (Lsyl opCongA (Lsyl (bi1i mSetEq) (Lsyl anl anlr))) anll)) anr))
		(theorem F a64f_inside ((r j v p q set) (bound z set))
			#"zOp j v p -> zInsert r p q -> A. z (z ec. x_put r j v -> z es. q)"
			'(exp @ !! iald z @ syl5 (bi1i (!! a64f_putElt i b)) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @
				exp @ mpbird (Lsyl insertAt anlr) @ Lmpd anrr @ eord
				(exp @ orrd @ Lmpd (Lsyl anll anl) (Lmpd anr (Lsyl a64f_pairHit (Lsyl anrl anl))))
				(exp @ orld @ mpbid (La1i mMember) @ sylc bsAtMember (Lsyl anrl anl) anrr)))
		(theorem F a64f_putS ((r j v set)) #"ir_isSet (x_put r j v)"
			'(!! eex p
				(!! eex q (Lcom12 @ exp @ Lsyl (!! bsSep aux1 aux2) (sylc a64f_inside anl anr)) (!! insertExists q))
				(!! orderedPairExists p)))
		(theorem F pub a64f_bankSet ((R J V class))
			#"ir_isSet R -> ir_isSet J -> ir_isSet V -> ir_isSet (x_put R J V)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind (xic-w xic-tab '(ir_isSet (x_put (cv r) (cv j) (cv v))) '((r anll) (j anlr) (v anr)))
						(lambda (%u1)
							(tac-return
								`(!! eex r @ Lcom12 @ !! eex j @ Lcom12 @ exp @ Lcom12 @ !! eex v @ Lcom12 @ exp @ mpbid ,%u1 (La1i a64f_putS))))))))))
