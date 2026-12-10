# Transpiled from R0.2b/word/ordinal/generic/lift.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b word ordinal generic lift)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b arithmetic arith) F) R0.2b/arithmetic/arith:)
		(prefix (only (base R0.2b machine bridge) F) R0.2b/machine/bridge:))
	(export F)
	(begin
		(define F (unit "R0.2b/word/ordinal/generic/lift.mm1"))
		(import-unit F R0.2b/arithmetic/arith:F)
		(import-unit F R0.2b/machine/bridge:F)
		(def F runP ((a set) (B C class) (dummy b c set)) wff #"E. b E. c ((b = B /\ c = C) /\ zPlus a b c)")
		(def F liftPlus ((A B C class) (dummy a set)) wff #"E. a (a = A /\ runP a B C)")
		(theorem F rIntro ((bound b c set) (a set) (B C class))
			#"((b = B /\ c = C) /\ zPlus a b c) -> runP a B C"
			'(Lsyl (!! iex b) (!! iex c)))
		(theorem F rZeroPick ((bound b c set) (a set) (A class))
			#"(a = A /\ zEmpty b) /\ c =s a -> runP a mz A"
			'(Lsyl (!! rIntro b c) @ iand
				(iand (Lsyl mZeroBridge anlr) (mEqTrd (Lsyl (bi2i mSetEq) anr) anll))
				(sylc (bi2d plusZero) anlr anr)))
		(theorem F rZeroAux ((bound b set) (a set) (A class)) #"a = A /\ zEmpty b -> runP a mz A"
			(fresh '(!! eex c (Lcom12 @ exp @ !! rZeroPick b c) (!! ax_6 c))))
		(theorem F rZero ((a set) (A class)) #"a = A -> runP a mz A"
			(fresh '(!! eex b (Lcom12 @ exp @ !! rZeroAux b) (!! emptySet b))))
		(theorem F plusNext ((bound b c d v set) (a set))
			#"zSucc b d -> (zPlus a b c /\ zSucc c v) -> zPlus a d v"
			'(exp @ sylc (bi2d @ !! plusSucc b d v c) anl (Lsyl (!! iex c) anr)))
		(theorem F rStepPick ((bound b c d v set) (a set) (B C class))
			#"zSucc b d -> zSucc c v -> ((b = B /\ c = C) /\ zPlus a b c) -> runP a (ms B) (ms C)"
			'(exp @ Lcom12 @ exp @ Lsyl (!! rIntro d v) @ iand
				(iand (mEqTrd (Lsyl mSuccBridge anrl) (mSuccEqd (anld anll)))
					(mEqTrd (Lsyl mSuccBridge anrr) (mSuccEqd (anrd anll))))
				(sylc (!! plusNext b c d v) anrl (iand anlr anrr))))
		(theorem F rStepOld ((bound b c set) (a set) (B C class))
			#"((b = B /\ c = C) /\ zPlus a b c) -> runP a (ms B) (ms C)"
			(fresh
				'(!! eex d (!! eex v (Lcom12 @ !! rStepPick b c d v) (!! successorExists v))
					(!! successorExists d))))
		(theorem F rNext ((a set) (B C class)) #"runP a B C -> runP a (ms B) (ms C)"
			(fresh '(!! eex b @ !! eex c @ !! rStepOld b c)))
		(theorem F rCong ((a set) (B C D class) (h #"C = D")) #"runP a B C -> runP a B D"
			(fresh '(!! eex b @ !! eex c @ Lsyl (!! rIntro b c) @ iand (iand anll (mEqTrd anlr (La1i h))) anr)))
		(theorem F pub liftZero ((A class)) #"mNZ A -> liftPlus A mz A"
			(fresh '(!! eex a @ Lsyl (!! iex a) @ iand anr (Lsyl rZero anr))))
		(theorem F pub liftNext ((A B C class)) #"liftPlus A B C -> liftPlus A (ms B) (ms C)"
			(fresh '(!! eex a @ Lsyl (!! iex a) @ iand anl (Lsyl rNext anr))))
		(theorem F pub liftCong ((A B C D class) (h #"C = D")) #"liftPlus A B C -> liftPlus A B D"
			(fresh '(!! eex a @ Lsyl (!! iex a) @ iand anl (Lsyl (rCong h) anr))))))
