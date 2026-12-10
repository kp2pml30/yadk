# Transpiled from R0.2b/machine/bridge.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b machine bridge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b machine core) F) R0.2b/machine/core:)
		(prefix (only (base R0.2b pairs succ) F) R0.2b/pairs/succ:))
	(export F)
	(begin
		(define F (unit "R0.2b/machine/bridge.mm1"))
		(import-unit F R0.2b/machine/core:F)
		(import-unit F R0.2b/pairs/succ:F)
		(theorem F mEval ((t set) (bound x set) (p (wff x)) (q wff) (h #"x =s t -> (p <-> q)"))
			#"(A. x (x =s t -> p)) <-> q"
			'(ibii (get @ syld Lmpcom (bi1d h)) (iald @ Lcom12 @ bi2d h)))
		(theorem F mBeta ((t set) (bound x set) (p (wff x)) (q wff) (h #"x =s t -> (p <-> q)"))
			#"t ec. {x | p} <-> q"
			'(bitr ax_clab (bitr (!! mEval y @ !! aleqd x @ imeq1d eqeq2) (mEval h))))
		(theorem F mMember ((i a set)) #"i ec. a <-> i es. a"
			'(!! mBeta x elemEq))
		(theorem F mSetEq ((i a set)) #"i = a <-> i =s a"
			'(bitr (!! aleqi j @ bieq mMember mMember) (ibii ax_ext (!! iald j @ ibid ax_9 (Lsyl ax_9 eqcom)))))
		(theorem F mEmptyBit ((i set)) #"i ec. mz <-> ~T."
			'(!! mBeta x @ La1i @ noteqi @ ibii (La1i tru) (La1i eqid)))
		(theorem F mNoBits ((i set)) #"~i ec. mz"
			'(mt (bi1i mEmptyBit) (notnot1 tru)))
		(theorem F pub mZeroBridge ((z set)) #"zEmpty z -> z = mz"
			'(!! iald i @ ibid (Lsyl absurd @ Lsyl (con3 @ bi1i mMember) eal) (La1i @ absurd mNoBits)))
		(theorem F oreqd ((G a b c d wff) (h #"G -> (a <-> b)") (k #"G -> (c <-> d)"))
			#"G -> (a \/ c <-> b \/ d)"
			'(bitrd (oreq1d h) (oreq2d k)))
		(theorem F mSuccBit ((i a set)) #"i ec. ms a <-> (i es. a \/ i =s a)"
			'(!! mBeta x @ oreqd (bitrd (La1i mMember) elemEq) (bitrd (La1i mSetEq) eqeq1)))
		(theorem F pub mSuccBridge ((a b set)) #"zSucc a b -> b = ms a"
			'(!! iald i @ bitrd (La1i mMember) @ bitr4d eal (La1i mSuccBit)))
		(theorem F mAbsCond ((G wff) (bound x set) (p q (wff x)) (h #"G -> (p <-> q)"))
			#"G -> {x | p} = {x | q}"
			'(!! iald y @ bitr4d (bitrd (La1i ax_clab) (!! aleqd z @ imeq2d @ !! aleqd x @ imeq2d h))
				(La1i ax_clab)))
		(theorem F mSuccEqd ((G wff) (A B class) (h #"G -> A = B")) #"G -> ms A = ms B"
			'(!! mAbsCond x @ oreqd (Lsyl (!! eal x) h) (!! aleqd y @ bieq2d @ Lsyl (!! eal y) h)))
		(theorem F mEqTrd ((G wff) (A B C class) (h #"G -> A = B") (k #"G -> B = C")) #"G -> A = C"
			'(!! iald x @ bitrd (Lsyl (!! eal x) h) (Lsyl (!! eal x) k)))
		(def F mNZ ((A class) (dummy x set)) wff #"E. x (zNat x /\ x = A)")
		(theorem F pub mNZZero () #"mNZ mz"
			'(!! eximi z (iand naturalZero mZeroBridge) emptySet))
		(theorem F mWitness ((bound a b set) (A class))
			#"zSucc a b -> (zNat a /\ a = A) -> (zNat b /\ b = ms A)"
			'(exp @ iand (sylc naturalStep anl anrl) (mEqTrd (Lsyl mSuccBridge anl) (mSuccEqd anrr))))
		(theorem F pub mNZSucc ((A class)) #"mNZ A -> mNZ (ms A)"
			'(!! eex a @ mpi (!! successorExists b) @ !! eximd b @ Lcom12 mWitness))))
