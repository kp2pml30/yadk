# Transpiled from R1.2.1/literals/one.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 literals one)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes lookup) F) R1.2.1/bytes/lookup:)
		(prefix (only (hello R1.1.1 order order) F) R1.1.1/order/order:))
	(export F)
	(begin
		(define F (unit "R1.2.1/literals/one.mm1"))
		(import-unit F R1.2.1/bytes/lookup:F)
		(import-unit F R1.1.1/order/order:F)
		(theorem F lit_relPairs ((bound x y set) (P (wff x y)) (t set))
			#"t ec. relationClass x y P -> E. x E. y zOp x y t"
			'(Lsyl (!! eximi x @ !! eximi y anl) (bi1i (!! relationBit x y))))
		(theorem F lit_fin ((b set)) #"pNat b -> finiteNat b"
			(fresh '(!! eex x @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(theorem F lit_belowRep
			((G wff) (L M class) (b set) (n #"G -> pNat L") (l #"G -> paLT L M") (e #"G -> b = L"))
			#"G -> word_below M b"
			'(iand (Lsyl lit_fin @ mpbird (Lsyl bNatCong e) n) (mpbird (Lsyl word_ltCongL e) l)))
		(theorem F lit_zeroIndex ((i set)) #"word_below (ms mz) i -> i = mz"
			'(sylc ordLtOne (Lsyl indNatCv anl) anr))
		(theorem F lit_oneTotal ((L class) (i set) (bound b set))
			#"pNat L -> word_below (ms mz) i -> E. b bytes_at (bytes_one L) i b"
			'(exp @ Lmpd anl @ !! eximd b @ exp @ Lsyl (bi2i bytes_oneAt) @ iand (Lsyl lit_zeroIndex anlr)
				anrr))
		(theorem F lit_oneBound ((L class) (i b set))
			#"pNat L -> paLT L word_mod8 -> bytes_at (bytes_one L) i b -> word_below (ms mz) i /\ word_below word_mod8 b"
			'(exp @ exp @ iand
				(lit_belowRep (La1i pZeroNat) (La1i (ordLtSuccSelf pZeroNat))
					(Lsyl anl (Lsyl (bi1i bytes_oneAt) anr)))
				(lit_belowRep anll anlr (Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)))))
		(theorem F lit_oneUnique ((L class) (i b c set))
			#"bytes_at (bytes_one L) i b -> bytes_at (bytes_one L) i c -> b =s c"
			'(exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anr (Lsyl (bi1i bytes_oneAt) anl))
				(opsSym (Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)))))
		(theorem F pub bytes_oneSeqC ((L class))
			#"pNat L -> paLT L word_mod8 -> bytes_seq (bytes_one L) (ms mz)"
			(fresh
				'(exp @ iand
					(iand
						(iand (iand (La1i (pSuccNat pZeroNat)) (!! iald t @ La1i @ !! lit_relPairs i b))
							(!! iald i @ Lsyl (!! lit_oneTotal b) anl))
						(!! iald i @ !! iald b @ sylc lit_oneBound anl anr))
					(!! iald i @ !! iald b @ !! iald c @ La1i lit_oneUnique))))
		(theorem F pub bytes_oneSeq ((L class) (b set))
			#"word_below word_mod8 b -> b = L -> bytes_seq (bytes_one L) (ms mz)"
			'(exp @ sylc bytes_oneSeqC (mpbid (Lsyl bNatCong anr) (Lsyl indNatCv anll))
				(mpbid (Lsyl word_ltCongL anr) anlr)))))
