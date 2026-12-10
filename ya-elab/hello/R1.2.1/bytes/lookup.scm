# Transpiled from R1.2.1/bytes/lookup.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 bytes lookup)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes seq) F) R1.2.1/bytes/seq:))
	(export F)
	(begin
		(define F (unit "R1.2.1/bytes/lookup.mm1"))
		(import-unit F R1.2.1/bytes/seq:F)
		(theorem F pub bytes_nat ((B N class)) #"bytes_seq B N -> pNat N"
			(fresh '(Lsyl an3l anl)))
		(theorem F pub bytes_total ((B N class) (bound i b set))
			#"bytes_seq B N -> word_below N i -> E. b bytes_at B i b"
			(fresh '(Lsyl (!! eal i) anllr)))
		(theorem F pub bytes_bound ((B N class) (bound i b set))
			#"bytes_seq B N -> bytes_at B i b -> word_below N i /\ word_below word_mod8 b"
			(fresh '(Lsyl (!! eal b) @ Lsyl (!! eal i) anlr)))
		(theorem F pub bytes_unique ((B N class) (bound i b c set))
			#"bytes_seq B N -> bytes_at B i b -> bytes_at B i c -> b =s c"
			(fresh '(Lsyl (!! eal c) @ Lsyl (!! eal b) @ Lsyl (!! eal i) anr)))
		(theorem F pub bytes_cleanRel ((bound x y set) (P (wff x y)) (t set))
			#"t ec. relationClass x y P -> E. x E. y zOp x y t"
			'(Lsyl (!! eximi x @ !! eximi y anl) (bi1i relationBit)))
		(theorem F pub bytes_oneAt ((L class) (i b set)) #"bytes_at (bytes_one L) i b <-> i = mz /\ b = L"
			(fresh '(!! relationAt x y @ exp @ aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))))
		(theorem F pub bytes_catAt ((A N B class) (i b set) (bound j set))
			#"bytes_at (bytes_cat A N B) i b <-> bytes_at A i b \/ E. j (bytes_at B j b /\ pAdd N j = i)"
			(fresh
				'(!! relationAt x y @ exp @ oreqd (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)) @ !! exeqd j @
					aneqd (Lsyl edgeR anr) (Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)))))
		(theorem F pub bytes_sliceAt ((A S K class) (i b set) (bound j set))
			#"bytes_at (bytes_slice A S K) i b <-> word_below K i /\ E. j (pAdd S i = j /\ bytes_at A j b)"
			(fresh
				'(!! relationAt x y @ exp @ aneqd
					(aneqd (Lsyl bFin anl) (Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl))) @ !! exeqd j @ aneqd
					(Teqeq1d (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl))) (Lsyl edgeR anr))))))
