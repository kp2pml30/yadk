(define-library (logic seq slices)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (logic seq ops) F) logic/seq/ops:))
	(export F)
	(begin
		(define F (unit "logic/seq/slices"))
		(import-unit F logic/seq/ops:F)
		(import-unit F logic/word/lia:F)
		(theorem F seq_restLt ((K M N I class) (j set)) #"((pNat K /\ pNat M) /\ pAdd K M = N) /\ ((pNat I /\ pAdd K I = j) /\ paLT j N) -> paLT I M" (proof (by lia :cert ((1 1) (2 1) (0 -1)))))
		(theorem F seq_dropBelow ((S N K M V class) (i j b set))
			#"((seq_of S N V /\ (pNat K /\ pNat M)) /\ pAdd K M = N) /\ (finiteNat i /\ (pAdd K i = j /\ bytes_at S j b)) -> word_below M i"
			'(iand (Lsyl anl anr) (Lsyl seq_restLt (iand (iand (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl))
				(iand (iand (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anl (Lsyl anr anr)))
					(Lsyl anr (Lsyl anl (sylc seq_bound (Lsyl anl (Lsyl anl anl)) (Lsyl anr (Lsyl anr anr))))))))))
		(theorem F seq_dropHas ((S N K M V class) (i b set) (bound j set))
			#"((seq_of S N V /\ (pNat K /\ pNat M)) /\ pAdd K M = N) /\ finiteNat i -> E. j (pAdd K i = j /\ bytes_at S j b) -> word_below M i"
			'(Lcom12 (!! eex j (Lcom12 (exp (Lsyl seq_dropBelow (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr))))))))
		(theorem F pub seq_dropSlice ((S N K M V class) (bound t i b j set))
			#"(seq_of S N V /\ (pNat K /\ pNat M)) /\ pAdd K M = N -> seq_drop S K = bytes_slice S K M"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ ibid
				(exp (iand (Lmpd (Lsyl anr anr) (Lsyl (!! seq_dropHas j) (iand anl (Lsyl anl anr)))) (Lsyl anr anr)))
				(exp (iand (Lsyl anl (Lsyl anl anr)) (Lsyl anr anr)))))))
