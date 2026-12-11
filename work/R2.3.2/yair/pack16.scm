# Transpiled once from R2.3.2/yair/pack16.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair pack16)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair wide) F) R2.3.2/yair/wide:)
		(prefix (only (R2.3.2 yair slots) F) R2.3.2/yair/slots:)
		(only (R2.3.2 yair slots) ealN pj pjL))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/pack16"))
		(import-unit F R2.3.2/yair/wide:F)
		(import-unit F R2.3.2/yair/slots:F)
		(theorem F pack16_index ((V N class) (m a i j b set))
			#"i =s j -> (wide_octet V N m a i b <-> wide_octet V N m a j b)"
			(fresh '(!! exeqd q @ aneq1d wAddCong2)))
		(theorem F pack16_value ((V N class) (m a i b v set))
			#"b =s v -> (wide_octet V N m a i b <-> wide_octet V N m a i v)"
			(fresh '(!! exeqd q @ aneq2d octetCongB)))
		(theorem F pack16_pick ((bound i b set) (V N class) (m a j k set))
			#"A. i (wLt V N i k -> E. b (wide_octet V N m a i b /\ wW V c8 b)) -> wLt V N j k -> E. b (wide_octet V N m a j b /\ wW V c8 b)"
			'(!! get i @ bi1d @ imeqd wLtCong1 @ !! exeqd b @ aneq1d pack16_index))
		(theorem F pack16_emit ((bound b set) (V N class) (m a i j v x set))
			#"i =s j -> wide_octet V N m a j v -> wByte V c16 x j v -> E. b (wide_octet V N m a i b /\ wByte V c16 x i b)"
			'(exp @ exp @ !! put b @ exp @ iand
				(mpbird (Lsyl pack16_value anl) (mpbird (Lsyl pack16_index (Lsyl anll anr)) (Lsyl anlr anr)))
				(mpbird (Lsyl wByteCong3 anl) (mpbird (Lsyl wByteCong2 (Lsyl anll anr)) anrr))))
		(theorem F pack16_both ((bound i j b x set) (V N class) (m a z u k lo hi set))
			#"(A. i (wLt V N i k -> i =s z \/ i =s u)) /\ wide_octet V N m a z lo /\ wide_octet V N m a u hi /\ (wW V c16 x /\ wByte V c16 x z lo /\ wByte V c16 x u hi) -> wW V c16 x /\ A. j (wLt V N j k -> E. b (wide_octet V N m a j b /\ wByte V c16 x j b))"
			(fresh
				`(iand (Lsyl anll anr) @ !! iald j @ exp @ Lmpd
					(Lmpd anr @ Lsyl (!! get i @ bi1d @ imeqd wLtCong1 @ bitrd (oreq1d eqeq1) (oreq2d eqeq1))
						(Lsyl ,(pjL 3) anl)) @ eord
					(exp @ Lmpd (Lsyl anlr @ Lsyl ,(pj 0) anll) @ Lmpd (Lsyl ,(pj 2) anll) @ Lsyl pack16_emit
						anr)
					(exp @ Lmpd (Lsyl anr @ Lsyl ,(pj 0) anll) @ Lmpd (Lsyl ,(pj 1) anll) @ Lsyl pack16_emit
						anr))))
		(theorem F pack16_rename ((bound b v set) (V N class) (m a j set))
			#"E. b (wide_octet V N m a j b /\ wW V c8 b) -> E. v (wide_octet V N m a j v /\ wW V c8 v)"
			'(!! eex b @ !! put v @ exp @ iand (mpbird (Lsyl pack16_value anl) anrl)
				(mpbird (Lsyl wWCong anl) anrr)))
		(theorem F pack16_merge
			((bound i j b x z u lo hi set) (V N class) (m a k set) (hp #"word_packPair16 V N"))
			#"wNum V N cz z /\ wNum V N c1 u /\ (A. i (wLt V N i k -> i =s z \/ i =s u)) -> wide_octet V N m a z lo /\ wW V c8 lo -> wide_octet V N m a u hi /\ wW V c8 hi -> E. x (wW V c16 x /\ A. j (wLt V N j k -> E. b (wide_octet V N m a j b /\ wByte V c16 x j b)))"
			`(exp @ exp @ Lmpd
				(Lmpd anrr @ Lmpd (Lsyl anr anlr) @ Lmpd (Lsyl anlr anll) @ Lsyl ,(ealN 4 'hp)
					(Lsyl anll anll)) @ !! eximd x @ exp @ Lsyl pack16_both @ iand
				(Lsyl (iand (iand (Lsyl anr anll) (Lsyl anl anlr)) anrl) anl) anr))
		(theorem F pack16_choices
			((bound lo hi set) (F Z wff) (A (wff lo)) (B (wff hi)) (ha #"F -> E. lo A") (hb #"F -> E. hi B")
				(h #"F -> A -> B -> Z"))
			#"F -> Z"
			'(Lmpd ha @ Lcom12 @ !! eex lo @ Lcom12 @ exp @ Lmpd (Lsyl hb anl) @ Lcom12 @ !! eex hi @ Lcom12 @
				imp h))
		(theorem F pack16_for
			((bound z u k i b x set) (V N class) (m a set) (hp #"word_packPair16 V N")
				(h2 #"word_indices2 V N"))
			#"wNum V N cz z -> wNum V N c1 u -> wNum V N c2 k -> (A. i (wLt V N i k -> E. b (wide_octet V N m a i b /\ wW V c8 b))) -> E. x (wW V c16 x /\ A. i (wLt V N i k -> E. b (wide_octet V N m a i b /\ wByte V c16 x i b)))"
			(fresh
				`(exp @ exp @ exp @ Lmpd (Lmpd anlr @ Lmpd anllr @ Lsyl ,(ealN 3 'h2) an3l) @ exp @ !!
					pack16_choices lo hi (Lsyl pack16_rename @ sylc pack16_pick anlr (Lsyl anll anr))
					(Lsyl pack16_rename @ sylc pack16_pick anlr (Lsyl anlr anr))
					(Lsyl (pack16_merge hp) @ iand (iand (Lsyl an3l anl) (Lsyl anllr anl)) anrr))))
		(theorem F pub wide_pack16
			((bound i b a set) (V N class) (m set) (h0 #"wLawNum V N cz") (h1 #"wLawNum V N c1")
				(hp #"word_packPair16 V N") (h2 #"word_indices2 V N"))
			#"word_pack V N c16 c2 i b (wide_octet V N m a i b)"
			(fresh '(!! ax_gen k @ !! eex z (!! eex u (Lcom12 @ pack16_for hp h2) (anl h1)) (anl h0))))
		(theorem F pub wide_stateLoad16
			((bound k x a set) (V N class) (s h set) (h0 #"wLawNum V N cz") (h1 #"wLawNum V N c1")
				(hp #"word_packPair16 V N") (h2 #"word_indices2 V N") (ht #"wLawAddT V N") (hl #"wLawLtW V N")
				(hw #"wLawAddW V N") (hi #"word_addInverse V N"))
			#"wNum V N c2 k -> wW V N a -> state_readable V N s h a k -> E. x state_loadV V N c16 s h a k x"
			(fresh '(wide_stateLoadExists (ax_gen @ wide_pack16 h0 h1 hp h2) ht hl hw hi)))))
