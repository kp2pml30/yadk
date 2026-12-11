# Transpiled once from R2.3.2-hello/stage/R1.1.1/concrete/concrete.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 concrete concrete)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 concrete zrows) F) R2.3.2-hello/stage/R1.1.1/concrete/zrows:)
		(prefix (only (R2.3.2-hello stage R1.1.1 encoding empty) F) R2.3.2-hello/stage/R1.1.1/encoding/empty:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/concrete/concrete"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/concrete/zrows:F)
		(import-unit F R2.3.2-hello/stage/R1.1.1/encoding/empty:F)
		(def F word_rowsW () class
			#"word_row (word_domain word_mod1) (word_domain word_mod8) (word_domain word_mod64)")
		(def F word_numPayload ((M class) (dummy a b set)) class #"word_graph a b (word_numAt M a b)")
		(theorem F word_numPayloadAt ((M class) (a b set))
			#"yRun (word_numPayload M) a b <-> word_numAt M a b"
			(fresh '(!! word_runEval i j @ word_numAtCong anl anr)))
		(def F word_rowsNum () class
			#"word_row (word_numPayload word_mod1) (word_numPayload word_mod8) (word_numPayload word_mod64)")
		(def F word_addPayload ((M class) (dummy a b c set)) class #"word_triple a b c (word_addAt M a b c)")
		(theorem F word_addPayloadAt ((bound s set) (M class) (a b c set))
			#"E. s (zOp b c s /\ yRun (word_addPayload M) a s) <-> word_addAt M a b c"
			(fresh
				'(!! word_guard s (!! orderedPairExists s) @ bitrd
					(La1i
						(!! word_runEval i j @ !! word_tailCong y z anr
							(word_addAtCong anl (La1i eqid) (La1i eqid))))
					(!! word_pairSplit y z @ word_addAtCong (La1i eqid) anl anr))))
		(def F word_rowsAdd () class
			#"word_row (word_addPayload word_mod1) (word_addPayload word_mod8) (word_addPayload word_mod64)")
		(def F word_subPayload ((M class) (dummy a b c set)) class #"word_triple a b c (word_subAt M a b c)")
		(theorem F word_subPayloadAt ((bound s set) (M class) (a b c set))
			#"E. s (zOp b c s /\ yRun (word_subPayload M) a s) <-> word_subAt M a b c"
			(fresh
				'(!! word_guard s (!! orderedPairExists s) @ bitrd
					(La1i
						(!! word_runEval i j @ !! word_tailCong y z anr
							(word_subAtCong anl (La1i eqid) (La1i eqid))))
					(!! word_pairSplit y z @ word_subAtCong (La1i eqid) anl anr))))
		(def F word_rowsSub () class
			#"word_row (word_subPayload word_mod1) (word_subPayload word_mod8) (word_subPayload word_mod64)")
		(def F word_ltPayload ((M class) (dummy a b set)) class #"word_graph a b (word_ltAt M a b)")
		(theorem F word_ltPayloadAt ((M class) (a b set)) #"yRun (word_ltPayload M) a b <-> word_ltAt M a b"
			(fresh '(!! word_runEval i j @ word_ltAtCong anl anr)))
		(def F word_rowsLt () class
			#"word_row (word_ltPayload word_mod1) (word_ltPayload word_mod8) (word_ltPayload word_mod64)")
		(def F word_bytePayload ((M class) (dummy a b c set)) class
			#"word_triple a b c (word_byteAt M a b c)")
		(theorem F word_bytePayloadAt ((bound s set) (M class) (a b c set))
			#"E. s (zOp b c s /\ yRun (word_bytePayload M) a s) <-> word_byteAt M a b c"
			(fresh
				'(!! word_guard s (!! orderedPairExists s) @ bitrd
					(La1i
						(!! word_runEval i j @ !! word_tailCong y z anr
							(word_byteAtCong anl (La1i eqid) (La1i eqid))))
					(!! word_pairSplit y z @ word_byteAtCong (La1i eqid) anl anr))))
		(def F word_rowsByte () class
			#"word_row (word_bytePayload word_mod1) (word_bytePayload word_mod8) (word_bytePayload word_mod64)")
		(def F word_V () class
			#"word_model word_rowsW word_rowsNum word_rowsAdd word_rowsSub word_rowsLt word_zRows word_rowsByte")
		(theorem F pub word_W1 ((x set)) #"wW word_V c1 x <-> word_below word_mod1 x"
			(fresh
				'(!! word_whole n (!! word_tag1Set n) @ bitrd (bitrd word_readW word_row1)
					(La1i word_domainAt))))
		(theorem F pub word_Num1 ((L class) (x set))
			#"wNum word_V c1 L x <-> (word_below word_mod1 x /\ x = L)"
			(fresh
				'(!! word_whole n (!! word_tag1Set n) @ bitrd (!! word_readNum l t) @ bitrd
					(!! rexeqd l @ !! rexeqd t word_row1) @ bitrd
					(La1i (!! exeqi l @ aneq2i word_numPayloadAt)) (La1i word_numClose))))
		(theorem F pub word_Add1 ((a b c set)) #"wAdd word_V c1 a b c <-> word_addAt word_mod1 a b c"
			(fresh
				'(!! word_whole n (!! word_tag1Set n) @ bitrd (!! word_readAdd s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row1) (La1i word_addPayloadAt))))
		(theorem F pub word_Sub1 ((a b c set)) #"wSub word_V c1 a b c <-> word_subAt word_mod1 a b c"
			(fresh
				'(!! word_whole n (!! word_tag1Set n) @ bitrd (!! word_readSub s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row1) (La1i word_subPayloadAt))))
		(theorem F pub word_Lt1 ((a b set)) #"wLt word_V c1 a b <-> word_ltAt word_mod1 a b"
			(fresh
				'(!! word_whole n (!! word_tag1Set n) @ bitrd (!! word_readLt t) @ bitrd
					(!! rexeqd t word_row1) (La1i word_ltPayloadAt))))
		(theorem F pub word_Byte1 ((a b c set)) #"wByte word_V c1 a b c <-> word_byteAt word_mod1 a b c"
			(fresh
				'(!! word_whole n (!! word_tag1Set n) @ bitrd (!! word_readByte s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row1) (La1i word_bytePayloadAt))))
		(theorem F pub word_W8 ((x set)) #"wW word_V c8 x <-> word_below word_mod8 x"
			(fresh
				'(!! word_whole n (!! word_tag8Set n) @ bitrd (bitrd word_readW word_row8)
					(La1i word_domainAt))))
		(theorem F pub word_Num8 ((L class) (x set))
			#"wNum word_V c8 L x <-> (word_below word_mod8 x /\ x = L)"
			(fresh
				'(!! word_whole n (!! word_tag8Set n) @ bitrd (!! word_readNum l t) @ bitrd
					(!! rexeqd l @ !! rexeqd t word_row8) @ bitrd
					(La1i (!! exeqi l @ aneq2i word_numPayloadAt)) (La1i word_numClose))))
		(theorem F pub word_Add8 ((a b c set)) #"wAdd word_V c8 a b c <-> word_addAt word_mod8 a b c"
			(fresh
				'(!! word_whole n (!! word_tag8Set n) @ bitrd (!! word_readAdd s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row8) (La1i word_addPayloadAt))))
		(theorem F pub word_Sub8 ((a b c set)) #"wSub word_V c8 a b c <-> word_subAt word_mod8 a b c"
			(fresh
				'(!! word_whole n (!! word_tag8Set n) @ bitrd (!! word_readSub s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row8) (La1i word_subPayloadAt))))
		(theorem F pub word_Lt8 ((a b set)) #"wLt word_V c8 a b <-> word_ltAt word_mod8 a b"
			(fresh
				'(!! word_whole n (!! word_tag8Set n) @ bitrd (!! word_readLt t) @ bitrd
					(!! rexeqd t word_row8) (La1i word_ltPayloadAt))))
		(theorem F pub word_Byte8 ((a b c set)) #"wByte word_V c8 a b c <-> word_byteAt word_mod8 a b c"
			(fresh
				'(!! word_whole n (!! word_tag8Set n) @ bitrd (!! word_readByte s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row8) (La1i word_bytePayloadAt))))
		(theorem F pub word_W64 ((x set)) #"wW word_V c64 x <-> word_below word_mod64 x"
			(fresh
				'(!! word_whole n (!! word_tag64Set n) @ bitrd (bitrd word_readW word_row64)
					(La1i word_domainAt))))
		(theorem F pub word_Num64 ((L class) (x set))
			#"wNum word_V c64 L x <-> (word_below word_mod64 x /\ x = L)"
			(fresh
				'(!! word_whole n (!! word_tag64Set n) @ bitrd (!! word_readNum l t) @ bitrd
					(!! rexeqd l @ !! rexeqd t word_row64) @ bitrd
					(La1i (!! exeqi l @ aneq2i word_numPayloadAt)) (La1i word_numClose))))
		(theorem F pub word_Add64 ((a b c set)) #"wAdd word_V c64 a b c <-> word_addAt word_mod64 a b c"
			(fresh
				'(!! word_whole n (!! word_tag64Set n) @ bitrd (!! word_readAdd s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row64) (La1i word_addPayloadAt))))
		(theorem F pub word_Sub64 ((a b c set)) #"wSub word_V c64 a b c <-> word_subAt word_mod64 a b c"
			(fresh
				'(!! word_whole n (!! word_tag64Set n) @ bitrd (!! word_readSub s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row64) (La1i word_subPayloadAt))))
		(theorem F pub word_Lt64 ((a b set)) #"wLt word_V c64 a b <-> word_ltAt word_mod64 a b"
			(fresh
				'(!! word_whole n (!! word_tag64Set n) @ bitrd (!! word_readLt t) @ bitrd
					(!! rexeqd t word_row64) (La1i word_ltPayloadAt))))
		(theorem F pub word_Byte64 ((a b c set)) #"wByte word_V c64 a b c <-> word_byteAt word_mod64 a b c"
			(fresh
				'(!! word_whole n (!! word_tag64Set n) @ bitrd (!! word_readByte s t) @ bitrd
					(!! rexeqd s @ !! rexeqd t word_row64) (La1i word_bytePayloadAt))))
		(theorem F pub word_Zext1To1 ((a b set))
			#"wZext word_V c1 c1 a b <-> word_zextAt word_mod1 word_mod1 a b"
			(fresh
				'(!! word_threeSets i j k (!! word_tag1Set i) (!! word_tag1Set j)
					(!! word_keySet k i2 j2 (!! word_tag1Set i2) (!! word_tag1Set j2)) @ bitrd
					(Lsyl (!! word_readZext t) anr) @ bitrd
					(!! rexeqd t @ bitrd word_nestedAt @ bitrd (La1i word_select1) (Lsyl word_row1 anlr))
					(La1i word_zPayloadAt))))
		(theorem F pub word_Zext1To8 ((a b set))
			#"wZext word_V c1 c8 a b <-> word_zextAt word_mod1 word_mod8 a b"
			(fresh
				'(!! word_threeSets i j k (!! word_tag1Set i) (!! word_tag8Set j)
					(!! word_keySet k i2 j2 (!! word_tag1Set i2) (!! word_tag8Set j2)) @ bitrd
					(Lsyl (!! word_readZext t) anr) @ bitrd
					(!! rexeqd t @ bitrd word_nestedAt @ bitrd (La1i word_select1) (Lsyl word_row8 anlr))
					(La1i word_zPayloadAt))))
		(theorem F pub word_Zext1To64 ((a b set))
			#"wZext word_V c1 c64 a b <-> word_zextAt word_mod1 word_mod64 a b"
			(fresh
				'(!! word_threeSets i j k (!! word_tag1Set i) (!! word_tag64Set j)
					(!! word_keySet k i2 j2 (!! word_tag1Set i2) (!! word_tag64Set j2)) @ bitrd
					(Lsyl (!! word_readZext t) anr) @ bitrd
					(!! rexeqd t @ bitrd word_nestedAt @ bitrd (La1i word_select1) (Lsyl word_row64 anlr))
					(La1i word_zPayloadAt))))
		(theorem F pub word_Zext8To8 ((a b set))
			#"wZext word_V c8 c8 a b <-> word_zextAt word_mod8 word_mod8 a b"
			(fresh
				'(!! word_threeSets i j k (!! word_tag8Set i) (!! word_tag8Set j)
					(!! word_keySet k i2 j2 (!! word_tag8Set i2) (!! word_tag8Set j2)) @ bitrd
					(Lsyl (!! word_readZext t) anr) @ bitrd
					(!! rexeqd t @ bitrd word_nestedAt @ bitrd (La1i word_select8) (Lsyl word_row8 anlr))
					(La1i word_zPayloadAt))))
		(theorem F pub word_Zext8To64 ((a b set))
			#"wZext word_V c8 c64 a b <-> word_zextAt word_mod8 word_mod64 a b"
			(fresh
				'(!! word_threeSets i j k (!! word_tag8Set i) (!! word_tag64Set j)
					(!! word_keySet k i2 j2 (!! word_tag8Set i2) (!! word_tag64Set j2)) @ bitrd
					(Lsyl (!! word_readZext t) anr) @ bitrd
					(!! rexeqd t @ bitrd word_nestedAt @ bitrd (La1i word_select8) (Lsyl word_row64 anlr))
					(La1i word_zPayloadAt))))
		(theorem F pub word_Zext64To64 ((a b set))
			#"wZext word_V c64 c64 a b <-> word_zextAt word_mod64 word_mod64 a b"
			(fresh
				'(!! word_threeSets i j k (!! word_tag64Set i) (!! word_tag64Set j)
					(!! word_keySet k i2 j2 (!! word_tag64Set i2) (!! word_tag64Set j2)) @ bitrd
					(Lsyl (!! word_readZext t) anr) @ bitrd
					(!! rexeqd t @ bitrd word_nestedAt @ bitrd (La1i word_select64) (Lsyl word_row64 anlr))
					(La1i word_zPayloadAt))))
		(theorem F pub word_OpEmpty ((N K class) (a b c set)) #"~ wOp word_V N K a b c"
			(fresh 'word_emptyOp))))
