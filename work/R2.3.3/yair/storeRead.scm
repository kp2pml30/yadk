# Transpiled once from R2.3.3/yair/storeRead.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair storeRead)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair store) F) R2.3.3/yair/store:)
		(prefix (only (R2.3.3 yair slots) F) R2.3.3/yair/slots:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/storeRead"))
		(import-unit F R2.3.3/yair/store:F)
		(import-unit F R2.3.3/yair/slots:F)
		(theorem F store_contentAt ((bound t set) (V N W class) (m a k v d set))
			#"store_content V N W m a k v d -> (t es. d <-> store_emit V N W a k v t \/ t es. m /\ ~ store_drop V N a k t)"
			(fresh
				'(!! get u @ bi1d @ bieqd elemEq @ bitrd
					(oreq1d @ !! exeqd i @ !! exeqd q @ !! exeqd b @ aneq2d opCongP)
					(oreq2d @ aneqd elemEq @ noteqd @ !! exeqd i @ !! exeqd q @ !! exeqd b @ aneq2d opCongP))))
		(theorem F store_emitOf ((bound i set) (V N W class) (q b a k v t set))
			#"(store_offset V N a k q i /\ wByte V W v i b /\ zOp q b t) -> store_emit V N W a k v t"
			(fresh
				'(Lsyl (!! iex i) @ !! put q2 @ exp @ !! put b2 @ exp @ iand
					(iand (mpbird (Lsyl (aneq2d wAddCong3) anrl) (Lsyl anll anrr))
						(mpbird (Lsyl wByteCong3 anl) (Lsyl anlr anrr)))
					(mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongA anrl) (Lsyl anr anrr))))))
		(theorem F store_dropOf ((bound i b set) (V N class) (q a k t set))
			#"(store_offset V N a k q i /\ zOp q b t) -> store_drop V N a k t"
			(fresh
				'(Lsyl (!! iex i) @ !! put q2 @ exp @ Lsyl (!! iex b) @ iand
					(mpbird (Lsyl (aneq2d wAddCong3) anl) anrl) (mpbird (Lsyl opCongA anl) anrr))))
		(theorem F store_oneOnly
			((bound k v u set) (V N class) (a t set) (hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8"))
			#"(wNum V N c1 k /\ wW V c8 v /\ zOp a u t) -> store_emit V N c8 a k v t -> u =s v"
			(fresh
				'(Lcom12 @ !! eex i @ !! eex q @ !! eex b @ Lcom12 @ exp @ sylc eqtr
					(Lsyl anr @ sylc opInject anlr anrr)
					(Lmpd
						(Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anll @ Lsyl anl anr) @ Lsyl (eal @ eal @ eal hb)
							(Lsyl anll anl)) @ Lsyl
						(!! get y (bi1d @ imeq2d @ imeqd wByteCong3 eqeq2) (eal @ eal @ eal hu))
						(Lsyl anlr anr)))))
		(theorem F store_oneRaw ((bound a k z v t set) (V N class) (m d set))
			#"(store_content V N c8 m a k v d /\ store_offset V N a k a z /\ wByte V c8 v z v) -> zOp a v t -> t es. d"
			'(exp @ mpbird (Lsyl store_contentAt @ Lsyl anll anl) @ orld @ Lsyl store_emitOf @ iand
				(iand (Lsyl anlr anl) anlr) anr))
		(theorem F store_oneAt
			((bound a k z v set) (V N class) (m d set) (hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8"))
			#"(store_content V N c8 m a k v d /\ store_offset V N a k a z /\ wByte V c8 v z v /\ wNum V N c1 k /\ wW V c8 v) -> yOctet d a v"
			(fresh
				'(iand
					(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr
						(sylc store_oneRaw (Lsyl anll anl) anr)) @ !! iald u @ Lcom12 @ !! eex t @ Lcom12 @
					exp @ Lmpd (mpbid (Lsyl store_contentAt @ Lsyl an4l anl) anrr) @ eord
					(Lsyl (store_oneOnly hb hu) @ iand (iand (Lsyl anlr anl) anlr) anrl)
					(exp @ sylc absurd anrr @ Lsyl store_dropOf @ iand (Lsyl an3lr @ Lsyl anl anl)
						(Lsyl anrl anl)))))
		(def F store_oneArgs ((V N class) (a k z v set)) wff
			#"wW V N a /\ wNum V N cz z /\ wNum V N c1 k /\ wW V c8 v")
		(theorem F store_octetRead
			((bound a k z v set) (V N class) (m d set) (ha #"word_addZero V N") (hz #"wLawZeroLtOne V N")
				(hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8"))
			#"store_oneArgs V N a k z v -> store_content V N c8 m a k v d -> yOctet d a v"
			'(exp @ Lsyl (store_oneAt hb hu) @ iand
				(iand
					(iand
						(iand anr
							(iand (sylc (eal @ eal hz) (Lsyl anllr anl) (Lsyl anlr anl))
								(sylc (eal @ eal ha) (Lsyl an3l anl) (Lsyl anllr anl))))
						(Lmpd anlr @ Lmpd (sylc (eal @ eal hz) (Lsyl anllr anl) (Lsyl anlr anl)) @ Lsyl
							(eal @ eal @ eal hb) (Lsyl anlr anl))) (Lsyl anlr anl)) anlr))
		(theorem F store_contentRead
			((bound a k z v d set) (V N class) (m set) (ha #"word_addZero V N") (hz #"wLawZeroLtOne V N")
				(ho #"wLawOff0 V N") (hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8")
				(ht #"wLawAddT V N") (hl #"wLawLtW V N"))
			#"store_oneArgs V N a k z v -> store_content V N c8 m a k v d -> yLoadV V N c8 d a k v"
			(fresh
				'(exp @ iand anlr @ Lsyl (ldAll ho hb ht hl) @ iand
					(iand (iand (Lsyl an3l anl) (Lsyl anlr anl)) (sylc (store_octetRead ha hz hb hu) anl anr))
					anlr)))
		(theorem F pub store_readAfter
			((bound a k z v set) (V N class) (s h d set) (ha #"word_addZero V N") (hz #"wLawZeroLtOne V N")
				(ho #"wLawOff0 V N") (hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8")
				(ht #"wLawAddT V N") (hl #"wLawLtW V N"))
			#"store_oneArgs V N a k z v -> store_update V N c8 s h a k v d -> state_loadV V N c8 d h a k v"
			(fresh
				'(Lcom12 @ !! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex g2 @ Lcom12 @ exp @ sylc
					sum_loadOf (sylc state_memFrom anrr (Lsyl graph_putAt (Lsyl anlr anr)))
					(sylc (store_contentRead ha hz ho hb hu ht hl) anl (Lsyl anllr anr)))))
		(theorem F pub store_readExists
			((bound a k z v d set) (V N class) (s h set) (hs #"word_pairSet V N") (hw #"wLawAddW V N")
				(hbt #"word_byteTyped V c8") (ha #"word_addZero V N") (hz #"wLawZeroLtOne V N")
				(ho #"wLawOff0 V N") (hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8")
				(ht #"wLawAddT V N") (hl #"wLawLtW V N"))
			#"store_oneArgs V N a k z v -> state_readable V N s h a k -> E. d (store_update V N c8 s h a k v d /\ state_loadV V N c8 d h a k v)"
			(fresh
				'(Lcom12 @ !! eex m @ exp @ Lmpd (Lsyl (store_updateExists hs hw hbt) anll) @ !! eximd d @ exp
					@ iand anr (sylc (store_readAfter ha hz ho hb hu ht hl) anlr anr))))
		(def F store_cell ((s h a v set) (dummy m set)) wff #"E. m (state_mem s h m /\ yOctet m a v)")
		(theorem F store_cellOf ((bound m set) (s h a v set))
			#"state_mem s h m -> yOctet m a v -> store_cell s h a v"
			'(exp @ !! iex m))
		(theorem F store_cellAfter
			((bound a k z v set) (V N class) (s h d set) (ha #"word_addZero V N") (hz #"wLawZeroLtOne V N")
				(hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8"))
			#"store_oneArgs V N a k z v -> store_update V N c8 s h a k v d -> store_cell d h a v"
			(fresh
				'(Lcom12 @ !! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex g2 @ Lcom12 @ exp @ sylc
					store_cellOf (sylc state_memFrom anrr (Lsyl graph_putAt (Lsyl anlr anr)))
					(sylc (store_octetRead ha hz hb hu) anl (Lsyl anllr anr)))))
		(theorem F store_readSpan ((bound a q k set) (V N class) (hs #"word_spanOne V N"))
			#"wNum V N c1 k -> yInSpan V N a k q -> q =s a"
			(fresh
				'(Lcom12 @ imp @ La1i @ !! eex d @ Lcom12 @ exp @ Lmpd anrr @ Lmpd anrl @ Lsyl
					(eal @ eal @ eal @ eal hs) anl)))
		(theorem F store_readContent ((bound a k z v set) (V N class) (m set) (hs #"word_spanOne V N"))
			#"store_oneArgs V N a k z v -> yOctet m a v -> yReadable V N m a k"
			(fresh
				'(exp @ !! iald q @ exp @ mpbird
					(Lsyl mappedCongQ (sylc (store_readSpan hs) (Lsyl anlr anll) anr)) @ Lsyl (!! iex v) @
					iand anlr (Lsyl anr anll))))
		(theorem F store_readCell ((bound a k z v set) (V N class) (s h set) (hs #"word_spanOne V N"))
			#"store_oneArgs V N a k z v -> store_cell s h a v -> state_readable V N s h a k"
			(fresh '(!! eximd m @ exp @ iand anrl (sylc (store_readContent hs) anl anrr))))
		(theorem F pub store_readableAfter
			((bound a k z v set) (V N class) (s h d set) (ha #"word_addZero V N") (hz #"wLawZeroLtOne V N")
				(hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8") (hs #"word_spanOne V N"))
			#"store_oneArgs V N a k z v -> store_update V N c8 s h a k v d -> state_readable V N d h a k"
			'(syld (store_cellAfter ha hz hb hu) (store_readCell hs)))
		(theorem F store_cellExists ((h a v set) (bound s set)) #"E. s store_cell s h a v"
			(fresh
				'(!! eex p
					(!! eex m
						(Lcom12 @ exp @ mpi (!! state_memExists s) @ !! eximd s @ exp @ sylc store_cellOf anr
							(sylc state_singleAt anll anlr)) (!! pairExists m)) (!! orderedPairExists p))))
		(theorem F pub store_sourceExists ((bound a k z v s set) (V N class) (h set) (hs #"word_spanOne V N"))
			#"store_oneArgs V N a k z v -> E. s state_readable V N s h a k"
			'(mpi (!! store_cellExists s) @ !! eximd s @ store_readCell hs))
		(theorem F store_memUnique ((s h m n set)) #"state_mem s h m -> state_mem s h n -> m =s n"
			(fresh
				'(!! eex g @ !! eex t @ Lcom12 @ !! eex g2 @ !! eex t2 @ Lcom12 @ exp @ sylc octet_unique anlr
					(mpbird (Lsyl state_atCongG @ Lsyl anl @ sylc opInject anll anrl) anrr))))
		(theorem F store_byteValue
			((bound k i x b set) (V N class) (hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8"))
			#"(wNum V N c1 k /\ wLt V N i k /\ wW V c8 x /\ wByte V c8 x i b) -> b =s x"
			(fresh
				'(Lmpd (Lmpd anlr @ Lmpd anllr @ Lsyl (eal @ eal @ eal hb) an3l) @ Lsyl
					(!! get u (bi1d @ imeq2d @ imeqd wByteCong3 eqeq2) (eal @ eal @ eal hu)) anr)))
		(theorem F store_observed
			((bound b q k z a x set) (V N class) (m v set) (hb #"wLawByte0 V N c8")
				(hu #"word_byteUnique V c8") (ho #"wLawOff0 V N"))
			#"(wNum V N c1 k /\ wLt V N z k /\ yOctet m a v /\ wW V c8 x) -> (E. q E. b (wAdd V N a z q /\ yOctet m q b /\ wByte V c8 x z b)) -> x =s v"
			(fresh
				'(Lcom12 @ !! eex q @ !! eex b @ Lcom12 @ exp @ sylc eqtr
					(Lsyl eqcom @ Lsyl (store_byteValue hb hu) @ iand
						(iand (iand (Lsyl an3l anl) (Lsyl anllr anl)) anlr) anrr)
					(sylc octet_unique
						(mpbid
							(Lsyl octetCongQ @ Lmpd (Lsyl anll anr) @ Lmpd (Lsyl anllr anl) @ Lsyl
								(eal @ eal @ eal @ eal ho) (Lsyl an3l anl)) (Lsyl anlr anr)) (Lsyl anlr anl)))))
		(theorem F store_loadValue
			((bound a k z x set) (V N class) (m v set) (hz #"wLawZeroLtOne V N") (hb #"wLawByte0 V N c8")
				(hu #"word_byteUnique V c8") (ho #"wLawOff0 V N"))
			#"(wNum V N cz z /\ wNum V N c1 k /\ yOctet m a v) -> yLoadV V N c8 m a k x -> x =s v"
			(fresh
				'(exp @ Lmpd
					(Lmpd (sylc (eal @ eal hz) (Lsyl anll anl) (Lsyl anlr anl)) @ Lsyl (!! eal z) anrr) @ Lsyl
					(store_observed hb hu ho) @ iand
					(iand (iand (Lsyl anlr anl) (sylc (eal @ eal hz) (Lsyl anll anl) (Lsyl anlr anl))) anlr)
					anrl)))
		(theorem F store_cellValue
			((bound a k z x set) (V N class) (d h v set) (hz #"wLawZeroLtOne V N") (hb #"wLawByte0 V N c8")
				(hu #"word_byteUnique V c8") (ho #"wLawOff0 V N"))
			#"(wNum V N cz z /\ wNum V N c1 k /\ store_cell d h a v) -> state_loadV V N c8 d h a k x -> x =s v"
			(fresh
				'(imp @ Lcom12 @ !! eex m @ Lcom12 @ exp @ Lcom12 @ !! eex n @ Lcom12 @ exp @ sylc
					(store_loadValue hz hb hu ho)
					(iand (Lsyl anl anl)
						(mpbid (Lsyl octetCongH @ sylc store_memUnique (Lsyl anrl anl) anrl) (Lsyl anrr anl)))
					anrr)))
		(theorem F pub store_resultUnique
			((bound a k z v k2 x set) (V N class) (s h d set) (ha #"word_addZero V N")
				(hz #"wLawZeroLtOne V N") (hb #"wLawByte0 V N c8") (hu #"word_byteUnique V c8")
				(ho #"wLawOff0 V N"))
			#"store_oneArgs V N a k z v -> store_update V N c8 s h a k v d -> wNum V N c1 k2 -> state_loadV V N c8 d h a k2 x -> x =s v"
			'(exp @ exp @ Lsyl (store_cellValue hz hb hu ho) @ iand (iand (Lsyl anllr anll) anr)
				(sylc (store_cellAfter ha hz hb hu) anll anlr)))
		(theorem F pub store_sourceValue
			((bound a k z old s set) (V N class) (h set) (hs #"word_spanOne V N"))
			#"store_oneArgs V N a k z old -> E. s (state_readable V N s h a k /\ store_cell s h a old)"
			'(mpi (!! store_cellExists s) @ !! eximd s @ exp @ iand (sylc (store_readCell hs) anl anr) anr))))
