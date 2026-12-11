# Transpiled once from R2.3.3/yair/store.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair store)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair graph) F) R2.3.3/yair/graph:)
		(prefix (only (R2.3.3 yair word2) F) R2.3.3/yair/word2:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/store"))
		(import-unit F R2.3.3/yair/graph:F)
		(import-unit F R2.3.3/yair/word2:F)
		# Patch an old set by separation over a cover of the old set and the new entries.
		(def F store_patch ((m d set) (bound t set) (New Drop (wff t))) wff
			#"A. t (t es. d <-> New \/ t es. m /\ ~ Drop)")
		(theorem F store_unionSide ((a b p set) (bound t z set))
			#"(a es. p /\ b es. p) -> (t es. a \/ t es. b) -> E. z (t es. z /\ z es. p)"
			'(eord
				(exp @ !! put z @ exp @ iand (mpbird (Lsyl elemEq2 anl) anrr)
					(sylc memberFlip anl (Lsyl anl anrl)))
				(exp @ !! put z @ exp @ iand (mpbird (Lsyl elemEq2 anl) anrr)
					(sylc memberFlip anl (Lsyl anr anrl)))))
		(theorem F store_patchSep ((m u set) (bound t d set) (New Drop (wff t)))
			#"A. t ((New \/ t es. m /\ ~ Drop) -> t es. u) -> E. d store_patch m d t New Drop"
			'(mpi (! separate u d t #"New \/ t es. m /\ ~ Drop") @ !! eximd d @ !! al2imi t @ Lsyl
				(Lcom12 bitr) bian1a))
		(theorem F store_patchBound ((m b p u set) (bound t z d set) (New Drop (wff t)))
			#"(m es. p /\ b es. p) -> A. t ((E. z (t es. z /\ z es. p)) -> t es. u) -> A. t (New -> t es. b) -> E. d store_patch m d t New Drop"
			'(exp @ exp @ Lsyl store_patchSep @ sylc (!! al2imi t @ Lcom12 Limim2)
				(Lsyl (!! alimi t @ eord (syl6 orr Lid) (La1i @ Lsyl orl anl)) anr)
				(sylc (!! al2imi t Limim2) anlr (Lsyl (!! iald t store_unionSide) anll))))
		(theorem F store_patchExists ((m b set) (bound t d set) (New Drop (wff t)))
			#"A. t (New -> t es. b) -> E. d store_patch m d t New Drop"
			(fresh
				'(!! eex p (Lsyl (!! eex u (Lcom12 store_patchBound) (!! ax_un u t z)) (iand upLeft upRight))
					(!! pairExists p))))
		(def F store_offset ((V N class) (a k q i set)) wff #"wLt V N i k /\ wAdd V N a i q")
		(def F store_emit ((V N W class) (a k v t set) (dummy b i q set)) wff
			#"E. i E. q E. b (store_offset V N a k q i /\ wByte V W v i b /\ zOp q b t)")
		(def F store_drop ((V N class) (a k t set) (dummy b i q set)) wff
			#"E. i E. q E. b (store_offset V N a k q i /\ zOp q b t)")
		(def F store_content ((V N W class) (m a k v m2 set) (dummy t set)) wff
			#"store_patch m m2 t (store_emit V N W a k v t) (store_drop V N a k t)")
		(theorem F store_emitBound
			((bound a k v t set) (V N W class) (d set) (hw #"wLawAddW V N") (hb #"word_byteTyped V W"))
			#"word_pairBound V N d -> store_emit V N W a k v t -> t es. d"
			(fresh
				'(Lcom12 @ !! eex i @ !! eex q @ !! eex b @ Lcom12 @ exp @ Lmpd anrr @ Lmpd
					(Lsyl (eal @ eal @ eal hb) (Lsyl anlr anr)) @ Lmpd
					(Lsyl (eal @ eal @ eal hw) (Lsyl anlr @ Lsyl anl anr)) @ Lsyl eal
					(Lsyl eal (Lsyl eal anl)))))
		(theorem F pub store_contentExists
			((bound a k v m2 set) (V N W class) (m set) (hs #"word_pairSet V N") (hw #"wLawAddW V N")
				(hb #"word_byteTyped V W"))
			#"E. m2 store_content V N W m a k v m2"
			(fresh '(!! eex d (Lsyl store_patchExists @ !! iald t @ store_emitBound hw hb) hs)))
		# Replace only this handle's contents in the memory bank; the table bank is unchanged.
		(def F store_update ((V N W class) (s h a k v d set) (dummy g g2 m m2 t set)) wff
			#"E. g E. t E. m E. m2 E. g2 (zOp g t s /\ state_at g h m /\ store_content V N W m a k v m2 /\ graph_put g h m2 g2 /\ zOp g2 t d)")
		(def F state_store ((V N W K class) (o s h a v set) (bound d set) (C (wff d)) (dummy k set)) wff
			#"yRes o ((E. k (wNum V N K k /\ state_readable V N s h a k)) /\ wW V W v) d (E. k (wNum V N K k /\ store_update V N W s h a k v d)) C")
		(theorem F store_intro ((bound g t m m2 g2 set) (V N W class) (s h a k v d set))
			#"(zOp g t s /\ state_at g h m /\ store_content V N W m a k v m2 /\ graph_put g h m2 g2 /\ zOp g2 t d) -> store_update V N W s h a k v d"
			'(Lsyl (!! iex g) @ Lsyl (!! iex t) @ Lsyl (!! iex m) @ Lsyl (!! iex m2) (!! iex g2)))
		(theorem F store_bankExists ((bound g t m m2 d a k v set) (V N W class) (s h set))
			#"(zOp g t s /\ state_at g h m /\ store_content V N W m a k v m2) -> E. d store_update V N W s h a k v d"
			(fresh
				'(!! eex g2
					(Lcom12 @ exp @ mpi (!! orderedPairExists d) @ !! eximd d @ exp @ Lsyl store_intro Lid)
					(!! graph_putExists g2))))
		(theorem F pub store_updateExists
			((bound a k v d m set) (V N W class) (s h set) (hs #"word_pairSet V N") (hw #"wLawAddW V N")
				(hb #"word_byteTyped V W"))
			#"state_mem s h m -> E. d store_update V N W s h a k v d"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m2 (Lcom12 @ exp @ store_bankExists)
					(store_contentExists hs hw hb))))
		(theorem F store_withSize
			((bound a k v d set) (V N W K class) (s h set) (hs #"word_pairSet V N") (hw #"wLawAddW V N")
				(hb #"word_byteTyped V W"))
			#"(E. k (wNum V N K k /\ state_readable V N s h a k)) -> E. d E. k (wNum V N K k /\ store_update V N W s h a k v d)"
			(fresh
				'(Lsyl excom @ !! eximi k @ imp @ Lcom12 @ !! eex m @ exp @ Lmpd
					(Lsyl (store_updateExists hs hw hb) anll) @ !! eximd d @ exp @ iand anlr anr)))
		(theorem F pub store_wp
			((bound a v k d set) (V N W K class) (o s h set) (C (wff a v d)) (F G (wff a v))
				(hs #"word_pairSet V N") (hw #"wLawAddW V N") (hb #"word_byteTyped V W")
				(hr #"F -> E. k (wNum V N K k /\ state_readable V N s h a k)") (hv #"F -> wW V W v")
				(hc #"F -> (E. k (wNum V N K k /\ store_update V N W s h a k v d)) -> C -> G"))
			#"F -> state_store V N W K o s h a v d C -> G"
			'(wpRes (iand hr hv) (Lsyl (store_withSize hs hw hb) hr) hc))))
