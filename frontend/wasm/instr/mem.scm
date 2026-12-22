# Transpiled once from R3.1.3/fe/mem.mm1 at 53d8059; this is the source
(define-library (frontend wasm instr mem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm instr runKit) F) frontend/wasm/instr/runKit:)
		(only (model yair word-model laws laws) word_law)
		(only (frontend wasm tactic walk) fer-walker)
		(only (model yair irSem) sem-app)
		(only (model yair sumDen) nth))
	(export F fem-n fem-l fem-q2 fem-go fem-app fem-up fem-by)
	(begin
		(define F (unit "frontend/wasm/instr/mem"))
		(import-unit F frontend/wasm/instr/runKit:F)
		# Octet `B` at address `Q` of `heap0` in world `w`
		(def F fe_hb ((w set) (Q B class) (dummy b h m q set)) wff
			#"E. h E. m E. q E. b (h = fe_hM /\ state_mem w h m /\ q = Q /\ b = B /\ word_below word_mod8 b /\ yOctet m q b)")
		# The graph `m` holds only octets at addresses below `Z`, and has one octet at each of them
		(def F fe_hels ((Z class) (m set) (dummy b q t set)) wff
			#"A. t (t es. m -> E. q E. b (zOp q b t /\ word_below Z q /\ word_below word_mod8 b))")
		(def F fe_hall ((Z class) (m set) (dummy b q set)) wff #"A. q (word_below Z q -> E. b yOctet m q b)")
		# `heap0` of `w` is bound once, to a graph of octets at exactly the addresses `[0, Z)`
		(def F fe_heap ((Z class) (w set) (dummy h m set)) wff
			#"E. h E. m (h = fe_hM /\ state_mem w h m /\ fe_hels Z m /\ fe_hall Z m)")
		# Initial byte `I` of `M`: the data image (active segment at 0, then zeros) if the data fits, else 0
		(def F fe_hval ((M I class)) class
			#"ws_if (ws_fits M) (ws_at (ws_image (ws_data M) (ws_memSize M)) I) mz")
		# Heap at entry: the prefix of `M`, holding its initial bytes
		(def F fe_hinit ((M class) (w set) (dummy i set)) wff
			#"fe_heap (fe_hz M) w /\ A. i (word_below (fe_hz M) i -> fe_hb w i (fe_hval M i))")
		# The world contract with memory: the tables of `fe_world` and the heap of `M`; entry also fixes its bytes
		(def F fe_mworld ((V P B M class) (w set)) wff #"fe_world V P B w /\ fe_heap (fe_hz M) w")
		(def F fe_mentry ((M Args class) (c w set)) wff #"fe_entry M Args c w /\ fe_hinit M w")
		# The one-octet store of `B` at `E` into `heap0`, from world `w` to `d`
		(def F fe_st ((w set) (E B class) (d set) (dummy b e h k set)) wff
			#"E. h E. e E. b (h = fe_hM /\ e = E /\ b = B /\ E. k (wNum word_V c64 c1 k /\ store_update word_V c64 c8 w h e k b d))")
		# Octets in `word_V`: byte 0 of an octet is itself
		(theorem F fem_byte0 ((x i b set)) #"wByte word_V c8 x i b -> zEmpty i -> wW word_V c8 x -> b = x"
			(with-dummies (aux1 aux2 aux3 aux4)
				(begin (define oct '(Lsyl anr (Lsyl (bi1i word_Byte8) anll)))
					(define bel '(Lsyl (bi1i word_W8) anr))
					`(exp
						(exp
							(word_uniqueD (La1i word_mod8Nat) (Lsyl indNatCv (Lsyl anlr ,oct))
								(word_belowNat ,bel)
								(Lmpd (Lsyl anr ,oct) (eord (exp (Lsyl anr anr)) (exp (sylc absurd (Lsyl anl anr) (Lsyl anlr anl)))))
								(word_remSelfD (word_belowNat ,bel) (La1i word_mod8Nat) (Lsyl anr ,bel))))))))
		# `V mod 256` is an octet and the remainder of `V`
		(theorem F fem_rem ((V class))
			#"pNat V -> (pNat (ws_rem V word_mod8) /\ paLT (ws_rem V word_mod8) word_mod8) /\ paRem V word_mod8 (ws_rem V word_mod8)"
			(begin
				(define e
					'(Lmpd (Lsyl anr anr)
						(sylc ws_remOf (La1i word_mod8Nat) (Lsyl indNatCv (Lsyl anl anr)))))
				`(!! opsUse r (Lsyl (ax_mp word_tcM8Pos (ax_mp word_mod8Nat word_remTotal)) Lid)
					(iand
						(mpbid (Lsyl fer_belowEq (Lsyl Teqcom ,e))
							(iand (Lsyl anl anr) (Lsyl anl (Lsyl anr anr))))
						(mpbird (Lsyl word_remCongR ,e) (Lsyl anr anr))))))
		# Operations of the byte templates in `word_V`
		(theorem F fem_opMem ((V P class) (w set)) #"fer_op V P (ir_fMem fe_hM) (ir_l1 w) fe_hM"
			(with-dummies (aux1 aux2 aux3 aux4)
				(begin
					(define f2
						'(sylc ir_eqtr (Lsyl anlr anl) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr))))
					(define sem (list 'Lmpd '(Lsyl anr anl) (list 'Lsyl 'ir_semMem f2)))
					`(ax_mp tru
						(fer_opId
							(exp
								(exp (!! ir_use hh (La1i ir_czIsSet) (iand (Lsyl anl ,sem) (bitrd (Lsyl bian2 (Lsyl ir_gateMem ,f2)) (bitrd (Lsyl anr ,sem) (bitrd (La1i (bicom mSetEq)) (Lsyl ir_eqeq2 anr)))))))))))))
		# Projections in `fer_opId` contexts with antecedents `pNat X`, `X < bound` and one class argument made a set `a`
		(define fem-n '(Lsyl anl an3l))
		(define fem-l '(Lsyl anr an3l))
		(define fem-q2 '(sylc ir_eqtr anlr (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId))))
		(theorem F fem_opShr ((P X class) (w set))
			#"pNat X -> paLT X u100000000 -> fer_op word_V P ir_fShr32 (ir_l2 (pMul X u100000000) w) X"
			`(exp @ !! fer_opId aux5 aux4 aux6 @ exp @ exp @ !! ir_use a
				(Lsyl ws_natSet @ sylc pMulNat (Lsyl anl anll) (La1i tu100000000)) @ iand
				(mpbird (Lsyl anl (sylc (! ir_semShr32 aux1 aux2 _ _ _ _ _ aux3) anllr ,fem-q2))
					(cv_wLit (sylc pMulNat ,fem-n (La1i tu100000000)) (cv_mulLtD ,fem-n ,fem-l) anr))
				(bitrd (aneqd (cv_shrCore ,fem-n ,fem-l anllr ,fem-q2 anr) (Lsyl ir_gateShr32 anllr))
					(Lsyl bian2a @ exp @ mpbird (Lsyl fer_w64W anr)
						(anwl (iand ,fem-n (cv_trD ,fem-n ,fem-l (La1i cv_kM))))))))
		(theorem F fem_opShl ((P B class) (w set))
			#"pNat B -> paLT B u100000000 -> fer_op word_V P ir_fShl32 (ir_l2 B w) (pMul B u100000000)"
			`(exp @ !! fer_opId aux5 aux4 aux6 @ exp @ exp @ !! ir_use a (Lsyl ws_natSet (Lsyl anl anll)) @ iand
				(mpbird (Lsyl anl (sylc (! ir_semShl32 aux1 aux2 _ _ _ _ _ aux3) anllr ,fem-q2))
					(cv_wLit ,fem-n (cv_trD ,fem-n ,fem-l (La1i cv_kM)) anr))
				(bitrd (aneqd (cv_shlCore ,fem-n ,fem-l anllr ,fem-q2 anr) (Lsyl ir_gateShl32 anllr))
					(Lsyl bian2a @ exp @ mpbird (Lsyl fer_w64W anr)
						(anwl (iand (sylc pMulNat ,fem-n (La1i tu100000000)) (cv_mulLtD ,fem-n ,fem-l)))))))
		(theorem F fem_opZext ((P B class) (w set))
			#"pNat B -> paLT B word_mod8 -> fer_op word_V P ir_fZext8 (ir_l2 B w) B"
			(with-dummies (aux1 aux2 aux3 aux4)
				(begin (define sem (list 'sylc 'ir_semZext8 'anllr fem-q2))
					(define b8 (list 'cv_bLit fem-n fem-l 'anr))
					(define b64
						(list 'cv_bLit `(anwl ,fem-n)
							(list 'cv_trD `(anwl ,fem-n) `(anwl ,fem-l) '(La1i word_bound256w64)) 'anr))
					`(exp
						(fer_opId
							(exp
								(exp (!! ir_use a (Lsyl ws_natSet (Lsyl anl anll)) (iand (mpbird (Lsyl anl ,sem) (sylibr word_W8 ,b8)) (bitrd (aneqd (bitrd (Lsyl anr ,sem) (La1i word_Zext8To64)) (Lsyl ir_gateZext8 anllr)) (ibid (exp (sylc ir_eqtr (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) (Lsyl anlr anr))) (anwl anr))) (exp (iand (iand (iand (anwl ,b8) ,b64) (Lsyl (bi1i mSetEq) (sylc ir_eqtr (anwl anr) (Lsyl ir_eqcom anr)))) (sylibr word_W64 ,b64))))))))))))))
		(theorem F fem_opTrunc ((P V class) (w set))
			#"pNat V -> paLT V u100000000 -> fer_op word_V P ir_fTrunc8 (ir_l2 V w) (ws_rem V word_mod8)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(begin (define wa (list 'cv_wLit fem-n (list 'cv_trD fem-n fem-l '(La1i cv_kM)) 'anr))
					(define R (list 'Lsyl 'fem_rem (list 'anwl fem-n)))
					`(exp
						(fer_opId
							(exp
								(exp (!! ir_use a (Lsyl ws_natSet (Lsyl anl anll)) (iand (mpbird (Lsyl anl (sylc ir_semTrunc8 anllr ,fem-q2)) ,wa) (bitrd (aneqd (sylc word_truncVal anllr ,fem-q2) (Lsyl ir_gateTrunc8 anllr)) (ibid (exp (Lsyl Teqcom (Lmpd (mpbid (Lsyl word_remCongT (anwl anr)) (Lsyl anlr anr)) (sylc ws_remOf (La1i word_mod8Nat) (word_belowNat (Lsyl (bi1i word_W8) (Lsyl anr anr))))))) (exp (iand (iand (iand (anwl ,wa) (sylibr word_W8 (mpbird (Lsyl fer_belowEq anr) (Lsyl anl ,R)))) (mpbird (bitrd (Lsyl word_remCongT (anwl anr)) (Lsyl word_remCongR anr)) (Lsyl anr ,R))) (sylibr word_W8 (mpbird (Lsyl fer_belowEq anr) (Lsyl anl ,R))))))))))))))))
		# `th: A1 -> .. -> An -> C` applied to proofs `ps` of `G -> Ai`: a proof of `G -> C`
		(define (fem-go acc ps) (if (mm1-null? ps) acc (fem-go (list 'Lmpd (car ps) acc) (cdr ps))))
		(define (fem-app th ps) (fem-go (list 'Lsyl th (car ps)) (cdr ps)))
		# One-octet accesses in `word_V`: the offset is 0, the address is the base, the octet is the value
		(theorem F fem_octCongB ((h q b c set)) #"b =s c -> (yOctet h q b <-> yOctet h q c)"
			'(aneqd (!! exeqd aux1 @ aneq1d opCongB) (!! aleqd aux2 @ imeq2d eqeq2)))
		(theorem F fem_zero ((bound k z set))
			#"wNum word_V c64 c1 k -> E. z (zEmpty z /\ wNum word_V c64 cz z /\ wLt word_V c64 z k)"
			(begin (define nz '(mpbird (La1i (ax_mp fer_w64z fer_num64)) (Lsyl (bi1i ir_emptyCz) anr)))
				`(Lmpd (La1i emptySet)
					(!! eximd z (exp (iand (iand anr ,nz) (sylc (eal (eal word_lawZeroLtOne)) ,nz anl)))))))
		(theorem F fem_addZ ((a z set)) #"wW word_V c64 a -> wNum word_V c64 cz z -> wAdd word_V c64 a z a"
			(begin (define ba '(Lsyl (bi1i word_W64) anl)) (define na (list 'word_belowNat ba))
				`(exp
					(sylibr word_Add64
						(iand (iand (iand ,ba (Lsyl word_numBound64 anr)) ,ba)
							(mpbird (Lsyl word_remCongT (mEqTrd (Lsyl Taddeq2 (mEqTrd (Lsyl word_numValue64 anr) (La1i fe_czMz))) (Lsyl pAdd0 ,na))) (word_remSelfD ,na (La1i word_mod64Nat) (Lsyl anr ,ba))))))))
		(theorem F fem_emitOp ((bound e k v t set))
			#"store_emit word_V c64 c8 e k v t -> wNum word_V c64 c1 k -> wW word_V c8 v -> zOp e v t"
			(begin (define lt '(Lsyl anl (Lsyl anll anll))) (define ad '(Lsyl anr (Lsyl anll anll)))
				(define by '(Lsyl anlr anll)) (define op '(Lsyl anr anll))
				(define zi
					(list 'Lsyl '(bi2i ir_emptyCz)
						(list 'mEqTrd (list 'word_index0 'anlr lt) '(La1i (Teqcom fe_czMz)))))
				(define qe (list 'Lmpd ad (list 'sylc '(eal (eal (eal (eal word_lawOff0)))) 'anlr lt)))
				(define bv (list 'Lsyl '(bi1i mSetEq) (fem-app 'fem_byte0 (list by zi 'anr))))
				`(!! eex i
					(!! eex q
						(!! eex b (exp (exp (mpbid (bitrd (Lsyl opCongA ,qe) (Lsyl opCongB ,bv)) ,op))))))))
		(theorem F fem_dropOp ((bound e k t c set))
			#"store_drop word_V c64 e k t -> wNum word_V c64 c1 k -> E. c zOp e c t"
			'(!! eex i @ !! eex q @ !! eex b @ exp @ !! put c @ exp @ mpbid
				(bitrd
					(Lsyl opCongA @ Lmpd (Lsyl anr (Lsyl anl (Lsyl anl anr))) @ sylc
						(eal @ eal @ eal @ eal word_lawOff0) (Lsyl anr anr)
						(Lsyl anl (Lsyl anl (Lsyl anl anr)))) (Lsyl opCongB (Lsyl eqcom anl)))
				(Lsyl anr (Lsyl anl anr))))
		(theorem F fem_dropI ((bound e b k t set))
			#"zOp e b t -> wW word_V c64 e -> wNum word_V c64 c1 k -> store_drop word_V c64 e k t"
			`(exp @ exp @ Lmpd (Lsyl fem_zero anr) @ Lcom12 @ !! eex z @ Lcom12 @ exp @ Lsyl store_dropOf
				@ iand (iand (Lsyl anr anr) ,(fem-app 'fem_addZ '((Lsyl anlr anl) (Lsyl anlr anr))))
				(Lsyl anll anl)))
		(theorem F fem_emitI ((bound e k v t set))
			#"zOp e v t -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> store_emit word_V c64 c8 e k v t"
			`(exp @ exp @ exp @ Lmpd (Lsyl fem_zero anlr) @ Lcom12 @ !! eex z @ Lcom12 @ exp @ Lsyl
				store_emitOf @ iand
				(iand (iand (Lsyl anr anr) ,(fem-app 'fem_addZ '((Lsyl anllr anl) (Lsyl anlr anr))))
					,(fem-app '(eal (eal (eal word_lawByte0)))
						'((Lsyl anlr anl) (Lsyl anr anr) (Lsyl anr anl)))) (Lsyl an3l anl)))
		# The store of `v` at `e` adds the pair `<e, v>` and removes every other pair at `e`
		(theorem F fem_contAt ((bound b e k v t set) (m d set))
			#"store_content word_V c64 c8 m e k v d -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> (t es. d <-> zOp e v t \/ t es. m /\ ~ E. b zOp e b t)"
			`(exp @ exp @ exp @ bitrd (Lsyl store_contentAt an3l) @ oreqd
				(ibid (exp ,(fem-app 'fem_emitOp '(anr (Lsyl anlr anl) (Lsyl anr anl))))
					(exp ,(fem-app 'fem_emitI '(anr (Lsyl anllr anl) (Lsyl anlr anl) (Lsyl anr anl)))))
				(aneq2d @ noteqd @ ibid (exp ,(fem-app 'fem_dropOp '(anr (Lsyl anlr anl))))
					(Lcom12 @ !! eex b @ Lcom12 @ exp
						,(fem-app 'fem_dropI '(anr (Lsyl anllr anl) (Lsyl anlr anl)))))))
		(theorem F fem_octAt ((bound e k v set) (m d set))
			#"store_content word_V c64 c8 m e k v d -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> yOctet d e v"
			(with-dummies (aux1)
				`(exp @ exp @ exp @ iand
					(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr @ mpbird
						,(fem-app 'fem_contAt
							'((Lsyl an3l anl) (Lsyl anllr anl) (Lsyl anlr anl) (Lsyl anr anl))) (orld anr))
					(!! iald u @ Lcom12 @ !! eex t @ Lcom12 @ exp @ Lmpd
						(mpbid
							,(fem-app 'fem_contAt
								'((Lsyl an3l anl) (Lsyl anllr anl) (Lsyl anlr anl) (Lsyl anr anl))) anrr) @
						eord (exp @ Lsyl anr @ sylc opInject (Lsyl anrl anl) anr)
						(exp @ sylc absurd (Lsyl anr anr) @ Lsyl
							(!! put b (exp @ mpbird (Lsyl opCongB anl) anr)) (Lsyl anrl anl))))))
		(theorem F fem_awayT ((bound e k v q c t set) (m d set))
			#"store_content word_V c64 c8 m e k v d -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> ~ q =s e -> zOp q c t -> (t es. d <-> t es. m)"
			`(exp @ exp @ exp @ exp @ exp @ bitrd ,(fem-app 'fem_contAt '(an5l an4lr an3lr anllr)) @ ibid
				(eord (exp @ sylc absurd (Lsyl anlr anl) @ Lsyl anl @ sylc opInject (Lsyl anr anl) anr)
					(exp @ Lsyl anl anr))
				(exp @ orrd @ iand anr @ !! nexd aux1 @ mtd (Lsyl anlr anl) @ exp @ Lsyl anl @ sylc opInject
					(Lsyl anr (Lsyl anl anl)) anr)))
		(theorem F fem_byteAway ((bound e k v q c set) (m d set))
			#"store_content word_V c64 c8 m e k v d -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> ~ q =s e -> (yByte d q c <-> yByte m q c)"
			(with-dummies (aux1)
				(begin
					(define aw
						(fem-app 'fem_awayT
							'((Lsyl an4l anl) (Lsyl an3lr anl) (Lsyl anllr anl) (Lsyl anlr anl) (Lsyl anr anl)
								anrl)))
					`(exp
						(exp
							(exp
								(exp (exeqd (ibid (exp (iand anrl (mpbid ,aw anrr))) (exp (iand anrl (mpbird ,aw anrr))))))))))))
		(theorem F fem_octAway ((bound e k v q c set) (m d set))
			#"store_content word_V c64 c8 m e k v d -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> ~ q =s e -> (yOctet d q c <-> yOctet m q c)"
			`(exp @ exp @ exp @ exp @ aneqd ,(fem-app 'fem_byteAway '(an4l an3lr anllr anlr anr))
				(!! aleqd aux1 @ imeq1d ,(fem-app 'fem_byteAway '(an4l an3lr anllr anlr anr)))))
		# `p` under `n` more conjuncts
		(define (fem-up p n) (if (= n 0) p (fem-up (list 'Lsyl p 'anl) (- n 1))))
		# After a store at `e`: the octets of `n` away from `e` are those of `m`, and `n` adds only the pair `<e, v>` to `m`
		(def F fem_away ((e m n set) (dummy c q set)) wff
			#"A. q A. c (~ q =s e -> (yOctet n q c <-> yOctet m q c))")
		(def F fem_new ((e v m n set) (dummy t set)) wff #"A. t (t es. n -> zOp e v t \/ t es. m)")
		(theorem F fem_bodyCong ((d h e v m n p set))
			#"n =s p -> (state_mem d h n /\ yOctet n e v /\ fem_away e m n /\ fem_new e v m n <-> state_mem d h p /\ yOctet p e v /\ fem_away e m p /\ fem_new e v m p)"
			'(aneqd (aneqd (aneqd state_memCongM octetCongH) (!! aleqd aux1 @ !! aleqd aux2 @ imeq2d @ bieq1d octetCongH))
				(!! aleqd aux3 @ imeq1d elemEq2)))
		# A store at `e` gives a memory with `v` at `e`, the old octets elsewhere and only the new pair added
		(theorem F fem_upMem ((bound h e k v m n set) (w d set))
			#"store_update word_V c64 c8 w h e k v d -> state_mem w h m -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> E. n (state_mem d h n /\ yOctet n e v /\ fem_away e m n /\ fem_new e v m n)"
			(with-dummies (aux1)
				(begin (define (u k) (list 'Lsyl k 'an4l))
					(define mm
						(list 'sylc 'store_memUnique (list 'sylc 'state_memFrom (u 'an4l) (u 'an3lr)) 'an3lr))
					(define args (list (u 'anllr) 'anllr 'anlr 'anr))
					(define (argsUp n) (map (lambda (p) (fem-up p n)) args))
					`(!! eex g
						(!! eex tt
							(!! eex mm
								(!! eex m2 (!! eex g2 (exp (exp (exp (exp (Lsyl (!! put n (exp (mpbird (Lsyl fem_bodyCong anl) anr))) (iand (iand (iand (sylc state_memFrom ,(u 'anr) (Lsyl graph_putAt ,(u 'anlr))) ,(fem-app 'fem_octAt args)) (!! iald q (!! iald c (exp (bitrd ,(fem-app 'fem_octAway (sem-app (argsUp 1) '(anr))) (Lsyl octetCongH ,(fem-up mm 1))))))) (!! iald t (exp (Lmpd (mpbid ,(fem-app 'fem_contAt (argsUp 1)) anr) (eord (exp (orld anr)) (exp (orrd (mpbid (Lsyl elemEq2 ,(fem-up mm 2)) (Lsyl anl anr))))))))))))))))))))))
		(theorem F fem_spanOne () #"word_spanOne word_V c64"
			(mm1-proof
				(word_law '(k q a d)
					(begin (define S '(Lsyl (bi1i word_Sub64) anlr))
						(define ba (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl S))))
						(define na (list 'word_belowNat ba))
						(define nq (list 'word_belowNat (list 'Lsyl 'anr (list 'Lsyl 'anl S))))
						(define sum0
							(list 'mEqTrd '(Lsyl Taddeq2 (word_index0 anll anr)) (list 'Lsyl 'pAdd0 na)))
						`(exp
							(exp
								(Lsyl (bi1i mSetEq) (word_uniqueD (La1i word_mod64Nat) ,nq ,na (mpbid (Lsyl word_remCongT ,sum0) (Lsyl anr ,S)) (word_remSelfD ,na (La1i word_mod64Nat) (Lsyl anr ,ba))))))))))
		# An octet `b` at `e` of a mapped memory: the 1-octet window at `e` is readable and loads exactly `b`
		(theorem F fem_readable ((bound h e k m b set) (w set))
			#"state_mem w h m -> yOctet m e b -> wW word_V c8 b -> wW word_V c64 e -> wNum word_V c64 c1 k -> state_readable word_V c64 w h e k"
			'(exp @ exp @ exp @ exp @ Lmpd (Lsyl fem_zero anr) @ Lcom12 @ !! eex z @ Lcom12 @ exp @ sylc
				(store_readCell fem_spanOne)
				(iand (iand (iand (Lsyl anlr anl) (Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anllr anl))
				(sylc store_cellOf (Lsyl an4l anl) (Lsyl an3lr anl))))
		(theorem F fem_loadIff ((bound h e k m b x set) (w set))
			#"state_mem w h m -> yOctet m e b -> wW word_V c8 b -> wW word_V c64 e -> wNum word_V c64 c1 k -> (state_loadV word_V c64 c8 w h e k x <-> x = b)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(begin (define (g k n) (fem-up k n)) (define yl (g '(Lsyl anr anr) 2))
					(define mm (list 'sylc 'store_memUnique (g '(Lsyl anl anr) 2) (g 'an4l 3)))
					(define lt '(Lsyl anr (Lsyl anr anl))) (define emp '(Lsyl anll (Lsyl anr anl)))
					(define qe
						(list 'Lmpd '(Lsyl anll anr)
							(list 'sylc '(eal (eal (eal (eal word_lawOff0)))) (g 'anr 3) lt)))
					(define oe
						(list 'mpbid (list 'bitrd (list 'Lsyl 'octetCongQ qe) (list 'Lsyl 'octetCongH mm))
							'(Lsyl anlr anr))) (define bb (list 'sylc 'octet_unique oe (g 'an3lr 3)))
					(define bx (fem-app 'fem_byte0 (list '(Lsyl anr anr) emp (list 'Lsyl 'anl yl))))
					(define xb '(Lsyl (bi1i mSetEq) anr))
					`(exp
						(exp
							(exp
								(exp (ibid (Lcom12 (!! eex mm (Lcom12 (exp (Lmpd (Lsyl fem_zero ,(g 'anr 1)) (Lcom12 (!! eex z (Lcom12 (exp (Lmpd (Lmpd (Lsyl anr anr) (Lsyl (!! eal z) (Lsyl anr (Lsyl anr (Lsyl anr anl))))) (Lcom12 (!! eex q (!! eex bb (Lcom12 (exp (sylc ir_eqtr (Lsyl ir_eqcom ,bx) (Lsyl (bi2i mSetEq) ,bb))))))))))))))))) (exp (sylc sum_loadOf (Lsyl an4l anl) (iand (mpbird (Lsyl wWCong ,xb) (Lsyl anllr anl)) (Lsyl (ldAll word_lawOff0 word_lawByte0 word_lawAddT word_lawLtW) (iand (iand (iand (Lsyl anlr anl) (Lsyl anr anl)) (mpbird (Lsyl fem_octCongB ,xb) (Lsyl an3lr anl))) (mpbird (Lsyl wWCong ,xb) (Lsyl anllr anl)))))))))))))))
		(theorem F fem_one ((bound k set)) #"E. k wNum word_V c64 c1 k"
			'(ax_mp ir_c1IsSet @ !! eximi k (bi2i (ax_mp fer_w64u fer_num64))))
		(theorem F fem_readEx ((bound h e m b k set) (w set))
			#"state_mem w h m -> yOctet m e b -> wW word_V c8 b -> wW word_V c64 e -> E. k (wNum word_V c64 c1 k /\ state_readable word_V c64 w h e k)"
			`(exp @ exp @ exp @ Lmpd (La1i fem_one) @ !! eximd k @ exp @ iand anr
				,(fem-app 'fem_readable
					'((Lsyl an3l anl) (Lsyl anllr anl) (Lsyl anlr anl) (Lsyl anr anl) anr))))
		(theorem F fem_loadEx ((bound h e m b x k set) (w set))
			#"state_mem w h m -> yOctet m e b -> wW word_V c8 b -> wW word_V c64 e -> (E. k (wNum word_V c64 c1 k /\ state_loadV word_V c64 c8 w h e k x) <-> x = b)"
			(begin
				(define (li n)
					(fem-app 'fem_loadIff
						(list (fem-up 'an3l n) (fem-up 'anllr n) (fem-up 'anlr n) (fem-up 'anr n) 'anrl)))
				`(exp
					(exp
						(exp
							(ibid (Lcom12 (!! eex k (Lcom12 (exp (mpbid ,(li 1) anrr))))) (exp (Lmpd (La1i fem_one) (!! eximd k (exp (iand anr (mpbird ,(fem-app 'fem_loadIff (list (fem-up 'an3l 2) (fem-up 'anllr 2) (fem-up 'anlr 2) (fem-up 'anr 2) 'anr)) (Lsyl anr anl)))))))))))))
		(theorem F fem_opLoad ((P E B class) (w set))
			#"fe_hb w E B -> pNat E -> paLT E word_mod64 -> fer_op word_V P ir_fLoad8 (ir_l3 E fe_hM w) B"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(begin (define (bd k) (list 'Lsyl k (fem-up '(Lsyl anll anll) 2)))
					(define hh
						(list 'Lsyl '(bi1i mSetEq) (list 'sylc 'ir_eqtr (bd 'an5l) '(Lsyl ir_eqcom anr))))
					(define ee
						(list 'Lsyl '(bi1i mSetEq)
							(list 'sylc 'ir_eqtr (bd 'an3lr) '(Lsyl ir_eqcom (Lsyl anr anl)))))
					(define args
						(list (list 'mpbid (list 'Lsyl 'state_memCongH hh) (bd 'an4lr))
							(list 'mpbid (list 'Lsyl 'octetCongQ ee) (bd 'anr))
							(list 'sylibr 'word_W8 (bd 'anlr))
							(list 'cv_wLit (fem-up '(Lsyl anlr anll) 2) (fem-up '(Lsyl anr anll) 2)
								'(Lsyl anr anl))))
					(define q2
						(list 'sylc 'ir_eqtr (fem-up 'anr 2)
							'(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anl))
								(sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId)))))
					(define sem (list 'sylc 'ir_semLoad8 (fem-up 'anlr 2) q2))
					(define lx (fem-app 'fem_loadEx args))
					`(!! eex h
						(!! eex m
							(!! eex ee
								(!! eex bb (exp (exp (fer_opId (exp (exp (!! ir_use e (Lsyl ws_natSet (Lsyl anlr anll)) (!! ir_use hh (La1i ir_czIsSet) (iand (mpbird (Lsyl anl ,sem) ,(fem-app 'fem_readEx args)) (bitrd (aneqd (Lsyl anr ,sem) (Lsyl ir_gateLoad8 ,(fem-up 'anlr 2))) (bitrd (Lsyl bian2a (exp (mpbird (Lsyl wWCong (Lsyl (bi1i mSetEq) (mpbid (anwl ,lx) anr))) (anwl ,(nth 2 args))))) (bitrd ,lx (Lsyl ir_eqeq2 ,(bd 'anllr))))))))))))))))))))
		# A one-octet store into a mapped memory exists
		(theorem F fem_cover ((bound t e k v u set))
			#"wNum word_V c64 c1 k -> wW word_V c8 v -> E. u A. t (store_emit word_V c64 c8 e k v t -> t es. u)"
			`(exp @ mpi (!! orderedPairExists p) @ Lcom12 @ !! eex p @ Lcom12 @ exp @ mpi
				(! hullExists p p u) @ !! eximd u @ exp @ !! iald t @ exp @ sylc memberFlip
				(sylc opUnique ,(fem-app 'fem_emitOp '(anr (Lsyl anl an3l) (Lsyl anr an3l))) anllr)
				(Lsyl anr anlr)))
		(theorem F fem_contEx ((bound e k v m n set))
			#"wNum word_V c64 c1 k -> wW word_V c8 v -> E. n store_content word_V c64 c8 m e k v n"
			'(exp @ Lmpd (sylc (!! fem_cover aux1) anl anr) @ La1i @ !! eex u @ Lsyl store_patchExists Lid))
		(theorem F fem_stEx ((bound h e k v m d set) (w set))
			#"state_mem w h m -> wW word_V c64 e -> wNum word_V c64 c1 k -> wW word_V c8 v -> E. d store_update word_V c64 c8 w h e k v d"
			'(!! eex g @ !! eex tt @ exp @ exp @ exp @ Lmpd (sylc fem_contEx anlr anr) @ Lcom12 @ !! eex n
				@ Lcom12 @ exp @ Lsyl store_bankExists @ iand
				(iand (Lsyl anl (Lsyl an3l anl)) (Lsyl anr (Lsyl an3l anl))) anr))
		(theorem F fem_updCongS ((V N W class) (s h a k v d s2 set))
			#"s =s s2 -> (store_update V N W s h a k v d <-> store_update V N W s2 h a k v d)"
			'(!! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq1d @ aneq1d @ aneq1d opCongP))
		(theorem F fem_rdCongS ((V N class) (s h a k s2 set))
			#"s =s s2 -> (state_readable V N s h a k <-> state_readable V N s2 h a k)"
			'(!! exeqd aux1 @ aneq1d state_memCongS))
		(theorem F fem_rdExCong ((bound k set) (s h a s2 set))
			#"s =s s2 -> (E. k (wNum word_V c64 c1 k /\ state_readable word_V c64 s h a k) <-> E. k (wNum word_V c64 c1 k /\ state_readable word_V c64 s2 h a k))"
			'(exeqd @ aneq2d fem_rdCongS))
		# Store precondition and result in the catalog
		(theorem F fem_effGSt ((bound c b a k set) (P class) (f q w set))
			#"f = ir_eStore8 -> q = ir_pair c (ir_l3 b a w) -> E. k (wNum word_V c64 c1 k /\ state_readable word_V c64 w a b k) -> wW word_V c8 c -> ir_effG word_V P f q"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ exp @ exp @ orld @ orld @ Lsyl iex @ Lsyl iex @ Lsyl iex @ put @ exp @ iand
					(iand
						(iand (Lsyl an3l anr)
							(sylc ir_eqtr (Lsyl anllr anr) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
								(La1i mEqId) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
								(Lsyl ir_eqcom @ Lsyl (bi2i mSetEq) anl) (La1i mEqId)))
						(mpbird (Lsyl fem_rdExCong anl) (Lsyl anlr anr))) (Lsyl anr anr))))
		(theorem F fem_updExCong ((bound k set) (h a v d s s2 set))
			#"s =s s2 -> (E. k (wNum word_V c64 c1 k /\ store_update word_V c64 c8 s h a k v d) <-> E. k (wNum word_V c64 c1 k /\ store_update word_V c64 c8 s2 h a k v d))"
			'(exeqd @ aneq2d fem_updCongS))
		(theorem F fem_effRF ((X I class) (f q w d set))
			#"ir_isSet X -> ir_isSet I -> f = ir_eStore8 -> q = ir_pair X (ir_l3 I fe_hM w) -> ir_effR word_V f q d -> fe_st w I X d"
			(with-dummies (aux1)
				(begin
					(define ne
						'(ir_pairNe1 ir_czIsSet ir_czIsSet ir_n1IsSet ir_setIsSet (mt ir_eqcom ir_sNeCz)))
					(define ne64
						'(ir_pairNe1 ir_czIsSet ir_czIsSet ir_n2IsSet ir_czIsSet (mt ir_eqcom ir_sNeCz)))
					(define inj
						(list 'Lmpd '(sylc ir_eqtr3 (Lsyl anlr anr) (Lsyl anr anl))
							(list 'Lmpd '(La1i ir_czIsSet)
								(list 'Lmpd '(Lsyl anllr anl) '(Lsyl fer_qInj (Lsyl an3l anl))))))
					(define (ij k) (list 'Lsyl k 'anr))
					`(exp
						(exp
							(exp
								(eord (eord (Lcom12 (!! eex c (!! eex b (!! eex a (!! eex w2 (Lcom12 (exp (Lmpd ,inj (exp (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand ,(ij 'anlr) ,(ij 'anllr)) ,(ij 'an3l)) (mpbid (Lsyl fem_updExCong ,(ij 'anr)) (Lsyl anr (Lsyl anr anl)))))))))))))))) (Lcom12 (!! eex e (!! eex c (!! eex b (!! eex a (!! eex w2 (Lcom12 (exp (sylc absurd (La1i ,ne) (sylc ir_eqtr3 (Lsyl anlr anl) (Lsyl anll anr)))))))))))) (Lcom12 (!! eex c (!! eex b (!! eex a (!! eex w2 (Lcom12 (exp (sylc absurd (La1i ,ne64) (sylc ir_eqtr3 (Lsyl anlr anl) (Lsyl anll anr)))))))))))))))))
		(theorem F fem_effRB ((X I class) (f q w d set))
			#"fe_st w I X d -> f = ir_eStore8 -> q = ir_pair X (ir_l3 I fe_hM w) -> ir_effR word_V f q d"
			(with-dummies (aux1 aux2 aux3)
				(begin (define (bd k) (list 'Lsyl k '(Lsyl anll anr)))
					`(!! eex hh
						(!! eex ee
							(!! eex bb
								(exp (exp (orld (orld (Lsyl iex (Lsyl iex (Lsyl iex (put (exp (iand (iand (Lsyl anlr anr) (sylc ir_eqtr (Lsyl anr anr) (sylc ir_pairEq (Lsyl ir_eqcom ,(bd 'anlr)) (sylc ir_pairEq (Lsyl ir_eqcom ,(bd 'anllr)) (sylc ir_pairEq (Lsyl ir_eqcom ,(bd 'an3l)) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl)) (La1i mEqId))))))) (mpbird (Lsyl fem_updExCong anl) ,(bd 'anr))))))))))))))))))
		(theorem F fem_effRSt ((X I class) (f q w d set))
			#"ir_isSet X -> ir_isSet I -> f = ir_eStore8 -> q = ir_pair X (ir_l3 I fe_hM w) -> (ir_effR word_V f q d <-> fe_st w I X d)"
			`(exp @ exp @ exp @ ibid ,(fem-app 'fem_effRF '(an3l anllr anlr anr))
				(exp ,(fem-app 'fem_effRB '(anr (Lsyl anlr anl) (Lsyl anr anl))))))
		# Octets and addresses of a heap graph
		(theorem F fem_elsOct ((bound e b set) (Z class) (m set))
			#"fe_hels Z m -> yOctet m e b -> word_below Z e /\ word_below word_mod8 b"
			(with-dummies (aux1)
				(begin (define inj '(sylc opInject (Lsyl anl (Lsyl anr anl)) (Lsyl anll anr)))
					(define (bel x b)
						(list 'mpbird (list 'Lsyl 'fer_belowEq (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl x inj)))
							(list 'iand (list 'Lsyl 'indNatCv (list 'Lsyl 'anl b)) (list 'Lsyl 'anr b))))
					`(exp
						(Lmpd (Lsyl anl anr)
							(Lcom12
								(!! eex t (Lcom12 (exp (Lmpd (Lmpd (Lsyl anr anr) (Lsyl (!! eal t) anll)) (Lcom12 (!! eex q2 (!! eex b2 (Lcom12 (exp (iand ,(bel 'anl '(Lsyl anlr anr)) ,(bel 'anr '(Lsyl anr anr))))))))))))))))))
		# Precondition of the store effect at `I` of octet `X`, and a successor world
		(def F fem_sok ((P X I class) (w set) (dummy d f q set)) wff
			#"ir_isSet X /\ ir_isSet I /\ A. f A. q (f = ir_eStore8 -> q = ir_pair X (ir_l3 I fe_hM w) -> ir_effG word_V P f q) /\ E. d fe_st w I X d")
		(theorem F fem_sokG ((bound f q set) (P X I class) (w set))
			#"fem_sok P X I w -> f = ir_eStore8 -> q = ir_pair X (ir_l3 I fe_hM w) -> ir_effG word_V P f q"
			(with-dummies (aux1) '(Lsyl (!! eal q) @ Lsyl (!! eal f) anlr)))
		(theorem F fem_sokI ((P Z X E class) (w set))
			#"fe_heap Z w -> pNat E -> paLT E Z -> ws_w64 Z -> pNat X -> paLT X word_mod8 -> fem_sok P X E w"
			(with-dummies (aux1)
				(begin (define (c k n) (fem-up k (+ n 3))) (define (hb k n) (list 'Lsyl k (c 'an5l n)))
					(define (xX n) (fem-up '(Lsyl anr (Lsyl anl anl)) n))
					(define (eE n) (fem-up '(Lsyl anr anl) n)) (define (hM n) (fem-up 'anr n))
					(define (w8x n) (list 'sylibr 'word_W8 (list 'cv_bLit (c 'anlr n) (c 'anr n) (xX n))))
					(define (we n)
						(list 'cv_wLit (c 'an4lr n)
							(list 'cv_trD (c 'an4lr n) (c 'an3lr n) (list 'Lsyl 'anr (c 'anllr n))) (eE n)))
					(define (smem n)
						(list 'mpbid
							(list 'Lsyl 'state_memCongH
								(list 'Lsyl '(bi1i mSetEq) (list 'sylc 'ir_eqtr (hb 'an3l n) (list 'Lsyl 'ir_eqcom (hM n)))))
							(hb 'anllr n)))
					(define eb
						(list 'Lmpd (list 'cv_bLit (c 'an4lr 2) (c 'an3lr 2) (eE 2))
							(list 'Lsyl '(!! eal e) (hb 'anr 2))))
					(define rd
						(list 'Lmpd eb
							(list 'Lcom12
								(list '!! 'eex 'b (list 'Lcom12 (list 'exp (fem-app 'fem_readEx (list (smem 3) 'anr (list 'sylibr 'word_W8 (list 'Lsyl 'anr (list 'sylc 'fem_elsOct (hb 'anlr 3) 'anr))) (we 3)))))))))
					(define qq
						`(sylc ir_eqtr anr
							,(list 'sylc 'ir_pairEq (list 'Lsyl 'ir_eqcom (xX 2))
								(list 'sylc 'ir_pairEq (list 'Lsyl 'ir_eqcom (eE 2)) (list 'sylc 'ir_pairEq (list 'Lsyl 'ir_eqcom (hM 2)) '(La1i mEqId))))))
					`(!! eex h
						(!! eex m
							(exp
								(exp (exp (exp (exp (!! ir_use x (Lsyl ws_natSet anlr) (!! ir_use e (Lsyl ws_natSet (Lsyl an4lr anl)) (!! ir_use hh (La1i ir_czIsSet) (iand (iand (iand (Lsyl ws_natSet ,(c 'anlr 0)) (Lsyl ws_natSet ,(c 'an4lr 0))) (!! iald f (!! iald q (exp (exp ,(fem-app 'fem_effGSt (list '(Lsyl anr anl) qq rd (w8x 2)))))))) (Lmpd (La1i fem_one) (Lcom12 (!! eex k (Lcom12 (exp (Lmpd ,(fem-app 'fem_stEx (list (smem 1) (we 1) 'anr (w8x 1))) (!! eximd d (exp (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand ,(hM 2) ,(eE 2)) ,(xX 2)) (Lsyl (!! iex k) (iand (Lsyl anr anl) anr))))))))))))))))))))))))))))
		# The walker's `store8` step: the outcome is that of the rest of the body on a stored world
		(theorem F fem_wStore
			((bound u t set) (P K G X I class) (H wff) (R (wff u)) (w s o set) (hK #"H -> ir_isSet K")
				(hok #"H -> fem_sok P X I w")
				(h #"H /\ fe_st w I X u -> fer_c K G u t -> (ir_out word_V P t o <-> R)"))
			#"H -> fer_a (ir_pair cz (ir_kEff ir_eStore8 K)) G (ir_pair X (ir_l3 I fe_hM w)) w s -> (ir_out word_V P s o <-> E. u (fe_st w I X u /\ R))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				'(exp @ !! ir_use f (La1i (ir_pairIsSet ir_czIsSet ir_czIsSet)) @ !! ir_use k
					(Lsyl hK (Lsyl anl anl)) @ Lmpd (Lsyl anr anll) @ Lcom12 @ !! eex p @ !! eex b @ !! eex g
					@ !! eex q @ Lcom12 @ exp @ bitrd
					(Lmpd (Lsyl an4l anr) @ Lmpd
						(sylc den_eqR (Lsyl anllr anr)
							(Lmpd (Lsyl anr anl) @ Lsyl fer_kEffEq2 (Lsyl anlr anl))) @ Lmpd (Lsyl an3lr anr)
						@ fer_rKEff ir_setIsSet ir_setIsSet
						(exp @ bithd
							(Lmpd (Lsyl (Lsyl anr anr) anl) @ Lmpd
								(sylc ir_eqtr anr (Lsyl (Lsyl anlr anl) anl)) @ Lsyl fem_sokG @ Lsyl hok @
								Lsyl anl @ Lsyl an3l anl) (La1i tru))
						(exp @ Lmpd (Lsyl (Lsyl anr anr) anl) @ Lmpd
							(sylc ir_eqtr anr (Lsyl (Lsyl anlr anl) anl)) @ Lmpd
							(Lsyl anllr @ Lsyl hok @ Lsyl anl @ Lsyl an3l anl) @ Lsyl fem_effRSt @ Lsyl an3l @
							Lsyl hok @ Lsyl anl @ Lsyl an3l anl) Lid @ exp @ exp @ exp @ Lmpd
						(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
							(iand (iand anr anllr) (sylc ir_eqtr anlr (Lsyl (Lsyl anr anl) (Lsyl anl an3l))))
							(Lsyl (Lsyl anlr anr) (Lsyl anl an3l))) @ Lsyl h
						(iand (Lsyl anl @ Lsyl an3l @ Lsyl anl an3l) (Lsyl anr an3l)))
					(Lsyl fer_resEx @ Lsyl anr @ Lsyl hok @ Lsyl anl @ Lsyl an3l Lid))))
		(theorem F fem_opCongQ ((V P F Q Q2 X class)) #"Q = Q2 -> (fer_op V P F Q X <-> fer_op V P F Q2 X)"
			(with-dummies (aux1 aux2 aux3) '(aleqd @ aleqd @ imeq2d @ imeq1d @ Lsyl ir_eqeq2 Lid)))
		(theorem F fem_opCongX ((V P F Q X X2 class)) #"X = X2 -> (fer_op V P F Q X <-> fer_op V P F Q X2)"
			'(!! aleqd aux1 @ !! aleqd aux2 @ imeq2d @ imeq2d @ aneq2d @ !! aleqd aux3 @ bieq2d @ Lsyl ir_eqeq2 Lid))
		(theorem F fem_w64Eq ((A B class)) #"A = B -> ws_w64 A -> ws_w64 B"
			'(exp @ iand (mpbid (Lsyl bNatCong anl) (Lsyl anl anr))
				(mpbid (Lsyl word_ltCongL anl) (Lsyl anr anr))))
		(theorem F fem_hbOct ((w set) (E B class)) #"fe_hb w E B -> pNat B /\ paLT B word_mod8"
			'(!! eex h @ !! eex m @ !! eex q @ !! eex b @ mpbid (Lsyl fer_belowEq anllr) anlr))
		# `X < 2^32` and its stack word `X * 2^32` are 64-bit words; so is a sum of two numbers below `2^32`
		(theorem F fem_w32 ((X class)) #"pNat X -> paLT X u100000000 -> ws_w64 X"
			'(exp @ iand anl (cv_trD anl anr (La1i cv_kM))))
		(theorem F fem_w32w ((X Xw class))
			#"pNat X -> paLT X u100000000 -> pMul X u100000000 = Xw -> ws_w64 Xw"
			'(exp @ exp @ sylc fem_w64Eq anr
				(iand (sylc pMulNat (Lsyl anl anl) (La1i tu100000000))
					(cv_mulLtD (Lsyl anl anl) (Lsyl anr anl)))))
		(theorem F fem_w32add ((A B C class))
			#"pNat A -> paLT A u100000000 -> pNat B -> paLT B u100000000 -> pAdd A B = C -> ws_w64 C"
			'(exp @ exp @ exp @ exp @ sylc fem_w64Eq anr
				(iand (sylc pAddNat (Lsyl an3l anl) (Lsyl anlr anl))
					(cv_addLtD (Lsyl an3l anl) (Lsyl anlr anl) (Lsyl anllr anl) (Lsyl anr anl)))))
		(theorem F fem_opShrW ((P X Xw class) (w set))
			#"pNat X -> paLT X u100000000 -> pMul X u100000000 = Xw -> fer_op word_V P ir_fShr32 (ir_l2 Xw w) X"
			'(exp @ exp @ mpbid (Lsyl fem_opCongQ @ sylc ir_pairEq anr (La1i mEqId))
				(sylc fem_opShr (Lsyl anl anl) (Lsyl anr anl))))
		(theorem F fem_opShlW ((P B Bw class) (w set))
			#"pNat B -> paLT B u100000000 -> pMul B u100000000 = Bw -> fer_op word_V P ir_fShl32 (ir_l2 B w) Bw"
			'(exp @ exp @ mpbid (Lsyl fem_opCongX anr) (sylc fem_opShl (Lsyl anl anl) (Lsyl anr anl))))
		# `fer-by` with `store8`: a stored world counts as one more update in the context depth
		(define fem-by
			(fer-walker '(fe_up fe_st) (lambda (k) (if (equal? (cadr k) '(ir_eStore8)) 'fem_wStore 'fer_wSet))))))
