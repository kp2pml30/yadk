# Transpiled once from R3.2.2/bk/stepOp.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk stepOp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk flow) F) R3.2.2/bk/flow:)
		(prefix (only (R3.2.2 bk facts) F) R3.2.2/bk/facts:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 a64 sem) a64-lt a64-nat a64-suc))
	(export F bkO-ap bkO-mp bkO-pj bkO-up bkO-app bkO-oct3 bkO-e3 bkO-gD bkO-ns bkO-nn bkO-tagNe bkO-insOp bkO-sx bkO-blk bkO-L bkO-Ls)
	(begin
		(define F (unit "R3.2.2/bk/stepOp"))
		(import-unit F R3.2.2/bk/flow:F)
		(import-unit F R3.2.2/bk/facts:F)
		(define bkO-ap
			(mm1-fix-variadic
				(lambda (bkO-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define bkO-mp
			(mm1-fix-variadic
				(lambda (bkO-mp %args)
					(let* ((f (list-ref %args 0)) (hs (list-tail %args 1)))
						(foldl hs f (lambda (acc x) (list 'ax_mp x acc)))))))
		(define (bkO-pj i n) (if (= n 1) 'Lid (if (= i n) 'anr (list 'Lsyl (bkO-pj i (- n 1)) 'anl))))
		# Small numerals
		(theorem F bkO_n3 () #"pNat (Tb1 u1)"
			'(gd1 tu1))
		(theorem F bkO_n4 () #"pNat u4"
			'(gd0 tu2))
		(theorem F bkO_lt01 () #"paLT mz u1"
			'wrImg_lt01)
		(theorem F bkO_lt12 () #"paLT u1 u2"
			'wrW_y1)
		(theorem F bkO_lt23 () #"paLT u2 (Tb1 u1)"
			'(ordLtSuccSelf tu2))
		(theorem F bkO_lt34 () #"paLT (Tb1 u1) u4"
			'(mpbi (ordLtCongR wrW_s3) (ordLtSuccSelf bkO_n3)))
		(theorem F bkO_lt02 () #"paLT mz u2"
			'wrW_y0)
		(theorem F bkO_lt03 () #"paLT mz (Tb1 u1)"
			(bkO-mp 'ordTrans 'pZeroNat 'bkO_lt02 'bkO_lt23))
		(theorem F bkO_lt04 () #"paLT mz u4"
			(bkO-mp 'ordTrans 'pZeroNat 'bkO_lt03 'bkO_lt34))
		(theorem F bkO_lt13 () #"paLT u1 (Tb1 u1)"
			(bkO-mp 'ordTrans 'tu1 'bkO_lt12 'bkO_lt23))
		(theorem F bkO_lt14 () #"paLT u1 u4"
			(bkO-mp 'ordTrans 'tu1 'bkO_lt13 'bkO_lt34))
		(theorem F bkO_lt24 () #"paLT u2 u4"
			(bkO-mp 'ordTrans 'tu2 'bkO_lt23 'bkO_lt34))
		(theorem F bkO_ne01 () #"~ mz = u1"
			'(lit_lessNe pZeroNat bkO_lt01))
		(theorem F bkO_ne02 () #"~ mz = u2"
			'(lit_lessNe pZeroNat bkO_lt02))
		(theorem F bkO_ne03 () #"~ mz = Tb1 u1"
			'(lit_lessNe pZeroNat bkO_lt03))
		(theorem F bkO_ne04 () #"~ mz = u4"
			'(lit_lessNe pZeroNat bkO_lt04))
		(theorem F bkO_ne12 () #"~ u1 = u2"
			'(lit_lessNe tu1 bkO_lt12))
		(theorem F bkO_ne13 () #"~ u1 = Tb1 u1"
			'(lit_lessNe tu1 bkO_lt13))
		(theorem F bkO_ne14 () #"~ u1 = u4"
			'(lit_lessNe tu1 bkO_lt14))
		(theorem F bkO_ne23 () #"~ u2 = Tb1 u1"
			'(lit_lessNe tu2 bkO_lt23))
		(theorem F bkO_ne24 () #"~ u2 = u4"
			'(lit_lessNe tu2 bkO_lt24))
		(theorem F bkO_ne34 () #"~ Tb1 u1 = u4"
			'(lit_lessNe bkO_n3 bkO_lt34))
		# `X + 1` is the successor of `X`
		(theorem F bkO_add1 ((X class)) #"pNat X -> pAdd X u1 = ms X"
			'(mEqTrd (La1i (ax_mp (ax_mp wrW_s0 Teqcom) Taddeq2))
				(mEqTrd (sylc pAddS Lid (La1i pZeroNat)) (Lsyl Tsuceq pAdd0))))
		# A set below a natural is a natural
		(def F local bkO_pd ((dummy a b set)) class #"{b | finiteNat b /\ A. a (zSucc a b -> finiteNat a)}")
		(theorem F bkO_pdAt ((t set) (bound a set))
			#"t ec. bkO_pd <-> finiteNat t /\ A. a (zSucc a t -> finiteNat a)"
			'(!! mBeta aux1 @ aneqd finiteCEq @ aleqd @ imeq1d succEqR))
		(theorem F bkO_pdInd () #"zIndC bkO_pd"
			'(iani
				(!! ax_gen z @ mpbird (La1i bkO_pdAt) @ iand finiteZero @ !! iald a @ exp @ sylc absurd
					(Lsyl eal anl) (Lsyl succHas anr))
				(!! ax_gen a @ !! ax_gen b @ exp @ mpbird (La1i bkO_pdAt) @ iand
					(sylc finiteStep (Lsyl anl @ Lsyl (bi1i (!! bkO_pdAt aux1)) anl) anr)
					(!! iald c @ exp @ mpbid (Lsyl finiteCEq @ sylc succInjective (Lsyl anr anl) anr)
						(Lsyl anl @ Lsyl (bi1i (!! bkO_pdAt aux2)) @ Lsyl anl anl)))))
		(theorem F bkO_predFin ((bound a b set)) #"finiteNat b -> zSucc a b -> finiteNat a"
			'(Lsyl (Lsyl eal @ Lsyl anr @ bi1i bkO_pdAt) @ ax_mp bkO_pdInd finiteInduction))
		(def F local bkO_pp ((a set) (dummy c d set)) class
			#"{d | A. c (zPlus a d c -> finiteNat c -> finiteNat a)}")
		(theorem F bkO_ppAt ((a t set) (bound c set))
			#"t ec. bkO_pp a <-> A. c (zPlus a t c -> finiteNat c -> finiteNat a)"
			'(!! mBeta aux1 @ aleqd @ imeq1d foldL))
		(theorem F bkO_ppInd ((a set)) #"zIndC (bkO_pp a)"
			'(iani
				(!! ax_gen e @ mpbird (La1i bkO_ppAt) @ !! iald c @ exp @ exp @ mpbid
					(Lsyl finiteCEq @ mpbid (Lsyl plusZero anll) anlr) anr)
				(!! ax_gen d @ !! ax_gen d2 @ exp @ mpbird (La1i bkO_ppAt) @ !! iald r @ exp @ exp @ !!
					opsUse c (mpbid (Lsyl plusSucc @ Lsyl anr anll) anlr) @ Lmpd
					(sylc bkO_predFin (Lsyl anr anl) (Lsyl anr anr)) @ Lmpd (Lsyl anl anr) @ Lsyl eal @
					Lsyl (bi1i bkO_ppAt) @ Lsyl anl an3l)))
		(theorem F bkO_plusFin ((bound a d c set)) #"finiteNat d -> zPlus a d c -> finiteNat c -> finiteNat a"
			'(Lsyl (Lsyl eal @ bi1i bkO_ppAt) @ ax_mp bkO_ppInd finiteInduction))
		# `paLT` only holds below a natural for naturals
		(theorem F bkO_ltFin ((bound n set) (B class)) #"paLT n B -> pNat B -> finiteNat n"
			`(exp @ !! opsUse d anl @ !! opsUse m (La1i successorExists) @ !! opsUse c
				(Lsyl plusTotal @ Lsyl anl anlr) @ !! opsUse b (Lsyl anr an3l) @ !! opsUse e (La1i ax_6) @
				sylc bkO_predFin
				,(bkO-ap 'bkO_plusFin `(Lsyl anl ,(bkO-pj 2 6)) (bkO-pj 4 6)
					`(mpbird
						(Lsyl finiteCEq
							(sylc labelUnique (mEqTrd (!! opsAddPick m e c (Lsyl mSuccBridge ,(bkO-pj 3 6)) (Lsyl (bi2i mSetEq) ,(bkO-pj 6 6)) (mpbird (Lsyl finiteCEq ,(bkO-pj 6 6)) (Lsyl anl ,(bkO-pj 2 6))) (mpbird (Lsyl foldL ,(bkO-pj 6 6)) ,(bkO-pj 4 6))) (Lsyl anr ,(bkO-pj 2 6))) (Lsyl anr ,(bkO-pj 5 6))))
						(Lsyl anl ,(bkO-pj 5 6)))) ,(bkO-pj 3 6)))
		# Congruences
		(theorem F bkO_atP ((M P Q K B class)) #"P = Q -> (a64_at M P K B <-> a64_at M Q K B)"
			'(aneqd (Lsyl wrW_fetchCong Taddeq1) (Lsyl Teqeq1 @ Lsyl wrW_byteCong Taddeq1)))
		(theorem F bkO_atB ((M P K A B class)) #"A = B -> (a64_at M P K A <-> a64_at M P K B)"
			'(aneq2d Teqeq2))
		(theorem F bkO_wordCong ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F bkO_stateP ((M P Q R class)) #"P = Q -> (x_state M P R <-> x_state M Q R)"
			(with-dummies (aux1) '(aneq1d @ aneq2d bkO_wordCong)))
		(theorem F bkO_atM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq2d wrW_atCongM))
		(theorem F bkO_addrCong ((K J class)) #"K = J -> bk_addr K = bk_addr J"
			'(Lsyl Taddeq2 Tmuleq2))
		(theorem F bkO_phCong ((L K J class) (c0 r set)) #"K = J -> (bk_ph L c0 K r <-> bk_ph L c0 J r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) '(exeqd @ exeqd @ exeqd @ aneq1d @ aneq1d Teqeq1)))
		(theorem F bkO_padCong ((A B J K class) (bound i set))
			#"A = B -> J = K -> (A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at A i = bk_nopB) <-> A. i (pNat i -> ~ paLT i K -> paLT i bk_ten -> x_at B i = bk_nopB))"
			'(exp @ aleqd @ imeq2d @ imeqd (noteqd @ Lsyl ordLtCongR anr)
				(imeq2d @ Lsyl Teqeq1 @ Lsyl bkO_atM anl)))
		(theorem F bkO_effCong ((R S J V J2 V2 class))
			#"J = J2 -> V = V2 -> (x_movEffect R S J V <-> x_movEffect R S J2 V2)"
			'(exp @ aneqd (Teqeqd (Lsyl x_atCong anl) anr) (!! aleqd aux1 @ imeq1d @ noteqd @ Lsyl Teqeq2 anl)))
		(theorem F bkO_arithCong ((R S J V J2 V2 class))
			#"J = J2 -> V = V2 -> (a64_arith R S J V <-> a64_arith R S J2 V2)"
			'(exp @ aneqd (aneq1d @ Teqeqd (Lsyl x_atCong anl) anr)
				(!! aleqd aux1 @ imeq1d @ noteqd @ Lsyl Teqeq2 anl)))
		(theorem F bkO_wrapCong ((X Y class)) #"X = Y -> a64_wrap X = a64_wrap Y"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d word_remCongT))
		(theorem F bkO_fetchImmP ((M P Q class)) #"P = Q -> (x_fetchImm M P <-> x_fetchImm M Q)"
			(let* ((f '(Lsyl wrW_fetchCong Taddeq1)) (f4 `(aneqd (aneqd (aneqd ,f ,f) ,f) ,f)))
				`(aneqd ,f4 ,f4)))
		(theorem F bkO_immP ((M P Q class)) #"P = Q -> x_imm M P = x_imm M Q"
			(let* ((c '(Lsyl wrW_byteCong Taddeq1)))
				`(x_digitEq ,c
					(x_digitEq ,c
						(x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c ,c)))))))))
		(theorem F bkO_cfgR ((p r r2 t c set)) #"r =s r2 -> (a64_cfg p r t c <-> a64_cfg p r2 t c)"
			'(!! exeqd aux1 @ aneq1d fOpL))
		# A configuration at a new rip keeps `x_state` with an equal bank
		(theorem F bkO_stateMove ((M P Q R S class)) #"x_state M P R -> x_word Q -> R = S -> x_state M Q S"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ iand (iand (Lsyl anll anll) anlr)
					(mpbid (Lsyl (aleqd @ imeq2d @ Lsyl bkO_wordCong bkO_atM) anr) (Lsyl anr anll)))))
		# A GPR of a live bank holds a word
		(theorem F bkO_regWord ((M P R J class))
			#"x_state M P R -> pNat J -> paLT J u10 -> x_word (x_reg R J)"
			'(exp @ exp @ !! opsUseNat j anlr @ mpbid (Lsyl bkO_wordCong @ Lsyl x_atCong anrr) @ Lmpd
				(iand anrl @ word_cmpLtStep (Lsyl bNatCv anrl) @ mpbird (Lsyl word_ltCongL anrr)
					(Lsyl anr anl)) @ Lsyl eal @ Lsyl anr @ Lsyl anll anl))
		# Order
		(theorem F bkO_ltNe ((A B class)) #"pNat A -> paLT A B -> ~ A = B"
			'(exp @ mtd (Lsyl ordIrrefl anl) (exp @ mpbid (Lsyl ordLtCongR @ Lsyl Teqcom anr) anlr)))
		(theorem F bkO_ltAddR ((A B C class)) #"pNat A -> pNat C -> paLT A B -> paLT A (pAdd B C)"
			'(exp @ exp @ !! opsUse d anr @ word_ltI (sylc pAddNat (Lsyl bNatCv anrl) anllr)
				(mEqTrd (opsSym @ Daddass (Lsyl pSuccNat an3l) (Lsyl bNatCv anrl) anllr)
					(Lsyl Taddeq1 anrr))))
		(theorem F bkO_ltTb0 ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT A (Tb0 B)"
			'bkO_ltAddR)
		(theorem F bkO_ltTb1 ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT A (Tb1 B)"
			`(exp @ exp @ word_cmpLtStep anll ,(bkO-ap 'bkO_ltTb0 'anll 'anlr 'anr)))
		# Not below `B + 1` is at least `B + 1`
		(theorem F bkO_geLt ((A B class)) #"pNat A -> pNat B -> ~ paLT A (ms B) -> paLT B A"
			'(exp @ exp @ Lmpd (sylc word_compare anll (Lsyl pSuccNat anlr)) @ eord (La1i Lid)
				(Lsyl absurd anr)))
		(theorem F bkO_nEsc () #"pNat x_escape"
			'(anli wrCode_byteEsc))
		(theorem F bkO_nRex () #"pNat x_rexW"
			'(anli wrCode_byteRex))
		# A REX prefix is no `0F`
		(theorem F bkO_rexNe ((R B class)) #"a64_bit R -> a64_bit B -> ~ a64_rex R B = x_escape"
			`(exp @ mtd
				,(bkO-ap 'bkO_ltNe '(La1i bkO_nEsc)
					(bkO-ap 'bkO_ltAddR '(La1i bkO_nEsc)
						'(sylc pAddNat (sylc pMulNat (La1i bkO_n4) (Lsyl wrCode_flagNat anl))
							(Lsyl wrCode_flagNat anr)) '(La1i x_prefixLt))) (La1i Teqcom)))
		(theorem F bkO_ltEscNop () #"paLT x_escape bk_nopB"
			(bkO-mp 'bkO_ltTb0 'bkO_nEsc 'bkO_nRex 'x_prefixLt))
		(theorem F bkO_nopNe () #"~ bk_nopB = x_escape"
			`(mt Teqcom ,(bkO-mp 'bkO_ltNe 'bkO_nEsc 'bkO_ltEscNop)))
		(theorem F bkO_n7 () #"pNat (Tb1 (Tb1 u1))"
			'(gd1 bkO_n3))
		(theorem F bkO_n14 () #"pNat (Tb0 (Tb1 (Tb1 u1)))"
			'(gd0 bkO_n7))
		(theorem F bkO_lt1_14 () #"paLT u1 (Tb0 (Tb1 (Tb1 u1)))"
			(bkO-mp 'bkO_ltTb0 'tu1 'bkO_n7 (bkO-mp 'bkO_ltTb1 'tu1 'bkO_n3 'bkO_lt13)))
		(theorem F bkO_ltEsc28 () #"paLT x_escape (Tb0 (Tb0 (Tb1 (Tb1 u1))))"
			'(mpbi (word_ltCongL @ ax_mp bkO_n14 bkO_add1) @ ax_mp tru @ bytes_shiftLt (La1i bkO_n14)
				(La1i tu1) (La1i bkO_lt1_14)))
		(theorem F bkO_n28 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 u1))))"
			'(gd0 bkO_n14))
		(theorem F bkO_n56 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))"
			'(gd0 bkO_n28))
		(theorem F bkO_n113 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))"
			'(gd1 bkO_n56))
		(theorem F bkO_jrcxzNe () #"~ Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) = x_escape"
			`(mt Teqcom
				,(bkO-mp 'bkO_ltNe 'bkO_nEsc
					(bkO-mp 'bkO_ltTb1 'bkO_nEsc 'bkO_n113
						(bkO-mp 'bkO_ltTb1 'bkO_nEsc 'bkO_n56
							(bkO-mp 'bkO_ltTb0 'bkO_nEsc 'bkO_n28 'bkO_ltEsc28))))))
		# ============================================================================================================
		# Slot steps: one instruction of a slot at `bk_addr K` from an invariant configuration. General in the slot
		# and in the phase that follows; usable by every phase lemma.
		# ============================================================================================================
		# `bk_next` from a first octet other than `0F`, successor invariants and a successor
		(theorem F bkO_nextI
			((bound w set) (G wff) (L B class) (c0 tr p r t set) (hcfg #"G -> a64_cfg p r tr t")
				(hat #"G -> a64_at (bk_image L) p mz B") (hne #"G -> ~ B = x_escape")
				(hs #"G -> iterEdge t w (a64_step (bk_image L)) -> bk_inv L c0 tr w")
				(hl #"G -> E. w iterEdge t w (a64_step (bk_image L))"))
			#"G -> bk_next L c0 tr t"
			`(iand (iand (!! iald w hs) (Lsyl orl hl))
				(!! iald p2 @ !! iald r2 @ !! iald u @ !! iald bit @ exp @ exp @ sylc absurd
					,(bkO-ap 'a64_notExit
						'(mpbid (Lsyl bkO_atP (Lsyl anl (sylc a64_cfgInj (Lsyl hcfg anll) anlr)))
							(Lsyl hat anll)) '(Lsyl hne anll)) anr)))
		# Successor invariants from a step characterization
		(theorem F bkO_succ
			((bound w p2 r2 set) (G wff) (L class) (c0 tr t set) (e (wff p2 r2))
				(hn #"G -> (iterEdge t w (a64_step (bk_image L)) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ e))")
				(hi #"G /\ (a64_cfg p2 r2 tr w /\ e) -> bk_inv L c0 tr w"))
			#"G -> iterEdge t w (a64_step (bk_image L)) -> bk_inv L c0 tr w"
			'(sylbid hn @ !! opsElim p2 @ !! opsElim r2 @ exp hi))
		# Invariant case 2: at the start of slot `K` in a phase
		(theorem F bkO_invSlot
			((bound p r set) (G (wff p r)) (L K class) (c0 tr w set) (h1 #"G -> a64_cfg p r tr w")
				(h2 #"G -> x_state (bk_image L) p r") (h3 #"G -> pNat K") (h4 #"G -> p = bk_addr K")
				(h5 #"G -> bk_ph L c0 K r"))
			#"G -> bk_inv L c0 tr w"
			(with-dummies (aux1 aux2)
				'(!! opsUseNat k h3 @ Lsyl iex @ Lsyl iex @ iand (Lsyl h1 anl) @ iand (Lsyl h2 anl) @ Lsyl orl
					@ Lsyl orr @ Lsyl iex @ iand
					(mEqTrd (Lsyl h4 anl) (Lsyl bkO_addrCong @ opsSym @ Lsyl anr anr))
					(mpbird (Lsyl bkO_phCong @ Lsyl anr anr) (Lsyl h5 anl)))))
		# Invariant case 3: in the NOP padding of slot `K` from offset `J`, in the phase of slot `K + 1`
		(theorem F bkO_invPad
			((bound p r i set) (G (wff p r)) (L K J E0 class) (c0 tr w set) (h1 #"G -> a64_cfg p r tr w")
				(h2 #"G -> x_state (bk_image L) p r") (h3 #"G -> pNat K") (h4 #"G -> paLT K (bk_total L)")
				(h5 #"G -> pNat J") (h6 #"G -> paLT J bk_ten") (h7 #"G -> p = pAdd (bk_addr K) J")
				(h8 #"G -> x_at (bk_E L) K = E0") (h9 #"G -> bytes_seq E0 bk_ten")
				(h10 #"G -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at E0 i = bk_nopB)")
				(h11 #"G -> bk_ph L c0 (ms K) r"))
			#"G -> bk_inv L c0 tr w"
			(mm1-proof
				(let* ((Ek '(mEqTrd (Lsyl x_atCong (Lsyl anr anlr)) (Lsyl h8 anll))))
					(refine
						`(!! opsUseNat k h3
							(!! opsUseNat j (Lsyl h5 anl)
								(Lsyl iex (Lsyl iex (iand (Lsyl h1 anll) (iand (Lsyl h2 anll) (Lsyl orr (Lsyl iex (Lsyl iex (iand (iand (Lsyl bNatCv (Lsyl anl anlr)) (mpbird (Lsyl word_ltCongL (Lsyl anr anlr)) (Lsyl h4 anll))) (iand (iand (Lsyl bNatCv anrl) (mpbird (Lsyl word_ltCongL anrr) (Lsyl h6 anll))) (iand (mEqTrd (Lsyl h7 anll) (opsSym (sylc pAddEq (Lsyl bkO_addrCong (Lsyl anr anlr)) anrr))) (iand (mpbird (Lsyl wrW_seqCongM ,Ek) (Lsyl h9 anll)) (iand (mpbid (sylc bkO_padCong (opsSym ,Ek) (opsSym anrr)) (Lsyl h10 anll)) (mpbird (Lsyl bkO_phCong (Lsyl Tsuceq (Lsyl anr anlr))) (Lsyl h11 anll))))))))))))))))))))
		# Octet `J` of slot `K` at rip `p = bk_addr K`
		(theorem F bkO_oct
			((G wff) (L K E0 J B class) (p set) (hok #"G -> bk_ok L") (hk #"G -> pNat K")
				(hkl #"G -> paLT K (bk_total L)") (hE #"G -> x_at (bk_E L) K = E0")
				(hseq #"G -> bytes_seq E0 bk_ten") (hp #"G -> p = bk_addr K") (hj #"G -> pNat J")
				(hjl #"G -> paLT J bk_ten") (hb #"G -> x_at E0 J = B"))
			#"G -> a64_at (bk_image L) p J B"
			`(mpbird (Lsyl bkO_atP hp) @ mpbird (sylc a64_atShift (Lsyl bk_addrNat hk) hj) @ mpbid
				(Lsyl bkO_atB @ mEqTrd (Lsyl bkO_atM hE) hb)
				,(bkO-ap 'bk_imageAt 'hok 'hk 'hkl '(mpbird (Lsyl wrW_seqCongM hE) hseq) 'hj 'hjl)))
		# The rip `bk_addr K + J` of a slot octet is a word
		(theorem F bkO_ripWord
			((G wff) (L K E0 J class) (p set) (hok #"G -> bk_ok L") (hk #"G -> pNat K")
				(hkl #"G -> paLT K (bk_total L)") (hE #"G -> x_at (bk_E L) K = E0")
				(hseq #"G -> bytes_seq E0 bk_ten") (hj #"G -> pNat J") (hjl #"G -> paLT J bk_ten")
				(hp #"G -> p = pAdd (bk_addr K) J"))
			#"G -> x_word p"
			`(mpbird (Lsyl bkO_wordCong hp)
				,(bkO-ap 'bk_addrWord 'hok 'hk 'hkl '(mpbird (Lsyl wrW_seqCongM hE) hseq) 'hj 'hjl)))
		# The rip just past a slot is a word: octet 9 is fetched, so below `2^47`
		(theorem F bkO_nextWord
			((G wff) (L K class) (hok #"G -> bk_ok L") (hk #"G -> pNat K") (hkl #"G -> paLT K (bk_total L)")
				(hseq #"G -> bytes_seq (x_at (bk_E L) K) bk_ten"))
			#"G -> x_word (pAdd (bk_addr K) bk_ten)"
			(let*
				((n9 '(gd1 bkO_n4)) (pA '(Lsyl bk_addrNat hk)) (pY `(sylc pAddNat ,pA (La1i ,n9)))
					(at (bkO-ap 'bk_imageAt 'hok 'hk 'hkl 'hseq `(La1i ,n9) '(La1i wrW_m9)))
					(lt47
						`(mpbid (Lsyl word_ltCongL (Lsyl pAdd0 ,pY))
							(ripCanonical (Lsyl bk_imageElf hok) (Lsyl anll (Lsyl anl ,at)))))
					(w4 (lambda (x) `(spanWiden4 (Lsyl pSuccNat ,pY) ,x)))
					(lt64
						`(Lsyl anr
							,(w4
								(w4 (w4 (w4 `(iand (La1i tu1000000000000) (ripSuccLtDouble ,pY (La1i tu800000000000) ,lt47)))))))))
				`(mpbird
					(Lsyl bkO_wordCong
						(mEqTrd (La1i (ax_mp (ax_mp wrW_s9 Teqcom) Taddeq2)) (sylc pAddS ,pA (La1i ,n9))))
					(iand (Lsyl pSuccNat ,pY) ,lt64))))
		# The padding of the slot forms
		(theorem F bkO_pad3 ((B C D class) (bound i set))
			#"A. i (pNat i -> ~ paLT i (Tb1 u1) -> paLT i bk_ten -> x_at (bk_e3 B C D) i = bk_nopB)"
			`(ax_gen @ exp @ exp ,(bkO-ap 'bk_e3Pad 'anll (bkO-ap 'bkO_geLt 'anll '(La1i tu2) 'anlr) 'anr)))
		(theorem F bkO_pad2 ((B C class) (bound i set))
			#"A. i (pNat i -> ~ paLT i u2 -> paLT i bk_ten -> x_at (bk_e2 B C) i = bk_nopB)"
			`(ax_gen @ exp @ exp
				,(bkO-ap 'bk_e2Pad 'anll
					(bkO-ap 'bkO_geLt 'anll '(La1i tu1)
						'(mpbird (noteqd (La1i (ax_mp wrW_s1 ordLtCongR))) anlr)) 'anr)))
		(theorem F bkO_pad1 ((bound i set))
			#"A. i (pNat i -> ~ paLT i u1 -> paLT i bk_ten -> x_at bk_eNop i = bk_nopB)"
			'(ax_gen @ exp @ exp @ sylc bk_eNopAt anll anr))
		(define (bkO-up e) (list 'Lsyl e 'anl))
		(define bkO-app
			(mm1-fix-variadic
				(lambda (bkO-app %args)
					(let* ((a (list-ref %args 0)) (bs (list-tail %args 1)))
						(if (null? bs) a
							(if (null? a) (mm1-apply-spread bkO-app bs)
								(cons (car a) (mm1-apply-spread bkO-app (cdr a) bs))))))))
		(define (bkO-oct3 seq at)
			(list
				(list 'bkO_oct 'hok 'hk 'hkl 'hE seq 'hp '(La1i pZeroNat) '(La1i wrW_m0)
					(list 'La1i (list 'anli at)))
				(list 'bkO_oct 'hok 'hk 'hkl 'hE seq 'hp '(La1i tu1) '(La1i wrW_m1)
					(list 'La1i (list 'anli (list 'anri at))))
				(list 'bkO_oct 'hok 'hk 'hkl 'hE seq 'hp '(La1i tu2) '(La1i wrW_m2)
					(list 'La1i (list 'anri (list 'anri at))))))
		# `MOV D, S` in slot `K`, falling into the padding at offset 3
		(theorem F bkO_slotMovR
			((bound r2 set) (G wff) (L K S D class) (c0 tr p r t set) (hok #"G -> bk_ok L")
				(hk #"G -> pNat K") (hkl #"G -> paLT K (bk_total L)")
				(hE #"G -> x_at (bk_E L) K = bk_eMovR S D") (hs #"G -> pNat S") (hsl #"G -> paLT S u10")
				(hd #"G -> pNat D") (hdl #"G -> paLT D u10") (hp #"G -> p = bk_addr K")
				(hst #"G -> x_state (bk_image L) p r") (hcfg #"G -> a64_cfg p r tr t")
				(hph #"G -> x_movEffect r r2 D (x_reg r S) -> bk_ph L c0 (ms K) r2"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let ((hS '(sylc bk_hiLo hs hsl)))
					(let ((hD '(sylc bk_hiLo hd hdl)))
						(let
							((bits (list `(Lsyl anll ,hS) `(Lsyl anlr ,hS) `(Lsyl anll ,hD) `(Lsyl anlr ,hD))))
							(let ((seq (bkO-ap 'bk_eMovRSeq 'hs 'hsl 'hd 'hdl)))
								(let ((os (bkO-oct3 seq 'bk_eMovRAt))) (let ((pre (bkO-app (list 'hst) bits os (list 'hcfg)))) (let ((up bkO-up)) (tac-bind (tac-bind (mm1-call up 'hp) (lambda (%u1) (tac-return `(mEqTrd (Lsyl anl anrr) (Lsyl Taddeq1 ,%u1))))) (lambda (peq) (tac-bind (tac-bind (mm1-call up 'hok) (lambda (%u2) (tac-bind (mm1-call up 'hk) (lambda (%u3) (tac-bind (mm1-call up 'hkl) (lambda (%u4) (tac-bind (mm1-call up 'hE) (lambda (%u5) (tac-bind (mm1-call up seq) (lambda (%u6) (tac-return `(bkO_ripWord ,%u2 ,%u3 ,%u4 ,%u5 ,%u6 (La1i bkO_n3) (La1i wrW_m3) ,peq)))))))))))) (lambda (word) (tac-bind (tac-bind (mm1-call up 'hst) (lambda (%v8) (tac-bind (tac-bind (mm1-map up bits) (lambda (%v7) (tac-return (bkO-app %v7 (list '(Lsyl anr anrr) word))))) (lambda (%v9) (tac-return (mm1-apply-spread bkO-ap 'a64_movRState %v8 %v9)))))) (lambda (st2) (tac-bind (tac-bind (mm1-call up `(Lsyl anr ,hD)) (lambda (%u10) (tac-bind (mm1-call up `(Lsyl x_atCong (Lsyl anr ,hS))) (lambda (%u11) (tac-return `(mpbid (sylc bkO_effCong ,%u10 ,%u11) (Lsyl anr anrr))))))) (lambda (effC) (tac-bind (tac-bind (mm1-call up 'hk) (lambda (%u12) (tac-bind (mm1-call up 'hkl) (lambda (%u13) (tac-bind (mm1-call up 'hE) (lambda (%u14) (tac-bind (mm1-call up seq) (lambda (%u15) (tac-bind (mm1-call up 'hph) (lambda (%u16) (tac-return `(bkO_invPad anrl ,st2 ,%u12 ,%u13 (La1i bkO_n3) (La1i wrW_m3) ,peq ,%u14 ,%u15 (La1i bkO_pad3) (Lmpd ,effC ,%u16))))))))))))) (lambda (inv) (with-dummies (aux1 aux2 aux3) `(bkO_nextI hcfg ,(car os) (sylc bkO_rexNe ,(mm1-nth 0 bits) ,(mm1-nth 2 bits)) (bkO_succ ,(mm1-apply-spread bkO-ap 'a64_movRNext pre) ,inv) ,(mm1-apply-spread bkO-ap 'a64_movRLive pre))))))))))))))))))))))
		(define (bkO-e3 seqL atL nextL liveL mk)
			(mm1-lazy
				(let ((hS '(sylc bk_hiLo hs hsl)))
					(let ((hD '(sylc bk_hiLo hd hdl)))
						(let
							((bits (list `(Lsyl anll ,hS) `(Lsyl anlr ,hS) `(Lsyl anll ,hD) `(Lsyl anlr ,hD))))
							(let ((seq (bkO-ap seqL 'hs 'hsl 'hd 'hdl)))
								(let ((os (bkO-oct3 seq atL))) (let ((pre (bkO-app (list 'hst) bits os (list 'hcfg)))) (let ((up bkO-up)) (tac-bind (tac-bind (mm1-call up 'hp) (lambda (%u27) (tac-return `(mEqTrd (Lsyl anl anrr) (Lsyl Taddeq1 ,%u27))))) (lambda (peq) (tac-bind (tac-bind (mm1-call up 'hok) (lambda (%u28) (tac-bind (mm1-call up 'hk) (lambda (%u29) (tac-bind (mm1-call up 'hkl) (lambda (%u30) (tac-bind (mm1-call up 'hE) (lambda (%u31) (tac-bind (mm1-call up seq) (lambda (%u32) (tac-return `(bkO_ripWord ,%u28 ,%u29 ,%u30 ,%u31 ,%u32 (La1i bkO_n3) (La1i wrW_m3) ,peq)))))))))))) (lambda (word) (tac-bind (mm1-call mk '(Lsyl anr anrr) word hS hD) (lambda (sp) (tac-bind (tac-bind (mm1-call up 'hk) (lambda (%u33) (tac-bind (mm1-call up 'hkl) (lambda (%u34) (tac-bind (mm1-call up 'hE) (lambda (%u35) (tac-bind (mm1-call up seq) (lambda (%u36) (tac-return `(bkO_invPad anrl ,(car sp) ,%u33 ,%u34 (La1i bkO_n3) (La1i wrW_m3) ,peq ,%u35 ,%u36 (La1i bkO_pad3) ,(mm1-nth 1 sp))))))))))) (lambda (inv) (with-dummies (aux1 aux2 aux3) `(bkO_nextI hcfg ,(car os) (sylc bkO_rexNe ,(mm1-nth 0 bits) ,(mm1-nth 2 bits)) (bkO_succ ,(mm1-apply-spread bkO-ap nextL pre) ,inv) ,(mm1-apply-spread bkO-ap liveL pre))))))))))))))))))))
		(define (bkO-gD hD) (bkO-up `(Lsyl anr ,hD)))
		# `ADD D, S` in slot `K`, falling into the padding at offset 3
		(theorem F bkO_slotAdd
			((bound r2 set) (G wff) (L K S D class) (c0 tr p r t set) (hok #"G -> bk_ok L")
				(hk #"G -> pNat K") (hkl #"G -> paLT K (bk_total L)")
				(hE #"G -> x_at (bk_E L) K = bk_eAdd S D") (hs #"G -> pNat S") (hsl #"G -> paLT S u10")
				(hd #"G -> pNat D") (hdl #"G -> paLT D u10") (hp #"G -> p = bk_addr K")
				(hst #"G -> x_state (bk_image L) p r") (hcfg #"G -> a64_cfg p r tr t")
				(hph
					#"G -> a64_arith r r2 D (a64_wrap (pAdd (x_reg r D) (x_reg r S))) -> bk_ph L c0 (ms K) r2"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(bkO-e3 'bk_eAddSeq 'bk_eAddAt 'a64_addNext 'a64_addLive
					(mm1-efn
						(lambda (e word hS hD)
							(mm1-lazy
								(let* ((up bkO-up) (gD (bkO-gD hD)) (gS (bkO-gD hS)) (effC `(mpbid (sylc bkO_arithCong ,gD (Lsyl bkO_wrapCong (sylc pAddEq (Lsyl x_atCong ,gD) (Lsyl x_atCong ,gS)))) ,e)) (rw (mm1-efn (lambda (h hl) (mm1-lazy (tac-bind (tac-bind (mm1-call up 'hst) (lambda (%v37) (tac-bind (mm1-call up h) (lambda (%v38) (tac-bind (mm1-call up hl) (lambda (%v39) (tac-return (bkO-ap 'bkO_regWord %v37 %v38 %v39)))))))) (lambda (%u40) (tac-return `(Lsyl anl ,%u40))))))))) (tac-bind (tac-bind (mm1-call up 'hst) (lambda (%v43) (tac-bind (mm1-call up 'hd) (lambda (%v44) (tac-bind (mm1-call up 'hdl) (lambda (%v45) (tac-bind (tac-bind (mm1-call rw 'hd 'hdl) (lambda (%u41) (tac-bind (mm1-call rw 'hs 'hsl) (lambda (%u42) (tac-return `(Lsyl a64_wrapWord (sylc pAddNat ,%u41 ,%u42))))))) (lambda (%v46) (tac-return (bkO-ap 'a64_arithState %v43 %v44 %v45 effC %v46 word)))))))))) (lambda (%v48) (tac-bind (tac-bind (mm1-call up 'hph) (lambda (%u47) (tac-return `(Lmpd ,effC ,%u47)))) (lambda (%v49) (tac-return (list %v48 %v49)))))))))))))
		# `SUB D, S` in slot `K`, falling into the padding at offset 3
		(theorem F bkO_slotSub
			((bound r2 set) (G wff) (L K S D class) (c0 tr p r t set) (hok #"G -> bk_ok L")
				(hk #"G -> pNat K") (hkl #"G -> paLT K (bk_total L)")
				(hE #"G -> x_at (bk_E L) K = bk_eSub S D") (hs #"G -> pNat S") (hsl #"G -> paLT S u10")
				(hd #"G -> pNat D") (hdl #"G -> paLT D u10") (hp #"G -> p = bk_addr K")
				(hst #"G -> x_state (bk_image L) p r") (hcfg #"G -> a64_cfg p r tr t")
				(hph
					#"G -> a64_arith r r2 D (x_reg r2 D) -> x_word (x_reg r2 D) -> a64_wrap (pAdd (x_reg r S) (x_reg r2 D)) = a64_wrap (x_reg r D) -> bk_ph L c0 (ms K) r2"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(bkO-e3 'bk_eSubSeq 'bk_eSubAt 'a64_subNext 'a64_subLive
					(mm1-efn
						(lambda (e word hS hD)
							(mm1-lazy
								(let* ((up bkO-up) (gD (bkO-gD hD)) (gS (bkO-gD hS)) (ar `(mpbid (sylc bkO_arithCong ,gD (Lsyl x_atCong ,gD)) (Lsyl anl ,e))) (wd `(mpbid (Lsyl bkO_wordCong (Lsyl x_atCong ,gD)) (Lsyl anl (Lsyl anr ,e)))) (eq `(mpbid (Teqeqd (Lsyl bkO_wrapCong (sylc pAddEq (Lsyl x_atCong ,gS) (Lsyl x_atCong ,gD))) (Lsyl bkO_wrapCong (Lsyl x_atCong ,gD))) (Lsyl anr (Lsyl anr ,e))))) (tac-bind (tac-bind (mm1-call up 'hst) (lambda (%v50) (tac-bind (mm1-call up 'hd) (lambda (%v51) (tac-bind (mm1-call up 'hdl) (lambda (%v52) (tac-return (bkO-ap 'a64_arithState %v50 %v51 %v52 ar wd word)))))))) (lambda (%v54) (tac-bind (tac-bind (mm1-call up 'hph) (lambda (%u53) (tac-return `(Lmpd ,eq (Lmpd ,wd (Lmpd ,ar ,%u53)))))) (lambda (%v55) (tac-return (list %v54 %v55)))))))))))))
		# `MOV G, X` (imm64) in slot `K`, arriving at the start of slot `K + 1`
		(theorem F bkO_slotMovI
			((bound r2 set) (G wff) (L K Gr X class) (c0 tr p r t set) (hok #"G -> bk_ok L")
				(hk #"G -> pNat K") (hkl #"G -> paLT K (bk_total L)")
				(hE #"G -> x_at (bk_E L) K = bk_eMovI Gr X") (hg #"G -> pNat Gr") (hgl #"G -> paLT Gr u10")
				(hx #"G -> pNat X") (hxl #"G -> paLT X word_mod64") (hp #"G -> p = bk_addr K")
				(hst #"G -> x_state (bk_image L) p r") (hcfg #"G -> a64_cfg p r tr t")
				(hph #"G -> x_movEffect r r2 Gr X -> bk_ph L c0 (ms K) r2"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let ((hG '(sylc bk_hiLo hg hgl)))
					(let ((bH `(Lsyl anll ,hG)))
						(let ((bL `(Lsyl anlr ,hG)))
							(let ((seq (bkO-ap 'bk_eMovISeq 'hg 'hgl 'hx 'hxl)))
								(let ((o0 `(bkO_oct hok hk hkl hE ,seq hp (La1i pZeroNat) (La1i wrW_m0) (La1i (anli bk_eMovIAt))))) (let ((o1 `(bkO_oct hok hk hkl hE ,seq hp (La1i tu1) (La1i wrW_m1) (La1i (anri bk_eMovIAt))))) (let ((imm (bkO-ap 'bk_imageImm 'hok 'hk 'hkl 'hE 'hg 'hgl 'hx 'hxl))) (let ((fi `(mpbird (Lsyl bkO_fetchImmP hp) (Lsyl anl ,imm)))) (let ((iv `(mEqTrd (Lsyl bkO_immP hp) (Lsyl anr ,imm)))) (let ((pre (list 'hst bH bL o0 o1 fi 'hcfg))) (let ((up bkO-up)) (tac-bind (tac-bind (mm1-call up iv) (lambda (%u56) (tac-return `(mpbid (sylc bkO_effCong ,(bkO-gD hG) ,%u56) (Lsyl anr anrr))))) (lambda (effC) (tac-bind (tac-bind (mm1-call up 'hp) (lambda (%u57) (tac-return `(mEqTrd (Lsyl anl anrr) (Lsyl Taddeq1 ,%u57))))) (lambda (pnx) (tac-bind (tac-bind (mm1-call up '(Lsyl bk_addrSucc hk)) (lambda (%u58) (tac-return `(mEqTrd ,pnx (opsSym ,%u58))))) (lambda (peq) (tac-bind (tac-bind (mm1-call up `(bkO_nextWord hok hk hkl (mpbird (Lsyl wrW_seqCongM hE) ,seq))) (lambda (%u59) (tac-return `(mpbird (Lsyl bkO_wordCong ,pnx) ,%u59)))) (lambda (word) (tac-bind (tac-bind (mm1-call up 'hst) (lambda (%v60) (tac-bind (mm1-call up bH) (lambda (%v61) (tac-bind (mm1-call up bL) (lambda (%v62) (tac-bind (mm1-call up fi) (lambda (%v63) (tac-return (bkO-ap 'a64_movIState %v60 %v61 %v62 %v63 '(Lsyl anr anrr) word)))))))))) (lambda (st2) (tac-bind (tac-bind (mm1-call up 'hk) (lambda (%u64) (tac-bind (mm1-call up 'hph) (lambda (%u65) (tac-return `(bkO_invSlot anrl ,st2 (Lsyl pSuccNat ,%u64) ,peq (Lmpd ,effC ,%u65))))))) (lambda (inv) (refine `(bkO_nextI hcfg ,o0 (sylc bkO_rexNe (La1i (orl mEqId)) ,bH) (!! bkO_succ aux2 aux1 _ ,(mm1-apply-spread bkO-ap 'a64_movINext pre) ,inv) ,(mm1-apply-spread bkO-ap 'a64_movILive pre))))))))))))))))))))))))))))
		# A NOP slot: one `NOP`, into the padding at offset 1
		(theorem F bkO_slotNop
			((bound r2 set) (G wff) (L K class) (c0 tr p r t set) (hok #"G -> bk_ok L") (hk #"G -> pNat K")
				(hkl #"G -> paLT K (bk_total L)") (hE #"G -> x_at (bk_E L) K = bk_eNop")
				(hp #"G -> p = bk_addr K") (hst #"G -> x_state (bk_image L) p r")
				(hcfg #"G -> a64_cfg p r tr t") (hph #"G -> r2 = r -> bk_ph L c0 (ms K) r2"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let
					((o0
							'(bkO_oct hok hk hkl hE (La1i bk_eNopSeq) hp (La1i pZeroNat) (La1i wrW_m0)
								(La1i (ax_mp wrW_m0 (ax_mp pZeroNat bk_eNopAt))))))
					(let ((pre (list 'hst o0 'hcfg)))
						(let ((up bkO-up))
							(let ((rr '(Lsyl anl anrr)))
								(tac-bind (tac-bind (mm1-call up 'hp) (lambda (%u66) (tac-return `(mEqTrd (Lsyl anr anrr) (Lsyl Taddeq1 ,%u66))))) (lambda (peq) (tac-bind (tac-bind (mm1-call up 'hok) (lambda (%u67) (tac-bind (mm1-call up 'hk) (lambda (%u68) (tac-bind (mm1-call up 'hkl) (lambda (%u69) (tac-bind (mm1-call up 'hE) (lambda (%u70) (tac-return `(bkO_ripWord ,%u67 ,%u68 ,%u69 ,%u70 (La1i bk_eNopSeq) (La1i tu1) (La1i wrW_m1) ,peq)))))))))) (lambda (word) (tac-bind (tac-bind (mm1-call up 'hst) (lambda (%v71) (tac-return (bkO-ap 'bkO_stateMove %v71 word `(opsSym ,rr))))) (lambda (st2) (tac-bind (tac-bind (mm1-call up 'hk) (lambda (%u72) (tac-bind (mm1-call up 'hkl) (lambda (%u73) (tac-bind (mm1-call up 'hE) (lambda (%u74) (tac-bind (mm1-call up 'hph) (lambda (%u75) (tac-return `(bkO_invPad anrl ,st2 ,%u72 ,%u73 (La1i tu1) (La1i wrW_m1) ,peq ,%u74 (La1i bk_eNopSeq) (La1i bkO_pad1) (Lmpd ,rr ,%u75))))))))))) (lambda (inv) (with-dummies (aux1 aux2 aux3) `(bkO_nextI hcfg ,o0 (La1i bkO_nopNe) (bkO_succ ,(mm1-apply-spread bkO-ap 'a64_nopNext pre) ,inv) ,(mm1-apply-spread bkO-ap 'a64_nopLive pre)))))))))))))))))
		# The `jrcxz` offset 18
		(theorem F bkO_n8 () #"pNat u8"
			'(gd0 bkO_n4))
		(theorem F bkO_n16 () #"pNat u10"
			'(gd0 bkO_n8))
		(theorem F bkO_n18 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 u1))))"
			'(gd0 @ gd1 bkO_n4))
		(theorem F bkO_n227 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))))"
			'(gd1 bkO_n113))
		(theorem F bkO_e18 () #"pAdd u10 u2 = Tb0 (Tb1 (Tb0 (Tb0 u1)))"
			'(mEqTr (Taddb00 bkO_n8 tu1) @ ax_mp
				(mEqTr (Taddb01 bkO_n4 pZeroNat) @ ax_mp (ax_mp bkO_n4 pAdd0) Tb1eq) Tb0eq))
		(theorem F bkO_lt2_16 () #"paLT u2 u10"
			(bkO-mp 'bkO_ltTb0 'tu2 'bkO_n8 (bkO-mp 'bkO_ltTb0 'tu2 'bkO_n4 'bkO_lt24)))
		(theorem F bkO_lt18_32 () #"paLT (Tb0 (Tb1 (Tb0 (Tb0 u1)))) u20"
			'(mpbi (ax_mp bkO_e18 word_ltCongL) @ ax_mp tru @ bytes_shiftLt (La1i bkO_n16) (La1i tu2)
				(La1i bkO_lt2_16)))
		(theorem F bkO_lt18_128 () #"paLT (Tb0 (Tb1 (Tb0 (Tb0 u1)))) u80"
			(bkO-mp 'bkO_ltTb0 'bkO_n18 '(gd0 (gd0 bkO_n16))
				(bkO-mp 'bkO_ltTb0 'bkO_n18 '(gd0 bkO_n16) 'bkO_lt18_32)))
		(theorem F bkO_lt18_256 () #"paLT (Tb0 (Tb1 (Tb0 (Tb0 u1)))) word_mod8"
			(bkO-mp 'bkO_ltTb0 'bkO_n18 '(gd0 (gd0 (gd0 bkO_n16))) 'bkO_lt18_128))
		(theorem F bkO_e2_18 () #"pAdd u2 (Tb0 (Tb1 (Tb0 (Tb0 u1)))) = Tb0 x_lenMov"
			'(mEqTr (Taddb00 tu1 @ gd1 bkO_n4) @ ax_mp
				(mEqTr (Taddb11 pZeroNat bkO_n4) @ ax_mp (mEqTr (ax_mp (Tadd01 bkO_n4) Tsuceq) wrW_s4) Tb0eq)
				Tb0eq))
		(theorem F bkO_nTen () #"pNat x_lenMov"
			'(gd0 @ gd1 tu2))
		# `JRCXZ +18` in slot `K`: to slot `K + 2` if rcx is 0, else into the padding at offset 2
		(theorem F bkO_slotJrcxz
			((bound r2 set) (G wff) (L K E1 class) (c0 tr p r t set) (hok #"G -> bk_ok L") (hk #"G -> pNat K")
				(hkl #"G -> paLT K (bk_total L)")
				(hE #"G -> x_at (bk_E L) K = bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 u1))))")
				(hkl1 #"G -> paLT (ms K) (bk_total L)") (hE1 #"G -> x_at (bk_E L) (ms K) = E1")
				(hs1 #"G -> bytes_seq E1 bk_ten") (hp #"G -> p = bk_addr K")
				(hst #"G -> x_state (bk_image L) p r") (hcfg #"G -> a64_cfg p r tr t")
				(hph0 #"G -> r2 = r -> x_reg r x_rcx = mz -> bk_ph L c0 (ms (ms K)) r2")
				(hph1 #"G -> r2 = r -> ~ x_reg r x_rcx = mz -> bk_ph L c0 (ms K) r2"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((seq (bkO-ap 'bk_eJrcxzSeq '(La1i bkO_n18) '(La1i bkO_lt18_256)))
						(at '(bk_e2At bkO_n227 bkO_n18))
						(o0 `(bkO_oct hok hk hkl hE ,seq hp (La1i pZeroNat) (La1i wrW_m0) (La1i (anli ,at))))
						(o1 `(bkO_oct hok hk hkl hE ,seq hp (La1i tu1) (La1i wrW_m1) (La1i (anri ,at))))
						(pre (list 'hst o0 `(Lsyl anl ,o1) 'hcfg)) (dn (lambda (e) (list 'Lsyl e 'anll)))
						(cfg2 '(Lsyl anl anlr)) (rr '(Lsyl anl (Lsyl anr anlr)))
						(pP (dn '(Lsyl anl (Lsyl anlr hst)))) (cv (dn `(Lsyl anr ,o1)))
						(kk '(Lsyl pSuccNat hk))
						(tgt
							`(mEqTrd (Lsyl Taddeq2 ,cv)
								(mEqTrd (Daddass ,pP (La1i tu2) (La1i bkO_n18)) (mEqTrd (La1i (ax_mp bkO_e2_18 Taddeq2)) (mEqTrd (Lsyl Taddeq1 ,(dn 'hp)) (mEqTrd (opsSym (Daddass ,(dn '(Lsyl bk_addrNat hk)) (La1i bkO_nTen) (La1i bkO_nTen))) (mEqTrd (Lsyl Taddeq1 (opsSym ,(dn '(Lsyl bk_addrSucc hk)))) (opsSym ,(dn `(Lsyl bk_addrSucc ,kk))))))))))
						(wT
							(dn
								`(mpbird (Lsyl bkO_wordCong (Lsyl bk_addrSucc ,kk)) (bkO_nextWord hok ,kk hkl1 (mpbird (Lsyl wrW_seqCongM hE1) hs1)))))
						(ltT `(Lsyl anr (mpbird (Lsyl bkO_wordCong ,tgt) ,wT)))
						(rel
							(bkO-ap 'a64_rel8Fwd pP `(mpbird (Lsyl bNatCong ,cv) (La1i bkO_n18))
								`(mpbird (Lsyl word_ltCongL ,cv) (La1i bkO_lt18_128)) ltT))
						(peq0 `(mEqTrd (mpbid ,rel anrr) ,tgt))
						(inv0
							`(bkO_invSlot ,cfg2
								,(bkO-ap 'bkO_stateMove (dn 'hst) `(mpbird (Lsyl bkO_wordCong ,peq0) ,wT) `(opsSym ,rr))
								(Lsyl pSuccNat ,(dn kk)) ,peq0 (Lmpd anrl (Lmpd ,rr ,(dn 'hph0)))))
						(peq1 `(mEqTrd anrr (Lsyl Taddeq1 ,(dn 'hp))))
						(word1
							`(bkO_ripWord ,(dn 'hok) ,(dn 'hk) ,(dn 'hkl) ,(dn 'hE) ,(dn seq) (La1i tu2)
								(La1i wrW_m2) ,peq1))
						(inv1
							`(bkO_invPad ,cfg2 ,(bkO-ap 'bkO_stateMove (dn 'hst) word1 `(opsSym ,rr))
								,(dn 'hk) ,(dn 'hkl) (La1i tu2) (La1i wrW_m2) ,peq1 ,(dn 'hE) ,(dn seq)
								(La1i bkO_pad2) (Lmpd anrl (Lmpd ,rr ,(dn 'hph1))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
						`(bkO_nextI hcfg ,o0 (La1i bkO_jrcxzNe)
							(bkO_succ ,(mm1-apply-spread bkO-ap 'a64_jrcxzNext pre)
								(Lmpd (Lsyl anr anrr) (eord (exp ,inv0) (exp ,inv1))))
							,(mm1-apply-spread bkO-ap 'a64_jrcxzLive pre))))))
		# ============================================================================================================
		# Source side
		# ============================================================================================================
		(theorem F bkO_stateG ((p b g g2 w q s set))
			#"g =s g2 -> (ir_state p b g w q s <-> ir_state p b g2 w q s)"
			'(!! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux1 @ aneq1d @ aneq1d @ aneq2d fOpL))
		(theorem F bkO_srcAtT ((L J T U class) (c0 g s set))
			#"T = U -> (bk_srcAt L c0 J T g s <-> bk_srcAt L c0 J U g s)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				'(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq2d @ aneq2d @ aneq2d @ aneq1d @
					exeqd @ exeqd @ exeqd @ aneq2d @ aneq1d Teqeq2)))
		(theorem F bkO_opSet ((f a k set)) #"ir_isSet (ir_op f a k)"
			(bkO-mp 'ir_pairIsSet 'ir_czIsSet
				(bkO-mp 'ir_pairIsSet 'ir_setIsSet (bkO-mp 'ir_pairIsSet 'ir_setIsSet 'ir_setIsSet))))
		(theorem F bkO_srcStepW
			((bound g2 s2 o set) (G wff) (L class) (g x gg z k w n s set) (hg #"G -> zOp x g gg"))
			#"G -> E. g2 E. s2 ((zOp x g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V (bk_prog L) s o <-> ir_out word_V (bk_prog L) s2 o)) -> E. s2 (ir_state z k gg w n s2 /\ A. o (ir_out word_V (bk_prog L) s2 o -> ir_out word_V (bk_prog L) s o))"
			'(!! opsElim g2 @ !! eximd s2 @ exp @ iand
				(mpbid (Lsyl bkO_stateG @ sylc opUnique (Lsyl anl @ Lsyl anl anr) (Lsyl hg anl))
					(Lsyl anr @ Lsyl anl anr)) (Lsyl (alimi Lbi2) @ Lsyl anr anr)))
		# One node of the source pushing `x`: the source position moves to the continuation `k`
		(theorem F bkO_srcStep
			((bound t0 w z n g2 s2 o gg set) (G wff) (L J T class) (c0 k g s x set)
				(hat #"G -> bk_srcAt L c0 J T g s") (hT #"G -> ir_isSet T")
				(hstep
					#"G -> t0 = T -> zEmpty z -> zEmpty n -> ir_state z t0 g w n s -> E. g2 E. s2 ((zOp x g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V (bk_prog L) s o <-> ir_out word_V (bk_prog L) s2 o))"))
			#"G -> E. gg (zOp x g gg /\ E. s2 bk_srcAt L c0 J k gg s2)"
			(mm1-proof
				(let* ((g6 (bkO-pj 1 6)))
					(refine
						`(!! opsUse t0 hT
							(Lmpd (La1i orderedPairExists)
								(!! eximd gg (exp (iand anr ,(bkO-ap 'bk_srcAdv '(mpbird (Lsyl bkO_srcAtT (Lsyl anr anl)) (Lsyl hat anll)) `(!! iald w (!! iald z (!! iald n (exp (exp (exp (Lmpd (Lmpd ,(bkO-pj 6 6) (Lmpd ,(bkO-pj 5 6) (Lmpd ,(bkO-pj 4 6) (Lmpd ,(bkO-pj 2 6) (Lsyl hstep ,g6))))) (bkO_srcStepW ,(bkO-pj 3 6)))))))))))))))))))
		# ============================================================================================================
		# Registers of the value slots
		# ============================================================================================================
		(theorem F bkO_tyT ((L J M N T U class)) #"T = U -> (bk_ty L J M N T <-> bk_ty L J M N U)"
			(mm1-proof
				(let* ((e 'Teqeq1) (a `(aneq2d ,e)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						`(oreqd
							(aneq2d
								(exeqd (aneq2d (exeqd (exeqd (exeqd (aneq2d (oreqd (oreqd (oreqd (oreqd ,a ,a) ,a) ,a) (exeqd (exeqd ,a))))))))))
							(aneq2d (exeqd (aneq2d (exeqd (exeqd (exeqd (aneq1d (aneq2d Teqeq2)))))))))))))
		(theorem F bkO_w64Set () #"ir_isSet (ir_tWord ir_w64)"
			(bkO-mp 'ir_pairIsSet 'ir_czIsSet
				(bkO-mp 'ir_pairIsSet 'ir_czIsSet (bkO-mp 'ir_pairIsSet 'ir_czIsSet 'ir_czIsSet))))
		(theorem F bkO_wordBelow ((v set)) #"x_word v -> word_below word_mod64 v"
			'(iand (Lsyl (!! eex n @ mpbid (Lsyl finiteCEq @ Lsyl (bi1i mSetEq) anr) anl) anl) anr))
		# A `w64` argument `x` with value `va`: its register is a GPR holding `va`
		(theorem F bkO_argReg
			((bound va set) (G (wff va)) (L J M class) (g r x set) (hre #"G -> bk_regEnv L J M g r")
				(harg #"G -> bk_arg L J M x (ir_tWord ir_w64)") (hlk #"G -> ir_look g x va")
				(hK #"G -> pNat (bk_k L J)") (hM #"G -> pNat M")
				(hb #"G -> paLT (pAdd (bk_k L J) M) (Tb1 (Tb1 (Tb0 u1)))"))
			#"G -> (pNat (bk_regOf (bk_k L J) M x) /\ paLT (bk_regOf (bk_k L J) M x) u10) /\ x_reg r (bk_regOf (bk_k L J) M x) = va"
			(mm1-proof
				(let*
					((KM `(sylc pAddNat ,(bkO-pj 1 3) ,(bkO-pj 1 3))) (G3 (bkO-pj 1 3))
						(up3 (lambda (h) (list 'Lsyl h G3))) (hKM `(sylc pAddNat ,(up3 'hK) ,(up3 'hM)))
						(xn `(Lsyl anl ,(bkO-pj 2 3))) (nlt `(Lsyl anl (Lsyl anr ,(bkO-pj 2 3))))
						(nty `(Lsyl anr (Lsyl anr ,(bkO-pj 2 3)))) (fn0 `(sylc bkO_ltFin ,nlt ,hKM))
						(pn `(Lsyl bNatCv ,fn0)) (fd `(Lsyl anl ,(bkO-pj 3 3))) (pd `(Lsyl bNatCv ,fd))
						(ed `(Lsyl anr ,(bkO-pj 3 3)))
						(eq
							`(mEqTrd (Lsyl bkO_add1 (sylc pAddNat ,pd ,pn))
								(mEqTrd (opsSym (sylc pAddS ,pd ,pn)) (mEqTrd (Daddcom ,pd (Lsyl pSuccNat ,pn)) ,ed))))
						(ro (bkO-ap 'bk_regOfSlot (up3 'hK) (up3 'hM) xn pn eq))
						(dlt
							`(word_ltI ,pn
								(mEqTrd (DaddSass ,pd ,pn) (mEqTrd (sylc pAddS ,pd ,pn) (mEqTrd (opsSym (Lsyl bkO_add1 (sylc pAddNat ,pd ,pn))) ,eq)))))
						(rr (bkO-ap 'bk_regRange pd (bkO-ap 'ordTrans pd dlt (up3 'hb))))
						(val
							`(Lmpd
								(Lsyl iex (iand (mpbird (Lsyl bkO_tyT anr) (Lsyl ,nty anl)) (Lsyl orr anr)))
								(Lmpd (Lsyl ,eq anl) (Lmpd (Lsyl (mpbid ,(bkO-ap 'bk_lookNth pn xn) ,(up3 'hlk)) anl) (Lmpd (Lsyl (iand ,fn0 ,nlt) anl) (Lsyl eal (Lsyl eal (Lsyl eal (Lsyl ,(up3 'hre) anl))))))))))
					(refine
						`(!! opsUse n harg
							(!! opsUse d (Lsyl anl (Lsyl anr anr))
								(iand (iand (mpbird (Lsyl bNatCong ,ro) (Lsyl anl ,rr)) (mpbird (Lsyl word_ltCongL ,ro) (Lsyl anr ,rr))) (mEqTrd (Lsyl x_atCong ,ro) (!! opsUse t (La1i bkO_w64Set) ,val)))))))))
		(theorem F bkO_slotEq ((D I N class))
			#"pNat D -> pNat I -> pAdd (ms I) D = N -> pAdd (pAdd D I) u1 = N"
			'(exp @ exp @ mEqTrd (Lsyl bkO_add1 @ sylc pAddNat anll anlr) @ mEqTrd
				(opsSym @ sylc pAddS anll anlr) @ mEqTrd (Daddcom anll (Lsyl pSuccNat anlr)) anr))
		(theorem F bkO_slotLt ((D I N class)) #"pNat D -> pNat I -> pAdd (pAdd D I) u1 = N -> paLT D N"
			'(exp @ exp @ word_ltI anlr @ mEqTrd (DaddSass anll anlr) @ mEqTrd (sylc pAddS anll anlr) @ mEqTrd
				(opsSym @ Lsyl bkO_add1 @ sylc pAddNat anll anlr) anr))
		# The value registers that agree keep the register environment
		(theorem F bkO_regKeep
			((bound i set) (G wff) (L J M class) (g r r2 set) (hK #"G -> pNat (bk_k L J)") (hM #"G -> pNat M")
				(hkeep
					#"G -> A. i (pNat i -> paLT i (pAdd (bk_k L J) M) -> x_reg r2 (bk_reg i) = x_reg r (bk_reg i))")
				(hre #"G -> bk_regEnv L J M g r"))
			#"G -> bk_regEnv L J M g r2"
			(mm1-proof
				(let*
					((C (bkO-pj 1 5)) (c (lambda (h) (list 'Lsyl h (bkO-pj 1 5)))) (wb (bkO-pj 2 5))
						(nth (bkO-pj 3 5)) (es (bkO-pj 4 5)) (wt (bkO-pj 5 5))
						(dn (lambda (e) (list 'Lsyl e 'anl))) (KM `(sylc pAddNat ,(c 'hK) ,(c 'hM)))
						(pi `(Lsyl bNatCv (Lsyl anl ,wb))) (pd '(Lsyl bNatCv anrl))
						(eqd (bkO-ap 'bkO_slotEq pd (dn pi) 'anrr))
						(rs
							`(mEqTrd
								(opsSym ,(bkO-ap 'bk_regOfSlot (dn (c 'hK)) (dn (c 'hM)) '(La1i mEqId) (dn pi) (dn es)))
								,(bkO-ap 'bk_regOfSlot (dn (c 'hK)) (dn (c 'hM)) '(La1i mEqId) (dn pi) eqd))))
					(with-dummies (aux1)
						`(!! iald i0
							(!! iald x
								(!! iald s (exp (exp (exp (exp (!! opsUse i (Lsyl anr ,wb) (mEqTrd (Lsyl x_atCong ,rs) (mEqTrd (Lmpd ,(bkO-ap 'bkO_slotLt pd (dn pi) eqd) (Lmpd ,pd (Lsyl eal (Lsyl hkeep (Lsyl ,C anl))))) (mEqTrd (Lsyl x_atCong (opsSym ,rs)) ,(dn `(Lmpd ,wt (Lmpd ,es (Lmpd ,nth (Lmpd ,wb (Lsyl eal (Lsyl eal (Lsyl eal ,(c 'hre))))))))))))))))))))))))
		# Registers other than the destination keep their values
		(theorem F bkO_effAt
			((G wff) (R S J V X class) (hE #"G -> x_movEffect R S J V") (hX #"G -> pNat X")
				(hne #"G -> ~ X = J"))
			#"G -> x_reg S X = x_reg R X"
			'(!! opsUseNat j hX @ mEqTrd (Lsyl x_atCong @ opsSym anrr) @ mEqTrd
				(Lmpd (mpbird (noteqd @ Lsyl Teqeq1 anrr) (Lsyl hne anl)) @ Lsyl eal @ Lsyl anr @ Lsyl hE
					anl) (Lsyl x_atCong anrr)))
		(theorem F bkO_arithAt
			((G wff) (R S J V X class) (hE #"G -> a64_arith R S J V") (hX #"G -> pNat X")
				(hne #"G -> ~ X = J") (hnf #"G -> ~ X = x_flags"))
			#"G -> x_reg S X = x_reg R X"
			'(!! opsUseNat j hX @ mEqTrd (Lsyl x_atCong @ opsSym anrr) @ mEqTrd
				(Lmpd (mpbird (noteqd @ Lsyl Teqeq1 anrr) (Lsyl hnf anl)) @ Lmpd
					(mpbird (noteqd @ Lsyl Teqeq1 anrr) (Lsyl hne anl)) @ Lsyl eal @ Lsyl anr @ Lsyl hE
					anl) (Lsyl x_atCong anrr)))
		# ============================================================================================================
		# Phase transitions
		# ============================================================================================================
		(theorem F bkO_idxCong ((L J M Q R class)) #"Q = R -> bk_idx L J M Q = bk_idx L J M R"
			'(Lsyl Taddeq2 Taddeq2))
		# The next phase `q2 = q + 1` of the same node
		(theorem F bkO_phNext
			((bound j m q2 set) (G (wff j m q2)) (L class) (c0 q r2 set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hq2 #"G -> word_below (bk_size L j m) q2")
				(he #"G -> q2 = ms q") (hop #"G -> bk_phOp L c0 j m q2 r2"))
			#"G -> bk_ph L c0 (ms (bk_idx L j m q)) r2"
			(mm1-proof
				(let ((up bkO-up))
					(let ((u2 (lambda (h) (list 'Lsyl h 'anll))))
						(let ((pq (bkO-up '(Lsyl bNatCv (Lsyl anl hq)))))
							(let ((pd '(Lsyl bNatCv anrl)))
								(let ((dU 'anrr)) (let ((pidx (bkO-up `(Lsyl anl ,(bkO-ap 'bk_idxLt 'hsrc 'hj 'hm1 'hq))))) (tac-bind (tac-bind (mm1-call up 'hsrc) (lambda (%v76) (tac-bind (mm1-call up 'hj) (lambda (%v77) (tac-bind (mm1-call up 'hm1) (lambda (%v78) (tac-return (bkO-ap 'bk_idxPlus %v76 %v77 %v78 pq pd)))))))) (lambda (eqP) (let ((e1 `(opsSym (mEqTrd (Lsyl Taddeq2 ,dU) (Lsyl bkO_add1 ,pidx))))) (tac-bind (tac-bind (mm1-call up 'he) (lambda (%u79) (tac-return `(Lsyl bkO_idxCong (mEqTrd (Lsyl Taddeq2 ,dU) (mEqTrd (Lsyl bkO_add1 ,pq) (opsSym ,%u79))))))) (lambda (e3) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tac-bind (mm1-call up (bkO-ap 'bk_idxLt 'hsrc 'hj 'hm1 'hq2)) (lambda (%u80) (tac-return `(!! opsUseNat d (La1i tu1) (mpbird (Lsyl bkO_phCong (mEqTrd ,e1 (mEqTrd (opsSym ,eqP) ,e3))) (!! opsUseNat k0 (Lsyl anl ,%u80) (mpbid (Lsyl bkO_phCong anrr) (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand anrr (iand ,(u2 'hj) (iand ,(u2 'hm1) ,(u2 'hq2)))) (Lsyl orl (Lsyl orl ,(u2 'hop))))))))))))))))))))))))))))
		# The first phase of the next node after the last phase `q` of node `m`
		(theorem F bkO_phNode
			((G wff) (L class) (c0 j m q r2 set) (hsrc #"G -> bk_src L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hq1 #"G -> ms q = bk_size L j m")
				(hph #"G -> bk_ph L c0 (bk_idx L j (ms m) mz) r2"))
			#"G -> bk_ph L c0 (ms (bk_idx L j m q)) r2"
			`(mpbird (Lsyl bkO_phCong ,(bkO-ap 'bk_idxNode 'hsrc 'hj 'hm 'hq1)) hph))
		# Completing an operation node with result `x` of type `t`
		(theorem F bkO_finish
			((bound i gg s2 v0 s0 set) (G wff) (L class) (c0 j m f a k g x s r r2 t set)
				(hsrc #"G -> bk_src L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hnode #"G -> bk_node L j m = ir_op f a k")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hre #"G -> bk_regEnv L j m g r")
				(haddr #"G -> A. v0 A. s0 (f = ir_fAddr v0 s0 -> x = v0)")
				(hres #"G -> bk_resTy (bk_node L j m) t") (hval #"G -> ir_val word_V (bk_prog L) t x")
				(hsx #"G -> E. gg (zOp x g gg /\ E. s2 bk_srcAt L c0 j k gg s2)")
				(hkeep
					#"G -> A. i (pNat i -> paLT i (pAdd (bk_k L j) m) -> x_reg r2 (bk_reg i) = x_reg r (bk_reg i))")
				(hdst #"G -> bk_wordTy t -> x_reg r2 (bk_reg (pAdd (bk_k L j) m)) = x"))
			#"G -> bk_ph L c0 (bk_idx L j (ms m) mz) r2"
			(mm1-proof
				(let* ((u (lambda (h) (list 'Lsyl h 'anll))))
					(refine
						`(Lmpd hsx
							(!! opsElim gg
								(exp (Lmpd (Lsyl anr anr) (Lsyl (!! opsElim s2 (exp ,(bkO-ap 'bk_advance (u 'hsrc) (u 'hj) (u 'hm) (u 'hnode) (u '(Lsyl anl (Lsyl anr henv))) (u '(Lsyl anr (Lsyl anr henv))) (u 'hre) (u 'haddr) (u 'hres) (u 'hval) 'anlr 'anr (u 'hkeep) (u 'hdst)))) (iand anl anrl))))))))))
		# Operation tags are distinct
		(theorem F bkO_s1 () #"ir_isSet ir_n1"
			'(ax_mp ir_czIsSet @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_s2 () #"ir_isSet ir_n2"
			'(ax_mp bkO_s1 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_s3 () #"ir_isSet ir_n3"
			'(ax_mp bkO_s2 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_s4 () #"ir_isSet ir_n4"
			'(ax_mp bkO_s3 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_s5 () #"ir_isSet ir_n5"
			'(ax_mp bkO_s4 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_s6 () #"ir_isSet ir_n6"
			'(ax_mp bkO_s5 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_s7 () #"ir_isSet ir_n7"
			'(ax_mp bkO_s6 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_s8 () #"ir_isSet ir_n8"
			'(ax_mp bkO_s7 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F bkO_zNe ((A class)) #"~ cz = ir_s A"
			'(mt ir_eqcom @ ax_mp ir_czIsSet ir_pairNeCz))
		(theorem F bkO_sNe ((A B class) (h #"~ A = B") (hA #"ir_isSet A") (hB #"ir_isSet B"))
			#"~ ir_s A = ir_s B"
			'(mt (Lsyl anr @ ax_mp hB @ ax_mp ir_czIsSet @ ax_mp hA @ ax_mp ir_czIsSet ir_pairInjC) h))
		# Pairs with distinct set heads differ
		(theorem F bkO_hdNe ((A B C D class) (h #"~ A = C") (hA #"ir_isSet A") (hC #"ir_isSet C"))
			#"ir_isSet B -> ir_isSet D -> ~ ir_pair A B = ir_pair C D"
			'(exp @ mtd (La1i h) @ Lsyl (imim2i anl) @ Lmpd anr @ Lmpd (La1i hC) @ Lmpd anl @ La1i @ ax_mp hA
				ir_pairInjC))
		(define (bkO-ns k) (mm1-nth k '(ir_czIsSet bkO_s1 bkO_s2 bkO_s3 bkO_s4 bkO_s5 bkO_s6 bkO_s7 bkO_s8)))
		(define (bkO-nn i j)
			(if (< i j)
				(if (= i 0) 'bkO_zNe
					(list 'bkO_sNe (bkO-nn (- i 1) (- j 1)) (bkO-ns (- i 1)) (bkO-ns (- j 1))))
				(list 'mt 'ir_eqcom (bkO-nn j i))))
		(define (bkO-tagNe i j sB sD) (bkO-mp (list 'bkO_hdNe (bkO-nn i j) (bkO-ns i) (bkO-ns j)) sB sD))
		(theorem F bkO_pS ((a b set)) #"ir_isSet (ir_pair a b)"
			'(ax_mp ir_setIsSet @ ax_mp ir_setIsSet ir_pairIsSet))
		(theorem F bkO_c64NeAddr ((l v s set)) #"~ ir_fConst64 l = ir_fAddr v s"
			(bkO-tagNe 1 8 'ir_setIsSet 'bkO_pS))
		(theorem F bkO_c1NeAddr ((l v s set)) #"~ ir_fConst1 l = ir_fAddr v s"
			(bkO-tagNe 0 8 'ir_setIsSet 'bkO_pS))
		(theorem F bkO_eqNeAddr ((v s set)) #"~ ir_fEq64 = ir_fAddr v s"
			(bkO-tagNe 2 8 'ir_czIsSet 'bkO_pS))
		(theorem F bkO_addNeAddr ((v s set)) #"~ ir_fAdd64 = ir_fAddr v s"
			(bkO-tagNe 3 8 'ir_czIsSet 'bkO_pS))
		(theorem F bkO_subNeAddr ((v s set)) #"~ ir_fSub64 = ir_fAddr v s"
			(bkO-tagNe 4 8 'ir_czIsSet 'bkO_pS))
		(theorem F bkO_eqNeAdd () #"~ ir_fEq64 = ir_fAdd64"
			(bkO-tagNe 2 3 'ir_czIsSet 'ir_czIsSet))
		(theorem F bkO_eqNeSub () #"~ ir_fEq64 = ir_fSub64"
			(bkO-tagNe 2 4 'ir_czIsSet 'ir_czIsSet))
		(theorem F bkO_addNeSub () #"~ ir_fAdd64 = ir_fSub64"
			(bkO-tagNe 3 4 'ir_czIsSet 'ir_czIsSet))
		(theorem F bkO_eMovICong ((G X Y class)) #"X = Y -> bk_eMovI G X = bk_eMovI G Y"
			'(wrCode_catCong (La1i mEqId) wrCode_le64Cong))
		(theorem F bkO_n5 () #"pNat (Tb1 u2)"
			'(gd1 tu2))
		(theorem F bkO_opEq ((f a k F A class)) #"f = F -> a = A -> ir_op f a k = ir_op F A k"
			'(exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anl @ sylc ir_pairEq anr (La1i mEqId)))
		# Registers below the destination slot `D` keep their values under a `MOV` to slot `D`
		(theorem F bkO_keepD
			((bound i set) (G wff) (R S D V class) (hE #"G -> x_movEffect R S (bk_reg D) V")
				(hD #"G -> pNat D"))
			#"G -> A. i (pNat i -> paLT i D -> x_reg S (bk_reg i) = x_reg R (bk_reg i))"
			`(!! iald i @ exp @ exp @ bkO_effAt (Lsyl hE anll) (sylc pAddNat (La1i bkO_n5) anlr)
				(mtd ,(bkO-ap 'bkO_ltNe 'anlr 'anr) ,(bkO-ap 'bk_regInj 'anlr '(Lsyl hD anll)))))
		# ============================================================================================================
		# Phases of operation nodes
		# ============================================================================================================
		(define (bkO-insOp body) `(Lsyl orl (Lsyl orl (Lsyl orl (Lsyl iex (Lsyl iex (Lsyl iex ,body)))))))
		# `const64 l`: `MOV D, l`, the node is done
		(theorem F bkO_phC64
			((bound j m q f a k g s l set) (G (wff j m q f a k g s l)) (L class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (bk_n L j) m")
				(hm1 #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hqv #"G -> q = mz") (hnode #"G -> bk_node L j m = ir_op f a k")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hre #"G -> bk_regEnv L j m g r")
				(hK #"G -> pNat (bk_k L j)") (hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))")
				(hf #"G -> f = ir_fConst64 l") (ha #"G -> a = cz") (hl #"G -> word_below word_mod64 l")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl))) (u2 (lambda (h) (list 'Lsyl h 'anll)))
						(u3 (lambda (h) (list 'Lsyl h 'an3l))) (src '(Lsyl anl hok))
						(pm '(Lsyl bNatCv (Lsyl anl hm))) (pD `(sylc pAddNat hK ,pm))
						(rD (bkO-ap 'bk_regRange pD 'hb)) (l0l '(Lsyl (bi2i mSetEq) anr))
						(ins
							(bkO-insOp
								`(iand ,(u 'hnode) (Lsyl orl (Lsyl orl (Lsyl iex (iand (Lsyl orr ,(u 'hf)) (iand ,(u 'hqv) (Lsyl bkO_eMovICong ,l0l)))))))))
						(hE (bkO-ap 'bk_EAt (u src) (u 'hj) (u 'hm1) (u 'hq) ins))
						(il (u (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq)))
						(lN `(Lsyl bNatCv (mpbird (Lsyl finiteCEq anr) ,(u '(Lsyl anl hl)))))
						(lL `(mpbird (Lsyl word_ltCongL ,l0l) ,(u '(Lsyl anr hl))))
						(size (bkO-ap 'bk_sizeK1 (u 'hnode) `(Lsyl orl (Lsyl orr (Lsyl iex ,(u 'hf))))))
						(hq1 `(mEqTrd (Lsyl Tsuceq ,(u 'hqv)) (mEqTrd (La1i wrW_s0) (opsSym ,size))))
						(tye 'anr) (u5 (lambda (h) (list 'Lsyl (u3 h) (bkO-pj 1 5))))
						(hstep
							`(exp
								(exp (exp (exp ,(bkO-ap 'bk_srcConst64 (bkO-pj 3 5) (bkO-pj 4 5) (u5 'hl) `(mEqTrd ,(bkO-pj 2 5) (mEqTrd ,(u5 'hnode) ,(bkO-ap 'bkO_opEq (u5 'hf) (u5 'ha)))) (bkO-pj 5 5)))))))
						(hsx
							`(bkO_srcStep ,(u3 '(Lsyl anl henv))
								,(u3 '(sylc x_setTransfer hnode (La1i bkO_opSet))) ,hstep))
						(fin
							`(bkO_finish ,(u3 src) ,(u3 'hj) ,(u3 'hm) ,(u3 'hnode) ,(u3 'henv) ,(u3 'hre)
								(!! iald v0 (!! iald s0 (exp (sylc absurd (La1i bkO_c64NeAddr) (sylc Teqtr3 ,(u (u3 'hf)) anr)))))
								(Lsyl iex (Lsyl iex (Lsyl iex (iand ,(u3 'hnode) (Lsyl orl (Lsyl orl (Lsyl orl (Lsyl orr (iand (Lsyl iex ,(u3 'hf)) ,tye)))))))))
								(mpbird (Lsyl bk_valW64 ,tye) ,(u3 'hl)) ,hsx
								(bkO_keepD (Lsyl anr anl) ,(u3 pD))
								(a1d (mEqTrd (Lsyl anl (Lsyl anr anl)) ,(u2 l0l)))))
						(ph
							`(exp
								(!! opsUse ty (La1i bkO_w64Set) (bkO_phNode ,(u3 src) ,(u3 'hj) ,(u3 'hm) ,(u2 hq1) ,fin)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
						`(!! opsUse l0 (La1i ax_6)
							(bkO_slotMovI ,(u 'hok) (Lsyl anl ,il) (Lsyl anr ,il) ,hE ,(u `(Lsyl anl ,rD))
								,(u `(Lsyl anr ,rD)) ,lN ,lL ,(u 'hp) ,(u 'hst) ,(u 'hcfg) ,ph))))))
		(theorem F bkO_w1Set () #"ir_isSet (ir_tWord ir_w1)"
			(bkO-mp 'ir_pairIsSet 'ir_czIsSet 'ir_czIsSet))
		# `const1 l`: `MOV D, l`, the node is done
		(theorem F bkO_phC1
			((bound j m q f a k g s l set) (G (wff j m q f a k g s l)) (L class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (bk_n L j) m")
				(hm1 #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hqv #"G -> q = mz") (hnode #"G -> bk_node L j m = ir_op f a k")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hre #"G -> bk_regEnv L j m g r")
				(hK #"G -> pNat (bk_k L j)") (hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))")
				(hf #"G -> f = ir_fConst1 l") (ha #"G -> a = cz") (hl #"G -> word_below word_mod1 l")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl))) (u2 (lambda (h) (list 'Lsyl h 'anll)))
						(u3 (lambda (h) (list 'Lsyl h 'an3l))) (src '(Lsyl anl hok))
						(pm '(Lsyl bNatCv (Lsyl anl hm))) (pD `(sylc pAddNat hK ,pm))
						(rD (bkO-ap 'bk_regRange pD 'hb)) (l0l '(Lsyl (bi2i mSetEq) anr))
						(ins
							(bkO-insOp
								`(iand ,(u 'hnode) (Lsyl orl (Lsyl orl (Lsyl iex (iand (Lsyl orl ,(u 'hf)) (iand ,(u 'hqv) (Lsyl bkO_eMovICong ,l0l)))))))))
						(hE (bkO-ap 'bk_EAt (u src) (u 'hj) (u 'hm1) (u 'hq) ins))
						(il (u (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq)))
						(lN `(Lsyl bNatCv (mpbird (Lsyl finiteCEq anr) ,(u '(Lsyl anl hl)))))
						(lL
							`(mpbird (Lsyl word_ltCongL ,l0l)
								,(u (bkO-ap 'ordTrans '(Lsyl bNatCv (Lsyl anl hl)) '(Lsyl anr hl) (list 'La1i (bkO-mp 'ordTrans 'word_mod1Nat 'word_bound2w8 'word_bound256w64))))))
						(size (bkO-ap 'bk_sizeK1 (u 'hnode) `(Lsyl orl (Lsyl orl (Lsyl iex ,(u 'hf))))))
						(hq1 `(mEqTrd (Lsyl Tsuceq ,(u 'hqv)) (mEqTrd (La1i wrW_s0) (opsSym ,size))))
						(tye 'anr) (u5 (lambda (h) (list 'Lsyl (u3 h) (bkO-pj 1 5))))
						(hstep
							`(exp
								(exp (exp (exp ,(bkO-ap 'bk_srcConst1 (bkO-pj 3 5) (bkO-pj 4 5) (u5 'hl) `(mEqTrd ,(bkO-pj 2 5) (mEqTrd ,(u5 'hnode) ,(bkO-ap 'bkO_opEq (u5 'hf) (u5 'ha)))) (bkO-pj 5 5)))))))
						(hsx
							`(bkO_srcStep ,(u3 '(Lsyl anl henv))
								,(u3 '(sylc x_setTransfer hnode (La1i bkO_opSet))) ,hstep))
						(fin
							`(bkO_finish ,(u3 src) ,(u3 'hj) ,(u3 'hm) ,(u3 'hnode) ,(u3 'henv) ,(u3 'hre)
								(!! iald v0 (!! iald s0 (exp (sylc absurd (La1i bkO_c1NeAddr) (sylc Teqtr3 ,(u (u3 'hf)) anr)))))
								(Lsyl iex (Lsyl iex (Lsyl iex (iand ,(u3 'hnode) (Lsyl orl (Lsyl orl (Lsyl orl (Lsyl orl (iand (Lsyl iex ,(u3 'hf)) ,tye)))))))))
								(mpbird (Lsyl bk_valW1 ,tye) ,(u3 'hl)) ,hsx
								(bkO_keepD (Lsyl anr anl) ,(u3 pD))
								(a1d (mEqTrd (Lsyl anl (Lsyl anr anl)) ,(u2 l0l)))))
						(ph
							`(exp
								(!! opsUse ty (La1i bkO_w1Set) (bkO_phNode ,(u3 src) ,(u3 'hj) ,(u3 'hm) ,(u2 hq1) ,fin)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
						`(!! opsUse l0 (La1i ax_6)
							(bkO_slotMovI ,(u 'hok) (Lsyl anl ,il) (Lsyl anr ,il) ,hE ,(u `(Lsyl anl ,rD))
								,(u `(Lsyl anr ,rD)) ,lN ,lL ,(u 'hp) ,(u 'hst) ,(u 'hcfg) ,ph))))))
		(theorem F bkO_addrInj ((v s v0 s0 set)) #"ir_fAddr v s = ir_fAddr v0 s0 -> v = v0"
			`(Lsyl (bi2i mSetEq) @ Lsyl anl @ Lsyl ir_pairInj @ Lsyl anr
				,(bkO-mp 'ir_pairInjC 'bkO_s8 'bkO_pS 'bkO_s8 'bkO_pS)))
		(theorem F bkO_codeSet ((s set)) #"ir_isSet (ir_tCode s)"
			(bkO-mp 'ir_pairIsSet 'bkO_s1 'ir_setIsSet))
		(theorem F bkO_codeNe1 ((s set)) #"~ ir_tCode s = ir_tWord ir_w1"
			(bkO-tagNe 1 0 'ir_setIsSet 'ir_czIsSet))
		(theorem F bkO_codeNe64 ((s set)) #"~ ir_tCode s = ir_tWord ir_w64"
			(bkO-tagNe 1 0 'ir_setIsSet 'bkO_s2))
		# `addr v sg`: a NOP slot, the node is done
		(theorem F bkO_phAddr
			((bound j m q f a k g s v sg bb set) (G (wff j m q f a k g s v sg bb)) (L class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (bk_n L j) m")
				(hm1 #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hqv #"G -> q = mz") (hnode #"G -> bk_node L j m = ir_op f a k")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hre #"G -> bk_regEnv L j m g r")
				(hf #"G -> f = ir_fAddr v sg") (ha #"G -> a = cz")
				(hblk #"G -> E. bb ir_block v sg bb e. bk_prog L") (hst #"G -> x_state (bk_image L) p r")
				(hp #"G -> p = bk_addr (bk_idx L j m q)") (hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((u2 (lambda (h) (list 'Lsyl h 'anll))) (src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								'(iand hnode (Lsyl orl (Lsyl orr (Lsyl iex (Lsyl iex (iand hf (iand hqv (La1i mEqId))))))))))
						(hE (bkO-ap 'bk_EAt src 'hj 'hm1 'hq ins)) (il (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq))
						(size (bkO-ap 'bk_sizeK1 'hnode '(Lsyl orr (Lsyl iex (Lsyl iex hf)))))
						(hq1 `(mEqTrd (Lsyl Tsuceq hqv) (mEqTrd (La1i wrW_s0) (opsSym ,size))))
						(u5 (lambda (h) (list 'Lsyl (u2 h) (bkO-pj 1 5))))
						(hstep
							`(exp
								(exp (exp (exp ,(bkO-ap 'bk_srcAddr (bkO-pj 3 5) (bkO-pj 4 5) (u5 'hblk) `(mEqTrd ,(bkO-pj 2 5) (mEqTrd ,(u5 'hnode) ,(bkO-ap 'bkO_opEq (u5 'hf) (u5 'ha)))) (bkO-pj 5 5)))))))
						(hsx
							`(bkO_srcStep ,(u2 '(Lsyl anl henv))
								,(u2 '(sylc x_setTransfer hnode (La1i bkO_opSet))) ,hstep))
						(rr '(Lsyl anr anl))
						(fin
							`(bkO_finish ,(u2 src) ,(u2 'hj) ,(u2 'hm) ,(u2 'hnode) ,(u2 'henv) ,(u2 'hre)
								(!! iald v0 (!! iald s0 (exp (Lsyl bkO_addrInj (sylc Teqtr3 ,(bkO-up (u2 'hf)) anr)))))
								(Lsyl iex (Lsyl iex (Lsyl iex (iand ,(u2 'hnode) (Lsyl orr (Lsyl iex (Lsyl iex (iand ,(u2 'hf) anr))))))))
								(Lsyl orl (Lsyl orl (Lsyl orr (Lsyl iex (iand anr ,(u2 'hblk)))))) ,hsx
								(!! iald i (a1d (a1d (Lsyl bkO_atM ,rr))))
								(eord (exp (sylc absurd (La1i bkO_codeNe1) (sylc Teqtr3 anlr anr))) (exp (sylc absurd (La1i bkO_codeNe64) (sylc Teqtr3 anlr anr))))))
						(ph
							`(exp
								(!! opsUse ty (La1i bkO_codeSet) (bkO_phNode ,(u2 src) ,(u2 'hj) ,(u2 'hm) ,(u2 hq1) ,fin)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21) `(bkO_slotNop hok (Lsyl anl ,il) (Lsyl anr ,il) ,hE hp hst hcfg ,ph)))))
		# ============================================================================================================
		# Binary operations
		# ============================================================================================================
		# A `w64` argument has a word value
		(theorem F bkO_argV
			((bound va set) (G wff) (L J M class) (g x set) (hte #"G -> bk_tyEnv L J M g")
				(harg #"G -> bk_arg L J M x (ir_tWord ir_w64)") (hK #"G -> pNat (bk_k L J)")
				(hM #"G -> pNat M"))
			#"G -> E. va (ir_look g x va /\ word_below word_mod64 va)"
			(mm1-proof
				(let*
					((g1 (lambda (h) (list 'Lsyl h 'anl))) (nlt1 '(Lsyl anrl anr))
						(fn1 (bkO-ap 'bkO_ltFin nlt1 `(sylc pAddNat ,(g1 'hK) ,(g1 'hM))))
						(ex1 `(Lmpd (iand ,fn1 ,nlt1) (Lsyl eal ,(g1 'hte))))
						(g3 (lambda (h) (list 'Lsyl h 'an3l))) (xn '(Lsyl anl anllr)) (nlt '(Lsyl anrl anllr))
						(nty '(Lsyl anrr anllr))
						(pn `(Lsyl bNatCv ,(bkO-ap 'bkO_ltFin nlt `(sylc pAddNat ,(g3 'hK) ,(g3 'hM)))))
						(teq (bkO-ap 'bk_tyFun (g3 'hM) pn '(Lsyl anl anr) nty))
						(below `(mpbid (Lsyl bk_valW64 ,teq) (Lsyl anr anr)))
						(look `(mpbird ,(bkO-ap 'bk_lookNth pn xn) anlr)))
					(refine
						`(!! opsUse n harg
							(Lmpd ,ex1 (!! eximd va (impd (exp (!! opsElim tt (exp (iand ,look ,below))))))))))))
		(theorem F bkO_lookEq ((g x va vb set)) #"ir_look g x va -> ir_look g x vb -> va = vb"
			'(exp @ Lsyl (bi2i mSetEq) @ sylc ir_lookFun anl anr))
		# Slot forms in their source register
		(theorem F bkO_oneCong ((A B class)) #"A = B -> bytes_one A = bytes_one B"
			'(!! a64c_rel aux1 aux2 @ aneq2d Teqeq2))
		(theorem F bkO_hiCong ((X Y class)) #"X = Y -> bk_hi X = bk_hi Y"
			'(wrCode_iteCong word_ltCongL (La1i mEqId) (La1i mEqId)))
		(theorem F bkO_loCong ((X Y class)) #"X = Y -> bk_lo X = bk_lo Y"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ Teqeqd (Lsyl Taddeq1 @ Lsyl Tmuleq2 bkO_hiCong)
				Lid))
		(theorem F bkO_e3S ((S T D C class))
			#"S = T -> bk_e3 (a64_rex (bk_hi S) (bk_hi D)) C (a64_modrm (bk_lo S) (bk_lo D)) = bk_e3 (a64_rex (bk_hi T) (bk_hi D)) C (a64_modrm (bk_lo T) (bk_lo D))"
			'(wrCode_catCong
				(wrCode_catCong
					(wrCode_catCong (Lsyl bkO_oneCong @ a64c_rexD bkO_hiCong (La1i mEqId)) (La1i mEqId))
					(Lsyl bkO_oneCong @ a64c_modrmD bkO_loCong (La1i mEqId))) (La1i mEqId)))
		(theorem F bkO_eMovRS ((S T D class)) #"S = T -> bk_eMovR S D = bk_eMovR T D"
			'bkO_e3S)
		(theorem F bkO_eAddS ((S T D class)) #"S = T -> bk_eAdd S D = bk_eAdd T D"
			'bkO_e3S)
		(theorem F bkO_eSubS ((S T D class)) #"S = T -> bk_eSub S D = bk_eSub T D"
			'bkO_e3S)
		(theorem F bkO_regOfCong ((K M X Y class)) #"X = Y -> bk_regOf K M X = bk_regOf K M Y"
			'(Lsyl Taddeq2 @ Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd aux2 @ aneq1d Teqeq1))
		(theorem F bkO_rcxLt () #"paLT x_rcx u10"
			(a64-lt 1 16))
		(theorem F bkO_l2Eq ((x y x0 set)) #"x0 = x -> ir_l2 x0 y = ir_l2 x y"
			'(sylc ir_pairEq Lid (La1i mEqId)))
		# Fresh name `x0` for the argument `x` of a binary operation, its register and value
		(theorem F bkO_argCong ((L J M X Y T class)) #"X = Y -> (bk_arg L J M X T <-> bk_arg L J M Y T)"
			'(!! exeqd aux1 @ aneq1d Teqeq1))
		(theorem F bkO_argX
			((bound va set) (G (wff va)) (L class) (j m g r x x0 set) (hre #"G -> bk_regEnv L j m g r")
				(harg #"G -> bk_arg L j m x (ir_tWord ir_w64)") (hlk #"G -> ir_look g x va")
				(hK #"G -> pNat (bk_k L j)") (hm #"G -> pNat m")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))") (h0 #"G -> x0 = x"))
			#"G -> (pNat (bk_regOf (bk_k L j) m x0) /\ paLT (bk_regOf (bk_k L j) m x0) u10) /\ x_reg r (bk_regOf (bk_k L j) m x0) = va"
			'(bkO_argReg hre (mpbird (Lsyl bkO_argCong h0) harg)
				(mpbird (Lsyl sem_lookCi @ Lsyl (bi1i mSetEq) h0) hlk) hK hm hb))
		# A later phase of a binary operation
		(theorem F bkO_mkB
			((bound f a k g s x y va vb set) (G (wff f a k g s x y va vb)) (L Q class) (c0 j m r set)
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(ha #"G -> a = ir_l2 x y") (hx #"G -> ir_look g x va") (hy #"G -> ir_look g y vb")
				(hre #"G -> bk_regEnv L j m g r")
				(hd
					#"G -> (Q = u1 /\ x_reg r x_rcx = va) \/ (Q = u2 /\ (f = ir_fAdd64 /\ x_reg r x_rcx = a64_wrap (pAdd va vb) \/ (f = ir_fSub64 \/ f = ir_fEq64) /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va))) \/ (Q = Tb1 u1 /\ (f = ir_fEq64 /\ ((x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va) /\ x_reg r (bk_reg (pAdd (bk_k L j) m)) = u1))) \/ (Q = u4 /\ (f = ir_fEq64 /\ ~ va = vb))"))
			#"G -> bk_phOp L c0 j m Q r"
			'(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand (iand hnode henv) @ Lsyl orr @ Lsyl
				iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand (iand (iand ha (iand hx hy)) hre) hd))
		# The value registers other than rcx keep the register environment
		(theorem F bkO_keepRcx
			((G wff) (L class) (j m g r r2 set) (V class) (hK #"G -> pNat (bk_k L j)") (hm #"G -> pNat m")
				(he #"G -> x_movEffect r r2 x_rcx V") (hre #"G -> bk_regEnv L j m g r"))
			#"G -> bk_regEnv L j m g r2"
			'(bkO_regKeep hK hm
				(!! iald i @ exp @ exp @ bkO_effAt (Lsyl he anll) (sylc pAddNat (La1i bkO_n5) anlr)
					(Lsyl bk_regNeRcx anlr)) hre))
		# Phase 0 of `add`, `sub`, `eq`: `MOV rcx, x`
		(theorem F bkO_phB0
			((bound j m q f a k g s x y va vb set) (G (wff j m q f a k g s x y va vb)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hqv #"G -> q = mz")
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hre #"G -> bk_regEnv L j m g r") (hK #"G -> pNat (bk_k L j)")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))")
				(hf #"G -> (f = ir_fAdd64 \/ f = ir_fSub64) \/ f = ir_fEq64") (ha #"G -> a = ir_l2 x y")
				(hargx #"G -> bk_arg L j m x (ir_tWord ir_w64)") (hxa #"G -> ir_look g x va")
				(hyb #"G -> ir_look g y vb") (hs1 #"G -> paLT u1 (bk_size L j m)")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl))) (g (lambda (h) (list 'Lsyl h 'an3l)))
						(x0e '(Lsyl (bi2i mSetEq) anr)) (pm '(Lsyl bNatCv (Lsyl anl hm)))
						(ar `(bkO_argX ,(u 'hre) ,(u 'hargx) ,(u 'hxa) ,(u 'hK) ,(u pm) ,(u 'hb) ,x0e))
						(src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								`(iand ,(u 'hnode) (Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orl (iand ,(u 'ha) (Lsyl orl (Lsyl orl (Lsyl orl (iand ,(u 'hf) (iand ,(u 'hqv) (Lsyl bkO_eMovRS (Lsyl bkO_regOfCong ,x0e)))))))))))))))
						(hE (bkO-ap 'bk_EAt (u src) (u 'hj) (u 'hm1) (u 'hq) ins))
						(il (u (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq))) (eff 'anlr)
						(hq2 `(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) ,(g 'hs1))))
						(he `(mEqTrd (Lsyl anr anr) (opsSym (mEqTrd (Lsyl Tsuceq ,(g 'hqv)) (La1i wrW_s0)))))
						(rcx `(mEqTrd (Lsyl anl ,eff) (Lsyl anr (Lsyl ,ar anll))))
						(re2 `(bkO_keepRcx ,(g 'hK) ,(g pm) ,eff ,(g 'hre)))
						(hop
							`(bkO_mkB ,(g 'hnode) ,(g 'henv) ,(g 'ha) ,(g 'hxa) ,(g 'hyb) ,re2
								(Lsyl orl (Lsyl orl (Lsyl orl (iand (Lsyl anr anr) ,rcx))))))
						(ph
							`(exp
								(!! opsUseNat q2 (La1i tu1) (bkO_phNext ,(g src) ,(g 'hj) ,(g 'hm1) ,(g 'hq) ,hq2 ,he ,hop)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
						`(!! opsUse x0 (La1i ax_6)
							(bkO_slotMovR ,(u 'hok) (Lsyl anl ,il) (Lsyl anr ,il) ,hE (Lsyl anll ,ar)
								(Lsyl anlr ,ar) (La1i tu1) (La1i bkO_rcxLt) ,(u 'hp) ,(u 'hst) ,(u 'hcfg) ,ph))))))
		# The value registers keep the register environment under arithmetic on rcx
		(theorem F bkO_keepArith
			((G wff) (L class) (j m g r r2 set) (V class) (hK #"G -> pNat (bk_k L j)") (hm #"G -> pNat m")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))") (he #"G -> a64_arith r r2 x_rcx V")
				(hre #"G -> bk_regEnv L j m g r"))
			#"G -> bk_regEnv L j m g r2"
			`(bkO_regKeep hK hm
				(!! iald i @ exp @ exp @ bkO_arithAt (Lsyl he anll) (sylc pAddNat (La1i bkO_n5) anlr)
					(Lsyl bk_regNeRcx anlr)
					,(bkO-ap 'bk_regNeFlags 'anlr (bkO-ap 'ordTrans 'anlr 'anr '(Lsyl hb anll)))) hre))
		# Phase 1 of `add`: `ADD rcx, y`
		(theorem F bkO_phA1
			((bound j m q f a k g s x y va vb set) (G (wff j m q f a k g s x y va vb)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hqv #"G -> q = u1")
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hre #"G -> bk_regEnv L j m g r") (hK #"G -> pNat (bk_k L j)")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))") (hf #"G -> f = ir_fAdd64")
				(ha #"G -> a = ir_l2 x y") (hargy #"G -> bk_arg L j m y (ir_tWord ir_w64)")
				(hxa #"G -> ir_look g x va") (hyb #"G -> ir_look g y vb") (hrcx #"G -> x_reg r x_rcx = va")
				(hs2 #"G -> paLT u2 (bk_size L j m)") (hst #"G -> x_state (bk_image L) p r")
				(hp #"G -> p = bk_addr (bk_idx L j m q)") (hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl))) (g (lambda (h) (list 'Lsyl h 'an3l)))
						(y0e '(Lsyl (bi2i mSetEq) anr)) (pm '(Lsyl bNatCv (Lsyl anl hm)))
						(br `(bkO_argX ,(u 'hre) ,(u 'hargy) ,(u 'hyb) ,(u 'hK) ,(u pm) ,(u 'hb) ,y0e))
						(src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								`(iand ,(u 'hnode) (Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orl (iand ,(u 'ha) (Lsyl orl (Lsyl orl (Lsyl orr (iand ,(u 'hf) (iand ,(u 'hqv) (Lsyl bkO_eAddS (Lsyl bkO_regOfCong ,y0e)))))))))))))))
						(hE (bkO-ap 'bk_EAt (u src) (u 'hj) (u 'hm1) (u 'hq) ins))
						(il (u (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq))) (ar 'anlr)
						(hq2 `(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) ,(g 'hs2))))
						(he `(mEqTrd (Lsyl anr anr) (opsSym (mEqTrd (Lsyl Tsuceq ,(g 'hqv)) (La1i wrW_s1)))))
						(rcx
							`(mEqTrd (Lsyl anll ,ar)
								(Lsyl bkO_wrapCong (sylc pAddEq ,(g 'hrcx) (Lsyl anr (Lsyl ,br anll))))))
						(re2 `(bkO_keepArith ,(g 'hK) ,(g pm) ,(g 'hb) ,ar ,(g 'hre)))
						(hop
							`(bkO_mkB ,(g 'hnode) ,(g 'henv) ,(g 'ha) ,(g 'hxa) ,(g 'hyb) ,re2
								(Lsyl orl (Lsyl orl (Lsyl orr (iand (Lsyl anr anr) (Lsyl orl (iand ,(g 'hf) ,rcx))))))))
						(ph
							`(exp
								(!! opsUseNat q2 (La1i tu2) (bkO_phNext ,(g src) ,(g 'hj) ,(g 'hm1) ,(g 'hq) ,hq2 ,he ,hop)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
						`(!! opsUse y0 (La1i ax_6)
							(bkO_slotAdd ,(u 'hok) (Lsyl anl ,il) (Lsyl anr ,il) ,hE (Lsyl anll ,br)
								(Lsyl anlr ,br) (La1i tu1) (La1i bkO_rcxLt) ,(u 'hp) ,(u 'hst) ,(u 'hcfg) ,ph))))))
		# Phase 1 of `sub` and `eq`: `SUB rcx, y`
		(theorem F bkO_phS1
			((bound j m q f a k g s x y va vb set) (G (wff j m q f a k g s x y va vb)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hqv #"G -> q = u1")
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hre #"G -> bk_regEnv L j m g r") (hK #"G -> pNat (bk_k L j)")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))")
				(hf #"G -> f = ir_fSub64 \/ f = ir_fEq64") (ha #"G -> a = ir_l2 x y")
				(hargy #"G -> bk_arg L j m y (ir_tWord ir_w64)") (hxa #"G -> ir_look g x va")
				(hyb #"G -> ir_look g y vb") (hwa #"G -> word_below word_mod64 va")
				(hrcx #"G -> x_reg r x_rcx = va") (hs2 #"G -> paLT u2 (bk_size L j m)")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl))) (g (lambda (h) (list 'Lsyl h (bkO-pj 1 6))))
						(c6 (lambda (h) (list 'Lsyl h (list 'iand (bkO-pj 1 6) (bkO-pj 2 6)))))
						(y0e '(Lsyl (bi2i mSetEq) anr)) (pm '(Lsyl bNatCv (Lsyl anl hm)))
						(br `(bkO_argX ,(u 'hre) ,(u 'hargy) ,(u 'hyb) ,(u 'hK) ,(u pm) ,(u 'hb) ,y0e))
						(src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								`(iand ,(u 'hnode) (Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orl (iand ,(u 'ha) (Lsyl orl (Lsyl orr (iand ,(u 'hf) (iand ,(u 'hqv) (Lsyl bkO_eSubS (Lsyl bkO_regOfCong ,y0e))))))))))))))
						(hE (bkO-ap 'bk_EAt (u src) (u 'hj) (u 'hm1) (u 'hq) ins))
						(il (u (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq))) (ar (bkO-pj 3 6)) (wd (bkO-pj 4 6))
						(eqh (bkO-pj 5 6)) (N (bkO-pj 6 6))
						(hq2 `(iand (Lsyl anl ,N) (mpbird (Lsyl word_ltCongL (Lsyl anr ,N)) ,(g 'hs2))))
						(he `(mEqTrd (Lsyl anr ,N) (opsSym (mEqTrd (Lsyl Tsuceq ,(g 'hqv)) (La1i wrW_s1)))))
						(eqv
							`(mEqTrd
								(Lsyl bkO_wrapCong (sylc pAddEq (opsSym (Lsyl anr ,(c6 br))) (La1i mEqId)))
								(mEqTrd ,eqh (mEqTrd (Lsyl bkO_wrapCong ,(g 'hrcx)) ,(g '(sylc a64_wrapId (Lsyl bNatCv (Lsyl anl hwa)) (Lsyl anr hwa)))))))
						(re2 `(bkO_keepArith ,(g 'hK) ,(g pm) ,(g 'hb) ,ar ,(g 'hre)))
						(hop
							`(bkO_mkB ,(g 'hnode) ,(g 'henv) ,(g 'ha) ,(g 'hxa) ,(g 'hyb) ,re2
								(Lsyl orl (Lsyl orl (Lsyl orr (iand (Lsyl anr ,N) (Lsyl orr (iand ,(g 'hf) (iand ,wd ,eqv)))))))))
						(ph
							`(exp
								(exp (exp (!! opsUseNat q2 (La1i tu2) (bkO_phNext ,(g src) ,(g 'hj) ,(g 'hm1) ,(g 'hq) ,hq2 ,he ,hop)))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						`(!! opsUse y0 (La1i ax_6)
							(bkO_slotSub ,(u 'hok) (Lsyl anl ,il) (Lsyl anr ,il) ,hE (Lsyl anll ,br)
								(Lsyl anlr ,br) (La1i tu1) (La1i bkO_rcxLt) ,(u 'hp) ,(u 'hst) ,(u 'hcfg) ,ph))))))
		# A source step whose pushed value `c` is determined: push `x0`
		(theorem F bkO_srcPick
			((bound c g2 s2 o set) (G wff) (P (wff c)) (L class) (g x0 k z w n s set)
				(h
					#"G -> E. c E. g2 E. s2 ((P /\ zOp c g g2) /\ (ir_state z k g2 w n s2 /\ A. o (ir_out word_V (bk_prog L) s o <-> ir_out word_V (bk_prog L) s2 o)))")
				(hu #"G -> P -> c = x0"))
			#"G -> E. g2 E. s2 ((zOp x0 g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V (bk_prog L) s o <-> ir_out word_V (bk_prog L) s2 o))"
			'(Lmpd h @ !! opsElim c @ !! eximd g2 @ !! eximd s2 @ exp @ iand
				(iand
					(mpbid (Lsyl a64c_opL @ Lsyl (bi1i mSetEq) @ Lmpd (Lsyl anll anr) (Lsyl hu anl))
						(Lsyl anlr anr)) (Lsyl anrl anr)) (Lsyl anrr anr)))
		(define (bkO-sx src hu)
			(mm1-lazy
				(let* ((u5 (lambda (h) (list 'Lsyl h (bkO-pj 1 5)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						`(bkO_srcStep hat hTs
							(exp
								(exp (exp (exp (bkO_srcPick ,(bkO-ap src (bkO-pj 3 5) (bkO-pj 4 5) (u5 'hx) (u5 'hy) (u5 'hwa) (u5 'hwb) (list 'mEqTrd (bkO-pj 2 5) (u5 'hT)) (bkO-pj 5 5)) ,(u5 hu)))))))))))
		# Source step of `add`, `sub` and `eq`: the pushed value is `x0`
		(theorem F bkO_sxAdd
			((bound gg s2 set) (G wff) (L class) (c0 j m k g s x y va vb x0 set)
				(hat #"G -> bk_srcAt L c0 j (bk_node L j m) g s") (hTs #"G -> ir_isSet (bk_node L j m)")
				(hT #"G -> bk_node L j m = ir_op ir_fAdd64 (ir_l2 x y) k") (hx #"G -> ir_look g x va")
				(hy #"G -> ir_look g y vb") (hwa #"G -> word_below word_mod64 va")
				(hwb #"G -> word_below word_mod64 vb") (hv #"G -> x0 = a64_wrap (pAdd va vb)"))
			#"G -> E. gg (zOp x0 g gg /\ E. s2 bk_srcAt L c0 j k gg s2)"
			(mm1-proof
				(bkO-sx 'bk_srcAdd
					`(exp
						(mEqTrd (mpbid ,(bkO-ap 'a64_addAt '(Lsyl hwa anl) '(Lsyl hwb anl)) anr)
							(opsSym (Lsyl hv anl)))))))
		(theorem F bkO_sxSub
			((bound gg s2 set) (G wff) (L class) (c0 j m k g s x y va vb x0 set)
				(hat #"G -> bk_srcAt L c0 j (bk_node L j m) g s") (hTs #"G -> ir_isSet (bk_node L j m)")
				(hT #"G -> bk_node L j m = ir_op ir_fSub64 (ir_l2 x y) k") (hx #"G -> ir_look g x va")
				(hy #"G -> ir_look g y vb") (hwa #"G -> word_below word_mod64 va")
				(hwb #"G -> word_below word_mod64 vb") (hw0 #"G -> x_word x0")
				(hv #"G -> a64_wrap (pAdd vb x0) = va"))
			#"G -> E. gg (zOp x0 g gg /\ E. s2 bk_srcAt L c0 j k gg s2)"
			(mm1-proof
				(let* ((sa `(mpbid ,(bkO-ap 'a64_subAt '(Lsyl hwa anl) '(Lsyl hwb anl)) anr)))
					(bkO-sx 'bk_srcSub
						(list 'exp
							(bkO-ap 'bk_subUniq (list 'Lsyl 'anl sa) '(Lsyl hw0 anl)
								(list 'mEqTrd (list 'Lsyl 'anr sa) '(opsSym (Lsyl hv anl)))
								'(Lsyl bNatCv (Lsyl anl (Lsyl hwb anl)))))))))
		(theorem F bkO_sxEq
			((bound gg s2 set) (G wff) (L class) (c0 j m k g s x y va vb x0 set)
				(hat #"G -> bk_srcAt L c0 j (bk_node L j m) g s") (hTs #"G -> ir_isSet (bk_node L j m)")
				(hT #"G -> bk_node L j m = ir_op ir_fEq64 (ir_l2 x y) k") (hx #"G -> ir_look g x va")
				(hy #"G -> ir_look g y vb") (hwa #"G -> word_below word_mod64 va")
				(hwb #"G -> word_below word_mod64 vb") (h1 #"G -> va = vb -> x0 = c1")
				(h0 #"G -> ~ va = vb -> x0 = cz"))
			#"G -> E. gg (zOp x0 g gg /\ E. s2 bk_srcAt L c0 j k gg s2)"
			(mm1-proof
				(bkO-sx 'bk_srcEq
					'(eord (exp (mEqTrd (Lsyl anr anr) (opsSym (Lmpd (Lsyl anl anr) (Lsyl h1 anl)))))
						(exp (mEqTrd (Lsyl anr anr) (opsSym (Lmpd (Lsyl anl anr) (Lsyl h0 anl)))))))))
		(theorem F bkO_rcxNe ((S class)) #"pNat S -> ~ x_rcx = bk_reg S"
			'(Lsyl (con3 Teqcom) bk_regNeRcx))
		(theorem F bkO_lt0w64 () #"paLT mz word_mod64"
			(bkO-mp 'ordTrans 'pZeroNat 'word_bound0w1
				(bkO-mp 'ordTrans 'word_mod1Nat 'word_bound2w8 'word_bound256w64)))
		(theorem F bkO_lt1w64 () #"paLT u1 word_mod64"
			'(mpbi (word_ltCongL wrW_s0) word_bound1w64))
		(theorem F bkO_lt1w1 () #"paLT u1 word_mod1"
			'(mpbi (word_ltCongL wrW_s0) word_bound1w1))
		# Phase 2 of `add` and `sub`: `MOV D, rcx`, the node is done with the value `x0` of rcx
		(theorem F bkO_phW2
			((bound gg s2 j m q f a k g s x y x0 set) (G (wff j m q f a k g s x y x0)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hqv #"G -> q = u2")
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hre #"G -> bk_regEnv L j m g r") (hK #"G -> pNat (bk_k L j)")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))")
				(hf #"G -> f = ir_fAdd64 \/ f = ir_fSub64") (ha #"G -> a = ir_l2 x y")
				(hsz #"G -> bk_size L j m = Tb1 u1") (hx0 #"G -> x0 = x_reg r x_rcx")
				(hsx #"G -> E. gg (zOp x0 g gg /\ E. s2 bk_srcAt L c0 j k gg s2)")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl))) (g (lambda (h) (list 'Lsyl h 'anll)))
						(pm '(Lsyl bNatCv (Lsyl anl hm))) (pD `(sylc pAddNat hK ,pm))
						(rD (bkO-ap 'bk_regRange pD 'hb)) (src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								`(iand ,(u 'hnode) (Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orl (iand ,(u 'ha) (Lsyl orr (iand ,(u 'hf) (iand ,(u 'hqv) (La1i mEqId))))))))))))
						(hE (bkO-ap 'bk_EAt (u src) (u 'hj) (u 'hm1) (u 'hq) ins))
						(il (u (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq)))
						(hq1 '(mEqTrd (Lsyl Tsuceq hqv) (mEqTrd (La1i wrW_s2) (opsSym hsz))))
						(wx
							`(mpbird (Lsyl bkO_wordCong hx0)
								,(bkO-ap 'bkO_regWord 'hst '(La1i tu1) '(La1i bkO_rcxLt)))) (tye 'anlr)
						(eff 'anr)
						(fin
							`(bkO_finish ,(g src) ,(g 'hj) ,(g 'hm) ,(g 'hnode) ,(g 'henv) ,(g 'hre)
								(!! iald v0 (!! iald s0 (exp (Lmpd (Lsyl ,(g 'hf) anl) (eord (exp (sylc absurd (La1i bkO_addNeAddr) (sylc Teqtr3 anr anlr))) (exp (sylc absurd (La1i bkO_subNeAddr) (sylc Teqtr3 anr anlr))))))))
								(Lsyl iex (Lsyl iex (Lsyl iex (iand ,(g 'hnode) (Lsyl orl (Lsyl orr (iand ,(g 'hf) ,tye)))))))
								(mpbird (Lsyl bk_valW64 ,tye) ,(g (list 'Lsyl 'bkO_wordBelow wx))) ,(g 'hsx)
								(bkO_keepD ,eff ,(g pD)) (a1d (mEqTrd (Lsyl anl ,eff) (opsSym ,(g 'hx0))))))
						(ph `(exp (bkO_phNode ,(g src) ,(g 'hj) ,(g 'hm) ,(g hq1) ,fin))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
						`(!! opsUse ty (La1i bkO_w64Set)
							(bkO_slotMovR ,(u 'hok) (Lsyl anl ,il) (Lsyl anr ,il) ,hE (La1i tu1)
								(La1i bkO_rcxLt) ,(u `(Lsyl anl ,rD)) ,(u `(Lsyl anr ,rD)) ,(u 'hp) ,(u 'hst)
								,(u 'hcfg) ,ph))))))
		# Phase 2 of `eq`: `MOV D, 1`
		(theorem F bkO_phE2
			((bound j m q f a k g s x y va vb set) (G (wff j m q f a k g s x y va vb)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hqv #"G -> q = u2")
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hre #"G -> bk_regEnv L j m g r") (hK #"G -> pNat (bk_k L j)")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))") (hf #"G -> f = ir_fEq64")
				(ha #"G -> a = ir_l2 x y") (hxa #"G -> ir_look g x va") (hyb #"G -> ir_look g y vb")
				(hrw #"G -> x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va")
				(hs3 #"G -> paLT (Tb1 u1) (bk_size L j m)") (hst #"G -> x_state (bk_image L) p r")
				(hp #"G -> p = bk_addr (bk_idx L j m q)") (hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((g (lambda (h) (list 'Lsyl h 'anll))) (pm '(Lsyl bNatCv (Lsyl anl hm)))
						(pD `(sylc pAddNat hK ,pm)) (rD (bkO-ap 'bk_regRange pD 'hb)) (src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								'(iand hnode (Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orr (iand hf (Lsyl orl (Lsyl orl (iand hqv (La1i mEqId))))))))))))
						(hE (bkO-ap 'bk_EAt src 'hj 'hm1 'hq ins)) (il (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq))
						(eff 'anlr) (N 'anr)
						(hq2 `(iand (Lsyl anl ,N) (mpbird (Lsyl word_ltCongL (Lsyl anr ,N)) ,(g 'hs3))))
						(he `(mEqTrd (Lsyl anr ,N) (opsSym (mEqTrd (Lsyl Tsuceq ,(g 'hqv)) (La1i wrW_s2)))))
						(rc `(bkO_effAt ,eff (La1i tu1) ,(g (list 'Lsyl 'bkO_rcxNe pD)))) (rw (g 'hrw))
						(re2 `(bkO_regKeep ,(g 'hK) ,(g pm) (bkO_keepD ,eff ,(g pD)) ,(g 'hre)))
						(hop
							`(bkO_mkB ,(g 'hnode) ,(g 'henv) ,(g 'ha) ,(g 'hxa) ,(g 'hyb) ,re2
								(Lsyl orl (Lsyl orr (iand (Lsyl anr ,N) (iand ,(g 'hf) (iand (iand (mpbird (Lsyl bkO_wordCong ,rc) (Lsyl anl ,rw)) (mEqTrd (Lsyl bkO_wrapCong (Lsyl Taddeq2 ,rc)) (Lsyl anr ,rw))) (Lsyl anl ,eff))))))))
						(ph
							`(exp
								(!! opsUseNat q2 (La1i bkO_n3) (bkO_phNext ,(g src) ,(g 'hj) ,(g 'hm1) ,(g 'hq) ,hq2 ,he ,hop)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						`(bkO_slotMovI hok (Lsyl anl ,il) (Lsyl anr ,il) ,hE (Lsyl anl ,rD) (Lsyl anr ,rD)
							(La1i tu1) (La1i bkO_lt1w64) hp hst hcfg ,ph)))))
		# Phase 4 of `eq` (the operands differ): `MOV D, 0`, the node is done
		(theorem F bkO_phE4
			((bound j m q f a k g s x y va vb set) (G (wff j m q f a k g s x y va vb)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hqv #"G -> q = u4")
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hre #"G -> bk_regEnv L j m g r") (hK #"G -> pNat (bk_k L j)")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))") (hf #"G -> f = ir_fEq64")
				(ha #"G -> a = ir_l2 x y") (hxa #"G -> ir_look g x va") (hyb #"G -> ir_look g y vb")
				(hwa #"G -> word_below word_mod64 va") (hwb #"G -> word_below word_mod64 vb")
				(hne #"G -> ~ va = vb") (hsz #"G -> bk_size L j m = Tb1 u2")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((c (lambda (h) (list 'Lsyl h 'anll))) (g (lambda (h) (list 'Lsyl h 'an3l)))
						(pm '(Lsyl bNatCv (Lsyl anl hm))) (pD `(sylc pAddNat hK ,pm))
						(rD (bkO-ap 'bk_regRange pD 'hb)) (src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								'(iand hnode (Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orr (iand hf (Lsyl orr (iand hqv (La1i mEqId)))))))))))
						(hE (bkO-ap 'bk_EAt src 'hj 'hm1 'hq ins)) (il (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq))
						(hq1 '(mEqTrd (Lsyl Tsuceq hqv) (mEqTrd (La1i wrW_s4) (opsSym hsz))))
						(x1 '(Lsyl anr anllr)) (tye 'anlr) (eff 'anr)
						(hT `(mEqTrd hnode ,(bkO-ap 'bkO_opEq 'hf 'ha))) (u (lambda (h) (list 'Lsyl h 'anl)))
						(hsx
							`(bkO_sxEq ,(u '(Lsyl anl henv)) ,(u '(sylc x_setTransfer hnode (La1i bkO_opSet)))
								,(u hT) ,(u 'hxa) ,(u 'hyb) ,(u 'hwa) ,(u 'hwb)
								(exp (sylc absurd (Lsyl hne anll) anr))
								(a1d (mEqTrd (Lsyl anr anr) (La1i bk_mzcz)))))
						(fin
							`(bkO_finish ,(g src) ,(g 'hj) ,(g 'hm) ,(g 'hnode) ,(g 'henv) ,(g 'hre)
								(!! iald v0 (!! iald s0 (exp (sylc absurd (La1i bkO_eqNeAddr) (sylc Teqtr3 ,(bkO-up (g 'hf)) anr)))))
								(Lsyl iex (Lsyl iex (Lsyl iex (iand ,(g 'hnode) (Lsyl orl (Lsyl orl (Lsyl orr (iand ,(g 'hf) ,tye))))))))
								(mpbird (Lsyl bk_valW1 ,tye) (iand (Lsyl anl anllr) (mpbird (Lsyl word_ltCongL ,x1) (La1i word_bound0w1))))
								,(list 'Lsyl hsx 'anll) (bkO_keepD ,eff ,(g pD))
								(a1d (mEqTrd (Lsyl anl ,eff) (opsSym ,x1)))))
						(ph `(exp (bkO_phNode ,(g src) ,(g 'hj) ,(g 'hm) ,(g hq1) ,fin))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
						`(!! opsUseNat x1 (La1i pZeroNat)
							(!! opsUse ty (La1i bkO_w1Set)
								(bkO_slotMovI ,(c 'hok) ,(c `(Lsyl anl ,il)) ,(c `(Lsyl anr ,il)) ,(c hE) ,(c `(Lsyl anl ,rD)) ,(c `(Lsyl anr ,rD)) (La1i pZeroNat) (La1i bkO_lt0w64) ,(c 'hp) ,(c 'hst) ,(c 'hcfg) ,ph)))))))
		# The slot after phase `q` is phase `q2 = q + 1`
		(theorem F bkO_idxS
			((G wff) (L class) (j m q q2 set) (hsrc #"G -> bk_src L") (hj #"G -> word_below (bk_nb L) j")
				(hm1 #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(he #"G -> q2 = ms q"))
			#"G -> bk_idx L j m q2 = ms (bk_idx L j m q)"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl))) (pq (bkO-up '(Lsyl bNatCv (Lsyl anl hq))))
						(pd '(Lsyl bNatCv anrl))
						(pidx (bkO-up `(Lsyl anl ,(bkO-ap 'bk_idxLt 'hsrc 'hj 'hm1 'hq)))))
					(refine
						`(!! opsUseNat d (La1i tu1)
							(mEqTrd
								(Lsyl bkO_idxCong (mEqTrd ,(u 'he) (opsSym (mEqTrd (Lsyl Taddeq2 anrr) (Lsyl bkO_add1 ,pq)))))
								(mEqTrd ,(bkO-ap 'bk_idxPlus (u 'hsrc) (u 'hj) (u 'hm1) pq pd) (mEqTrd (Lsyl Taddeq2 anrr) (Lsyl bkO_add1 ,pidx)))))))))
		# Completing an `eq` node with the pushed value `x1`
		(theorem F bkO_finEq
			((bound j m f a k g s x y va vb x1 i set) (G (wff j m f a k g s x y va vb x1)) (L class)
				(c0 r r2 set) (hsrc #"G -> bk_src L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hnode #"G -> bk_node L j m = ir_op f a k")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hre #"G -> bk_regEnv L j m g r")
				(hf #"G -> f = ir_fEq64") (ha #"G -> a = ir_l2 x y") (hxa #"G -> ir_look g x va")
				(hyb #"G -> ir_look g y vb") (hwa #"G -> word_below word_mod64 va")
				(hwb #"G -> word_below word_mod64 vb") (hx1 #"G -> word_below word_mod1 x1")
				(h1 #"G -> va = vb -> x1 = c1") (h0 #"G -> ~ va = vb -> x1 = cz")
				(hkeep
					#"G -> A. i (pNat i -> paLT i (pAdd (bk_k L j) m) -> x_reg r2 (bk_reg i) = x_reg r (bk_reg i))")
				(hdst #"G -> x_reg r2 (bk_reg (pAdd (bk_k L j) m)) = x1"))
			#"G -> bk_ph L c0 (bk_idx L j (ms m) mz) r2"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl)))
						(hsx
							`(bkO_sxEq (Lsyl anl henv) (sylc x_setTransfer hnode (La1i bkO_opSet))
								(mEqTrd hnode ,(bkO-ap 'bkO_opEq 'hf 'ha)) hxa hyb hwa hwb h1 h0)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						`(!! opsUse ty (La1i bkO_w1Set)
							(bkO_finish ,(u 'hsrc) ,(u 'hj) ,(u 'hm) ,(u 'hnode) ,(u 'henv) ,(u 'hre)
								(!! iald v0 (!! iald s0 (exp (sylc absurd (La1i bkO_eqNeAddr) (sylc Teqtr3 (Lsyl hf anll) anr)))))
								(Lsyl iex (Lsyl iex (Lsyl iex (iand ,(u 'hnode) (Lsyl orl (Lsyl orl (Lsyl orr (iand ,(u 'hf) anr))))))))
								(mpbird (Lsyl bk_valW1 anr) ,(u 'hx1)) ,(u hsx) ,(u 'hkeep) (a1d ,(u 'hdst))))))))
		(theorem F bkO_lt45 () #"paLT u4 (Tb1 u2)"
			'(mpbi (ordLtCongR wrW_s4) (ordLtSuccSelf bkO_n4)))
		# Phase 3 of `eq`: `JRCXZ` to the next node if the operands are equal, else to phase 4
		(theorem F bkO_phE3
			((bound j m q f a k g s x y va vb set) (G (wff j m q f a k g s x y va vb)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hqv #"G -> q = Tb1 u1")
				(hnode #"G -> bk_node L j m = ir_op f a k") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hre #"G -> bk_regEnv L j m g r") (hK #"G -> pNat (bk_k L j)")
				(hb #"G -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))") (hf #"G -> f = ir_fEq64")
				(ha #"G -> a = ir_l2 x y") (hxa #"G -> ir_look g x va") (hyb #"G -> ir_look g y vb")
				(hwa #"G -> word_below word_mod64 va") (hwb #"G -> word_below word_mod64 vb")
				(hrw #"G -> x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va")
				(hD1 #"G -> x_reg r (bk_reg (pAdd (bk_k L j) m)) = u1") (hsz #"G -> bk_size L j m = Tb1 u2")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((c (lambda (h) (list 'Lsyl h 'anll))) (h0 (lambda (h) (list 'Lsyl h 'anll)))
						(pm '(Lsyl bNatCv (Lsyl anl hm))) (pD `(sylc pAddNat hK ,pm))
						(rD (bkO-ap 'bk_regRange pD 'hb)) (src '(Lsyl anl hok))
						(ins
							(bkO-insOp
								'(iand hnode (Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orr (iand hf (Lsyl orl (Lsyl orr (iand hqv (La1i mEqId))))))))))))
						(hE (bkO-ap 'bk_EAt src 'hj 'hm1 'hq ins)) (il (bkO-ap 'bk_idxLt src 'hj 'hm1 'hq))
						(cveq '(Lsyl anr anlr)) (q4e '(Lsyl anr anr))
						(he `(mEqTrd ,q4e (opsSym (mEqTrd (Lsyl Tsuceq ,(c 'hqv)) (La1i wrW_s3)))))
						(hq4
							`(iand (Lsyl anl anr)
								(mpbird (Lsyl word_ltCongL ,q4e) (mpbird (Lsyl ordLtCongR ,(c 'hsz)) (La1i bkO_lt45)))))
						(idxS `(bkO_idxS ,(c src) ,(c 'hj) ,(c 'hm1) ,(c 'hq) ,he))
						(il4 (bkO-ap 'bk_idxLt (c src) (c 'hj) (c 'hm1) hq4))
						(ins4
							(bkO-insOp
								(list 'iand (c 'hnode) `(Lsyl orr (Lsyl iex (Lsyl iex (Lsyl orr (iand ,(c 'hf) (Lsyl orr (iand ,q4e (La1i mEqId)))))))))))
						(hE1
							`(mEqTrd (Lsyl x_atCong (opsSym ,idxS))
								,(bkO-ap 'bk_EAt (c src) (c 'hj) (c 'hm1) hq4 ins4)))
						(hs1
							(c
								(bkO-ap 'bk_eMovISeq `(Lsyl anl ,rD) `(Lsyl anr ,rD) '(La1i pZeroNat) '(La1i bkO_lt0w64))))
						(wcv `(mpbird (Lsyl bkO_wordCong ,cveq) ,(c '(Lsyl anl hrw))))
						(eqcv `(mEqTrd (Lsyl bkO_wrapCong (Lsyl Taddeq2 ,cveq)) ,(c '(Lsyl anr hrw))))
						(subZ (bkO-ap 'a64_subZero (c 'hwa) (c 'hwb) wcv eqcv))
						(veq `(mpbid ,(bkO-up (bkO-up subZ)) (mEqTrd ,(bkO-up (bkO-up cveq)) anr)))
						(k1 (lambda (h) (list 'Lsyl h 'anl)))
						(fin
							`(bkO_finEq ,(k1 (h0 (c src))) ,(k1 (h0 (c 'hj))) ,(k1 (h0 (c 'hm)))
								,(k1 (h0 (c 'hnode))) ,(k1 (h0 (c 'henv))) ,(k1 (h0 (c 'hre)))
								,(k1 (h0 (c 'hf))) ,(k1 (h0 (c 'ha))) ,(k1 (h0 (c 'hxa))) ,(k1 (h0 (c 'hyb)))
								,(k1 (h0 (c 'hwa))) ,(k1 (h0 (c 'hwb)))
								(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i bkO_lt1w1)))
								(a1d (mEqTrd (Lsyl anr anr) (La1i bk_u1c1)))
								(exp (sylc absurd anr ,(k1 (k1 veq))))
								(!! iald i (a1d (a1d (Lsyl bkO_atM anllr))))
								(mEqTrd (Lsyl bkO_atM anllr) (mEqTrd ,(k1 (h0 (c 'hD1))) (opsSym (Lsyl anr anr))))))
						(ph0
							`(exp
								(exp (mpbird (Lsyl bkO_phCong (Lsyl Tsuceq (opsSym ,(k1 (k1 idxS))))) (!! opsUseNat x1 (La1i tu1) (bkO_phNode ,(k1 (h0 (c src))) ,(k1 (h0 (c 'hj))) ,(k1 (h0 (c 'hm))) (mEqTrd (Lsyl Tsuceq ,(k1 (h0 q4e))) (mEqTrd (La1i wrW_s4) (opsSym ,(k1 (h0 (c 'hsz)))))) ,fin))))))
						(ne
							`(mtd (mtd anr (exp (mEqTrd (opsSym ,(bkO-up (bkO-up (bkO-up cveq)))) anr)))
								(exp (mpbird (Lsyl ,(bkO-up (bkO-up subZ)) anl) anr))))
						(re2
							`(bkO_regKeep ,(h0 (c 'hK)) ,(h0 (c pm))
								(!! iald i (a1d (a1d (Lsyl bkO_atM anlr)))) ,(h0 (c 'hre))))
						(hop
							`(bkO_mkB ,(h0 (c 'hnode)) ,(h0 (c 'henv)) ,(h0 (c 'ha)) ,(h0 (c 'hxa))
								,(h0 (c 'hyb)) ,re2 (Lsyl orr (iand ,(h0 q4e) (iand ,(h0 (c 'hf)) ,ne)))))
						(ph1
							`(exp
								(exp (bkO_phNext ,(h0 (c src)) ,(h0 (c 'hj)) ,(h0 (c 'hm1)) ,(h0 (c 'hq)) ,(h0 hq4) ,(h0 he) ,hop)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
						`(!! opsUseNat cv (Lsyl anl ,(bkO-ap 'bkO_regWord 'hst '(La1i tu1) '(La1i bkO_rcxLt)))
							(!! opsUseNat q4 (La1i bkO_n4)
								(bkO_slotJrcxz ,(c 'hok) ,(c `(Lsyl anl ,il)) ,(c `(Lsyl anr ,il)) ,(c hE) (mpbid (Lsyl word_ltCongL ,idxS) (Lsyl anr ,il4)) ,hE1 ,hs1 ,(c 'hp) ,(c 'hst) ,(c 'hcfg) ,ph0 ,ph1)))))))
		# ============================================================================================================
		# Dispatch
		# ============================================================================================================
		(define (bkO-blk src wb) (list 'Lmpd wb (list 'Lsyl '(!! eal j) (list 'Lsyl 'anrl src))))
		(theorem F bkO_nNat ((bound j set) (L class)) #"bk_src L -> word_below (bk_nb L) j -> pNat (bk_n L j)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				`(exp @ !! opsUse n0 (Lsyl anrl ,(bkO-blk 'anl 'anr)) @ mpbird
					(Lsyl bNatCong @ Lsyl bk_nUniq @ Lsyl anl anr) (Lsyl anl @ Lsyl anl anr))))
		(theorem F bkO_kNat ((bound j set) (L class)) #"bk_src L -> word_below (bk_nb L) j -> pNat (bk_k L j)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) `(exp @ Lsyl anl @ Lsyl anl @ Lsyl anlr ,(bkO-blk 'anl 'anr))))
		(theorem F bkO_nTerm ((bound j set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> ~ bk_isOp (bk_node L j (bk_n L j))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				`(exp @ !! opsUse n0 (Lsyl anrl ,(bkO-blk 'anl 'anr)) @ mpbird
					(noteqd @ bkF_cIsOp @ bkF_cNode (La1i mEqId) @ Lsyl bk_nUniq @ Lsyl anl anr)
					(Lsyl anrl @ Lsyl anl anr))))
		# An operation node is before the terminator
		(theorem F bkO_mLt ((bound j m f a k set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_node L j m = ir_op f a k -> word_below (bk_n L j) m"
			(mm1-proof
				(let ((pm '(Lsyl bNatCv (Lsyl anl anlr))))
					(let ((pn '(sylc bkO_nNat an3l anllr)))
						(let ((up bkO-up))
							(tac-bind
								(tac-bind (mm1-call up pm) (lambda (%u82) (tac-bind (mm1-call up pn) (lambda (%u83) (tac-return `(mpbid (sylc pPeano2 ,%u82 ,%u83) anr))))))
								(lambda (meq) (tac-bind (mm1-call up '(sylc bkO_nTerm an3l anllr)) (lambda (%u84) (tac-bind (mm1-call up pm) (lambda (%u85) (tac-bind (mm1-call up pn) (lambda (%u86) (tac-return `(exp (exp (exp (iand (Lsyl anl anlr) (Lmpd (sylc ordSuccBound ,pm (Lsyl anr anlr)) (eord (exp (sylc absurd ,%u84 (mpbird (bkF_cIsOp (bkF_cNode (La1i mEqId) (opsSym ,meq))) (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl anr anl))))))) (exp (mpbid (sylc ordSucc ,%u85 ,%u86) anr))))))))))))))))))))))
		(theorem F bkO_n11 () #"pNat (Tb1 (Tb1 (Tb0 u1)))"
			(a64-nat 11))
		(theorem F bkO_s11 () #"ms (Tb1 (Tb1 (Tb0 u1))) = Tb0 (Tb0 (Tb1 u1))"
			(a64-suc 11))
		# The destination slot of an operation node is a value slot
		(theorem F bkO_hb ((bound j m set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (bk_n L j) m -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1)))"
			(mm1-proof
				(let ((pm '(Lsyl bNatCv (Lsyl anl anr))))
					(let ((pK '(sylc bkO_kNat anll anlr)))
						(let ((pn '(sylc bkO_nNat anll anlr)))
							(let ((up bkO-up))
								(tac-bind (tac-bind (mm1-call up pm) (lambda (%u87) (tac-bind (mm1-call up pn) (lambda (%u88) (tac-bind (mm1-call up 'anr) (lambda (%u89) (tac-return `(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (mpbird (sylc ordSucc ,%u87 ,%u88) (Lsyl anr ,%u89))))))))))) (lambda (wb2) (tac-bind (tac-bind (mm1-call up 'anll) (lambda (%v90) (tac-bind (mm1-call up 'anlr) (lambda (%v91) (tac-return (bkO-ap 'bk_fitAt %v90 %v91 wb2)))))) (lambda (fit) (tac-bind (tac-bind (mm1-call up pK) (lambda (%u92) (tac-bind (mm1-call up pm) (lambda (%u93) (tac-return `(mEqTrd (Lsyl Taddeq2 (Lsyl anr anr)) (sylc pAddS ,%u92 ,%u93))))))) (lambda (eq) (tac-bind (tac-bind (mm1-call up pK) (lambda (%u94) (tac-bind (mm1-call up pm) (lambda (%u95) (tac-return `(exp (exp (!! opsUseNat m2 (Lsyl pSuccNat ,pm) (mpbid (sylc ordSucc (sylc pAddNat ,%u94 ,%u95) (La1i bkO_n11)) (mpbird (La1i (ordLtCongR bkO_s11)) (mpbid (Lsyl word_ltCongL ,eq) ,fit))))))))))) (lambda (%v96) (refine %v96)))))))))))))))
		(theorem F bkO_opInj ((f a k F A K set)) #"ir_op f a k = ir_op F A K -> f = F /\ a = A"
			(let* ((S (bkO-mp 'ir_pairIsSet 'ir_setIsSet 'bkO_pS)))
				(list 'Lsyl '(iand anl (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl ir_pairInj anr))))
					(list 'Lsyl (bkO-mp 'ir_pairInjC 'ir_setIsSet 'bkO_pS 'ir_setIsSet 'bkO_pS)
						(list 'Lsyl 'anr (bkO-mp 'ir_pairInjC 'ir_czIsSet S 'ir_czIsSet S))))))
		(theorem F bkO_l2Inj ((x y x2 y2 set)) #"ir_l2 x y = ir_l2 x2 y2 -> x = x2 /\ y = y2"
			(let* ((S (bkO-mp 'ir_pairIsSet 'ir_setIsSet 'ir_czIsSet)))
				(list 'Lsyl
					(list 'iand 'anl
						(list 'Lsyl 'anl
							(list 'Lsyl
								(bkO-mp 'ir_pairInjC 'ir_setIsSet 'ir_czIsSet 'ir_setIsSet 'ir_czIsSet) 'anr)))
					(bkO-mp 'ir_pairInjC 'ir_setIsSet S 'ir_setIsSet S))))
		(theorem F bkO_l2Ne ((x y set)) #"~ ir_l2 x y = cz"
			'(ax_mp ir_setIsSet ir_pairNeCz))
		(theorem F bkO_elCong ((A B P class)) #"A = B -> (A e. P <-> B e. P)"
			'(!! exeqd aux1 @ aneq1d Teqeq2))
		# The operation at node `m` is supported
		(theorem F bkO_opAt ((bound j m l x y v sg j2 b set) (L class) (f a k set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (bk_n L j) m -> bk_node L j m = ir_op f a k -> E. l ((f = ir_fConst1 l /\ a = cz) /\ word_below word_mod1 l) \/ E. l ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l) \/ ((f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64) /\ E. x E. y (a = ir_l2 x y /\ (bk_arg L j m x (ir_tWord ir_w64) /\ bk_arg L j m y (ir_tWord ir_w64)))) \/ E. v E. sg ((f = ir_fAddr v sg /\ a = cz) /\ E. j2 E. b (word_below (bk_nb L) j2 /\ bk_at L j2 = ir_block v sg b))"
			(mm1-proof
				(let*
					((opOk
							(list 'Lmpd 'anlr
								(list 'Lsyl '(!! eal m) (list 'Lsyl 'anl (list 'Lsyl 'anrr (bkO-blk 'an3l 'anllr))))))
						(inj '(Lsyl bkO_opInj (mEqTrd (opsSym (Lsyl anr anl)) anr)))
						(hf `(Lsyl Teqeq1 (opsSym (Lsyl anl ,inj))))
						(ha `(Lsyl Teqeq1 (opsSym (Lsyl anr ,inj)))) (fa `(aneqd ,hf ,ha)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						`(exp
							(exp
								(exp (Lmpd ,opOk (!! opsElim fo (!! opsElim ao (!! opsElim ko (impd (exp (bi1d (oreqd (oreqd (oreqd (exeqd (aneq1d ,fa)) (exeqd (aneq1d ,fa))) (aneqd (oreqd (oreqd ,hf ,hf) ,hf) (exeqd (exeqd (aneq1d ,ha))))) (exeqd (exeqd (aneq1d ,fa))))))))))))))))))
		(theorem F bkO_blk ((bound j2 b set) (L class) (v s set))
			#"bk_src L -> E. j2 E. b (word_below (bk_nb L) j2 /\ bk_at L j2 = ir_block v s b) -> E. b ir_block v s b e. bk_prog L"
			(mm1-proof
				(let* ((parts '(Lsyl bkF_blockParts (Lsyl anr anr))))
					(refine
						`(!! opsElim j2
							(!! eximd b
								(exp (mpbid (Lsyl bkO_elCong (sylc ir_pairEq (Lsyl anl ,parts) (sylc ir_pairEq (Lsyl anrl ,parts) (Lsyl anrr ,parts)))) (Lsyl anl (sylc (!! bk_blockIn aux1 aux2) anl (Lsyl anl anr)))))))))))
		(theorem F bkO_argW
			((G wff) (L J M class) (g x va set) (hte #"G -> bk_tyEnv L J M g")
				(harg #"G -> bk_arg L J M x (ir_tWord ir_w64)") (hlk #"G -> ir_look g x va")
				(hK #"G -> pNat (bk_k L J)") (hM #"G -> pNat M"))
			#"G -> word_below word_mod64 va"
			'(Lmpd (bkO_argV hte harg hK hM) @ !! opsElim vv @ exp @ mpbid
				(bkF_cWb (La1i mEqId) (sylc ir_lookFun (Lsyl anl anr) (Lsyl hlk anl))) (Lsyl anr anr)))
		(theorem F bkO_lt25 () #"paLT u2 (Tb1 u2)"
			(bkO-mp 'ordTrans 'tu2 'bkO_lt23 (bkO-mp 'ordTrans 'bkO_n3 'bkO_lt34 'bkO_lt45)))
		(theorem F bkO_lt35 () #"paLT (Tb1 u1) (Tb1 u2)"
			(bkO-mp 'ordTrans 'bkO_n3 'bkO_lt34 'bkO_lt45))
		# A binary operation node has at least three slots
		(theorem F bkO_szB
			((G wff) (L class) (j m f a k set) (hnode #"G -> bk_node L j m = ir_op f a k")
				(hf #"G -> (f = ir_fAdd64 \/ f = ir_fSub64) \/ f = ir_fEq64"))
			#"G -> paLT u2 (bk_size L j m)"
			`(Lmpd hf @ eord
				(exp @ mpbird (Lsyl ordLtCongR ,(bkO-ap 'bk_sizeK3 '(Lsyl hnode anl) 'anr)) (La1i bkO_lt23))
				(exp @ mpbird
					(Lsyl ordLtCongR @ Lsyl bk_sizeK5 @ mEqTrd (Lsyl hnode anl)
						,(bkO-ap 'bkO_opEq 'anr '(La1i mEqId))) (La1i bkO_lt25))))
		(theorem F bkO_f3 ((G A B C wff) (h #"G -> (A \/ B) \/ C")) #"G -> (B \/ C) \/ A"
			'(Lmpd h @ eord (eord (La1i orr) (La1i @ Lsyl orl orl)) (La1i @ Lsyl orl orr)))
		(define (bkO-L n h) (if (= n 0) h (list 'Lsyl (bkO-L (- n 1) h) 'anl)))
		(define (bkO-Ls n hs) (map (lambda (h) (bkO-L n h)) hs))
		# Phase 0 of every operation node
		(theorem F bkO_q0
			((bound j m q f a k g s set) (G (wff j m q f a k g s)) (L class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (bk_n L j) m")
				(hm1 #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hqv #"G -> q = mz") (hnode #"G -> bk_node L j m = ir_op f a k")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hre #"G -> bk_regEnv L j m g r")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (hK (list 'sylc 'bkO_kNat src 'hj))
						(hb (bkO-ap 'bkO_hb src 'hj 'hm)) (pm '(Lsyl bNatCv (Lsyl anl hm)))
						(te '(Lsyl anrl henv)) (pre9 '(hok hj hm hm1 hq hqv hnode henv hre))
						(pre (bkO-app pre9 (list hK hb))) (post '(hst hp hcfg))
						(args (lambda (n ps mid) (bkO-app (bkO-Ls n ps) mid (bkO-Ls n post))))
						(cst
							(lambda (th)
								(list '!! 'opsElim 'l (list 'exp (cons th (args 1 pre '((Lsyl anll anr) (Lsyl anlr anr) (Lsyl anr anr))))))))
						(F4 '(Lsyl anlr anll)) (hf4 (list 'bkO_f3 F4))
						(ph
							(cons 'bkO_phB0
								(args 4 pre (list hf4 '(Lsyl (Lsyl anl anr) anll) '(Lsyl (Lsyl anrl anr) anll) '(Lsyl anl anlr) '(Lsyl anl anr) (bkO-ap 'ordTrans '(La1i tu1) '(La1i bkO_lt12) (list 'bkO_szB (bkO-L 4 'hnode) hf4))))))
						(core
							(list 'Lmpd
								(list 'bkO_argV (bkO-L 2 te) '(Lsyl anrl anr) (bkO-L 2 hK) (bkO-L 2 pm))
								(list '!! 'opsElim 'va (list 'exp (list 'Lmpd (list 'bkO_argV (bkO-L 3 te) '(Lsyl (Lsyl anrr anr) anl) (bkO-L 3 hK) (bkO-L 3 pm)) (list '!! 'opsElim 'vb (list 'exp ph)))))))
						(bin
							(list 'impd
								(list 'exp (list '!! 'opsElim 'x (list '!! 'opsElim 'y (list 'exp core))))))
						(adr
							(list '!! 'opsElim 'v
								(list '!! 'opsElim 'sg (list 'exp (cons 'bkO_phAddr (args 1 pre9 (list '(Lsyl anll anr) '(Lsyl anlr anr) (list 'sylc 'bkO_blk (bkO-L 1 src) '(Lsyl anr anr))))))))))
					(with-dummies (aux1 aux2)
						(list 'Lmpd (bkO-ap 'bkO_opAt src 'hj 'hm 'hnode)
							(list 'eord (list 'eord (list 'eord (cst 'bkO_phC1) (cst 'bkO_phC64)) bin) adr))))))
		# The later phases of a binary operation node
		(theorem F bkO_qB
			((bound j m q f a k g s x y va vb set) (G (wff j m q f a k g s x y va vb)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (bk_n L j) m") (hm1 #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hnode #"G -> bk_node L j m = ir_op f a k")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hre #"G -> bk_regEnv L j m g r")
				(ha #"G -> a = ir_l2 x y") (hxa #"G -> ir_look g x va") (hyb #"G -> ir_look g y vb")
				(hd
					#"G -> (q = u1 /\ x_reg r x_rcx = va) \/ (q = u2 /\ (f = ir_fAdd64 /\ x_reg r x_rcx = a64_wrap (pAdd va vb) \/ (f = ir_fSub64 \/ f = ir_fEq64) /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va))) \/ (q = Tb1 u1 /\ (f = ir_fEq64 /\ ((x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va) /\ x_reg r (bk_reg (pAdd (bk_k L j) m)) = u1))) \/ (q = u4 /\ (f = ir_fEq64 /\ ~ va = vb))")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (hK (list 'sylc 'bkO_kNat src 'hj))
						(hb (bkO-ap 'bkO_hb src 'hj 'hm)) (pm '(Lsyl bNatCv (Lsyl anl hm)))
						(te '(Lsyl anrl henv))
						(pre
							(lambda (n qv)
								(bkO-app (bkO-Ls n '(hok hj hm hm1 hq)) (list qv) (bkO-Ls n (list 'hnode 'henv 'hre hK hb)))))
						(post (lambda (n) (bkO-Ls n '(hst hp hcfg))))
						(abs
							(list 'exp
								(list 'sylc 'absurd '(La1i bkO_l2Ne) (list 'sylc 'Teqtr3 (bkO-L 1 'ha) '(Lsyl anlr anr)))))
						(inj (list 'Lsyl 'bkO_l2Inj (list 'sylc 'Teqtr3 (bkO-L 2 'ha) '(Lsyl anl anr))))
						(argx (list 'mpbird (list 'Lsyl 'bkO_argCong (list 'Lsyl 'anl inj)) '(Lsyl anrl anr)))
						(argy (list 'mpbird (list 'Lsyl 'bkO_argCong (list 'Lsyl 'anr inj)) '(Lsyl anrr anr)))
						(wa (list 'bkO_argW (bkO-L 2 te) argx (bkO-L 2 'hxa) (bkO-L 2 hK) (bkO-L 2 pm)))
						(wb (list 'bkO_argW (bkO-L 2 te) argy (bkO-L 2 'hyb) (bkO-L 2 hK) (bkO-L 2 pm)))
						(hf3 '(bkO_f3 anlr)) (sz2 (list 'bkO_szB (bkO-L 2 'hnode) hf3))
						(sz5
							(lambda (n fe)
								(list 'Lsyl 'bk_sizeK5 (list 'mEqTrd (bkO-L n 'hnode) (bkO-ap 'bkO_opEq fe '(La1i mEqId))))))
						(sxb
							(lambda (n)
								(list (bkO-L n '(Lsyl anl henv)) (bkO-L n '(sylc x_setTransfer hnode (La1i bkO_opSet))))))
						(sxT
							(lambda (n fe) (list 'mEqTrd (bkO-L n 'hnode) (bkO-ap 'bkO_opEq fe (bkO-L n 'ha)))))
						(sxv (lambda (n) (bkO-Ls n '(hxa hyb))))
						(sxw (lambda (n) (list (bkO-L (- n 2) wa) (bkO-L (- n 2) wb)))) (q1v '(Lsyl anl anlr))
						(q1r '(Lsyl anr anlr))
						(q1
							(lambda (th fc add)
								(cons th (bkO-app (pre 4 q1v) (list fc (bkO-L 4 'ha)) (if add (list (bkO-L 2 argy) (bkO-L 4 'hxa) (bkO-L 4 'hyb) q1r (bkO-L 2 sz2)) (list (bkO-L 2 argy) (bkO-L 4 'hxa) (bkO-L 4 'hyb) (bkO-L 2 wa) q1r (bkO-L 2 sz2))) (post 4)))))
						(Q1
							(list 'exp
								(list 'Lmpd (bkO-L 1 hf3) (list 'eord (list 'eord (list 'exp (q1 'bkO_phA1 'anr #true)) (list 'exp (q1 'bkO_phS1 '(Lsyl orl anr) #false))) (list 'exp (q1 'bkO_phS1 '(Lsyl orr anr) #false))))))
						(pN
							(lambda (n)
								(list 'Lsyl 'anl (bkO-ap 'bkO_regWord (bkO-L n 'hst) '(La1i tu1) '(La1i bkO_rcxLt)))))
						(fad '(Lsyl anl anlr)) (x0e '(Lsyl anr anr))
						(q2a
							(cons 'bkO_phW2
								(bkO-app (pre 5 (bkO-L 2 '(Lsyl anl anr))) (list `(Lsyl orl ,fad) (bkO-L 5 'ha) (bkO-ap 'bk_sizeK3 (bkO-L 5 'hnode) (list 'Lsyl 'orl fad)) x0e (cons 'bkO_sxAdd (bkO-app (sxb 5) (list (sxT 5 fad)) (sxv 5) (sxw 5) (list (list 'mEqTrd x0e '(Lsyl anr anlr)))))) (post 5))))
						(fsb '(Lsyl anr anl)) (br6 '(Lsyl anr anll))
						(q2s
							(cons 'bkO_phW2
								(bkO-app (pre 6 (bkO-L 3 '(Lsyl anl anr))) (list (list 'Lsyl 'orr fsb) (bkO-L 6 'ha) (bkO-ap 'bk_sizeK3 (bkO-L 6 'hnode) (list 'Lsyl 'orr fsb)) x0e (cons 'bkO_sxSub (bkO-app (sxb 6) (list (sxT 6 fsb)) (sxv 6) (sxw 6) (list (list 'mpbird `(Lsyl bkO_wordCong ,x0e) (list 'Lsyl 'anl (list 'Lsyl 'anr br6))) (list 'mEqTrd `(Lsyl bkO_wrapCong (Lsyl Taddeq2 ,x0e)) (list 'Lsyl 'anr (list 'Lsyl 'anr br6))))))) (post 6))))
						(q2e
							(cons 'bkO_phE2
								(bkO-app (pre 5 (bkO-L 2 '(Lsyl anl anr))) (list 'anr (bkO-L 5 'ha) (bkO-L 5 'hxa) (bkO-L 5 'hyb) '(Lsyl anr (Lsyl anr anl)) (list 'mpbird (list 'Lsyl 'ordLtCongR (sz5 5 'anr)) '(La1i bkO_lt35))) (post 5))))
						(Q2
							(list 'exp
								(list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'exp (list '!! 'opsUseNat 'x0 (pN 4) q2a)) (list 'exp (list 'Lmpd '(Lsyl anl anr) (list 'eord (list 'exp (list '!! 'opsUseNat 'x0 (pN 5) q2s)) (list 'exp q2e))))))))
						(fe3 '(Lsyl anrl anr))
						(Q3
							(list 'exp
								(cons 'bkO_phE3 (bkO-app (pre 3 '(Lsyl anl anr)) (list fe3 (bkO-L 3 'ha) (bkO-L 3 'hxa) (bkO-L 3 'hyb) (bkO-L 1 wa) (bkO-L 1 wb) '(Lsyl anl (Lsyl anrr anr)) '(Lsyl anr (Lsyl anrr anr)) (sz5 3 fe3)) (post 3)))))
						(Q4
							(list 'exp
								(cons 'bkO_phE4 (bkO-app (pre 3 '(Lsyl anl anr)) (list fe3 (bkO-L 3 'ha) (bkO-L 3 'hxa) (bkO-L 3 'hyb) (bkO-L 1 wa) (bkO-L 1 wb) '(Lsyl anrr anr) (sz5 3 fe3)) (post 3)))))
						(core (list 'Lmpd (bkO-L 2 'hd) (list 'eord (list 'eord (list 'eord Q1 Q2) Q3) Q4)))
						(bin
							(list 'impd
								(list 'exp (list '!! 'opsElim 'x2 (list '!! 'opsElim 'y2 (list 'exp core)))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						(list 'Lmpd (bkO-ap 'bkO_opAt src 'hj 'hm 'hnode)
							(list 'eord
								(list 'eord (list 'eord (list '!! 'opsElim 'l abs) (list '!! 'opsElim 'l abs)) bin)
								(list '!! 'opsElim 'v (list '!! 'opsElim 'sg abs))))))))
		# Every phase of an operation node: successors keep the invariant, a step exists, no `exit` happens there
		(theorem F bk_stepOp ((L class) (c0 w tr p r t set) (bound j m q set))
			#"bk_ok L -> bk_init L c0 w -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_phOp L c0 j m q r -> x_state (bk_image L) p r -> p = bk_addr (bk_idx L j m q) -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkO-pj i 9))) (c1 (lambda (i) (bkO-L 1 (h i))))
						(hm (bkO-ap 'bkO_mLt (list 'Lsyl 'anl (c1 1)) (c1 3) (c1 4) '(Lsyl anl anr)))
						(base
							(lambda (n)
								(list (bkO-L n (c1 1)) (bkO-L n (c1 3)) (bkO-L n hm) (bkO-L n (c1 4)) (bkO-L n (c1 5)))))
						(nd (lambda (n) (list (bkO-L n '(Lsyl anl anr)) (bkO-L n '(Lsyl anr anr)))))
						(fin (lambda (n) (list (bkO-L n (c1 7)) (bkO-L n (c1 8)) (bkO-L n (c1 9)))))
						(q0
							(list 'exp
								(cons 'bkO_q0 (bkO-app (base 1) '((Lsyl anl anr)) (nd 1) '((Lsyl anr anr)) (fin 1)))))
						(X 'anr)
						(qb
							(list 'exp
								(cons 'bkO_qB (bkO-app (base 1) (nd 1) (list `(Lsyl anlr ,X) `(Lsyl anl (Lsyl anll ,X)) `(Lsyl anrl (Lsyl anll ,X)) `(Lsyl anrr (Lsyl anll ,X)) `(Lsyl anr ,X)) (fin 1)))))
						(qB
							(list '!! 'opsElim 'x
								(list '!! 'opsElim 'y (list '!! 'opsElim 'va (list '!! 'opsElim 'vb qb))))))
					(refine
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd (h 6) (list '!! 'opsElim 'f (list '!! 'opsElim 'a (list '!! 'opsElim 'k (list '!! 'opsElim 'g (list '!! 'opsElim 's (list 'impd (list 'exp (list 'eord q0 qB)))))))))))))))))))))))
