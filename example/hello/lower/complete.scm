# Transpiled once from R3.2.1/lower/complete.mm1 at 970aedb02225; this is the source
(define-library (example hello lower complete)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello lower inv) F) example/hello/lower/inv:))
	(export F lwC_eA lwC_pj lwC_up)
	(begin
		(define F (unit "example/hello/lower/complete"))
		(import-unit F example/hello/lower/inv:F)
		# Host given by call position: call `j` returns `x_at Z j`, a count up to the request or a supported errno
		(def F lw_hostOk ((G L Z class) (dummy j set)) wff
			#"A. j (word_below (lw_len L) j -> sys_count (lw_count G L j) (x_at Z j) \/ sys_errno (x_at Z j))")
		# Event `j` of trace `tr` carries the raw result `x_at Z j`
		(def F lw_answers ((L Z tr class) (dummy b d e j l t set)) wff
			#"A. j A. l (word_below (lw_len L) j -> lw_rest tr j l -> E. e E. t (zOp e t l /\ E. b E. d sys_writeEvent c1 b (x_at Z j) d e))")
		# Edges of `lw_step`
		(theorem F lwC_relI ((bound a b set) (P (wff a b))) #"P -> iterEdge a b (relationClass a b P)"
			'(mpi (!! orderedPairExists p) @ !! eximd p @ exp @ iand anr @ Lsyl
				(bi2i (!! relationBit a b)) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anr anl))
		(theorem F lwC_movEdge ((Mi class) (bound n w p r t p2 r2 i j v l set))
			#"n = quote_pair p (quote_pair r t) -> w = quote_pair p2 (quote_pair r2 t) -> x_movStep Mi p r i j v l p2 r2 -> iterEdge n w (lw_step Mi)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(exp @ exp @ Lsyl lwC_relI @ Lsyl (!! iex p) @ Lsyl (!! iex r) @ Lsyl (!! iex t) @ Lsyl
					(!! iex p2) @ Lsyl (!! iex r2) @ !! put t2 @ exp @ iand
					(iand (Lsyl anll anr)
						(sylc Teqtr (Lsyl anlr anr)
							(Lsyl (quote_pairEq mEqId) @ Lsyl (quote_pairEq mEqId) @ Lsyl (bi2i mSetEq) @ Lsyl
								eqcom anl)))
					(orld @ iand (Lsyl (bi2i mSetEq) anl) @ Lsyl (!! iex i) @ Lsyl (!! iex j) @ Lsyl
						(!! iex v) @ Lsyl (!! iex l) @ Lsyl anr anr))))
		(theorem F lwC_emitEdge ((Mi class) (bound n w p r t p2 r2 t2 b z d e set))
			#"n = quote_pair p (quote_pair r t) -> w = quote_pair p2 (quote_pair r2 t2) -> x_emitStep Mi p r p2 r2 b z d e -> zOp e t2 t -> iterEdge n w (lw_step Mi)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(exp @ exp @ exp @ Lsyl lwC_relI @ Lsyl (!! iex p) @ Lsyl (!! iex r) @ Lsyl (!! iex t) @ Lsyl
					(!! iex p2) @ Lsyl (!! iex r2) @ Lsyl (!! iex t2) @ iand (iand an3l anllr) @ orrd @ Lsyl
					(!! iex b) @ Lsyl (!! iex z) @ Lsyl (!! iex d) @ Lsyl (!! iex e) @ iand anlr anr)))
		# `c` runs to an exit configuration with empty remaining trace and exit status `bit`
		(def F local lwC_ends ((Mi class) (c bit set) (dummy n q s t w set)) wff
			#"E. n E. w E. q E. s E. t (((finiteNat n /\ foldVal c (lw_step Mi) n w) /\ (w = quote_pair q (quote_pair s t) /\ zEmpty t)) /\ x_exitStep Mi q s bit)")
		(theorem F lwC_endsCons ((Mi class) (bound c c2 bit set))
			#"iterEdge c c2 (lw_step Mi) -> lwC_ends Mi c2 bit -> lwC_ends Mi c bit"
			(let*
				((bd '(Lsyl anl anl)) (fin `(Lsyl anl (Lsyl anll ,bd))) (fold `(Lsyl anr (Lsyl anll ,bd))))
				`(Lcom12
					(!! eex n
						(!! eex w
							(!! eex q (!! eex s (!! eex t (exp (!! opsUse m (La1i successorExists) (Lsyl (!! iex m) (Lsyl (!! iex w) (Lsyl (!! iex q) (Lsyl (!! iex s) (Lsyl (!! iex t) (iand (iand (iand (sylc finiteStep ,fin anr) (Lmpd anr (Lmpd ,fold (Lmpd ,fin (Lsyl quote_foldCons (Lsyl anr anl)))))) (Lsyl anlr ,bd)) (Lsyl anr ,bd)))))))))))))))))
		(theorem F lwC_endsZero ((Mi class) (bound c q s t bit set))
			#"c = quote_pair q (quote_pair s t) -> zEmpty t -> x_exitStep Mi q s bit -> lwC_ends Mi c bit"
			(let* ((x '(Lsyl anl anr)) (ze '(Lsyl anr anr)))
				`(exp
					(exp
						(!! opsUse e (La1i emptySet)
							(Lsyl (!! iex e) (!! put w (exp (Lsyl (!! iex q) (Lsyl (!! iex s) (Lsyl (!! iex t) (iand (iand (iand (Lsyl finiteZero ,ze) (mpbird (Lsyl foldR anl) (Lsyl foldZero ,ze))) (iand (mpbird (Lsyl bEqSet1 anl) (Lsyl anll ,x)) (Lsyl anlr ,x))) (Lsyl anr ,x)))))))))))))
		# Congruences
		(theorem F lwC_decodeN ((M P I V L N Q class))
			#"N = Q -> x_decode M P I V L N -> x_decode M P I V L Q"
			'(orimd (anim2d @ anim2d @ anim2d Teqtr3) (anim2d @ anim2d @ anim2d Teqtr3)))
		(theorem F lwC_emitN ((M P R N Q S B Z D class) (e set))
			#"N = Q -> x_emitStep M P R N S B Z D e -> x_emitStep M P R Q S B Z D e"
			'(anim1d @ anim1d @ anim1d @ anim1d lwC_decodeN))
		(theorem F lwC_stateP ((M P Q R class)) #"P = Q -> x_state M P R -> x_state M Q R"
			(with-dummies (aux1) '(anim1d @ anim2d @ bi1d hWordCong)))
		(theorem F lwC_evR ((F B R S D class) (e set))
			#"R = S -> sys_writeEvent F B R D e -> sys_writeEvent F B S D e"
			'(!! eximd f @ !! eximd b @ !! eximd r @ !! eximd d @ anim1d @ anim1d @ anim2d @ Lcom12 Teqtr))
		(theorem F lwC_countR ((N R S class)) #"R = S -> sys_count N R -> sys_count N S"
			'(animd (animd (bi1d bNatCong) (bi1d word_ltCongL)) (orimd (bi1d Teqeq1) (bi1d word_ltCongL))))
		(theorem F lwC_countN ((N M R class)) #"N = M -> sys_count N R -> sys_count M R"
			'(anim2d @ orimd (bi1d Teqeq2) (bi1d ordLtCongR)))
		(define lwC_eA '(bi1d (Lsyl Teqeq1 Taddeq1)))
		(theorem F lwC_errnoR ((R S class)) #"R = S -> sys_errno R -> sys_errno S"
			`(animd (animd (bi1d bNatCong) (bi1d word_ltCongL))
				(orimd (orimd (orimd (orimd ,lwC_eA ,lwC_eA) ,lwC_eA) ,lwC_eA) ,lwC_eA)))
		(theorem F lwC_fitsN ((N M class)) #"N = M -> sys_fits N -> sys_fits M"
			'(animd (bi1d bNatCong) (bi1d word_ltCongL)))
		(theorem F lwC_respD ((B N R D E class)) #"D = E -> sys_response B N R D -> sys_response B N R E"
			'(anim2d @ orimd (anim2d Teqtr3) (anim2d Teqtr3)))
		(theorem F lwC_respSome ((B N R D class) (bound d set))
			#"sys_response B N R D -> E. d sys_response B N R d"
			'(Lmpd sys_deliverySet @ !! eximd d @ Lcom12 @ Lsyl lwC_respD Teqcom))
		(theorem F lwC_respEx ((B N R class) (bound d set))
			#"bytes_seq B N -> sys_fits N -> (sys_count N R \/ sys_errno R) -> E. d sys_response B N R d"
			'(exp @ exp @ Lmpd anr @ eord
				(exp @ Lsyl lwC_respSome @ Lmpd anr @ Lmpd anllr @ Lsyl sys_countI an3l)
				(exp @ Lsyl lwC_respSome @ Lmpd anr @ Lmpd anllr @ Lsyl sys_error an3l)))
		# A register other than the moved one keeps its value
		(theorem F lwC_keep ((R S J V A class))
			#"x_movEffect R S J V -> pNat A -> ~ A = J -> x_reg S A = x_reg R A"
			(let* ((jA '(Lsyl anr anr)) (eff '(Lsyl anll anl)) (ne '(Lsyl anr anl)))
				`(exp
					(exp
						(!! opsUseNat j anlr
							(mEqTrd (Lsyl x_atCong (opsSym ,jA)) (mEqTrd (Lmpd (mpbird (noteqd (Lsyl Teqeq1 ,jA)) ,ne) (Lsyl (!! eal j) (Lsyl anr ,eff))) (Lsyl x_atCong ,jA))))))))
		# Literals
		(theorem F lwC_n7 () #"pNat x_rdi"
			'(gd1 @ gd1 tu1))
		(theorem F lwC_n6 () #"pNat x_rsi"
			'(gd0 @ gd1 tu1))
		(theorem F lwC_n3 () #"pNat (Tb1 u1)"
			'(gd1 tu1))
		(theorem F lwC_lt06 () #"paLT x_rax x_rsi"
			'(gLt (gd1 tu2) @ Teqtr (Taddeq1 @ Teqcom Tb10) @ Teqtr (Taddb11 pZeroNat tu2) @ Tb0eq @ Tsuceq @
				Tadd01 tu2))
		(theorem F lwC_lt67 () #"paLT x_rsi x_rdi"
			'(gLt pZeroNat @ Tadd0 lwC_n7))
		(theorem F lwC_lt26 () #"paLT x_rdx x_rsi"
			'(gLt lwC_n3 @ Taddb11 tu1 tu1))
		(theorem F lwC_lt27 () #"paLT x_rdx x_rdi"
			'(gLt tu4 @ Teqtr (Taddb10 tu1 tu2) @ Tb1eq @ Teqtr (Taddb10 pZeroNat tu1) @ Tb1eq @ Tadd01 tu1))
		(theorem F lwC_neAxDi () #"~ x_rax = x_rdi"
			'(lit_lessNe pZeroNat fxZeroLtRdi))
		(theorem F lwC_neAxSi () #"~ x_rax = x_rsi"
			'(lit_lessNe pZeroNat lwC_lt06))
		(theorem F lwC_neAxDx () #"~ x_rax = x_rdx"
			'(lit_lessNe pZeroNat quote_lt0w2))
		(theorem F lwC_neDiSi () #"~ x_rdi = x_rsi"
			'(mt Teqcom @ lit_lessNe lwC_n6 lwC_lt67))
		(theorem F lwC_neDiDx () #"~ x_rdi = x_rdx"
			'(mt Teqcom @ lit_lessNe tu2 lwC_lt27))
		(theorem F lwC_neSiDx () #"~ x_rsi = x_rdx"
			'(mt Teqcom @ lit_lessNe tu2 lwC_lt26))
		(theorem F lwC_lt34 () #"paLT (Tb1 u1) u4"
			'(mpbi (ordLtCongR lw_s3) (ordLtSuccSelf lwC_n3)))
		(theorem F lwC_lt23 () #"paLT u2 (Tb1 u1)"
			'(mpbi (ordLtCongR lw_s2) (ordLtSuccSelf tu2)))
		(theorem F lwC_lt12 () #"paLT u1 u2"
			'(mpbi (ordLtCongR lw_s1) (ordLtSuccSelf tu1)))
		(theorem F lwC_lt01 () #"paLT mz u1"
			'(mpbi (ordLtCongR lw_s0) (ordLtSuccSelf pZeroNat)))
		(theorem F lwC_q4 () #"paLT u4 lw_five"
			'(mpbi (ordLtCongR lw_s4) (ordLtSuccSelf tu4)))
		(theorem F lwC_q3 () #"paLT (Tb1 u1) lw_five"
			'(ordTrans lwC_n3 lwC_lt34 lwC_q4))
		(theorem F lwC_q2 () #"paLT u2 lw_five"
			'(ordTrans tu2 lwC_lt23 lwC_q3))
		(theorem F lwC_q1 () #"paLT u1 lw_five"
			'(ordTrans tu1 lwC_lt12 lwC_q2))
		(theorem F lwC_q0 () #"paLT mz lw_five"
			'(ordTrans pZeroNat lwC_lt01 lwC_q1))
		(theorem F lwC_e1 () #"paLT u1 (Tb1 u1)"
			'(ordTrans tu1 lwC_lt12 lwC_lt23))
		(theorem F lwC_e0 () #"paLT mz (Tb1 u1)"
			'(ordTrans pZeroNat lwC_lt01 lwC_e1))
		(theorem F lwC_idxNext ((J Q Q2 class) (h #"ms Q = Q2") (nq #"pNat Q"))
			#"pNat J -> ms (lw_idx J Q) = lw_idx J Q2"
			'(Lsyl (Lcom12 Teqtr (Taddeq2 h)) (Lcom12 lw_idxSucc nq)))
		(theorem F lwC_ripCong ((T K L class)) #"K = L -> wr_rip T K = wr_rip T L"
			'(Lsyl Taddeq2 @ Lsyl Taddeq2 wrW_offCong))
		# Configurations
		(theorem F lwC_cfgSet ((p r t set)) #"quote_isSet (quote_pair p (quote_pair r t))"
			'(quote_pairIsSet quote_setIsSet (quote_pairIsSet quote_setIsSet quote_setIsSet)))
		(theorem F lwC_cfg ((p r t set) (bound c set)) #"E. c c = quote_pair p (quote_pair r t)"
			'lwC_cfgSet)
		(theorem F lwC_cfgInj ((p r t q s u set))
			#"quote_pair p (quote_pair r t) = quote_pair q (quote_pair s u) -> (p = q /\ r = s) /\ t = u"
			'(Lsyl
				(iand (iand anl (Lsyl (bi2i mSetEq) @ Lsyl anl @ Lsyl quote_pairInj anr))
					(Lsyl (bi2i mSetEq) @ Lsyl anr @ Lsyl quote_pairInj anr)) @ quote_pairInjC quote_setIsSet
				(quote_pairIsSet quote_setIsSet quote_setIsSet) quote_setIsSet
				(quote_pairIsSet quote_setIsSet quote_setIsSet)))
		(theorem F lwC_atM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd b @ aneq1d @ aneq2d wrW_atCongM))
		(theorem F lwC_stateR ((M P R S class)) #"R = S -> x_state M P R -> x_state M P S"
			'(anim2d @ !! alimd j @ imim2d @ bi1d @ Lsyl hWordCong lwC_atM))
		(define (lwC_pj i n) (if (= n 1) 'Lid (if (= i n) 'anr (list 'Lsyl (lwC_pj i (- n 1)) 'anl))))
		(define (lwC_up t k) (if (= k 0) t (list 'Lsyl (lwC_up t (- k 1)) 'anl)))
		# Some `mov` steps `(p, r)` to `(p2, r2)`
		(def F local lwC_mv ((Mi class) (p r p2 r2 set) (dummy i j l v set)) wff
			#"E. i E. j E. v E. l x_movStep Mi p r i j v l p2 r2")
		# Some returning write steps `(p, r)` to `(p2, r2)` with event `e`
		(def F local lwC_em ((Mi class) (p r p2 r2 e set) (dummy b d z set)) wff
			#"E. b E. z E. d x_emitStep Mi p r p2 r2 b z d e")
		(theorem F lwC_mvEdge ((Mi class) (bound n w p r t p2 r2 set))
			#"lwC_mv Mi p r p2 r2 -> n = quote_pair p (quote_pair r t) -> w = quote_pair p2 (quote_pair r2 t) -> iterEdge n w (lw_step Mi)"
			'(!! eex i @ !! eex j @ !! eex v @ !! eex l @ Lcom12 @ com23 lwC_movEdge))
		(theorem F lwC_emEdge ((Mi class) (bound n w p r t p2 r2 t2 e set))
			#"lwC_em Mi p r p2 r2 e -> n = quote_pair p (quote_pair r t) -> w = quote_pair p2 (quote_pair r2 t2) -> zOp e t2 t -> iterEdge n w (lw_step Mi)"
			'(!! eex b @ !! eex z @ !! eex d @ Lcom12 @ com23 lwC_emitEdge))
		(theorem F lwC_effS ((R S S2 J V class)) #"S = S2 -> x_movEffect R S J V -> x_movEffect R S2 J V"
			'(animd (bi1d @ Lsyl Teqeq1 lwC_atM) (!! alimd j @ imim2d @ bi1d @ Lsyl Teqeq1 lwC_atM)))
		# A `mov` at instruction `K`: its successor and effect
		(def F local lwC_movOut ((Mi T K J W class) (p r set) (dummy p2 r2 set)) wff
			#"E. p2 E. r2 ((p2 = wr_rip T (ms K) /\ (x_movEffect r r2 J W /\ x_state Mi p2 r2)) /\ lwC_mv Mi p r p2 r2)")
		(theorem F lwC_mov ((T V F N D K J class) (bound p r set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> x_moveDest (x_at T K) J -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> lwC_movOut (wr_image T V F N D) T K J (wr_imm T V F N K) p r"
			(let*
				((h (lambda (i k) (lwC_up (lwC_pj i 6) k)))
					(inj '(Lsyl lwC_cfgInj (sylc Teqtr3 (Lsyl anr anl) (Lsyl anll anr)))))
				`(exp
					(exp
						(exp
							(exp (exp (Lmpd (Lmpd ,(h 6 0) (Lmpd ,(h 5 0) (Lmpd ,(h 4 0) (Lmpd ,(h 3 0) (Lmpd ,(h 2 0) (Lsyl lw_movLive ,(h 1 0))))))) (!! opsElim i (!! opsElim j (!! opsElim v (!! opsElim l (!! opsElim q2 (!! opsElim s2 (exp (!! opsUse t0 (La1i emptySet) (!! opsUse n0 (La1i (! lwC_cfg p r t0 n0)) (!! opsUse w0 (La1i (! lwC_cfg q2 s2 t0 w0)) (Lmpd (Lmpd (Lmpd ,(lwC_up 'anr 3) (Lmpd anr (Lsyl lwC_movEdge (Lsyl anr anl)))) (Lmpd (Lsyl anr anl) (Lmpd ,(h 6 4) (Lmpd ,(h 5 4) (Lmpd ,(h 4 4) (Lmpd ,(h 3 4) (Lmpd ,(h 2 4) (Lsyl lw_movAt ,(h 1 4))))))))) (!! opsElim a2 (!! opsElim b2 (exp (Lsyl (!! iex q2) (Lsyl (!! iex s2) (iand (iand (mEqTrd (Lsyl anll ,inj) (Lsyl anlr anr)) (iand (Lmpd (Lsyl anrl anr) (Lsyl lwC_effS (opsSym (Lsyl anlr ,inj)))) (Lmpd (Lmpd (Lsyl anrr anr) (Lsyl lwC_stateP (opsSym (Lsyl anll ,inj)))) (Lsyl lwC_stateR (opsSym (Lsyl anlr ,inj)))))) (Lsyl (!! iex i) (Lsyl (!! iex j) (Lsyl (!! iex v) (Lsyl (!! iex l) ,(lwC_up 'anr 4))))))))))))))))))))))))))))))
		# The bank after a write step is live
		(theorem F lwC_sysState ((T V F N D K class) (bound p r p2 s2 b z d e set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> x_emitStep (wr_image T V F N D) p r p2 s2 b z d e -> x_state (wr_image T V F N D) p2 s2"
			(let*
				((h (lambda (i k) (lwC_up (lwC_pj i 7) k)))
					(inj '(Lsyl lwC_cfgInj (sylc Teqtr3 (Lsyl anr anl) (Lsyl anll (Lsyl anl anr))))))
				`(exp
					(exp
						(exp
							(exp (exp (exp (!! opsUse t0 (La1i emptySet) (!! opsUse tt0 (La1i (! orderedPairExists e t0 tt0)) (!! opsUse n0 (La1i (! lwC_cfg p r tt0 n0)) (!! opsUse w0 (La1i (! lwC_cfg p2 s2 t0 w0)) (Lmpd (Lmpd (Lmpd ,(lwC_up 'anr 2) (Lmpd ,(h 7 4) (Lmpd anr (Lsyl lwC_emitEdge (Lsyl anr anl))))) (Lmpd (Lsyl anr anl) (Lmpd ,(h 6 4) (Lmpd ,(h 5 4) (Lmpd ,(h 4 4) (Lmpd ,(h 3 4) (Lmpd ,(h 2 4) (Lsyl lw_sysAt ,(h 1 4))))))))) (!! opsElim a2 (!! opsElim b2 (!! opsElim c2 (!! opsElim x2 (!! opsElim y2 (!! opsElim z2 (!! opsElim e2 (exp (Lmpd (Lmpd (Lsyl anr anr) (Lsyl lwC_stateP (opsSym (Lsyl anll ,inj)))) (Lsyl lwC_stateR (opsSym (Lsyl anlr ,inj)))))))))))))))))))))))))
		# A returning write at instruction `K` with raw result `Zc`: successor and event
		(def F local lwC_sysOut ((Mi T K Zc class) (p r set) (dummy b d e p2 r2 set)) wff
			#"E. p2 E. r2 E. e (((p2 = wr_rip T (ms K) /\ x_state Mi p2 r2) /\ E. b E. d sys_writeEvent c1 b Zc d e) /\ lwC_em Mi p r p2 r2 e)")
		(theorem F lwC_sysFin ((bound e s2 set) (T V F N D K Zc class) (bound p r bq z d set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> (E. d E. e E. s2 x_emitStep (wr_image T V F N D) p r (pAdd p u2) s2 bq z d e) -> z = Zc -> lwC_sysOut (wr_image T V F N D) T K Zc p r"
			(with-dummies (aux1)
				(let*
					((h (lambda (i k) (lwC_up (lwC_pj i 6) k)))
						(rip
							`(mEqTrd (Lsyl Taddeq1 ,(h 5 3))
								(mEqTrd (Lsyl Taddeq2 (opsSym (Lsyl wr_insLenSys ,(h 4 3)))) (opsSym (Lsyl wr_ripNext ,(h 2 3))))))
						(emit `(Lmpd ,(lwC_up 'anr 2) (Lsyl lwC_emitN (opsSym (Lsyl anr anr)))))
						(zeq '(Lsyl anr anl)))
					`(exp
						(exp
							(exp
								(exp (exp (!! opsElim d (!! opsElim e (!! opsElim s2 (exp (exp (!! opsUseNat p2 (Lsyl (Lcom12 pAddNat tu2) (Lsyl anl (Lsyl anlr ,(h 6 2)))) (Lsyl (!! iex p2) (Lsyl (!! iex s2) (Lsyl (!! iex e) (iand (iand (iand (mEqTrd (Lsyl anr anr) ,rip) (Lmpd ,emit (Lmpd ,(h 6 3) (Lmpd ,(h 5 3) (Lmpd ,(h 4 3) (Lmpd ,(h 3 3) (Lmpd ,(h 2 3) (Lsyl lwC_sysState ,(h 1 3))))))))) (Lsyl (!! iex bq) (Lsyl (!! iex d) (Lmpd (Lsyl anr ,emit) (Lsyl lwC_evR ,zeq))))) (Lsyl (!! iex bq) (Lsyl (!! iex z) (Lsyl (!! iex d) ,emit)))))))))))))))))))))
		(theorem F lwC_sysAll ((Mi P R N B Rg class) (bound z d e s2 set))
			#"A. z A. d (sys_response B Rg z d -> E. e E. s2 x_emitStep Mi P R N s2 B z d e) -> E. d sys_response B Rg z d -> E. d E. e E. s2 x_emitStep Mi P R N s2 B z d e"
			'(Lsyl exim (!! eal z)))
		(theorem F lwC_sys ((T V F N D K B Zc class) (bound p r set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> x_request (wr_image T V F N D) r B -> sys_fits (x_reg r x_rdx) -> (sys_count (x_reg r x_rdx) Zc \/ sys_errno Zc) -> lwC_sysOut (wr_image T V F N D) T K Zc p r"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(let*
					((h (lambda (i k) (lwC_up (lwC_pj i 9) k))) (zeq '(Lsyl anr (Lsyl anr anl)))
						(hz
							`(Lmpd ,(h 9 2)
								(orimd (Lsyl lwC_countR (opsSym ,zeq)) (Lsyl lwC_errnoR (opsSym ,zeq)))))
						(reqb '(Lsyl anrl (Lsyl anl anr))) (fitsw '(Lsyl anrr (Lsyl anl anr)))
						(all '(Lsyl anr anr)) (span `(Lsyl anr ,reqb))
						(bseq `(mpbid (Lsyl xSqCong (Lsyl anlr ,span)) (Lsyl anll ,span))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (exp (exp (!! opsUseNat z (Lsyl (eor anll anll) ,(h 9 0)) (Lmpd (Lmpd ,(h 8 1) (Lmpd ,(h 7 1) (Lmpd ,(h 6 1) (Lmpd ,(h 5 1) (Lmpd ,(h 4 1) (Lmpd ,(h 3 1) (Lmpd ,(h 2 1) (Lsyl lw_sysLive ,(h 1 1))))))))) (!! opsElim bq (exp (Lmpd ,zeq (Lmpd (Lmpd (Lmpd ,hz (Lmpd ,fitsw (Lsyl lwC_respEx ,bseq))) (Lsyl lwC_sysAll ,all)) (Lmpd ,(h 6 2) (Lmpd ,(h 5 2) (Lmpd ,(h 4 2) (Lmpd ,(h 3 2) (Lmpd ,(h 2 2) (Lsyl lwC_sysFin ,(h 1 2))))))))))))))))))))))))
		# Segment of a write: four `mov`s and the write
		(def F local lwC_wpath ((Mi class) (p r p5 r5 e set) (dummy p1 p2 p3 p4 r1 r2 r3 r4 set)) wff
			#"E. p1 E. r1 E. p2 E. r2 E. p3 E. r3 E. p4 E. r4 (((lwC_mv Mi p r p1 r1 /\ lwC_mv Mi p1 r1 p2 r2) /\ (lwC_mv Mi p2 r2 p3 r3 /\ lwC_mv Mi p3 r3 p4 r4)) /\ lwC_em Mi p4 r4 p5 r5 e)")
		# Segment of the exit: two `mov`s
		(def F local lwC_epath ((Mi class) (p r q s set) (dummy p1 r1 set)) wff
			#"E. p1 E. r1 (lwC_mv Mi p r p1 r1 /\ lwC_mv Mi p1 r1 q s)")
		(theorem F lwC_wpathEnds ((Mi class) (bound p r p5 r5 e t tt c w bit set))
			#"lwC_wpath Mi p r p5 r5 e -> zOp e t tt -> c = quote_pair p (quote_pair r tt) -> w = quote_pair p5 (quote_pair r5 t) -> lwC_ends Mi w bit -> lwC_ends Mi c bit"
			(let*
				((g (lambda (i) (lwC_up (lwC_pj i 5) 4))) (bd `(Lsyl anl ,(g 1)))
					(e4 `(Lmpd ,(g 2) (Lmpd ,(g 4) (Lmpd anr (Lsyl lwC_emEdge (Lsyl anr ,(g 1)))))))
					(s4 `(Lmpd ,(g 5) (Lsyl lwC_endsCons ,e4)))
					(s3
						`(Lmpd ,s4
							(Lsyl lwC_endsCons (Lmpd anr (Lmpd ,(lwC_up 'anr 1) (Lsyl lwC_mvEdge (Lsyl anrr ,bd)))))))
					(s2
						`(Lmpd ,s3
							(Lsyl lwC_endsCons (Lmpd ,(lwC_up 'anr 1) (Lmpd ,(lwC_up 'anr 2) (Lsyl lwC_mvEdge (Lsyl anrl ,bd)))))))
					(s1
						`(Lmpd ,s2
							(Lsyl lwC_endsCons (Lmpd ,(lwC_up 'anr 2) (Lmpd ,(lwC_up 'anr 3) (Lsyl lwC_mvEdge (Lsyl anlr ,bd))))))))
				`(!! eex p1
					(!! eex r1
						(!! eex p2
							(!! eex r2 (!! eex p3 (!! eex r3 (!! eex p4 (!! eex r4 (exp (exp (exp (exp (!! opsUse c1 (La1i (! lwC_cfg p1 r1 tt c1)) (!! opsUse c2 (La1i (! lwC_cfg p2 r2 tt c2)) (!! opsUse c3 (La1i (! lwC_cfg p3 r3 tt c3)) (!! opsUse c4 (La1i (! lwC_cfg p4 r4 tt c4)) (Lmpd ,s1 (Lsyl lwC_endsCons (Lmpd ,(lwC_up 'anr 3) (Lmpd ,(g 3) (Lsyl lwC_mvEdge (Lsyl anll ,bd))))))))))))))))))))))))
		(theorem F lwC_epathEnds ((Mi class) (bound p r q s t c bit set))
			#"lwC_epath Mi p r q s -> zEmpty t -> c = quote_pair p (quote_pair r t) -> x_exitStep Mi q s bit -> lwC_ends Mi c bit"
			(let*
				((g (lambda (i) (lwC_up (lwC_pj i 4) 2)))
					(s2 `(Lmpd ,(g 4) (Lmpd ,(g 2) (Lsyl lwC_endsZero anr))))
					(s1
						`(Lmpd ,s2
							(Lsyl lwC_endsCons (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl lwC_mvEdge (Lsyl anr ,(g 1)))))))))
				`(!! eex p1
					(!! eex r1
						(exp
							(exp (exp (!! opsUse c1 (La1i (! lwC_cfg p1 r1 t c1)) (!! opsUse c2 (La1i (! lwC_cfg q s t c2)) (Lmpd ,s1 (Lsyl lwC_endsCons (Lmpd (Lsyl anr anl) (Lmpd ,(g 3) (Lsyl lwC_mvEdge (Lsyl anl ,(g 1))))))))))))))))
		# Lowered instructions
		(theorem F lwC_bit01 ((G X class) (b set)) #"quote_val G X quote_tyBit b -> b = mz \/ b = u1"
			(with-dummies (aux1) '(Lsyl (eor anr @ Lsyl (mpi quote_bitNe absurdr) anl) @ Lsyl anr anl)))
		(theorem F lwC_tag
			((G L X J Q T V F class) (nq #"pNat Q") (nt #"pNat T") (nv #"quote_isSet V") (nf #"quote_isSet F"))
			#"lw_ins G L X J Q T V F -> x_at (lw_T G L X) (lw_idx J Q) = T"
			'(Lsyl anll @ Lmpd (La1i nf) @ Lmpd (La1i nv) @ Lmpd (La1i @ quote_natIsSet nt) @ Lmpd (La1i nq)
				lw_tableAt))
		(theorem F lwC_flat ((G L X J Q T V class) (nq #"pNat Q") (nt #"pNat T") (nv #"pNat V"))
			#"lw_ins G L X J Q T V mz -> lw_imm G L X (lw_idx J Q) = V"
			'(Lmpd (La1i nv) @ Lmpd (La1i @ quote_natIsSet nt) @ Lmpd (La1i nq) lw_immFlat))
		(theorem F lwC_nRax () #"pNat x_movRax"
			'(gd0 @ gd0 @ gd0 @ gd1 @ gd1 @ gd1 tu2))
		(theorem F lwC_nRdi () #"pNat x_movRdi"
			'(gd1 @ gd1 @ gd1 @ gd1 @ gd1 @ gd1 tu2))
		(theorem F lwC_nRsi () #"pNat x_movRsi"
			'(gd0 @ gd1 @ gd1 @ gd1 @ gd1 @ gd1 tu2))
		(theorem F lwC_nRdx () #"pNat x_movRdx"
			'(gd0 @ gd1 @ gd0 @ gd1 @ gd1 @ gd1 tu2))
		(theorem F lwC_nSys () #"pNat x_syscall"
			'(gd1 tu2))
		(theorem F lwC_nExit () #"pNat x_exitNr"
			'(gd0 @ gd0 @ gd1 @ gd1 @ gd1 tu1))
		(theorem F lwC_zSet () #"quote_isSet mz"
			'(quote_natIsSet pZeroNat))
		(theorem F lwC_oSet () #"quote_isSet u1"
			'(quote_natIsSet tu1))
		# The exit segment: two `mov`s reach the exit with the block's bit
		(def F local lwC_esegOut ((D G L X class) (p r set) (dummy bit q s set)) wff
			#"E. q E. s E. bit (lwC_epath (lw_image D G L X) p r q s /\ x_exitStep (lw_image D G L X) q s bit)")
		(theorem F lwC_eseg ((M D G L X class) (bound j p r set))
			#"lw_ok M D G L X -> finiteNat j -> j = lw_len L -> p = lw_rip G L X (lw_idx j mz) -> x_state (lw_image D G L X) p r -> lwC_esegOut D G L X p r"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let*
					((h (lambda (i k) (lwC_up (lwC_pj i 5) k))) (ok `(Lsyl lw_wrOk ,(h 1 0)))
						(nj `(Lsyl indNatCv ,(h 2 0)))
						(bnd (lambda (nq lq) `(Lsyl lw_segBound (orrd (iand ,(h 3 0) (La1i (iani ,nq ,lq)))))))
						(ins0
							`(orrd
								(iand ,(h 3 0) (La1i (orl (orl (iani (iani mEqId mEqId) (iani mEqId mEqId))))))))
						(ins1
							`(orrd
								(iand ,(h 3 0) (La1i (orl (orr (iani (iani mEqId mEqId) (iani mEqId mEqId))))))))
						(ins2
							`(orrd (iand ,(h 3 0) (La1i (orr (iani (iani mEqId mEqId) (iani mEqId mEqId)))))))
						(tag0 `(Lsyl (lwC_tag pZeroNat lwC_nRax (quote_natIsSet lwC_nExit) lwC_zSet) ,ins0))
						(imm0 `(Lsyl (lwC_flat pZeroNat lwC_nRax lwC_nExit) ,ins0))
						(tag2 `(Lsyl (lwC_tag tu2 lwC_nSys lwC_zSet lwC_zSet) ,ins2)) (qv '(Lsyl anl anr))
						(lbeq '(Lsyl anr anr))
						(nbit `(mpbird (Lsyl bNatCong ,lbeq) (Lsyl anl (Lsyl anl ,qv))))
						(tag1
							`(Lsyl anll
								(Lmpd (La1i lwC_zSet) (Lmpd (Lsyl quote_natIsSet ,nbit) (Lmpd (La1i (quote_natIsSet lwC_nRdi)) (Lmpd (La1i tu1) (Lsyl lw_tableAt ,(lwC_up ins1 1))))))))
						(imm1
							`(Lmpd ,nbit
								(Lmpd (La1i (quote_natIsSet lwC_nRdi)) (Lmpd (La1i tu1) (Lsyl lw_immFlat ,(lwC_up ins1 1))))))
						(eff (lambda (k) (lwC_up '(Lsyl anrl (Lsyl anl anr)) k)))
						(nxt
							(lambda (s nq k)
								`(mEqTrd (Lsyl anll anr) (Lsyl lwC_ripCong (Lsyl (lwC_idxNext ,s ,nq) ,(lwC_up nj k))))))
						(rax
							`(mEqTrd (Lmpd (La1i lwC_neAxDi) (Lmpd (La1i pZeroNat) (Lsyl lwC_keep ,(eff 0))))
								(mEqTrd (Lsyl anl ,(eff 1)) ,(lwC_up imm0 3))))
						(rdi `(mEqTrd (Lsyl anl ,(eff 0)) (mEqTrd ,(lwC_up imm1 2) ,(lwC_up lbeq 2)))))
					`(exp
						(exp
							(exp
								(exp (!! opsUse bt (Lsyl lw_bitVal (Lsyl anl ,(h 1 0))) (Lmpd (Lmpd ,(h 5 1) (Lmpd ,(h 4 1) (Lmpd ,(lwC_up `(orld (orld (iand ,tag0 (La1i mEqId)))) 1) (Lmpd ,(lwC_up `(Lsyl anr ,(bnd 'pZeroNat 'lwC_e0)) 1) (Lmpd ,(lwC_up `(Lsyl anl ,(bnd 'pZeroNat 'lwC_e0)) 1) (Lsyl lwC_mov ,(lwC_up ok 1))))))) (!! opsElim p1 (!! opsElim r1 (exp (Lmpd (Lmpd (Lsyl anrr (Lsyl anl anr)) (Lmpd ,(nxt 'lw_s0 'pZeroNat 2) (Lmpd ,(lwC_up `(orld (orrd (iand ,tag1 (La1i mEqId)))) 1) (Lmpd ,(lwC_up `(Lsyl anr ,(bnd 'tu1 'lwC_e1)) 2) (Lmpd ,(lwC_up `(Lsyl anl ,(bnd 'tu1 'lwC_e1)) 2) (Lsyl lwC_mov ,(lwC_up ok 2))))))) (!! opsElim p2 (!! opsElim r2 (exp (Lsyl (!! iex p2) (Lsyl (!! iex r2) (Lsyl (!! iex bt) (iand (Lsyl (!! iex p1) (Lsyl (!! iex r1) (iand (Lsyl anr (Lsyl anr anl)) (Lsyl anr anr)))) (Lmpd (Lsyl lwC_bit01 ,(lwC_up qv 2)) (Lmpd ,rdi (Lmpd ,rax (Lmpd ,(nxt 'lw_s1 'tu1 3) (Lmpd ,(lwC_up tag2 3) (Lmpd ,(lwC_up `(Lsyl anr ,(bnd 'tu2 'lwC_lt23)) 3) (Lmpd ,(lwC_up `(Lsyl anl ,(bnd 'tu2 'lwC_lt23)) 3) (Lsyl lw_exitAt ,(lwC_up ok 3)))))))))))))))))))))))))))))
		# A write segment: four `mov`s and the write answered by `x_at Z j`, ending at segment `j1`
		(def F local lwC_wsegOut ((D G L X Z class) (j j1 p r set) (dummy b d e p5 r5 set)) wff
			#"E. p5 E. r5 E. e (((p5 = lw_rip G L X (lw_idx j1 mz) /\ x_state (lw_image D G L X) p5 r5) /\ E. b E. d sys_writeEvent c1 b (x_at Z j) d e) /\ lwC_wpath (lw_image D G L X) p r p5 r5 e)")
		(theorem F lwC_wseg ((M D G L X Z class) (bound j j1 p r set))
			#"lw_ok M D G L X -> lw_hostOk G L Z -> finiteNat j -> paLT j (lw_len L) -> p = lw_rip G L X (lw_idx j mz) -> x_state (lw_image D G L X) p r -> j1 = ms j -> lwC_wsegOut D G L X Z j j1 p r"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
				(let*
					((h (lambda (i k) (lwC_up (lwC_pj i 7) k))) (ok `(Lsyl lw_wrOk ,(h 1 0)))
						(acc `(Lsyl anl ,(h 1 0))) (nj `(Lsyl indNatCv ,(h 3 0))) (pre `(iand ,nj ,(h 4 0)))
						(ins (lambda (tr) `(orld (iand ,pre (La1i ,tr)))))
						(aa '(iani (iani mEqId mEqId) (iani mEqId mEqId))) (ins0 (ins `(orl (orl (orl ,aa)))))
						(ins1 (ins `(orl (orl (orr ,aa))))) (ins2 (ins `(orl (orr (orl ,aa)))))
						(ins3 (ins `(orl (orr (orr ,aa))))) (ins4 (ins `(orr ,aa)))
						(bnd (lambda (nq lq) `(Lsyl lw_segBound (orld (iand ,pre (La1i (iani ,nq ,lq)))))))
						(qva '(Lsyl anrl (Lsyl anl anr))) (qvn '(Lsyl anrr (Lsyl anl anr)))
						(span '(Lsyl anll (Lsyl anr anr))) (offeq '(Lsyl anlr (Lsyl anr anr)))
						(cnteq '(Lsyl anr (Lsyl anr anr))) (natA `(Lsyl anl (Lsyl anl ,qva)))
						(natN `(Lsyl anl (Lsyl anl ,qvn))) (noff `(mpbird (Lsyl bNatCong ,offeq) ,natA))
						(ncnt `(mpbird (Lsyl bNatCong ,cnteq) ,natN)) (xl '(Lsyl x_seqLength (Lsyl anll anr)))
						(bound
							`(Lmpd (Lsyl anr anr)
								(orimd (bi2d (Lsyl Teqeq2 ,xl)) (bi2d (Lsyl ordLtCongR ,xl)))))
						(tag0 `(Lsyl (lwC_tag pZeroNat lwC_nRax lwC_oSet lwC_zSet) ,ins0))
						(tag1 `(Lsyl (lwC_tag tu1 lwC_nRdi lwC_oSet lwC_zSet) ,ins1))
						(tag4 `(Lsyl (lwC_tag tu4 lwC_nSys lwC_zSet lwC_zSet) ,ins4))
						(tag2
							`(Lsyl anll
								(Lmpd (La1i lwC_oSet) (Lmpd (Lsyl quote_natIsSet ,noff) (Lmpd (La1i (quote_natIsSet lwC_nRsi)) (Lmpd (La1i tu2) (Lsyl lw_tableAt ,(lwC_up ins2 2))))))))
						(tag3
							`(Lsyl anll
								(Lmpd (La1i lwC_zSet) (Lmpd (Lsyl quote_natIsSet ,ncnt) (Lmpd (La1i (quote_natIsSet lwC_nRdx)) (Lmpd (La1i lwC_n3) (Lsyl lw_tableAt ,(lwC_up ins3 2))))))))
						(imm0 `(Lsyl (lwC_flat pZeroNat lwC_nRax tu1) ,ins0))
						(imm1 `(Lsyl (lwC_flat tu1 lwC_nRdi tu1) ,ins1))
						(imm2
							`(Lmpd ,noff
								(Lmpd (La1i (quote_natIsSet lwC_nRsi)) (Lmpd (La1i tu2) (Lsyl lw_immReloc ,(lwC_up ins2 2))))))
						(imm3
							`(Lmpd ,ncnt
								(Lmpd (La1i (quote_natIsSet lwC_nRdx)) (Lmpd (La1i lwC_n3) (Lsyl lw_immFlat ,(lwC_up ins3 2))))))
						(st '(Lsyl anrr (Lsyl anl anr)))
						(nxt
							(lambda (s nq k)
								`(mEqTrd (Lsyl anll anr) (Lsyl lwC_ripCong (Lsyl (lwC_idxNext ,s ,nq) ,(lwC_up nj k))))))
						(movc
							(lambda (k dest nq lq stq peq)
								`(Lmpd ,stq (Lmpd ,peq (Lmpd ,dest (Lmpd ,(lwC_up `(Lsyl anr ,(bnd nq lq)) k) (Lmpd ,(lwC_up `(Lsyl anl ,(bnd nq lq)) k) (Lsyl lwC_mov ,(lwC_up ok k)))))))))
						(eff (lambda (k) (lwC_up '(Lsyl anrl (Lsyl anl anr)) k)))
						(keep (lambda (e n ne) `(Lmpd (La1i ,ne) (Lmpd (La1i ,n) (Lsyl lwC_keep ,e)))))
						(rax
							`(mEqTrd ,(keep (eff 0) 'pZeroNat 'lwC_neAxDx)
								(mEqTrd ,(keep (eff 1) 'pZeroNat 'lwC_neAxSi) (mEqTrd ,(keep (eff 2) 'pZeroNat 'lwC_neAxDi) (mEqTrd (Lsyl anl ,(eff 3)) ,(lwC_up imm0 7))))))
						(rdi
							`(mEqTrd ,(keep (eff 0) 'lwC_n7 'lwC_neDiDx)
								(mEqTrd ,(keep (eff 1) 'lwC_n7 'lwC_neDiSi) (mEqTrd (Lsyl anl ,(eff 2)) ,(lwC_up imm1 7)))))
						(rsi
							`(mEqTrd ,(keep (eff 0) 'lwC_n6 'lwC_neSiDx)
								(mEqTrd (Lsyl anl ,(eff 1)) (mEqTrd ,(lwC_up imm2 5) (Lsyl Taddeq1 ,(lwC_up offeq 5))))))
						(cntr `(mEqTrd (Lsyl anl ,(eff 0)) ,(lwC_up imm3 5)))
						(rdx `(mEqTrd ,cntr ,(lwC_up cnteq 5)))
						(req
							`(Lmpd ,rdx
								(Lmpd ,rsi (Lmpd (iand ,rax ,rdi) (Lmpd ,(lwC_up bound 4) (Lmpd ,(lwC_up natN 5) (Lmpd ,(lwC_up natA 5) (Lsyl lw_requestOk ,(lwC_up ok 7)))))))))
						(fits `(Lmpd (Lsyl anr ,(lwC_up span 5)) (Lsyl lwC_fitsN (opsSym ,rdx))))
						(host
							`(Lmpd (Lmpd ,(lwC_up `(iand ,(h 3 0) ,(h 4 0)) 7) (Lsyl (!! eal j) ,(h 2 7)))
								(orimd (Lsyl lwC_countN (opsSym ,cntr)) idd))) (x8 '(Lsyl anl anr)))
					`(exp
						(exp
							(exp
								(exp (exp (exp (!! opsUse l (Lmpd (orrd ,(h 4 0)) (Lmpd ,(h 3 0) (Lsyl lw_restExists ,acc))) (Lmpd (Lmpd anr (Lmpd ,(h 4 1) (Lmpd ,(h 3 1) (Lsyl lw_stmtAt ,(lwC_up acc 1))))) (!! opsElim w0 (!! opsElim r0 (!! opsElim x0 (!! opsElim y0 (!! opsElim a (!! opsElim n (exp (!! opsUse k0 (Lsyl anl ,span) (Lmpd ,(movc 3 (lwC_up `(orld (orld (iand ,tag0 (La1i mEqId)))) 3) 'pZeroNat 'lwC_q0 (h 6 3) (h 5 3)) (!! opsElim p1 (!! opsElim r1 (exp (Lmpd ,(movc 4 (lwC_up `(orld (orrd (iand ,tag1 (La1i mEqId)))) 4) 'tu1 'lwC_q1 st (nxt 'lw_s0 'pZeroNat 4)) (!! opsElim p2 (!! opsElim r2 (exp (Lmpd ,(movc 5 (lwC_up `(orrd (orld (iand ,tag2 (La1i mEqId)))) 3) 'tu2 'lwC_q2 st (nxt 'lw_s1 'tu1 5)) (!! opsElim p3 (!! opsElim r3 (exp (Lmpd ,(movc 6 (lwC_up `(orrd (orrd (iand ,tag3 (La1i mEqId)))) 4) 'lwC_n3 'lwC_q3 st (nxt 'lw_s2 'tu2 6)) (!! opsElim p4 (!! opsElim r4 (exp (Lmpd (Lmpd ,host (Lmpd ,fits (Lmpd ,req (Lmpd ,st (Lmpd ,(nxt 'lw_s3 'lwC_n3 7) (Lmpd ,(lwC_up tag4 7) (Lmpd ,(lwC_up `(Lsyl anr ,(bnd 'tu4 'lwC_q4)) 7) (Lmpd ,(lwC_up `(Lsyl anl ,(bnd 'tu4 'lwC_q4)) 7) (Lsyl lwC_sys ,(lwC_up ok 7)))))))))) (!! opsElim p5 (!! opsElim r5 (!! opsElim e (exp (Lsyl (!! iex p5) (Lsyl (!! iex r5) (Lsyl (!! iex e) (iand (iand (iand (mEqTrd (Lsyl anll ,x8) (Lsyl lwC_ripCong (mEqTrd (Lsyl lw_idxWrap ,(lwC_up nj 8)) (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym ,(h 7 8))))))) (Lsyl anlr ,x8)) (Lsyl anr ,x8)) (Lsyl (!! iex p1) (Lsyl (!! iex r1) (Lsyl (!! iex p2) (Lsyl (!! iex r2) (Lsyl (!! iex p3) (Lsyl (!! iex r3) (Lsyl (!! iex p4) (Lsyl (!! iex r4) (iand (iand (iand (Lsyl anr ,(lwC_up 'anr 4)) (Lsyl anr ,(lwC_up 'anr 3))) (iand (Lsyl anr ,(lwC_up 'anr 2)) (Lsyl anr ,(lwC_up 'anr 1)))) (Lsyl anr anr))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# Answers
		(theorem F lwC_tlAt ((n v set) (bound w set)) #"iterEdge n v lw_tl <-> E. w zOp w v n"
			'(!! relationAt a b @ exp @ !! exeqd w @ bitrd (Lsyl opCongP anl) (Lsyl opCongB anr)))
		(theorem F lwC_restI ((t j l set)) #"foldVal t lw_tl j l -> lw_rest t j l"
			'(!! put z @ exp @ iand (Lsyl (bi2i mSetEq) anl) (mpbird (Lsyl quote_foldBaseEq anl) anr)))
		(theorem F lwC_evEx ((F R S class) (e set) (bound b d set))
			#"R = S -> E. b E. d sys_writeEvent F b R d e -> E. b E. d sys_writeEvent F b S d e"
			'(!! eximd b @ !! eximd d lwC_evR))
		(theorem F lwC_evEe ((F R class) (e e2 set) (bound b d set))
			#"e =s e2 -> E. b E. d sys_writeEvent F b R d e -> E. b E. d sys_writeEvent F b R d e2"
			'(!! eximd b @ !! eximd d @ !! eximd f @ !! eximd b1 @ !! eximd r @ !! eximd d1 @ anim2d @ !!
				eximd t @ anim2d @ bi1d opCongP))
		(theorem F lwC_ansEv ((Z A B class) (l set) (bound e t b d set))
			#"A = B -> E. e E. t (zOp e t l /\ E. b E. d sys_writeEvent c1 b (x_at Z A) d e) -> E. e E. t (zOp e t l /\ E. b E. d sys_writeEvent c1 b (x_at Z B) d e)"
			'(!! eximd e @ !! eximd t @ anim2d @ Lsyl lwC_evEx x_atCong))
		# Event `i` of `t`, below `m`, carries the raw result `x_at Z (j + i)`
		(def F local lwC_ans ((Z class) (j m t set) (dummy b d e i l t2 set)) wff
			#"A. i A. l (word_below m i -> lw_rest t i l -> E. e E. t2 (zOp e t2 l /\ E. b E. d sys_writeEvent c1 b (x_at Z (pAdd j i)) d e))")
		(theorem F lwC_ansNil ((Z class) (bound j m t set)) #"zEmpty m -> lwC_ans Z j m t"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(!! iald i @ !! iald l @ Lsyl absurd @ mtbird (Lsyl lit_belowLen mZeroBridge)
					(La1i bytes_noZeroIndex))))
		(theorem F lwC_ansCons ((Z class) (bound j j1 a b e t2 tt b0 d0 set))
			#"(E. b0 E. d0 sys_writeEvent c1 b0 (x_at Z j) d0 e) -> zOp e t2 tt -> lwC_ans Z j1 a t2 -> j1 = ms j -> zSucc a b -> finiteNat a -> finiteNat j -> lwC_ans Z j b tt"
			(let*
				((h (lambda (i k) (lwC_up (lwC_pj i 7) k)))
					(zt `(Lsyl (bi1i mSetEq) (Lsyl anl ,(lwC_up 'anr 3))))
					(na2
						`(Lsyl indNatCv
							(sylc quote_finPred (Lsyl anl ,(lwC_up 'anr 5)) ,(lwC_up '(Lsyl anlr anr) 2))))
					(ii `(Lsyl mSuccBridge ,(lwC_up '(Lsyl anlr anr) 2))) (nj `(Lsyl indNatCv ,(h 7 6)))
					(inj `(sylc opInject (mpbid (Lsyl opCongP ,zt) anr) ,(h 2 6)))
					(lt
						`(mpbid (sylc ordSucc ,na2 (Lsyl indNatCv ,(h 6 6)))
							(mpbid (Lsyl ordLtCongR (Lsyl mSuccBridge ,(h 5 6))) (mpbid (Lsyl word_ltCongL ,ii) (Lsyl anr ,(lwC_up 'anr 5))))))
					(add
						`(mEqTrd (Lsyl Taddeq1 ,(h 4 6))
							(mEqTrd (DaddS1 ,nj ,na2) (mEqTrd (opsSym (DaddS2 ,nj ,na2)) (Lsyl Taddeq2 (opsSym ,ii)))))))
				`(exp
					(exp
						(exp
							(exp (exp (exp (!! iald i (!! iald l (exp (exp (!! opsUse z0 anr (Lmpd (Lsyl (bi1i foldUnfold) (Lsyl anr anr)) (eord (exp (!! put e9 (exp (!! put t9 (exp (iand (mpbird (Lsyl opCongA (Lsyl anl anr)) (mpbird (Lsyl opCongB anl) (Lsyl (mpbid (Lsyl opCongP (Lsyl eqcom (sylc eqtr (Lsyl anr anr) (Lsyl (bi1i mSetEq) (Lsyl anl (Lsyl anr anl)))))) ,(h 2 4)) (Lsyl anr anr)))) (Lmpd (Lsyl (Lmpd ,(h 1 4) (Lsyl lwC_evEx (Lsyl x_atCong (mEqTrd (opsSym (Lsyl pAdd0 (Lsyl indNatCv ,(h 7 4)))) (Lsyl Taddeq2 (opsSym (Lsyl mZeroBridge (Lsyl anl anr)))))))) (Lsyl anr anr)) (Lsyl lwC_evEe (Lsyl eqcom (Lsyl anl anr)))))))))) (!! opsElim a2 (!! opsElim b2 (exp (!! opsUse w1 (Lmpd (Lsyl anr (Lsyl anr anl)) (sylc quote_foldUncons (sylc quote_finPred (Lsyl anl ,(lwC_up 'anr 3)) (Lsyl anlr anr)) (Lsyl anlr anr))) (!! opsUse hd (Lsyl (bi1i lwC_tlAt) (Lsyl anl anr)) (Lmpd (Lmpd (Lsyl lwC_restI (mpbid (Lsyl quote_foldBaseEq (Lsyl anr ,inj)) (Lsyl anr (Lsyl anr anl)))) (Lmpd (iand (sylc quote_finPred (Lsyl anl ,(lwC_up 'anr 5)) ,(lwC_up '(Lsyl anlr anr) 2)) ,lt) (Lsyl (!! eal l) (Lsyl (!! eal a2) ,(h 3 6))))) (Lsyl lwC_ansEv ,add))))))))))))))))))))))
		# Induction on the remaining segments
		# From `(p, r)` at segment `j` with `m` segments left, a run to the exit whose events answer `x_at Z (j + i)`
		(def F local lwC_from ((D G L X Z class) (j m p r set) (dummy bit c t set)) wff
			#"E. t E. bit E. c ((c = quote_pair p (quote_pair r t) /\ lwC_ends (lw_image D G L X) c bit) /\ lwC_ans Z j m t)")
		(def F local lwC_P ((M D G L X Z class) (dummy j m p r set)) class
			#"{m | finiteNat m -> lw_ok M D G L X -> lw_hostOk G L Z -> A. j A. p A. r ((finiteNat j /\ pAdd j m = lw_len L) -> p = lw_rip G L X (lw_idx j mz) -> x_state (lw_image D G L X) p r -> lwC_from D G L X Z j m p r)}")
		(theorem F lwC_ansM ((Z class) (j m m2 t set)) #"m =s m2 -> (lwC_ans Z j m t <-> lwC_ans Z j m2 t)"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! aleqd i @ !! aleqd l @ imeq1d @ Lsyl lit_belowLen @ bi2i mSetEq)))
		(theorem F lwC_fromM ((D G L X Z class) (j m m2 p r set))
			#"m =s m2 -> (lwC_from D G L X Z j m p r <-> lwC_from D G L X Z j m2 p r)"
			'(!! exeqd t @ !! exeqd bit @ !! exeqd c @ aneq2d lwC_ansM))
		(theorem F lwC_PAt ((M D G L X Z class) (m set) (bound j p r set))
			#"m ec. lwC_P M D G L X Z <-> (finiteNat m -> lw_ok M D G L X -> lw_hostOk G L Z -> A. j A. p A. r ((finiteNat j /\ pAdd j m = lw_len L) -> p = lw_rip G L X (lw_idx j mz) -> x_state (lw_image D G L X) p r -> lwC_from D G L X Z j m p r))"
			'(!! foldBeta x @ imeqd bFin @ imeq2d @ imeq2d @ !! aleqd j @ !! aleqd p @ !! aleqd r @ imeqd
				(aneq2d @ Lsyl Teqeq1 @ Lsyl Taddeq2 @ bi2i mSetEq) @ imeq2d @ imeq2d lwC_fromM))
		(theorem F lwC_Pbase ((M D G L X Z class) (bound m set)) #"zEmpty m -> m ec. lwC_P M D G L X Z"
			(let*
				((g (lambda (i k) (lwC_up (lwC_pj i 4) k))) (jfin `(Lsyl anl ,(lwC_up 'anr 2)))
					(add `(Lsyl anr ,(lwC_up 'anr 2)))
					(jk
						`(mEqTrd (opsSym (Lsyl pAdd0 (Lsyl indNatCv ,jfin)))
							(mEqTrd (Lsyl Taddeq2 (opsSym (Lsyl mZeroBridge ,(g 1 3)))) ,add))))
				`(Lsyl (bi2i lwC_PAt)
					(exp
						(exp
							(exp (!! iald j (!! iald p (!! iald r (exp (exp (exp (Lmpd (Lmpd anr (Lmpd (Lsyl anr anl) (Lmpd ,jk (Lmpd ,jfin (Lsyl lwC_eseg ,(g 3 3)))))) (!! opsElim q0 (!! opsElim s0 (!! opsElim bt (exp (!! opsUse t0 (La1i emptySet) (!! opsUse c0 (La1i (! lwC_cfg p r t0 c0)) (Lsyl (!! iex t0) (Lsyl (!! iex bt) (Lsyl (!! iex c0) (iand (iand anr (Lmpd (Lsyl anr ,(lwC_up 'anr 2)) (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl lwC_epathEnds (Lsyl anl ,(lwC_up 'anr 2))))))) (Lsyl lwC_ansNil ,(g 1 6)))))))))))))))))))))))))
		(theorem F lwC_Pstep ((M D G L X Z class) (bound a b set))
			#"a ec. lwC_P M D G L X Z -> zSucc a b -> b ec. lwC_P M D G L X Z"
			(with-dummies (aux1 aux2)
				(let*
					((g (lambda (i k) (lwC_up (lwC_pj i 5) k)))
						(jfin (lambda (k) (lwC_up `(Lsyl anl ,(lwC_up 'anr 2)) k)))
						(add `(Lsyl anr ,(lwC_up 'anr 2))) (peq (lambda (k) (lwC_up '(Lsyl anr anl) k)))
						(st (lambda (k) (lwC_up 'anr k)))
						(fina (lambda (k) `(sylc quote_finPred ,(g 3 k) ,(g 2 k))))
						(nj `(Lsyl indNatCv ,(jfin 0))) (na `(Lsyl indNatCv ,(fina 3)))
						(adda
							`(mEqTrd (DaddS1 ,nj ,na)
								(mEqTrd (opsSym (DaddS2 ,nj ,na)) (mEqTrd (Lsyl Taddeq2 (opsSym (Lsyl mSuccBridge ,(g 2 3)))) ,add))))
						(j1eq (lambda (k) (lwC_up '(Lsyl anr anr) k)))
						(all `(Lmpd ,(g 5 5) (Lmpd ,(g 4 5) (Lmpd ,(fina 5) (Lsyl (bi1i lwC_PAt) ,(g 1 5))))))
						(w (lwC_up 'anr 3)) (f (lwC_up 'anr 2)))
					`(exp
						(Lsyl (bi2i lwC_PAt)
							(exp
								(exp (exp (!! iald j (!! iald p (!! iald r (exp (exp (exp (!! opsUseNat j1 (Lsyl pSuccNat ,nj) (Lmpd (Lmpd ,(j1eq 0) (Lmpd ,(st 1) (Lmpd ,(peq 1) (Lmpd ,(lwC_up `(word_ltI ,na ,adda) 1) (Lmpd ,(jfin 1) (Lmpd ,(g 5 4) (Lsyl lwC_wseg ,(g 4 4)))))))) (!! opsElim p5 (!! opsElim r5 (!! opsElim e (exp (Lmpd (Lmpd (Lsyl anlr (Lsyl anl anr)) (Lmpd (Lsyl anll (Lsyl anl anr)) (Lmpd (iand (Lsyl anl (Lsyl anr anl)) (mEqTrd (Lsyl Taddeq1 ,(j1eq 1)) ,(lwC_up adda 2))) (Lsyl (!! eal r5) (Lsyl (!! eal p5) (Lsyl (!! eal j1) ,all)))))) (!! opsElim t2 (!! opsElim bt (!! opsElim w5 (exp (!! opsUse tt (La1i (! orderedPairExists e t2 tt)) (!! opsUse c (La1i (! lwC_cfg p r tt c)) (Lsyl (!! iex tt) (Lsyl (!! iex bt) (Lsyl (!! iex c) (iand (iand anr (Lmpd (Lsyl anlr ,f) (Lmpd (Lsyl anll ,f) (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl lwC_wpathEnds (Lsyl anr ,w))))))) (Lmpd ,(jfin 5) (Lmpd ,(fina 8) (Lmpd ,(g 2 8) (Lmpd ,(j1eq 4) (Lmpd (Lsyl anr ,f) (Lmpd (Lsyl anr anl) (Lsyl lwC_ansCons (Lsyl anr (Lsyl anl ,w))))))))))))))))))))))))))))))))))))))))
		(theorem F lwC_Pind ((M D G L X Z class)) #"zIndC (lwC_P M D G L X Z)"
			'(iani (!! ax_gen z lwC_Pbase) (!! ax_gen a @ !! ax_gen b lwC_Pstep)))
		# From the first segment to `lw_every`
		(theorem F lwC_idx00 () #"lw_idx mz mz = mz"
			'(Teqtr (Tadd0 @ ax_mp lw_fiveNat @ ax_mp pZeroNat pMulNat) (Tmul01 lw_fiveNat)))
		(theorem F lwC_endsTrun ((Mi class) (p r set) (bound c p0 r0 tr bit set))
			#"c = quote_pair p0 (quote_pair r0 tr) -> p0 =s p -> r0 =s r -> lwC_ends Mi c bit -> lw_trun Mi p r tr bit"
			'(exp @ exp @ !! eximd n @ !! eximd w @ !! eximd q @ !! eximd s @ !! eximd t @ exp @ iand
				(iand
					(Lsyl (!! iex c) @ iand
						(mEqTrd (Lsyl anll anl) @ sylc quote_pairEq (Lsyl (bi2i mSetEq) @ Lsyl anlr anl) @
							sylc quote_pairEq (Lsyl (bi2i mSetEq) @ Lsyl anr anl) (La1i mEqId))
						(Lsyl anr @ Lsyl anll anr)) (Lsyl anlr anr)) (Lsyl anr anr)))
		(theorem F lwC_ansFin ((L Z class) (bound j m tr set))
			#"zEmpty j -> m = lw_len L -> lwC_ans Z j m tr -> lw_answers L Z tr"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let* ((g2 '(Lsyl anl (Lsyl anl anl))) (wbk '(Lsyl anr anl)))
					`(exp
						(!! alimd i
							(!! alimd l
								(exp (exp (exp (Lmpd (Lmpd anr (Lmpd (mpbird (Lsyl lit_belowLen (Lsyl anr ,g2)) ,wbk) (Lsyl anr (Lsyl anl anl)))) (Lsyl lwC_ansEv (mEqTrd (Lsyl Taddeq1 (Lsyl mZeroBridge (Lsyl anl ,g2))) (Dadd01 (Lsyl indNatCv (Lsyl anl ,wbk)))))))))))))))
		(theorem F lwC_every ((D G L X Z class) (p r set) (bound j m p0 r0 tr bit set))
			#"zEmpty j -> m = lw_len L -> p0 =s p -> r0 =s r -> lwC_from D G L X Z j m p0 r0 -> E. tr E. bit (lw_trun (lw_image D G L X) p r tr bit /\ lw_answers L Z tr)"
			`(exp @ exp @ exp @ !! eximd tr @ !! eximd bit @ !! opsElim c @ exp @ iand
				(Lmpd (Lsyl anlr anr) @ Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl lwC_endsTrun @
					Lsyl anll anr)
				(Lmpd (Lsyl anr anr) @ Lmpd (Lsyl ,(lwC_pj 2 4) anl) @ Lsyl lwC_ansFin @ Lsyl
					,(lwC_pj 1 4) anl)))
		# Runs exist for every host
		# Every host has a run: from every loaded start the program emits one event per statement carrying that host's answer, and exits
		(theorem F pub lw_every ((M D G L X Z class) (p r set) (bound tr bit set))
			#"lw_ok M D G L X -> x_start (lw_image D G L X) p -> x_state (lw_image D G L X) p r -> lw_hostOk G L Z -> E. tr E. bit (lw_trun (lw_image D G L X) p r tr bit /\ lw_answers L Z tr)"
			(let*
				((h (lambda (i k) (lwC_up (lwC_pj i 4) k))) (finm '(Lsyl anl anr))
					(all
						`(Lmpd ,(h 4 1)
							(Lmpd ,(h 1 1) (Lmpd ,finm (Lsyl (bi1i lwC_PAt) (Lsyl (ax_mp lwC_Pind finiteInduction) ,finm))))))
					(ze '(Lsyl anr (Lsyl anl anl))) (mk (lwC_up '(Lsyl anr anr) 3)) (p0p '(Lsyl anr anl))
					(r0r 'anr)
					(idx `(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl mZeroBridge ,ze))) (La1i lwC_idx00)))
					(p0
						`(mEqTrd (Lsyl (bi2i mSetEq) ,p0p)
							(mEqTrd (Lsyl x_startEntry ,(h 2 4)) (mEqTrd (La1i (Teqcom wr_entryRip)) (Lsyl lwC_ripCong (opsSym ,idx))))))
					(add
						`(mEqTrd (Lsyl Taddeq1 (Lsyl mZeroBridge ,ze))
							(mEqTrd (Dadd01 (Lsyl indNatCv ,(lwC_up finm 3))) ,mk)))
					(st
						`(Lmpd (Lmpd ,(h 3 4) (Lsyl lwC_stateP (opsSym (Lsyl (bi2i mSetEq) ,p0p))))
							(Lsyl lwC_stateR (opsSym (Lsyl (bi2i mSetEq) ,r0r))))))
				`(exp
					(exp
						(exp
							(!! opsUseNat m (La1i lw_lenNat) (!! opsUse e0 (La1i emptySet) (!! opsUse p0 (La1i (! ax_6 p0 p)) (!! opsUse r0 (La1i (! ax_6 r0 r)) (Lmpd (Lmpd ,st (Lmpd ,p0 (Lmpd (iand (Lsyl finiteZero ,ze) ,add) (Lsyl (!! eal r0) (Lsyl (!! eal p0) (Lsyl (!! eal e0) ,(lwC_up all 3))))))) (Lmpd ,r0r (Lmpd ,p0p (Lmpd ,mk (Lsyl lwC_every ,ze))))))))))))))))
