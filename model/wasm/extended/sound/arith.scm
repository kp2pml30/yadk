# Transpiled once from R2.2-zf.3/sound/arith.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended sound arith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended sound help) F) model/wasm/extended/sound/help:)
		(only (model wasm extended sound help) ws-cc ws-cw))
	(export F ws-ar-next ws-ar-bin ws-ar-un ws-ar-none ws-ar-up ws-ar-up2 ws-ar-miss)
	(begin
		(define F (unit "model/wasm/extended/sound/arith"))
		(import-unit F model/wasm/extended/sound/help:F)
		(theorem F ws_arElSet ((A B class)) #"A e. B -> ws_isSet A"
			'(!! eex aux1 (Lsyl iex anl)))
		(theorem F ws_arStkCong ((A B K class)) #"A = B -> (ws_stk A K <-> ws_stk B K)"
			(mm1-proof (ws-cw '(ws_stk A K) 'A)))
		(theorem F ws_arStyCong ((M Root S T class)) #"S = T -> (ws_sty M Root S <-> ws_sty M Root T)"
			(mm1-proof (ws-cw '(ws_sty M Root S) 'S)))
		(theorem F ws_arVtCong ((T X Y class)) #"X = Y -> (ws_vt T X <-> ws_vt T Y)"
			'(oreqd (aneq2d ws_w32Cong) (aneq2d ws_w64Cong)))
		(theorem F ws_arLeTr ((A B C class)) #"pNat A -> ws_le A B -> ws_le B C -> ws_le A C"
			'(exp @ exp @ !! opsUse d (Lsyl anr anl) @ !! opsUse e (Lsyl anr anl) @ word_ltI
				(sylc pAddNat (Lsyl bNatCv (Lsyl anl (Lsyl anr anl))) (Lsyl bNatCv (Lsyl anl anr))) @
				mEqTrd
				(opsSym
					(Daddass (Lsyl pSuccNat (Lsyl anll (Lsyl anl anl)))
						(Lsyl bNatCv (Lsyl anl (Lsyl anr anl))) (Lsyl bNatCv (Lsyl anl anr)))) @ mEqTrd
				(Lsyl Taddeq1 (Lsyl anr (Lsyl anr anl))) (Lsyl anr anr)))
		# Components of a running configuration are sets
		(theorem F ws_arSetV ((C K V L F U Mem class)) #"ws_isSet (ws_run C K V L F U Mem) -> ws_isSet V"
			'(Lsyl ws_prSetL @ Lsyl ws_prSetR @ Lsyl ws_prSetR ws_prSetR))
		(theorem F ws_arSetMem ((C K V L F U Mem class)) #"ws_isSet (ws_run C K V L F U Mem) -> ws_isSet Mem"
			'(Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl
				ws_prSetR ws_prSetR))
		(theorem F ws_arRunSet
			((H wff) (X Bc K V L F U Mem K2 V2 Mem2 class)
				(hs #"H -> ws_isSet (ws_run (ws_cons X Bc) K V L F U Mem)") (hk #"H -> ws_isSet K2")
				(hv #"H -> ws_isSet V2") (hm #"H -> ws_isSet Mem2"))
			#"H -> ws_isSet (ws_run Bc K2 V2 L F U Mem2)"
			(let*
				((s1 '(Lsyl ws_prSetR hs)) (r3 `(Lsyl ws_prSetR (Lsyl ws_prSetR (Lsyl ws_prSetR ,s1))))
					(r4 `(Lsyl ws_prSetR ,r3)) (r5 `(Lsyl ws_prSetR ,r4)))
				`(sylc ws_prSet (La1i (ws_natSet pZeroNat))
					(sylc ws_prSet (Lsyl ws_prSetR (Lsyl ws_prSetL ,s1))
						(sylc ws_prSet hk
							(sylc ws_prSet hv
								(sylc ws_prSet (Lsyl ws_prSetL ,r3) (sylc ws_prSet (Lsyl ws_prSetL ,r4) (sylc ws_prSet (Lsyl ws_prSetL ,r5) hm)))))))))
		# A typed running function stays typed with new typed locals or a new invariant memory
		(theorem F ws_arGuestW ((M Root L R G Z W Ls Fs Mem W2 class))
			#"ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk L W2 -> ws_guest M Root L R G Z W2 Ls Fs Mem"
			'(exp @ iand (iand (Lsyl anl (Lsyl anl anl)) anr) (Lsyl anr anl)))
		(theorem F ws_arGuestMem ((M Root L R G Z W Ls Fs Mem Mem2 class))
			#"ws_guest M Root L R G Z W Ls Fs Mem -> ws_memInv M Mem2 -> ws_guest M Root L R G Z W Ls Fs Mem2"
			'(exp @ iand (Lsyl anl anl) anr))
		# Memories: the invariant of a rebuilt memory, its page count is a value
		(theorem F ws_arNatCong ((A B class)) #"A = B -> (pNat A <-> pNat B)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(pNat A) 'A))))
		(theorem F ws_arMemInv ((M P Oct class))
			#"ws_memOk (ws_memory P Oct) -> pNat P -> ws_le P (ws_maxPages M) -> ws_memInv M (ws_memory P Oct)"
			'(exp @ exp @ iand (iand anll (mpbird (La1i (ws_arNatCong ws_getMPages)) anlr))
				(mpbird (La1i (ws_leCong ws_getMPages mEqId)) anr)))
		(theorem F ws_arMemSet ((P Oct class))
			#"ws_memOk (ws_memory P Oct) -> pNat P -> ws_isSet (ws_memory P Oct)"
			'(exp @ sylc ws_prSet (Lsyl ws_natSet anr)
				(Lsyl ws_seqSet @ Lsyl (bi1i seq_bytes) @ Lsyl (bi1i ws_memOkOf) anl)))
		(theorem F ws_arPagesV ((M Mem class)) #"ws_valid M -> ws_memInv M Mem -> ws_vt mz (ws_mPages Mem)"
			'(exp @ Lsyl ws_vt32 @ sylc ws_w32Pages (Lsyl anlr anr) @ Lmpd (Lsyl ws_validMax anl) @ sylc
				ws_arLeTr (Lsyl anlr anr) (Lsyl anr anr)))
		(theorem F ws_arOctV ((Mem E class))
			#"ws_memOk Mem -> pNat E -> ws_in (ws_mPages Mem) E -> ws_vt mz (ws_at (ws_mBytes Mem) E)"
			'(exp @ exp @ Lsyl ws_vt32 @ Lmpd anr @ sylc ws_w32Octet anll anlr))
		(theorem F ws_arEaNat ((A V class)) #"ws_vt mz A -> ws_w32 (ws_snd V) -> pNat (ws_ea A V)"
			'(exp @ sylc pAddNat (Lsyl ws_vtNat anl) (Lsyl anl anr)))
		# Operand lists: a fixed prefix of one or two types
		(theorem F ws_arApp0 ((K class)) #"ws_tys K -> ws_app bytes_empty K = K"
			'(Lsyl ws_appEmptyL ws_tysSeq))
		(theorem F ws_arApp1 ((T K class))
			#"ws_isSet T -> ws_tys K -> ws_app (seq_cons T bytes_empty) K = seq_cons T K"
			'(exp @ mEqTrd (Lmpd (Lsyl ws_tysSeq anr) (sylc ws_appCons anl (La1i ws_tysEmpty)))
				(Lsyl seq_consCong (Lsyl ws_arApp0 anr))))
		(theorem F ws_arApp2 ((T K class))
			#"T e. ws_types -> ws_tys K -> ws_app (seq_cons T (seq_cons T bytes_empty)) K = seq_cons T (seq_cons T K)"
			'(exp @ mEqTrd
				(Lmpd (Lsyl ws_tysSeq anr)
					(sylc ws_appCons (Lsyl ws_arElSet anl) (sylc ws_tysCons anl (La1i ws_tysEmpty))))
				(Lsyl seq_consCong (sylc ws_arApp1 (Lsyl ws_arElSet anl) anr))))
		(theorem F ws_arStk1 ((T K Kr class))
			#"ws_isSet T -> ws_tys K -> ws_stk (ws_app (seq_cons T bytes_empty) K) Kr -> ws_vt T (ws_at Kr mz) /\ ws_stk K (ws_pop Kr)"
			(let*
				((u
						'(Lmpd anlr
							(sylc ws_stkUncons (mpbid (Lsyl ws_arStkCong (sylc ws_arApp1 anll anlr)) anr) anll))))
				`(exp (exp (iand (Lsyl anlr ,u) (Lsyl anr ,u))))))
		(theorem F ws_arStk2 ((T K Kr class))
			#"T e. ws_types -> ws_tys K -> ws_stk (ws_app (seq_cons T (seq_cons T bytes_empty)) K) Kr -> ws_vt T (ws_at Kr mz) /\ ws_vt T (ws_at Kr (ms mz)) /\ ws_stk K (ws_pop (ws_pop Kr))"
			(let*
				((t '(Lsyl ws_arElSet anll))
					(u1
						`(Lmpd (sylc ws_tysCons anll anlr)
							(sylc ws_stkUncons (mpbid (Lsyl ws_arStkCong (sylc ws_arApp2 anll anlr)) anr) ,t)))
					(u2 `(Lmpd anlr (sylc ws_stkUncons (Lsyl anr ,u1) ,t)))
					(at1
						`(mEqTrd (sylc ws_atEq (Lsyl anll ,u1) (La1i mEqId))
							(sylc ws_atConsS (La1i pZeroNat) (Lsyl ws_stkSeq (Lsyl anr ,u1))))))
				`(exp
					(exp
						(iand (iand (Lsyl anlr ,u1) (mpbird (Lsyl ws_arVtCong ,at1) (Lsyl anlr ,u2)))
							(Lsyl anr ,u2))))))
		(theorem F ws_arStkNe ((T K Kr class))
			#"ws_isSet T -> ws_tys K -> ws_stk (ws_app (seq_cons T bytes_empty) K) Kr -> ~ Kr = bytes_empty"
			(let*
				((u
						'(Lmpd anlr
							(sylc ws_stkUncons (mpbid (Lsyl ws_arStkCong (sylc ws_arApp1 anll anlr)) anr) anll))))
				`(exp
					(exp
						(mpbird (noteqd (Lsyl Teqeq1 (Lsyl anll ,u)))
							(Lsyl ws_consNe (Lsyl ws_vtSet (Lsyl anlr ,u))))))))
		# A `ws_simple` step to a configuration continuing with `Bc` on operands of type `U ++ K` is typed
		(theorem F ws_arGo
			((H wff) (M Root L R G Z W Ls Fs Mem Kr K N U Bc K2 W2 U0 Mem2 class)
				(hm #"H -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc")
				(hs #"H -> ws_isSet (ws_run Bc K2 W2 Ls Fs U0 Mem2)")
				(hg #"H -> ws_guest M Root L R G Z W2 Ls Fs Mem2") (hk #"H -> ws_stk (ws_app U K) K2"))
			#"H -> ws_sty M Root (ws_run Bc K2 W2 Ls Fs U0 Mem2)"
			'(Lmpd hk @ Lmpd (Lsyl (!! eex aux1 ws_ctypeDer) (Lsyl anr hm)) @ sylc ws_styGuest hs hg))
		# Pushing one value `Y` of type `Tr` above the untouched operands `Kp`, with memory `Mem2`
		(theorem F ws_arPushM
			((H wff) (M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 Tr Y Kp Mem2 class)
				(hs #"H -> ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem)")
				(hm #"H -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc")
				(hu #"H -> U = seq_cons Tr bytes_empty") (hk #"H -> ws_stk K Kp") (hy #"H -> ws_vt Tr Y")
				(hg #"H -> ws_guest M Root L R G Z W Ls Fs Mem2") (he #"H -> ws_isSet Mem2")
				(hx
					#"H -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (seq_cons Y Kp) W Ls Fs U0 Mem2"))
			#"H -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1)
				(let*
					((st '(sylc ws_stkCons hy hk))
						(app
							'(mEqTrd (sylc ws_appEq hu (La1i mEqId))
								(sylc ws_arApp1 (Lsyl ws_arElSet (Lsyl ws_vtTy hy)) (Lsyl anr (Lsyl anl hm))))))
					`(mpbird (Lsyl ws_arStyCong hx)
						(ws_arGo hm (ws_arRunSet hs (Lsyl ws_stkSet ,st) (Lsyl ws_arSetV hs) he) hg
							(mpbird (Lsyl ws_arStkCong ,app) ,st))))))
		(theorem F ws_arPush
			((H wff) (M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 Tr Y Kp class)
				(hs #"H -> ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem)")
				(hm #"H -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc")
				(hu #"H -> U = seq_cons Tr bytes_empty") (hk #"H -> ws_stk K Kp") (hy #"H -> ws_vt Tr Y")
				(hx
					#"H -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (seq_cons Y Kp) W Ls Fs U0 Mem"))
			#"H -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1) '(ws_arPushM hs hm hu hk hy (Lsyl an3l hm) (Lsyl ws_arSetMem hs) hx)))
		# Popping to the typed operands `K2` with new locals `W2` and memory `Mem2`
		(theorem F ws_arKeep
			((H wff) (M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 K2 W2 Mem2 class)
				(hs #"H -> ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem)")
				(hm #"H -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc") (hu #"H -> U = bytes_empty")
				(hk #"H -> ws_stk K K2") (hg #"H -> ws_guest M Root L R G Z W2 Ls Fs Mem2")
				(he #"H -> ws_isSet Mem2")
				(hx
					#"H -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc K2 W2 Ls Fs U0 Mem2"))
			#"H -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1)
				'(mpbird (Lsyl ws_arStyCong hx) @ ws_arGo hm
					(ws_arRunSet hs (Lsyl ws_stkSet hk) (Lsyl ws_stkSet @ Lsyl anr @ Lsyl anl hg) he) hg
					(mpbird
						(Lsyl ws_arStkCong @ mEqTrd (sylc ws_appEq hu (La1i mEqId)) @ Lsyl ws_arApp0 @ Lsyl
							anr @ Lsyl anl hm) hk))))
		(theorem F ws_arNone
			((H wff) (M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 Tr Y class)
				(hs #"H -> ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem)")
				(hm #"H -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc") (hn #"H -> N = bytes_empty")
				(hu #"H -> U = seq_cons Tr bytes_empty") (hy #"H -> ws_vt Tr Y")
				(hx
					#"H -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (seq_cons Y Kr) W Ls Fs U0 Mem"))
			#"H -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2)
				'(ws_arPush hs hm hu
					(mpbid
						(Lsyl ws_arStkCong @ mEqTrd (sylc ws_appEq hn (La1i mEqId)) @ Lsyl ws_arApp0 @ Lsyl
							anr @ Lsyl anl hm) (Lsyl anlr @ Lsyl anl hm)) hy hx)))
		# Unary and binary numeric steps, given the typing of the result `Y` from the operand types
		(theorem F ws_arUn
			((H wff) (M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 T Tr Y class)
				(hs #"H -> ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem)")
				(hm #"H -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc")
				(hn #"H -> N = seq_cons T bytes_empty") (hu #"H -> U = seq_cons Tr bytes_empty")
				(ht #"H -> ws_isSet T") (hy #"H -> ws_vt T (ws_at Kr mz) -> ws_vt Tr Y")
				(hx
					#"H -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (seq_cons Y (ws_pop Kr)) W Ls Fs U0 Mem"))
			#"H -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let*
					((s
							'(Lmpd
								(mpbid (Lsyl ws_arStkCong (sylc ws_appEq hn (La1i mEqId))) (Lsyl anlr (Lsyl anl hm)))
								(sylc ws_arStk1 ht (Lsyl anr (Lsyl anl hm))))))
					`(ws_arPush hs hm hu (Lsyl anr ,s) (Lmpd (Lsyl anl ,s) hy) hx))))
		(theorem F ws_arBin
			((H wff) (M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 T Tr Y class)
				(hs #"H -> ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem)")
				(hm #"H -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc")
				(hn #"H -> N = seq_cons T (seq_cons T bytes_empty)") (hu #"H -> U = seq_cons Tr bytes_empty")
				(ht #"H -> T e. ws_types")
				(hy #"H -> ws_vt T (ws_at Kr (ms mz)) -> ws_vt T (ws_at Kr mz) -> ws_vt Tr Y")
				(hx
					#"H -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (seq_cons Y (ws_pop (ws_pop Kr))) W Ls Fs U0 Mem"))
			#"H -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(let*
					((s
							'(Lmpd
								(mpbid (Lsyl ws_arStkCong (sylc ws_appEq hn (La1i mEqId))) (Lsyl anlr (Lsyl anl hm)))
								(sylc ws_arStk2 ht (Lsyl anr (Lsyl anl hm))))))
					`(ws_arPush hs hm hu (Lsyl anr ,s) (Lmpd (Lsyl anll ,s) (Lmpd (Lsyl anlr ,s) hy)) hx))))
		# The successor, computed on the code with the tag `O2` that `O` equals
		(theorem F ws_arNextO ((M B O O2 V Bc Kr W Ls Fs U0 Mem class))
			#"O = O2 -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_next M B (ws_run (ws_cons (ws_inst O2 V) Bc) Kr W Ls Fs U0 Mem)"
			(mm1-proof
				(tac-bind (ws-cc '(ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) 'O)
					(lambda (%v4) (tac-return (list 'Lsyl 'ws_nextCong %v4))))))
		(theorem F ws_arV0 ((C K V L F U Mem class)) #"ws_v0 (ws_run C K V L F U Mem) = ws_at K mz"
			'(ws_atEq ws_getStack mEqId))
		(theorem F ws_arV1 ((C K V L F U Mem class)) #"ws_v1 (ws_run C K V L F U Mem) = ws_at K (ms mz)"
			'(ws_atEq ws_getStack mEqId))
		(theorem F ws_arUnC ((X O V Bc Kr W Ls Fs U0 Mem class))
			#"ws_cUn X (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (seq_cons X (ws_pop Kr)) W Ls Fs U0 Mem"
			'(ws_runEq ws_getRestR (seq_consCong (ws_popEq ws_getStack)) ws_getVars ws_getLabels ws_getFrames
				ws_getUsed ws_getMem))
		(theorem F ws_arBinC ((X O V Bc Kr W Ls Fs U0 Mem class))
			#"ws_cBin X (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (seq_cons X (ws_pop (ws_pop Kr))) W Ls Fs U0 Mem"
			'(ws_runEq ws_getRestR (seq_consCong (ws_popEq (ws_popEq ws_getStack))) ws_getVars ws_getLabels
				ws_getFrames ws_getUsed ws_getMem))
		(theorem F ws_arSetC ((O V Bc Kr W Ls Fs U0 Mem class))
			#"ws_cSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_run Bc (ws_pop Kr) (seq_write W V (bytes_one (ws_at Kr mz)) (ms mz)) Ls Fs U0 Mem"
			'(ws_runEq ws_getRestR (ws_popEq ws_getStack)
				(ws_writeEq ws_getVars ws_getImmR (seq_oneCong ws_arV0)) ws_getLabels ws_getFrames ws_getUsed
				ws_getMem))
		(theorem F ws_arLoadC ((O V Bc Kr W Ls Fs U0 Mem class))
			#"ws_cLoad (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_if (ws_in (ws_mPages Mem) (ws_ea (ws_at Kr mz) V)) (ws_run Bc (seq_cons (ws_at (ws_mBytes Mem) (ws_ea (ws_at Kr mz) V)) (ws_pop Kr)) W Ls Fs U0 Mem) (ws_bounds Mem)"
			'(ws_ifEq (ws_inMemOf ws_arV0)
				(mEqTr ws_arUnC (ws_runPushEq (ws_atEq (ws_sndEq ws_getMem) (ws_eaEq ws_arV0 ws_getImmR))))
				(ws_prEq mEqId ws_getMem)))
		(theorem F ws_arStoreC ((O V Bc Kr W Ls Fs U0 Mem class))
			#"ws_cStore (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_if (ws_in (ws_mPages Mem) (ws_ea (ws_at Kr (ms mz)) V)) (ws_run Bc (ws_pop (ws_pop Kr)) W Ls Fs U0 (ws_memory (ws_mPages Mem) (ws_store1 (ws_mBytes Mem) (ws_ea (ws_at Kr (ms mz)) V) (ws_at Kr mz)))) (ws_bounds Mem)"
			'(ws_ifEq (ws_inMemOf1 ws_arV1)
				(ws_runEq ws_getRestR (ws_popEq (ws_popEq ws_getStack)) ws_getVars ws_getLabels ws_getFrames
					ws_getUsed
					(ws_memoryEq (ws_fstEq ws_getMem)
						(ws_store1Eq (ws_sndEq ws_getMem) (ws_eaEq ws_arV1 ws_getImmR) ws_arV0)))
				(ws_prEq mEqId ws_getMem)))
		(theorem F ws_arGrowC ((M O V Bc Kr W Ls Fs U0 Mem class))
			#"ws_cGrow M (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_if (Kr = bytes_empty) (ws_bad Mem) (ws_if (ws_le (pAdd (ws_mPages Mem) (ws_at Kr mz)) (ws_maxPages M)) (ws_run Bc (seq_cons (ws_mPages Mem) (ws_pop Kr)) W Ls Fs U0 (ws_grown Mem (ws_at Kr mz))) (ws_run Bc (seq_cons ws_m32 (ws_pop Kr)) W Ls Fs U0 Mem))"
			'(ws_ifEq (Teqeq1 ws_getStack) (ws_prEq mEqId ws_getMem)
				(ws_ifEq (ws_leCong (pAddEq (ws_fstEq ws_getMem) ws_arV0) mEqId)
					(ws_runEq ws_getRestR (ws_consEq2 (ws_fstEq ws_getMem) (ws_popEq ws_getStack)) ws_getVars
						ws_getLabels ws_getFrames ws_getUsed (ws_grownEq ws_getMem ws_arV0)) ws_arUnC)))
		# Result typings
		(theorem F ws_arA32V ((A B class)) #"ws_vt mz A -> ws_vt mz B -> ws_vt mz (ws_add32 A B)"
			'(exp @ Lsyl ws_vt32 @ sylc ws_w32Add (Lsyl ws_vtI32 anl) (Lsyl ws_vtI32 anr)))
		(theorem F ws_arA64V ((A B class))
			#"ws_vt (ms mz) A -> ws_vt (ms mz) B -> ws_vt (ms mz) (ws_add64 A B)"
			'(exp @ Lsyl ws_vt64 @ sylc ws_w64Add (Lsyl ws_vtI64 anl) (Lsyl ws_vtI64 anr)))
		(theorem F ws_arS32V ((A B class)) #"ws_vt mz A -> ws_vt mz B -> ws_vt mz (ws_sub32 A B)"
			'(exp @ Lsyl ws_vt32 @ sylc ws_w32Sub (Lsyl ws_vtI32 anl) (Lsyl ws_vtI32 anr)))
		(theorem F ws_arS64V ((A B class))
			#"ws_vt (ms mz) A -> ws_vt (ms mz) B -> ws_vt (ms mz) (ws_sub64 A B)"
			'(exp @ Lsyl ws_vt64 @ sylc ws_w64Sub (Lsyl ws_vtI64 anl) (Lsyl ws_vtI64 anr)))
		(theorem F ws_arE32V ((A B class)) #"ws_vt mz A -> ws_vt mz B -> ws_vt mz (ws_eq32 A B)"
			'(exp @ Lsyl ws_vt32 @ sylc ws_w32Eq (Lsyl ws_vtI32 anl) (Lsyl ws_vtI32 anr)))
		(theorem F ws_arE64V ((A B class)) #"ws_vt (ms mz) A -> ws_vt (ms mz) B -> ws_vt mz (ws_eq64 A B)"
			'(exp @ Lsyl ws_vt32 @ sylc ws_w32Eq64 (Lsyl ws_vtI64 anl) (Lsyl ws_vtI64 anr)))
		(theorem F ws_arZ32V ((A class)) #"ws_vt mz A -> ws_vt mz (ws_eqz32 A)"
			'(Lsyl ws_vt32 @ Lsyl ws_w32Eqz ws_vtI32))
		(theorem F ws_arZ64V ((A class)) #"ws_vt (ms mz) A -> ws_vt mz (ws_eqz64 A)"
			'(Lsyl ws_vt32 @ Lsyl ws_w32Eqz64 ws_vtI64))
		(define (ws-ar-next o d tail)
			`(mEqTrd (Lsyl ws_arNextO (Lsyl ,o anr)) (La1i (mEqTr (,d ws_runLive ws_getCode) ,tail))))
		(define (ws-ar-bin d ty v)
			(mm1-lazy
				(with-dummies (aux1 aux2 aux3)
					`(exp
						(exp
							(ws_arBin anll anlr (Lsyl anlr anr) (Lsyl anr anr) (La1i ,ty) (La1i ,v)
								,(ws-ar-next 'an3l d '(mEqTr ws_arBinC (ws_runPushEq (opsCong ws_arV1 ws_arV0))))))))))
		(define (ws-ar-un d ty v)
			(mm1-lazy
				(with-dummies (aux1 aux2 aux3)
					`(exp
						(exp
							(ws_arUn anll anlr (Lsyl anlr anr) (Lsyl anr anr) (La1i ,ty) (La1i ,v)
								,(ws-ar-next 'an3l d '(mEqTr ws_arUnC (ws_runPushEq (opsCong ws_arV0 mEqId))))))))))
		(define (ws-ar-none d rule y)
			`(exp
				(exp
					(ws_arNone anll anlr (Lsyl anlr anr) (Lsyl anr anr) ,y ,(ws-ar-next 'an3l d rule)))))
		(define (ws-ar-up x) `(Lsyl ,x anl))
		(define (ws-ar-up2 x) `(Lsyl ,x (Lsyl anl anl)))
		(define (ws-ar-miss nxt)
			`(mpbird (Lsyl ws_arStyCong (mEqTrd ,(ws-ar-up nxt) (Lsyl ws_ifF anr)))
				(sylc ws_styBounds ,(ws-ar-up '(Lsyl ws_arSetMem anll))
					,(ws-ar-up '(Lsyl anr (Lsyl an3l anlr))))))
		(theorem F pub ws_pC32 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tC32 /\ ws_w32 V /\ N = bytes_empty /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(ws-ar-none 'ws_doC32 'ws_ruleConst '(Lsyl ws_vt32 (Lsyl anlr (Lsyl anl anr)))))
		(theorem F pub ws_pC64 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tC64 /\ ws_w64 V /\ N = bytes_empty /\ U = seq_cons (ms mz) bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(ws-ar-none 'ws_doC64 'ws_ruleConst '(Lsyl ws_vt64 (Lsyl anlr (Lsyl anl anr)))))
		(theorem F pub ws_pA32 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tA32 /\ V = mz /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-bin 'ws_doA32 'ws_tyI32 'ws_arA32V)))
		(theorem F pub ws_pA64 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tA64 /\ V = mz /\ N = seq_cons (ms mz) (seq_cons (ms mz) bytes_empty) /\ U = seq_cons (ms mz) bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-bin 'ws_doA64 'ws_tyI64 'ws_arA64V)))
		(theorem F pub ws_pS32 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tS32 /\ V = mz /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-bin 'ws_doS32 'ws_tyI32 'ws_arS32V)))
		(theorem F pub ws_pS64 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tS64 /\ V = mz /\ N = seq_cons (ms mz) (seq_cons (ms mz) bytes_empty) /\ U = seq_cons (ms mz) bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-bin 'ws_doS64 'ws_tyI64 'ws_arS64V)))
		(theorem F pub ws_pE32 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tE32 /\ V = mz /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-bin 'ws_doE32 'ws_tyI32 'ws_arE32V)))
		(theorem F pub ws_pE64 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tE64 /\ V = mz /\ N = seq_cons (ms mz) (seq_cons (ms mz) bytes_empty) /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-bin 'ws_doE64 'ws_tyI64 'ws_arE64V)))
		(theorem F pub ws_pZ32 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tZ32 /\ V = mz /\ N = seq_cons mz bytes_empty /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-un 'ws_doZ32 '(ws_natSet pZeroNat) 'ws_arZ32V)))
		(theorem F pub ws_pZ64 ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tZ64 /\ V = mz /\ N = seq_cons (ms mz) bytes_empty /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof (ws-ar-un 'ws_doZ64 '(ws_natSet (pSuccNat pZeroNat)) 'ws_arZ64V)))
		(theorem F pub ws_pGet ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V Fl U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tGet /\ ws_nth L V Fl /\ N = bytes_empty /\ U = seq_cons Fl bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1)
				(ws-ar-none 'ws_doGet 'ws_ruleGet
					'(sylc ws_stkAt (Lsyl anr (Lsyl anl (Lsyl an3l anlr))) (Lsyl anlr (Lsyl anl anr))))))
		(theorem F pub ws_pSet ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V Fl U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tSet /\ ws_nth L V Fl /\ N = seq_cons Fl bytes_empty /\ U = bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(let*
					((g '(Lsyl an3l anlr)) (nth '(Lsyl anlr (Lsyl anl anr)))
						(s1
							`(Lmpd
								(mpbid (Lsyl ws_arStkCong (sylc ws_appEq (Lsyl anlr anr) (La1i mEqId))) (Lsyl anlr (Lsyl anl anlr)))
								(sylc ws_arStk1 (Lsyl anr (Lsyl ws_nthSet ,nth)) (Lsyl anr (Lsyl anl anlr)))))
						(w2 `(Lmpd (Lsyl anl ,s1) (sylc ws_stkWrite (Lsyl anr (Lsyl anl ,g)) ,nth))))
					`(exp
						(exp
							(ws_arKeep anll anlr (Lsyl anr anr) (Lsyl anr ,s1) (sylc ws_arGuestW ,g ,w2)
								(Lsyl ws_arSetMem anll) ,(ws-ar-next 'an3l 'ws_doSet 'ws_arSetC)))))))
		(theorem F pub ws_pLoad ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tLoad /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ N = seq_cons mz bytes_empty /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2)
				(let*
					((nxt (ws-ar-next 'an4l 'ws_doLoad 'ws_arLoadC))
						(hy
							`(exp
								(Lmpd (Lsyl anr anl) (sylc ws_arOctV ,(ws-ar-up2 '(Lsyl anll (Lsyl anr (Lsyl an3l anlr)))) (sylc ws_arEaNat anr ,(ws-ar-up2 '(Lsyl anr (Lsyl anl (Lsyl anl anr))))))))))
					`(exp
						(exp
							(casesda
								(ws_arUn ,(ws-ar-up 'anll) ,(ws-ar-up 'anlr) ,(ws-ar-up '(Lsyl anlr anr)) ,(ws-ar-up '(Lsyl anr anr)) (La1i (ws_natSet pZeroNat)) ,hy (mEqTrd ,(ws-ar-up nxt) (Lsyl ws_ifT anr)))
								,(ws-ar-miss nxt)))))))
		(theorem F pub ws_pStore ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tStore /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((g '(Lsyl an3l anlr)) (mi `(Lsyl anr ,g))
						(nxt (ws-ar-next 'an4l 'ws_doStore 'ws_arStoreC))
						(s2
							'(Lmpd
								(mpbid (Lsyl ws_arStkCong (sylc ws_appEq (Lsyl anlr anr) (La1i mEqId))) (Lsyl anlr (Lsyl anl anlr)))
								(sylc ws_arStk2 (La1i ws_tyI32) (Lsyl anr (Lsyl anl anlr)))))
						(nE `(sylc ws_arEaNat (Lsyl anlr ,s2) (Lsyl anr (Lsyl anl (Lsyl anl anr)))))
						(ok2
							`(Lmpd ,(ws-ar-up `(Lsyl ws_vtNat (Lsyl anll ,s2)))
								(Lmpd anr (sylc ws_memOkStore ,(ws-ar-up `(Lsyl anll ,mi)) ,(ws-ar-up nE)))))
						(nP (ws-ar-up `(Lsyl anlr ,mi)))
						(mi2 `(Lmpd ,(ws-ar-up `(Lsyl anr ,mi)) (sylc ws_arMemInv ,ok2 ,nP))))
					`(exp
						(exp
							(casesda
								(ws_arKeep ,(ws-ar-up 'anll) ,(ws-ar-up 'anlr) ,(ws-ar-up '(Lsyl anr anr)) ,(ws-ar-up `(Lsyl anr ,s2)) (sylc ws_arGuestMem ,(ws-ar-up g) ,mi2) (sylc ws_arMemSet ,ok2 ,nP) (mEqTrd ,(ws-ar-up nxt) (Lsyl ws_ifT anr)))
								,(ws-ar-miss nxt)))))))
		(theorem F pub ws_pSize ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tSize /\ V = mz /\ N = bytes_empty /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2)
				(ws-ar-none 'ws_doSize 'ws_ruleSize
					'(sylc ws_arPagesV (Lsyl an5l (Lsyl an3l anlr)) (Lsyl anr (Lsyl an3l anlr))))))
		(theorem F pub ws_pGrow ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tGrow /\ V = mz /\ N = seq_cons mz bytes_empty /\ U = seq_cons mz bytes_empty) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
				(let*
					((g '(Lsyl an3l anlr)) (mi `(Lsyl anr ,g)) (tysK '(Lsyl anr (Lsyl anl anlr)))
						(stk1
							'(mpbid (Lsyl ws_arStkCong (sylc ws_appEq (Lsyl anlr anr) (La1i mEqId)))
								(Lsyl anlr (Lsyl anl anlr))))
						(s1 `(Lmpd ,stk1 (sylc ws_arStk1 (La1i (ws_natSet pZeroNat)) ,tysK)))
						(nxt
							`(mEqTrd ,(ws-ar-next 'an3l 'ws_doGrow 'ws_arGrowC)
								(Lsyl ws_ifF (Lmpd ,stk1 (sylc ws_arStkNe (La1i (ws_natSet pZeroNat)) ,tysK)))))
						(nD (ws-ar-up `(Lsyl ws_vtNat (Lsyl anl ,s1)))) (nP (ws-ar-up `(Lsyl anlr ,mi)))
						(ok2 `(Lmpd ,nD (sylc ws_memOkGrow ,(ws-ar-up `(Lsyl anll ,mi)) ,nP)))
						(nP2 `(sylc pAddNat ,nP ,nD)) (mi2 `(Lmpd anr (sylc ws_arMemInv ,ok2 ,nP2))))
					`(exp
						(exp
							(casesda
								(ws_arPushM ,(ws-ar-up 'anll) ,(ws-ar-up 'anlr) ,(ws-ar-up '(Lsyl anr anr)) ,(ws-ar-up `(Lsyl anr ,s1)) ,(ws-ar-up `(sylc ws_arPagesV (Lsyl an5l ,g) ,mi)) (sylc ws_arGuestMem ,(ws-ar-up g) ,mi2) (sylc ws_arMemSet ,ok2 ,nP2) (mEqTrd ,(ws-ar-up nxt) (Lsyl ws_ifT anr)))
								(ws_arPush ,(ws-ar-up 'anll) ,(ws-ar-up 'anlr) ,(ws-ar-up '(Lsyl anr anr)) ,(ws-ar-up `(Lsyl anr ,s1)) (La1i (ws_vt32 ws_w32M32)) (mEqTrd ,(ws-ar-up nxt) (Lsyl ws_ifF anr)))))))))))
