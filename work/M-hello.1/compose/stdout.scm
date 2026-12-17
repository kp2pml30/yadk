# Transpiled once from M-hello.1/compose/stdout.mm1 at f3f4c4f670f9; this is the source
(define-library (M-hello.1 compose stdout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (M-hello.1 compose main) F) M-hello.1/compose/main:)
		(prefix (only (M-hello.1 compose images) F) M-hello.1/compose/images:))
	(export F)
	(begin
		(define F (unit "M-hello.1/compose/stdout"))
		(import-unit F M-hello.1/compose/main:F)
		(import-unit F M-hello.1/compose/images:F)
		(theorem F cpO_exd ((G b wff) (bound x set) (a (wff x)) (h #"G -> a -> b")) #"G -> E. x a -> b"
			'(com12 @ eex @ com12 h))
		(theorem F cpO_sliceS ((A S J K class)) #"S = J -> bytes_slice A S K = bytes_slice A J K"
			'(!! out_relCong aux1 aux2 @ aneq2d @ !! exeqd j @ aneq1d @ Lsyl Teqeq1 Taddeq1))
		(theorem F cpO_sliceK ((A S K J class)) #"K = J -> bytes_slice A S K = bytes_slice A S J"
			(with-dummies (aux1 aux2 aux3) '(out_relCong @ aneq1d lit_belowLen)))
		(theorem F cpO_countR ((N R S class)) #"R = S -> (sys_count N R <-> sys_count N S)"
			'(aneqd (aneqd bNatCong word_ltCongL) (oreqd Teqeq1 word_ltCongL)))
		(theorem F cpO_errnoR ((R S class)) #"R = S -> (sys_errno R <-> sys_errno S)"
			(let* ((e '(Lsyl Teqeq1 Taddeq1)))
				`(aneqd (aneqd bNatCong word_ltCongL) (oreqd (oreqd (oreqd (oreqd ,e ,e) ,e) ,e) ,e))))
		(theorem F cpO_respR ((B N R S D class)) #"R = S -> (sys_response B N R D <-> sys_response B N S D)"
			'(aneq2d @ oreqd (aneqd cpO_countR (Lsyl bEq2 cpO_sliceK)) (aneq1d cpO_errnoR)))
		(theorem F cpO_core ((s h a n tr o b z d set) (B class) (bound e x t set))
			#"src_write s h a n tr B z d x t (src_exit o b t) -> n = img_12 /\ B = img_hello -> E. e E. t ((zOp e t tr /\ zEmpty t) /\ (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			(let*
				((w '(Lsyl anl (Lsyl anll anl))) (bh '(Lsyl anr anr)) (n12 '(Lsyl anl anr))
					(resp `(mpbid (Lsyl quote_respCong (Lsyl ,bh anl)) (Lsyl (Lsyl anllr ,w) anl))))
				`(Lsyl (Lsyl exim1 (eximi exim1))
					(eximi
						(Lsyl
							(eximi
								(eex (exp (iand (iand (Lsyl anlr anl) (Lsyl anrl anl)) (iand (mpbid (Lsyl raw_eventCong ,bh) (Lsyl anr ,w)) (exp (sylc out_helloFullReturn (Lsyl ,n12 anl) (mpbid (Lsyl cpO_respR anr) ,resp))))))))
							excom)))))
		(theorem F cpO_evCong ((F B R S D E class) (e set))
			#"R = S /\ D = E -> (sys_writeEvent F B R D e <-> sys_writeEvent F B S E e)"
			'(!! exeqd f @ !! exeqd b @ !! exeqd r @ !! exeqd d @ aneq1d @ aneqd
				(aneq2d @ Lsyl Teqeq2 anl) (Lsyl Teqeq2 anr)))
		(theorem F cpO_witness ((r l e set) (bound z d set))
			#"sys_writeEvent c1 img_hello r l e /\ (r = img_12 -> l = img_hello) -> E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello))"
			(let* ((eq '(iand (Lsyl (bi2i mSetEq) anlr) (Lsyl (bi2i mSetEq) anr))))
				`(Lmpd (La1i lwL_cp)
					(eximd
						(exp
							(Lmpd (La1i lwL_cp)
								(eximd (exp (mpbird (Lsyl (aneqd cpO_evCong (imeqd (Lsyl Teqeq1 anl) (Lsyl Teqeq1 anr))) ,eq) anll)))))))))
		(theorem F cpO_push ((tr r l set) (bound e t z d set))
			#"E. e E. t ((zOp e t tr /\ zEmpty t) /\ (sys_writeEvent c1 img_hello r l e /\ (r = img_12 -> l = img_hello))) -> E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			'(eximi @ eximi @ iand anl @ Lsyl cpO_witness anr))
		(theorem F cpO_evB ((s h set) (bound tr o e t z d set))
			#"quote_run quote_anyHost mz lit_data quote_helloLets quote_helloBody quote_helloExit s h tr o -> E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(let*
					((full '(ax_mp (ax_mp sys_fits12 (ax_mp img_helloSeq sys_fullEq)) Teqcom))
						(slc
							`(mEqTrd (Lsyl quote_sliceCong (Lsyl anl (Lsyl anl (Lsyl anl anl))))
								(mEqTrd (La1i (ax_mp quote_helloImg quote_sliceCong)) (mEqTrd (Lsyl cpO_sliceS anlr) (mEqTrd (Lsyl cpO_sliceK anr) (La1i ,full))))))
						(t4 `(exp (Lsyl cpO_push (sylc cpO_core anr (Lsyl (iand anr ,slc) anl))))))
					`(Lsyl
						(eex
							(eex
								(imp (cpO_exd (exp (sylc (cpO_exd (exp (sylc (cpO_exd (cpO_exd ,t4)) (iand anl anrl) anrr))) (iand anl anrl) anrr))))))
						(bi1i (!! quote_helloRun tr o _ _ _ _ _ _ _ t))))))
		(theorem F cpO_runCong ((Hc M D G L X class) (s h tr u o set))
			#"tr =s u -> (quote_run Hc M D G L X s h tr o <-> quote_run Hc M D G L X s h u o)"
			'(!! exeqd d @ !! exeqd b @ !! exeqd l @ aneq2d quote_runListCong))
		(theorem F cpO_evTr ((u tr set) (bound e t z d set))
			#"u =s tr -> E. e E. t ((zOp e t u /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello))) -> E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			'(eximd @ eximd @ exp @ iand (iand (mpbid (Lsyl opCongP anl) (Lsyl anll anr)) (Lsyl anlr anr))
				(Lsyl anr anr)))
		(theorem F cpO_ev ((s h tr set) (bound o e t z d set))
			#"quote_run quote_anyHost mz lit_data quote_helloLets quote_helloBody quote_helloExit s h tr o -> E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			'(ax_mp lwL_cp @ !! eex aux1 @ exp @ sylc cpO_evTr anl @ Lsyl cpO_evB @ mpbird (Lsyl cpO_runCong anl)
				anr))
		(theorem F cpO_fromRefine ((s h tr bit set) (bound o e t z d set))
			#"quote_val quote_helloLets quote_helloExit quote_tyBit bit /\ E. o (quote_run quote_anyHost mz lit_data quote_helloLets quote_helloBody quote_helloExit s h tr o /\ yExit word_V o bit) -> bit = mz /\ E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			'(iand (Lsyl (mEqTrd (Lsyl Teqcom (ax_mp quote_helloAccepted lw_bitUnique)) (La1i cpH_bit)) anl)
				(Lsyl (eex @ Lsyl cpO_ev anl) anr)))
		(theorem F cpO_main ((s h p r tr bit set) (bound e t z d set))
			#"quote_world lit_data s h -> x_start cp_helloElf p -> x_state cp_helloElf p r -> lw_trun cp_helloElf p r tr bit -> bit = mz /\ E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			'(exp @ exp @ exp @ Lsyl cpO_fromRefine @ imp @ imp @ imp @ ax_mp cp_helloCompile (!! cp_refines aux1)))
		# Every run of the hello ELF from any loaded start makes exactly one write, of the 12 octets `hello world\n` to fd 1, and exits 0; under the full count 12 it delivers exactly those octets
		(theorem F pub cp_helloRuns ((p r tr bit set) (bound e t z d set))
			#"x_start cp_helloElf p -> x_state cp_helloElf p r -> lw_trun cp_helloElf p r tr bit -> bit = mz /\ E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)))"
			'(ax_mp
				(! quote_worldExists mz lit_data quote_helloLets quote_helloBody quote_helloExit p aux1
					quote_helloAccepted) @ eex cpO_main))
		(theorem F cpO_countBoth ((A B C D class)) #"A = C /\ B = D -> (sys_count A B <-> sys_count C D)"
			'(aneqd (aneqd (Lsyl bNatCong anr) (Lsyl word_ltCongL anr))
				(oreqd (bitrd (Lsyl Teqeq1 anr) (Lsyl Teqeq2 anl))
					(bitrd (Lsyl word_ltCongL anr) (Lsyl ordLtCongR anl)))))
		(theorem F cpO_at0 () #"x_at (bytes_one img_12) mz = img_12"
			'(fxRead (ax_mp imgLt12 @ ax_mp imgNat12 bytes_oneSeqC) pZeroNat imgNat12 lit_hitOne))
		(theorem F cpO_host () #"lw_hostOk quote_helloLets quote_helloBody (bytes_one img_12)"
			(with-dummies (aux1)
				(let* ((j0 '(Lsyl lit_zeroIndex (bi1i (ax_mp lwZ_lenHello xBelowBound)))))
					`(ax_gen
						(orld
							(mpbird
								(Lsyl cpO_countBoth (iand (mEqTrd (Lsyl lw_countCong ,j0) (La1i cpH_count)) (mEqTrd (Lsyl x_atCong ,j0) (La1i cpO_at0))))
								(iand (iand (La1i imgNat12) (La1i quote_word12)) (La1i (ax_mp mEqId orl)))))))))
		(theorem F cpO_ev12 ((j e set) (bound b d set))
			#"zEmpty j -> E. b E. d sys_writeEvent c1 b (x_at (bytes_one img_12) j) d e -> E. b E. d sys_writeEvent c1 b img_12 d e"
			'(eximd @ eximd @ exp @ mpbid
				(Lsyl cpO_evCong @ iand (Lsyl (mEqTrd (Lsyl x_atCong mZeroBridge) (La1i cpO_at0)) anl)
					(La1i mEqId)) anr))
		(theorem F cpO_ans0 ((tr set) (bound j l e t b d set))
			#"(zEmpty j /\ l =s tr) /\ lw_answers quote_helloBody (bytes_one img_12) tr -> E. e E. t (zOp e t tr /\ E. b E. d sys_writeEvent c1 b img_12 d e)"
			(let*
				((wb
						'(mpbird (La1i (ax_mp lwZ_lenHello xBelowBound))
							(iand (Lsyl finiteZero anll)
								(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anll)) (La1i (ax_mp pZeroNat ordLtSuccSelf))))))
					(rest '(sylc lw_restZero anll (Lsyl (bi2i mSetEq) anlr))))
				`(Lmpd (Lmpd ,rest (Lmpd ,wb (Lsyl (Lsyl eal eal) anr)))
					(eximd
						(eximd
							(exp
								(iand (mpbid (Lsyl opCongP (Lsyl anlr anl)) (Lsyl anl anr)) (sylc cpO_ev12 (Lsyl anll anl) (Lsyl anr anr)))))))))
		(theorem F cpO_ans ((tr set) (bound e t b d set))
			#"lw_answers quote_helloBody (bytes_one img_12) tr -> E. e E. t (zOp e t tr /\ E. b E. d sys_writeEvent c1 b img_12 d e)"
			'(ax_mp emptySet @ !! eex aux1 @ ax_mp lwL_cp @ !! eex aux2 @ com12 @ exp @ exp cpO_ans0))
		(theorem F cpO_pick ((tr e t e2 t2 set) (bound z d b d2 set))
			#"zOp e2 t2 tr /\ zOp e t tr -> E. b E. d2 sys_writeEvent c1 b img_12 d2 e2 -> E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello)) -> sys_writeEvent c1 img_hello img_12 img_hello e"
			(let*
				((c '(Lsyl anl anl)) (evz '(Lsyl anl anr))
					(z12
						`(Lsyl anlr
							(sylc sys_eventInject ,evz
								(mpbird (Lsyl out_eventEq (Lsyl anl (sylc opInject (Lsyl anr ,c) (Lsyl anl ,c)))) (Lsyl anr anl))))))
				`(cpO_exd
					(cpO_exd
						(exp
							(cpO_exd
								(cpO_exd (exp (mpbid (Lsyl cpO_evCong (iand ,z12 (Lmpd ,z12 (Lsyl anr anr)))) ,evz)))))))))
		(theorem F cpO_combine ((tr set) (bound e t z d e2 t2 b d2 set))
			#"E. e E. t ((zOp e t tr /\ zEmpty t) /\ E. z E. d (sys_writeEvent c1 img_hello z d e /\ (z = img_12 -> d = img_hello))) -> E. e2 E. t2 (zOp e2 t2 tr /\ E. b E. d2 sys_writeEvent c1 b img_12 d2 e2) -> E. e E. t ((zOp e t tr /\ zEmpty t) /\ sys_writeEvent c1 img_hello img_12 img_hello e)"
			'(com12 @ eex @ eex @ eximd @ eximd @ exp @ iand (Lsyl anl anr) @ Lmpd (Lsyl anr anr) @ sylc
				cpO_pick (iand anll (Lsyl anll anr)) anlr))
		# From every loaded start the full-response run exists: one write delivering all 12 octets, then exit
		(theorem F pub cp_helloFull ((p r set) (bound tr bit e t set))
			#"x_start cp_helloElf p -> x_state cp_helloElf p r -> E. tr E. bit (lw_trun cp_helloElf p r tr bit /\ E. e E. t ((zOp e t tr /\ zEmpty t) /\ sys_writeEvent c1 img_hello img_12 img_hello e))"
			'(exp @ Lmpd (Lmpd (La1i cpO_host) @ imp @ ax_mp cp_helloCompile cp_every) @ eximd @ eximd @
				exp @ iand (Lsyl anl anr) @ sylc (!! cpO_combine _ _ aux1 aux2)
				(Lsyl anr @ Lsyl (imp @ imp cp_helloRuns) @ iand anl @ Lsyl anl anr)
				(Lsyl (!! cpO_ans aux3 aux4 aux5 aux6) @ Lsyl anr anr)))))
