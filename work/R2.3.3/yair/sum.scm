# Transpiled once from R2.3.3/yair/sum.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair sum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair sumDefs) F) R2.3.3/yair/sumDefs:)
		(prefix (only (R2.3.3 yair stateCore) F) R2.3.3/yair/stateCore:)
		(prefix (only (R2.3.3 yair progress) F) R2.3.3/yair/progress:)
		(only (R0.2b library logic) foldl)
		(only (R2.3.3 yair slots) ealN pj pjL))
	(export F app2 law item conjL ek hw h5 lay hk one-w rdk arm2pf)
	(begin
		(define F (unit "R2.3.3/yair/sum"))
		(import-unit F R2.3.3/yair/sumDefs:F)
		(import-unit F R2.3.3/yair/stateCore:F)
		(import-unit F R2.3.3/yair/progress:F)
		(define (app2 a b) (if (null? a) b (cons (car a) (app2 (cdr a) b))))
		(define (law k) (define t (if (= k 17) (pjL 17) (pj k)))
			(if (mm1-atom? t) (list t 'hL) (app2 t (list 'hL))))
		(define (item d k) (if (= k 6) (list 'Lsyl (pjL 6) (pjL (- d 2))) (list 'Lsyl (pj k) (pjL (- d 2)))))
		(define (conjL xs) (foldl (cdr xs) (car xs) (lambda (a x) (list 'iand a x))))
		(theorem F sWMem ((V class) (x set)) #"x ec. sW V <-> wW V c64 x"
			'(!! clabE aux1 wWCong))
		(theorem F anyIn ((x set)) #"x ec. yAnyT"
			'(mpbir (!! clabE aux1 biidd) tru))
		(theorem F qMem ((bound b1 b2 r st set) (V class) (x set))
			#"x ec. qRet V <-> yDecA x (sW V) r b1 (yDecA b1 yAnyT st b2 (yNilA b2 T.))"
			'(!! clabE aux1 decACongE))
		(theorem F ldOct ((bound k set) (V class) (st heap p x set))
			#"E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 st heap p k x) -> wW V c8 x"
			(with-dummies (aux1 aux2 aux3) '(!! eex k @ Lsyl (!! eex m @ Lsyl anl anr) anr)))
		(theorem F retEntry ((V class) (acc st b0 b1 e3 set))
			#"wW V c64 acc /\ zEmpty b0 /\ zOp st b0 b1 /\ zOp acc b1 e3 -> e3 ec. qRet V"
			`(sylibr qMem @ Lmpd anr @ !! decAOf aux1 aux2 (Lsyl (bi2i sWMem) ,(pjL 3)) @ exp @ exp @ mpbird
				(Lsyl decACongE anr) @ Lmpd (Lsyl ,(pj 1) ,(pjL 2)) @ !! decAOf aux3 aux4 (La1i anyIn) @ exp @ exp @
				iand (mpbird (Lsyl emptyCong anr) (Lsyl ,(pj 2) ,(pjL 4))) (La1i tru)))
		(theorem F ex2Of ((bound v e set) (a b c set)) #"zOp a b c -> E. v E. e zOp v e c"
			'(!! put v @ exp @ !! put e @ exp @ mpbird (Lsyl opCongA anrl) (mpbird (Lsyl opCongB anl) anrr)))
		(theorem F pub sum_done ((bound o ret acc st set) (V Pc D Ct class))
			#"yCode Pc D ret (qRet V) /\ wW V c64 acc -> sumArm1 o ret acc st -> yGood Pc D Ct o"
			`(!! wpMk0 aux1 @ exp @ !! wpMk aux2 @ exp @ !! wpMk aux3 @ exp @ !! wpJmp c @ exp @ orrd @ Lmpd anr @ Lmpd
				(Lsyl retEntry @ iand (iand (iand (Lsyl anr ,(pjL 4)) ,(pj 3)) ,(pj 2)) ,(pj 1)) @ Lsyl
				codeAt (Lsyl anl ,(pjL 4))))
		(theorem F arm1Good ((bound o ret acc st set) (V Pc D Ct class))
			#"yCode Pc D ret (qRet V) /\ wW V c64 acc -> sumArm1 o ret acc st -> yGood Pc D Ct o"
			'sum_done)
		(define (ek k j) (list 'Lsyl (if (= j 11) (pjL 11) (pj j)) (pjL (* 2 k))))
		(define (hw k)
			(if (= k 1) (list 'Lsyl '(bi2i sWMem) (ek 0 11))
				(if (= k 2) (list 'Lsyl '(bi2i sWMem) (ek 1 10))
					(if (= k 3) (list 'Lsyl '(bi2i sWMem) (ek 2 9))
						(if (= k 4) (list 'Lsyl 'anl (ek 3 7)) '(La1i anyIn))))))
		(define (h5)
			`(exp
				(exp
					(iand (mpbird (Lsyl emptyCong anr) ,(ek 5 6))
						(iand (mpbird (Lmpd ,(pj 7) (Lmpd ,(pj 9) (Lsyl sum_readCong ,(pj 1)))) ,(ek 5 8))
							(mpbird (Lsyl codeCong ,(pj 3)) (Lsyl anr ,(ek 5 7))))))))
		(define-values (lay hk)
			(letrec
				((lay (lambda (k) (list 'Lmpd (ek (- k 1) k) (list 'decAOf (hw k) (hk k)))))
					(hk
						(lambda (k)
							(if (= k 5) (h5)
								(list 'exp (list 'exp (list 'mpbird '(Lsyl decACongE anr) (lay (+ k 1)))))))))
				(values lay hk)))
		# Slot `sum_step`: the recursive jump enters an admitted configuration of `sum`
		(theorem F pub sum_step
			((bound p2 n2 acc2 ret st z0 m1 m2 m3 m4 e2 c set) (V Pc D R class) (heap asum set))
			#"wW V c64 p2 /\ wW V c64 n2 /\ wW V c64 acc2 /\ state_readable V c64 st heap p2 n2 /\ (ret ec. R /\ yCode Pc D ret (qRet V)) /\ zEmpty z0 /\ zOp st z0 m1 /\ zOp ret m1 m2 /\ zOp acc2 m2 m3 /\ zOp n2 m3 m4 /\ zOp p2 m4 e2 /\ zOp asum e2 c -> c ec. sumCA V Pc D R heap asum"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				`(sylibr ctrMem @ iand (Lsyl ex2Of anr) @ !! iald v @ !! iald e @ exp @ iand
					(Lsyl anl @ sylc opInject anr (Lsyl anr anl))
					(mpbird (Lsyl decACongE @ Lsyl anr @ sylc opInject anr (Lsyl anr anl)) (Lsyl ,(lay 1) anl)))))
		(define (one-w k) (list 'Lsyl (list 'eal (list 'anr (law 12))) (pj k)))
		(define (rdk)
			`(Lmpd anr
				(Lmpd (Lsyl ,(pj 1) anl)
					(Lmpd (Lsyl ,(pj 0) anl)
						(Lmpd (Lsyl ,(pj 3) anl) (Lsyl (sum_load ,(law 8)) (Lsyl ,(pj 5) anl)))))))
		(define (arm2pf)
			`(wpRes (mpi (anl ,(law 12)) (!! eximd k (exp (iand anr ,(rdk)))))
				(mpi (anl ,(law 12))
					(Lcom12
						(!! eex u
							(Lcom12
								(exp (Lmpd ,(rdk) (Lmpd anr (Lmpd (Lsyl ,(pj 1) anl) (Lmpd (Lsyl ,(pjL 6) anl) (La1i (sum_loadExists ,(law 7) ,(law 6) ,(law 5) ,(law 4) ,(law 17) ,(law 11))))))))))))
				(exp
					(wpRes (Lsyl ldOct anr) (Lsyl (eal (anl ,(law 0))) (Lsyl ldOct anr))
						(exp
							(wpRes (iand ,(item 4 4) (Lsyl ,(ealN 2 (list 'anr (law 0))) anr))
								(sylc ,(ealN 2 (law 17)) ,(item 4 4) (Lsyl ,(ealN 2 (list 'anr (law 0))) anr))
								(exp (wpRes (La1i tru) (La1i (anl ,(law 12))) (exp (wpRes (iand ,(item 6 6) ,(one-w 0)) (sylc ,(ealN 2 (law 17)) ,(item 6 6) ,(one-w 0)) (exp (wpRes (iand ,(item 7 5) ,(one-w 1)) (sylc ,(ealN 2 (law 15)) ,(item 7 5) ,(one-w 1)) (exp (wpMk0 (exp (wpMk (exp (wpMk (exp (wpMk (exp (wpMk (exp (wpMk (exp (!! wpJmp c (exp (orld (Lsyl ht (Lsyl sum_step ,(conjL (list (list 'Lsyl (ealN 3 (law 16)) (pj 8)) (list 'Lsyl (ealN 3 (law 14)) (pj 7)) (list 'Lsyl (ealN 3 (law 16)) (pj 10)) `(Lmpd ,(pj 7) (Lmpd ,(pj 8) (Lmpd ,(pj 9) (Lmpd ,(item 15 1) (Lmpd ,(item 15 0) (Lsyl (sum_tail ,(law 10) ,(law 9) ,(law 17) ,(law 14) ,(law 12)) ,(item 15 3))))))) (item 15 2) (pj 6) (pj 5) (pj 4) (pj 3) (pj 2) (pj 1) (pj 0)))))))))))))))))))))))))))))))))
		# The loop arm: load, accumulate, recurse
		(theorem F arm2Good
			((bound p n acc ret st o zero c set) (V Pc D Ct R class) (heap asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D R heap asum -> c ec. Ct"))
			#"wW V c64 p /\ wW V c64 n /\ wW V c64 acc /\ state_readable V c64 st heap p n /\ (ret ec. R /\ yCode Pc D ret (qRet V)) /\ wNum V c64 cz zero /\ ~ n =s zero -> sumArm2 V heap asum o p n acc ret st -> yGood Pc D Ct o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (arm2pf)))
		(theorem F sumCoreGood
			((bound p n acc ret st o c set) (V Pc D Ct R class) (heap asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D R heap asum -> c ec. Ct"))
			#"wW V c64 p /\ wW V c64 n /\ wW V c64 acc /\ (state_readable V c64 st heap p n /\ (ret ec. R /\ yCode Pc D ret (qRet V))) -> sumCore V heap asum o p n acc ret st -> yGood Pc D Ct o"
			`(!! wpRes aux1 (La1i tru) (La1i (anl ,(law 13))) @ exp @ !! wpRes aux2
				(iand (Lsyl ,(pj 2) anl) (Lsyl (eal (anr ,(law 13))) anr))
				(La1i (eqRelEx (anl ,(law 2)) (anl ,(law 3)))) @ exp @ wpBr
				(a1d @ Lsyl sum_done @ iand (Lsyl anr @ Lsyl anr @ Lsyl ,(pj 0) ,(pjL 2))
					(Lsyl ,(pj 1) ,(pjL 2)))
				(exp @ Lsyl (arm2Good hL ht)
					,(conjL
						(list (list 'Lsyl (pjL 3) (pjL 3)) (list 'Lsyl (pj 2) (pjL 3))
							(list 'Lsyl (pj 1) (pjL 3)) (list 'Lsyl 'anl (list 'Lsyl (pj 0) (pjL 3)))
							(list 'Lsyl 'anr (list 'Lsyl (pj 0) (pjL 3))) (pj 2)
							(list 'sylc (list 'eqRelNe (law 1)) (pj 0) (pj 1))))) (Lsyl eqRelBool anr)))
		# Block `sum` keeps its contract, by the per-op rules only
		(theorem F sumBlock
			((bound o e c set) (V Pc D Ct R class) (heap asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D R heap asum -> c ec. Ct"))
			#"sumPre V Pc D R heap e -> sumBody V R heap asum e o -> yGood Pc D Ct o"
			`(ax_mp tru @ !! wpDec aux8 aux1 @ exp @ exp @ !! wpDec aux9 aux2 @ exp @ exp @ !! wpDec aux10 aux3 @ exp @ exp @ !! wpDec aux6 aux4 @ exp @ exp @
				!! wpDec aux7 aux5 @ exp @ exp @ wpNil @ exp @ Lsyl (sumCoreGood hL ht) @ iand
				(iand (iand (Lsyl (bi1i sWMem) ,(pj 9)) (Lsyl (bi1i sWMem) ,(pj 7)))
					(Lsyl (bi1i sWMem) ,(pj 5))) (iand anrl (iand ,(pj 3) anrr))))
		(theorem F retBlock ((bound o e set) (V Pc D Ct class) (hL #"sumLaws V"))
			#"e ec. qRet V -> retBody V e o -> yGood Pc D Ct o"
			`(sylbi qMem @ ax_mp tru @ !! wpDec aux1 aux3 @ exp @ exp @ !! wpDec aux2 aux4 @ exp @ exp @ wpNil @ a1d @ !! wpRes aux5
				(La1i tru) (La1i (anl ,(law 3))) (La1i wpExitZero)))
		(theorem F at1Mem ((a v set)) #"v ec. yAt1 a <-> v =s a"
			'(!! clabE aux1 eqeq1))
		(theorem F dMem ((a b v set)) #"v ec. sumD a b <-> v =s a \/ v =s b"
			'(!! clabE aux1 @ bitrd (oreq1d eqeq1) (oreq2d eqeq1)))
		(theorem F hasMono ((bound v set) (D1 D class) (c set) (h #"v ec. D1 -> v ec. D"))
			#"yHas D1 c -> yHas D c"
			'(!! eximi v @ !! eximi e @ anim2 h))
		(theorem F progress_dec
			((bound x r o set) (e set) (W class) (A (wff x r)) (K (wff x r o)) (h #"A -> E. o K"))
			#"yDecA e W x r A -> E. o yDec e W x r K"
			'(Lsyl excom @ Lsyl (!! eximi x excom) @ Lmpd anl @ Lsyl exim @ Lsyl (!! alimi x exim) @ Lsyl
				(!! alimi x @ !! alimi r @ exp @ Lmpd (Lsyl h @ Lmpd anrr (Lmpd anrl anl))
					(Lsyl (!! eximd o ian) anr)) anr))
		(theorem F progress_nil ((bound o set) (e set) (K (wff o)) (h #"E. o K"))
			#"yNilA e T. -> E. o yNil e K"
			'(Lsyl (existsWith h) anl))
		(theorem F sumCoreProgress ((bound o set) (V class) (heap asum p n acc ret st set))
			#"E. o sumCore V heap asum o p n acc ret st"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
				'(progress_res @ progress_res @ progress_branch
					(progress_mk0 @ progress_mk @ progress_mk progress_jump)
					(progress_res @ progress_res @ progress_res @ progress_res @ progress_res @ progress_res @
						progress_mk0 @ progress_mk @ progress_mk @ progress_mk @ progress_mk @ progress_mk
						progress_jump))))
		(theorem F sumBodyProgress ((bound o set) (V R class) (heap asum e set))
			#"sumArgs V R e -> E. o sumBody V R heap asum e o"
			'(!! progress_dec aux6 aux1 _ @ !! progress_dec aux7 aux2 _ @ !! progress_dec aux8 aux3 _ @ !! progress_dec aux9 aux4 _ @ !! progress_dec aux10 aux5 _ @ progress_nil
				sumCoreProgress))
		(theorem F retBodyProgress ((bound o set) (V class) (e set)) #"e ec. qRet V -> E. o retBody V e o"
			'(sylbi (!! qMem aux3 aux4 aux1 aux2) @ progress_dec @ progress_dec @ progress_nil @ !! progress_res _ aux5 progress_exit))
		(theorem F decAForget ((bound x r set) (e set) (W class) (A B (wff x r)) (h #"A -> B"))
			#"yDecA e W x r A -> yDecA e W x r B"
			'(anim2 @ !! alimi x @ !! alimi r @ imim2i @ imim2i h))
		(theorem F sumPreArgs ((V Pc D R class) (heap e set)) #"sumPre V Pc D R heap e -> sumArgs V R e"
			'(!! decAForget aux1 aux3 @ !! decAForget aux2 aux5 @ !! decAForget aux4 aux7 @ !! decAForget aux6 aux10 @ !! decAForget aux8 aux9 @ anim2 (La1i tru)))
		# Module `{sum}`, checked against contracts only: for any program and target class containing its contract
		(theorem F pub sumCheck
			((bound c set) (V Pc D Ct R class) (heap asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D R heap asum -> c ec. Ct"))
			#"yChecksL (sumPA V R heap asum) (yAt1 asum) Pc D (sumCA V Pc D R heap asum) Ct"
			'(!! yCheckWff aux2 aux1 _ aux3 (Lsyl (bi2i at1Mem) anl)
				(Lmpd (Lsyl sumBodyProgress @ Lsyl sumPreArgs anr) (Lsyl (!! eximd o ian) anl))
				(exp @ sylc (sumBlock hL ht) (Lsyl anr anl) (Lsyl anr anr))))
		# Module `{return}` with body `exit 0`
		(theorem F pub retCheck ((V Pc D Ct class) (aret set) (hL #"sumLaws V"))
			#"yChecksL (sumPB V aret) (yAt1 aret) Pc D (sumCB V aret) Ct"
			'(!! yCheckWff aux2 aux1 _ aux3 (Lsyl (bi2i at1Mem) anl)
				(Lmpd (Lsyl retBodyProgress anr) (Lsyl (!! eximd o ian) anl))
				(exp @ sylc (retBlock hL) (Lsyl anr anl) (Lsyl anr anr))))
		(theorem F decANotNil ((bound z t set) (s set) (W class) (K (wff z t)))
			#"yDecA s W z t K -> ~ zEmpty s"
			'(Lsyl (!! eex z @ !! eex t @ Lsyl opNonEmpty anl) anl))
		# The decodings of an entry agree on its tail
		(theorem F sumDeep ((bound y s set) (r a b set) (W class) (K (wff y s)) (h #"K -> ~ zEmpty s"))
			#"yDecA r W y s K -> zOp a b r -> ~ zEmpty b"
			'(exp @ sylc ex2E
				(Lmpd anr @ Lsyl
					(Lcom12 @ !! alimd y @ !! alimd s @ exp @ exp @ mpbid
						(noteqd @ Lsyl emptyCong @ Lsyl anr @ sylc opInject (Lsyl anl anr) anll)
						(Lsyl h @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anl anr) anlr)) (Lsyl anr anl))
				(Lsyl anl anl)))
		(theorem F sumNilAt ((bound y s set) (r a b set) (K (wff y s)))
			#"yDecA r yAnyT y s (yNilA s K) -> zOp a b r -> zEmpty b"
			'(exp @ sylc ex2E
				(Lmpd anr @ Lsyl
					(Lcom12 @ !! alimd y @ !! alimd s @ exp @ exp @ mpbid
						(Lsyl emptyCong @ Lsyl anr @ sylc opInject (Lsyl anl anr) anll)
						(Lsyl anl @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anl anr) anlr)) (Lsyl anr anl))
				(Lsyl anl anl)))
		# A five-cell `sum` entry is no two-cell continuation entry, and conversely
		(theorem F sumPreNotRet ((V Pc D R class) (heap e o set) (G wff))
			#"sumPre V Pc D R heap e -> retBody V e o -> G"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
				'(ax_mp tru @ wpDec @ La1i @ La1i @ La1i @ Lcom12 @ eex @ eex @ exp @ sylc absurd
					(sylc (sumDeep decANotNil) anr (Lsyl anll anl)) (Lsyl anl @ Lsyl anr anl))))
		(theorem F sumRetNotBody ((V R class) (heap asum e o set) (G wff))
			#"e ec. qRet V -> sumBody V R heap asum e o -> G"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				'(sylbi qMem @ ax_mp tru @ wpDec @ La1i @ La1i @ La1i @ Lcom12 @ eex @ eex @ exp @ sylc absurd
					(Lsyl stateDecNotNil (Lsyl anr anl)) (sylc sumNilAt anr (Lsyl anll anl)))))
		(theorem F pickA ((bound v e o set) (V Pc D R class) (heap asum aret set))
			#"v =s asum /\ sumPre V Pc D R heap e -> v =s asum /\ sumBody V (yAt1 aret) heap asum e o \/ v =s aret /\ retBody V e o -> v =s asum /\ sumBody V (yAt1 aret) heap asum e o"
			'(eord idd @ exp @ sylc sumPreNotRet (Lsyl anr anl) (Lsyl anr anr)))
		(theorem F pickB ((bound v e o set) (V class) (heap asum aret set))
			#"v =s aret /\ e ec. qRet V -> v =s asum /\ sumBody V (yAt1 aret) heap asum e o \/ v =s aret /\ retBody V e o -> v =s aret /\ retBody V e o"
			'(eord (exp @ sylc sumRetNotBody (Lsyl anr anl) (Lsyl anr anr)) idd))
		# The two actual jump frame layouts: four visible arguments or one, followed by exactly the world w
		(def F sum_worldArgs ((w set) (dummy e set)) class
			#"{e | e ec. state_arg (state_arg (state_arg (state_arg (state_tail w)))) \/ e ec. state_arg (state_tail w)}")
		(def F sum_world ((w set) (dummy e v set)) class #"yCtr v e (e ec. sum_worldArgs w)")
		(theorem F sumWorldArgsMem ((w e set))
			#"e ec. sum_worldArgs w <-> e ec. state_arg (state_arg (state_arg (state_arg (state_tail w)))) \/ e ec. state_arg (state_tail w)"
			'(!! clabE aux1 @ bitrd (oreq1d clCong) (oreq2d clCong)))
		(theorem F sumWorldFrame ((w a e c set)) #"e ec. sum_worldArgs w -> zOp a e c -> c ec. sum_world w"
			'(exp @ sylibr ctrMem @ iand (Lsyl ex2Of anr) @ !! iald v @ !! iald r @ exp @ mpbird
				(Lsyl clCong @ Lsyl anr @ sylc opInject anr anlr) anll))
		(theorem F sumWorldJump ((w a e o b set))
			#"e ec. sum_worldArgs w -> yJmp o a e -> yJc o b -> b ec. sum_world w"
			'(Lcom12 @ !! eex c @ Lcom12 @ exp @ exp @ mpbid
				(Lsyl clCong @ sylc yJcInj (Lsyl anrr anl) anr) (sylc sumWorldFrame anll (Lsyl anrl anl))))
		(theorem F sumWorldLoop ((V class) (w heap asum o p n acc ret st b set))
			#"st =s w -> sumCore V heap asum o p n acc ret st -> yJc o b -> b ec. sum_world w"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
				'(stateRes @ stateRes @ stateBr
					(stateMkTail @ stateMkArg @ Lsyl sumWorldJump @ sylibr sumWorldArgsMem orr)
					(stateRes @ stateRes @ stateRes @ stateRes @ stateRes @ stateRes @ stateMkTail @
						stateMkArg @ stateMkArg @ stateMkArg @ stateMkArg @ Lsyl sumWorldJump @ sylibr
						sumWorldArgsMem orl))))
		(theorem F sumWorldBody ((V R class) (w heap asum e o b set))
			#"e ec. sum_worldArgs w -> sumBody V R heap asum e o -> yJc o b -> b ec. sum_world w"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
				'(sylbi sumWorldArgsMem @ eori
					(stateDecArg @ stateDecArg @ stateDecArg @ stateDecArg @ stateDecTail @ Lcom12 @ Lsyl
						(Lcom12 sumWorldLoop) anr) (stateDecArg stateShort))))
		(theorem F sumExitNoJump ((o r b set)) #"yX o r -> ~ yJc o b"
			'(!! eex w @ imp @ Lcom12 @ !! eex t @ exp @ sylc tagNotJc anr anlr))
		(theorem F sumWorldRet ((V class) (w e o b set)) #"retBody V e o -> yJc o b -> b ec. sum_world w"
			'(!! eex r @ !! eex b1 @ Lsyl
				(!! eex st @ !! eex b2 @ Lsyl
					(Lsyl
						(ax_mp tru @ !! stateRes aux1 @ stateBr (La1i @ Lsyl absurd sumExitNoJump)
							(La1i @ Lsyl absurd sumExitNoJump)) anr) anr) anr))
		(theorem F sumWorldAEntry ((bound w set) (V Pc D R class) (heap e set))
			#"sumPre V Pc D R heap e -> E. w e ec. sum_worldArgs w"
			'(Lsyl (!! eximi w @ sylibr sumWorldArgsMem orl)
				(!! stateArgWitness aux1 aux3 _ @ !! stateArgWitness aux2 aux5 _ @ !! stateArgWitness aux4 aux7 _ @ !! stateArgWitness aux6 aux10 _ (!! stateTailWitness aux8 aux9))))
		(theorem F sumWorldBEntry ((bound w set) (V class) (e set))
			#"e ec. qRet V -> E. w e ec. sum_worldArgs w"
			'(sylbi (!! qMem aux4 aux3 aux1 aux2) @ Lsyl (!! eximi w @ sylibr sumWorldArgsMem orr)
				(stateArgWitness stateTailWitness)))
		(theorem F sumWorldAdmission
			((bound v e w set) (C (wff v e)) (c set) (h #"C -> E. w e ec. sum_worldArgs w"))
			#"c ec. yCtr v e C -> E. w c ec. sum_world w"
			'(stateCtrWitness @ Lcom12 @ Lsyl (Lcom12 @ !! eximd w @ Lcom12 sumWorldFrame) h))
		(theorem F pub sum_hasWorld ((bound w set) (V class) (heap asum aret c set))
			#"c ec. sumC V heap asum aret -> E. w c ec. sum_world w"
			'(sylbi (!! uMem aux1) @ eori (!! sumWorldAdmission aux2 aux3 _ @ Lsyl sumWorldAEntry anr)
				(!! sumWorldAdmission aux4 aux5 _ @ Lsyl sumWorldBEntry anr)))
		(theorem F sumLocalCheck ((V class) (heap asum aret set) (hL #"sumLaws V"))
			#"yChecksL (sumPA V (yAt1 aret) heap asum) (yAt1 asum) (sumPc V heap asum aret) (sumD asum aret) (sumCA V (sumPc V heap asum aret) (sumD asum aret) (yAt1 aret) heap asum) (sumCA V (sumPc V heap asum aret) (sumD asum aret) (yAt1 aret) heap asum)"
			'(!! sumCheck aux1 hL Lid))
		# Every jump reachable from a frame with world w still carries that very world
		(theorem F pub sum_stateSafe ((V class) (w heap asum aret set) (hL #"sumLaws V"))
			#"state_safe (sumPc V heap asum aret) (sumD asum aret) (sumC V heap asum aret) (sum_world w)"
			'(!! state_link aux8 aux9 aux10 aux4 aux6 aux1 aux11 aux2 aux3 (sumLocalCheck hL) (retCheck hL) (yRunAgreeC pickA) (yRunAgreeC pickB)
				(yRunAgree (La1i orl)) (yRunAgree (La1i orr))
				(!! hasMono aux5 @ Lsyl (bi2i dMem) @ Lsyl orl (bi1i at1Mem))
				(!! hasMono aux7 @ Lsyl (bi2i dMem) @ Lsyl orr (bi1i at1Mem)) orl orr Lid
				(Lcom12 @ Lsyl (Lcom12 sumWorldBody) anr) (La1i @ Lsyl sumWorldRet anr)))
		# The linked `sum` program is safe: every admitted entry of `sum` or of its continuation reaches no UB
		(theorem F pub sumSafe ((V class) (heap asum aret set) (hL #"sumLaws V"))
			#"ySafe (sumPc V heap asum aret) (sumD asum aret) (sumC V heap asum aret)"
			(with-dummies (aux1 aux2) '(anl (! sum_stateSafe V heap heap asum aret hL))))
		# Hence the continuation address is a code pointer for one-result entries, as `sum`'s `pre` asks
		(theorem F pub sumRetCode ((V class) (heap asum aret set) (hL #"sumLaws V"))
			#"yCode (sumPc V heap asum aret) (sumD asum aret) aret (qRet V)"
			'(!! yCodeOf aux1 aux3 (sumSafe hL) (mpbir dMem (orr eqid)) @ exp @ sylibr (!! uMem aux2) @ orrd @ sylibr ctrMem @
				iand (Lsyl ex2Of anr) @ !! iald v @ !! iald e @ exp @ iand
				(Lsyl anl @ sylc opInject anr (Lsyl anr anl))
				(mpbird (Lsyl clCong @ Lsyl anr @ sylc opInject anr (Lsyl anr anl)) (Lsyl anl anl))))
		# Non-vacuity: with the further law `~ d < 0`, `sum` has an admitted entry (`p = n = acc = 0`, zero-length span)
		(def F wLawLtZero ((V N class) (dummy d z set)) wff #"A. d A. z (wNum V N cz z -> ~ wLt V N d z)")
		(theorem F rdZero ((bound z set) (V N class) (st p set) (hz #"wLawLtZero V N"))
			#"wNum V N cz z -> yReadable V N st p z"
			`(!! iald q @ exp @ Lmpd (Lsyl anr anr) @ Lcom12 @ !! eex d @ Lcom12 @ exp @ sylc absurd
				(Lsyl ,(ealN 2 'hz) (Lsyl anl anl)) (Lsyl anr anr)))
		(theorem F witnessIn
			((bound p n acc r st z0 m1 m2 m3 m4 e c set) (V class) (heap asum aret set) (hL #"sumLaws V")
				(hz #"wLawLtZero V c64"))
			#"wNum V c64 cz p /\ wNum V c64 cz n /\ wNum V c64 cz acc /\ r =s aret /\ zEmpty z0 /\ state_mem st heap z0 /\ zOp st z0 m1 /\ zOp r m1 m2 /\ zOp acc m2 m3 /\ zOp n m3 m4 /\ zOp p m4 e /\ zOp asum e c -> c ec. sumCA V (sumPc V heap asum aret) (sumD asum aret) (yAt1 aret) heap asum"
			`(Lsyl sum_step
				,(conjL
					(list (list 'Lsyl (list 'eal (list 'anr (law 13))) (pjL 11))
						(list 'Lsyl (list 'eal (list 'anr (law 13))) (pj 10))
						(list 'Lsyl (list 'eal (list 'anr (law 13))) (pj 9))
						`(sylc sum_readOf ,(pj 6) (Lsyl (rdZero hz) ,(pj 10)))
						`(iand (Lsyl (bi2i at1Mem) ,(pj 8))
							(mpbird (Lsyl codeCong ,(pj 8)) (La1i (sumRetCode hL)))) (pj 7) (pj 5) (pj 4)
						(pj 3) (pj 2) (pj 1) (pj 0)))))
		(theorem F pub sumNonvac
			((bound c set) (V class) (heap asum aret set) (hL #"sumLaws V") (hz #"wLawLtZero V c64"))
			#"E. c c ec. sumCA V (sumPc V heap asum aret) (sumD asum aret) (yAt1 aret) heap asum"
			`(ax_mp (anl ,(law 13)) @ !! eex p @ Lmpd (La1i (anl ,(law 13))) @ Lcom12 @ !! eex n @ Lcom12
				@ exp @ Lmpd (La1i (anl ,(law 13))) @ Lcom12 @ !! eex acc @ Lcom12 @ exp @ Lmpd
				(La1i (!! ax_6 r)) @ Lcom12 @ !! eex r @ Lcom12 @ exp @ Lmpd (La1i (!! emptySet z0)) @
				Lcom12 @ !! eex z0 @ Lcom12 @ exp @ Lmpd (La1i (!! state_memExists st)) @ Lcom12 @ !! eex
				st @ Lcom12 @ exp @ Lmpd (La1i (!! orderedPairExists m1)) @ Lcom12 @ !! eex m1 @ Lcom12 @
				exp @ Lmpd (La1i (!! orderedPairExists m2)) @ Lcom12 @ !! eex m2 @ Lcom12 @ exp @ Lmpd
				(La1i (!! orderedPairExists m3)) @ Lcom12 @ !! eex m3 @ Lcom12 @ exp @ Lmpd
				(La1i (!! orderedPairExists m4)) @ Lcom12 @ !! eex m4 @ Lcom12 @ exp @ Lmpd
				(La1i (!! orderedPairExists e)) @ Lcom12 @ !! eex e @ Lcom12 @ exp @ Lmpd
				(La1i (!! orderedPairExists c)) @ !! eximd c @ exp @ witnessIn hL hz))))
