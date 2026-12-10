# Transpiled from yair/sum.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (r111 yair sum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (r111 yair int) F) yair/int:)
		(only (base R0.2b library logic) foldl)
		(only (r111 yair slots) ealN pj pjL))
	(export F app2 law item conjL ek hw h5 lay hk one-w rdk arm2pf)
	(begin
		(define F (unit "yair/sum.mm1"))
		(import-unit F yair/int:F)
		# The `sum` example of YAIR.md with its `exit 0` continuation
		(def F sW ((V class)) class #"wWc V c64")
		# Entries of the continuation: one `(bv 64)` result and the memory
		(def F qRet ((V class) (dummy b1 b2 e h r set)) class
			#"{e | yDecA e (sW V) r b1 (yDecA b1 yAnyT h b2 (yNilA b2 T.))}")
		# `pre` of `sum`: parameters `p n acc ret heap`
		(def F sumPre ((V Pc D class) (e set) (dummy a1 a2 a3 a4 a5 acc h n p ret set)) wff
			#"yDecA e (sW V) p a1 (yDecA a1 (sW V) n a2 (yDecA a2 (sW V) acc a3 (yDecA a3 yAnyT ret a4 (yDecA a4 yAnyT h a5 (yNilA a5 (yReadable V c64 h p n /\ yCode Pc D ret (qRet V)))))))")
		(def F sumArm1 ((o ret acc h set) (dummy b0 b1 e3 set)) wff
			#"yMk0 b0 (yMk h b0 b1 (yMk acc b1 e3 (yJmp o ret e3)))")
		(def F sumArm2 ((V class) (asum o p n acc ret h set) (dummy acc2 e2 m1 m2 m3 m4 n2 one p2 wide x z0 set)) wff
			#"yLoad V c64 c8 c1 o h p x (iZext V c8 c64 o x wide (iAdd V c64 o acc wide acc2 (yConst V c64 c1 o one (iAdd V c64 o p one p2 (iSub V c64 o n one n2 (yMk0 z0 (yMk h z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2))))))))))))")
		(def F sumCore ((V class) (asum o p n acc ret h set) (dummy done zero set)) wff
			#"yConst V c64 cz o zero (iEq V c64 o n zero done (yBr V o done (sumArm1 o ret acc h) (sumArm2 V asum o p n acc ret h)))")
		(def F sumBody ((V class) (asum e o set) (dummy a1 a2 a3 a4 a5 acc h n p ret set)) wff
			#"yDec o e (sW V) p a1 (yDec o a1 (sW V) n a2 (yDec o a2 (sW V) acc a3 (yDec o a3 yAnyT ret a4 (yDec o a4 yAnyT h a5 (yNil o a5 (sumCore V asum o p n acc ret h))))))")
		(def F retBody ((V class) (e o set) (dummy b1 b2 h r z set)) wff
			#"yDec o e (sW V) r b1 (yDec o b1 yAnyT h b2 (yNil o b2 (yConst V c1 cz o z (yExit o z))))")
		(def F sumPc ((V class) (asum aret set) (dummy e o v set)) class
			#"yProg v e o (v =s asum /\ sumBody V asum e o \/ v =s aret /\ retBody V e o)")
		(def F sumD ((asum aret set) (dummy z set)) class #"{z | z =s asum \/ z =s aret}")
		(def F yAt1 ((a set) (dummy z set)) class #"{z | z =s a}")
		(def F sumPA ((V class) (asum set) (dummy e o v set)) class
			#"yProg v e o (v =s asum /\ sumBody V asum e o)")
		(def F sumPB ((V class) (aret set) (dummy e o v set)) class
			#"yProg v e o (v =s aret /\ retBody V e o)")
		(def F sumCA ((V Pc D class) (asum set) (dummy e v set)) class
			#"yCtr v e (v =s asum /\ sumPre V Pc D e)")
		(def F sumCB ((V class) (aret set) (dummy e v set)) class #"yCtr v e (v =s aret /\ e ec. qRet V)")
		(def F sumC ((V class) (asum aret set) (dummy z set)) class
			#"{z | z ec. sumCA V (sumPc V asum aret) (sumD asum aret) asum \/ z ec. sumCB V aret}")
		# The word laws the proof uses, for widths 64, 8 and 1
		(def F sumLaws ((V class)) wff
			#"wLawAddT V c64 /\ wLawAddW V c64 /\ wLawSubT V c64 /\ wLawSubW V c64 /\ wLawNum V c64 cz /\ wLawNum V c64 c1 /\ wLawLtW V c64 /\ wLawSucc V c64 /\ wLawPred V c64 /\ wLawLtOne V c64 /\ wLawSelf V c64 /\ wLawZeroLtOne V c64 /\ wLawOff0 V c64 /\ wLawByte0 V c64 c8 /\ wLawNum V c1 cz /\ wLawNum V c1 c1 /\ wLawBool V /\ wLawZx V c8 c64")
		(define (app2 a b) (if (null? a) b (cons (car a) (app2 (cdr a) b))))
		(define (law k) (define t (if (= k 17) (pjL 17) (pj k)))
			(if (symbol? t) (list t 'hL) (app2 t (list 'hL))))
		(define (item d k) (if (= k 6) (list 'Lsyl (pjL 6) (pjL (- d 2))) (list 'Lsyl (pj k) (pjL (- d 2)))))
		(define (conjL xs) (foldl (cdr xs) (car xs) (lambda (a x) (list 'iand a x))))
		(theorem F sWMem ((V class) (x set)) #"x ec. sW V <-> wW V c64 x"
			(fresh '(clabE wWCong)))
		(theorem F anyIn ((x set)) #"x ec. yAnyT"
			(fresh '(mpbir (clabE biidd) tru)))
		(theorem F qMem ((bound b1 b2 h r set) (V class) (x set))
			#"x ec. qRet V <-> yDecA x (sW V) r b1 (yDecA b1 yAnyT h b2 (yNilA b2 T.))"
			(fresh '(clabE decACongE)))
		(theorem F ldOct ((bound k set) (V class) (h p x set))
			#"E. k (wNum V c64 c1 k /\ yLoadV V c64 c8 h p k x) -> wW V c8 x"
			(fresh '(!! eex k @ Lsyl anl anr)))
		(theorem F retEntry ((V class) (acc h b0 b1 e3 set))
			#"wW V c64 acc /\ zEmpty b0 /\ zOp h b0 b1 /\ zOp acc b1 e3 -> e3 ec. qRet V"
			(fresh
				`(sylibr qMem @ Lmpd anr @ decAOf (Lsyl (bi2i sWMem) ,(pjL 3)) @ exp @ exp @ mpbird
					(Lsyl decACongE anr) @ Lmpd (Lsyl ,(pj 1) ,(pjL 2)) @ decAOf (La1i anyIn) @ exp @ exp @
					iand (mpbird (Lsyl emptyCong anr) (Lsyl ,(pj 2) ,(pjL 4))) (La1i tru))))
		(theorem F ex2Of ((bound v e set) (a b c set)) #"zOp a b c -> E. v E. e zOp v e c"
			'(!! put v @ exp @ !! put e @ exp @ mpbird (Lsyl opCongA anrl) (mpbird (Lsyl opCongB anl) anrr)))
		(theorem F arm1Good ((bound o ret acc h set) (V Pc D Ct class))
			#"yCode Pc D ret (qRet V) /\ wW V c64 acc -> sumArm1 o ret acc h -> yGood Pc D Ct o"
			(fresh
				`(wpMk0 @ exp @ wpMk @ exp @ wpMk @ exp @ !! wpJmp c @ exp @ orrd @ Lmpd anr @ Lmpd
					(Lsyl retEntry @ iand (iand (iand (Lsyl anr ,(pjL 4)) ,(pj 3)) ,(pj 2)) ,(pj 1)) @ Lsyl
					codeAt (Lsyl anl ,(pjL 4)))))
		(define (ek k j) (list 'Lsyl (if (= j 11) (pjL 11) (pj j)) (pjL (* 2 k))))
		(define (hw k)
			(if (= k 1) (list 'Lsyl '(bi2i sWMem) (ek 0 11))
				(if (= k 2) (list 'Lsyl '(bi2i sWMem) (ek 1 10))
					(if (= k 3) (list 'Lsyl '(bi2i sWMem) (ek 2 9)) '(La1i anyIn)))))
		(define (h5)
			`(exp
				(exp
					(iand (mpbird (Lsyl emptyCong anr) ,(ek 5 6))
						(iand (mpbird (Lmpd ,(pj 7) (Lmpd ,(pj 9) (Lsyl readCong ,(pj 1)))) ,(ek 5 8))
							(mpbird (Lsyl codeCong ,(pj 3)) ,(ek 5 7)))))))
		(define-values (lay hk)
			(letrec
				((lay (lambda (k) (list 'Lmpd (ek (- k 1) k) (list 'decAOf (hw k) (hk k)))))
					(hk
						(lambda (k)
							(if (= k 5) (h5)
								(list 'exp (list 'exp (list 'mpbird '(Lsyl decACongE anr) (lay (+ k 1)))))))))
				(values lay hk)))
		# Slot `sum-step`: the recursive jump enters an admitted configuration of `sum`
		(theorem F stepEntry ((bound p2 n2 acc2 ret h z0 m1 m2 m3 m4 e2 c set) (V Pc D class) (asum set))
			#"wW V c64 p2 /\ wW V c64 n2 /\ wW V c64 acc2 /\ yReadable V c64 h p2 n2 /\ yCode Pc D ret (qRet V) /\ zEmpty z0 /\ zOp h z0 m1 /\ zOp ret m1 m2 /\ zOp acc2 m2 m3 /\ zOp n2 m3 m4 /\ zOp p2 m4 e2 /\ zOp asum e2 c -> c ec. sumCA V Pc D asum"
			(fresh
				`(sylibr ctrMem @ iand (Lsyl ex2Of anr) @ !! iald v @ !! iald e @ exp @ iand
					(Lsyl anl @ sylc opInject anr (Lsyl anr anl))
					(mpbird (Lsyl decACongE @ Lsyl anr @ sylc opInject anr (Lsyl anr anl)) (Lsyl ,(lay 1) anl)))))
		(define (one-w k) (list 'Lsyl (list 'eal (list 'anr (law 12))) (pj k)))
		(define (rdk)
			`(Lmpd anr
				(Lmpd (Lsyl ,(pj 1) anl)
					(Lmpd (Lsyl ,(pj 0) anl)
						(Lmpd (Lsyl ,(pj 3) anl) (Lsyl (rdHead ,(law 8)) (Lsyl ,(pj 5) anl)))))))
		(define (arm2pf)
			`(wpRes (mpi (anl ,(law 12)) (!! eximd k (exp (iand anr ,(rdk)))))
				(mpi (anl ,(law 12))
					(Lcom12
						(!! eex u
							(Lcom12
								(exp
									(Lmpd ,(rdk)
										(Lmpd anr
											(Lmpd (Lsyl ,(pj 1) anl)
												(Lmpd (Lsyl ,(pjL 6) anl)
													(La1i
														(ld1Exists ,(law 7) ,(law 6) ,(law 5) ,(law 4)
															,(law 17) ,(law 11))))))))))))
				(exp
					(wpRes (Lsyl ldOct anr) (Lsyl (eal (anl ,(law 0))) (Lsyl ldOct anr))
						(exp
							(wpRes (iand ,(item 4 4) (Lsyl ,(ealN 2 (list 'anr (law 0))) anr))
								(sylc ,(ealN 2 (law 17)) ,(item 4 4) (Lsyl ,(ealN 2 (list 'anr (law 0))) anr))
								(exp
									(wpRes (La1i tru) (La1i (anl ,(law 12)))
										(exp
											(wpRes (iand ,(item 6 6) ,(one-w 0))
												(sylc ,(ealN 2 (law 17)) ,(item 6 6) ,(one-w 0))
												(exp
													(wpRes (iand ,(item 7 5) ,(one-w 1))
														(sylc ,(ealN 2 (law 15)) ,(item 7 5) ,(one-w 1))
														(exp
															(wpMk0
																(exp
																	(wpMk
																		(exp
																			(wpMk
																				(exp
																					(wpMk
																						(exp
																							(wpMk
																								(exp
																									(wpMk
																										(exp
																											(!!
																												wpJmp
																												c
																												(exp
																													(orld
																														(Lsyl
																															ht
																															(Lsyl
																																stepEntry
																																,(conjL
																																	(list
																																		(list
																																			'Lsyl
																																			(ealN
																																				3
																																				(law
																																					16))
																																			(pj
																																				8))
																																		(list
																																			'Lsyl
																																			(ealN
																																				3
																																				(law
																																					14))
																																			(pj
																																				7))
																																		(list
																																			'Lsyl
																																			(ealN
																																				3
																																				(law
																																					16))
																																			(pj
																																				10))
																																		`(Lmpd
																																			,(pj
																																				7)
																																			(Lmpd
																																				,(pj
																																					8)
																																				(Lmpd
																																					,(pj
																																						9)
																																					(Lmpd
																																						,(item
																																							15
																																							1)
																																						(Lmpd
																																							,(item
																																								15
																																								0)
																																							(Lsyl
																																								(rdStep
																																									,(law
																																										10)
																																									,(law
																																										9)
																																									,(law
																																										17)
																																									,(law
																																										14)
																																									,(law
																																										12))
																																								,(item
																																									15
																																									3)))))))
																																		(item
																																			15
																																			2)
																																		(pj
																																			6)
																																		(pj
																																			5)
																																		(pj
																																			4)
																																		(pj
																																			3)
																																		(pj
																																			2)
																																		(pj
																																			1)
																																		(pj
																																			0)))))))))))))))))))))))))))))))))
		# The loop arm: load, accumulate, recurse
		(theorem F arm2Good
			((bound p n acc ret h o zero c set) (V Pc D Ct class) (asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D asum -> c ec. Ct"))
			#"wW V c64 p /\ wW V c64 n /\ wW V c64 acc /\ yReadable V c64 h p n /\ yCode Pc D ret (qRet V) /\ wNum V c64 cz zero /\ ~ n =s zero -> sumArm2 V asum o p n acc ret h -> yGood Pc D Ct o"
			(fresh (arm2pf)))
		(theorem F sumCoreGood
			((bound p n acc ret h o c set) (V Pc D Ct class) (asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D asum -> c ec. Ct"))
			#"wW V c64 p /\ wW V c64 n /\ wW V c64 acc /\ (yReadable V c64 h p n /\ yCode Pc D ret (qRet V)) -> sumCore V asum o p n acc ret h -> yGood Pc D Ct o"
			(fresh
				`(wpRes (La1i tru) (La1i (anl ,(law 13))) @ exp @ wpRes
					(iand (Lsyl ,(pj 2) anl) (Lsyl (eal (anr ,(law 13))) anr))
					(La1i (eqRelEx (anl ,(law 2)) (anl ,(law 3)))) @ exp @ wpBr
					(a1d @ Lsyl arm1Good @ iand (Lsyl anr @ Lsyl ,(pj 0) ,(pjL 2)) (Lsyl ,(pj 1) ,(pjL 2)))
					(exp @ Lsyl (arm2Good hL ht)
						,(conjL
							(list (list 'Lsyl (pjL 3) (pjL 3)) (list 'Lsyl (pj 2) (pjL 3))
								(list 'Lsyl (pj 1) (pjL 3)) (list 'Lsyl 'anl (list 'Lsyl (pj 0) (pjL 3)))
								(list 'Lsyl 'anr (list 'Lsyl (pj 0) (pjL 3))) (pj 2)
								(list 'sylc (list 'eqRelNe (law 1)) (pj 0) (pj 1))))) (Lsyl eqRelBool anr))))
		# Block `sum` keeps its contract, by the per-op rules only
		(theorem F sumBlock
			((bound o e c set) (V Pc D Ct class) (asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D asum -> c ec. Ct"))
			#"sumPre V Pc D e -> sumBody V asum e o -> yGood Pc D Ct o"
			(fresh
				`(ax_mp tru @ wpDec @ exp @ exp @ wpDec @ exp @ exp @ wpDec @ exp @ exp @ wpDec @ exp @ exp @
					wpDec @ exp @ exp @ wpNil @ exp @ Lsyl (sumCoreGood hL ht) @ iand
					(iand (iand (Lsyl (bi1i sWMem) ,(pj 9)) (Lsyl (bi1i sWMem) ,(pj 7)))
						(Lsyl (bi1i sWMem) ,(pj 5))) anr)))
		(theorem F retBlock ((bound o e set) (V Pc D Ct class) (hL #"sumLaws V"))
			#"e ec. qRet V -> retBody V e o -> yGood Pc D Ct o"
			(fresh
				`(sylbi qMem @ ax_mp tru @ wpDec @ exp @ exp @ wpDec @ exp @ exp @ wpNil @ a1d @ wpRes
					(La1i tru) (La1i (anl ,(law 3))) (a1d wpExit))))
		(theorem F at1Mem ((a v set)) #"v ec. yAt1 a <-> v =s a"
			(fresh '(clabE eqeq1)))
		(theorem F dMem ((a b v set)) #"v ec. sumD a b <-> v =s a \/ v =s b"
			(fresh '(clabE @ bitrd (oreq1d eqeq1) (oreq2d eqeq1))))
		(theorem F hasMono ((bound v set) (D1 D class) (c set) (h #"v ec. D1 -> v ec. D"))
			#"yHas D1 c -> yHas D c"
			'(!! eximi v @ !! eximi e @ anim2 h))
		# Module `{sum}`, checked against contracts only: for any program and target class containing its contract
		(theorem F pub sumCheck
			((bound c set) (V Pc D Ct class) (asum set) (hL #"sumLaws V")
				(ht #"c ec. sumCA V Pc D asum -> c ec. Ct"))
			#"yChecksL (sumPA V asum) (yAt1 asum) Pc D (sumCA V Pc D asum) Ct"
			(fresh
				'(yCheckWff (Lsyl (bi2i at1Mem) anl)
					(exp @ sylc (sumBlock hL ht) (Lsyl anr anl) (Lsyl anr anr)))))
		# Module `{return}` with body `exit 0`
		(theorem F pub retCheck ((V Pc D Ct class) (aret set) (hL #"sumLaws V"))
			#"yChecksL (sumPB V aret) (yAt1 aret) Pc D (sumCB V aret) Ct"
			(fresh
				'(yCheckWff (Lsyl (bi2i at1Mem) anl) (exp @ sylc (retBlock hL) (Lsyl anr anl) (Lsyl anr anr)))))
		(theorem F pickA ((bound v e o set) (V class) (asum aret set) (hne #"~ asum =s aret"))
			#"v ec. yAt1 asum -> v =s asum /\ sumBody V asum e o \/ v =s aret /\ retBody V e o -> v =s asum /\ sumBody V asum e o"
			'(Lsyl (eord idd @ exp @ sylc absurd (La1i hne) (sylc eqtr3 anl (Lsyl anl anr))) (bi1i at1Mem)))
		(theorem F pickB ((bound v e o set) (V class) (asum aret set) (hne #"~ asum =s aret"))
			#"v ec. yAt1 aret -> v =s asum /\ sumBody V asum e o \/ v =s aret /\ retBody V e o -> v =s aret /\ retBody V e o"
			'(Lsyl (eord (exp @ sylc absurd (La1i hne) (sylc eqtr3 (Lsyl anl anr) anl)) idd) (bi1i at1Mem)))
		# The linked `sum` program is safe: every admitted entry of `sum` or of its continuation reaches no UB
		(theorem F pub sumSafe ((V class) (asum aret set) (hL #"sumLaws V") (hne #"~ asum =s aret"))
			#"ySafe (sumPc V asum aret) (sumD asum aret) (sumC V asum aret)"
			(fresh
				'(yLink (sumCheck hL Lid) (retCheck hL) (yRunAgree (pickA hne)) (yRunAgree (pickB hne))
					(hasMono @ Lsyl (bi2i dMem) @ Lsyl orl (bi1i at1Mem))
					(hasMono @ Lsyl (bi2i dMem) @ Lsyl orr (bi1i at1Mem)) orl orr)))
		# Hence the continuation address is a code pointer for one-result entries, as `sum`'s `pre` asks
		(theorem F pub sumRetCode ((V class) (asum aret set) (hL #"sumLaws V") (hne #"~ asum =s aret"))
			#"yCode (sumPc V asum aret) (sumD asum aret) aret (qRet V)"
			(fresh
				'(yCodeOf (sumSafe hL hne) (mpbir dMem (orr eqid)) @ exp @ sylibr uMem @ orrd @ sylibr ctrMem
					@ iand (Lsyl ex2Of anr) @ !! iald v @ !! iald e @ exp @ iand
					(Lsyl anl @ sylc opInject anr (Lsyl anr anl))
					(mpbird (Lsyl clCong @ Lsyl anr @ sylc opInject anr (Lsyl anr anl)) (Lsyl anl anl)))))
		# Non-vacuity: with the further law `~ d < 0`, `sum` has an admitted entry (`p = n = acc = 0`, empty memory)
		(def F wLawLtZero ((V N class) (dummy d z set)) wff #"A. d A. z (wNum V N cz z -> ~ wLt V N d z)")
		(theorem F rdZero ((bound z set) (V N class) (h p set) (hz #"wLawLtZero V N"))
			#"wNum V N cz z -> yReadable V N h p z"
			(fresh
				`(!! iald q @ exp @ Lmpd (Lsyl anr anr) @ Lcom12 @ !! eex d @ Lcom12 @ exp @ sylc absurd
					(Lsyl ,(ealN 2 'hz) (Lsyl anl anl)) (Lsyl anr anr))))
		(theorem F witnessIn
			((bound p n acc r h z0 m1 m2 m3 m4 e c set) (V class) (asum aret set) (hL #"sumLaws V")
				(hne #"~ asum =s aret") (hz #"wLawLtZero V c64"))
			#"wNum V c64 cz p /\ wNum V c64 cz n /\ wNum V c64 cz acc /\ r =s aret /\ zEmpty z0 /\ zOp h z0 m1 /\ zOp r m1 m2 /\ zOp acc m2 m3 /\ zOp n m3 m4 /\ zOp p m4 e /\ zOp asum e c -> c ec. sumCA V (sumPc V asum aret) (sumD asum aret) asum"
			(fresh
				`(Lsyl stepEntry
					,(conjL
						(list (list 'Lsyl (list 'eal (list 'anr (law 13))) (pjL 10))
							(list 'Lsyl (list 'eal (list 'anr (law 13))) (pj 9))
							(list 'Lsyl (list 'eal (list 'anr (law 13))) (pj 8))
							(list 'Lsyl '(rdZero hz) (pj 9))
							`(mpbird (Lsyl codeCong ,(pj 7)) (La1i (sumRetCode hL hne))) (pj 6) (pj 5) (pj 4)
							(pj 3) (pj 2) (pj 1) (pj 0))))))
		(theorem F pub sumNonvac
			((bound c set) (V class) (asum aret set) (hL #"sumLaws V") (hne #"~ asum =s aret")
				(hz #"wLawLtZero V c64"))
			#"E. c c ec. sumCA V (sumPc V asum aret) (sumD asum aret) asum"
			(fresh
				`(ax_mp (anl ,(law 13)) @ !! eex p @ Lmpd (La1i (anl ,(law 13))) @ Lcom12 @ !! eex n @ Lcom12
					@ exp @ Lmpd (La1i (anl ,(law 13))) @ Lcom12 @ !! eex acc @ Lcom12 @ exp @ Lmpd
					(La1i (!! ax_6 r)) @ Lcom12 @ !! eex r @ Lcom12 @ exp @ Lmpd (La1i (!! emptySet z0)) @
					Lcom12 @ !! eex z0 @ Lcom12 @ exp @ Lmpd (La1i (!! orderedPairExists m1)) @ Lcom12 @ !!
					eex m1 @ Lcom12 @ exp @ Lmpd (La1i (!! orderedPairExists m2)) @ Lcom12 @ !! eex m2 @
					Lcom12 @ exp @ Lmpd (La1i (!! orderedPairExists m3)) @ Lcom12 @ !! eex m3 @ Lcom12 @ exp @
					Lmpd (La1i (!! orderedPairExists m4)) @ Lcom12 @ !! eex m4 @ Lcom12 @ exp @ Lmpd
					(La1i (!! orderedPairExists e)) @ Lcom12 @ !! eex e @ Lcom12 @ exp @ Lmpd
					(La1i (!! orderedPairExists c)) @ !! eximd c @ exp @ witnessIn hL hne hz)))))
