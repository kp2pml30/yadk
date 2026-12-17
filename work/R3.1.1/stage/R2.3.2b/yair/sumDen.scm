# Transpiled once from R3.1.1/stage/R2.3.2b/yair/sumDen.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.3.2b yair sumDen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.3.2b yair irSem) F) R3.2.2/stage/R2.3.2b/yair/irSem:)
		(prefix (only (R3.2.2 stage R2.3.2b yair irCat) F) R3.2.2/stage/R2.3.2b/yair/irCat:)
		(prefix (only (R3.2.2 stage R2.3.2b yair sumProg) F) R3.2.2/stage/R2.3.2b/yair/sumProg:)
		(prefix (only (R2.3.3 yair sumDefs) F) R2.3.3/yair/sumDefs:))
	(export F pS nS lS opS tW64S sigRetS sigS retBodyS fS jump2S arm2S arm1S bodyS pth mp3 mp2 codePf prj pre app2 law lkPf gEn gZw nth mkChain argsPf argsPf%m getE shiftE pushE pushEe qlPf semP hgW hgT hrG hrMem hrAddr gE opPf opPf%m lvl lvl%m czS A7S A6S A5S A4S A3S A2S A1S A0S lv lv%m brS L1S L0S startPf lastPf hv64 hz0 sigT1 sigT2 sigT3)
	(begin
		(define F (unit "R3.1.1/stage/R2.3.2b/yair/sumDen"))
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irSem:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irCat:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/sumProg:F)
		(import-unit F R2.3.3/yair/sumDefs:F)
		(define (pS a b) (list 'ir_pairIsSet a b))
		(define (nS k) (if (= k 0) 'ir_czIsSet (pS 'ir_czIsSet (nS (- k 1)))))
		(define lS
			(mm1-fix-variadic
				(lambda (lS %args)
					(let* ((xs (list-tail %args 0)))
						(if (mm1-null? xs) 'ir_czIsSet (pS (car xs) (mm1-apply-variadic lS (cdr xs))))))))
		(define (opS f a k) (pS 'ir_czIsSet (pS f (pS a k))))
		(define tW64S (pS 'ir_czIsSet (nS 2)))
		(define sigRetS (lS tW64S))
		(define sigS (pS tW64S (pS tW64S (pS tW64S (lS (pS (nS 1) sigRetS))))))
		(define retBodyS (opS (pS 'ir_czIsSet 'ir_czIsSet) 'ir_czIsSet (pS (nS 4) 'ir_czIsSet)))
		(define (fS k) (pS (nS k) 'ir_czIsSet))
		(define jump2S (pS (nS 3) (pS 'ir_czIsSet (pS (nS 13) (pS (nS 4) (pS (nS 1) (lS (nS 2))))))))
		(define arm2S
			(opS (pS (nS 9) 'ir_setIsSet) 'ir_czIsSet
				(opS (fS 6) (lS 'ir_czIsSet (nS 3))
					(opS (fS 5) (lS 'ir_czIsSet)
						(opS (fS 3) (lS (nS 7) 'ir_czIsSet)
							(opS (pS (nS 1) 'ir_c1IsSet) 'ir_czIsSet
								(opS (fS 3) (lS (nS 7) 'ir_czIsSet) (opS (fS 4) (lS (nS 9) (nS 1)) (opS (pS (nS 8) (pS 'ir_setIsSet sigS)) 'ir_czIsSet jump2S)))))))))
		(define arm1S (pS (nS 3) (pS (nS 5) (lS (nS 4)))))
		(define bodyS
			(opS (pS (nS 1) 'ir_czIsSet) 'ir_czIsSet
				(opS (fS 2) (lS (nS 2) 'ir_czIsSet) (pS (nS 2) (pS 'ir_czIsSet (pS arm1S arm2S))))))
		(theorem F den_sigSet () #"ir_isSet sum_sig"
			sigS)
		(theorem F den_sigRetSet () #"ir_isSet sum_sigRet"
			sigRetS)
		(theorem F den_bodySet ((heap asum set)) #"ir_isSet (sum_body heap asum)"
			bodyS)
		(theorem F den_retBodySet () #"ir_isSet sum_retBody"
			retBodyS)
		(theorem F den_sigNe () #"~ sum_sigRet = sum_sig"
			(list 'mt
				(list 'Lsyl 'ir_eqcom
					(list 'Lsyl 'anr
						(list 'ir_pairInjC tW64S 'ir_czIsSet tW64S
							(pS tW64S (pS tW64S (lS (pS (nS 1) sigRetS))))))) (list 'ir_pairNeCz tW64S)))
		(theorem F den_blkEq
			((V1 Q1 B1 V2 Q2 B2 class) (h1 #"ir_isSet V1") (h2 #"ir_isSet Q1") (h3 #"ir_isSet B1")
				(h4 #"ir_isSet V2") (h5 #"ir_isSet Q2") (h6 #"ir_isSet B2"))
			#"ir_block V1 Q1 B1 = ir_block V2 Q2 B2 -> V1 = V2 /\ (Q1 = Q2 /\ B1 = B2)"
			'(Lsyl (anim2 (ir_pairInjC h2 h3 h5 h6))
				(ir_pairInjC h1 (ir_pairIsSet h2 h3) h4 (ir_pairIsSet h5 h6))))
		(theorem F den_eqCongS ((a b set) (A class)) #"a =s b -> (a = A <-> b = A)"
			'(ibid (exp @ sylc ir_eqtr (Lsyl ir_eqcom @ Lsyl (bi2i mSetEq) anl) anr)
				(exp @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl) anr)))
		(theorem F den_progMem ((heap asum aret x set))
			#"x ec. sum_prog heap asum aret <-> x = ir_block asum sum_sig (sum_body heap asum) \/ x = ir_block aret sum_sigRet sum_retBody"
			'(!! clabE aux1 @ oreqd den_eqCongS den_eqCongS))
		(theorem F den_elProg ((heap asum aret set) (A class))
			#"ir_isSet A -> (A e. sum_prog heap asum aret <-> A = ir_block asum sum_sig (sum_body heap asum) \/ A = ir_block aret sum_sigRet sum_retBody)"
			'(ibid
				(La1i @ sylbi df_clel @ !! eex x @ Lmpd (Lsyl (bi1i den_progMem) anr)
					(orimd (Lsyl ir_eqtr (Lsyl ir_eqcom anl)) (Lsyl ir_eqtr (Lsyl ir_eqcom anl))))
				(!! eex a @ exp @ sylibr df_clel @ Lsyl iex @ iand anl
					(Lsyl (bi2i den_progMem) (Lmpd anr (orimd (Lsyl ir_eqtr anl) (Lsyl ir_eqtr anl)))))))
		(theorem F den_blkIn ((heap asum aret v q b set))
			#"v =s asum /\ q = sum_sig /\ b = sum_body heap asum \/ v =s aret /\ q = sum_sigRet /\ b = sum_retBody -> ir_block v q b e. sum_prog heap asum aret"
			(list 'sylibr (list 'den_elProg (pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet)))
				'(orim (sylc ir_pairEq (Lsyl (bi2i mSetEq) anll) (sylc ir_pairEq anlr anr))
					(sylc ir_pairEq (Lsyl (bi2i mSetEq) anll) (sylc ir_pairEq anlr anr)))))
		(theorem F den_domInB ((bound q b set) (heap asum aret v set))
			#"v =s aret -> E. q E. b ir_block v q b e. sum_prog heap asum aret"
			'(mpi den_sigRetSet @ !! eximd q @ exp @ mpi den_retBodySet @ !! eximd b @ exp @ Lsyl den_blkIn @
				orrd Lid))
		(theorem F den_domIn ((bound q b set) (heap asum aret v set))
			#"v =s asum \/ v =s aret -> E. q E. b ir_block v q b e. sum_prog heap asum aret"
			'(eor
				(mpi den_sigSet @ !! eximd q @ exp @ mpi den_bodySet @ !! eximd b @ exp @ Lsyl den_blkIn @
					orld Lid) den_domInB))
		(theorem F den_retIn ((bound b set) (heap asum aret x set))
			#"E. b ir_block x sum_sigRet b e. sum_prog heap asum aret <-> x =s aret"
			`(ibii
				(!! eex b @ sylbi (den_elProg ,(pS 'ir_setIsSet (pS 'den_sigRetSet 'ir_setIsSet))) @ eor
					(Lsyl (absurd den_sigNe)
						(Lsyl anrl
							(den_blkEq ir_setIsSet den_sigRetSet ir_setIsSet ir_setIsSet den_sigSet
								den_bodySet)))
					(Lsyl (bi1i mSetEq)
						(Lsyl anl
							(den_blkEq ir_setIsSet den_sigRetSet ir_setIsSet ir_setIsSet den_sigRetSet
								den_retBodySet))))
				(mpi den_retBodySet @ !! eximd b @ exp @ sylibr
					(den_elProg ,(pS 'ir_setIsSet (pS 'den_sigRetSet 'ir_setIsSet))) @ orrd @ sylc ir_pairEq
					(Lsyl (bi2i mSetEq) anl) (sylc ir_pairEq (La1i mEqId) anr))))
		(theorem F den_dMem ((asum aret v set)) #"v ec. sumD asum aret <-> v =s asum \/ v =s aret"
			'(!! clabE aux1 @ oreqd eqeq1 eqeq1))
		(theorem F den_at1Mem ((aret x set)) #"x ec. yAt1 aret <-> x =s aret"
			'(!! clabE aux1 eqeq1))
		# `sum_den` fails at a configuration that is not a pair: the shallow program runs it to every outcome
		(theorem F den_cexR ((V class) (heap asum aret c o set))
			#"zEmpty c -> yRun (sumPc V heap asum aret) c o"
			'(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr @ sylibr progMem @ !! iald c2 @
				!! iald o2 @ exp @ !! iald v @ !! iald e @ exp @ sylc absurd (Lsyl opNonEmpty anr)
				(mpbird (Lsyl emptyCong @ Lsyl anl @ sylc opInject anlr (Lsyl anr anll)) (Lsyl anl anll))))
		(theorem F den_cexL ((V class) (heap asum aret c o set))
			#"zEmpty c -> ~ yRun (ir_den V (sum_prog heap asum aret)) c o"
			'(Lcon2 @ sylbi (!! ir_denRun _ _ aux1 aux2 aux3) @ !! eex v @ !! eex e @ Lsyl opNonEmpty anl))
		(theorem F den_cex ((V class) (heap asum aret c o set))
			#"zEmpty c -> ~ (yRun (ir_den V (sum_prog heap asum aret)) c o <-> yRun (sumPc V heap asum aret) c o)"
			'(mt2d den_cexR (exp @ mtbid anr (Lsyl den_cexL anl))))
		(theorem F den_use ((bound f set) (G Z wff) (F class) (hF #"ir_isSet F") (h #"G -> f = F -> Z"))
			#"G -> Z"
			'(ax_mp hF (!! eex f (Lcom12 h))))
		(theorem F den_pull1 ((bound y d set) (Q (wff y d)) (O (wff d)))
			#"E. y E. d (Q /\ O) -> E. d (E. y Q /\ O)"
			'(Lsyl (eximi @ iand (eximi anl) (!! eex y anr)) excom))
		(theorem F den_det4
			((bound y c m n d set) (X R wff) (A (wff y c m n)) (S (wff y c m n d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c E. m E. n (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c E. m E. n (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ !! eex m @ !! eex n @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl
					(Lsyl den_pull1 @ Lsyl (eximi den_pull1) @ Lsyl (eximi @ eximi den_pull1)
						(eximi @ eximi @ eximi den_pull1)) @ Lmpd (Lsyl hx anl) @ !! eximd y @ !! eximd c @ !!
					eximd m @ !! eximd n @ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F den_det3
			((bound y c m d set) (X R wff) (A (wff y c m)) (S (wff y c m d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c E. m (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c E. m (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ !! eex m @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl (Lsyl den_pull1 @ Lsyl (eximi den_pull1) (eximi @ eximi den_pull1)) @ Lmpd
					(Lsyl hx anl) @ !! eximd y @ !! eximd c @ !! eximd m @ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F den_kpull ((bound x d set) (Gs wff) (Rs (wff x)) (T (wff x d)) (O (wff d)))
			#"E. d ((Gs /\ E. x (Rs /\ T)) /\ O) <-> Gs /\ E. x (Rs /\ E. d (T /\ O))"
			'(ibii
				(iand (!! eex d @ Lsyl anl anl)
					(Lsyl (eximi @ iand (!! eex d @ Lsyl anl anl) (eximi @ iand (Lsyl anr anl) anr))
						(Lsyl excom (eximi @ Lsyl (Lsyl exanal (anim2 ial)) (iand (Lsyl anr anl) anr)))))
				(Lsyl (eximi @ iand (iand anl (Lsyl (eximi @ iand anl anrl) anr)) (Lsyl (!! eex x anrr) anr))
					(Lsyl (Lsyl alanex (anim1 ial)) (anim2 (Lsyl excom (eximi @ Lsyl alanex (anim1 ial))))))))
		(theorem F den_opEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_op f a k = ir_op F A K"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll @ sylc ir_pairEq anlr anr))
		(theorem F den_kOpEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_pair a (ir_kOp f k) = ir_pair A (ir_kOp F K)"
			'(exp @ exp @ sylc ir_pairEq anlr @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll anr))
		(theorem F den_jmpEq ((i a set) (I A class)) #"i = I -> a = A -> ir_jmp i a = ir_jmp I A"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr)))
		(theorem F den_kJmpEq ((i a set) (I A class))
			#"i = I -> a = A -> ir_pair a (ir_kJmp i) = ir_pair A (ir_kJmp I)"
			'(exp @ sylc ir_pairEq anr (sylc ir_pairEq (La1i mEqId) anl)))
		(theorem F den_eqR ((b set) (X Y class)) #"b = X -> Y = X -> b = Y"
			'(exp @ sylc ir_eqtr anl (Lsyl ir_eqcom anr)))
		(theorem F den_t1Ex ((bound y set)) #"E. y yT1 y"
			'(ax_mp emptySet @ Lsyl excom @ !! eximi aux1 @ mpi pairExists @ !! eximd y ian))
		(theorem F den_exCode ((bound y c m n d set) (C class) (g w set) (hC #"ir_isSet C"))
			#"E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ c = C /\ E. d ir_state y c g w m d)"
			'(ax_mp den_t1Ex @ eximi @ mpi hC @ !! eximd c @ exp @ Lsyl excom @ mpi emptySet @ !! eximd n @
				exp @ mpi orderedPairExists @ !! eximd m @ exp @ iand
				(iand (iand (iand (Lsyl anl anll) anlr) anr) (Lsyl anr anll)) (La1i ir_stateExists)))
		(define pth
			(mm1-fix-variadic
				(lambda (pth %args)
					(let* ((x (list-ref %args 0)) (xs (list-tail %args 1)))
						(if (mm1-null? xs) x (list 'Lsyl x (mm1-apply-variadic pth xs)))))))
		(define (mp3 t a b c) (list 'Lmpd c (list 'Lmpd b (list 'Lsyl t a))))
		(define (mp2 t a b) (list 'Lmpd b (list 'Lsyl t a)))
		(define (codePf opEq kEq stepT termT kset) (define XH '(Lsyl anl anll)) (define Xf '(Lsyl anr anll))
			(define Xa 'anlr) (define Xk 'anr) (define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH))
			(define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
			(define bop (list 'sylc 'den_eqR Hb (mp3 opEq Xf Xa Xk)))
			(define ceq
				(list 'sylc 'ir_eqtr '(Lsyl anr anr) (mp3 kEq (pth Xf 'anl) (pth Xa 'anl) (pth Xk 'anl))))
			(define hdet
				(list 'Lmpd ceq
					(list 'Lmpd '(Lsyl anl (Lsyl anll anr))
						(list 'Lsyl 'h
							(list 'iand (list 'iand (pth HG 'anl) '(Lsyl anr (Lsyl anll anr)))
								'(Lsyl anlr anr))))))
			`(exp
				(exp
					(exp
						(den_use hF
							(exp
								(den_use hA (exp (den_use hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(mp3 termT Hs Hp bop)) (bitrd (exeqd (aneq1d ,(mp3 stepT Hs Hp bop))) (den_det4 ,hdet (La1i (den_exCode ,kset))))))))))))))))
		(theorem F den_rCode
			((bound y c m n d set) (V P F A K class) (G R wff) (p b g w q s o set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kOp F K) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_op F A K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(with-dummies (aux1 aux2 aux3)
				(codePf 'den_opEq 'den_kOpEq 'ir_stepOp 'ir_termOp
					(pS 'ir_setIsSet (pS 'ir_czIsSet (pS 'ir_setIsSet 'ir_setIsSet))))))
		(theorem F den_rJmp
			((bound y c m n d set) (V P I A class) (G R wff) (p b g w q s o set) (hI #"ir_isSet I")
				(hA #"ir_isSet A")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kJmp I) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_jmp I A -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(with-dummies (aux1 aux2)
				(begin (define XH '(Lsyl anl anl)) (define Xi '(Lsyl anr anl)) (define Xa 'anr)
					(define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH))
					(define Hs (pth 'anr XH)) (define bop (list 'sylc 'den_eqR Hb (mp2 'den_jmpEq Xi Xa)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr anr) (mp2 'den_kJmpEq (pth Xi 'anl) (pth Xa 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd '(Lsyl anl (Lsyl anll anr))
								(list 'Lsyl 'h (list 'iand (list 'iand (pth HG 'anl) '(Lsyl anr (Lsyl anll anr))) '(Lsyl anlr anr))))))
					`(exp
						(exp
							(exp
								(den_use hI (exp (den_use hA (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(mp3 'ir_termJmp Hs Hp bop)) (bitrd (exeqd (aneq1d ,(mp3 'ir_stepJmp Hs Hp bop))) (den_det4 ,hdet (La1i (den_exCode ,(pS 'ir_setIsSet (pS (nS 2) 'ir_setIsSet))))))))))))))))))
		(theorem F den_argEq ((i a k set) (I A K class))
			#"i = I -> a = A -> k = K -> ir_pair (ir_pair i a) k = ir_pair (ir_pair I A) K"
			'(exp @ exp @ sylc ir_pairEq (sylc ir_pairEq anll anlr) anr))
		(theorem F den_rArg
			((bound x c m d i set) (V P I A K class) (G R wff) (p b g w q s o v set) (hI #"ir_isSet I")
				(hA #"ir_isSet A") (hK #"ir_isSet K") (hl #"G -> i = I -> (ir_look g i x <-> x =s v)")
				(h
					#"G /\ zOp v q m -> yT1 p -> c = ir_pair A K -> ir_state p c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair (ir_pair I A) K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(with-dummies (aux1 aux2)
				(begin (define XH '(Lsyl anl anll)) (define Xi '(Lsyl anr anll)) (define Xa 'anlr)
					(define Xk 'anr) (define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH))
					(define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
					(define bop (list 'sylc 'den_eqR Hb (mp3 'den_argEq Xi Xa Xk)))
					(define xv
						(list 'mpbid (list 'sylc 'hl (pth HG 'anl) (pth Xi 'anl)) '(Lsyl anl (Lsyl anl anr))))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr (Lsyl anl anr))
							(list 'sylc 'ir_pairEq (pth Xa 'anl) (pth Xk 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd (pth Hp 'anl)
								(list 'Lsyl 'h (list 'iand (pth HG 'anl) (list 'mpbid (list 'Lsyl 'opCongA xv) '(Lsyl anr anr)))))))
					(define look
						(list 'mpbird (list 'sylc 'hl (pth HG 'anl 'anll) (pth Xi 'anl 'anll))
							'(Lsyl anr anll)))
					`(exp
						(exp
							(exp
								(den_use hI (exp (den_use hA (exp (den_use hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(mp3 'ir_termArg Hs Hp bop)) (bitrd (exeqd (aneq1d ,(mp3 'ir_stepArg Hs Hp bop))) (den_det3 ,hdet (mpi ax_6 (!! eximd x (exp (mpi ,(pS 'ir_setIsSet 'ir_setIsSet) (!! eximd c (exp (mpi orderedPairExists (!! eximd m (exp (iand (iand (iand ,look anlr) anr) (La1i ir_stateExists)))))))))))))))))))))))))))
		(theorem F den_kopEq ((f k set) (F K class))
			#"f = F -> k = K -> ir_pair cz (ir_kOp f k) = ir_pair cz (ir_kOp F K)"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr))))
		(theorem F den_rKop
			((bound x z h n d f bb set) (V P F K class) (G G0 Gs wff) (Rs R (wff x)) (p b g w q s o set)
				(hF #"ir_isSet F") (hK #"ir_isSet K") (hg #"G -> f = F -> (ir_opG V f q <-> Gs)")
				(hr #"G -> f = F -> (ir_opR V f q x /\ ir_gate V P f x <-> Rs)") (hG #"G -> G0")
				(hn
					#"(G0 /\ Rs) /\ zOp x g h -> zEmpty z -> bb = K -> ir_state z bb h w n d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kOp F K) -> ir_state p b g w q s -> (ir_out V P s o <-> yRes o Gs x Rs R)"
			(begin (define XH '(Lsyl anl anl)) (define Xf '(Lsyl anr anl)) (define Xk 'anr)
				(define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH))
				(define Hs (pth 'anr XH)) (define bop (list 'sylc 'den_eqR Hb (mp2 'den_kopEq Xf Xk)))
				(define hgX (list 'sylc 'hg HG Xf)) (define hrX (list 'sylc 'hr HG Xf))
				(define hdet
					(list 'Lmpd (pth Xk 'anll)
						(list 'Lmpd '(Lsyl anll anr)
							(list 'Lsyl 'hn (list 'iand (list 'iand (list 'Lsyl 'hG (pth HG 'anll)) '(Lsyl anr anl)) '(Lsyl anlr anr))))))
				`(exp
					(exp
						(exp
							(den_use hF (exp (den_use hK (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(mp3 'ir_termKOp Hs Hp bop) (aneq1d (noteqd (aneqd ,hgX (exeqd ,hrX))))) (bitrd (exeqd (aneq1d ,(mp3 'ir_stepKOp Hs Hp bop))) (bitrd (exeqd (aneq1d (aneqd ,hgX (exeqd (aneq1d ,hrX))))) (bitrd (La1i den_kpull) (aneq2d (rexeqda (den_det3 ,hdet (mpi emptySet (!! eximd z (exp (mpi orderedPairExists (!! eximd h (exp (mpi emptySet (!! eximd n (exp (iand (iand (iand (Lsyl anr anll) anlr) anr) (La1i ir_stateExists)))))))))))))))))))))))))))))
		(theorem F den_det0
			((bound d set) (X R wff) (S O (wff d)) (h #"X -> S -> (O <-> R)") (hx #"X -> E. d S"))
			#"X -> (E. d (S /\ O) <-> R)"
			'(ibid (Lcom12 @ !! eex d @ Lcom12 @ exp @ mpbid (sylc h anl anrl) anrr)
				(exp @ Lmpd (Lsyl hx anl) (!! eximd d @ exp @ iand anr (mpbird (sylc h anll anr) anlr)))))
		(theorem F den_exAnc ((bound d set) (a wff) (B (wff d))) #"E. d (a /\ B) <-> a /\ E. d B"
			'(ibii (iand (!! eex d anl) (eximi anr)) (Lsyl alanex (anim1 ial))))
		(theorem F den_exSub
			((bound v set) (G S wff) (F (wff v)) (u set) (hc #"G -> v =s u -> (F <-> S)")
				(hL #"G -> F -> v =s u"))
			#"G -> (E. v F <-> S)"
			'(ibid (Lcom12 @ !! eex v @ Lcom12 @ exp @ mpbid (sylc hc anl (sylc hL anl anr)) anr)
				(exp @ mpi ax_6 @ !! eximd v @ exp @ mpbird (sylc hc anll anr) anlr)))
		(theorem F den_jmpCong ((o v u e set)) #"v =s u -> (yJmp o v e <-> yJmp o u e)"
			'(!! exeqd aux1 @ aneq1d opCongA))
		(theorem F den_upCong ((a b u set)) #"a =s b -> (upair a a u <-> upair b b u)"
			'(!! aleqd aux1 @ bieq2d @ oreqd eqeq2 eqeq2))
		(theorem F den_xCong ((o r u set)) #"r =s u -> (yX o r <-> yX o u)"
			'(!! exeqd aux1 @ aneq2d @ !! exeqd aux2 @ aneq1d den_upCong))
		(theorem F den_exitCong ((V class) (o r u set)) #"r =s u -> (yExit V o r <-> yExit V o u)"
			'(oreqd (oreqd (aneqd wNumCong den_xCong) (aneqd wNumCong den_xCong))
				(aneq1d @ aneqd (noteqd wNumCong) (noteqd wNumCong))))
		(theorem F den_kJmpEq2 ((i set) (I class)) #"i = I -> ir_pair cz (ir_kJmp i) = ir_pair cz (ir_kJmp I)"
			'(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) Lid)))
		(theorem F den_exitEq ((i set) (I class)) #"i = I -> ir_exit i = ir_exit I"
			'(sylc ir_pairEq (La1i mEqId) Lid))
		(theorem F den_rKJmp
			((bound v i set) (V P I class) (G wff) (p b g w q s o u set) (hI #"ir_isSet I")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kJmp I) -> ir_state p b g w q s -> (ir_out V P s o <-> yJmp o u q)"
			(with-dummies (aux1)
				(begin (define XH 'anl) (define Xi 'anr) (define HG (pth 'anl 'anll XH))
					(define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
					(define bop (list 'sylc 'den_eqR Hb (list 'Lsyl 'den_kJmpEq2 Xi)))
					`(exp
						(exp
							(exp
								(den_use hI (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior2 (nexd (Lsyl (con3 anl) ,(mp3 'ir_stepKJmp Hs Hp bop)))) (bitrd ,(mp3 'ir_termKJmp Hs Hp bop) (den_exSub (exp (ibid (exp (mpbid (Lsyl den_jmpCong anlr) anrr)) (exp (iand (mpbird (sylc hl ,(pth HG 'anll) ,(pth Xi 'anll)) anlr) (mpbird (Lsyl den_jmpCong anlr) anr))))) (exp (mpbid (sylc hl ,(pth HG 'anl) ,(pth Xi 'anl)) anrl))))))))))))))
		(theorem F den_rExit
			((bound v i set) (V P I class) (G wff) (p b g w q s o u set) (hI #"ir_isSet I")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)"))
			#"G -> zEmpty p -> b = ir_exit I -> ir_state p b g w q s -> (ir_out V P s o <-> yExit V o u)"
			(with-dummies (aux1)
				(begin (define XH 'anl) (define Xi 'anr) (define HG (pth 'anl 'anll XH))
					(define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
					(define bop (list 'sylc 'den_eqR Hb (list 'Lsyl 'den_exitEq Xi)))
					`(exp
						(exp
							(exp
								(den_use hI (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior2 (nexd (Lsyl (con3 anl) ,(mp3 'ir_stepExit Hs Hp bop)))) (bitrd ,(mp3 'ir_termExit Hs Hp bop) (den_exSub (exp (ibid (exp (mpbid (Lsyl den_exitCong anlr) anrr)) (exp (iand (mpbird (sylc hl ,(pth HG 'anll) ,(pth Xi 'anll)) anlr) (mpbird (Lsyl den_exitCong anlr) anr))))) (exp (mpbid (sylc hl ,(pth HG 'anl) ,(pth Xi 'anl)) anrl))))))))))))))
		(theorem F den_brEq ((i k1 k2 set) (I K1 K2 class))
			#"i = I -> k1 = K1 -> k2 = K2 -> ir_br i k1 k2 = ir_br I K1 K2"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anll (sylc ir_pairEq anlr anr))))
		(theorem F den_rBr
			((bound d v i b1 b2 set) (V P I K1 K2 class) (G R1 R2 wff) (p b g w q s o u set)
				(hI #"ir_isSet I") (hK1 #"ir_isSet K1") (hK2 #"ir_isSet K2")
				(hl #"G -> i = I -> (ir_look g i v <-> v =s u)")
				(h1 #"G -> zEmpty p -> b1 = K1 -> ir_state p b1 g w q d -> (ir_out V P d o <-> R1)")
				(h2 #"G -> zEmpty p -> b2 = K2 -> ir_state p b2 g w q d -> (ir_out V P d o <-> R2)"))
			#"G -> zEmpty p -> b = ir_br I K1 K2 -> ir_state p b g w q s -> (ir_out V P s o <-> yBr V o u R1 R2)"
			(begin (define XH '(Lsyl anl anll)) (define Xi '(Lsyl anr anll)) (define X1 'anlr)
				(define X2 'anr) (define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH))
				(define Hb (pth 'anlr XH)) (define Hs (pth 'anr XH))
				(define bop (list 'sylc 'den_eqR Hb (mp3 'den_brEq Xi X1 X2)))
				(define (lk ctx) (list 'sylc 'hl (pth HG ctx) (pth Xi ctx)))
				(define (nc vu) (list 'Lsyl 'wNumCong vu))
				(define term%
					(list 'den_exSub
						(list 'exp
							(list 'ibid (list 'exp (list 'iand (list 'iand (list 'mpbid (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anr (Lsyl anll anr))) (list 'mpbid (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anlr anr))) '(Lsyl anr anr))) (list 'exp (list 'iand (list 'iand (list 'iand (list 'mpbird (lk 'anll) '(Lsyl anr anl)) (list 'mpbird (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anll anr))) (list 'mpbird (list 'noteqd (nc '(Lsyl anr anl))) '(Lsyl anlr anr))) '(Lsyl anr anr)))))
						(list 'exp (list 'mpbid (lk 'anl) '(Lsyl anl (Lsyl anll anr))))))
				(define step
					(list 'den_exSub
						(list 'exp
							(list 'ibid (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'orimd (list 'anim1d (list 'bi1d (nc '(Lsyl anr anl)))) (list 'anim1d (list 'bi1d (nc '(Lsyl anr anl))))))) (list 'exp (list 'iand (list 'mpbird (lk 'anll) '(Lsyl anr anl)) (list 'Lmpd 'anr (list 'orimd (list 'anim1d (list 'bi2d (nc '(Lsyl anr anl)))) (list 'anim1d (list 'bi2d (nc '(Lsyl anr anl))))))))))
						(list 'exp (list 'mpbid (lk 'anl) '(Lsyl anl anr)))))
				(define (det hh X)
					(list 'den_det0 (list 'Lmpd X (list 'Lmpd Hp (list 'Lsyl hh HG)))
						'(La1i ir_stateExists)))
				`(exp
					(exp
						(exp
							(den_use hI (exp (den_use hK1 (exp (den_use hK2 (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(mp3 'ir_termBr Hs Hp bop) ,term%) (bitrd (exeqd (aneq1d ,(mp3 'ir_stepBr Hs Hp bop))) (bitrd (exeqd (aneq1d ,step)) (bitrd (exeqd (La1i andir)) (bitrd (La1i exor) (oreqd (bitrd (exeqd (La1i anass)) (bitrd (La1i den_exAnc) (aneq2d ,(det 'h1 X1)))) (bitrd (exeqd (La1i anass)) (bitrd (La1i den_exAnc) (aneq2d ,(det 'h2 X2)))))))))))))))))))))))
		(theorem F den_tr4
			((G P1 P2 P3 X A B wff) (h1 #"G -> P1 -> P2 -> P3 -> (X <-> A)") (h2 #"G -> (A <-> B)"))
			#"G -> P1 -> P2 -> P3 -> (X <-> B)"
			'(exp @ exp @ exp @ bitrd (imp @ imp @ imp h1) (Lsyl h2 (Lsyl anl anll))))
		(theorem F den_lk0 ((G wff) (g h x i y set) (hx #"G -> zOp x h g"))
			#"G -> i = cz -> (ir_look g i y <-> y =s x)"
			'(exp @ sylc ir_lookZero (Lsyl (bi2i ir_emptyCz) anr) (Lsyl hx anl)))
		(theorem F den_lkS
			((bound j set) (G R wff) (g h x i y set) (J class) (hJ #"ir_isSet J") (hx #"G -> zOp x h g")
				(hh #"G -> j = J -> (ir_look h j y <-> R)"))
			#"G -> i = ir_s J -> (ir_look g i y <-> R)"
			'(exp @ den_use hJ @ exp @ bitrd
				(sylc ir_lookSucc (sylc den_eqR anlr (sylc ir_pairEq (La1i mEqId) anr)) (Lsyl hx anll))
				(sylc hh anll anr)))
		(theorem F den_emptyEq ((a b set)) #"zEmpty a -> zEmpty b -> a =s b"
			'(exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr (Lsyl (bi1i ir_emptyCz) anl)
				(Lsyl ir_eqcom @ Lsyl (bi1i ir_emptyCz) anr)))
		(theorem F den_l1 ((n w m0 set)) #"zEmpty n -> zOp w n m0 -> m0 = ir_l1 w"
			'(exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (Lsyl (bi1i ir_emptyCz) anl))))
		(theorem F den_l2 ((n w a m0 m1 set)) #"zEmpty n -> zOp w n m0 -> zOp a m0 m1 -> m1 = ir_l2 a w"
			'(exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (sylc den_l1 anll anlr))))
		(theorem F den_l3 ((n w a b m0 m1 m2 set))
			#"zEmpty n -> zOp w n m0 -> zOp a m0 m1 -> zOp b m1 m2 -> m2 = ir_l3 b a w"
			'(exp @ exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId) (Lmpd anlr @ Lmpd (Lsyl anlr anl) (Lsyl den_l2 (Lsyl anl anll))))))
		(theorem F den_addCong1 ((V N class) (a a2 b c set))
			#"a =s a2 -> (wAdd V N a b c <-> wAdd V N a2 b c)"
			'(!! exeqd aux1 @ aneq2d @ !! exeqd aux2 @ aneq1d opCongA))
		(theorem F den_addCong2 ((V N class) (a b b2 c set))
			#"b =s b2 -> (wAdd V N a b c <-> wAdd V N a b2 c)"
			(with-dummies (aux1 aux2) '(exeqd @ aneq1d opCongA)))
		(theorem F den_subCong1 ((V N class) (a a2 b c set))
			#"a =s a2 -> (wSub V N a b c <-> wSub V N a2 b c)"
			'(!! exeqd aux1 @ aneq2d @ !! exeqd aux2 @ aneq1d opCongA))
		(theorem F den_subCong2 ((V N class) (a b b2 c set))
			#"b =s b2 -> (wSub V N a b c <-> wSub V N a b2 c)"
			(with-dummies (aux1 aux2) '(exeqd @ aneq1d opCongA)))
		(theorem F den_zxCong1 ((V W N class) (a a2 b set))
			#"a =s a2 -> (wZext V W N a b <-> wZext V W N a2 b)"
			'(!! exeqd aux1 @ aneq1d opCongA))
		(theorem F den_lawAdd ((bound c set) (V N class) (a b set) (hw #"wLawAddW V N"))
			#"A. c (wAdd V N a b c -> wW V N c)"
			'(ax_mp hw @ Lsyl (!! get aux2 @ Lsyl Lbi1 @ aleqd @ imeq1d den_addCong2)
				(!! get aux1 @ Lsyl Lbi1 @ aleqd @ aleqd @ imeq1d den_addCong1)))
		(theorem F den_lawSub ((bound c set) (V N class) (a b set) (hw #"wLawSubW V N"))
			#"A. c (wSub V N a b c -> wW V N c)"
			'(ax_mp hw @ Lsyl (!! get aux2 @ Lsyl Lbi1 @ aleqd @ imeq1d den_subCong2)
				(!! get aux1 @ Lsyl Lbi1 @ aleqd @ aleqd @ imeq1d den_subCong1)))
		(theorem F den_lawZx ((bound b set) (V W N class) (a set) (hz #"wLawZx V W N"))
			#"A. b (wZext V W N a b -> wW V N b)"
			'(ax_mp (anr hz) @ !! get aux1 @ Lsyl Lbi1 @ aleqd @ imeq1d den_zxCong1))
		(theorem F den_gateE ((bound x set) (o set) (H Gs wff) (Rs T K (wff x)) (h #"H -> Rs -> T"))
			#"H -> (yRes o Gs x (Rs /\ T) K <-> yRes o Gs x Rs K)"
			'(oreqd (aneq2d @ exeqd @ aneq1d @ Lsyl bian2a h)
				(aneq1d @ noteqd @ aneq2d @ exeqd @ Lsyl bian2a h)))
		(theorem F den_resEq ((bound x set) (o a set) (K wff)) #"yRes o T. x (x =s a) K <-> K"
			'(ibii (eor (Lsyl (!! eex x anr) anr) (sylc absurd anl (La1i @ iani tru ax_6)))
				(orld @ iand (La1i tru) @ mpi ax_6 @ !! eximd x @ Lcom12 ian)))
		(theorem F den_mk0
			((bound z set) (G K0 wff) (n set) (K (wff z)) (hn #"G -> zEmpty n")
				(h #"G -> z =s n -> (K <-> K0)"))
			#"G -> (yMk0 z K <-> K0)"
			'(ibid
				(Lcom12 @ !! eex z @ Lcom12 @ exp @ mpbid (sylc h anl (sylc den_emptyEq anrl (Lsyl hn anl)))
					anrr)
				(exp @ mpi ax_6 @ !! eximd z @ exp @ iand (mpbird (Lsyl emptyCong anr) (Lsyl hn anll))
					(mpbird (sylc h anll anr) anlr))))
		(theorem F den_mk
			((bound e set) (G K0 wff) (a r r2 p set) (K (wff e)) (hz #"G -> zOp a r2 p")
				(h #"G -> e =s p -> (K <-> K0)"))
			#"G -> r =s r2 -> (yMk a r e K <-> K0)"
			'(exp @ ibid
				(Lcom12 @ !! eex e @ Lcom12 @ exp @ mpbid
					(sylc h anll (sylc opUnique (mpbid (Lsyl opCongB anlr) anrl) (Lsyl hz anll))) anrr)
				(exp @ mpi ax_6 @ !! eximd e @ exp @ iand
					(mpbird (Lsyl opCongP anr) (mpbird (Lsyl opCongB (Lsyl anr anll)) (Lsyl hz an3l)))
					(mpbird (sylc h an3l anr) anlr))))
		(theorem F den_jmpCongE ((o v e e2 set)) #"e =s e2 -> (yJmp o v e <-> yJmp o v e2)"
			'(!! exeqd aux1 @ aneq1d opCongB))
		(define (prj i L) (if (= i (- L 1)) (if (= L 1) 'Lid 'anr) (list 'Lsyl (prj i (- L 1)) 'anl)))
		(define (pre L0 L) (if (= L0 L) 'Lid (list 'Lsyl (pre L0 (- L 1)) 'anl)))
		(define (app2 a b) (if (mm1-null? a) b (cons (car a) (app2 (cdr a) b))))
		(define (law i) (define p (prj i 18)) (if (mm1-atom? p) (list p 'hL) (app2 p (list 'hL))))
		(define (lkPf k hs)
			(if (= k 0) (list 'den_lk0 (car hs)) (list 'den_lkS (nS (- k 1)) (car hs) (lkPf (- k 1) (cdr hs)))))
		(define (gEn L) (list 'Lsyl (prj (- L 2) L) 'anl))
		(define (gZw L) (list 'Lsyl (prj (- L 1) L) 'anl))
		(theorem F den_LR
			((bound z set) (V class) (heap asum aret set) (G wff) (p b g w q s o set) (hL #"sumLaws V"))
			#"G -> zEmpty p -> b = sum_retBody -> ir_state p b g w q s -> (ir_out V (sum_prog heap asum aret) s o <-> yConst V c1 cz o z (yExit V o z))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
				(begin
					(define sem
						(list 'Lmpd (list 'sylc 'den_l1 (gEn 3) (gZw 3)) '(Lsyl (ir_semConst1 ir_czIsSet) anr)))
					(list 'den_tr4
						(list 'den_rCode (pS 'ir_czIsSet 'ir_czIsSet) 'ir_czIsSet (pS (nS 4) 'ir_czIsSet)
							(list 'den_rKop (pS 'ir_czIsSet 'ir_czIsSet) (pS (nS 4) 'ir_czIsSet)
								(list 'exp (list 'bithd (list 'Lsyl 'anl sem) '(La1i tru)))
								(list 'exp (list 'aneqd (list 'Lsyl 'anr sem) '(Lsyl (ir_gateConst1 ir_czIsSet) anr)))
								(pre 1 3) (list 'den_rExit 'ir_czIsSet (lkPf 0 '(anr)))))
						(list 'den_gateE (list 'La1i (list 'eal (list 'anr (law 14)))))))))
		(theorem F den_lk0e ((G wff) (g h x i y a set) (hx #"G -> zOp x h g") (he #"G -> x =s a"))
			#"G -> i = cz -> (ir_look g i y <-> y =s a)"
			'(exp @ bitrd (imp @ den_lk0 hx) (eqeq2d @ Lsyl he anl)))
		(define (nth k l) (if (= k 0) (car l) (nth (- k 1) (cdr l))))
		(define (mkChain L k) (if (= k L) '(La1i den_jmpCongE) (list 'den_mk (prj k L) (mkChain L (+ k 1)))))
		(define (argsPf As Ks hls L last)
			(if (mm1-null? hls) (last L)
				(list 'den_rArg (nth 1 As) (nth 2 As) Ks (list 'Lsyl (car hls) (pre 1 L))
					(argsPf (nth 2 As) Ks (cdr hls) (+ L 1) last))))
		(define (argsPf%m As Ks hls L last)
			(mm1-lazy
				(if (mm1-null? hls) (mm1-call last L)
					(tac-bind (argsPf%m (nth 2 As) Ks (cdr hls) (+ L 1) last)
						(lambda (%v1)
							(tac-return
								(list 'den_rArg (nth 1 As) (nth 2 As) Ks (list 'Lsyl (car hls) (pre 1 L)) %v1)))))))
		(theorem F den_LJ
			((bound i y z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(p b g st q s o ret acc2 n2 p2 set) (ha #"G -> i = cz -> (ir_look g i y <-> y =s asum)")
				(hn2 #"G -> i = ir_n1 -> (ir_look g i y <-> y =s n2)")
				(hp2 #"G -> i = ir_n2 -> (ir_look g i y <-> y =s p2)")
				(hacc2 #"G -> i = ir_n4 -> (ir_look g i y <-> y =s acc2)")
				(hret #"G -> i = ir_n13 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty p -> b = sum_jump2 -> ir_state p b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2)))))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
				(list 'den_rJmp 'ir_czIsSet (pS (nS 13) (pS (nS 4) (pS (nS 1) (lS (nS 2)))))
					(argsPf (pS (nS 13) (pS (nS 4) (pS (nS 1) (lS (nS 2))))) (pS (nS 2) 'ir_czIsSet)
						'(hret hacc2 hn2 hp2) 3
						(lambda (L)
							(list 'den_tr4 (list 'den_rKJmp 'ir_czIsSet (list 'Lsyl 'ha (pre 1 L)))
								(list 'bicomd (list 'den_mk0 (prj 1 L) (mkChain L 2)))))))))
		(theorem F den_ldW ((bound k set) (V class) (st heap p x set))
			#"E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 st heap p k x) -> wW V c8 x"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! eex k @ Lsyl (eex @ Lsyl anl anr) anr)))
		(theorem F den_addrGate ((bound b set) (heap asum aret x set))
			#"x =s asum -> E. b ir_block x sum_sig b e. sum_prog heap asum aret"
			(list 'mpi 'den_bodySet
				(list '!! 'eximd 'b
					(list 'exp
						(list 'sylibr (list 'den_elProg (pS 'ir_setIsSet (pS 'den_sigSet 'ir_setIsSet)))
							'(orld (sylc ir_pairEq (Lsyl (bi2i mSetEq) anl) (sylc ir_pairEq (La1i mEqId) anr))))))))
		(define (getE env nm) (if (mm1-equal? nm (car (car env))) (nth 2 (car env)) (getE (cdr env) nm)))
		(define (shiftE env)
			(map
				(lambda (e)
					(list (nth 0 e) (+ (nth 1 e) 1)
						(list 'den_lkS (nS (nth 1 e)) 'anr (list 'Lsyl (nth 2 e) '(Lsyl anl anl))))) env))
		(define (pushE env nm) (cons (list nm 0 '(den_lk0 anr)) (shiftE env)))
		(define (pushEe env nm) (cons (list nm 0 '(den_lk0e anr (Lsyl anr anl))) (shiftE env)))
		(define (qlPf L n) (define E (pth (prj 1 L) 'anl)) (define Z (pth (prj 2 L) 'anl))
			(if (= n 0) (list 'sylc 'den_l1 E Z)
				(if (= n 1) (mp3 'den_l2 E Z (pth (prj 3 L) 'anl))
					(list 'Lmpd (pth (prj 4 L) 'anl) (mp3 'den_l3 E Z (pth (prj 3 L) 'anl))))))
		(define (semP thm L n) (list 'Lmpd (qlPf L n) (list 'Lsyl thm 'anr)))
		(define (hgW thm n) (lambda (L) (list 'exp (list 'Lsyl 'anl (semP thm L n)))))
		(define (hgT thm n)
			(lambda (L) (list 'exp (list 'bithd (list 'Lsyl 'anl (semP thm L n)) '(La1i tru)))))
		(define (hrG thm gthm n)
			(lambda (L) (list 'exp (list 'aneqd (list 'Lsyl 'anr (semP thm L n)) (list 'Lsyl gthm 'anr)))))
		(define (hrMem)
			(lambda (L)
				(list 'exp
					(list 'bitrd '(Lsyl bian2 (Lsyl ir_gateMem anr)) (list 'Lsyl 'anr (semP 'ir_semMem L 0))))))
		(define (hrAddr)
			(lambda (L)
				(begin (define S (pth 'anr (semP '(ir_semAddr den_sigSet) L 0) 'anl))
					(list 'exp
						(list 'ibid (list 'exp (list 'mpbid S 'anrl))
							(list 'exp
								(list 'iand (list 'mpbird S 'anr) '(mpbird (Lsyl (ir_gateAddr den_sigSet) (Lsyl anr anl)) (a1d (Lsyl den_addrGate anr))))))))))
		(define (gE lawpf) (list 'den_gateE (list 'La1i lawpf)))
		(define (opPf Fs As Ks hls hg hr kn) (define Kk (pS 'ir_czIsSet (pS Fs Ks)))
			(list 'den_rCode Fs As Ks
				(argsPf As Kk hls 3 (lambda (L) (list 'den_rKop Fs Ks (hg L) (hr L) (pre 1 L) kn)))))
		(define (opPf%m Fs As Ks hls hg hr kn)
			(mm1-lazy
				(let ((Kk (pS 'ir_czIsSet (pS Fs Ks))))
					(tac-bind
						(argsPf%m As Kk hls 3
							(mm1-efn
								(lambda (L) (mm1-lazy (tac-bind (mm1-call hg L) (lambda (%v2) (tac-bind (mm1-call hr L) (lambda (%v3) (tac-return (list 'den_rKop Fs Ks %v2 %v3 (pre 1 L) kn))))))))))
						(lambda (%v4) (tac-return (list 'den_rCode Fs As Ks %v4)))))))
		(define (lvl Fs As Ks env args hg hr gate kn)
			(list 'den_tr4 (opPf Fs As Ks (map (lambda (a) (getE env a)) args) hg hr kn) gate))
		(define (lvl%m Fs As Ks env args hg hr gate kn)
			(mm1-lazy
				(tac-bind (opPf%m Fs As Ks (map (lambda (a) (getE env a)) args) hg hr kn)
					(lambda (%v5) (tac-return (list 'den_tr4 %v5 gate))))))
		(define czS 'ir_czIsSet)
		(define A7S (list (pS (nS 8) (pS 'ir_setIsSet 'den_sigSet)) czS jump2S))
		(define A6S (list (fS 4) (lS (nS 9) (nS 1)) (mm1-apply-spread opS A7S)))
		(define A5S (list (fS 3) (lS (nS 7) czS) (mm1-apply-spread opS A6S)))
		(define A4S (list (pS (nS 1) 'ir_c1IsSet) czS (mm1-apply-spread opS A5S)))
		(define A3S (list (fS 3) (lS (nS 7) czS) (mm1-apply-spread opS A4S)))
		(define A2S (list (fS 5) (lS czS) (mm1-apply-spread opS A3S)))
		(define A1S (list (fS 6) (lS czS (nS 3)) (mm1-apply-spread opS A2S)))
		(define A0S (list (pS (nS 9) 'ir_setIsSet) czS (mm1-apply-spread opS A1S)))
		(define (lv S env args hg hr gate push nm next nextArgs) (define e2 (push env nm))
			(lvl (nth 0 S) (nth 1 S) (nth 2 S) env args hg hr gate
				(cons next (map (lambda (a) (if (mm1-equal? a 'hL) 'hL (getE e2 a))) nextArgs))))
		(define (lv%m S env args hg hr gate push nm next nextArgs)
			(mm1-lazy
				(tac-bind (mm1-call push env nm)
					(lambda (e2)
						(lvl%m (nth 0 S) (nth 1 S) (nth 2 S) env args hg hr gate
							(cons next (map (lambda (a) (if (mm1-equal? a 'hL) 'hL (getE e2 a))) nextArgs)))))))
		(theorem F den_LA7
			((bound i y z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o ret acc2 n2 p2 set) (hn2 #"G -> i = cz -> (ir_look g i y <-> y =s n2)")
				(hp2 #"G -> i = ir_n1 -> (ir_look g i y <-> y =s p2)")
				(hacc2 #"G -> i = ir_n3 -> (ir_look g i y <-> y =s acc2)")
				(hret #"G -> i = ir_n12 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op (ir_fAddr asum sum_sig) cz sum_jump2 -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2)))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(lv%m A7S '((n2 0 hn2) (p2 1 hp2) (acc2 3 hacc2) (ret 12 hret)) '()
						(hgT '(ir_semAddr den_sigSet) 0) (hrAddr) '(La1i den_resEq) pushEe 'asum 'den_LJ
						'(asum n2 p2 acc2 ret)))))
		(theorem F den_LA6
			((bound i y n2 z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o n one ret acc2 p2 set) (hL #"sumLaws V")
				(hp2 #"G -> i = cz -> (ir_look g i y <-> y =s p2)")
				(hone #"G -> i = ir_n1 -> (ir_look g i y <-> y =s one)")
				(hacc2 #"G -> i = ir_n2 -> (ir_look g i y <-> y =s acc2)")
				(hn #"G -> i = ir_n9 -> (ir_look g i y <-> y =s n)")
				(hret #"G -> i = ir_n11 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jump2) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> int_sub V c64 o n one n2 (yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m A6S '((p2 0 hp2) (one 1 hone) (acc2 2 hacc2) (n 9 hn) (ret 11 hret)) '(n one)
						(hgW 'ir_semSub64 2) (hrG 'ir_semSub64 'ir_gateSub64 2)
						(gE (list 'eal (list 'den_lawSub (law 3)))) pushE 'n2 'den_LA7 '(n2 p2 acc2 ret)))))
		(theorem F den_LA5
			((bound i y p2 n2 z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o p n one ret acc2 set) (hL #"sumLaws V")
				(hone #"G -> i = cz -> (ir_look g i y <-> y =s one)")
				(hacc2 #"G -> i = ir_n1 -> (ir_look g i y <-> y =s acc2)")
				(hp #"G -> i = ir_n7 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n8 -> (ir_look g i y <-> y =s n)")
				(hret #"G -> i = ir_n10 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jump2)) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> int_add V c64 o p one p2 (int_sub V c64 o n one n2 (yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2)))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m A5S '((one 0 hone) (acc2 1 hacc2) (p 7 hp) (n 8 hn) (ret 10 hret)) '(p one)
						(hgW 'ir_semAdd64 2) (hrG 'ir_semAdd64 'ir_gateAdd64 2)
						(gE (list 'eal (list 'den_lawAdd (law 1)))) pushE 'p2 'den_LA6 '(hL p2 one acc2 n ret)))))
		(theorem F den_LA4
			((bound i y one p2 n2 z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o p n ret acc2 set) (hL #"sumLaws V")
				(hacc2 #"G -> i = cz -> (ir_look g i y <-> y =s acc2)")
				(hp #"G -> i = ir_n6 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n7 -> (ir_look g i y <-> y =s n)")
				(hret #"G -> i = ir_n9 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jump2))) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> yConst V c64 c1 o one (int_add V c64 o p one p2 (int_sub V c64 o n one n2 (yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2))))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(lv%m A4S '((acc2 0 hacc2) (p 6 hp) (n 7 hn) (ret 9 hret)) '()
						(hgT '(ir_semConst64 ir_c1IsSet) 0)
						(hrG '(ir_semConst64 ir_c1IsSet) '(ir_gateConst64 ir_c1IsSet) 0)
						(gE (list 'eal (list 'anr (law 5)))) pushE 'one 'den_LA5 '(hL one acc2 p n ret)))))
		(theorem F den_LA3
			((bound i y acc2 one p2 n2 z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o p n acc ret wide set) (hL #"sumLaws V")
				(hwide #"G -> i = cz -> (ir_look g i y <-> y =s wide)")
				(hp #"G -> i = ir_n5 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n6 -> (ir_look g i y <-> y =s n)")
				(hacc #"G -> i = ir_n7 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n8 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jump2)))) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> int_add V c64 o acc wide acc2 (yConst V c64 c1 o one (int_add V c64 o p one p2 (int_sub V c64 o n one n2 (yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2)))))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m A3S '((wide 0 hwide) (p 5 hp) (n 6 hn) (acc 7 hacc) (ret 8 hret)) '(acc wide)
						(hgW 'ir_semAdd64 2) (hrG 'ir_semAdd64 'ir_gateAdd64 2)
						(gE (list 'eal (list 'den_lawAdd (law 1)))) pushE 'acc2 'den_LA4 '(hL acc2 p n ret)))))
		(theorem F den_LA2
			((bound i y wide acc2 one p2 n2 z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o p n acc ret x set) (hL #"sumLaws V")
				(hx #"G -> i = cz -> (ir_look g i y <-> y =s x)")
				(hp #"G -> i = ir_n4 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n5 -> (ir_look g i y <-> y =s n)")
				(hacc #"G -> i = ir_n6 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n7 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jump2))))) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> int_zext V c8 c64 o x wide (int_add V c64 o acc wide acc2 (yConst V c64 c1 o one (int_add V c64 o p one p2 (int_sub V c64 o n one n2 (yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2))))))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(lv%m A2S '((x 0 hx) (p 4 hp) (n 5 hn) (acc 6 hacc) (ret 7 hret)) '(x)
						(hgW 'ir_semZext8 1) (hrG 'ir_semZext8 'ir_gateZext8 1)
						(gE (list 'eal (list 'den_lawZx (law 17)))) pushE 'wide 'den_LA3
						'(hL wide p n acc ret)))))
		(theorem F den_LA1
			((bound i y x wide acc2 one p2 n2 z0 m1 m2 m3 m4 e2 set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o p n acc ret set) (hL #"sumLaws V")
				(hh #"G -> i = cz -> (ir_look g i y <-> y =s heap)")
				(hp #"G -> i = ir_n3 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n4 -> (ir_look g i y <-> y =s n)")
				(hacc #"G -> i = ir_n5 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n6 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op ir_fLoad8 (ir_l2 cz ir_n3) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jump2)))))) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> state_load V c64 c8 c1 o st heap p x (int_zext V c8 c64 o x wide (int_add V c64 o acc wide acc2 (yConst V c64 c1 o one (int_add V c64 o p one p2 (int_sub V c64 o n one n2 (yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2)))))))))))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					(lv%m A1S '((heap 0 hh) (p 3 hp) (n 4 hn) (acc 5 hacc) (ret 6 hret)) '(heap p)
						(hgW 'ir_semLoad8 2) (hrG 'ir_semLoad8 'ir_gateLoad8 2) (gE 'den_ldW) pushE 'x
						'den_LA2 '(hL x p n acc ret)))))
		(theorem F den_LA0
			((bound i y set) (V class) (heap asum aret set) (G wff) (ph b g st q s o p n acc ret set)
				(hL #"sumLaws V") (hp #"G -> i = ir_n2 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n3 -> (ir_look g i y <-> y =s n)")
				(hacc #"G -> i = ir_n4 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n5 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = sum_arm2 heap asum -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> sumArm2 V heap asum o p n acc ret st)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26)
					(lv%m A0S '((p 2 hp) (n 3 hn) (acc 4 hacc) (ret 5 hret)) '() (hgT 'ir_semMem 0) (hrMem)
						'(La1i den_resEq) pushEe 'heap 'den_LA1 '(hL heap p n acc ret)))))
		(theorem F den_Larm1
			((bound i y set) (V class) (heap asum aret set) (G wff) (ph b g st q s o acc ret set)
				(hacc #"G -> i = ir_n4 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n5 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = sum_arm1 -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> sumArm1 o ret acc st)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				(list 'den_rJmp (nS 5) (lS (nS 4))
					(argsPf (lS (nS 4)) (pS (nS 2) (nS 5)) '(hacc) 3
						(lambda (L)
							(list 'den_tr4 (list 'den_rKJmp (nS 5) (list 'Lsyl 'hret (pre 1 L)))
								(list 'bicomd (list 'den_mk0 (prj 1 L) (mkChain L 2)))))))))
		(theorem F den_L2
			((bound i y set) (V class) (heap asum aret set) (G wff) (ph b g st q s o p n acc ret done set)
				(hL #"sumLaws V") (hd #"G -> i = cz -> (ir_look g i y <-> y =s done)")
				(hp #"G -> i = ir_n2 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n3 -> (ir_look g i y <-> y =s n)")
				(hacc #"G -> i = ir_n4 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n5 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_br cz sum_arm1 (sum_arm2 heap asum) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> yBr V o done (sumArm1 o ret acc st) (sumArm2 V heap asum o p n acc ret st))"
			(list '!! 'den_rBr 'aux3 '_ '_ 'aux1 'aux2 'ir_czIsSet arm1S arm2S 'hd '(den_Larm1 hacc hret)
				'(den_LA0 hL hp hn hacc hret)))
		(define brS (pS (nS 2) (pS czS (pS arm1S arm2S))))
		(define L1S (list (fS 2) (lS (nS 2) czS) brS))
		(define L0S (list (pS (nS 1) czS) czS (mm1-apply-spread opS L1S)))
		(theorem F den_L1
			((bound i y done set) (V class) (heap asum aret set) (G wff)
				(ph b g st q s o p n acc ret zero set) (hL #"sumLaws V")
				(hz #"G -> i = cz -> (ir_look g i y <-> y =s zero)")
				(hp #"G -> i = ir_n1 -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n2 -> (ir_look g i y <-> y =s n)")
				(hacc #"G -> i = ir_n3 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n4 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = ir_op ir_fEq64 (ir_l2 ir_n2 cz) (ir_br cz sum_arm1 (sum_arm2 heap asum)) -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> int_eq V c64 o n zero done (yBr V o done (sumArm1 o ret acc st) (sumArm2 V heap asum o p n acc ret st)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m L1S '((zero 0 hz) (p 1 hp) (n 2 hn) (acc 3 hacc) (ret 4 hret)) '(n zero)
						(hgW 'ir_semEq64 2) (hrG 'ir_semEq64 'ir_gateEq64 2)
						(gE
							(list 'eor (list 'Lsyl (list 'eal (list 'anr (law 15))) 'anr)
								(list 'Lsyl (list 'eal (list 'anr (law 14))) 'anr))) pushE 'done 'den_L2
						'(hL done p n acc ret)))))
		(theorem F den_L0
			((bound i y set) (V class) (heap asum aret set) (G wff) (ph b g st q s o p n acc ret set)
				(hL #"sumLaws V") (hp #"G -> i = cz -> (ir_look g i y <-> y =s p)")
				(hn #"G -> i = ir_n1 -> (ir_look g i y <-> y =s n)")
				(hacc #"G -> i = ir_n2 -> (ir_look g i y <-> y =s acc)")
				(hret #"G -> i = ir_n3 -> (ir_look g i y <-> y =s ret)"))
			#"G -> zEmpty ph -> b = sum_body heap asum -> ir_state ph b g st q s -> (ir_out V (sum_prog heap asum aret) s o <-> sumCore V heap asum o p n acc ret st)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(lv%m L0S '((p 0 hp) (n 1 hn) (acc 2 hacc) (ret 3 hret)) '()
						(hgT '(ir_semConst64 ir_czIsSet) 0)
						(hrG '(ir_semConst64 ir_czIsSet) '(ir_gateConst64 ir_czIsSet) 0)
						(gE (list 'eal (list 'anr (law 4)))) pushE 'zero 'den_L1 '(hL zero p n acc ret)))))
		(theorem F den_tyCong ((V P class) (c c2 d d2 set))
			#"c =s c2 -> d =s d2 -> (ir_tyStep V P c d <-> ir_tyStep V P c2 d2)"
			'(exp @ !! exeqd aux3 @ !! exeqd aux4 @ !! exeqd aux1 @ !! exeqd aux5 @ !! exeqd aux2 @ !! exeqd aux6 @ aneqd
				(aneq1d @ aneq1d @ aneq1d @ Lsyl opCongP anl) (Lsyl opCongP anr)))
		(theorem F den_tyStepE ((bound x l set) (V P class) (c w e q set))
			#"ir_tyStep V P c w -> zOp e q c -> E. x E. l zOp x l e"
			(list '!! 'eex 'a
				(list '!! 'eex 'b
					(list 'Lcom12
						(list '!! 'eximd 'x
							(list '!! 'eximd 'l
								(list 'Lcom12 (list '!! 'eex 't (list '!! 'eex 'm (list 'Lcom12 (list 'exp (list 'mpbid (list 'Lsyl 'opCongP (list 'Lsyl 'anl (list 'sylc 'opInject (list 'Lsyl (prj 0 5) 'anr) 'anl))) (list 'Lsyl (prj 1 5) 'anr)))))))))))))
		(theorem F den_typedPair ((bound x l set) (V P class) (e q set))
			#"ir_typed V P e q -> ~ zEmpty q -> E. x E. l zOp x l e"
			(with-dummies (aux1 aux2)
				(begin (define (I k) (prj k 7))
					(define case1
						(list 'exp
							(list 'sylc 'absurd (list 'Lsyl (I 6) 'anl)
								(list 'mpbird (list 'Lsyl 'emptyCong (list 'Lsyl 'anr (list 'sylc 'opInject (list 'Lsyl (I 0) 'anl) (list 'mpbird (list 'Lsyl 'opCongP 'anr) (list 'Lsyl (I 4) 'anl))))) (list 'Lsyl (I 3) 'anl)))))
					(define case2
						(list 'Lcom12
							(list '!! 'eex 'w
								(list 'Lcom12 (list 'exp (list 'sylc 'den_tyStepE '(Lsyl (bi1i (ir_relStep den_tyCong)) (Lsyl anl anr)) (list 'Lsyl (I 0) 'anl)))))))
					(list '!! 'eex 'c
						(list '!! 'eex 'd
							(list '!! 'eex 's
								(list '!! 'eex 'n (list '!! 'eex 'y (list '!! 'eex 'z (list 'exp (list 'Lmpd (list 'Lsyl 'ir_reachCases (I 5)) (list 'eord case1 case2))))))))))))
		(theorem F den_typedDec ((bound x l set) (V P class) (e q t q2 set))
			#"zOp t q2 q -> (ir_typed V P e q <-> E. x E. l (zOp x l e /\ ir_val V P t x /\ ir_typed V P l q2))"
			'(ibid
				(exp @ Lmpd (sylc den_typedPair anr (Lsyl opNonEmpty anl)) @ !! eximd x @ !! eximd l @ exp @
					iand (iand anr (Lsyl anl (mpbid (sylc ir_typedCons anr anll) anlr)))
					(Lsyl anr (mpbid (sylc ir_typedCons anr anll) anlr)))
				(Lcom12 @ !! eex x @ !! eex l @ Lcom12 @ exp @ mpbird (sylc ir_typedCons (Lsyl anll anr) anl)
					(iand (Lsyl anlr anr) (Lsyl anr anr)))))
		(theorem F den_exAnc2 ((bound d set) (B (wff d)) (a wff)) #"E. d (B /\ a) <-> E. d B /\ a"
			'(ibii (iand (eximi anl) (!! eex d anr)) (Lsyl exanal (anim2 ial))))
		(theorem F den_sWMem ((V class) (x set)) #"x ec. sW V <-> wW V c64 x"
			'(!! clabE aux1 wWCong))
		(theorem F den_anyIn ((x set)) #"x ec. yAnyT"
			'(mpbir (!! clabE aux1 biidd) tru))
		(theorem F den_peel
			((bound x r set) (G S wff) (V P W class) (e q t q2 set) (K (wff x r)) (hq #"G -> zOp t q2 q")
				(hv #"G -> (ir_val V P t x <-> x ec. W)")
				(hk #"G /\ zOp x r e -> (ir_typed V P r q2 /\ S <-> K)"))
			#"G -> (ir_typed V P e q /\ S <-> yDec e W x r K)"
			(begin (define (T k) (list 'Lsyl (prj k 4) 'anr)) (define (U k) (list 'Lsyl (prj k 3) 'anr))
				(list 'bitrd (list 'aneq1d '(Lsyl den_typedDec hq))
					(list 'bitrd '(La1i (bitr (bicom den_exAnc2) (exeqi (bicom den_exAnc2))))
						(list 'exeqd
							(list 'exeqd (list 'ibid (list 'exp (list 'iand (list 'iand (T 0) (list 'mpbid '(Lsyl hv anl) (T 1))) (list 'mpbid (list 'Lsyl 'hk (list 'iand 'anl (T 0))) (list 'iand (T 2) (T 3))))) (list 'exp (list 'iand (list 'iand (list 'iand (U 0) (list 'mpbird '(Lsyl hv anl) (U 1))) (list 'Lsyl 'anl (list 'mpbird (list 'Lsyl 'hk (list 'iand 'anl (U 0))) (U 2)))) (list 'Lsyl 'anr (list 'mpbird (list 'Lsyl 'hk (list 'iand 'anl (U 0))) (U 2))))))))))))
		(theorem F den_peelC
			((bound x r t q2 set) (G S wff) (V P W T Q class) (e q set) (K (wff x r)) (hT #"ir_isSet T")
				(hQ #"ir_isSet Q") (hq #"G -> q = ir_pair T Q")
				(hv #"G -> t = T -> (ir_val V P t x <-> x ec. W)")
				(hk #"G /\ zOp x r e /\ q2 = Q -> (ir_typed V P r q2 /\ S <-> K)"))
			#"G -> (ir_typed V P e q /\ S <-> yDec e W x r K)"
			(list 'Lmpd '(Lsyl (ir_pairOpC hT hQ) hq)
				(list 'Lcom12
					(list '!! 'eex 't
						(list '!! 'eex 'q2
							(list 'Lcom12
								(list 'exp (list 'den_peel (list 'Lsyl (prj 2 3) 'anr) (list 'sylc 'hv 'anl (list 'Lsyl (prj 0 3) 'anr)) (list 'Lsyl 'hk (list 'iand '(iand (Lsyl anl anl) anr) (list 'Lsyl (prj 1 3) '(Lsyl anr anl))))))))))))
		(theorem F den_peelEnd
			((bound x r set) (G S wff) (K0 (wff x)) (V P class) (l z set) (hz #"G -> zEmpty z")
				(hk #"G /\ zOp x r l /\ zEmpty r -> (S <-> K0)"))
			#"G -> (ir_typed V P l z /\ S <-> yDec l yAnyT x r (yNil r K0))"
			(begin (define (T k) (list 'Lsyl (prj k 3) 'anr))
				(list 'bitrd (list 'aneq1d '(Lsyl ir_typedEnd hz))
					(list 'bitrd '(La1i (bitr (bicom den_exAnc2) (exeqi (bicom den_exAnc2))))
						(list 'exeqd
							(list 'exeqd (list 'ibid (list 'exp (list 'iand (list 'iand (T 1) '(La1i den_anyIn)) (list 'iand (T 0) (list 'mpbid (list 'Lsyl 'hk (list 'iand (list 'iand 'anl (T 1)) (T 0))) (T 2))))) (list 'exp (list 'iand (list 'iand '(Lsyl anrl anr) '(Lsyl anll anr)) (list 'mpbird (list 'Lsyl 'hk '(iand (iand anl (Lsyl anll anr)) (Lsyl anrl anr))) '(Lsyl anrr anr)))))))))))
		(theorem F den_stCongW ((p b g w w2 q s set))
			#"w =s w2 -> (ir_state p b g w q s <-> ir_state p b g w2 q s)"
			'(!! exeqd aux3 @ !! exeqd aux1 @ !! exeqd aux2 @ aneq1d @ aneq1d @ aneq1d opCongA))
		(define (startPf last inner) (define (A k) (list 'Lsyl (prj k 3) '(Lsyl anr anl)))
			(list 'bitrd '(exeqd (aneq1d (La1i ir_startState)))
				(list 'bitrd
					(list 'exeqd
						(list 'aneq1d
							(list 'exeqd (list 'exeqd (list 'exeqd (list 'aneq1d (list 'aneq2d last)))))))
					(list 'den_det3
						(list 'exp
							(list 'Lmpd (list 'mpbid (list 'Lsyl 'den_stCongW (A 2)) 'anr)
								(list 'Lmpd '(Lsyl hb (Lsyl anl anl)) (list 'Lmpd (A 0) (list 'Lsyl inner 'anl)))))
						'(mpi emptySet
							(!! eximd z
								(exp (mpi ax_6 (!! eximd w (exp (mpi emptySet (!! eximd n (exp (iand (iand (iand (Lsyl anr anll) anr) anlr) (La1i ir_stateExists)))))))))))))))
		(define (lastPf hs ho he)
			(if (mm1-null? (cdr hs)) (list 'sylc 'ir_lastOne he ho)
				(list 'bitrd (list 'sylc 'ir_lastCons (car hs) (list 'Lsyl 'opNonEmpty (car (cdr hs))))
					(lastPf (cdr hs) ho he))))
		(theorem F den_sA
			((bound s set) (V class) (heap asum aret set) (G wff) (e b o p n0 acc ret st a1 a2 a3 a4 a5 set)
				(hL #"sumLaws V") (h1 #"G -> zOp p a1 e") (h2 #"G -> zOp n0 a2 a1") (h3 #"G -> zOp acc a3 a2")
				(h4 #"G -> zOp ret a4 a3") (h5 #"G -> zOp st a5 a4") (h6 #"G -> zEmpty a5")
				(hb #"G -> b = sum_body heap asum"))
			#"G -> (E. s (ir_start b e s /\ ir_out V (sum_prog heap asum aret) s o) <-> sumCore V heap asum o p n0 acc ret st)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(begin (define hs '((Lsyl h1 anl) (Lsyl h2 anl) (Lsyl h3 anl) (Lsyl h4 anl)))
					(startPf (lastPf '(h1 h2 h3 h4 h5) 'h5 'h6)
						(list 'den_L0 'hL (lkPf 0 hs) (lkPf 1 hs) (lkPf 2 hs) (lkPf 3 hs))))))
		(theorem F den_sR
			((bound s z0 set) (V class) (heap asum aret set) (G wff) (e b o r st b1 b2 set) (hL #"sumLaws V")
				(h1 #"G -> zOp r b1 e") (h2 #"G -> zOp st b2 b1") (h3 #"G -> zEmpty b2")
				(hb #"G -> b = sum_retBody"))
			#"G -> (E. s (ir_start b e s /\ ir_out V (sum_prog heap asum aret) s o) <-> yConst V c1 cz o z0 (yExit V o z0))"
			(startPf (lastPf '(h1 h2) 'h2 'h3) '(den_LR hL)))
		(define hv64 '(La1i (syl6bbr den_sWMem ir_valW64)))
		(define hz0 '(Lsyl (bi2i ir_emptyCz) anr))
		(define sigT1 (pS tW64S (pS tW64S (lS (pS (nS 1) sigRetS)))))
		(define sigT2 (pS tW64S (lS (pS (nS 1) sigRetS))))
		(define sigT3 (lS (pS (nS 1) sigRetS)))
		(theorem F den_codeRet ((V class) (heap asum aret t x set))
			#"t = ir_tCode sum_sigRet -> (ir_val V (sum_prog heap asum aret) t x <-> x ec. yAt1 aret)"
			'(syl6bb (bitr den_retIn (bicom den_at1Mem)) (!! ir_valCode aux1 den_sigRetSet)))
		(theorem F den_entA ((bound s set) (V class) (heap asum aret e o q b set) (hL #"sumLaws V"))
			#"q = sum_sig -> b = sum_body heap asum -> (ir_typed V (sum_prog heap asum aret) e q /\ E. s (ir_start b e s /\ ir_out V (sum_prog heap asum aret) s o) <-> sumBody V (yAt1 aret) heap asum e o)"
			(list 'exp
				(list '!! 'den_peelC 'aux14 'aux2 'aux1 'aux3 tW64S sigT1 'anl hv64
					(list '!! 'den_peelC 'aux15 'aux5 'aux4 'aux6 tW64S sigT2 'anr hv64
						(list '!! 'den_peelC 'aux16 'aux8 'aux7 'aux9 tW64S sigT3 'anr hv64
							(list '!! 'den_peelC 'aux17 'aux12 'aux10 'aux13 (pS (nS 1) sigRetS) 'ir_czIsSet 'anr '(La1i den_codeRet) (list '!! 'den_peelEnd 'aux18 'aux11 hz0 (list 'den_sA 'hL (prj 2 12) (prj 4 12) (prj 6 12) (prj 8 12) (prj 10 12) (prj 11 12) (prj 1 12)))))))))
		(theorem F den_entR ((bound s set) (V class) (heap asum aret e o q b set) (hL #"sumLaws V"))
			#"q = sum_sigRet -> b = sum_retBody -> (ir_typed V (sum_prog heap asum aret) e q /\ E. s (ir_start b e s /\ ir_out V (sum_prog heap asum aret) s o) <-> retBody V e o)"
			(list 'exp
				(list '!! 'den_peelC 'aux2 'aux5 'aux1 'aux6 tW64S 'ir_czIsSet 'anl hv64
					(list '!! 'den_peelEnd 'aux3 'aux4 hz0 (list '!! 'den_sR '_ 'aux7 'hL (prj 2 6) (prj 4 6) (prj 5 6) (prj 1 6))))))
		(theorem F den_blkIff ((heap asum aret v q b set))
			#"ir_block v q b e. sum_prog heap asum aret <-> v =s asum /\ q = sum_sig /\ b = sum_body heap asum \/ v =s aret /\ q = sum_sigRet /\ b = sum_retBody"
			(list 'ibii
				(list 'sylbi (list 'den_elProg (pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet)))
					'(orim
						(Lsyl (iand (iand (Lsyl (bi1i mSetEq) anl) anrl) anrr)
							(den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet den_sigSet den_bodySet))
						(Lsyl (iand (iand (Lsyl (bi1i mSetEq) anl) anrl) anrr)
							(den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet den_sigRetSet
								den_retBodySet)))) 'den_blkIn))
		(theorem F den_exPick
			((bound q b set) (G Z wff) (Q B class) (Y (wff q b)) (hQ #"ir_isSet Q") (hB #"ir_isSet B")
				(h #"q = Q -> b = B -> (Y <-> Z)"))
			#"E. q E. b ((G /\ q = Q /\ b = B) /\ Y) <-> G /\ Z"
			'(ibii
				(!! eex q @ !! eex b @ iand (Lsyl anll anl)
					(mpbid (sylc h (Lsyl anlr anl) (Lsyl anr anl)) anr))
				(mpi hQ @ !! eximd q @ exp @ mpi hB @ !! eximd b @ exp @ iand
					(iand (iand (Lsyl anl anll) anlr) anr) (mpbird (sylc h anlr anr) (Lsyl anr anll)))))
		(theorem F den_XP ((bound q b s set) (V class) (heap asum aret v e o set) (hL #"sumLaws V"))
			#"E. q E. b (ir_block v q b e. sum_prog heap asum aret /\ ir_typed V (sum_prog heap asum aret) e q /\ E. s (ir_start b e s /\ ir_out V (sum_prog heap asum aret) s o)) <-> v =s asum /\ sumBody V (yAt1 aret) heap asum e o \/ v =s aret /\ retBody V e o"
			(list 'bitr '(exeqi (exeqi (bitr (aneq1i (aneq1i den_blkIff)) (bitr anass andir))))
				(list 'bitr '(bitr (exeqi exor) exor)
					(list 'oreqi (list 'den_exPick 'den_sigSet 'den_bodySet '(den_entA hL))
						(list 'den_exPick 'den_sigRetSet 'den_retBodySet '(den_entR hL))))))
		(theorem F den_decCong ((bound x r set) (e e2 set) (W class) (K (wff x r)))
			#"e =s e2 -> (yDec e W x r K <-> yDec e2 W x r K)"
			'(exeqd @ exeqd @ aneq1d @ aneq1d opCongP))
		(theorem F den_Pcong ((V class) (heap asum aret v v2 e e2 o set))
			#"v =s v2 -> e =s e2 -> (v =s asum /\ sumBody V (yAt1 aret) heap asum e o \/ v =s aret /\ retBody V e o <-> v2 =s asum /\ sumBody V (yAt1 aret) heap asum e2 o \/ v2 =s aret /\ retBody V e2 o)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
				'(exp @ oreqd (aneqd (Lsyl eqeq1 anl) (Lsyl den_decCong anr))
					(aneqd (Lsyl eqeq1 anl) (Lsyl den_decCong anr)))))
		(theorem F den_alEx ((bound v e set) (Z P (wff v e)))
			#"A. v A. e (Z -> P) -> E. v E. e Z -> E. v E. e (Z /\ P)"
			'(Lsyl exim (alimi @ Lsyl exim (alimi @ exp @ iand anr (Lmpd anr anl)))))
		(theorem F den_denMem ((bound c o v e q b s set) (V P class) (t set))
			#"t ec. ir_den V P <-> A. c A. o (zOp c o t -> E. v E. e (zOp v e c /\ E. q E. b (ir_block v q b e. P /\ ir_typed V P e q /\ E. s (ir_start b e s /\ ir_out V P s o))))"
			'(!! clabE aux1 @ aleqd @ aleqd @ imeq1d opCongP))
		(theorem F den_exPairCong ((bound v e set) (c c2 set))
			#"c =s c2 -> (E. v E. e zOp v e c <-> E. v E. e zOp v e c2)"
			'(exeqd @ exeqd opCongP))
		# The validated term runs exactly as the shallow `sum` program, once results satisfy the word laws
		(theorem F pub sum_den ((V class) (heap asum aret c o set) (hL #"sumLaws V"))
			#"yHas (sumD asum aret) c -> (yRun (ir_den V (sum_prog heap asum aret)) c o <-> yRun (sumPc V heap asum aret) c o)"
			'(ibid
				(La1i @ !! eximi aux6 @ anim2 @ sylibr progMem @ Lsyl
					(!! alimi aux1 @ !! alimi aux2 @ imim2i @ !! eex v2 @ !! eex e2 @ !! iald v @ !! iald e @ exp @ mpbid
						(sylc den_Pcong (Lsyl anl @ sylc opInject (Lsyl anl anl) anr)
							(Lsyl anr @ sylc opInject (Lsyl anl anl) anr))
						(Lsyl (bi1i (!! den_XP aux3 aux4 aux5 hL)) (Lsyl anr anl))) (bi1i den_denMem))
				(!! eximd t @ exp @ iand anrl @ sylibr den_denMem @ Lmpd (Lsyl (bi1i progMem) anrr) @ Lsyl
					(!! alimd c2 @ !! alimd o2 @ exp @ exp @ Lsyl
						(bi1i @ exeqi @ exeqi @ aneq2i @ bicom @ ! den_XP aux7 aux8 aux9 _ _ _ _ aux10 aux11 _ hL) @ sylc den_alEx
						(Lmpd anr (Lsyl anr anl))
						(mpbid
							(Lsyl den_exPairCong @ Lsyl eqcom @ Lsyl anl @ sylc opInject anr (Lsyl anr anll))
							(Lsyl (eximi @ eximi anl) (Lsyl anl anll)))) (iand anl anrl))))
		(theorem F pub sum_dom ((heap asum aret v set))
			#"v ec. ir_dom (sum_prog heap asum aret) <-> v ec. sumD asum aret"
			`(bitr ir_domMem @ bitr4
				(ibii
					(!! eex q @ !! eex b @ sylbi
						(den_elProg ,(pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet))) @ orim
						(Lsyl (bi1i mSetEq)
							(Lsyl anl (den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet den_sigSet den_bodySet)))
						(Lsyl (bi1i mSetEq)
							(Lsyl anl (den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet den_sigRetSet den_retBodySet))))
					den_domIn) den_dMem))
		# The type `(code (bv 64))` of the term denotes exactly the continuation
		(theorem F pub sum_codeRet ((V class) (heap asum aret t x set))
			#"t = ir_tCode sum_sigRet -> (ir_val V (sum_prog heap asum aret) t x <-> x ec. yAt1 aret)"
			'(syl6bb (bitr den_retIn (bicom den_at1Mem)) (!! ir_valCode aux1 den_sigRetSet)))))
