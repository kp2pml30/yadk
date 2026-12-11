# Transpiled once from R3.2.2/sum/src.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 sum src)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 sum valid) F) R3.2.2/sum/valid:)
		(prefix (only (R3.2.2 bk inv) F) R3.2.2/bk/inv:)
		(prefix (only (R3.2.2 sum accept) F) R3.2.2/sum/accept:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R3.3.1 writer writer) wrW_growN))
	(export F ap dl pr mp at ltUp ltUp4 sxL_leq sxW sxSigL sxSigD sxMain sxLoop sxStep sxDone sxCodes sxSigs sxBodies sxBlocks xp sxList isS tails cnt listGo listPf nthGo nthPf memL memR unCase unPf sxOrIn inPf neP sxNth20 sxNth21 sxNth10 allCase decArg lk hasV hasVL eqC bz bn bt bs bout bG wOpen mkS outS teqS lookS binPf jmpPf cvJ dp fp nthL eN wbN kont injN Z0 W2 Bt Aq EQa EQb CFv CFc hl2 zf absurdPf loopPf loopPf%m wrap2)
	(begin
		(define F (unit "R3.2.2/sum/src"))
		(import-unit F R3.2.2/sum/valid:F)
		(import-unit F R3.2.2/bk/inv:F)
		(import-unit F R3.2.2/sum/accept:F)
		(define ap
			(mm1-fix-variadic
				(lambda (ap %args)
					(let* ((f (list-ref %args 0)) (xs (list-tail %args 1)))
						(foldl xs (list 'La1i f) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (dl i) (if (= i 0) 'Lid (if (= i 1) 'anl (list 'Lsyl (dl (- i 1)) 'anl))))
		(define pr
			(mm1-fix-variadic
				(lambda (pr %args)
					(let* ((i (list-ref %args 0)) (path (list-tail %args 1)))
						(foldl path (if (= i 0) 'anr (list 'Lsyl 'anr (dl i)))
							(lambda (acc p) (list 'Lsyl p acc)))))))
		(define mp
			(mm1-fix-variadic
				(lambda (mp %args)
					(let* ((f (list-ref %args 0)) (xs (list-tail %args 1)))
						(foldl xs f (lambda (acc x) (list 'ax_mp x acc)))))))
		(define (at s k) (string->symbol (string-append s (mm1-string k))))
		(define (ltUp k)
			(mm1-lazy
				(fresh (mp 'ordTrans (at "sxN_" k) (list 'ordLtSuccSelf (at "sxN_" k)) (at "sxL_" (+ k 1))))))
		(define (ltUp4 k)
			(mm1-lazy
				(fresh (mp 'ordTrans (at "sxN_" k) (list 'ordLtSuccSelf (at "sxN_" k)) (at "sxL4_" (+ k 1))))))
		# Numerals
		(theorem F sxN_0 () #"pNat cz"
			(fresh 'pZeroNat))
		(theorem F sxN_1 () #"pNat c1"
			(fresh '(pSuccNat sxN_0)))
		(theorem F sxN_2 () #"pNat c2"
			(fresh '(pSuccNat sxN_1)))
		(theorem F sxN_3 () #"pNat c3"
			(fresh '(pSuccNat sxN_2)))
		(theorem F sxN_4 () #"pNat c4"
			(fresh '(pSuccNat sxN_3)))
		(theorem F sxN_5 () #"pNat c5"
			(fresh '(pSuccNat sxN_4)))
		(theorem F sxN_6 () #"pNat c6"
			(fresh '(pSuccNat sxN_5)))
		(theorem F sxN_7 () #"pNat c7"
			(fresh '(pSuccNat sxN_6)))
		(theorem F sxL_6 () #"paLT c6 c7"
			(fresh '(ordLtSuccSelf sxN_6)))
		(theorem F sxL_5 () #"paLT c5 c7"
			(mm1-proof (ltUp 5)))
		(theorem F sxL_4 () #"paLT c4 c7"
			(mm1-proof (ltUp 4)))
		(theorem F sxL_3 () #"paLT c3 c7"
			(mm1-proof (ltUp 3)))
		(theorem F sxL_2 () #"paLT c2 c7"
			(mm1-proof (ltUp 2)))
		(theorem F sxL_1 () #"paLT c1 c7"
			(mm1-proof (ltUp 1)))
		(theorem F sxL_0 () #"paLT cz c7"
			(mm1-proof (ltUp 0)))
		(theorem F sxT_1 () #"c1 = u1"
			(fresh 'wrW_s0))
		(theorem F sxT_2 () #"c2 = u2"
			(fresh '(Teqtr (Tsuceq sxT_1) wrW_s1)))
		(theorem F sxT_3 () #"c3 = Tb1 u1"
			(fresh '(Teqtr (Tsuceq sxT_2) wrW_s2)))
		(theorem F sxT_4 () #"c4 = u4"
			(fresh '(Teqtr (Tsuceq sxT_3) wrW_s3)))
		(theorem F sxT_5 () #"c5 = Tb1 u2"
			(fresh '(Teqtr (Tsuceq sxT_4) wrW_s4)))
		(theorem F sxT_6 () #"c6 = Tb0 (Tb1 u1)"
			(fresh '(Teqtr (Tsuceq sxT_5) wrW_s5)))
		(theorem F sxT_7 () #"c7 = Tb1 (Tb1 u1)"
			(fresh '(Teqtr (Tsuceq sxT_6) wrW_s6)))
		(theorem F sxL_8 () #"ms c7 = u8"
			(fresh '(Teqtr (Tsuceq sxT_7) wrW_s7)))
		(theorem F sxL_7 () #"paLT c7 u8"
			(fresh '(mpbi (ordLtCongR sxL_8) (ordLtSuccSelf sxN_7))))
		(theorem F sxL_64 () #"pNat word_mod64 /\ paLT c7 word_mod64"
			(wrW_growN 61 'sxN_7 '(iani tu8 sxL_7)))
		(theorem F sxN_fin ((x set) (A class)) #"pNat A -> x = A -> finiteNat x"
			(fresh
				'(!! eex n @ exp @ mpbird (Lsyl bFin @ opsSame anr (Lsyl anr anl) (La1i mEqId)) (Lsyl anl anl))))
		(theorem F sxN_wb ((x set) (A class)) #"pNat A -> paLT A c7 -> x = A -> word_below word_mod64 x"
			(fresh
				'(exp @ exp @ iand (sylc sxN_fin anll anr)
					(mpbird (Lsyl word_ltCongL anr) (Lmpd (La1i @ anri sxL_64) (sylc ordTrans anll anlr))))))
		# Concrete word arithmetic below 7
		(theorem F sxA_lt64 ((A class) (nA #"pNat A") (lA #"paLT A c7")) #"paLT A word_mod64"
			(fresh (mp 'ordTrans 'nA 'lA '(anri sxL_64))))
		(theorem F sxA_add ((a b c set) (A B C class) (nC #"pNat C") (e #"pAdd A B = C") (lC #"paLT C c7"))
			#"a = A -> b = B -> word_addAt word_mod64 a b c -> c = C"
			(fresh
				`(exp @ exp
					,(ap 'word_remUnique '(La1i word_mod64Nat) '(word_belowNat (Lsyl anr (Lsyl anl anr)))
						'(La1i nC)
						'(mpbid (Lsyl word_remCongT (mEqTrd (sylc pAddEq anll anlr) (La1i e))) (Lsyl anr anr))
						(list 'La1i (mp 'word_remSmall 'word_mod64Nat 'nC '(sxA_lt64 nC lC)))))))
		(theorem F sxA_sNz ((P class) (nP #"pNat P")) #"~ ms P = mz"
			(fresh
				(list 'mt (list 'Lmpd (list 'La1i (mp 'ordLtSuccSelf 'nP)) '(bi1d ordLtCongR))
					(mp 'ordZeroLeast 'nP))))
		(theorem F sxA_remSelf () #"paRem word_mod64 word_mod64 mz"
			(fresh
				(list 'gWrap 'mEqId
					(list 'Teqtr (list 'Tadd0 (mp 'pMulNat '(pSuccNat pZeroNat) 'word_mod64Nat))
						'(Tmul11 word_mod64Nat)) 'word_m64Positive '(pSuccNat pZeroNat))))
		(theorem F sxA_sub ((n one m set) (P class) (nP #"pNat P"))
			#"n = ms P -> one = c1 -> word_subAt word_mod64 n one m -> m = P"
			(mm1-proof
				(let*
					((nm '(word_belowNat (Lsyl anr (Lsyl anl (Lsyl anl anr)))))
						(rem
							`(mpbid (Lsyl word_remCongT (mEqTrd (sylc pAddEq anlr (La1i mEqId)) (Dadd11 ,nm)))
								(Lsyl anr anr)))
						(nn '(Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anr anl))))))
						(c1
							(ap 'word_remUnique '(La1i word_mod64Nat) nn '(La1i pZeroNat)
								(list 'mpbid '(Lsyl word_remCongT anr) (list 'Lsyl rem 'anl))
								'(La1i sxA_remSelf)))
						(c2
							(ap 'word_remUnique '(La1i word_mod64Nat) nn
								(list 'Lsyl 'pSuccNat (list 'Lsyl nm 'anl)) (list 'Lsyl rem 'anl)
								(ap 'word_remSmall '(La1i word_mod64Nat) (list 'Lsyl 'pSuccNat (list 'Lsyl nm 'anl)) 'anr))))
					(fresh
						`(exp
							(exp
								(Lmpd ,(ap 'ordSuccBound nm '(Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anl anr))))) (eord (exp (sylc absurd (La1i (sxA_sNz nP)) (mEqTrd (Lsyl ir_eqcom (Lsyl anll anl)) ,c1))) (exp (Lsyl ir_eqcom (mpbid (Lsyl (pPeano2 nP) ,(list 'Lsyl nm 'anl)) (mEqTrd (Lsyl ir_eqcom (Lsyl anll anl)) ,c2))))))))))))
		# Lists given as classes
		(theorem F sxL_nthCongL ((L L2 J X class)) #"L = L2 -> (bk_nth L J X <-> bk_nth L2 J X)"
			(fresh
				'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d @ !! exeqd z @ !! exeqd j @ aneq1d @
					aneq1d ir_eqeq2)))
		(theorem F sxL_nthCongX ((L J X Y class)) #"X = Y -> (bk_nth L J X <-> bk_nth L J Y)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq2d ir_eqeq2)))
		(theorem F sxL_dropCongJ ((L J K class) (l set)) #"J = K -> (bk_drop L J l <-> bk_drop L K l)"
			(fresh '(!! exeqd z @ !! exeqd j @ aneq1d @ aneq2d ir_eqeq2)))
		(theorem F sxL_listCong ((L N K class)) #"N = K -> (bk_list L N <-> bk_list L K)"
			(fresh '(aneqd bNatCong (!! exeqd l @ aneq1d sxL_dropCongJ))))
		(define sxL_leq `(mEqTrd (Lsyl (bi1i ir_pairOp) anr) (sylc ir_pairEq ,(pr 2) ,(pr 1))))
		(theorem F sxL_nth0 ((A H X class))
			#"ir_isSet A -> ir_isSet H -> (bk_nth (ir_pair A H) mz X <-> X = A)"
			(mm1-proof
				(let*
					((base
							`(mpbid (Lsyl sxL_nthCongX ,(pr 2))
								(mpbid (Lsyl sxL_nthCongL ,sxL_leq) (Lsyl bk_nthZero anr)))))
					(fresh
						`(exp
							(!! opsUse a anl
								(!! opsUse h ,(pr 1) (!! opsUse l (La1i orderedPairExists) (ibid (exp (sylc bk_nthFun anr (Lsyl ,base anl))) (exp (mpbird (Lsyl sxL_nthCongX anr) (Lsyl ,base anl))))))))))))
		(theorem F sxL_nthS ((A H N X class))
			#"ir_isSet A -> ir_isSet H -> pNat N -> (bk_nth (ir_pair A H) (ms N) X <-> bk_nth H N X)"
			(fresh
				`(exp @ exp @ !! opsUse a anll @ !! opsUse h ,(pr 2) @ !! opsUse l (La1i orderedPairExists) @
					bitrd (Lsyl sxL_nthCongL (Lsyl ir_eqcom ,sxL_leq)) @ bitrd (sylc bk_nthSucc ,(pr 3) anr)
					(Lsyl sxL_nthCongL ,(pr 1)))))
		(theorem F sxL_dropS ((bound l h set) (L N A H class))
			#"pNat N -> ir_isSet A -> ir_isSet H -> bk_drop L N l -> l = ir_pair A H -> E. h (h = H /\ bk_drop L (ms N) h)"
			(fresh
				`(exp @ exp @ exp @ exp @ !! opsUse a ,(pr 3) @ Lmpd ,(pr 3) @ !! eximd h @ exp @ iand anr @
					mpbird (Lsyl bk_dropSucc ,(dl 6)) @ Lsyl (!! iex l) @ iand ,(pr 3) @ Lsyl (!! iex a) @
					sylibr ir_pairOp @ sylc ir_eqtr4 ,(pr 2) (sylc ir_pairEq ,(pr 1) anr))))
		(theorem F sxL_nthCongJ ((L J K X class)) #"J = K -> (bk_nth L J X <-> bk_nth L K X)"
			(fresh '(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d sxL_dropCongJ)))
		(theorem F sxA_ltS ((A Q class)) #"pNat A -> pNat Q -> (paLT A (ms Q) <-> paLT A Q \/ A = Q)"
			(fresh
				'(exp @ ibid
					(exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
						(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr)
						(exp @ orld @ ordSuccDown an3l anllr anr))
					(eord (exp @ word_cmpLtStep anll anr)
						(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))))))
		(theorem F sxA_lt4 ((A class)) #"pNat A -> paLT A c4 -> ((A = cz \/ A = c1) \/ A = c2) \/ A = c3"
			(fresh
				`(exp @ Lmpd (mpbid (sylc sxA_ltS anl (La1i sxN_3)) anr) @ orimd
					(exp @ Lmpd (mpbid (sylc sxA_ltS anll (La1i sxN_2)) anr) @ orimd
						(exp @ Lmpd (mpbid (sylc sxA_ltS ,(dl 3) (La1i sxN_1)) anr) @ orimd
							(exp @ sylc ordLtOne ,(dl 4) anr) idd) idd) idd)))
		(theorem F sxL4_3 () #"paLT c3 c4"
			(fresh '(ordLtSuccSelf sxN_3)))
		(theorem F sxL4_2 () #"paLT c2 c4"
			(mm1-proof (ltUp4 2)))
		(theorem F sxL4_1 () #"paLT c1 c4"
			(mm1-proof (ltUp4 1)))
		(theorem F sxL4_0 () #"paLT cz c4"
			(mm1-proof (ltUp4 0)))
		(theorem F sxP_eqS ((a b set) (A class)) #"a =s b -> (a = A <-> b = A)"
			(fresh
				'(ibid (exp @ sylc ir_eqtr (Lsyl ir_eqcom @ Lsyl (bi2i mSetEq) anl) anr)
					(exp @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl) anr))))
		# The program of `sum`: four blocks with distinct code values
		(define sxW '(ir_tWord ir_w64))
		(define sxSigL '(ir_l2 sx_w sx_w))
		(define sxSigD '(ir_l1 sx_w))
		(define sxMain
			'(ir_op (ir_fConst64 c3) cz
				(ir_op (ir_fConst64 cz) cz (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n1 ir_n2))))))
		(define sxLoop
			'(ir_op (ir_fConst64 cz) cz
				(ir_op ir_fEq64 (ir_l2 ir_n1 cz)
					(ir_op (ir_fAddr ir_n3 sx_sigD) cz
						(ir_op (ir_fAddr ir_n2 sx_sigL) cz
							(ir_br ir_n2 (ir_jmp ir_n1 (ir_l1 ir_n5)) (ir_jmp cz (ir_l2 ir_n5 ir_n4))))))))
		(define sxStep
			'(ir_op ir_fAdd64 (ir_l2 ir_n1 cz)
				(ir_op (ir_fConst64 c1) cz
					(ir_op ir_fSub64 (ir_l2 ir_n2 cz)
						(ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n3 ir_n1)))))))
		(define sxDone '(ir_op (ir_fConst64 c6) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz))))
		(define sxCodes '(cz ir_n1 ir_n2 ir_n3))
		(define sxSigs '(cz sx_sigL sx_sigL sx_sigD))
		(define sxBodies '(sx_main sx_loop sx_step sx_done))
		(define sxBlocks
			'((ir_block cz cz sx_main) (ir_block ir_n1 sx_sigL sx_loop) (ir_block ir_n2 sx_sigL sx_step)
				(ir_block ir_n3 sx_sigD sx_done)))
		(define-values (xp sxList)
			(letrec
				((xp
						(lambda (t)
							(let ((%m0 t))
								(cond ((and (pair? %m0) (equal? (car %m0) 'ir_tWord) (pair? (cdr %m0)) (null? (cdr (cdr %m0)))) (let* ((w (car (cdr %m0)))) (list 'ir_pair 'cz w))) ((and (pair? %m0) (equal? (car %m0) 'ir_w64) (null? (cdr %m0))) 'ir_n2) ((and (pair? %m0) (equal? (car %m0) 'ir_l1) (pair? (cdr %m0)) (null? (cdr (cdr %m0)))) (let* ((a (car (cdr %m0)))) (list 'ir_pair a 'cz))) ((and (pair? %m0) (equal? (car %m0) 'ir_l2) (pair? (cdr %m0)) (pair? (cdr (cdr %m0))) (null? (cdr (cdr (cdr %m0))))) (let* ((a (car (cdr %m0))) (b (car (cdr (cdr %m0))))) (list 'ir_pair a (list 'ir_pair b 'cz)))) ((and (pair? %m0) (equal? (car %m0) 'ir_op) (pair? (cdr %m0)) (pair? (cdr (cdr %m0))) (pair? (cdr (cdr (cdr %m0)))) (null? (cdr (cdr (cdr (cdr %m0)))))) (let* ((f (car (cdr %m0))) (a (car (cdr (cdr %m0)))) (k (car (cdr (cdr (cdr %m0)))))) (list 'ir_pair 'cz (list 'ir_pair f (list 'ir_pair a k))))) ((and (pair? %m0) (equal? (car %m0) 'ir_br) (pair? (cdr %m0)) (pair? (cdr (cdr %m0))) (pair? (cdr (cdr (cdr %m0)))) (null? (cdr (cdr (cdr (cdr %m0)))))) (let* ((i (car (cdr %m0))) (b (car (cdr (cdr %m0)))) (c (car (cdr (cdr (cdr %m0)))))) (list 'ir_pair 'ir_n2 (list 'ir_pair i (list 'ir_pair b c))))) ((and (pair? %m0) (equal? (car %m0) 'ir_jmp) (pair? (cdr %m0)) (pair? (cdr (cdr %m0))) (null? (cdr (cdr (cdr %m0))))) (let* ((i (car (cdr %m0))) (a (car (cdr (cdr %m0))))) (list 'ir_pair 'ir_n3 (list 'ir_pair i a)))) ((and (pair? %m0) (equal? (car %m0) 'ir_exit) (pair? (cdr %m0)) (null? (cdr (cdr %m0)))) (let* ((i (car (cdr %m0)))) (list 'ir_pair 'ir_n4 i))) ((and (pair? %m0) (equal? (car %m0) 'ir_block) (pair? (cdr %m0)) (pair? (cdr (cdr %m0))) (pair? (cdr (cdr (cdr %m0)))) (null? (cdr (cdr (cdr (cdr %m0)))))) (let* ((v (car (cdr %m0))) (s (car (cdr (cdr %m0)))) (b (car (cdr (cdr (cdr %m0)))))) (list 'ir_pair v (list 'ir_pair s b)))) ((and (pair? %m0) (equal? (car %m0) 'ir_fConst64) (pair? (cdr %m0)) (null? (cdr (cdr %m0)))) (let* ((l (car (cdr %m0)))) (list 'ir_pair 'ir_n1 l))) ((and (pair? %m0) (equal? (car %m0) 'ir_fEq64) (null? (cdr %m0))) '(ir_pair ir_n2 cz)) ((and (pair? %m0) (equal? (car %m0) 'ir_fAdd64) (null? (cdr %m0))) '(ir_pair ir_n3 cz)) ((and (pair? %m0) (equal? (car %m0) 'ir_fSub64) (null? (cdr %m0))) '(ir_pair ir_n4 cz)) ((and (pair? %m0) (equal? (car %m0) 'ir_fAddr) (pair? (cdr %m0)) (pair? (cdr (cdr %m0))) (null? (cdr (cdr (cdr %m0))))) (let* ((v (car (cdr %m0))) (s (car (cdr (cdr %m0))))) (list 'ir_pair 'ir_n8 (list 'ir_pair v s)))) ((and (pair? %m0) (equal? (car %m0) 'sx_w) (null? (cdr %m0))) sxW) ((and (pair? %m0) (equal? (car %m0) 'sx_sigL) (null? (cdr %m0))) sxSigL) ((and (pair? %m0) (equal? (car %m0) 'sx_sigD) (null? (cdr %m0))) sxSigD) ((and (pair? %m0) (equal? (car %m0) 'sx_main) (null? (cdr %m0))) sxMain) ((and (pair? %m0) (equal? (car %m0) 'sx_loop) (null? (cdr %m0))) sxLoop) ((and (pair? %m0) (equal? (car %m0) 'sx_step) (null? (cdr %m0))) sxStep) ((and (pair? %m0) (equal? (car %m0) 'sx_done) (null? (cdr %m0))) sxDone) ((and (pair? %m0) (equal? (car %m0) 'sx_L) (null? (cdr %m0))) (sxList sxBlocks)) (else (error "match: no arm matches" %m0))))))
					(sxList (lambda (es) (if (null? es) 'cz (list 'ir_pair (car es) (sxList (cdr es)))))))
				(values xp sxList)))
		(define (isS t)
			(if (mm1-atom? t)
				(let ((%m1 t))
					(cond ((equal? %m1 'cz) 'ir_czIsSet) ((equal? %m1 'c1) 'ir_c1IsSet)
						((equal? %m1 'c3) '(eximi anr sxN_3)) ((equal? %m1 'c6) '(eximi anr sxN_6))
						((equal? %m1 'ir_n1) 'ir_n1IsSet) ((equal? %m1 'ir_n2) 'ir_n2IsSet)
						((equal? %m1 'ir_n3) 'ir_n3IsSet) ((equal? %m1 'ir_n4) 'ir_n4IsSet)
						((equal? %m1 'ir_n5) 'ir_n5IsSet) ((equal? %m1 'ir_n8) 'ir_n8IsSet)
						((equal? %m1 'A0) 'hA0) ((equal? %m1 'A1) 'hA1) (#true (isS (xp (list t))))
						(else (error "match: no arm matches" %m1))))
				(let ((%m2 t))
					(cond
						((and (pair? %m2) (equal? (car %m2) 'ir_pair) (pair? (cdr %m2))
								(pair? (cdr (cdr %m2))) (null? (cdr (cdr (cdr %m2)))))
							(let* ((a (car (cdr %m2))) (b (car (cdr (cdr %m2)))))
								(list 'ir_pairIsSet (isS a) (isS b)))) (#true (isS (xp t)))
						(else (error "match: no arm matches" %m2))))))
		(define (tails es)
			(if (null? es) '(cz) (begin (define r (tails (cdr es))) (cons (list 'ir_pair (car es) (car r)) r))))
		(define (cnt l) (if (null? l) 0 (+ 1 (cnt (cdr l)))))
		(define (listGo es ts k i d e)
			(if (= i k)
				(list 'iand (list 'La1i (at "sxN_" k))
					(list 'Lsyl (list '!! 'iex (at "l" k)) (list 'iand d (list 'Lsyl '(bi2i ir_emptyCz) e))))
				(list '!! 'opsUse (at "l" (+ i 1))
					(ap 'sxL_dropS (list 'La1i (at "sxN_" i)) (list 'La1i (isS (mm1-nth i es)))
						(list 'La1i (isS (mm1-nth (+ i 1) ts))) d e)
					(listGo es ts k (+ i 1) '(Lsyl anr anr) '(Lsyl anl anr)))))
		(define (listPf es)
			(list '!! 'opsUse 'l0 'Lid (listGo es (tails es) (cnt es) 0 '(Lsyl (bi2i bk_dropZero) anr) 'anr)))
		(define (nthGo es ts j i)
			(if (= i j) (mp 'sxL_nth0 (isS (mm1-nth i es)) (isS (mm1-nth (+ i 1) ts)))
				(mp 'bitr (mp 'sxL_nthS (isS (mm1-nth i es)) (isS (mm1-nth (+ i 1) ts)) (at "sxN_" (- j i 1)))
					(nthGo es ts j (+ i 1)))))
		(define (nthPf es j) (nthGo es (tails es) j 0))
		(define (memL j)
			(list 'exp
				(list 'Lsyl (list 'bi1i (at "sxP_nth" j)) '(mpbid (Lsyl sxL_nthCongJ anr) (Lsyl anr anl)))))
		(define (memR j)
			(list 'Lmpd (list 'La1i (at "sxN_" j))
				(list '!! 'eximd 'j
					(list 'exp
						(list 'iand
							(list 'iand '(Lsyl anl anr)
								(list 'mpbird '(Lsyl word_ltCongL (Lsyl anr anr)) (list 'La1i (list 'mpbir '(ordLtCongR sxP_nb) (at "sxL4_" j)))))
							(list 'mpbird '(Lsyl sxL_nthCongJ (Lsyl anr anr))
								(list 'Lsyl (list 'bi2i (at "sxP_nth" j)) 'anl)))))))
		(define-values (unCase unPf sxOrIn inPf neP)
			(letrec
				((unCase
						(lambda (k j) (define bj (mm1-nth j sxBlocks))
							(define eqj
								(list 'Lsyl (list 'sxP_inj (isS (mm1-nth j sxCodes)) (isS (mm1-nth j sxSigs)) (isS (mm1-nth j sxBodies))) '(sylc ir_eqtr3 (Lsyl anl (Lsyl anr anl)) anr)))
							(list 'exp
								(if (= j k) (list 'Lsyl 'anr eqj) (list 'sylc 'absurd (list 'La1i (neP j k)) (list 'sylc 'ir_eqtr3 (list 'Lsyl 'anl eqj) (dl 3)))))))
					(unPf
						(lambda (k)
							(list 'exp
								(list '!! 'opsUse 'x 'anr (list 'Lmpd '(Lsyl (bi1i sxP_mem) (Lsyl anr anr)) (list 'eord (list 'eord (list 'eord (unCase k 0) (unCase k 1)) (unCase k 2)) (unCase k 3)))))))
					(sxOrIn
						(lambda (j)
							(let ((%m3 j))
								(cond ((equal? %m3 0) '(Lsyl orl (Lsyl orl orl))) ((equal? %m3 1) '(Lsyl orl (Lsyl orl orr))) ((equal? %m3 2) '(Lsyl orl orr)) ((equal? %m3 3) 'orr) (else (error "match: no arm matches" %m3))))))
					(inPf
						(lambda (k)
							(mp (list 'eximi (list 'iand 'Lid (list 'Lsyl '(bi2i sxP_mem) (sxOrIn k))))
								(isS (mm1-nth k sxBlocks)))))
					(neP
						(lambda (i j)
							(if (= i 0) 'ir_czNeS
								(if (= j 0) 'ir_sNeCz (mp 'ir_sNe (isS (mm1-nth (- i 1) sxCodes)) (isS (mm1-nth (- j 1) sxCodes)) (neP (- i 1) (- j 1))))))))
				(values unCase unPf sxOrIn inPf neP)))
		(theorem F sxP_list () #"bk_list sx_L c4"
			(fresh (mp (listPf sxBlocks) (isS 'sx_L))))
		(theorem F sxP_nb () #"bk_nb sx_L = c4"
			(fresh (mp 'bk_listLen 'sxP_list)))
		(theorem F sxP_nth0 ((X class)) #"bk_nth sx_L cz X <-> X = ir_block cz cz sx_main"
			(fresh (nthPf sxBlocks 0)))
		(theorem F sxP_nth1 ((X class)) #"bk_nth sx_L c1 X <-> X = ir_block ir_n1 sx_sigL sx_loop"
			(fresh (nthPf sxBlocks 1)))
		(theorem F sxP_nth2 ((X class)) #"bk_nth sx_L c2 X <-> X = ir_block ir_n2 sx_sigL sx_step"
			(fresh (nthPf sxBlocks 2)))
		(theorem F sxP_nth3 ((X class)) #"bk_nth sx_L c3 X <-> X = ir_block ir_n3 sx_sigD sx_done"
			(fresh (nthPf sxBlocks 3)))
		(theorem F sxP_memE ((b set) (bound j set))
			#"E. j (word_below (bk_nb sx_L) j /\ bk_nth sx_L j b) <-> ((b = ir_block cz cz sx_main \/ b = ir_block ir_n1 sx_sigL sx_loop) \/ b = ir_block ir_n2 sx_sigL sx_step) \/ b = ir_block ir_n3 sx_sigD sx_done"
			(fresh
				`(ibii
					(!! eex j @ Lmpd
						(sylc sxA_lt4 (Lsyl indNatCv @ Lsyl anl anl)
							(mpbid (La1i @ ordLtCongR sxP_nb) (Lsyl anr anl))) @ orimd
						(orimd (orimd ,(memL 0) ,(memL 1)) ,(memL 2)) ,(memL 3))
					(eori (eori (eori ,(memR 0) ,(memR 1)) ,(memR 2)) ,(memR 3)))))
		(theorem F sxP_mem ((x set))
			#"x ec. bk_prog sx_L <-> ((x = ir_block cz cz sx_main \/ x = ir_block ir_n1 sx_sigL sx_loop) \/ x = ir_block ir_n2 sx_sigL sx_step) \/ x = ir_block ir_n3 sx_sigD sx_done"
			(fresh
				'(!! clabE b @ bitrd (La1i sxP_memE) @ oreqd (oreqd (oreqd sxP_eqS sxP_eqS) sxP_eqS) sxP_eqS)))
		(theorem F sxP_inj
			((v S b set) (V S2 B class) (h1 #"ir_isSet V") (h2 #"ir_isSet S2") (h3 #"ir_isSet B"))
			#"ir_block v S b = ir_block V S2 B -> v = V /\ (S = S2 /\ b = B)"
			(fresh
				'(Lsyl (anim2 (ir_pairInjC ir_setIsSet ir_setIsSet h2 h3))
					(ir_pairInjC ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet) h1 (ir_pairIsSet h2 h3)))))
		(theorem F sxP_in0 () #"ir_block cz cz sx_main e. bk_prog sx_L"
			(fresh (inPf 0)))
		(theorem F sxP_in1 () #"ir_block ir_n1 sx_sigL sx_loop e. bk_prog sx_L"
			(fresh (inPf 1)))
		(theorem F sxP_in2 () #"ir_block ir_n2 sx_sigL sx_step e. bk_prog sx_L"
			(fresh (inPf 2)))
		(theorem F sxP_in3 () #"ir_block ir_n3 sx_sigD sx_done e. bk_prog sx_L"
			(fresh (inPf 3)))
		(theorem F sxP_un0 ((v S b set)) #"v = cz -> ir_block v S b e. bk_prog sx_L -> S = cz /\ b = sx_main"
			(fresh (unPf 0)))
		(theorem F sxP_un1 ((v S b set))
			#"v = ir_n1 -> ir_block v S b e. bk_prog sx_L -> S = sx_sigL /\ b = sx_loop"
			(fresh (unPf 1)))
		(theorem F sxP_un2 ((v S b set))
			#"v = ir_n2 -> ir_block v S b e. bk_prog sx_L -> S = sx_sigL /\ b = sx_step"
			(fresh (unPf 2)))
		(theorem F sxP_un3 ((v S b set))
			#"v = ir_n3 -> ir_block v S b e. bk_prog sx_L -> S = sx_sigD /\ b = sx_done"
			(fresh (unPf 3)))
		# Existential elimination into a context that does not mention the bound variables
		(theorem F sxU2 ((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			(fresh '(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h)))
		(theorem F sxU3
			((bound x y z set) (G Q wff) (P (wff x y z)) (n #"G -> E. x E. y E. z P") (h #"G /\ P -> Q"))
			#"G -> Q"
			(fresh '(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ Lcom12 @ exp h)))
		(theorem F sxQ_pull ((bound y set) (a wff) (B (wff y))) #"a /\ E. y B -> E. y (a /\ B)"
			(fresh '(Lsyl alanex (anim1 ial))))
		# Reading entries back from list facts
		(def F local sxF_finC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F sxF_finAt ((n v set)) #"iterEdge n v sxF_finC <-> finiteNat n"
			(fresh '(!! relationAt a b @ exp @ Lsyl bFin anl)))
		(theorem F sxF_finStable ((z set) (R class)) #"foldStable z R sxF_finC"
			(fresh
				'(iani (!! ax_gen e (Lsyl (bi2i sxF_finAt) finiteZero))
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl (bi2i sxF_finAt)
						@ sylc finiteStep (Lsyl (bi1i sxF_finAt) anl) anr))))
		(theorem F sxF_foldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			(fresh '(Lsyl (bi1i sxF_finAt) (foldInduction sxF_finStable))))
		(theorem F sxD_nthNat ((L J X class)) #"bk_nth L J X -> pNat J"
			(fresh
				'(!! eex l @ !! eex r @ !! eex x @ Lsyl
					(!! eex z @ !! eex j @ mpbid (Lsyl bNatCong anlr) (Lsyl indNatCv (Lsyl sxF_foldFin anr)))
					(Lsyl anl anl))))
		(theorem F sxD_0 ((bound r set) (q x set)) #"bk_nth q mz x -> E. r zOp x r q"
			(fresh
				'(!! eex l @ eximi @ !! eex x2 @ mpbid (Lsyl opCongA (Lsyl (bi1i mSetEq) anlr)) @ mpbid
					(Lsyl opCongP (Lsyl (bi1i mSetEq) (Lsyl (bi1i bk_dropZero) anll))) anr)))
		(theorem F sxD_1 ((bound r2 set) (q x0 r x set)) #"zOp x0 r q -> bk_nth q c1 x -> E. r2 zOp x r2 r"
			(fresh '(exp @ Lsyl sxD_0 @ mpbid (sylc bk_nthSucc (La1i sxN_0) anl) anr)))
		(theorem F sxD_drop1 ((q x0 r m set)) #"zOp x0 r q -> bk_drop q c1 m -> m =s r"
			(fresh
				'(exp @ !! sxU2 m2 x (Lsyl (eximi sxQ_pull) @ mpbid (La1i @ bk_dropSucc sxN_0) anr) @ Lsyl anr
					@ sylc opInject
					(mpbid (Lsyl opCongP @ Lsyl (bi1i mSetEq) @ Lsyl (bi1i bk_dropZero) (Lsyl anl anr))
						(Lsyl anr anr)) (Lsyl anl anl))))
		(theorem F sxD_drop2 ((q x0 r x1 r2 l set)) #"zOp x0 r q -> zOp x1 r2 r -> bk_drop q c2 l -> l =s r2"
			(fresh
				'(exp @ exp @ !! sxU2 m x (Lsyl (eximi sxQ_pull) @ mpbid (La1i @ bk_dropSucc sxN_1) anr) @
					Lsyl anr @ sylc opInject
					(mpbid (Lsyl opCongP @ sylc sxD_drop1 (Lsyl anll anl) (Lsyl anl anr)) (Lsyl anr anr))
					(Lsyl anlr anl))))
		(theorem F sxD_arg
			((bound t y u i set) (G (wff t)) (g aa w q v set) (I class) (ha #"G -> bk_argv g aa w q")
				(hw #"G -> word_below (bk_len aa) t") (hy #"G -> bk_nth aa t y -> ir_look g y u -> u = v")
				(hi #"G -> bk_nth q i u -> pAdd (pAdd i t) u1 = bk_len aa -> i = I"))
			#"G -> bk_nth q I v"
			(fresh
				'(!! sxU3 y u i (Lsyl (eximi @ eximi sxQ_pull) @ Lmpd hw (Lsyl (!! eal t) (Lsyl anl ha))) @
					mpbid
					(Lsyl sxL_nthCongX
						(Lmpd (Lsyl anr @ Lsyl anl anr) (Lmpd (Lsyl anl @ Lsyl anl anr) (Lsyl hy anl)))) @
					mpbid
					(Lsyl sxL_nthCongJ
						(Lmpd (Lsyl anl @ Lsyl anr anr) (Lmpd (Lsyl anr @ Lsyl anr anr) (Lsyl hi anl))))
					(Lsyl anr @ Lsyl anr anr))))
		(theorem F sxA_bit ((c set)) #"c = c1 \/ c = cz -> word_below word_mod1 c"
			(fresh
				'(eori
					(iand (sylc sxN_fin (La1i sxN_1) Lid)
						(mpbird (Lsyl word_ltCongL Lid) (La1i word_bound1w1)))
					(iand (sylc sxN_fin (La1i sxN_0) Lid)
						(mpbird (Lsyl word_ltCongL Lid) (La1i word_bound0w1))))))
		(theorem F sxB_n0 () #"bk_num cz = cz"
			(fresh 'bk_numZero))
		(theorem F sxB_n1 () #"bk_num c1 = ir_n1"
			(fresh '(ir_eqtr (bk_numSucc sxN_0) (ir_pairEq mEqId sxB_n0))))
		(theorem F sxB_n2 () #"bk_num c2 = ir_n2"
			(fresh '(ir_eqtr (bk_numSucc sxN_1) (ir_pairEq mEqId sxB_n1))))
		(theorem F sxB_n3 () #"bk_num c3 = ir_n3"
			(fresh '(ir_eqtr (bk_numSucc sxN_2) (ir_pairEq mEqId sxB_n2))))
		(theorem F sxB_n4 () #"bk_num c4 = ir_n4"
			(fresh '(ir_eqtr (bk_numSucc sxN_3) (ir_pairEq mEqId sxB_n3))))
		(theorem F sxB_n5 () #"bk_num c5 = ir_n5"
			(fresh '(ir_eqtr (bk_numSucc sxN_4) (ir_pairEq mEqId sxB_n4))))
		# Jump arguments
		(theorem F sxL2_1 () #"paLT c1 c2"
			(fresh '(ordLtSuccSelf sxN_1)))
		(theorem F sxL2_0 () #"paLT cz c2"
			(fresh '(ordTrans sxN_0 (ordLtSuccSelf sxN_0) sxL2_1)))
		(theorem F sxA_ix ((G wff) (I class) (ni #"G -> pNat I")) #"G -> pAdd I u1 = ms I"
			(fresh '(mEqTrd (La1i @ Taddeq2 Tb10) (Dadd12 ni))))
		(theorem F sxA_i20
			((G wff) (i t set) (L class) (ni #"G -> pNat i") (ht #"G -> t = cz") (hl #"G -> L = c2"))
			#"G -> pAdd (pAdd i t) u1 = L -> i = c1"
			(fresh
				'(exp @ mpbid (sylc pPeano2 (Lsyl ni anl) (La1i sxN_1)) @ mEqTrd
					(opsSym @ mEqTrd
						(Lsyl Taddeq1 @ mEqTrd (Lsyl Taddeq2 (Lsyl ht anl)) (Dadd02 (Lsyl ni anl)))
						(sxA_ix (Lsyl ni anl))) (mEqTrd anr (Lsyl hl anl)))))
		(theorem F sxA_i10
			((G wff) (i t set) (L class) (ni #"G -> pNat i") (ht #"G -> t = cz") (hl #"G -> L = c1"))
			#"G -> pAdd (pAdd i t) u1 = L -> i = cz"
			(fresh
				'(exp @ mpbid (sylc pPeano2 (Lsyl ni anl) (La1i sxN_0)) @ mEqTrd
					(opsSym @ mEqTrd
						(Lsyl Taddeq1 @ mEqTrd (Lsyl Taddeq2 (Lsyl ht anl)) (Dadd02 (Lsyl ni anl)))
						(sxA_ix (Lsyl ni anl))) (mEqTrd anr (Lsyl hl anl)))))
		(theorem F sxA_i21
			((G wff) (i t set) (L class) (ni #"G -> pNat i") (ht #"G -> t = c1") (hl #"G -> L = c2"))
			#"G -> pAdd (pAdd i t) u1 = L -> i = cz"
			(fresh
				'(exp @ mpbid (sylc pPeano2 (Lsyl ni anl) (La1i sxN_0)) @ mpbid
					(sylc pPeano2 (Lsyl pSuccNat @ Lsyl ni anl) (La1i sxN_1)) @ mEqTrd
					(opsSym @ mEqTrd
						(Lsyl Taddeq1 @ mEqTrd (Lsyl Taddeq2 (Lsyl ht anl)) (Dadd12 (Lsyl ni anl)))
						(sxA_ix (Lsyl pSuccNat @ Lsyl ni anl))) (mEqTrd anr (Lsyl hl anl)))))
		(theorem F sxJ_l2 ((bound aa set) (A0 A1 class) (hA0 #"ir_isSet A0") (hA1 #"ir_isSet A1"))
			#"aa = ir_l2 A0 A1 -> bk_list aa (bk_len aa) /\ bk_len aa = c2"
			(fresh
				`(Lsyl (iand (mpbird (Lsyl sxL_listCong bk_listLen) Lid) bk_listLen)
					(!! opsUse l0 (La1i ir_setIsSet)
						,(listGo '(A0 A1) (tails '(A0 A1)) 2 0 '(Lsyl (bi2i bk_dropZero) anr)
							'(sylc ir_eqtr anr anl))))))
		(theorem F sxJ_l1 ((bound aa set) (A0 class) (hA0 #"ir_isSet A0"))
			#"aa = ir_l1 A0 -> bk_list aa (bk_len aa) /\ bk_len aa = c1"
			(fresh
				`(Lsyl (iand (mpbird (Lsyl sxL_listCong bk_listLen) Lid) bk_listLen)
					(!! opsUse l0 (La1i ir_setIsSet)
						,(listGo '(A0) (tails '(A0)) 1 0 '(Lsyl (bi2i bk_dropZero) anr)
							'(sylc ir_eqtr anr anl))))))
		(define sxNth20 (mp 'sxL_nth0 'hA0 (isS '(ir_pair A1 cz))))
		(define sxNth21
			(mp 'bitr (mp 'sxL_nthS 'hA0 (isS '(ir_pair A1 cz)) 'sxN_0) (mp 'sxL_nth0 'hA1 'ir_czIsSet)))
		(define sxNth10 (mp 'sxL_nth0 'hA0 'ir_czIsSet))
		(define (allCase nt hA nN eA hh uu)
			(list 'exp
				(list 'Lmpd (list 'La1i hA)
					(list '!! 'eximd 'y
						(list 'exp
							(list '! 'put 'u uu '_ '_
								(list 'Lcom12 (list 'exp (list 'iand (list 'mpbird (list 'Lsyl 'sxL_nthCongJ (pr 2)) (list 'mpbird (list 'Lsyl 'sxL_nthCongL (list 'Lsyl 'ha (dl 4))) (list 'Lsyl (list 'bi2i nt) (pr 1)))) (list 'mpbird (ap 'ir_lookCong '(La1i eqid) '(La1i eqid) (pr 0)) (list 'mpbird (ap 'bk_lookNth (list 'La1i nN) (list 'sylc 'ir_eqtr (pr 1) (list 'La1i eA))) (list 'Lsyl hh (dl 4)))))))))))))
		(theorem F sxJ_all2
			((bound i y u aa set) (G (wff aa)) (g set) (A0 A1 N0 N1 class) (u0 u1 set) (hA0 #"ir_isSet A0")
				(hA1 #"ir_isSet A1") (n0 #"pNat N0") (n1 #"pNat N1") (e0 #"A0 = bk_num N0")
				(e1 #"A1 = bk_num N1") (ha #"G -> aa = ir_l2 A0 A1") (h0 #"G -> bk_nth g N0 u0")
				(h1 #"G -> bk_nth g N1 u1"))
			#"G -> A. i (word_below (bk_len aa) i -> E. y E. u (bk_nth aa i y /\ ir_look g y u))"
			(mm1-proof
				(let* ((ni '(Lsyl indNatCv (Lsyl anl anr))))
					(fresh
						`(!! iald i
							(exp
								(Lmpd (Lmpd (mpbid (sylc sxA_ltS ,ni (La1i sxN_1)) (mpbid (Lsyl ordLtCongR (Lsyl anr (Lsyl (sxJ_l2 hA0 hA1) (Lsyl ha anl)))) (Lsyl anr anr))) (orimd (exp (sylc ordLtOne (Lsyl ,ni anl) anr)) idd)) (eord ,(allCase sxNth20 'hA0 'n0 'e0 'h0 'u0) ,(allCase sxNth21 'hA1 'n1 'e1 'h1 'u1)))))))))
		(theorem F sxJ_all1
			((bound i y u aa set) (G (wff aa)) (g set) (A0 N0 class) (u0 set) (hA0 #"ir_isSet A0")
				(n0 #"pNat N0") (e0 #"A0 = bk_num N0") (ha #"G -> aa = ir_l1 A0") (h0 #"G -> bk_nth g N0 u0"))
			#"G -> A. i (word_below (bk_len aa) i -> E. y E. u (bk_nth aa i y /\ ir_look g y u))"
			(fresh
				`(!! iald i @ exp @ Lmpd
					(sylc ordLtOne (Lsyl indNatCv (Lsyl anl anr))
						(mpbid (Lsyl ordLtCongR (Lsyl anr (Lsyl (sxJ_l1 hA0) (Lsyl ha anl)))) (Lsyl anr anr)))
					,(allCase sxNth10 'hA0 'n0 'e0 'h0 'u0))))
		# Entries `[a, w]` and `[a, b, w]`, configurations at code value `V`
		(def F local sxE1 ((a w e set) (dummy t z set)) wff
			#"E. t E. z ((zEmpty z /\ zOp w z t) /\ zOp a t e)")
		(def F local sxE2 ((a b w e set) (dummy r t z set)) wff
			#"E. r E. t E. z (((zEmpty z /\ zOp w z t) /\ zOp b t r) /\ zOp a r e)")
		(def F local sxCf ((V class) (d e set) (dummy v set)) wff #"E. v (v = V /\ zOp v e d)")
		(theorem F sxL1_0 () #"paLT cz c1"
			(fresh '(ordLtSuccSelf sxN_0)))
		(define (decArg tv tpr tnat tlt len nthT eA nA hh ix ctxLen)
			(list '!! 'sxD_arg tv 'y 'u 'i (list 'Lsyl 'hq (dl ctxLen))
				(list 'iand (list 'sylc 'sxN_fin (list 'La1i tnat) tpr)
					(list 'mpbird (list 'Lsyl 'word_ltCongL tpr)
						(list 'mpbird (list 'Lsyl 'ordLtCongR len) (list 'La1i tlt))))
				(list 'exp
					(list 'exp
						(list 'sylc 'bk_nthFun
							(list 'mpbid
								(ap 'bk_lookNth (list 'La1i nA) (list 'sylc 'ir_eqtr (list 'Lsyl (list 'bi1i nthT) (list 'mpbid (list 'Lsyl 'sxL_nthCongJ (list 'Lsyl tpr 'anll)) (list 'mpbid (list 'Lsyl 'sxL_nthCongL (list 'Lsyl 'ha (list 'Lsyl (dl ctxLen) 'anll))) 'anlr))) (list 'La1i eA)))
								'anr) (list 'Lsyl hh (list 'Lsyl (dl ctxLen) 'anll)))))
				(list 'exp
					(list 'exp
						(list 'Lmpd 'anr
							(list ix '(Lsyl sxD_nthNat anlr) (list 'Lsyl tpr 'anll) (list 'Lsyl len 'anll)))))))
		(theorem F sxJ_dec2
			((bound aa set) (G (wff aa)) (g w q u0 u1 set) (A0 A1 N0 N1 class) (hA0 #"ir_isSet A0")
				(hA1 #"ir_isSet A1") (n0 #"pNat N0") (n1 #"pNat N1") (e0 #"A0 = bk_num N0")
				(e1 #"A1 = bk_num N1") (ha #"G -> aa = ir_l2 A0 A1") (h0 #"G -> bk_nth g N0 u0")
				(h1 #"G -> bk_nth g N1 u1") (hq #"G -> bk_argv g aa w q"))
			#"G -> sxE2 u1 u0 w q"
			(mm1-proof
				(let* ((len `(Lsyl anr (Lsyl (sxJ_l2 hA0 hA1) (Lsyl ha ,(dl 2))))))
					(fresh
						`(!! opsUse t0 (La1i ir_czIsSet)
							(!! opsUse t1 (La1i ir_c1IsSet)
								(Lmpd (Lsyl sxD_0 ,(decArg 't1 'anr 'sxN_1 'sxL2_1 len sxNth21 'e1 'n1 'h1 'sxA_i21 2)) (!! eximd r (exp (Lmpd (sylc sxD_1 anr (Lsyl ,(decArg 't0 (pr 1) 'sxN_0 'sxL2_0 len sxNth20 'e0 'n0 'h0 'sxA_i20 2) anl)) (!! eximd t (exp (Lmpd (Lsyl anr (Lsyl hq ,(dl 4))) (Lcom12 (!! eex l (Lcom12 (!! eximd z (exp (iand (iand (iand ,(pr 0 'anr 'anr) (mpbid (Lsyl opCongP ,(ap 'sxD_drop2 (pr 2) (pr 1) (list 'mpbid (list 'Lsyl 'sxL_dropCongJ (list 'Lsyl len (dl 3))) (pr 0 'anl)))) ,(pr 0 'anr 'anl))) ,(pr 1)) ,(pr 2))))))))))))))))))))
		(theorem F sxJ_dec1
			((bound aa set) (G (wff aa)) (g w q u0 set) (A0 N0 class) (hA0 #"ir_isSet A0") (n0 #"pNat N0")
				(e0 #"A0 = bk_num N0") (ha #"G -> aa = ir_l1 A0") (h0 #"G -> bk_nth g N0 u0")
				(hq #"G -> bk_argv g aa w q"))
			#"G -> sxE1 u0 w q"
			(mm1-proof
				(let* ((len '(Lsyl anr (Lsyl (sxJ_l1 hA0) (Lsyl ha anl)))))
					(fresh
						`(!! opsUse t0 (La1i ir_czIsSet)
							(Lmpd
								(Lsyl sxD_0 ,(decArg 't0 'anr 'sxN_0 'sxL1_0 len sxNth10 'e0 'n0 'h0 'sxA_i10 1))
								(!! eximd t (exp (Lmpd (Lsyl anr (Lsyl hq ,(dl 2))) (Lcom12 (!! eex l (Lcom12 (!! eximd z (exp (iand (iand ,(pr 0 'anr 'anr) (mpbid (Lsyl opCongP ,(ap 'sxD_drop1 (pr 1) (list 'mpbid (list 'Lsyl 'sxL_dropCongJ (list 'Lsyl len (dl 2))) (pr 0 'anl)))) ,(pr 0 'anr 'anl))) ,(pr 1))))))))))))))))
		# One node of a block, in continuation-passing form: the code phase at term `T` with environment `g`
		(def F local sxS ((T class) (g w s set) (dummy n t z set)) wff
			#"E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = T /\ ir_state z t g w n s))")
		(theorem F sxJ_jc ((o v q d set)) #"yJmp o v q -> yJc o d -> zOp v q d"
			(fresh '(!! eex c @ exp @ mpbid (Lsyl opCongP (sylc yJcInj anlr anr)) anll)))
		(define (lk a al)
			(if (null? al) #false (if (equal? (car (car al)) a) (car (cdr (car al))) (lk a (cdr al)))))
		(define-values (hasV hasVL)
			(letrec
				((hasV (lambda (t al) (if (mm1-atom? t) (if (lk t al) #true #false) (hasVL (cdr t) al))))
					(hasVL
						(lambda (l al) (if (null? l) #false (if (hasV (car l) al) #true (hasVL (cdr l) al))))))
				(values hasV hasVL)))
		(define (eqC t al)
			(if (not (hasV t al)) '(La1i mEqId)
				(if (mm1-atom? t) (lk t al)
					(let ((%m4 t))
						(cond
							((and (pair? %m4) (equal? (car %m4) 'ir_pair) (pair? (cdr %m4)) (pair? (cdr (cdr %m4))) (null? (cdr (cdr (cdr %m4)))))
								(let* ((a (car (cdr %m4))) (b (car (cdr (cdr %m4))))) (list 'sylc 'ir_pairEq (eqC a al) (eqC b al))))
							(#true (eqC (xp t) al)) (else (error "match: no arm matches" %m4)))))))
		(define (bz m) (pr m 'anl 'anl))
		(define (bn m) (pr m 'anl 'anr))
		(define (bt m) (pr m 'anr 'anl))
		(define (bs m) (pr m 'anr 'anr))
		(define (bout m) (pr (+ m 1)))
		(define (bG m) (dl (+ m 3)))
		(define (wOpen body) (list 'exp (list 'exp (list '!! 'sxU3 'z 'n 't (pr 1) body))))
		(define (mkS m tv teq st)
			(list 'Lsyl '(!! iex z)
				(list 'Lsyl '(!! iex n)
					(list 'Lsyl (list '!! 'iex tv) (list 'iand (list 'iand (bz m) (bn m)) (list 'iand teq st))))))
		(define (outS m all) (list 'mpbid (list 'Lsyl '(!! eal o) all) (bout m)))
		(define (teqS m t al) (list 'sylc 'ir_eqtr4 (bt m) (eqC t al)))
		(define (lookS nX eX xp hx m)
			(list 'mpbird (ap 'bk_lookNth (list 'La1i nX) (list 'sylc 'ir_eqtr xp (list 'La1i eX)))
				(list 'Lsyl hx (bG m))))
		(define (binPf lem op)
			(wOpen
				(list '!! 'opsUse 'x '(La1i hX)
					(list '!! 'opsUse 'y '(La1i hY)
						(list '!! 'opsUse 'k '(La1i hK)
							(list '!! 'sxU3 'c 'g2 's2
								(ap lem (bz 3) (bn 3) (lookS 'nX 'eX (pr 2) 'hx 3) (lookS 'nY 'eY (pr 1) 'hy 3) (list 'Lsyl 'ha (bG 3)) (list 'Lsyl 'hb (bG 3)) (teqS 3 (list 'ir_op op '(ir_l2 x y) 'k) (list (list 'x (pr 2)) (list 'y (pr 1)) (list 'k (pr 0)))) (bs 3))
								(ap 'h (list 'iand (bG 4) (pr 0 'anl)) (mkS 4 'k (pr 1) (pr 0 'anr 'anl)) (outS 4 (pr 0 'anr 'anr)))))))))
		(theorem F sxW_c64
			((bound o l g2 s2 set) (P L K class) (G wff) (R (wff o)) (g w s set) (hL #"ir_isSet L")
				(hK #"ir_isSet K") (hb #"l = L -> word_below word_mod64 l")
				(h #"G /\ (l = L /\ zOp l g g2) -> sxS K g2 w s2 -> ir_out word_V P s2 o -> R"))
			#"G -> sxS (ir_op (ir_fConst64 L) cz K) g w s -> ir_out word_V P s o -> R"
			(fresh
				(wOpen
					(list '!! 'opsUse 'l '(La1i hL)
						(list '!! 'opsUse 'k '(La1i hK)
							(list '!! 'sxU2 'g2 's2
								(ap 'bk_srcConst64 (bz 2) (bn 2) (list 'Lsyl 'hb (pr 1)) (teqS 2 '(ir_op (ir_fConst64 l) cz k) (list (list 'l (pr 1)) (list 'k (pr 0)))) (bs 2))
								(ap 'h (list 'iand (bG 3) (list 'iand (pr 2) (pr 0 'anl 'anl))) (mkS 3 'k (pr 1) (pr 0 'anl 'anr)) (outS 3 (pr 0 'anr)))))))))
		(theorem F sxW_addr
			((bound o v g2 s2 set) (P V S B K class) (G wff) (R (wff o)) (g w s set) (hV #"ir_isSet V")
				(hS #"ir_isSet S") (hB #"ir_isSet B") (hK #"ir_isSet K") (hm #"ir_block V S B e. P")
				(h #"G /\ (v = V /\ zOp v g g2) -> sxS K g2 w s2 -> ir_out word_V P s2 o -> R"))
			#"G -> sxS (ir_op (ir_fAddr V S) cz K) g w s -> ir_out word_V P s o -> R"
			(fresh
				(wOpen
					(list '!! 'opsUse 'v '(La1i hV)
						(list '!! 'opsUse 'q '(La1i hS)
							(list '!! 'opsUse 'k '(La1i hK)
								(list '!! 'opsUse 'b '(La1i hB) (list '!! 'sxU2 'g2 's2 (ap 'bk_srcAddr (bz 4) (bn 4) (list 'Lsyl '(!! iex b) (list 'mpbird (list 'Lsyl 'ir_elCong (eqC '(ir_block v q b) (list (list 'v (pr 3)) (list 'q (pr 2)) (list 'b (pr 0))))) '(La1i hm))) (teqS 4 '(ir_op (ir_fAddr v q) cz k) (list (list 'v (pr 3)) (list 'q (pr 2)) (list 'k (pr 1)))) (bs 4)) (ap 'h (list 'iand (bG 5) (list 'iand (pr 4) (pr 0 'anl 'anl))) (mkS 5 'k (pr 2) (pr 0 'anl 'anr)) (outS 5 (pr 0 'anr)))))))))))
		(theorem F sxW_add
			((bound o c g2 s2 set) (P X Y K NX NY class) (G wff) (R (wff o)) (g w s a b set)
				(hX #"ir_isSet X") (hY #"ir_isSet Y") (hK #"ir_isSet K") (nX #"pNat NX") (nY #"pNat NY")
				(eX #"X = bk_num NX") (eY #"Y = bk_num NY") (hx #"G -> bk_nth g NX a")
				(hy #"G -> bk_nth g NY b") (ha #"G -> word_below word_mod64 a")
				(hb #"G -> word_below word_mod64 b")
				(h
					#"G /\ (word_addAt word_mod64 a b c /\ zOp c g g2) -> sxS K g2 w s2 -> ir_out word_V P s2 o -> R"))
			#"G -> sxS (ir_op ir_fAdd64 (ir_l2 X Y) K) g w s -> ir_out word_V P s o -> R"
			(fresh (binPf 'bk_srcAdd 'ir_fAdd64)))
		(theorem F sxW_sub
			((bound o c g2 s2 set) (P X Y K NX NY class) (G wff) (R (wff o)) (g w s a b set)
				(hX #"ir_isSet X") (hY #"ir_isSet Y") (hK #"ir_isSet K") (nX #"pNat NX") (nY #"pNat NY")
				(eX #"X = bk_num NX") (eY #"Y = bk_num NY") (hx #"G -> bk_nth g NX a")
				(hy #"G -> bk_nth g NY b") (ha #"G -> word_below word_mod64 a")
				(hb #"G -> word_below word_mod64 b")
				(h
					#"G /\ (word_subAt word_mod64 a b c /\ zOp c g g2) -> sxS K g2 w s2 -> ir_out word_V P s2 o -> R"))
			#"G -> sxS (ir_op ir_fSub64 (ir_l2 X Y) K) g w s -> ir_out word_V P s o -> R"
			(fresh (binPf 'bk_srcSub 'ir_fSub64)))
		(theorem F sxW_eq
			((bound o c g2 s2 set) (P X Y K NX NY class) (G wff) (R (wff o)) (g w s a b set)
				(hX #"ir_isSet X") (hY #"ir_isSet Y") (hK #"ir_isSet K") (nX #"pNat NX") (nY #"pNat NY")
				(eX #"X = bk_num NX") (eY #"Y = bk_num NY") (hx #"G -> bk_nth g NX a")
				(hy #"G -> bk_nth g NY b") (ha #"G -> word_below word_mod64 a")
				(hb #"G -> word_below word_mod64 b")
				(h
					#"G /\ ((a = b /\ c = c1 \/ ~ a = b /\ c = cz) /\ zOp c g g2) -> sxS K g2 w s2 -> ir_out word_V P s2 o -> R"))
			#"G -> sxS (ir_op ir_fEq64 (ir_l2 X Y) K) g w s -> ir_out word_V P s o -> R"
			(fresh (binPf 'bk_srcEq 'ir_fEq64)))
		(theorem F sxW_br
			((bound o s2 set) (P X B C NX class) (G wff) (R (wff o)) (g w s c set) (hX #"ir_isSet X")
				(hB #"ir_isSet B") (hC #"ir_isSet C") (nX #"pNat NX") (eX #"X = bk_num NX")
				(hx #"G -> bk_nth g NX c") (hc #"G -> c = c1 \/ c = cz")
				(h1 #"G /\ c = c1 -> sxS B g w s2 -> ir_out word_V P s2 o -> R")
				(h2 #"G /\ c = cz -> sxS C g w s2 -> ir_out word_V P s2 o -> R"))
			#"G -> sxS (ir_br X B C) g w s -> ir_out word_V P s o -> R"
			(mm1-proof
				(let*
					((br
							(ap 'bk_srcBr (bz 3) (bn 3) (lookS 'nX 'eX (pr 2) 'hx 3)
								(list 'Lsyl 'sxA_bit (list 'Lsyl 'hc (bG 3)))
								(teqS 3 '(ir_br x bb cc) (list (list 'x (pr 2)) (list 'bb (pr 1)) (list 'cc (pr 0))))
								(bs 3))))
					(fresh
						(wOpen
							(list '!! 'opsUse 'x '(La1i hX)
								(list '!! 'opsUse 'bb '(La1i hB) (list '!! 'opsUse 'cc '(La1i hC) (list 'Lmpd (list 'Lsyl 'hc (bG 3)) (list 'eord (list 'exp (list '!! 'opsUse 's2 (list 'Lmpd 'anr (list 'Lsyl 'anl (list 'Lsyl br 'anl))) (ap 'h1 (list 'iand (bG 5) (pr 1)) (mkS 5 'bb (pr 3) (pr 0 'anl)) (outS 5 (pr 0 'anr))))) (list 'exp (list '!! 'opsUse 's2 (list 'Lmpd 'anr (list 'Lsyl 'anr (list 'Lsyl br 'anl))) (ap 'h2 (list 'iand (bG 5) (pr 1)) (mkS 5 'cc (pr 2) (pr 0 'anl)) (outS 5 (pr 0 'anr)))))))))))))))
		(theorem F sxW_exit
			((bound o set) (P X NX class) (G wff) (R (wff o)) (g w s c set) (hX #"ir_isSet X") (nX #"pNat NX")
				(eX #"X = bk_num NX") (hx #"G -> bk_nth g NX c") (hr #"G -> yExit word_V o c -> R"))
			#"G -> sxS (ir_exit X) g w s -> ir_out word_V P s o -> R"
			(fresh
				(wOpen
					(list '!! 'opsUse 'x '(La1i hX)
						(ap 'hr (bG 1)
							(list 'mpbid
								(ap 'bk_srcExit (bz 1) (bn 1) (lookS 'nX 'eX (pr 0) 'hx 1) (teqS 1 '(ir_exit x) (list (list 'x (pr 0)))) (bs 1))
								(bout 1)))))))
		(define (jmpPf lst llem all dec)
			(wOpen
				(list '!! 'opsUse 'x '(La1i hX)
					(list '!! 'opsUse 'aa (list 'La1i (isS lst))
						(list '!! 'opsUse 'q
							(ap 'bk_srcJmp (bz 2) (bn 2) (lookS 'nX 'eX (pr 1) 'hx 2)
								(list 'Lsyl 'anl (list 'Lsyl llem (pr 0))) all
								(teqS 2 '(ir_jmp x aa) (list (list 'x (pr 1)) (list 'aa (pr 0)))) (bs 2))
							(ap 'hr (bG 3) (list 'Lsyl '(!! eximi d anr) (outS 3 (pr 0 'anr)))
								(list '!! 'iald 'd (list 'exp (list 'Lsyl '(!! iex q) (list 'iand (list 'Lsyl '(!! iex v) (list 'iand (list 'Lsyl 'hv (list 'Lsyl (bG 3) 'anl)) (list 'sylc 'sxJ_jc (list 'Lsyl (outS 3 (pr 0 'anr)) 'anl) 'anr))) (list 'Lsyl dec 'anl)))))))))))
		(theorem F sxW_jmp2
			((bound o q v d set) (P X A0 A1 NX N0 N1 V class) (G (wff v)) (R (wff o)) (g w s u0 u1 set)
				(hX #"ir_isSet X") (hA0 #"ir_isSet A0") (hA1 #"ir_isSet A1") (nX #"pNat NX") (n0 #"pNat N0")
				(n1 #"pNat N1") (eX #"X = bk_num NX") (e0 #"A0 = bk_num N0") (e1 #"A1 = bk_num N1")
				(hx #"G -> bk_nth g NX v") (h0 #"G -> bk_nth g N0 u0") (h1 #"G -> bk_nth g N1 u1")
				(hv #"G -> v = V")
				(hr #"G -> E. d yJc o d -> A. d (yJc o d -> E. q (sxCf V d q /\ sxE2 u1 u0 w q)) -> R"))
			#"G -> sxS (ir_jmp X (ir_l2 A0 A1)) g w s -> ir_out word_V P s o -> R"
			(fresh
				(jmpPf '(ir_l2 A0 A1) '(sxJ_l2 hA0 hA1)
					(list 'sxJ_all2 'hA0 'hA1 'n0 'n1 'e0 'e1 (pr 0) (list 'Lsyl 'h0 (bG 2))
						(list 'Lsyl 'h1 (bG 2)))
					(list 'sxJ_dec2 'hA0 'hA1 'n0 'n1 'e0 'e1 (pr 1) (list 'Lsyl 'h0 (bG 3))
						(list 'Lsyl 'h1 (bG 3)) (pr 0 'anl)))))
		(theorem F sxW_jmp1
			((bound o q v d set) (P X A0 NX N0 V class) (G (wff v)) (R (wff o)) (g w s u0 set)
				(hX #"ir_isSet X") (hA0 #"ir_isSet A0") (nX #"pNat NX") (n0 #"pNat N0") (eX #"X = bk_num NX")
				(e0 #"A0 = bk_num N0") (hx #"G -> bk_nth g NX v") (h0 #"G -> bk_nth g N0 u0")
				(hv #"G -> v = V")
				(hr #"G -> E. d yJc o d -> A. d (yJc o d -> E. q (sxCf V d q /\ sxE1 u0 w q)) -> R"))
			#"G -> sxS (ir_jmp X (ir_l1 A0)) g w s -> ir_out word_V P s o -> R"
			(fresh
				(jmpPf '(ir_l1 A0) '(sxJ_l1 hA0) (list 'sxJ_all1 'hA0 'n0 'e0 (pr 0) (list 'Lsyl 'h0 (bG 2)))
					(list 'sxJ_dec1 'hA0 'n0 'e0 (pr 1) (list 'Lsyl 'h0 (bG 3)) (pr 0 'anl)))))
		# Exit outcomes: one status, no jump
		(theorem F sxX_inj ((o r u set)) #"yX o r -> yX o u -> r =s u"
			(fresh
				`(exp @ !! sxU2 w t (Lsyl (eximi sxQ_pull) anl) @ !! sxU2 w2 t2
					(Lsyl (eximi sxQ_pull) (Lsyl anr anl)) @ Lsyl (eori Lid Lid) @ mpbid
					(Lsyl upAt ,(pr 0 'anr 'anl)) @ Lsyl upLeft @ mpbid
					(Lsyl upCongU @ Lsyl anr @ sylc opInject ,(pr 1 'anr 'anr) ,(pr 0 'anr 'anr))
					,(pr 1 'anr 'anl))))
		(theorem F sxX_res ((o c r set)) #"c = c1 -> yExit word_V o c -> yExit word_V o r -> r = c1"
			(mm1-proof
				(let*
					((xc
							'(Lmpd anr
								(eord (eord (exp anrr) (exp anrr)) (exp (sylc absurd (Lsyl anll anr) (Lsyl (Lsyl (bi2i word_Num1) (iand (Lsyl sxA_bit (Lsyl orl anl)) anl)) anl)))))))
					(fresh
						`(exp
							(exp
								(Lmpd anr (eord (eord (exp (mEqTrd (Lsyl (bi2i mSetEq) (sylc sxX_inj anrr (Lsyl ,xc ,(dl 2)))) (Lsyl anl ,(dl 2)))) (exp (mEqTrd (Lsyl (bi2i mSetEq) (sylc sxX_inj anrr (Lsyl ,xc ,(dl 2)))) (Lsyl anl ,(dl 2))))) (exp (sylc absurd (Lsyl anl (Lsyl (! yXGood d _ _ #"T.") (Lsyl ,xc ,(dl 2)))) anrr))))))))))
		(theorem F sxX_noJ ((o r d set)) #"yExit word_V o r -> ~ yJc o d"
			(mm1-proof
				(let* ((xj '(!! eex w (imp (Lcom12 (!! eex t (Lcom12 (exp (sylc tagNotJc anl anrr)))))))))
					(fresh `(eori (eori (Lsyl ,xj anr) (Lsyl ,xj anr)) (Lsyl (ax_mp yJcNotU Lcon2) anr))))))
		# Starting a block: typed entries, the world, the run
		(theorem F sxT_t0 ((P class) (e w z S set))
			#"zEmpty z -> zOp w z e -> zEmpty S -> ir_typed word_V P e S"
			(fresh
				`(exp @ exp @ mpbird (Lsyl ir_typedEnd anr) @ ! put s w _ _ @ Lcom12 @ exp @ ! put n z _ _ @
					Lcom12 @ exp @ iand (mpbird (Lsyl emptyCong anr) (Lsyl anll ,(dl 2)))
					(mpbird (Lsyl opCongA ,(pr 1)) (mpbird (Lsyl opCongB anr) (Lsyl anlr ,(dl 2)))))))
		(theorem F sxT_t1 ((P class) (e a t w z S set))
			#"zEmpty z -> zOp w z t -> zOp a t e -> word_below word_mod64 a -> S = sx_sigD -> ir_typed word_V P e S"
			(fresh
				`(exp @ exp @ exp @ exp @ !! sxU2 x1 s1 (Lsyl (ir_pairOpC ,(isS 'sx_w) ir_czIsSet) ,(pr 0)) @
					mpbird ,(ap 'ir_typedCons (pr 3) (pr 0 'anr)) @ iand
					(mpbird (Lsyl bk_valW64 ,(pr 0 'anl 'anl)) ,(pr 2))
					,(ap 'sxT_t0 (dl 5) (pr 4) '(Lsyl (bi2i ir_emptyCz) (Lsyl anr (Lsyl anl anr)))))))
		(theorem F sxT_t2 ((P class) (e a b r t w z S set))
			#"zEmpty z -> zOp w z t -> zOp b t r -> zOp a r e -> word_below word_mod64 a -> word_below word_mod64 b -> S = sx_sigL -> ir_typed word_V P e S"
			(fresh
				`(exp @ exp @ exp @ exp @ exp @ exp @ !! sxU2 x1 s1
					(Lsyl (ir_pairOpC ,(isS 'sx_w) ,(isS 'sx_sigD)) ,(pr 0)) @ mpbird
					,(ap 'ir_typedCons (pr 4) (pr 0 'anr)) @ iand
					(mpbird (Lsyl bk_valW64 ,(pr 0 'anl 'anl)) ,(pr 3))
					,(ap 'sxT_t1 (dl 7) (pr 6) (pr 5) (pr 2) '(Lsyl anr (Lsyl anl anr))))))
		(theorem F sxT_l0 ((e w z set)) #"zEmpty z -> zOp w z e -> ir_last e w"
			(fresh '(exp @ mpbird (sylc ir_lastOne anl anr) (La1i eqid))))
		(theorem F sxT_lS ((e x d y m w set)) #"zOp x d e -> zOp y m d -> ir_last d w -> ir_last e w"
			(fresh '(exp @ exp @ mpbird (sylc ir_lastCons anll (Lsyl opNonEmpty anlr)) anr)))
		(theorem F sxR_run
			((bound o s Sv S2 b2 set) (V Sg B class) (G wff) (R (wff o)) (v e c w set) (hS #"ir_isSet Sg")
				(hB #"ir_isSet B") (hm #"ir_block V Sg B e. bk_prog sx_L")
				(hu #"v = V -> ir_block v S2 b2 e. bk_prog sx_L -> S2 = Sg /\ b2 = B") (hv #"G -> v = V")
				(hc #"G -> zOp v e c") (hl #"G -> ir_last e w")
				(ht #"G -> Sv = Sg -> ir_typed word_V (bk_prog sx_L) e Sv")
				(h #"G -> sxS B e w s -> ir_out word_V (bk_prog sx_L) s o -> R"))
			#"G -> yRun (bk_mach sx_L) c o -> R"
			(mm1-proof
				(let*
					((iff
							(ap 'bk_runIff '(La1i sx_valid)
								(list 'mpbird (list 'Lsyl 'ir_elCong (eqC '(ir_block v Sv bv) (list (list 'v (list 'Lsyl 'hv (dl 4))) (list 'Sv (pr 2)) (list 'bv (pr 1))))) '(La1i hm))
								(list '!! 'iald 'S2 (list '!! 'iald 'b2 (list 'exp (list 'iand (list 'sylc 'ir_eqtr4 (list 'Lsyl 'anl (ap 'hu (list 'Lsyl 'hv (list 'Lsyl (dl 4) 'anl)) 'anr)) (list 'Lsyl (pr 2) 'anl)) (list 'sylc 'ir_eqtr4 (list 'Lsyl 'anr (ap 'hu (list 'Lsyl 'hv (list 'Lsyl (dl 4) 'anl)) 'anr)) (list 'Lsyl (pr 1) 'anl))))))
								(list 'Lsyl 'hc (dl 4)) (list 'Lmpd (pr 2) (list 'Lsyl 'ht (dl 4))) (pr 0))))
					(fresh
						`(exp
							(!! opsUse Sv (La1i hS)
								(!! opsUse bv (La1i hB) (!! opsUse s (Lsyl bk_startExists (Lsyl hl ,(dl 3))) (!! sxU2 z n ,(ap 'bk_startState (pr 0) (list 'Lsyl 'hl (dl 4))) ,(ap 'h (dl 5) (list 'Lsyl '(!! iex z) (list 'Lsyl '(!! iex n) (list 'Lsyl '(!! iex bv) (list 'iand (list 'iand (pr 0 'anl) (pr 0 'anr 'anl)) (list 'iand (pr 2) (pr 0 'anr 'anr)))))) (list 'Lsyl (list 'mpbid iff (pr 3)) 'anl)))))))))))
		# Positions: block `V` entered with entry `[N, A, w]` or `[N, w]`; an exit with status 1
		(def F local sxPL ((V N A class) (w d set) (dummy a b q set)) wff
			#"E. q (sxCf V d q /\ E. a E. b ((a = N /\ b = A) /\ sxE2 a b w q))")
		(def F local sxPD ((V N class) (w d set) (dummy a q set)) wff
			#"E. q (sxCf V d q /\ E. a (a = N /\ sxE1 a w q))")
		(def F local sxXd ((o set) (dummy x set)) wff #"E. x (x = c1 /\ yExit word_V o x)")
		(theorem F sxE_t ((a b c set)) #"(a = b /\ c = c1 \/ ~ a = b /\ c = cz) -> c = c1 -> a = b"
			(fresh
				'(exp @ Lmpd anl @ eord (exp anrl)
					(exp @ sylc absurd (La1i @ sxA_sNz sxN_0) (sylc ir_eqtr3 anlr anrr)))))
		(theorem F sxE_f ((a b c set)) #"(a = b /\ c = c1 \/ ~ a = b /\ c = cz) -> c = cz -> ~ a = b"
			(fresh
				'(exp @ Lmpd anl @ eord (exp @ sylc absurd (La1i @ sxA_sNz sxN_0) (sylc ir_eqtr3 anrr anlr))
					(exp anrl))))
		(theorem F sxE_1 ((a b c set)) #"(a = b /\ c = c1 \/ ~ a = b /\ c = cz) -> a = b -> c = c1"
			(fresh '(exp @ Lmpd anl @ eord (exp anrr) (exp @ sylc absurd anrl anlr))))
		(theorem F sxCf_cong ((V class) (d d2 q set)) #"d =s d2 -> (sxCf V d q <-> sxCf V d2 q)"
			(fresh '(!! exeqd v @ aneq2d opCongP)))
		(theorem F sxX_noJE ((bound d set) (o r set)) #"E. d yJc o d -> ~ yExit word_V o r"
			(fresh '(!! eex d (ax_mp sxX_noJ Lcon2))))
		(define (cvJ S)
			(list 'exp
				(list 'exp
					(list 'iand '(Lsyl (!! eex d2 (!! put d (bi2d yJcCong))) anlr)
						(list '!! 'iald 'd
							(list 'exp
								(list 'Lmpd '(Lmpd anr (Lsyl (!! get d2 (bi1d (imeqd yJcCong (!! exeqd q2 (aneq1d sxCf_cong))))) anlr)) (list 'Lsyl (list '!! 'eximd 'q2 (list 'exp (list 'iand '(Lsyl anl anr) S))) (dl 3)))))))))
		# A jump target `[a, b, w]` (resp. `[a, w]`) at `V`, renamed from the jump lemma's bound names
		(theorem F sxC2A
			((bound d d2 q2 a b set) (G (wff a b)) (o w set) (V N A class) (h #"G -> a = N /\ b = A"))
			#"G -> E. d2 yJc o d2 -> A. d2 (yJc o d2 -> E. q2 (sxCf V d2 q2 /\ sxE2 a b w q2)) -> E. d yJc o d /\ A. d (yJc o d -> sxPL V N A w d)"
			(fresh (cvJ '(Lsyl (!! iex a) (Lsyl (!! iex b) (iand (Lsyl h anl) (Lsyl anr anr)))))))
		(theorem F sxC1A ((bound d d2 q2 a set) (G (wff a)) (o w set) (V N class) (h #"G -> a = N"))
			#"G -> E. d2 yJc o d2 -> A. d2 (yJc o d2 -> E. q2 (sxCf V d2 q2 /\ sxE1 a w q2)) -> E. d yJc o d /\ A. d (yJc o d -> sxPD V N w d)"
			(fresh (cvJ '(Lsyl (!! iex a) (iand (Lsyl h anl) (Lsyl anr anr))))))
		(theorem F sxG_j
			((bound d set) (P0 R0 wff) (X Y (wff d)) (o r set) (h #"X -> Y")
				(k #"P0 -> R0 -> E. d yJc o d /\ A. d (yJc o d -> X)"))
			#"P0 -> R0 -> A. d (yJc o d -> Y) /\ (yExit word_V o r -> r = c1)"
			(fresh
				'(syl6
					(iand (Lsyl (alimi @ imim2i h) anr) (exp @ sylc absurd (Lsyl sxX_noJE (Lsyl anl anl)) anr))
					k)))
		(theorem F sxG_x ((bound d set) (P0 R0 wff) (Y (wff d)) (o r set) (k #"P0 -> R0 -> sxXd o"))
			#"P0 -> R0 -> A. d (yJc o d -> Y) /\ (yExit word_V o r -> r = c1)"
			(fresh
				`(syl6
					(!! eex x @ iand (!! iald d @ exp @ sylc absurd (Lsyl sxX_noJ (Lsyl anr anl)) anr)
						(exp ,(ap 'sxX_res 'anll 'anlr 'anr))) k)))
		(theorem F sxM_bv0 () #"bk_bv sx_L mz = cz"
			(fresh
				(mp 'ir_eqtr '(ax_mp sxa_at0 sxa_fstCong)
					(list 'sxa_fst 'ir_czIsSet (isS '(ir_pair cz sx_main))))))
		(theorem F sxM_a1 () #"pAdd cz c3 = c3"
			(fresh '(ax_mp sxN_3 (Dadd01 Lid))))
		(theorem F sxM_a2 () #"pAdd c3 c2 = c5"
			(fresh '(ax_mp sxN_3 (Dadd22 Lid))))
		(theorem F sxM_a3 () #"pAdd c5 c1 = c6"
			(fresh '(ax_mp sxN_5 (Dadd12 Lid))))
		(define dp
			(mm1-fix-variadic
				(lambda (dp %args)
					(let* ((k (list-ref %args 0)) (path (list-tail %args 1)))
						(foldl path (dl k) (lambda (acc p) (list 'Lsyl p acc)))))))
		(define fp
			(mm1-fix-variadic
				(lambda (fp %args)
					(let* ((k (list-ref %args 0)) (i (list-ref %args 1)) (path (list-tail %args 2)))
						(mm1-apply-spread pr (cons (- k i) path))))))
		(define (nthL k ch)
			(if (= k 0) (list 'Lsyl 'bk_nthZero (car ch))
				(list 'mpbird (list 'sylc 'bk_nthSucc (list 'La1i (at "sxN_" (- k 1))) (car ch))
					(nthL (- k 1) (cdr ch)))))
		(define (eN k) (list 'ax_mp (at "sxB_n" k) 'ir_eqcom))
		(define (wbN k) (mp 'sxN_wb (at "sxN_" k) (at "sxL_" k)))
		(define (kont t) (mm1-nth 3 t))
		(define (injN j n) (if (= n 0) 'Lid (if (= j n) 'orr (list 'Lsyl 'orl (injN j (- n 1))))))
		(define (Z0 k) (dp k 'anl 'anl 'anl 'anl 'anl))
		(define (W2 k) (dp k 'anl 'anl 'anl 'anl 'anr))
		(define (Bt k) (dp k 'anl 'anl 'anl 'anr))
		(define (Aq k) (dp k 'anl 'anl 'anr))
		(define (EQa k) (dp k 'anl 'anr 'anl))
		(define (EQb k) (dp k 'anl 'anr 'anr))
		(define (CFv k) (dp k 'anr 'anl))
		(define (CFc k) (dp k 'anr 'anr))
		(define (hl2 k) (ap 'sxT_lS (Aq k) (Bt k) (ap 'sxT_lS (Bt k) (W2 k) (ap 'sxT_l0 (Z0 k) (W2 k)))))
		(define (zf k i) (fp k i 'anr))
		(define (absurdPf neg pos) (list 'exp (list 'exp (list 'Lsyl (list 'sylc 'absurd neg pos) (dl 2)))))
		(define (loopPf wbA wbB H1 H2) (define K1 (kont sxLoop)) (define K2 (kont K1)) (define K3 (kont K2))
			(define K4 (kont K3))
			(list '!! 'sxR_run 'o 's 'Sv 'S2 'b2 (isS 'sx_sigL) (isS 'sx_loop) 'sxP_in1 'sxP_un1 (CFv 0)
				(CFc 0) (hl2 0) (ap 'sxT_t2 (Z0 0) (W2 0) (Bt 0) (Aq 0) (wbA 0) wbB)
				(list '!! 'sxW_c64 'o 'l 'g1 's1 'ir_czIsSet (isS K1) (wbN 0)
					(list '!! 'sxW_eq 'o 'k 'g2 's2 'ir_n1IsSet 'ir_czIsSet (isS K2) 'sxN_1 'sxN_0 (eN 1)
						(eN 0) (nthL 1 (list (zf 1 1) (Aq 1))) (nthL 0 (list (zf 1 1))) (wbA 1)
						(list 'Lsyl (wbN 0) (fp 1 1 'anl))
						(list '!! 'sxW_addr 'o 'v1 'g3 's3 'ir_n3IsSet (isS 'sx_sigD) (isS 'sx_done) (isS K3)
							'sxP_in3
							(list '!! 'sxW_addr 'o 'v2 'g4 's4 'ir_n2IsSet (isS 'sx_sigL) (isS 'sx_step)
								(isS K4) 'sxP_in2
								(list '!! 'sxW_br 'o 's5 'ir_n2IsSet (isS (mm1-nth 2 K4)) (isS (mm1-nth 3 K4)) 'sxN_2 (eN 2) (nthL 2 (list (zf 4 4) (zf 4 3) (zf 4 2))) (list 'Lsyl '(eori (Lsyl orl anr) (Lsyl orr anr)) (fp 4 2 'anl)) H1 H2)))))))
		(define (loopPf%m wbA wbB H1 H2)
			(mm1-lazy
				(let ((K1 (kont sxLoop)))
					(let ((K2 (kont K1)))
						(let ((K3 (kont K2)))
							(let ((K4 (kont K3)))
								(tac-bind (tac-bind (mm1-call wbA 0) (lambda (%v6) (tac-return (ap 'sxT_t2 (Z0 0) (W2 0) (Bt 0) (Aq 0) %v6 wbB)))) (lambda (%v9) (tac-bind (tac-bind (tac-bind (mm1-call wbA 1) (lambda (%v7) (tac-return (list '!! 'sxW_eq 'o 'k 'g2 's2 'ir_n1IsSet 'ir_czIsSet (isS K2) 'sxN_1 'sxN_0 (eN 1) (eN 0) (nthL 1 (list (zf 1 1) (Aq 1))) (nthL 0 (list (zf 1 1))) %v7 (list 'Lsyl (wbN 0) (fp 1 1 'anl)) (list '!! 'sxW_addr 'o 'v1 'g3 's3 'ir_n3IsSet (isS 'sx_sigD) (isS 'sx_done) (isS K3) 'sxP_in3 (list '!! 'sxW_addr 'o 'v2 'g4 's4 'ir_n2IsSet (isS 'sx_sigL) (isS 'sx_step) (isS K4) 'sxP_in2 (list '!! 'sxW_br 'o 's5 'ir_n2IsSet (isS (mm1-nth 2 K4)) (isS (mm1-nth 3 K4)) 'sxN_2 (eN 2) (nthL 2 (list (zf 4 4) (zf 4 3) (zf 4 2))) (list 'Lsyl '(eori (Lsyl orl anr) (Lsyl orr anr)) (fp 4 2 'anl)) H1 H2))))))) (lambda (%v8) (tac-return (list '!! 'sxW_c64 'o 'l 'g1 's1 'ir_czIsSet (isS K1) (wbN 0) %v8)))) (lambda (%v10) (tac-return (list '!! 'sxR_run 'o 's 'Sv 'S2 'b2 (isS 'sx_sigL) (isS 'sx_loop) 'sxP_in1 'sxP_un1 (CFv 0) (CFc 0) (hl2 0) %v9 %v10))))))))))))
		(theorem F sxK_mainU ((bound o d set) (w c v e n set))
			#"((zOp v e c /\ zOp w n e) /\ (zEmpty n /\ v = bk_bv sx_L mz)) -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPL ir_n1 c3 cz w d)"
			(mm1-proof
				(let* ((K1 (kont sxMain)) (K2 (kont K1)) (K3 (kont K2)))
					(fresh
						(list '!! 'sxR_run 'o 's 'Sv 'S2 'b2 'ir_czIsSet (isS 'sx_main) 'sxP_in0 'sxP_un0
							'(mEqTrd (Lsyl anr anr) (La1i sxM_bv0)) '(Lsyl anl anl)
							'(sylc sxT_l0 (Lsyl anl anr) (Lsyl anr anl))
							'(exp
								(Lmpd (Lsyl (bi2i ir_emptyCz) anr) (Lsyl (sylc sxT_t0 (Lsyl anl anr) (Lsyl anr anl)) anl)))
							(list '!! 'sxW_c64 'o 'l1 'g1 's1 (isS 'c3) (isS K1) (wbN 3)
								(list '!! 'sxW_c64 'o 'l2 'g2 's2 'ir_czIsSet (isS K2) (wbN 0) (list '!! 'sxW_addr 'o 'v2 'g3 's3 'ir_n1IsSet (isS 'sx_sigL) (isS 'sx_loop) (isS K3) 'sxP_in1 (list '!! 'sxW_jmp2 'o 'q2 'v2 'd2 'ir_czIsSet 'ir_n1IsSet 'ir_n2IsSet 'sxN_0 'sxN_1 'sxN_2 (eN 0) (eN 1) (eN 2) (nthL 0 (list (zf 3 3))) (nthL 1 (list (zf 3 3) (zf 3 2))) (nthL 2 (list (zf 3 3) (zf 3 2) (zf 3 1))) (fp 3 3 'anl) (list 'sxC2A (list 'iand (fp 3 1 'anl) (fp 3 2 'anl))))))))))))
		(theorem F sxK_main ((bound o d set) (w c set))
			#"bk_init sx_L c w -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPL ir_n1 c3 cz w d)"
			(fresh '(!! eex v @ !! eex e @ !! eex n sxK_mainU)))
		(define (wrap2 u)
			(list '!! 'eex 'q
				(list 'imp
					(list '!! 'eex 'v
						(list 'Lcom12
							(list '!! 'eex 'a
								(list '!! 'eex 'b (list 'imp (list 'Lcom12 (list '!! 'eex 'r (list '!! 'eex 't (list '!! 'eex 'z (list 'exp (list 'exp u))))))))))))))
		(theorem F sxK_loopSU
			((bound o d a b set) (P A class) (w c q v r t z set) (nP #"pNat P") (nA #"pNat A")
				(lN #"paLT (ms P) c7") (lA #"paLT A c7"))
			#"(((((zEmpty z /\ zOp w z t) /\ zOp b t r) /\ zOp a r q) /\ (a = ms P /\ b = A)) /\ (v = ir_n1 /\ zOp v q c)) -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPL ir_n2 (ms P) A w d)"
			(mm1-proof
				(let*
					((wbA (lambda (k) (list 'Lsyl (mp 'sxN_wb '(pSuccNat nP) 'lN) (EQa k))))
						(wbB (list 'Lsyl (mp 'sxN_wb 'nA 'lA) (EQb 0))))
					(fresh
						(loopPf wbA wbB
							(absurdPf '(La1i (sxA_sNz nP))
								(list 'mEqTrd (list 'Lsyl 'ir_eqcom (EQa 5)) (list 'mEqTrd (ap 'sxE_t (fp 5 2 'anl) (fp 5 5)) (fp 5 1 'anl))))
							(list '!! 'sxW_jmp2 'o 'q2 'v2 'd2 'ir_czIsSet 'ir_n5IsSet 'ir_n4IsSet 'sxN_0
								'sxN_5 'sxN_4 (eN 0) (eN 5) (eN 4) (nthL 0 (list (zf 5 4)))
								(nthL 5 (list (zf 5 4) (zf 5 3) (zf 5 2) (zf 5 1) (Aq 5) (Bt 5)))
								(nthL 4 (list (zf 5 4) (zf 5 3) (zf 5 2) (zf 5 1) (Aq 5))) (fp 5 4 'anl)
								(list 'sxC2A (list 'iand (EQa 5) (EQb 5)))))))))
		(theorem F sxK_loopS
			((bound o d set) (P A class) (w c set) (nP #"pNat P") (nA #"pNat A") (lN #"paLT (ms P) c7")
				(lA #"paLT A c7"))
			#"sxPL ir_n1 (ms P) A w c -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPL ir_n2 (ms P) A w d)"
			(fresh (wrap2 '(sxK_loopSU nP nA lN lA))))
		(theorem F sxK_loop0U
			((bound o d a b set) (A class) (w c q v r t z set) (nA #"pNat A") (lA #"paLT A c7"))
			#"(((((zEmpty z /\ zOp w z t) /\ zOp b t r) /\ zOp a r q) /\ (a = cz /\ b = A)) /\ (v = ir_n1 /\ zOp v q c)) -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPD ir_n3 A w d)"
			(mm1-proof
				(let*
					((wbA (lambda (k) (list 'Lsyl (wbN 0) (EQa k))))
						(wbB (list 'Lsyl (mp 'sxN_wb 'nA 'lA) (EQb 0))))
					(fresh
						(loopPf wbA wbB
							(list '!! 'sxW_jmp1 'o 'q2 'v1 'd2 'ir_n1IsSet 'ir_n5IsSet 'sxN_1 'sxN_5 (eN 1)
								(eN 5) (nthL 1 (list (zf 5 4) (zf 5 3)))
								(nthL 5 (list (zf 5 4) (zf 5 3) (zf 5 2) (zf 5 1) (Aq 5) (Bt 5)))
								(fp 5 3 'anl) (list 'sxC1A (EQb 5)))
							(absurdPf (ap 'sxE_f (fp 5 2 'anl) (fp 5 5))
								(list 'mEqTrd (EQa 5) (list 'Lsyl 'ir_eqcom (fp 5 1 'anl)))))))))
		(theorem F sxK_loop0 ((bound o d set) (A class) (w c set) (nA #"pNat A") (lA #"paLT A c7"))
			#"sxPL ir_n1 cz A w c -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPD ir_n3 A w d)"
			(fresh (wrap2 '(sxK_loop0U nA lA))))
		(theorem F sxK_stepU
			((bound o d set) (P A C class) (w c q v a b r t z set) (nP #"pNat P") (nA #"pNat A")
				(nC #"pNat C") (lN #"paLT (ms P) c7") (lA #"paLT A c7") (lC #"paLT C c7")
				(e #"pAdd A (ms P) = C"))
			#"(((((zEmpty z /\ zOp w z t) /\ zOp b t r) /\ zOp a r q) /\ (a = ms P /\ b = A)) /\ (v = ir_n2 /\ zOp v q c)) -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPL ir_n1 P C w d)"
			(mm1-proof
				(let*
					((K1 (kont sxStep)) (K2 (kont K1)) (K3 (kont K2)) (K4 (kont K3))
						(wbA (lambda (k) (list 'Lsyl (mp 'sxN_wb '(pSuccNat nP) 'lN) (EQa k))))
						(wbB (lambda (k) (list 'Lsyl (mp 'sxN_wb 'nA 'lA) (EQb k)))))
					(fresh
						(list '!! 'sxR_run 'o 's 'Sv 'S2 'b2 (isS 'sx_sigL) (isS 'sx_step) 'sxP_in2 'sxP_un2
							(CFv 0) (CFc 0) (hl2 0) (ap 'sxT_t2 (Z0 0) (W2 0) (Bt 0) (Aq 0) (wbA 0) (wbB 0))
							(list '!! 'sxW_add 'o 'sm 'g1 's1 'ir_n1IsSet 'ir_czIsSet (isS K1) 'sxN_1 'sxN_0
								(eN 1) (eN 0) (nthL 1 (list (Aq 0) (Bt 0))) (nthL 0 (list (Aq 0))) (wbB 0)
								(wbA 0)
								(list '!! 'sxW_c64 'o 'l 'g2 's2 'ir_c1IsSet (isS K2) (wbN 1) (list '!! 'sxW_sub 'o 'm 'g3 's3 'ir_n2IsSet 'ir_czIsSet (isS K3) 'sxN_2 'sxN_0 (eN 2) (eN 0) (nthL 2 (list (zf 2 2) (zf 2 1) (Aq 2))) (nthL 0 (list (zf 2 2))) (wbA 2) (list 'Lsyl (wbN 1) (fp 2 2 'anl)) (list '!! 'sxW_addr 'o 'v2 'g4 's4 'ir_n1IsSet (isS 'sx_sigL) (isS 'sx_loop) (isS K4) 'sxP_in1 (list '!! 'sxW_jmp2 'o 'q2 'v2 'd2 'ir_czIsSet 'ir_n3IsSet 'ir_n1IsSet 'sxN_0 'sxN_3 'sxN_1 (eN 0) (eN 3) (eN 1) (nthL 0 (list (zf 4 4))) (nthL 3 (list (zf 4 4) (zf 4 3) (zf 4 2) (zf 4 1))) (nthL 1 (list (zf 4 4) (zf 4 3))) (fp 4 4 'anl) (list 'sxC2A (list 'iand (ap '(sxA_sub nP) (EQa 4) (fp 4 2 'anl) (fp 4 3 'anl)) (ap '(sxA_add nC e lC) (EQb 4) (EQa 4) (fp 4 1 'anl))))))))))))))
		(theorem F sxK_step
			((bound o d set) (P A C class) (w c set) (nP #"pNat P") (nA #"pNat A") (nC #"pNat C")
				(lN #"paLT (ms P) c7") (lA #"paLT A c7") (lC #"paLT C c7") (e #"pAdd A (ms P) = C"))
			#"sxPL ir_n2 (ms P) A w c -> yRun (bk_mach sx_L) c o -> E. d yJc o d /\ A. d (yJc o d -> sxPL ir_n1 P C w d)"
			(fresh (wrap2 '(sxK_stepU nP nA nC lN lA lC e))))
		(theorem F sxK_doneU ((bound o set) (w c q v a t z set))
			#"((((zEmpty z /\ zOp w z t) /\ zOp a t q) /\ a = c6) /\ (v = ir_n3 /\ zOp v q c)) -> yRun (bk_mach sx_L) c o -> sxXd o"
			(mm1-proof
				(let*
					((K1 (kont sxDone)) (K2 (kont K1)) (z0 (lambda (k) (dp k 'anl 'anl 'anl 'anl)))
						(w1 (lambda (k) (dp k 'anl 'anl 'anl 'anr))) (aq (lambda (k) (dp k 'anl 'anl 'anr)))
						(eq (lambda (k) (dp k 'anl 'anr))))
					(fresh
						(list '!! 'sxR_run 'o 's 'Sv 'S2 'b2 (isS 'sx_sigD) (isS 'sx_done) 'sxP_in3 'sxP_un3
							(CFv 0) (CFc 0) (ap 'sxT_lS (aq 0) (w1 0) (ap 'sxT_l0 (z0 0) (w1 0)))
							(ap 'sxT_t1 (z0 0) (w1 0) (aq 0) (list 'Lsyl (wbN 6) (eq 0)))
							(list '!! 'sxW_c64 'o 'l 'g1 's1 (isS 'c6) (isS K1) (wbN 6)
								(list '!! 'sxW_eq 'o 'k 'g2 's2 'ir_n1IsSet 'ir_czIsSet (isS K2) 'sxN_1 'sxN_0 (eN 1) (eN 0) (nthL 1 (list (zf 1 1) (aq 1))) (nthL 0 (list (zf 1 1))) (list 'Lsyl (wbN 6) (eq 1)) (list 'Lsyl (wbN 6) (fp 1 1 'anl)) (list '!! 'sxW_exit 'o 'ir_czIsSet 'sxN_0 (eN 0) (nthL 0 (list (zf 2 2))) (list 'exp (list 'Lsyl '(!! iex k) (list 'iand (ap 'sxE_1 (fp 3 2 'anl) (list 'mEqTrd (eq 3) (list 'Lsyl 'ir_eqcom (fp 3 1 'anl)))) 'anr)))))))))))
		(theorem F sxK_done ((bound o set) (w c set))
			#"sxPD ir_n3 c6 w c -> yRun (bk_mach sx_L) c o -> sxXd o"
			(fresh
				'(!! eex q @ imp @ !! eex v @ Lcom12 @ !! eex a @ imp @ Lcom12 @ !! eex t @ !! eex z @ exp @
					exp sxK_doneU)))
		# The reachable configurations: `main`, `loop`/`step` at `(3, 0)`, `(2, 3)`, `(1, 5)`, `loop(0, 6)`, `done(6)`
		(def F local sxI ((w d set)) wff
			#"bk_init sx_L d w \/ sxPL ir_n1 c3 cz w d \/ sxPL ir_n2 c3 cz w d \/ sxPL ir_n1 c2 c3 w d \/ sxPL ir_n2 c2 c3 w d \/ sxPL ir_n1 c1 c5 w d \/ sxPL ir_n2 c1 c5 w d \/ sxPL ir_n1 cz c6 w d \/ sxPD ir_n3 c6 w d")
		(theorem F sxI_init ((w d d2 set)) #"d =s d2 -> (bk_init sx_L d w <-> bk_init sx_L d2 w)"
			(fresh '(!! exeqd v @ !! exeqd e @ !! exeqd n @ aneq1d @ aneq1d opCongP)))
		(theorem F sxI_pl ((V N A class) (w d d2 set)) #"d =s d2 -> (sxPL V N A w d <-> sxPL V N A w d2)"
			(fresh '(!! exeqd q @ aneq1d @ !! exeqd v @ aneq2d opCongP)))
		(theorem F sxI_pd ((V N class) (w d d2 set)) #"d =s d2 -> (sxPD V N w d <-> sxPD V N w d2)"
			(fresh '(!! exeqd q @ aneq1d @ !! exeqd v @ aneq2d opCongP)))
		(theorem F sxI_cong ((w d d2 set)) #"d =s d2 -> (sxI w d <-> sxI w d2)"
			(fresh
				'(oreqd
					(oreqd
						(oreqd
							(oreqd (oreqd (oreqd (oreqd (oreqd sxI_init sxI_pl) sxI_pl) sxI_pl) sxI_pl) sxI_pl)
							sxI_pl) sxI_pl) sxI_pd)))
		(theorem F sxI_mem ((bound x set) (w c set)) #"c ec. {x | sxI w x} <-> sxI w c"
			(fresh '(clabE sxI_cong)))
		(theorem F sxQ ((bound o d set) (w c r set))
			#"sxI w c -> yRun (bk_mach sx_L) c o -> A. d (yJc o d -> sxI w d) /\ (yExit word_V o r -> r = c1)"
			(fresh
				(list 'eori
					(list 'eori
						(list 'eori
							(list 'eori
								(list 'eori (list 'eori (list 'eori (list 'eori (list 'sxG_j (injN 1 8) 'sxK_main) (list 'sxG_j (injN 2 8) '(sxK_loopS sxN_2 sxN_0 sxL_3 sxL_0))) (list 'sxG_j (injN 3 8) '(sxK_step sxN_2 sxN_0 sxN_3 sxL_3 sxL_0 sxL_3 sxM_a1))) (list 'sxG_j (injN 4 8) '(sxK_loopS sxN_1 sxN_3 sxL_2 sxL_3))) (list 'sxG_j (injN 5 8) '(sxK_step sxN_1 sxN_3 sxN_5 sxL_2 sxL_3 sxL_5 sxM_a2)))
								(list 'sxG_j (injN 6 8) '(sxK_loopS sxN_0 sxN_5 sxL_1 sxL_5)))
							(list 'sxG_j (injN 7 8) '(sxK_step sxN_0 sxN_5 sxN_6 sxL_1 sxL_5 sxL_6 sxM_a3)))
						(list 'sxG_j (injN 8 8) '(sxK_loop0 sxN_6 sxL_6))) '(sxG_x sxK_done))))
		(theorem F sxCl ((bound a b x set) (w set))
			#"a ec. {x | sxI w x} -> yStep (bk_mach sx_L) a b -> b ec. {x | sxI w x}"
			(fresh
				'(syl6 (bi2i sxI_mem) @ Lsyl
					(Lcom12 @ !! eex o @ Lcom12 @ exp @ Lmpd anrr @ Lsyl
						(!! get d (bi1d @ imeqd yJcCong sxI_cong)) @ Lsyl anl @ sylc (! sxQ _ _ _ _ a) anl
						anrl) (bi1i sxI_mem))))
		# Every source run of `sum` from block 0 that exits has status 1 (`3 + 2 + 1 = 6`)
		(theorem F sx_srcExit ((c0 w bit set)) #"bk_init sx_L c0 w -> bk_exits sx_L c0 bit -> bit = c1"
			(fresh
				`(Lcom12 @ !! eex c @ !! eex o @ exp @ Lmpd (Lsyl anr anl) @ Lsyl anr @ sylc
					(! sxQ _ _ _ _ bit)
					(Lsyl (bi1i sxI_mem) @ sylc (reachInd sxCl) (Lsyl (bi2i sxI_mem) (Lsyl ,(injN 0 8) anr))
						,(dl 3)) (Lsyl anr @ Lsyl anl anl))))))
