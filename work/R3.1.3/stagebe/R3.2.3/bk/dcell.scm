# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/dcell.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk dcell)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk table) F) R3.1.3/stagebe/R3.2.3/bk/table:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk bkScong) F) R3.1.3/stagebe/R3.2.3/bk/bkScong:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-lt)
		(only (R3.1.3 stagebe R3.2.3 bk encM) bkMp)
		(only (R3.1.3 stagebe R3.2.3 bk table) bkL-tu))
	(export F sPl sLs sCat sPath sH sQ sExps sApp sEexs sElim sIexs sUp sEncW)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/dcell"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/table:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/bkScong:F)
		(define (sPl path)
			(foldl path 'Lid (lambda (acc d) (list 'Lsyl (if (mm1-equal? d 'l) 'anl 'anr) acc))))
		(define (sLs n) (if (= n 0) '() (cons 'l (sLs (- n 1)))))
		(define (sCat a b) (if (mm1-null? a) b (cons (car a) (sCat (cdr a) b))))
		(define (sPath n k) (if (= k 1) (sLs (- n 1)) (sCat (sLs (- n k)) '(r))))
		(define (sH n k) (sPl (sPath n k)))
		(define (sQ pre n k) (sPl (sCat pre (sPath n k))))
		(define (sExps n h) (if (< n 2) h (sExps (- n 1) (list 'exp h))))
		(define sApp
			(mm1-fix-variadic
				(lambda (sApp %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (sEexs xs p) (if (mm1-null? xs) p (list '!! 'eex (car xs) (sEexs (cdr xs) p))))
		(define (sElim xs h) (list 'Lcom12 (sEexs xs (list 'Lcom12 (list 'exp h)))))
		(define (sIexs xs p) (if (mm1-null? xs) p (list 'Lsyl (list '!! 'iex (car xs)) (sIexs (cdr xs) p))))
		(define (sUp n p) (if (= n 0) p (list 'Lsyl (sUp (- n 1) p) 'anl)))
		# Order and slot arithmetic
		(theorem F bkS_fltLe ((A B C class))
			#"pNat A -> pNat B -> pNat C -> paLT A B -> ~ paLT C B -> paLT A C"
			(sExps 5
				(list 'Lmpd (list 'sylc 'bkS_Ttri (sH 5 2) (sH 5 3))
					(list 'eord
						(list 'eord
							(list 'exp
								(list 'mpbid '(Lsyl ordLtCongR (Lsyl Teqcom anr)) (list 'Lsyl (sH 5 4) 'anl)))
							(list 'exp (list 'sylc 'absurd (list 'Lsyl (sH 5 5) 'anl) 'anr)))
						(list 'exp (sApp 'ordTrans (list 'Lsyl (sH 5 1) 'anl) (list 'Lsyl (sH 5 4) 'anl) 'anr))))))
		# Index `I` below `N` sits in slot `s` with `s + I + 1 = N`
		(theorem F bkS_fslot ((N I class) (bound s set))
			#"pNat N -> pNat I -> paLT I N -> E. s (finiteNat s /\ (pAdd (pAdd s I) u1 = N /\ paLT s N))"
			(mm1-proof
				(let* ((ns '(Lsyl indNatCv anrl)) (nI '(Lsyl anr anl)))
					(refine
						(list 'exp
							(list '!! 'eximd 's
								(list 'exp (list 'iand 'anrl (list 'iand (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'mEqTrd (list 'Dadd12 (list 'sylc 'pAddNat ns nI)) (list 'mEqTrd (list 'opsSym (list 'DaddS2 ns nI)) (list 'mEqTrd (list 'Daddcom ns (list 'Lsyl 'pSuccNat nI)) 'anrr)))) (list 'word_ltI nI (list 'mEqTrd (list 'DaddSass ns nI) (list 'mEqTrd (list 'Daddcom ns (list 'Lsyl 'pSuccNat nI)) 'anrr))))))))))))
		(theorem F bkS_fgeFs ((A X E class)) #"pNat A -> pNat X -> ~ paLT A E -> ~ paLT (pAdd A X) E"
			(sExps 3
				'(mtd anr
					(exp
						(Lmpd (sylc bkL_addLe (Lsyl anll anl) (Lsyl anlr anl))
							(eord (exp (bkS_Tsyl3 ordTrans (Lsyl anll (Lsyl anl anl)) anr (Lsyl anr anl)))
								(exp (mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl)))))))))
		(theorem F bkS_jCan ((A B C class))
			#"pNat A -> pNat B -> pNat C -> pAdd (pAdd A C) u1 = pAdd (pAdd B C) u1 -> A = B"
			(let* ((nA (sH 4 1)) (nB (sH 4 2)) (nC (sH 4 3)) (E (sH 4 4)) (t1 '(La1i tu1)))
				(let* ((nAC (list 'sylc 'pAddNat nA nC)) (nBC (list 'sylc 'pAddNat nB nC)))
					(let*
						((S1
								(list 'wrLe_cancelD nAC nBC t1 (list 'mEqTrd (list 'Daddcom t1 nAC) (list 'mEqTrd E (list 'Daddcom nBC t1))))))
						(sExps 4
							(list 'wrLe_cancelD nA nB nC
								(list 'mEqTrd (list 'Daddcom nC nA) (list 'mEqTrd S1 (list 'Daddcom nB nC)))))))))
		# Congruences of the encoding
		(theorem F bkS_fencCong ((L D Y Y2 X class)) #"Y = Y2 -> bk_enc L D Y X = bk_enc L D Y2 X"
			(mm1-proof
				(let* ((p1 '(exeqd (Lsyl Teqeq1 Lid))) (p2 '(exeqd (exeqd (Lsyl Teqeq1 Lid)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(list 'mAbsCond
							(list 'oreqd (list 'aneq1d p1)
								(list 'aneqd (list 'noteqd p1) (list 'Lsyl 'bCEval (list 'mAbsCond (list 'oreqd (list 'aneq1d p2) (list 'aneq1d (list 'noteqd p2))))))))))))
		(theorem F bkS_fencCongX ((L D Y X X2 class)) #"X = X2 -> bk_enc L D Y X = bk_enc L D Y X2"
			(mm1-proof
				(let*
					((cv
							'(Taddeq2d
								(Tmuleq2d (Lsyl bkS_ucong (Lsyl wrCode_theCong (mAbsCond (aneq2d (aneq2d (Lsyl Teqeq2 Lid)))))))))
						(ta
							'(Taddeq2d
								(Tmuleq2d (Taddeq2d (Lsyl Tmuleq1 (Lsyl wrCode_theCong (mAbsCond (aneq2d (aneq2d (Lsyl Teqeq2 Lid)))))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						(list 'mAbsCond
							(list 'oreqd (list 'aneq2d (list 'Lsyl 'bCEval cv))
								(list 'aneq2d (list 'Lsyl 'bCEval (list 'mAbsCond (list 'oreqd (list 'aneq2d (list 'Lsyl 'bCEval ta)) '(aneq2d (Lsyl bCEval Lid))))))))))))
		# Block `j` is in the program (R3.2.2 `fwB_*`)
		(theorem F bkS_ffst ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_fst (ir_pair A B) = A"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux4 @ !! eex aux2 @ mpbid
					(Lsyl eal @ Lsyl anl @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anll anr) (Lsyl anl anl)))))
		(theorem F bkS_fsnd ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_snd (ir_pair A B) = B"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux2 @ !! eex aux4 @ mpbid
					(Lsyl eal @ Lsyl anr @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anlr anr) (Lsyl anl anl)))))
		(theorem F bkS_ffstCong ((X Y class)) #"X = Y -> bk_fst X = bk_fst Y"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq1d @ Lsyl Teqeq2 Lid))
		(theorem F bkS_fsndCong ((X Y class)) #"X = Y -> bk_snd X = bk_snd Y"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq1d @ Lsyl Teqeq2 Lid))
		(theorem F bkS_fblockParts ((L J class) (v s b set))
			#"bk_at L J = ir_block v s b -> bk_bv L J = v /\ (bk_sig L J = s /\ bk_body L J = b)"
			(let*
				((sa
						'(mEqTrd (Lsyl bkS_fsndCong Lid)
							(La1i (bkS_fsnd ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))))
				(list 'iand
					'(mEqTrd (Lsyl bkS_ffstCong Lid)
						(La1i (bkS_ffst ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
					(list 'iand
						(list 'mEqTrd (list 'Lsyl 'bkS_ffstCong sa) '(La1i (bkS_ffst ir_setIsSet ir_setIsSet)))
						(list 'mEqTrd (list 'Lsyl 'bkS_fsndCong sa) '(La1i (bkS_fsnd ir_setIsSet ir_setIsSet)))))))
		(theorem F bkS_fatCong ((L J K class)) #"J = K -> bk_at L J = bk_at L K"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq1d @ Lsyl Teqeq2 Lid))
		(theorem F bkS_fprogEl ((L class) (y set) (bound i set))
			#"y ec. bk_prog L <-> E. i (word_below (bk_nb L) i /\ bk_nth L i y)"
			'(!! clabE aux1 @ exeqd @ aneq2d @ Lsyl bkS_LnthCongX @ Lsyl (bi2i mSetEq) Lid))
		# The block of a code value
		(theorem F bkS_jBlkP ((L V class) (n y set))
			#"n =s y -> (word_below (bk_nb L) n /\ bk_bv L n = V <-> word_below (bk_nb L) y /\ bk_bv L y = V)"
			'(aneqd bkS_sbelowCong (Lsyl Teqeq1 (Lsyl bkS_ffstCong (Lsyl bkS_fatCong (bi2i mSetEq))))))
		(theorem F bkS_jBlkEq ((L D V class) (bound r set))
			#"bk_src L D -> word_below (bk_nb L) r -> bk_bv L r = V -> bk_blk L V = r"
			(mm1-proof
				(let*
					((src '(Lsyl anll (Lsyl anl anl))) (wbr '(Lsyl anlr (Lsyl anl anl)))
						(thr '(Lsyl anr (Lsyl anl anl))))
					(let* ((INJ (list 'Lsyl 'anll (list 'Lsyl 'anrr src))))
						(let*
							((FW (list 'Lmpd (list 'mEqTrd '(Lsyl anr anr) (list 'opsSym thr)) (list 'Lmpd wbr (list 'Lmpd '(Lsyl anl anr) (list 'Lsyl 'eal (list 'Lsyl 'eal INJ))))))
								(BW (list 'iand (list 'mpbird '(Lsyl bkS_sbelowCong (Lsyl (bi1i mSetEq) anr)) wbr) (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fatCong anr)) thr))))
							(with-dummies (aux1)
								(sExps 3 (list 'sylc '(bkS_Tthe bkS_jBlkP) '(Lsyl indNatCv (Lsyl anl anlr)) (list '!! 'iald 'y (list 'exp (list 'ibid (list 'exp FW) (list 'exp BW))))))))))))
		(def F local bkS_jBlkG ((L S v class) (dummy b r set)) wff
			#"E. r E. b (word_below (bk_nb L) r /\ (bk_bv L r = v /\ (bk_sig L r = S /\ bk_body L r = b)))")
		(theorem F bkS_jBlk ((L D class) (S v set))
			#"bk_src L D -> bk_val L D (ir_tCode S) v -> bkS_jBlkG L S v"
			(mm1-proof
				(let* ((AT '(mEqTrd (Lsyl bkS_nthAt (Lsyl anr anr)) (Lsyl anl (Lsyl anr anl)))))
					(let* ((PARTS (list 'Lsyl 'bkS_fblockParts AT)) (X8V (list 'Lsyl 'anlr (sUp 3 'anr))))
						(let*
							((BODY (list 'Lsyl '(!! iex r) (list 'Lsyl '(!! iex b) (list 'iand '(Lsyl anl anr) (list 'iand (list 'mEqTrd (list 'Lsyl 'anl PARTS) X8V) (list 'Lsyl 'anr PARTS)))))))
							(with-dummies (aux1 aux2 aux3)
								(sExps 2 (list 'Lmpd (list 'Lsyl 'anl (sH 2 2)) (sElim '(y8 x8) (list 'Lmpd '(sylc irt_codeVal (Lsyl anll anr) (Lsyl anr anr)) (sElim '(b) (list 'Lmpd 'anr (sElim '(y9) (list 'Lmpd '(mpbid (La1i bkS_fprogEl) (Lsyl anr anr)) (sElim '(r) BODY)))))))))))))))
		# Table cell numbers are injective (R3.3.1 `wrLe_zeroMul`, `wrLe_mulLe`, `wrLe_mulCancel` for a positive `N`)
		(theorem F bkS_fzeroMul
			((G wff) (N K class) (nn #"G -> pNat N") (pos #"G -> paLT mz N") (nk #"G -> pNat K")
				(e #"G -> pMul N K = mz"))
			#"G -> K = mz"
			'(casesd idd @ exp @ !! opsUse d (sylc ordNonzero (anwl nk) anr) @ word_noUp (La1i pZeroNat)
				(sylc pMulNat (anwll nn) (Lsyl bNatCv anrl)) (anwll pos) @ mEqTrd
				(Daddcom (anwll nn) (sylc pMulNat (anwll nn) (Lsyl bNatCv anrl))) @ mEqTrd
				(opsSym (DmulS2 (anwll nn) (Lsyl bNatCv anrl))) @ mEqTrd
				(Tmuleq2d @ mEqTrd (Lsyl Tsuceq (opsSym (Dadd01 (Lsyl bNatCv anrl)))) @ mEqTrd
					(opsSym (DaddS1 (La1i pZeroNat) (Lsyl bNatCv anrl))) anrr) (anwll e)))
		(theorem F bkS_fmulLe
			((G wff) (N A B class) (nn #"G -> pNat N") (pos #"G -> paLT mz N") (nb #"G -> pNat B")
				(le #"G -> word_le B A") (e #"G -> pMul N A = pMul N B"))
			#"G -> A = B"
			'(!! opsUse k le @ mEqTrd (opsSym anrr) @ mEqTrd
				(Lsyl Taddeq2 @ bkS_fzeroMul (anwl nn) (anwl pos) (Lsyl bNatCv anrl) @ wrLe_cancelD
					(sylc pMulNat (anwl nn) (Lsyl bNatCv anrl)) (La1i pZeroNat)
					(sylc pMulNat (anwl nn) (anwl nb)) @ mEqTrd
					(opsSym (Dmuladd (anwl nn) (anwl nb) (Lsyl bNatCv anrl))) @ mEqTrd (Tmuleq2d anrr) @
					mEqTrd (anwl e) (opsSym (Dadd02 (sylc pMulNat (anwl nn) (anwl nb)))))
				(Dadd02 (anwl nb))))
		(theorem F bkS_fmulCancel
			((G wff) (N A B class) (nn #"G -> pNat N") (pos #"G -> paLT mz N") (na #"G -> pNat A")
				(nb #"G -> pNat B") (e #"G -> pMul N A = pMul N B"))
			#"G -> A = B"
			'(Lmpd (sylc word_compare na nb) @ eord
				(exp @ bkS_fmulLe (anwl nn) (anwl pos) (anwl nb) anr (anwl e))
				(exp @ opsSym @ bkS_fmulLe (anwl nn) (anwl pos) (anwl na) (word_ltLe (anwl na) anr)
					(opsSym (anwl e)))))
		(theorem F bkS_fcellInj ((N I I2 class) (bound r r2 set))
			#"pNat N -> finiteNat r -> finiteNat r2 -> pNat I -> pNat I2 -> paLT I N -> paLT I2 N -> pAdd (pMul r N) I = pAdd (pMul r2 N) I2 -> r = r2 /\ I = I2"
			(mm1-proof
				(let* ((h (lambda (k) (sH 8 k))))
					(let*
						((nr (list 'Lsyl 'indNatCv (h 2))) (nr2 (list 'Lsyl 'indNatCv (h 3)))
							(qe '(Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl (bi2i mSetEq) anl)))))
						(let*
							((RA (list 'iand (h 6) (list '!! 'put 'q8 (list 'exp (list 'iand (list 'mpbird '(Lsyl bFin anl) (list 'Lsyl (h 2) 'anr)) qe)))))
								(RB (list 'iand (h 7) (list '!! 'put 'q8 (list 'exp (list 'iand (list 'mpbird '(Lsyl bFin anl) (list 'Lsyl (h 3) 'anr)) (list 'mEqTrd qe (list 'Lsyl (list 'opsSym (h 8)) 'anr)))))))
								(nrN (list 'sylc 'pMulNat nr (h 1))) (nr2N (list 'sylc 'pMulNat nr2 (h 1)))
								(pos (list 'Lmpd (list 'Lsyl 'bkS_TzeroLe (h 4)) (list 'eord (list 'exp (list 'mpbird '(Lsyl word_ltCongL anr) (sUp 1 (h 6)))) (list 'exp (list 'bkS_Tsyl3 'ordTrans '(La1i pZeroNat) 'anr (sUp 1 (h 6))))))))
							(let* ((iEq (sApp 'word_remUnique (h 1) (h 4) (h 5) RA RB)))
								(let* ((e2 (list 'mEqTrd (list 'Daddcom (h 4) nrN) (list 'mEqTrd (list 'mEqTrd (h 8) (list 'Lsyl 'Taddeq2 (list 'opsSym iEq))) (list 'Daddcom nr2N (h 4)))))) (let* ((e4 (list 'mEqTrd (list 'Dmulcom (h 1) nr) (list 'mEqTrd (list 'wrLe_cancelD nrN nr2N (h 4) e2) (list 'Dmulcom nr2 (h 1)))))) (refine (sExps 8 (list 'iand (list 'bkS_fmulCancel (h 1) pos nr nr2 e4) iEq)))))))))))
		# The initial data cells: an encoded value is a set; the value of cell `C` is its unique `bk_dcell` value
		(theorem F bkS_fencSet ((L D Y class) (x set) (bound e set)) #"E. e e = bk_enc L D Y x"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				(list 'ax_mp 'tru
					(list 'casesd
						(list 'exp
							(list 'Lmpd '(La1i (ax_mp bkS_sumNat bk_addrNat))
								(list '!! 'eximd 'e (list 'exp (list 'mEqTrd '(Lsyl anr anr) '(opsSym (Lsyl wr_iteT (Lsyl anr anl))))))))
						(list 'exp
							(list 'casesd
								(list 'exp (list 'Lmpd '(La1i (ax_mp (ax_mp (ax_mp (ax_mp pTheNat (ax_mp pTheNat pMulNat)) (ax_mp tu40 pAddNat)) (ax_mp tu8 pMulNat)) (ax_mp bkL_caBase pAddNat))) (list '!! 'eximd 'e (list 'exp (list 'mEqTrd '(Lsyl anr anr) '(opsSym (mEqTrd (Lsyl wr_iteF (Lsyl anr (Lsyl anl anl))) (Lsyl wr_iteT (Lsyl anr anl)))))))))
								(list 'exp (list '!! 'put 'e (list 'exp (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) '(opsSym (mEqTrd (Lsyl wr_iteF (Lsyl anr (Lsyl anl anr))) (Lsyl wr_iteF (Lsyl anr anr))))))))))))))
		(def F local bkS_fdvU ((L D C V class) (dummy c set)) wff #"A. c (bk_dcell L D C c <-> c = V)")
		(theorem F bkS_fdvAt ((L D C V class) (bound e set))
			#"E. e e = V -> pNat C -> bkS_fdvU L D C V -> x_at (bk_DV L D) C = V"
			(mm1-proof
				(let*
					((REL
							'(La1i
								(!! relationAt a8 b8 (exp (bitrd (Lsyl bkSc_k_bk_dcell_2 (Lsyl (bi2i mSetEq) anl)) (Lsyl bkSc_k_bk_dcell_3 (Lsyl (bi2i mSetEq) anr))))))))
					(refine
						(sExps 3
							(list '!! 'opsUseNat 'm9 (sH 3 2)
								(list 'mEqTrd '(Lsyl x_atCong (opsSym anrr)) (list 'sylc 'bkS_nxatSet (list 'Lsyl (sH 3 1) 'anl) (list '!! 'iald 'c (list 'bitrd REL (list 'bitrd '(Lsyl bkSc_k_bk_dcell_2 anrr) (list 'Lsyl 'eal (list 'Lsyl (sH 3 3) 'anl)))))))))))))
		(theorem F bkS_fadd1 ((X class)) #"pNat X -> pAdd X u1 = ms X"
			'(mEqTrd (La1i (ax_mp (ax_mp wrW_s0 Teqcom) Taddeq2))
				(mEqTrd (DaddS2 Lid (La1i pZeroNat)) (Lsyl Tsuceq (Dadd02 Lid)))))
		# Frame cell `C` of the image holds entry value `i` of block 0, `C + i + 1 = k`
		(theorem F bkS_fdvFr ((L D C class) (i t x set))
			#"bk_src L D -> pNat C -> pAdd (pAdd C i) u1 = bk_k L mz -> bk_nth (bk_sig L mz) i t -> bk_nth (bk_dp D) i x -> x_at (bk_DV L D) C = bk_enc L D t x"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(let* ((ni (list 'Lsyl 'bkS_snthNat (h 4))) (nC (h 2)) (nk '(La1i pTheNat)))
						(let*
							((nCi (list 'sylc 'pAddNat nC ni))
								(DO (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anrr (h 1))))))
							(let*
								((ltS (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'opsSym (h 3)) (list 'Lsyl 'bkS_fadd1 nCi))) (list 'Lsyl 'ordLtSuccSelf nCi))) (kfs (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anr DO))))))
								(let* ((ltCk (list 'Lmpd (list 'sylc 'bkL_addLe nC ni) (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (sUp 1 nC) 'anr (sUp 1 ltS))) (list 'exp (list 'mpbird '(Lsyl word_ltCongL anr) (sUp 1 ltS)))))) (ltS2 (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Daddcom ni nC)) ltS))) (let* ((ltik (list 'Lmpd (list 'sylc 'bkL_addLe ni nC) (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (sUp 1 ni) 'anr (sUp 1 ltS2))) (list 'exp (list 'mpbird '(Lsyl word_ltCongL anr) (sUp 1 ltS2)))))) (ltCfs (sApp 'bkS_fltLe nC nk '(La1i tu40) ltCk kfs))) (let* ((AT (lambda (I hn) (list 'mEqTrd (list 'Lsyl 'bkS_fatCong I) (list 'Lsyl 'bkS_nthAt hn)))) (p (lambda (q) (list 'Lsyl q '(Lsyl anl anr))))) (let* ((BW (list 'orld (list 'iand (sUp 1 ltCfs) (list 'orld (list '!! 'put 'i9 (list 'exp (list 'iand (list 'iand (list 'iand (list 'mpbird '(Lsyl bFin anl) (p (list 'Lsyl 'bkS_Tfin ni))) (list 'mpbird '(Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl)) (p ltik))) (list 'mEqTrd '(Lsyl Taddeq1 (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl))) (p (h 3)))) (list 'mEqTrd '(Lsyl anr anr) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_fencCong (AT '(Lsyl (bi2i mSetEq) anl) (p (h 4)))) (list 'Lsyl 'bkS_fencCongX (AT '(Lsyl (bi2i mSetEq) anl) (p (h 5)))))))))))))) (u2 (lambda (q) (sUp 1 q)))) (let* ((ni9 '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))))) (let* ((I9 (list 'wrLe_cancelD ni9 (u2 ni) (u2 nC) (list 'wrLe_cancelD (list 'sylc 'pAddNat (u2 nC) ni9) (u2 nCi) '(La1i tu1) (list 'mEqTrd (list 'Daddcom '(La1i tu1) (list 'sylc 'pAddNat (u2 nC) ni9)) (list 'mEqTrd (list 'mEqTrd '(Lsyl anr (Lsyl anl anr)) (list 'opsSym (u2 (h 3)))) (list 'Daddcom (u2 nCi) '(La1i tu1)))))))) (let* ((F1 (list 'mEqTrd '(Lsyl anr anr) (list 'mEqTrd (list 'Lsyl 'bkS_fencCong (AT I9 (u2 (h 4)))) (list 'Lsyl 'bkS_fencCongX (AT I9 (u2 (h 5))))))) (F2 (list 'exp (list 'sylc 'absurd '(Lsyl anl anr) (sUp 1 ltCk)))) (F3 (let* ((nX (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) '(La1i pTheNat)) '(Lsyl indNatCv (Lsyl anl (Lsyl anlr anr)))))) (list 'sylc 'absurd (sApp 'bkS_fgeFs '(La1i tu40) nX '(La1i (ax_mp tu40 ordIrrefl))) (list 'mpbid '(Lsyl word_ltCongL (Lsyl anl (Lsyl anr anr))) (u2 ltCfs)))))) (let* ((FW (list 'eord (list 'syl5 'anr (list 'eord (sElim '(i9) F1) F2)) (sElim '(r9 i9) F3)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22) (sExps 5 (sApp 'bkS_fdvAt '(La1i bkS_fencSet) (h 2) (list '!! 'iald 'c (list 'ibid FW (list 'exp BW))))))))))))))))))))
		# Table cell `(r, i)` of the image holds its declared value
		(theorem F bkS_fdvTb ((L D class) (x set) (bound r i set))
			#"bk_src L D -> word_below (bk_nt D) r -> word_below (bk_ncell D) i -> bk_nth (bk_tc D r) i x -> x_at (bk_DV L D) (pAdd bk_fs (pAdd (pMul r (bk_ncell D)) i)) = bk_enc L D (bk_te D r) x"
			(mm1-proof
				(let* ((h (lambda (k) (sH 4 k))))
					(let*
						((nX
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2))) '(La1i pTheNat)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3)))))
							(TE
								(lambda (R) (list 'Lsyl 'bkS_ffstCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))))
							(TC
								(lambda (R) (list 'Lsyl 'bkSc_k_bk_at_0 (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))))))
						(let* ((GE (sApp 'bkS_fgeFs '(La1i tu40) nX '(La1i (ax_mp tu40 ordIrrefl)))))
							(let*
								((GG (lambda (p) (list 'Lsyl p '(Lsyl anl (Lsyl anr anr))))) (RR '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (II '(Lsyl (bi2i mSetEq) anl)))
								(let* ((BW (list 'orrd (list '!! 'put 'r9 (list 'exp (list '!! 'put 'i9 (list 'exp (list 'iand (list 'iand (list 'mpbird '(Lsyl bkS_sbelowCong (Lsyl anl anr)) (GG (h 2))) (list 'mpbird '(Lsyl bkS_sbelowCong anl) (GG (h 3)))) (list 'iand (list 'opsSym (list 'Taddeq2d (list 'Taddeqd (list 'Lsyl 'Tmuleq1 RR) II))) (list 'mEqTrd '(Lsyl anr (Lsyl anr anr)) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_fencCong (TE RR)) (list 'Lsyl 'bkS_fencCongX (list 'mEqTrd (TC RR) (list 'mEqTrd (list 'Lsyl 'bkS_fatCong II) (list 'Lsyl 'bkS_nthAt (GG (h 4))))))))))))))))) (u (lambda (p) (sUp 1 p)))) (let* ((nX9 (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) '(La1i pTheNat)) '(Lsyl indNatCv (Lsyl anl (Lsyl anlr anr)))))) (let* ((INJ (sApp 'bkS_fcellInj '(La1i pTheNat) (list 'Lsyl 'anl (u (h 2))) '(Lsyl anl (Lsyl anll anr)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (u (h 3)))) '(Lsyl indNatCv (Lsyl anl (Lsyl anlr anr))) (list 'Lsyl 'anr (u (h 3))) '(Lsyl anr (Lsyl anlr anr)) (list 'wrLe_cancelD (u nX) nX9 '(La1i tu40) '(Lsyl anl (Lsyl anr anr)))))) (let* ((R9 (list 'opsSym (list 'Lsyl 'anl INJ))) (I9 (list 'opsSym (list 'Lsyl 'anr INJ)))) (let* ((FW (list 'eord (list 'syl5 'anl (list 'exp (list 'sylc 'absurd (u GE) 'anr))) (sElim '(r9 i9) (list 'mEqTrd '(Lsyl anr (Lsyl anr anr)) (list 'mEqTrd (list 'Lsyl 'bkS_fencCong (TE R9)) (list 'Lsyl 'bkS_fencCongX (list 'mEqTrd (TC R9) (list 'mEqTrd (list 'Lsyl 'bkS_fatCong I9) (list 'Lsyl 'bkS_nthAt (u (h 4)))))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (sExps 4 (sApp 'bkS_fdvAt '(La1i bkS_fencSet) (list 'sylc 'pAddNat '(La1i tu40) nX) (list '!! 'iald 'c (list 'ibid FW (list 'exp BW)))))))))))))))))
		# Cell `r N + I` of `R` rows of `N` cells is below `R N`
		(theorem F bkS_fcellLt ((N R I class) (bound r set))
			#"pNat N -> finiteNat r -> paLT r R -> pNat I -> paLT I N -> paLT (pAdd (pMul r N) I) (pMul R N)"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(let* ((nr (list 'Lsyl 'indNatCv (h 2))))
						(let* ((nrN (list 'sylc 'pMulNat nr (h 1))) (nsr (list 'Lsyl 'pSuccNat nr)))
							(let*
								((LT2 (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Dmulcom nr (h 1))) (list 'mEqTrd (list 'opsSym (list 'DmulS2 (h 1) nr)) (list 'Dmulcom (h 1) nsr)))) (sApp 'wrW_ltAddL (h 4) nrN (h 5)))) (u2 (lambda (p) (sUp 2 p))) (P '(Lsyl anl (Lsyl anr anr))))
								(let* ((nd '(Lsyl indNatCv (Lsyl anl anr)))) (let* ((gQ (lambda (p) (list 'Lsyl p '(Lsyl anl (Lsyl anl anr))))) (ndQ (list 'Lsyl nd '(Lsyl anl anr)))) (let* ((EQ2 (list 'mEqTrd (list 'Lsyl 'Taddeq2 (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) '(Lsyl anr (Lsyl anr anr)))) (list 'mEqTrd (list 'Taddeqd (list 'Dmulcom (gQ nsr) (gQ (h 1))) (list 'Dmulcom ndQ (gQ (h 1)))) (list 'mEqTrd (list 'opsSym (list 'Dmuladd (gQ (h 1)) (gQ nsr) ndQ)) (list 'mEqTrd (list 'Dmulcom (gQ (h 1)) (list 'sylc 'pAddNat (gQ nsr) ndQ)) (list 'Lsyl 'Tmuleq1 '(Lsyl anr (Lsyl anr (Lsyl anl anr)))))))))) (let* ((LE (list 'Lmpd (h 3) (sElim '(d) (list 'Lmpd (list 'sylc 'pMulNat nd (sUp 1 (h 1))) (sElim '(k) (list '!! 'put 'k8 (list 'exp (list 'iand '(mpbird (Lsyl bFin anl) (Lsyl anl (Lsyl anr anr))) EQ2))))))))) (refine (sExps 5 (sApp 'wrW_ltLe (list 'sylc 'pAddNat nrN (h 4)) LT2 LE)))))))))))))
		(theorem F bkS_fvalTyCong ((A B class)) #"A = B -> (bk_valTy A <-> bk_valTy B)"
			'(oreqd (oreqd (Lsyl Teqeq1 Lid) (Lsyl Teqeq1 Lid)) (!! exeqd aux1 @ Lsyl Teqeq1 Lid)))
		# Parameters of block 0 have value types
		(theorem F bkS_fsig0VT ((L D class) (t set) (bound i set))
			#"bk_src L D -> word_below (bk_k L mz) i -> bk_nth (bk_sig L mz) i t -> bk_valTy t"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 1 (sH 3 k)))) (z0eq '(Lsyl anr anr)))
					(let*
						((blk
								(sApp 'bkL_srcBlk (h 1) (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'word_ltCongL z0eq) (list 'Lsyl 'anr (list 'Lsyl 'anl (h 1))))))))
						(let*
							((inst (list 'Lmpd (list 'mpbird (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkSc_k_bk_k_1 z0eq)) (h 2)) (list 'Lsyl 'eal (list 'Lsyl 'anrr (list 'Lsyl 'anl blk))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
								(sExps 3 (list 'Lmpd '(La1i pZeroNat) (sElim '(z0) (list 'Lmpd inst (sElim '(t3) (list 'mpbid (list 'Lsyl 'bkS_fvalTyCong (sApp 'bkS_nthFun (list 'mpbid (list 'Lsyl 'bkS_LnthCongL (list 'Lsyl 'bkSc_k_bk_sig_1 (sUp 1 z0eq))) '(Lsyl anl anr)) (sUp 1 (h 3)))) '(Lsyl anr anr)))))))))))))
		# Prefix sums are monotone
		(theorem F bkS_leTr ((A B C class))
			#"pNat A -> (paLT A B \/ A = B) -> (paLT B C \/ B = C) -> (paLT A C \/ A = C)"
			'(exp @ eord (exp @ orld @ bkS_Tsyl3 bkL_leLt anll anlr anr)
				(exp @ mpbid (oreqd (Lsyl ordLtCongR anr) (Lsyl Teqeq2 anr)) anlr)))
		(def F local bkS_leP ((F I X class) (dummy i set)) wff
			#"A. i (word_below X i -> pNat (x_at F i)) -> (paLT I X \/ I = X) -> (paLT (bk_sum F I) (bk_sum F X) \/ bk_sum F I = bk_sum F X)")
		(theorem F bkS_lePCong ((F I X Y class)) #"X = Y -> (bkS_leP F I X <-> bkS_leP F I Y)"
			'(imeqd (!! aleqd i @ imeq1d xBelowBound) @ imeqd (oreqd ordLtCongR Teqeq2) @ oreqd
				(Lsyl ordLtCongR bkS_ucong) (Lsyl Teqeq2 bkS_ucong)))
		(theorem F bkS_leP0 ((F I class)) #"pNat I -> bkS_leP F I mz"
			(with-dummies (aux1)
				'(a1d @ eord (exp @ sylc absurd (Lsyl ordZeroLeast anl) anr) (exp @ orrd @ Lsyl bkS_ucong anr))))
		(theorem F bkS_lePS ((F I class) (y set)) #"pNat I /\ pNat y -> bkS_leP F I y -> bkS_leP F I (ms y)"
			(mm1-proof
				(let*
					((nI '(Lsyl anl (Lsyl anll anl))) (ny '(Lsyl anr (Lsyl anll anl))) (Py '(Lsyl anlr anl))
						(H '(Lsyl anr anl)))
					(let*
						((TY (list 'mpbid (list 'sylc 'bkS_TltSucc nI ny) 'anr))
							(HY (list 'sylc 'bkS_uhypLt H (list 'Lsyl 'ordLtSuccSelf ny)))
							(nS (list 'Lsyl 'bkS_unat ny))
							(nF
								(list 'sylc 'bkS_uhypAt H (list 'iand (list 'Lsyl 'bkS_Tfin ny) (list 'Lsyl 'ordLtSuccSelf ny))))
							(E (list 'opsSym (list 'Lsyl 'bkS_sumSucc ny))))
						(let*
							((STEP (list 'mpbid (list 'oreqd (list 'Lsyl 'ordLtCongR E) (list 'Lsyl 'Teqeq2 E)) (list 'sylc 'bkL_addLe nS nF))))
							(with-dummies (aux1)
								(list 'exp (list 'exp (list 'eord (list 'exp (sApp 'bkS_leTr (list 'Lsyl 'bkS_unat nI) (list 'Lmpd TY (list 'Lmpd HY Py)) STEP)) '(exp (orrd (Lsyl bkS_ucong anr))))))))))))
		(theorem F bkS_sumLe ((F N I class) (bound i set))
			#"pNat I -> pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> (paLT I N \/ I = N) -> (paLT (bk_sum F I) (bk_sum F N) \/ bk_sum F I = bk_sum F N)"
			'(!! interpIndD x y bkS_lePCong bkS_lePCong bkS_lePCong bkS_lePCong bkS_leP0 bkS_lePS))
		# An index below a prefix sum splits into a term index and an offset below that term
		(def F local bkS_spP ((F K X class) (dummy a i j set)) wff
			#"A. i (word_below X i -> pNat (x_at F i)) -> paLT K (bk_sum F X) -> E. j E. a ((word_below X j /\ word_below (x_at F j) a) /\ K = pAdd (bk_sum F j) a)")
		(theorem F bkS_spPCong ((F K X Y class)) #"X = Y -> (bkS_spP F K X <-> bkS_spP F K Y)"
			'(imeqd (!! aleqd i @ imeq1d xBelowBound) @ imeqd (Lsyl ordLtCongR bkS_ucong) @ !! exeqd j @
				!! exeqd a @ aneq1d @ aneq1d xBelowBound))
		(theorem F bkS_spP0 ((F K class)) #"pNat K -> bkS_spP F K mz"
			(with-dummies (aux1 aux2 aux3)
				'(a1d @ exp @ sylc absurd (Lsyl ordZeroLeast anl)
					(mpbid (Lsyl ordLtCongR (La1i bkS_sumZero)) anr))))
		(theorem F bkS_spCa ((F X K class) (y a b set))
			#"a =s b -> ((word_below X y /\ word_below (x_at F y) a) /\ K = pAdd (bk_sum F y) a <-> (word_below X y /\ word_below (x_at F y) b) /\ K = pAdd (bk_sum F y) b)"
			'(aneqd (aneq2d xBelowIdx) (Lsyl Teqeq2 (Lsyl Taddeq2 (bi2i mSetEq)))))
		(theorem F bkS_spCj ((F X K class) (j y set) (bound a set))
			#"j =s y -> (E. a ((word_below X j /\ word_below (x_at F j) a) /\ K = pAdd (bk_sum F j) a) <-> E. a ((word_below X y /\ word_below (x_at F y) a) /\ K = pAdd (bk_sum F y) a))"
			'(!! exeqd a @ aneqd (aneqd xBelowIdx (Lsyl xBelowBound (Lsyl x_atCong (bi2i mSetEq))))
				(Lsyl Teqeq2 (Lsyl Taddeq1 (Lsyl bkS_ucong (bi2i mSetEq))))))
		(theorem F bkS_spPS ((F K class) (y set)) #"pNat K /\ pNat y -> bkS_spP F K y -> bkS_spP F K (ms y)"
			(mm1-proof
				(let*
					((nK '(Lsyl anl (Lsyl anll anl))) (ny '(Lsyl anr (Lsyl anll anl))) (Py '(Lsyl anlr anl))
						(H '(Lsyl anr anl)) (LT 'anr))
					(let*
						((nS (list 'Lsyl 'bkS_unat ny))
							(wy (list 'iand (list 'Lsyl 'bkS_Tfin ny) (list 'Lsyl 'ordLtSuccSelf ny))))
						(let* ((nF (list 'sylc 'bkS_uhypAt H wy)) (u (lambda (n p) (sUp n p))))
							(let*
								((C1 (list 'Lmpd (list 'Lmpd 'anr (list 'Lmpd (list 'sylc 'bkS_uhypLt (u 1 H) (list 'Lsyl 'ordLtSuccSelf (u 1 ny))) (u 1 Py))) (list '!! 'eximd 'j (list '!! 'eximd 'a (list 'exp (list 'iand (list 'iand (list 'Lmpd '(Lsyl anll anr) (list 'bkS_nwbS (u 2 ny))) '(Lsyl anlr anr)) '(Lsyl anr anr))))))) (S1 (list 'opsSym (list 'Lsyl 'bkS_sumSucc ny))))
								(let* ((nd '(Lsyl indNatCv (Lsyl anl anr))) (ed '(Lsyl anr anr))) (let* ((KK (list 'mEqTrd (list 'Lsyl 'Taddeq1 (u 4 (list 'opsSym S1))) (list 'mEqTrd (list 'Daddass (u 4 nS) (u 4 nF) nd) (list 'mEqTrd (list 'Taddeq2d ed) '(Lsyl anrr (Lsyl anl anl))))))) (let* ((ABS (list '!! 'opsUse 'd (list 'bkM_nlt '(Lsyl indNatCv (Lsyl anrl anl)) (u 3 nF) 'anr) (list 'sylc 'absurd (list 'Lsyl 'ordIrrefl (u 4 nK)) (sApp 'wrW_ltLe (u 4 nK) (u 4 LT) (list 'word_leI nd KK)))))) (let* ((LTA (list 'casesd '(exp anr) (list 'exp ABS)))) (let* ((P9 (list 'iand (list 'iand (u 2 wy) (list 'iand 'anrl LTA)) '(opsSym anrr)))) (let* ((C2 (list '!! 'opsUse 'a9 (list 'bkM_nlt (u 1 nK) (u 1 nS) 'anr) (list 'Lmpd (list 'Lmpd P9 '(La1i (!! put a (exp (mpbird (Lsyl bkS_spCa anl) anr))))) '(La1i (!! put j (exp (mpbird (Lsyl bkS_spCj anl) anr)))))))) (with-dummies (aux1) (list 'exp (list 'exp (list 'exp (list 'casesd (list 'exp C1) (list 'exp C2))))))))))))))))))
		(theorem F bkS_sumSplit ((F N K class) (bound i j a set))
			#"pNat K -> pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> paLT K (bk_sum F N) -> E. j E. a ((word_below N j /\ word_below (x_at F j) a) /\ K = pAdd (bk_sum F j) a)"
			'(!! interpIndD x y bkS_spPCong bkS_spPCong bkS_spPCong bkS_spPCong bkS_spP0 bkS_spPS))
		# Every slot number below the total is a slot position `bk_idx L j m t q`
		(theorem F bkS_idxCases
			((bound j m t q set) (G P wff) (L K class) (nK #"G -> pNat K") (lt #"G -> paLT K (bk_total L)")
				(h
					#"G /\ (K = bk_idx L j m t q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) m) /\ (word_below (bk_gl L j m) t /\ word_below (bk_size L j m t) q))) -> P"))
			#"G -> P"
			(mm1-proof
				(let* ((nat (lambda (p) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl p)))))
					(let*
						((BOUNDS
								(list 'iand '(iand (Lsyl anll (Lsyl anr (Lsyl anl anl))) (Lsyl anll (Lsyl anr anl))) (list 'iand '(Lsyl anll anr) (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkL_szAt (nat '(Lsyl anll anr)))) '(Lsyl anlr anr)))))
							(EQ
								'(mEqTrd (Lsyl anr (Lsyl anr (Lsyl anl anl))) (Taddeq2d (mEqTrd (Lsyl anr (Lsyl anr anl)) (Taddeq2d (Lsyl anr anr)))))))
						(let*
							((B3 (list 'Lsyl 'h (list 'iand '(Lsyl anl (Lsyl anl anl)) (list 'iand EQ BOUNDS)))))
							(let*
								((S3 (sApp '(!! bkS_sumSplit i8 t q) (nat '(Lsyl anlr anr)) '(La1i pTheNat) '(La1i bkL_szH) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_gszAt (nat '(Lsyl anll anr)))) '(Lsyl anr (Lsyl anlr anr))))))
								(let* ((S2 (sApp '(!! bkS_sumSplit i8 m b) (nat '(Lsyl anlr anr)) '(Lsyl pSuccNat (La1i pTheNat)) '(La1i bkL_gszH) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_bszAt (nat '(Lsyl anll anr)))) '(Lsyl anr (Lsyl anlr anr)))))) (with-dummies (aux1 aux2) (list 'Lmpd (sApp '(!! bkS_sumSplit i8 j a) 'nK '(La1i bkL_lenNat) '(La1i bkL_bszH) 'lt) (sElim '(j a) (list 'Lmpd S2 (sElim '(m b) (list 'Lmpd S3 (sElim '(t q) B3))))))))))))))
		(theorem F bkS_leW ((A B class)) #"pNat A -> (paLT A B \/ A = B) -> word_le A B"
			'(eord (exp @ word_ltLe anl anr) (exp @ word_leI (La1i pZeroNat) (mEqTrd (Dadd02 anl) anr))))
		(theorem F bkS_bsLe ((L D class) (r set))
			#"bk_src L D -> word_below (bk_nb L) r -> word_le (bk_bs L r) (bk_total L)"
			(with-dummies (aux1)
				(list 'exp
					(list 'sylc 'bkS_leW '(La1i bkS_sumNat)
						(sApp 'bkS_sumLe '(Lsyl indNatCv (Lsyl anl anr)) '(La1i bkL_lenNat) '(La1i bkL_bszH)
							'(orld (Lsyl anr anr)))))))
		# Code addresses are below `2^31`
		(theorem F bkS_addrLe ((K T class))
			#"pNat K -> word_le K T -> paLT (bk_addr K) (bk_addr T) \/ bk_addr K = bk_addr T"
			(mm1-proof
				(let* ((nk '(Lsyl indNatCv anrl)) (nK '(Lsyl anl anl)))
					(let* ((E (list 'mEqTrd (list 'sylc 'bk_addrPlus nK nk) '(Lsyl bkL_addrCong anrr))))
						(refine
							(list 'exp
								(list '!! 'opsUse 'k 'anr (list 'mpbid (list 'oreqd (list 'Lsyl 'ordLtCongR E) (list 'Lsyl 'Teqeq2 E)) (list 'sylc 'bkL_addLe (list 'Lsyl 'bk_addrNat nK) (list 'sylc 'pMulNat '(La1i bkL_tenNat) nk))))))))))
		(theorem F bkS_ca0Lt ((L D class)) #"bk_layout L D -> paLT (bk_ca L mz) u80000000"
			(let* ((nca '(sylc bk_caNat anl (La1i pZeroNat))))
				(list 'bkS_Tsyl3 'ordTrans nca
					(list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 nca))
						(list 'bkS_Tsyl3 'wrW_ltAddL '(La1i pZeroNat) nca (list 'La1i (bkM-lt 0 8))))
					(list 'bkS_Tsyl3 'bk_caLt 'Lid '(La1i pZeroNat)
						(list 'La1i (bkMp 'wrW_ltAddR 'pZeroNat '(ax_mp bkL_lenNat bkMe_mulNat) (bkM-lt 0 64)))))))
		(theorem F bkS_addrW ((L D K class))
			#"bk_layout L D -> pNat K -> word_le K (bk_total L) -> pNat (bk_addr K) /\ paLT (bk_addr K) u80000000"
			(let*
				((nA '(Lsyl bk_addrNat anlr))
					(CA '(opsSym (mEqTrd (Taddeq2d (Dmul02 (La1i tu8))) (Dadd02 (La1i bkL_caBase))))))
				(sExps 3
					(list 'iand nA
						(list 'bkS_Tsyl3 'bkL_leLt nA '(sylc bkS_addrLe anlr anr)
							(list 'mpbird (list 'Lsyl 'word_ltCongL CA) '(Lsyl bkS_ca0Lt anll)))))))
		(theorem F bkS_31w ((X class)) #"pNat X -> paLT X u80000000 -> x_word X"
			`(exp @ iand anl @ bkS_Tsyl3 ordTrans anl anr (La1i ,(bkM-lt 2147483648 18446744073709551616))))
		(theorem F bkS_xwCong ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F bkS_w1W ((x set)) #"word_below word_mod1 x -> x_word x"
			`(iand (Lsyl indNatCv anl)
				(bkS_Tsyl3 ordTrans (Lsyl indNatCv anl) anr (La1i ,(bkM-lt 2 18446744073709551616)))))
		(theorem F bkS_w64W ((x set)) #"word_below word_mod64 x -> x_word x"
			'(iand (Lsyl indNatCv anl) anr))
		(theorem F bkS_x0W () #"x_word mz"
			(list 'iani 'pZeroNat (bkM-lt 0 18446744073709551616)))
		# The block of a code value
		(theorem F bkS_codeR ((L D class) (t s x set) (bound r set))
			#"bk_src L D -> t = ir_tCode s -> ir_val word_V (bk_prog L) t x -> E. r (word_below (bk_nb L) r /\ bk_bv L r = x)"
			(mm1-proof
				(let* ((AT '(mEqTrd (Lsyl bkS_nthAt (Lsyl anr anr)) (Lsyl anl (Lsyl anr anl)))))
					(let*
						((BODY
								(list 'Lmpd (list 'iand '(Lsyl anl anr) (list 'Lsyl 'anl (list 'Lsyl 'bkS_fblockParts AT))) '(La1i (!! put r (exp (mpbird (Lsyl bkS_jBlkP anl) anr)))))))
						(refine
							(sExps 3
								(list 'Lmpd '(sylc irt_codeVal anlr anr) (sElim '(b) (list 'Lmpd 'anr (sElim '(y9) (list 'Lmpd '(mpbid (La1i bkS_fprogEl) (Lsyl anr anr)) (sElim '(r9) BODY))))))))))))
		# Encoded values of value types are words
		(define (sEncW w)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (sem-unfold 'ir_tWord (list w))
								(lambda (%v9) (tac-bind (sem-unfold 'ir_tCode '((cv s))) (lambda (%v10) (bkL-tu %v9 %v10 'Lid)))))
							(lambda (%v11) (tac-return (cdr %v11)))) (lambda (%v12) (tac-return (car %v12))))
					(lambda (c1)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (sem-unfold 'ir_tWord (list w)) (lambda (%v13) (tac-bind (sem-unfold 'ir_tTable '((cv w) (cv e))) (lambda (%v14) (bkL-tu %v13 %v14 'Lid))))) (lambda (%v15) (tac-return (cdr %v15))))
								(lambda (%v16) (tac-return (car %v16))))
							(lambda (c2)
								(refine (list 'Teqtr (list 'ax_mp (list 'ax_mp 'tru (list '!! 'nexd 's (list 'La1i (list 'ax_mp c1 'inot)))) 'wr_iteF) (list 'ax_mp (list 'ax_mp 'tru (list '!! 'nexd 'w (list '!! 'nexd 'e (list 'La1i (list 'ax_mp c2 'inot))))) 'wr_iteF)))))))))
		(theorem F bkS_encW1 ((L D X class)) #"bk_enc L D (ir_tWord ir_w1) X = X"
			(mm1-proof (sEncW '(cz))))
		(theorem F bkS_encW64 ((L D X class)) #"bk_enc L D (ir_tWord ir_w64) X = X"
			(mm1-proof (sEncW '(ir_n2))))
		(theorem F bkS_encW ((L D class) (t x set))
			#"bk_layout L D -> bk_valTy t -> ir_val word_V (bk_prog L) t x -> x_word (bk_enc L D t x)"
			(mm1-proof
				(let*
					((W
							(lambda (enc val ww)
								(list 'exp (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'mEqTrd '(Lsyl bkS_fencCong anr) (list 'La1i enc))) (list 'Lsyl ww (list 'mpbid (list 'Lsyl val 'anr) '(Lsyl anr anl)))))))
						(src3 '(Lsyl anl (Lsyl anll (Lsyl anl anl)))))
					(let*
						((EQ
								(list 'mEqTrd '(Lsyl wr_iteT (Lsyl (!! iex s) (Lsyl anr anl))) (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'bkSc_k_bk_bs_1 (sApp 'bkS_jBlkEq src3 '(Lsyl anl anr) '(Lsyl anr anr))))))
							(AW
								(sApp 'bkS_addrW '(Lsyl anll (Lsyl anl anl)) '(La1i bkS_sumNat) (sApp 'bkS_bsLe src3 '(Lsyl anl anr)))))
						(let*
							((CODE (sElim '(s) (list 'Lmpd (sApp 'bkS_codeR '(Lsyl anl (Lsyl anll anl)) 'anr '(Lsyl anr anl)) (sElim '(r) (list 'mpbird (list 'Lsyl 'bkS_xwCong EQ) (list 'sylc 'bkS_31w (list 'Lsyl 'anl AW) (list 'Lsyl 'anr AW))))))))
							(with-dummies (aux1 aux2)
								(sExps 3 (list 'Lmpd 'anlr (list 'eord (list 'eord (W 'bkS_encW1 'bkS_valW1 'bkS_w1W) (W 'bkS_encW64 'bkS_valW64 'bkS_w64W)) CODE)))))))))
		# Every initial data cell value is a word
		(theorem F bkS_dcW ((L D C class) (v set)) #"bk_layout L D -> bk_dcell L D C v -> x_word v"
			(mm1-proof
				(let* ((DO (lambda (src) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anrr src))))))
					(let*
						((ENT (lambda (src) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (DO src))))))
							(TABS (lambda (src) (list 'Lsyl 'anr (list 'Lsyl 'anr (DO src))))))
						(let*
							((FZ '(exp (mpbird (Lsyl bkS_xwCong (Lsyl anr anr)) (La1i bkS_x0W))))
								(FI (sElim '(i9) (list 'Lmpd (list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'eal (ENT '(Lsyl anl anll)))) (sElim '(t9 x9) (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'mEqTrd '(Lsyl anr (Lsyl anr anl)) '(mEqTrd (Lsyl bkS_fencCong (Lsyl bkS_nthAt (Lsyl anll anr))) (Lsyl bkS_fencCongX (Lsyl bkS_nthAt (Lsyl anlr anr)))))) (sApp 'bkS_encW '(Lsyl anll anl) (sApp 'bkS_fsig0VT '(Lsyl anl (Lsyl anll anl)) '(Lsyl anll (Lsyl anr anl)) '(Lsyl anll anr)) '(Lsyl anr anr)))))))
								(TR (list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'eal (list 'Lsyl 'anr (TABS '(Lsyl anl anll)))))))
							(let*
								((TB (sElim '(r9 i9) (list 'Lmpd (list 'Lmpd '(Lsyl anlr anr) (list 'Lsyl 'eal (list 'Lsyl 'anrr TR))) (sElim '(x9 t9) (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'mEqTrd '(Lsyl anrr (Lsyl anr anl)) '(mEqTrd (Lsyl bkS_fencCongX (Lsyl bkS_nthAt (Lsyl anll anr))) (Lsyl bkS_fencCong (opsSym (Lsyl anlr anr)))))) (sApp 'bkS_encW '(Lsyl anll anl) (list 'mpbird '(Lsyl bkS_fvalTyCong (Lsyl anlr anr)) (list 'Lsyl 'anll (list 'Lsyl TR 'anl))) '(Lsyl anr anr))))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (list 'exp (list 'Lmpd 'anr (list 'eord (list 'syl5 'anr (list 'eord FI FZ)) TB))))))))))
		# Initial data cells are functional
		(theorem F bkS_fsNlt ((X C class)) #"pNat X -> C = pAdd bk_fs X -> ~ paLT C bk_fs"
			(list 'exp
				(list 'mpbird '(noteqd (Lsyl word_ltCongL anr))
					(sApp 'bkS_fgeFs '(La1i tu40) 'anl '(La1i (ax_mp tu40 ordIrrefl))))))
		(theorem F bkS_ltK ((C I K class)) #"pNat C -> pNat I -> pAdd (pAdd C I) u1 = K -> paLT C K"
			(let* ((nC 'anll) (nI 'anlr) (nCI '(sylc pAddNat anll anlr)))
				(let*
					((ltS
							(list 'mpbird
								(list 'Lsyl 'ordLtCongR (list 'mEqTrd '(opsSym anr) (list 'Lsyl 'bkS_fadd1 nCI)))
								(list 'Lsyl 'ordLtSuccSelf nCI))))
					(sExps 3
						(list 'Lmpd (list 'sylc 'bkL_addLe nC nI)
							(list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (sUp 1 nC) 'anr (sUp 1 ltS)))
								(list 'exp (list 'mpbird '(Lsyl word_ltCongL anr) (sUp 1 ltS)))))))))
		(theorem F bkS_dcII ((L D C class) (v w i j set))
			#"pNat C -> ((word_below (bk_k L mz) i /\ pAdd (pAdd C i) u1 = bk_k L mz) /\ v = bk_enc L D (bk_at (bk_sig L mz) i) (bk_at (bk_dp D) i)) -> ((word_below (bk_k L mz) j /\ pAdd (pAdd C j) u1 = bk_k L mz) /\ w = bk_enc L D (bk_at (bk_sig L mz) j) (bk_at (bk_dp D) j)) -> v = w"
			(let*
				((nC 'anll) (ni '(Lsyl indNatCv (Lsyl anl (Lsyl anll anlr))))
					(nj '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr)))))
				(let* ((nCi (list 'sylc 'pAddNat nC ni)) (nCj (list 'sylc 'pAddNat nC nj)))
					(let*
						((S1
								(list 'wrLe_cancelD nCi nCj '(La1i tu1) (list 'mEqTrd (list 'Daddcom '(La1i tu1) nCi) (list 'mEqTrd '(mEqTrd (Lsyl anlr anlr) (opsSym (Lsyl anlr anr))) (list 'Daddcom nCj '(La1i tu1)))))))
						(let* ((IJ (list 'wrLe_cancelD ni nj nC S1)))
							(sExps 3
								(list 'mEqTrd '(Lsyl anr anlr) (list 'mEqTrd (list 'Lsyl 'bkS_fencCong (list 'Lsyl 'bkS_fatCong IJ)) (list 'mEqTrd (list 'Lsyl 'bkS_fencCongX (list 'Lsyl 'bkS_fatCong IJ)) '(opsSym (Lsyl anr anr)))))))))))
		(theorem F bkS_dcFF ((L D C class) (v w set) (bound i j set))
			#"pNat C -> (E. i ((word_below (bk_k L mz) i /\ pAdd (pAdd C i) u1 = bk_k L mz) /\ v = bk_enc L D (bk_at (bk_sig L mz) i) (bk_at (bk_dp D) i)) \/ (~ paLT C (bk_k L mz) /\ v = mz)) -> (E. j ((word_below (bk_k L mz) j /\ pAdd (pAdd C j) u1 = bk_k L mz) /\ w = bk_enc L D (bk_at (bk_sig L mz) j) (bk_at (bk_dp D) j)) \/ (~ paLT C (bk_k L mz) /\ w = mz)) -> v = w"
			(mm1-proof
				(let*
					((X11 (sApp 'bkS_dcII 'anll 'anlr 'anr))
						(X12
							(list 'exp
								(list 'sylc 'absurd '(Lsyl anl anr) (sApp 'bkS_ltK 'anll '(Lsyl indNatCv (Lsyl anl (Lsyl anll anlr))) '(Lsyl anlr anlr)))))
						(X21
							(list 'sylc 'absurd '(Lsyl anl anlr)
								(sApp 'bkS_ltK 'anll '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) '(Lsyl anlr anr))))
						(X22 '(exp (mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr))))))
					(refine
						(list 'eord (sElim '(i) (list 'eord (sElim '(j) X11) X12))
							(list 'exp (list 'eord (sElim '(j) X21) X22)))))))
		(theorem F bkS_dcTT ((L D C class) (v w set) (bound r i r2 i2 set))
			#"bk_src L D -> ((word_below (bk_nt D) r /\ word_below (bk_ncell D) i) /\ (C = pAdd bk_fs (pAdd (pMul r (bk_ncell D)) i) /\ v = bk_enc L D (bk_te D r) (bk_at (bk_tc D r) i))) -> ((word_below (bk_nt D) r2 /\ word_below (bk_ncell D) i2) /\ (C = pAdd bk_fs (pAdd (pMul r2 (bk_ncell D)) i2) /\ w = bk_enc L D (bk_te D r2) (bk_at (bk_tc D r2) i2))) -> v = w"
			(mm1-proof
				(let*
					((nX
							(lambda (rp ip)
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl rp)) '(La1i pTheNat)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl ip)))))
						(rA '(Lsyl anll anlr)) (iA '(Lsyl anlr anlr)) (rB '(Lsyl anll anr))
						(iB '(Lsyl anlr anr)))
					(let*
						((XEQ
								(list 'wrLe_cancelD (nX rA iA) (nX rB iB) '(La1i tu40) '(mEqTrd (opsSym (Lsyl anrl anlr)) (Lsyl anrl anr)))))
						(let*
							((INJ (sApp 'bkS_fcellInj '(La1i pTheNat) (list 'Lsyl 'anl rA) (list 'Lsyl 'anl rB) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl iA)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl iB)) (list 'Lsyl 'anr iA) (list 'Lsyl 'anr iB) XEQ)))
							(let* ((R (list 'Lsyl 'anl INJ)) (I (list 'Lsyl 'anr INJ)))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27) (sExps 3 (list 'mEqTrd '(Lsyl anrr anlr) (list 'mEqTrd (list 'Lsyl 'bkS_fencCong (list 'Lsyl 'bkS_ffstCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))) (list 'mEqTrd (list 'Lsyl 'bkS_fencCongX (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_at_0 (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))) (list 'Lsyl 'bkS_fatCong I))) '(opsSym (Lsyl anrr anr)))))))))))))
		(theorem F bkS_dcFun ((L D C class) (v w set))
			#"bk_src L D -> pNat C -> bk_dcell L D C v -> bk_dcell L D C w -> v = w"
			(mm1-proof
				(let*
					((nX
							(lambda (rp ip)
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl rp)) '(La1i pTheNat)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl ip)))))
						(up (lambda (p) (list 'Lsyl p '(Lsyl anl anl)))))
					(let*
						((FF (sApp 'bkS_dcFF (up (sH 4 2)) '(Lsyl anr (Lsyl anr anl)) '(Lsyl anr anr)))
							(FT
								(list 'sylc 'absurd (sApp 'bkS_fsNlt (nX '(Lsyl anll anr) '(Lsyl anlr anr)) '(Lsyl anrl anr)) '(Lsyl anl (Lsyl anr anl))))
							(TF
								(list 'sylc 'absurd (sApp 'bkS_fsNlt (nX '(Lsyl anll (Lsyl anr anl)) '(Lsyl anlr (Lsyl anr anl))) '(Lsyl anrl (Lsyl anr anl))) '(Lsyl anl anr)))
							(TT (sApp 'bkS_dcTT (up (sH 4 1)) '(Lsyl anr anl) 'anr)))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(sExps 4
								(list 'Lmpd (sH 4 3) (list 'eord (list 'exp (list 'Lmpd (list 'Lsyl (sH 4 4) 'anl) (list 'eord (list 'exp FF) (sElim '(r8 i8) FT)))) (sElim '(r9 i9) (list 'Lmpd (list 'Lsyl (sH 4 4) 'anl) (list 'eord (list 'exp TF) (sElim '(r8 i8) TT))))))))))))
		# The initial value of every data cell is a word
		(theorem F bkS_dvEx ((L D C class) (m z set) (bound v set))
			#"m = C -> E. v (bytes_at (bk_DV L D) m v /\ z es. v) -> E. v bk_dcell L D C v"
			(mm1-proof
				(let*
					((REL
							'(La1i
								(!! relationAt a8 b8 (exp (bitrd (Lsyl bkSc_k_bk_dcell_2 (Lsyl (bi2i mSetEq) anl)) (Lsyl bkSc_k_bk_dcell_3 (Lsyl (bi2i mSetEq) anr))))))))
					(refine
						(list '!! 'eximd 'v
							(list 'exp
								(list 'mpbid '(Lsyl bkSc_k_bk_dcell_2 anl) (list 'mpbid REL '(Lsyl anl anr)))))))))
		(theorem F bkS_dvNone ((L D C class) (bound v set))
			#"pNat C -> ~ E. v bk_dcell L D C v -> x_at (bk_DV L D) C = mz"
			(list 'exp
				(list '!! 'opsUseNat 'm 'anl
					(list 'mEqTrd '(Lsyl x_atCong (opsSym anrr))
						(list '!! 'iald 'z
							(list 'binthd (list 'mtbird '(La1i (!! x_atEdge v)) '(mtd (Lsyl anr anl) (Lsyl bkS_dvEx anrr))) '(La1i bkS_TnoMz)))))))
		(theorem F bkS_dvW ((L D C class)) #"bk_layout L D -> pNat C -> x_word (x_at (bk_DV L D) C)"
			(mm1-proof
				(let*
					((FDVU
							(list '!! 'iald 'c
								(list 'ibid (list 'exp (sApp 'bkS_dcFun '(Lsyl anl (Lsyl anll anl)) '(Lsyl anlr anl) 'anr '(Lsyl anr anl))) '(exp (mpbird (Lsyl bkSc_k_bk_dcell_3 anr) (Lsyl anr anl)))))))
					(let* ((AT (sApp 'bkS_fdvAt '(La1i (!! put1 e (bi2i mSetEq))) 'anlr FDVU)))
						(refine
							(sExps 2
								(list 'casesd (sElim '(v) (list 'mpbird (list 'Lsyl 'bkS_xwCong AT) (sApp 'bkS_dcW 'anll 'anr))) (list 'exp (list 'mpbird (list 'Lsyl 'bkS_xwCong (sApp 'bkS_dvNone '(Lsyl anr anl) 'anr)) '(La1i bkS_x0W))))))))))
		# An operation node is a supported operation
		(theorem F bkS_fopOk ((L D class) (j M T f a k set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f a k -> bk_opOk L D j M T"
			(mm1-proof
				(let*
					((no
							(lambda (ne n . p)
								(list 'sylc 'absurd (list 'La1i ne) (list 'mEqTrd (list 'opsSym (list 'Lsyl (sH 5 5) n)) (if (mm1-null? p) '(Lsyl anl anr) 'anr))))))
					(with-dummies (aux1 aux2 aux3 aux4)
						(sExps 5
							(list 'Lmpd (sApp 'bk_kind (sH 5 1) (sH 5 2) (sH 5 3) (sH 5 4))
								(list 'eord (list 'eord (list 'syl5 'anl (list 'eord 'idd (sElim '(f2 a2 k2) (no 'sem_neOE 'anl)))) (list 'syl5 'anr (sElim '(x9 b9 d9) (no 'sem_neOB 'anl)))) (list 'syl5 'anr (list 'eord (sElim '(x9 a9) (no 'sem_neOJ 'anl 'r)) (sElim '(x9) (no 'sem_neOX 'anl 'r)))))))))))
		# The cases of `bk_opOk` for the operation `f` with arguments `a` at the node
		(def F local bkS_fk1 ((f a set) (dummy l set)) wff
			#"E. l ((f = ir_fConst1 l /\ a = cz) /\ word_below word_mod1 l)")
		(def F local bkS_fk2 ((f a set) (dummy l set)) wff
			#"E. l ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l)")
		(def F local bkS_fk3 ((L J M T class) (f a set) (dummy x y set)) wff
			#"(f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fLtU64) /\ E. x E. y (a = ir_l2 x y /\ (bk_arg L J M T x (ir_tWord ir_w64) /\ bk_arg L J M T y (ir_tWord ir_w64)))")
		(def F local bkS_fk4 ((L class) (f a set) (dummy b j s v set)) wff
			#"E. v E. s ((f = ir_fAddr v s /\ a = cz) /\ E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b))")
		(def F local bkS_fk5 ((D class) (f a set) (dummy e h r set)) wff
			#"E. h E. e ((f = ir_fTable h e /\ a = cz) /\ E. r (word_below (bk_nt D) r /\ (bk_th D r = h /\ bk_te D r = e)))")
		(def F local bkS_fk6 ((L J M T class) (f a set) (dummy e x y set)) wff
			#"E. e (f = ir_fGet e /\ E. x E. y (a = ir_l2 x y /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ bk_arg L J M T y (ir_tWord ir_w64))))")
		(def F local bkS_fokC ((L D J M T class) (f a set)) wff
			#"bkS_fk1 f a \/ bkS_fk2 f a \/ bkS_fk3 L J M T f a \/ bkS_fk4 L f a \/ bkS_fk5 D f a \/ bkS_fk6 L J M T f a")
		(theorem F bkS_fokT ((L D J M T class) (f a f1 a1 set))
			#"f1 = f -> a1 = a -> bkS_fokC L D J M T f1 a1 -> bkS_fokC L D J M T f a"
			(mm1-proof
				(let* ((F% '(Lsyl Teqeq1 anl)) (A '(Lsyl Teqeq1 anr)))
					(let*
						((c1 (list 'exeqd (list 'aneq1d (list 'aneqd F% A))))
							(c3
								(list 'aneqd (list 'oreqd (list 'oreqd (list 'oreqd F% F%) F%) F%) (list 'exeqd (list 'exeqd (list 'aneq1d A)))))
							(c4 (list 'exeqd (list 'exeqd (list 'aneq1d (list 'aneqd F% A)))))
							(c6 (list 'exeqd (list 'aneqd F% (list 'exeqd (list 'exeqd (list 'aneq1d A)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
							(list 'exp
								(list 'bi1d (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd c1 c1) c3) c4) c4) c6))))))))
		(theorem F bkS_fokE ((L D J M T class) (f a k set))
			#"bk_opOk L D J M T -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs /\ bkS_fokC L D J M T f a"
			(mm1-proof
				(let* ((inj '(Lsyl sem_injO (mEqTrd (opsSym (Lsyl anr anl)) anrl))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(sExps 2
							(list 'Lmpd (sH 2 1)
								(sElim '(f1 a1 k1) (list 'iand '(Lsyl anl anrr) (sApp 'bkS_fokT (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anll inj)) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anlr inj)) '(Lsyl anr anrr))))))))))
		# The table of a declared handle
		(theorem F bkS_ftixP ((D H class) (n y set))
			#"n =s y -> (word_below (bk_nt D) n /\ bk_th D n = H <-> word_below (bk_nt D) y /\ bk_th D y = H)"
			'(aneqd bkS_sbelowCong (Lsyl Teqeq1 (Lsyl bkS_ffstCong (Lsyl bkS_fatCong (bi2i mSetEq))))))
		(theorem F bkS_ftix ((L D H class) (bound r set))
			#"bk_src L D -> word_below (bk_nt D) r -> bk_th D r = H -> bk_tix D H = r"
			(mm1-proof
				(let*
					((src '(Lsyl anll (Lsyl anl anl))) (wbr '(Lsyl anlr (Lsyl anl anl)))
						(thr '(Lsyl anr (Lsyl anl anl))))
					(let*
						((TB
								(list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anrr src))))))))
						(let*
							((FW (list 'Lmpd (list 'mEqTrd '(Lsyl anr anr) (list 'opsSym thr)) (list 'Lmpd wbr (list 'Lsyl 'eal (list 'Lsyl 'anrl (list 'Lmpd '(Lsyl anl anr) (list 'Lsyl 'eal TB)))))))
								(BW (list 'iand (list 'mpbird '(Lsyl bkS_sbelowCong (Lsyl (bi1i mSetEq) anr)) wbr) (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fatCong anr)) thr))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
								(sExps 3 (list 'sylc '(bkS_Tthe bkS_ftixP) '(Lsyl indNatCv (Lsyl anl anlr)) (list '!! 'iald 'y (list 'exp (list 'ibid (list 'exp FW) (list 'exp BW))))))))))))))
