# Transpiled once from R3.2.2/bk/enc.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk enc)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk table) F) R3.2.2/bk/table:)
		(only (R0.2b library logic) foldl))
	(export F bkNat bkSuc bkAdd bkLt bkMp bkMul bkE_hs bkE_hd bkE_rr bkE_byte bkE_bel1 bkE_bel2 bkE_finLe bkE_i0 bkE_i1 bkE_padPf bkE_immTab bkE_sq bkE_ia bkE_az bkE_fe bkE_by bkE_digs bkE_n10 bkE_r)
	(begin
		(define F (unit "R3.2.2/bk/enc"))
		(import-unit F R3.2.2/bk/table:F)
		(define (bkNat n)
			(if (= n 0) 'pZeroNat
				(if (= (modulo n 2) 0) (list 'gd0 (bkNat (quotient n 2))) (list 'gd1 (bkNat (quotient n 2))))))
		(define (bkSuc n)
			(if (= n 0) '(Teqcom Tb10)
				(if (= (modulo n 2) 0) (list 'Tsucb0 (bkNat (quotient n 2)))
					(list 'Teqtr (list 'Tsucb1 (bkNat (quotient n 2))) (list 'Tb0eq (bkSuc (quotient n 2)))))))
		(define (bkAdd m n)
			(if (= n 0) (list 'Tadd0 (bkNat m))
				(if (= m 0) (list 'Tadd01 (bkNat n))
					(let* ((a (quotient m 2)) (b (quotient n 2)) (r (modulo m 2)) (s (modulo n 2)))
						(if (= r 0)
							(if (= s 0)
								(list 'Teqtr (list 'Taddb00 (bkNat a) (bkNat b)) (list 'Tb0eq (bkAdd a b)))
								(list 'Teqtr (list 'Taddb01 (bkNat a) (bkNat b)) (list 'Tb1eq (bkAdd a b))))
							(if (= s 0)
								(list 'Teqtr (list 'Taddb10 (bkNat a) (bkNat b)) (list 'Tb1eq (bkAdd a b)))
								(list 'Teqtr (list 'Taddb11 (bkNat a) (bkNat b)) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (bkAdd a b)) (bkSuc (+ a b)))))))))))
		(define (bkLt m n)
			(list 'gLt (bkNat (- (- n m) 1))
				(list 'Teqtr (list 'Taddeq1 (bkSuc m)) (bkAdd (+ m 1) (- (- n m) 1)))))
		(theorem F bkE_nopNat () #"pNat bk_nopB"
			(bkNat 144))
		(theorem F bkE_nopLt () #"paLT bk_nopB word_mod8"
			(bkLt 144 256))
		(theorem F bkE_padAt ((N class) (i b set))
			#"bytes_at (bk_pad N) i b <-> (word_below N i /\ b = bk_nopB)"
			(fresh '(!! relationAt j c @ exp @ aneqd (Lsyl xBelowIdx anl) (Lsyl bEqSet1 anr))))
		(theorem F bkE_padSeq ((N class)) #"pNat N -> bytes_seq (bk_pad N) N"
			(fresh
				'(iand
					(iand
						(iand (iand Lid (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ !! opsUseNat c (La1i bkE_nopNat) @ !! put b
								(exp @ Lsyl (bi2i bkE_padAt) @ iand (Lsyl anr (Lsyl anl anr)) (sylc Teqtr (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)))))
						(La1i
							(!! ax_gen i @ !! ax_gen b @ Lsyl
								(iand anl @ iand (bytes_catFin (La1i bkE_nopNat) (Lsyl Teqcom anr)) (mpbird (Lsyl word_ltCongL anr) (La1i bkE_nopLt)))
								(bi1i bkE_padAt))))
					(La1i
						(!! ax_gen i @ !! ax_gen b @ !! ax_gen c @ exp @ sylc labelUnique
							(Lsyl anr (Lsyl (bi1i bkE_padAt) anl)) (Lsyl anr (Lsyl (bi1i bkE_padAt) anr)))))))
		(def F local bkE_is ((M I V class) (dummy b i set)) wff
			#"A. i A. b (i = I -> (bytes_at M i b <-> b = V))")
		(def F local bkE_fin ((M class) (dummy b i set)) wff #"A. i A. b (bytes_at M i b -> finiteNat i)")
		(def F local bkE_bel ((M N class) (dummy b i set)) wff
			#"A. i A. b (bytes_at M i b -> word_below N i)")
		(theorem F bkE_isUse ((M I V class) (bound i b set))
			#"bkE_is M I V -> i = I -> (bytes_at M i b <-> b = V)"
			'(Lsyl (!! eal b) (!! eal i)))
		(theorem F bkE_finUse ((M class) (bound i b set)) #"bkE_fin M -> bytes_at M i b -> finiteNat i"
			'(Lsyl (!! eal b) (!! eal i)))
		(theorem F bkE_belUse ((M N class) (bound i b set)) #"bkE_bel M N -> bytes_at M i b -> word_below N i"
			'(Lsyl (!! eal b) (!! eal i)))
		(def F local bkE_one ((M class) (i b set) (dummy c set)) wff #"A. c (bytes_at M i c -> c =s b)")
		(theorem F bkE_rd ((M class) (i b set)) #"bkE_one M i b -> bytes_at M i b -> x_at M i = b"
			(fresh
				'(exp @ !! iald k @ bitr3g (bicom (!! x_atEdge c)) (bicom mMember) @ ibid
					(!! opsElim c @ exp @ sylc ax_9 (Lmpd anrl (Lsyl (!! eal c) anll)) anrr)
					(exp @ !! put c @ exp @ iand (mpbird (Lsyl edgeR anl) (Lsyl anlr anr))
						(sylc ax_9 (Lsyl eqcom anl) anrr)))))
		(theorem F bkE_isAt ((M I V class)) #"pNat I -> pNat V -> bkE_is M I V -> x_at M I = V"
			(fresh
				'(exp @ exp @ !! opsUseNat i anll @ !! opsUseNat b (Lsyl anlr anl) @ mEqTrd
					(Lsyl x_atCong (Lsyl Teqcom (Lsyl anrr anl))) @ mEqTrd
					(sylc bkE_rd
						(!! iald c @ exp @ sylc labelUnique
							(mpbid (anwl @ Lmpd (Lsyl anrr anl) @ Lsyl bkE_isUse @ Lsyl anr anll) anr)
							(anwl anrr)) (mpbird (Lmpd (Lsyl anrr anl) @ Lsyl bkE_isUse @ Lsyl anr anll) anrr))
					anrr)))
		(theorem F bkE_isOne ((L class)) #"bkE_is (bytes_one L) mz L"
			(fresh '(!! ax_gen i @ !! ax_gen b @ syl5bb bytes_oneAt bian1)))
		(theorem F bkE_isPad ((N J class)) #"pNat J -> paLT J N -> bkE_is (bk_pad N) J bk_nopB"
			(fresh
				'(exp @ !! iald i @ !! iald b @ exp @ syl5bb bkE_padAt @ Lsyl bian1 @ iand
					(bytes_catFin anll (Lsyl Teqcom anr)) (mpbird (Lsyl word_ltCongL anr) anlr))))
		(theorem F bkE_isL ((A N B I V class))
			#"bkE_fin B -> pNat I -> paLT I N -> bkE_is A I V -> bkE_is (bytes_cat A N B) I V"
			(fresh
				'(exp @ exp @ exp @ !! iald i @ !! iald b @ exp @ syl5bb (!! bytes_catAt j) @ bitrd
					(Lsyl bior2 @ !! nexd j @ inotda @ word_noUp (anwl an3lr)
						(Lsyl indNatCv @ Lmpd anrl @ anwl @ Lsyl bkE_finUse an4l) (anwl anllr)
						(mEqTrd anrr (anwl anr))) (Lmpd anr (Lsyl bkE_isUse anlr)))))
		(theorem F bkE_isR ((A N B I J V class))
			#"bkE_bel A N -> bkE_fin B -> pNat N -> pNat J -> pAdd N J = I -> bkE_is B J V -> bkE_is (bytes_cat A N B) I V"
			(mm1-proof
				(let*
					((wb '(Lmpd anr (anwl (Lsyl bkE_belUse an6l))))
						(fj '(Lmpd anrl (anwl (Lsyl bkE_finUse an5lr)))))
					(let*
						((jj
								`(Lmpd (mEqTrd anrr (mEqTrd (anwl anr) (Lsyl Teqcom (anwl anllr)))) (Lmpd (anwl an4lr) (Lmpd (anwl an3lr) (Lsyl word_cancel (Lsyl indNatCv ,fj)))))))
						(fresh
							`(exp
								(exp (exp (exp (exp (!! iald i (!! iald b (exp (syl5bb (!! bytes_catAt j) (bitrd (Lsyl bior1 (inotda (word_noUp (Lsyl indNatCv (Lsyl anl ,wb)) (anwl an3lr) (Lsyl anr ,wb) (mEqTrd (anwl anllr) (Lsyl Teqcom (anwl anr)))))) (ibid (!! opsElim j (exp (mpbid (Lmpd ,jj (Lsyl bkE_isUse (anwl anlr))) anrl))) (exp (!! opsUseNat k (anwl an3lr) (!! put j (exp (iand (mpbird (Lmpd (sylc Teqtr (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)) (Lsyl bkE_isUse (Lsyl anlr (Lsyl anll anr)))) (Lsyl anr (Lsyl anl anr))) (mEqTrd (Lsyl Taddeq2 (sylc Teqtr (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))) (mEqTrd (Lsyl anllr (Lsyl anll anr)) (Lsyl Teqcom (Lsyl anr (Lsyl anll anr))))))))))))))))))))))))))
		(theorem F bkE_finOne ((L class)) #"bkE_fin (bytes_one L)"
			(fresh
				'(!! ax_gen i @ !! ax_gen b @ Lsyl (bytes_catFin (La1i pZeroNat) (Lsyl Teqcom anl))
					(bi1i bytes_oneAt))))
		(theorem F bkE_finPad ((N class)) #"bkE_fin (bk_pad N)"
			(fresh '(!! ax_gen i @ !! ax_gen b @ Lsyl anll (bi1i bkE_padAt))))
		(theorem F bkE_belOne ((L class)) #"bkE_bel (bytes_one L) u1"
			(fresh
				`(!! ax_gen i @ !! ax_gen b @ Lsyl
					(iand (bytes_catFin (La1i pZeroNat) (Lsyl Teqcom anl))
						(mpbird (Lsyl word_ltCongL anl) (La1i ,(bkLt 0 1)))) (bi1i bytes_oneAt))))
		(theorem F bkE_finCat ((A N B class)) #"pNat N -> bkE_fin A -> bkE_fin B -> bkE_fin (bytes_cat A N B)"
			(fresh
				'(exp @ exp @ !! iald i @ !! iald b @ syl5 (bi1i (!! bytes_catAt j)) @ eord
					(Lsyl bkE_finUse anlr)
					(!! opsElim j @ exp @ bytes_catFin
						(sylc pAddNat (anwl anll) (Lsyl indNatCv @ Lmpd anrl @ anwl @ Lsyl bkE_finUse anr))
						anrr))))
		(theorem F bkE_belCat ((A N B M K class))
			#"pNat N -> pNat M -> pAdd N M = K -> bkE_bel A N -> bkE_bel B M -> bkE_bel (bytes_cat A N B) K"
			(mm1-proof
				(let*
					((wa '(Lmpd anr (anwl (Lsyl bkE_belUse anlr))))
						(wb '(Lmpd anrl (anwl (Lsyl bkE_belUse anr)))))
					(fresh
						`(exp
							(exp
								(exp (exp (!! iald i (!! iald b (syl5 (bi1i (!! bytes_catAt j)) (eord (exp (iand (Lsyl anl ,wa) (mpbid (Lsyl ordLtCongR (anwl anllr)) (Lmpd (Lsyl anr ,wa) (Lmpd (anwl an3lr) (Lsyl wrW_ltAddR (Lsyl indNatCv (Lsyl anl ,wa)))))))) (!! opsElim j (exp (iand (bytes_catFin (sylc pAddNat (anwl an4l) (Lsyl indNatCv (Lsyl anl ,wb))) anrr) (mpbid (Lsyl word_ltCongL anrr) (mpbid (Lsyl ordLtCongR (anwl anllr)) (Lmpd (Lsyl anr ,wb) (Lmpd (anwl an4l) (Lsyl wrW_ltAddL (Lsyl indNatCv (Lsyl anl ,wb))))))))))))))))))))))
		(define bkMp
			(mm1-fix-variadic
				(lambda (bkMp %args)
					(let* ((f (list-ref %args 0)) (xs (list-tail %args 1)))
						(foldl xs f (lambda (acc x) (list 'ax_mp x acc)))))))
		(define (bkMul m n)
			(if (= n 0) (list 'Tmul0 (bkNat m))
				(if (= m 0) (list 'Tmul01 (bkNat n))
					(if (= n 1) (list 'Teqtr '(Tmuleq2 Tb10) (list 'Tmul12 (bkNat m)))
						(let* ((b (quotient n 2)))
							(let*
								((ev (list 'Teqtr (list 'Tmuladd (bkNat m) (bkNat b) (bkNat b)) (list 'Tb0eq (bkMul m b)))))
								(if (= (modulo n 2) 0) ev (list 'Teqtr (list 'TmulS2 (bkNat m) (bkNat (* 2 b))) (list 'Teqtr (list 'Taddeq1 ev) (bkAdd (* m (* 2 b)) m))))))))))
		(theorem F bkE_hiNat ((G class)) #"pNat (bk_hi G)"
			'(cases (mpbird (Lsyl bNatCong wr_iteT) (La1i pZeroNat))
				(mpbird (Lsyl bNatCong wr_iteF) (La1i tu1))))
		(theorem F bkE_hiBit ((G class)) #"a64_bit (bk_hi G)"
			'(cases (Lsyl orl wr_iteT) (Lsyl orr wr_iteF)))
		(theorem F bkE_loNat ((G class)) #"pNat (bk_lo G)"
			(fresh 'pTheNat))
		(theorem F bkE_rexNat ((R B class)) #"pNat R -> pNat B -> pNat (a64_rex R B)"
			`(exp @ sylc pAddNat (La1i ,(bkNat 72)) (sylc pAddNat (Lsyl (pMulNat tu4) anl) anr)))
		(theorem F bkE_modrmNat ((G E class)) #"pNat G -> pNat E -> pNat (a64_modrm G E)"
			`(exp @ sylc pAddNat (La1i ,(bkNat 192)) (sylc pAddNat (Lsyl (pMulNat tu8) anl) anr)))
		(theorem F bkE_loAt ((G class) (y set) (bound l set))
			#"finiteNat y -> (pEl y (pAb l (pAdd (pMul u8 (bk_hi G)) l = G)) <-> pAdd (pMul u8 (bk_hi G)) y = G)"
			'(syl5bb (bitr bElCv (!! mBeta l @ aneqd bFin (Lsyl Teqeq1 @ Lsyl Taddeq2 (bi2i mSetEq)))) bian1))
		(theorem F bkE_loEq ((G L class)) #"pNat L /\ pAdd (pMul u8 (bk_hi G)) L = G -> bk_lo G = L"
			(fresh
				'(sylc (!! pTheid x) anl @ !! iald y @ exp @ bitrd (Lsyl (!! bkE_loAt l) anr) @ bitrd
					(ibid
						(exp @ Lmpd (mEqTrd anr (Lsyl Teqcom (Lsyl anr anll))) @ Lmpd
							(La1i (pMulNat tu8 bkE_hiNat)) @ Lmpd (Lsyl anl anll) @ Lsyl word_cancel
							(Lsyl bNatCv anlr)) (exp @ mEqTrd (Lsyl Taddeq2 anr) (Lsyl anr anll)))
					(bicomd (Lsyl bSingleAt anr)))))
		(theorem F bkE_hiLoOf ((G L class))
			#"(pNat L /\ paLT L u8) /\ pAdd (pMul u8 (bk_hi G)) L = G -> (a64_bit (bk_hi G) /\ a64_low (bk_lo G)) /\ a64_gpr (bk_hi G) (bk_lo G) = G"
			(let* ((e '(Lsyl bkE_loEq (iand anll anr))))
				`(iand (iand (La1i bkE_hiBit) (mpbird (aneqd (Lsyl bNatCong ,e) (Lsyl word_ltCongL ,e)) anl))
					(mEqTrd (Lsyl Taddeq2 ,e) anr))))
		(theorem F bk_hiLo ((G class))
			#"pNat G -> paLT G u10 -> (a64_bit (bk_hi G) /\ a64_low (bk_lo G)) /\ a64_gpr (bk_hi G) (bk_lo G) = G"
			(fresh
				`(exp @ casesd
					(exp @ Lsyl bkE_hiLoOf @ iand (iand anll anr)
						(mEqTrd (Lsyl Taddeq1 (Tmuleq2d (Lsyl wr_iteT anr)))
							(mEqTrd (La1i (Taddeq1 (Tmul0 tu8))) (Dadd01 anll))))
					(exp @ Lmpd (sylc word_compare anll (La1i tu8)) @ eord
						(!! opsElim k @ exp @ Lsyl bkE_hiLoOf @ iand
							(iand (Lsyl indNatCv anrl)
								(bytes_catUnshift (La1i tu8) (Lsyl indNatCv anrl) (La1i tu8) anrr (mpbid (La1i (ordLtCongR (Teqcom ,(bkAdd 8 8)))) (anwl anlr))))
							(mEqTrd (Lsyl Taddeq1 (Tmuleq2d (Lsyl wr_iteF (anwl anr))))
								(mEqTrd (La1i (Taddeq1 ,(bkMul 8 1))) anrr)))
						(exp @ sylc absurd (anwl anr) anr)))))
		(theorem F bkE_digGap
			((T wff) (B H R S K M class) (m #"T -> pNat M") (b #"T -> pNat B") (h #"T -> pNat H")
				(r #"T -> pNat R") (s #"T -> pNat S") (gapB #"T -> pAdd (ms B) R = M")
				(gapH #"T -> pAdd (ms H) S = K"))
			#"T -> paLT (pAdd B (pMul M H)) (pMul M K)"
			'(word_ltI (sylc pAddNat r (sylc pMulNat m s)) @ mEqTrd
				(Lsyl Taddeq1 (opsSym (DaddS1 b (sylc pMulNat m h)))) @ mEqTrd
				(Dadd4 (Lsyl pSuccNat b) (sylc pMulNat m h) r (sylc pMulNat m s)) @ mEqTrd
				(Taddeqd gapB (opsSym (Dmuladd m h s))) @ mEqTrd
				(Daddcom m (sylc pMulNat m (sylc pAddNat h s))) @ mEqTrd
				(opsSym (DmulS2 m (sylc pAddNat h s))) @ Lsyl Tmuleq2 (mEqTrd (opsSym (DaddS1 h s)) gapH)))
		(theorem F bkE_dig ((M B H K class))
			#"pNat M -> pNat B -> paLT B M -> pNat H -> paLT H K -> paLT (pAdd (pMul M H) B) (pMul M K)"
			(fresh
				'(exp @ exp @ exp @ exp @ !! opsUse r anllr @ !! opsUse s (anwl anr) @ mpbid
					(Lsyl word_ltCongL
						(Daddcom (anwl (anwl an3lr)) (sylc pMulNat (anwl (anwl an4l)) (anwl (anwl anlr))))) @
					bkE_digGap (anwl (anwl an4l)) (anwl (anwl an3lr)) (anwl (anwl anlr))
					(anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl) (anwl anrr) anrr)))
		(theorem F bkE_bitNat ((H class)) #"a64_bit H -> pNat H"
			'(eori (mpbird (Lsyl bNatCong Lid) (La1i pZeroNat)) (mpbird (Lsyl bNatCong Lid) (La1i tu1))))
		(theorem F bkE_bitLt ((H class)) #"a64_bit H -> paLT H u2"
			`(eori (mpbird (Lsyl word_ltCongL Lid) (La1i ,(bkLt 0 2)))
				(mpbird (Lsyl word_ltCongL Lid) (La1i ,(bkLt 1 2)))))
		(theorem F bkE_rexByte ((R B class))
			#"a64_bit R -> a64_bit B -> pNat (a64_rex R B) /\ paLT (a64_rex R B) word_mod8"
			(let*
				((lt
						`(Lmpd (Lsyl bkE_bitLt anl)
							(Lmpd (Lsyl bkE_bitNat anl)
								(Lmpd (Lmpd (La1i ,(bkLt 2 4)) (sylc ordTrans (Lsyl bkE_bitNat anr) (Lsyl bkE_bitLt anr))) (Lmpd (Lsyl bkE_bitNat anr) (La1i (ax_mp tu4 bkE_dig))))))))
				`(exp
					(iand (sylc bkE_rexNat (Lsyl bkE_bitNat anl) (Lsyl bkE_bitNat anr))
						(Lmpd (La1i ,(bkLt 80 256))
							(sylc ordTrans (sylc bkE_rexNat (Lsyl bkE_bitNat anl) (Lsyl bkE_bitNat anr))
								(mpbid (La1i (ordLtCongR ,(bkAdd 72 8))) (Lmpd (mpbid (La1i (ordLtCongR ,(bkMul 4 2))) ,lt) (Lmpd (La1i ,(bkNat 72)) (Lsyl wrW_ltAddL (sylc pAddNat (sylc pMulNat (La1i tu4) (Lsyl bkE_bitNat anl)) (Lsyl bkE_bitNat anr))))))))))))
		(theorem F bkE_modrmByte ((G E class))
			#"a64_low G -> a64_low E -> pNat (a64_modrm G E) /\ paLT (a64_modrm G E) word_mod8"
			`(exp @ iand (sylc bkE_modrmNat (Lsyl anl anl) (Lsyl anl anr)) @ mpbid
				(La1i (ordLtCongR ,(bkAdd 192 64))) @ Lmpd
				(mpbid (La1i (ordLtCongR ,(bkMul 8 8))) @ Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anl anl) @ Lmpd
					(Lsyl anr anr) @ Lmpd (Lsyl anl anr) (La1i (ax_mp tu8 bkE_dig))) @ Lmpd
				(La1i ,(bkNat 192)) @ Lsyl wrW_ltAddL
				(sylc pAddNat (sylc pMulNat (La1i tu8) (Lsyl anl anl)) (Lsyl anl anr))))
		(theorem F bkE_opByte ((L class))
			#"a64_low L -> pNat (pAdd x_movRax L) /\ paLT (pAdd x_movRax L) word_mod8"
			`(iand (sylc pAddNat (La1i ,(bkNat 184)) anl) @ Lmpd (La1i ,(bkLt 192 256)) @ sylc ordTrans
				(sylc pAddNat (La1i ,(bkNat 184)) anl) @ mpbid (La1i (ordLtCongR ,(bkAdd 184 8))) @ Lmpd anr @
				Lmpd (La1i ,(bkNat 184)) @ Lsyl wrW_ltAddL anl))
		(theorem F bkE_e3Seq
			((G wff) (B C D class) (b #"G -> pNat B /\ paLT B word_mod8")
				(c #"G -> pNat C /\ paLT C word_mod8") (d #"G -> pNat D /\ paLT D word_mod8"))
			#"G -> bytes_seq (bk_e3 B C D) bk_ten"
			`(mpbid (La1i (xSqCong ,(bkAdd 3 7))) @ sylc bytes_catSeq
				(mpbid (La1i (xSqCong ,(bkAdd 2 1))) @ sylc bytes_catSeq
					(mpbid (La1i (xSqCong ,(bkAdd 1 1))) @ sylc bytes_catSeq (Lsyl wrLe_one b)
						(Lsyl wrLe_one c)) (Lsyl wrLe_one d)) (La1i (ax_mp ,(bkNat 7) bkE_padSeq))))
		(theorem F bkE_e2SeqG
			((G wff) (B C class) (b #"G -> pNat B /\ paLT B word_mod8") (c #"G -> pNat C /\ paLT C word_mod8"))
			#"G -> bytes_seq (bk_e2 B C) bk_ten"
			`(mpbid (La1i (xSqCong ,(bkAdd 2 8))) @ sylc bytes_catSeq
				(mpbid (La1i (xSqCong ,(bkAdd 1 1))) @ sylc bytes_catSeq (Lsyl wrLe_one b) (Lsyl wrLe_one c))
				(La1i (ax_mp tu8 bkE_padSeq))))
		(define bkE_hs '(sylc bk_hiLo an3l anllr))
		(define bkE_hd '(sylc bk_hiLo anlr anr))
		(define (bkE_rr op)
			`(exp
				(exp
					(exp
						(bkE_e3Seq (sylc bkE_rexByte (Lsyl anll ,bkE_hs) (Lsyl anll ,bkE_hd)) (La1i ,op)
							(sylc bkE_modrmByte (Lsyl anlr ,bkE_hs) (Lsyl anlr ,bkE_hd)))))))
		(define (bkE_byte n) (list 'iani (bkNat n) (bkLt n 256)))
		(theorem F bk_eMovRSeq ((S D class))
			#"pNat S -> paLT S u10 -> pNat D -> paLT D u10 -> bytes_seq (bk_eMovR S D) bk_ten"
			(bkE_rr (bkE_byte 137)))
		(theorem F bk_eAddSeq ((S D class))
			#"pNat S -> paLT S u10 -> pNat D -> paLT D u10 -> bytes_seq (bk_eAdd S D) bk_ten"
			(bkE_rr (bkE_byte 1)))
		(theorem F bk_eSubSeq ((S D class))
			#"pNat S -> paLT S u10 -> pNat D -> paLT D u10 -> bytes_seq (bk_eSub S D) bk_ten"
			(bkE_rr (bkE_byte 41)))
		(theorem F bk_eMovISeq ((G X class))
			#"pNat G -> paLT G u10 -> pNat X -> paLT X word_mod64 -> bytes_seq (bk_eMovI G X) bk_ten"
			(let* ((h '(sylc bk_hiLo an3l anllr)))
				`(exp
					(exp
						(exp
							(mpbid (La1i (xSqCong ,(bkAdd 2 8)))
								(sylc bytes_catSeq (mpbid (La1i (xSqCong ,(bkAdd 1 1))) (sylc bytes_catSeq (Lsyl wrLe_one (Lmpd (Lsyl anll ,h) (La1i (ax_mp (orl mEqId) bkE_rexByte)))) (Lsyl wrLe_one (Lsyl bkE_opByte (Lsyl anlr ,h))))) (sylc wr_le64Seq anlr anr))))))))
		(theorem F bk_e2Seq ((B C class))
			#"pNat B -> paLT B word_mod8 -> pNat C -> paLT C word_mod8 -> bytes_seq (bk_e2 B C) bk_ten"
			'(exp @ exp @ exp @ bkE_e2SeqG (iand an3l anllr) (iand anlr anr)))
		(theorem F bk_eNopSeq () #"bytes_seq bk_eNop bk_ten"
			`(ax_mp ,(bkNat 10) bkE_padSeq))
		(theorem F bk_eJrcxzSeq ((B class)) #"pNat B -> paLT B word_mod8 -> bytes_seq (bk_eJrcxz B) bk_ten"
			`(exp @ bkE_e2SeqG (La1i ,(bkE_byte 227)) (iand anl anr)))
		(theorem F bk_eJmpSeq () #"bytes_seq bk_eJmp bk_ten"
			`(ax_mp tru @ bkE_e2SeqG (La1i ,(bkE_byte 255)) (La1i ,(bkE_byte 225))))
		(theorem F bk_eSysSeq () #"bytes_seq bk_eSys bk_ten"
			'(ax_mp tru @ bkE_e2SeqG (La1i wrCode_byteEsc) (La1i wrCode_byteSys)))
		(define bkE_bel1 (bkMp 'bkE_belCat 'tu1 'tu1 (bkAdd 1 1) 'bkE_belOne 'bkE_belOne))
		(define bkE_bel2 (bkMp 'bkE_belCat 'tu2 'tu1 (bkAdd 2 1) bkE_bel1 'bkE_belOne))
		(define bkE_finLe
			(let* ((f1 (bkMp 'bkE_finCat 'tu1 'bkE_finOne 'bkE_finOne)))
				(let* ((f2 (bkMp 'bkE_finCat 'tu2 f1 f1))) (bkMp 'bkE_finCat 'tu4 f2 f2))))
		(define (bkE_i0 fr)
			(bkMp 'bkE_isL fr 'pZeroNat (bkLt 0 2) (bkMp 'bkE_isL 'bkE_finOne 'pZeroNat (bkLt 0 1) 'bkE_isOne)))
		(define (bkE_i1 fr)
			(bkMp 'bkE_isL fr 'tu1 (bkLt 1 2)
				(bkMp 'bkE_isR 'bkE_belOne 'bkE_finOne 'tu1 'pZeroNat (bkAdd 1 0) 'bkE_isOne)))
		(define (bkE_padPf s k bel)
			(mm1-lazy
				(let*
					((eq `(mEqTrd (La1i (Taddeq1 (Teqcom ,(bkSuc (- s 1))))) anrr)) (nd '(Lsyl indNatCv anrl)))
					(let*
						((ltd
								`(bytes_catUnshift (La1i ,(bkNat s)) ,nd (La1i ,(bkNat k)) ,eq (mpbid (La1i (ordLtCongR (Teqcom ,(bkAdd s k)))) (anwl anr)))))
						(let*
							((is `(Lmpd (sylc bkE_isPad ,nd ,ltd) (Lmpd ,eq (Lmpd ,nd (La1i ,(bkMp 'bkE_isR bel 'bkE_finPad (bkNat s))))))))
							(fresh
								`(exp (exp (!! opsUse d anlr (Lmpd ,is (Lmpd (La1i bkE_nopNat) (Lsyl bkE_isAt (anwl anll)))))))))))))
		(theorem F bkE_e3At ((B C D class) (hb #"pNat B") (hc #"pNat C") (hd #"pNat D"))
			#"x_at (bk_e3 B C D) mz = B /\ (x_at (bk_e3 B C D) u1 = C /\ x_at (bk_e3 B C D) u2 = D)"
			(let*
				((i0 (bkMp 'bkE_isL 'bkE_finPad 'pZeroNat (bkLt 0 3) (bkE_i0 'bkE_finOne)))
					(i1 (bkMp 'bkE_isL 'bkE_finPad 'tu1 (bkLt 1 3) (bkE_i1 'bkE_finOne)))
					(i2
						(bkMp 'bkE_isL 'bkE_finPad 'tu2 (bkLt 2 3)
							(bkMp 'bkE_isR bkE_bel1 'bkE_finOne 'tu2 'pZeroNat (bkAdd 2 0) 'bkE_isOne))))
				(list 'iani (bkMp 'bkE_isAt 'pZeroNat 'hb i0)
					(list 'iani (bkMp 'bkE_isAt 'tu1 'hc i1) (bkMp 'bkE_isAt 'tu2 'hd i2)))))
		(theorem F bkE_e2At ((B C class) (hb #"pNat B") (hc #"pNat C"))
			#"x_at (bk_e2 B C) mz = B /\ x_at (bk_e2 B C) u1 = C"
			(list 'iani (bkMp 'bkE_isAt 'pZeroNat 'hb (bkE_i0 'bkE_finPad))
				(bkMp 'bkE_isAt 'tu1 'hc (bkE_i1 'bkE_finPad))))
		(theorem F bk_e3Pad ((B C D J class))
			#"pNat J -> paLT (Tb0 u1) J -> paLT J bk_ten -> x_at (bk_e3 B C D) J = bk_nopB"
			(mm1-proof (bkE_padPf 3 7 bkE_bel2)))
		(theorem F bk_e2Pad ((B C J class))
			#"pNat J -> paLT u1 J -> paLT J bk_ten -> x_at (bk_e2 B C) J = bk_nopB"
			(mm1-proof (bkE_padPf 2 8 bkE_bel1)))
		(theorem F bk_eNopAt ((J class)) #"pNat J -> paLT J bk_ten -> x_at bk_eNop J = bk_nopB"
			'(exp @ Lmpd (sylc bkE_isPad anl anr) (Lmpd (La1i bkE_nopNat) (Lsyl bkE_isAt anl))))
		(theorem F bk_eMovIAt ((G X class))
			#"x_at (bk_eMovI G X) mz = a64_rex mz (bk_hi G) /\ x_at (bk_eMovI G X) u1 = pAdd x_movRax (bk_lo G)"
			(list 'iani
				(bkMp 'bkE_isAt 'pZeroNat '(ax_mp bkE_hiNat (ax_mp pZeroNat bkE_rexNat)) (bkE_i0 bkE_finLe))
				(bkMp 'bkE_isAt 'tu1 (list 'pAddNat (bkNat 184) 'bkE_loNat) (bkE_i1 bkE_finLe))))
		(theorem F bk_eMovRAt ((S D class))
			#"x_at (bk_eMovR S D) mz = a64_rex (bk_hi S) (bk_hi D) /\ (x_at (bk_eMovR S D) u1 = Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2))))) /\ x_at (bk_eMovR S D) u2 = a64_modrm (bk_lo S) (bk_lo D))"
			(list 'bkE_e3At '(ax_mp bkE_hiNat (ax_mp bkE_hiNat bkE_rexNat)) (bkNat 137)
				'(ax_mp bkE_loNat (ax_mp bkE_loNat bkE_modrmNat))))
		(theorem F bk_eAddAt ((S D class))
			#"x_at (bk_eAdd S D) mz = a64_rex (bk_hi S) (bk_hi D) /\ (x_at (bk_eAdd S D) u1 = u1 /\ x_at (bk_eAdd S D) u2 = a64_modrm (bk_lo S) (bk_lo D))"
			'(bkE_e3At (ax_mp bkE_hiNat (ax_mp bkE_hiNat bkE_rexNat)) tu1
				(ax_mp bkE_loNat (ax_mp bkE_loNat bkE_modrmNat))))
		(theorem F bk_eSubAt ((S D class))
			#"x_at (bk_eSub S D) mz = a64_rex (bk_hi S) (bk_hi D) /\ (x_at (bk_eSub S D) u1 = Tb1 (Tb0 (Tb0 (Tb1 u2))) /\ x_at (bk_eSub S D) u2 = a64_modrm (bk_lo S) (bk_lo D))"
			(list 'bkE_e3At '(ax_mp bkE_hiNat (ax_mp bkE_hiNat bkE_rexNat)) (bkNat 41)
				'(ax_mp bkE_loNat (ax_mp bkE_loNat bkE_modrmNat))))
		(theorem F bkE_baseNat () #"pNat bk_base"
			'(ax_mp tu1 wr_ripNat))
		(theorem F bk_addrNat ((K class)) #"pNat K -> pNat (bk_addr K)"
			`(Lsyl (pAddNat bkE_baseNat) (pMulNat ,(bkNat 10))))
		(theorem F bk_addrSucc ((K class)) #"pNat K -> bk_addr (ms K) = pAdd (bk_addr K) bk_ten"
			`(mEqTrd (Taddeq2d (DmulS2 (La1i ,(bkNat 10)) Lid))
				(opsSym (Daddass (La1i bkE_baseNat) (Lsyl (pMulNat ,(bkNat 10)) Lid) (La1i ,(bkNat 10))))))
		(theorem F bkE_codeBit ((L class) (i b set) (bound k j set))
			#"bytes_at (bk_code L) i b <-> E. k E. j ((word_below (bk_total L) k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at (bk_E L) k) j b))"
			(fresh
				'(!! relationAt x y @ exp @ !! exeqd k @ !! exeqd j @ aneq2d @ aneqd
					(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeR anr))))
		(theorem F bkE_codeAt ((L class) (bound k j set) (i b set))
			#"word_below (bk_total L) k -> word_below bk_ten j -> pAdd (pMul bk_ten k) j = i -> bytes_at (x_at (bk_E L) k) j b -> bytes_at (bk_code L) i b"
			'(exp @ exp @ exp @ Lsyl (bi2i (!! bkE_codeBit k j)) @ Lsyl (!! iex k) @ Lsyl (!! iex j) @ iand
				(iand an3l anllr) (iand anlr anr)))
		(theorem F bkE_imgByte ((L class) (bound k j b set) (I class))
			#"bk_ok L -> word_below (bk_total L) k -> word_below bk_ten j -> bytes_at (x_at (bk_E L) k) j b -> pAdd (pMul bk_ten k) j = I -> x_rx (bk_image L) (pAdd bk_base I) /\ x_byte (bk_image L) (pAdd bk_base I) = b"
			(mm1-proof
				(let*
					((ni
							`(mpbid (Lsyl bNatCong anr)
								(sylc pAddNat (Lsyl (pMulNat ,(bkNat 10)) (word_belowNat an3lr)) (word_belowNat anllr))))
						(ok '(Lsyl anr (anwl an4l))))
					(let*
						((ba
								'(Lmpd (anwl anlr) (Lmpd (mEqTrd (anwl anr) (Lsyl Teqcom anrr)) (Lmpd (anwl anllr) (Lsyl bkE_codeAt (anwl an3lr))))))
							(sq `(Lsyl anrl ,ok)))
						(let*
							((data `(Lmpd (mpbid (Lsyl word_ltCongL anrr) (Lsyl anr (Lsyl anl (sylc bytes_bound ,sq ,ba)))) (Lmpd (anwl ,ni) (Lsyl wr_data ,ok)))))
							(fresh
								`(exp (exp (exp (exp (!! opsUseNat i ,ni (iand (Lsyl anl ,data) (mEqTrd (Lsyl anr ,data) (mEqTrd (Lsyl x_atCong (Lsyl Teqcom anrr)) (sylc x_atRead ,sq ,ba)))))))))))))))
		(theorem F bkE_imgSet ((L K J class) (bound k j b set))
			#"bk_ok L -> (finiteNat k /\ k = K) -> (finiteNat j /\ j = J) -> word_below (bk_total L) k -> word_below bk_ten j -> bytes_seq (x_at (bk_E L) K) bk_ten -> bytes_at (x_at (bk_E L) K) j b -> a64_at (bk_image L) (pAdd (bk_addr K) J) mz (x_at (x_at (bk_E L) K) J)"
			(let* ((kK '(Lsyl anr an5lr)) (jJ '(Lsyl anr an4lr)))
				(let*
					((nK `(mpbid (Lsyl bNatCong ,kK) (Lsyl indNatCv (Lsyl anl an5lr))))
						(nJ `(mpbid (Lsyl bNatCong ,jJ) (Lsyl indNatCv (Lsyl anl an4lr))))
						(bak `(mpbid (Lsyl wrW_atCongM (Lsyl x_atCong (Lsyl Teqcom ,kK))) anr))
						(bb '(Lsyl anr (sylc bytes_bound anlr anr))))
					(let*
						((img
								`(Lmpd (Taddeqd (Tmuleq2d ,kK) ,jJ) (Lmpd ,bak (Lmpd anllr (Lmpd an3lr (Lsyl bkE_imgByte an6l))))))
							(pe
								`(mEqTrd (Dadd02 (sylc pAddNat (Lsyl bk_addrNat ,nK) ,nJ)) (Daddass (La1i bkE_baseNat) (Lsyl (pMulNat ,(bkNat 10)) ,nK) ,nJ))))
						(let* ((eb `(mEqTrd (Lsyl wrW_byteCong ,pe) (Lsyl anr ,img))))
							`(exp
								(exp (exp (exp (exp (exp (iand (iand (iand (mpbird (Lsyl wrW_rxCong ,pe) (Lsyl anl ,img)) (mpbird (Lsyl bNatCong ,eb) (Lsyl indNatCv (Lsyl anl ,bb)))) (mpbird (Lsyl word_ltCongL ,eb) (Lsyl anr ,bb))) (mEqTrd ,eb (opsSym (mEqTrd (Lsyl x_atCong (Lsyl Teqcom ,jJ)) (sylc x_atRead anlr anr))))))))))))))))
		(theorem F bk_imageAt ((L K J class))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> bytes_seq (x_at (bk_E L) K) bk_ten -> pNat J -> paLT J bk_ten -> a64_at (bk_image L) (pAdd (bk_addr K) J) mz (x_at (x_at (bk_E L) K) J)"
			(mm1-proof
				(let*
					((wk
							'(iand (Lsyl anl anlr)
								(mpbid (Lsyl word_ltCongL (Lsyl Teqcom (Lsyl anr anlr))) (anwll an3lr))))
						(wj
							'(iand (Lsyl anl anr)
								(mpbid (Lsyl word_ltCongL (Lsyl Teqcom (Lsyl anr anr))) (anwll anr)))))
					(fresh
						`(exp
							(exp
								(exp (exp (exp (!! opsUseNat k an4lr (!! opsUseNat j (anwl anlr) (!! opsUse b (sylc bytes_total (anwll anllr) ,wj) (Lmpd anr (Lmpd (anwl (anwll anllr)) (Lmpd (anwl ,wj) (Lmpd (anwl ,wk) (Lmpd (anwl anr) (Lmpd (anwl anlr) (Lsyl bkE_imgSet (anwl (anwll an5l)))))))))))))))))))))
		(theorem F bkE_T0At ((i b set)) #"bytes_at bk_T0 i b <-> i = mz /\ b = x_movRax"
			(fresh '(!! relationAt x y @ exp @ aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))))
		(theorem F bkE_Z0At ((i b set)) #"bytes_at bk_Z0 i b <-> i = mz /\ b = mz"
			(fresh '(!! relationAt x y @ exp @ aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))))
		(theorem F bkE_T0 () #"x_at bk_T0 mz = x_movRax"
			(fresh `(bkE_isAt pZeroNat ,(bkNat 184) (!! ax_gen i @ !! ax_gen b @ syl5bb bkE_T0At bian1))))
		(theorem F bkE_Z0 () #"x_at bk_Z0 mz = mz"
			(fresh '(bkE_isAt pZeroNat pZeroNat (!! ax_gen i @ !! ax_gen b @ syl5bb bkE_Z0At bian1))))
		(theorem F bkE_notSys () #"~ wr_sys bk_T0 mz"
			`(mt (Lsyl (mpbid (Lsyl ordLtCongR Lid) (La1i ,(bkLt 5 184))) (Teqtr (Teqcom bkE_T0)))
				(ordIrrefl ,(bkNat 5))))
		(theorem F bkE_entryNat () #"pNat x_entry"
			'(mpbi (bNatCong (! wr_entryRip bk_T0)) (wr_ripNat pZeroNat)))
		(theorem F bk_entryNext () #"pAdd x_entry x_lenMov = bk_addr mz"
			`(Teqtr (pAddEq (Teqcom wr_entryRip) (Teqcom (wr_insLenMov bkE_notSys))) @ Teqtr
				(Teqcom (wr_ripNext pZeroNat)) @ Teqtr (Taddeq2 (Taddeq2 (wrW_offCong (Teqcom Tb10)))) @ Teqtr
				(Teqcom (Tadd0 bkE_baseNat)) (Taddeq2 (Teqcom (Tmul0 ,(bkNat 10))))))
		(theorem F bkE_fiCong ((M A B class)) #"A = B -> (x_fetchImm M A <-> x_fetchImm M B)"
			(let* ((f '(Lsyl wrW_fetchCong Taddeq1)))
				`(aneqd (aneqd (aneqd (aneqd ,f ,f) ,f) ,f) (aneqd (aneqd (aneqd ,f ,f) ,f) ,f))))
		(theorem F bkE_immCong ((M A B class)) #"A = B -> x_imm M A = x_imm M B"
			(let* ((c '(Lsyl wrW_byteCong Taddeq1)))
				`(x_digitEq ,c
					(x_digitEq ,c
						(x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c ,c)))))))))
		(theorem F bkE_wimm () #"wr_imm bk_T0 bk_Z0 bk_Z0 u1 mz = mz"
			'(Teqtr (pAddEq bkE_Z0 (Teqtr (Tmuleq1 bkE_Z0) (Tmul01 (! wr_ripNat bk_T0 u1 tu1))))
				(Tadd0 pZeroNat)))
		(theorem F bk_imageEntry ((L class))
			#"bk_ok L -> (a64_at (bk_image L) x_entry mz (a64_rex mz mz) /\ a64_at (bk_image L) x_entry u1 (pAdd x_movRax mz)) /\ (x_fetchImm (bk_image L) x_entry /\ x_imm (bk_image L) x_entry = mz)"
			(let* ((mp '(Lsyl anl anr)) (fl '(Lsyl anr anr)) (ep '(Teqcom (! wr_entryRip bk_T0))))
				(let*
					((f2 `(Lsyl anl (Lsyl anll ,mp))) (fi `(Lsyl anr (Lsyl anll ,mp))) (bt `(Lsyl anrl ,mp))
						(ic `(Lsyl anrr ,mp)) (vw `(Lsyl anlr ,fl))
						(ep0 `(La1i (Teqtr (Tadd0 bkE_entryNat) ,ep))) (e1 `(La1i (Taddeq1 ,ep)))
						(rex
							`(Teqtr (Taddeq2 (Teqtr (Taddeq1 (Tmul0 tu4)) (Tadd0 pZeroNat)))
								(Tadd0 ,(bkNat 72)))))
					`(Lmpd (Lmpd (La1i ,(bkLt 0 1)) (Lmpd (La1i pZeroNat) (Lsyl wr_decode anr)))
						(eord
							(exp
								(iand (iand (iand (mpbird (Lsyl wrW_fetchCong ,ep0) (Lsyl anl ,f2)) (mEqTrd (Lsyl wrW_byteCong ,ep0) (mEqTrd ,bt (La1i (Teqcom ,rex))))) (iand (mpbird (Lsyl wrW_fetchCong ,e1) (Lsyl anr ,f2)) (mEqTrd (Lsyl wrW_byteCong ,e1) (mEqTrd (Lsyl Teqcom ,ic) (La1i (Teqtr bkE_T0 (Teqcom (Tadd0 ,(bkNat 184))))))))) (iand (mpbird (La1i (bkE_fiCong ,ep)) ,fi) (mEqTrd (La1i (bkE_immCong ,ep)) (mEqTrd (Lsyl Teqcom ,vw) (La1i bkE_wimm))))))
							(exp (Lsyl (absurd bkE_notSys) (Lsyl anll (Lsyl anr anr)))))))))
		(define bkE_immTab
			(list
				(list 'tu2 'wrW_m2 'anl 'anll
					'(lit_right pZeroNat (Tadd0 tu2) (lit_left (lit_left (lit_left lit_hitOne)))))
				(list '(gd1 tu1) 'wrW_m3 'anl 'anlr
					'(lit_right tu1 wrW_a21 (lit_left (lit_left (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))))
				(list 'tu4 'wrW_m4 'anl 'anrl
					'(lit_right tu2 wrW_a22 (lit_left (lit_right pZeroNat (Tadd0 tu2) (lit_left lit_hitOne)))))
				(list '(gd1 tu2) 'wrW_m5 'anl 'anrr
					'(lit_right (gd1 tu1) wrW_a23
						(lit_left (lit_right tu1 wrW_a21 (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))))
				(list '(gd0 (gd1 tu1)) 'wrW_m6 'anr 'anll
					'(lit_right tu4 wrW_a24 (lit_right pZeroNat (Tadd0 tu4) (lit_left (lit_left lit_hitOne)))))
				(list '(gd1 (gd1 tu1)) 'wrW_m7 'anr 'anlr
					'(lit_right (gd1 tu2) wrW_a25
						(lit_right tu1 wrW_a41 (lit_left (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))))
				(list 'tu8 'wrW_m8 'anr 'anrl
					'(lit_right (gd0 (gd1 tu1)) wrW_a26
						(lit_right tu2 wrW_a42 (lit_right pZeroNat (Tadd0 tu2) (lit_left lit_hitOne)))))
				(list '(gd1 tu4) 'wrW_m9 'anr 'anrr
					'(lit_right (gd1 (gd1 tu1)) wrW_a27
						(lit_right (gd1 tu1) wrW_a43
							(lit_right tu1 wrW_a21 (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))))))
		(define bkE_sq
			'(mpbird (Lsyl wrW_seqCongM an4lr) (Lmpd anr (Lmpd anlr (Lmpd anllr (Lsyl bk_eMovISeq an3lr))))))
		(define (bkE_ia r)
			(let ((%m0 r))
				(cond
					((and (pair? %m0) (pair? (cdr %m0)) (pair? (cdr (cdr %m0))) (pair? (cdr (cdr (cdr %m0))))
							(pair? (cdr (cdr (cdr (cdr %m0))))) (null? (cdr (cdr (cdr (cdr (cdr %m0)))))))
						(let*
							((n (car %m0)) (l (car (cdr %m0))) (h (car (cdr (cdr %m0))))
								(q (car (cdr (cdr (cdr %m0))))) (p (car (cdr (cdr (cdr (cdr %m0)))))))
							`(Lmpd (La1i ,l)
								(Lmpd (La1i ,n) (Lmpd ,bkE_sq (Lmpd an5lr (Lmpd an6lr (Lsyl bk_imageAt (anw6l anl)))))))))
					(else (error "match: no arm matches" %m0)))))
		(define (bkE_az r)
			(let ((%m1 r))
				(cond
					((and (pair? %m1) (pair? (cdr %m1)) (pair? (cdr (cdr %m1))) (pair? (cdr (cdr (cdr %m1))))
							(pair? (cdr (cdr (cdr (cdr %m1))))) (null? (cdr (cdr (cdr (cdr (cdr %m1)))))))
						(let*
							((n (car %m1)) (l (car (cdr %m1))) (h (car (cdr (cdr %m1))))
								(q (car (cdr (cdr (cdr %m1))))) (p (car (cdr (cdr (cdr (cdr %m1)))))))
							`(Dadd02 (sylc pAddNat (Lsyl bk_addrNat an6lr) (La1i ,n)))))
					(else (error "match: no arm matches" %m1)))))
		(define (bkE_fe r) `(mpbid (Lsyl wrW_fetchCong ,(bkE_az r)) (Lsyl anl ,(bkE_ia r))))
		(define (bkE_by r)
			(let ((%m2 r))
				(cond
					((and (pair? %m2) (pair? (cdr %m2)) (pair? (cdr (cdr %m2))) (pair? (cdr (cdr (cdr %m2))))
							(pair? (cdr (cdr (cdr (cdr %m2))))) (null? (cdr (cdr (cdr (cdr (cdr %m2)))))))
						(let*
							((n (car %m2)) (l (car (cdr %m2))) (h (car (cdr (cdr %m2))))
								(q (car (cdr (cdr (cdr %m2))))) (p (car (cdr (cdr (cdr (cdr %m2)))))))
							`(mEqTrd (Lsyl wrW_byteCong (Lsyl Teqcom ,(bkE_az r)))
								(mEqTrd (Lsyl anr ,(bkE_ia r)) (wrW_read an4lr ,bkE_sq ,n (Lsyl anl (Lsyl ,q (Lsyl ,h (sylc wr_le64Bytes anlr anr)))) ,p)))))
					(else (error "match: no arm matches" %m2)))))
		(define (bkE_digs l)
			(if (null? (cdr l)) (bkE_by (car l)) (list 'x_digitEq (bkE_by (car l)) (bkE_digs (cdr l)))))
		(theorem F bk_imageImm ((L K G X class))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> x_at (bk_E L) K = bk_eMovI G X -> pNat G -> paLT G u10 -> pNat X -> paLT X word_mod64 -> x_fetchImm (bk_image L) (bk_addr K) /\ x_imm (bk_image L) (bk_addr K) = X"
			(let* ((f (map bkE_fe bkE_immTab)))
				(let ((%m3 f))
					(cond
						((and (pair? %m3) (pair? (cdr %m3)) (pair? (cdr (cdr %m3)))
								(pair? (cdr (cdr (cdr %m3)))) (pair? (cdr (cdr (cdr (cdr %m3)))))
								(pair? (cdr (cdr (cdr (cdr (cdr %m3))))))
								(pair? (cdr (cdr (cdr (cdr (cdr (cdr %m3)))))))
								(pair? (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m3))))))))
								(null? (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m3))))))))))
							(let*
								((f2 (car %m3)) (f3 (car (cdr %m3))) (f4 (car (cdr (cdr %m3)))) (f5 (car (cdr (cdr (cdr %m3))))) (f6 (car (cdr (cdr (cdr (cdr %m3)))))) (f7 (car (cdr (cdr (cdr (cdr (cdr %m3))))))) (f8 (car (cdr (cdr (cdr (cdr (cdr (cdr %m3)))))))) (f9 (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m3))))))))))
								`(exp (exp (exp (exp (exp (exp (exp (iand (iand (iand (iand (iand ,f2 ,f3) ,f4) ,f5) (iand (iand (iand ,f6 ,f7) ,f8) ,f9)) (mEqTrd ,(bkE_digs bkE_immTab) (Lsyl wr_le64Value anlr))))))))))))
						(else (error "match: no arm matches" %m3))))))
		(define bkE_n10 (bkNat 10))
		(define (bkE_r x) (list 'sylc 'pMulNat (list 'La1i bkE_n10) x))
		(theorem F bkE_zeroMul ((G wff) (K class) (nk #"G -> pNat K") (e #"G -> pMul bk_ten K = mz"))
			#"G -> K = mz"
			(fresh
				`(casesd idd @ exp @ !! opsUse d (sylc ordNonzero (anwl nk) anr) @ word_noUp (La1i pZeroNat)
					,(bkE_r '(Lsyl bNatCv anrl)) (La1i ,(bkLt 0 10)) @ mEqTrd
					(Daddcom (La1i ,bkE_n10) ,(bkE_r '(Lsyl bNatCv anrl))) @ mEqTrd
					(opsSym (DmulS2 (La1i ,bkE_n10) (Lsyl bNatCv anrl))) @ mEqTrd
					(Tmuleq2d @ mEqTrd (Lsyl Tsuceq (opsSym (Dadd01 (Lsyl bNatCv anrl)))) @ mEqTrd
						(opsSym (DaddS1 (La1i pZeroNat) (Lsyl bNatCv anrl))) anrr) (anwll e))))
		(theorem F bkE_mulLe
			((G wff) (A B class) (nb #"G -> pNat B") (le #"G -> word_le B A")
				(e #"G -> pMul bk_ten A = pMul bk_ten B"))
			#"G -> A = B"
			(fresh
				`(!! opsUse k le @ mEqTrd (opsSym anrr) @ mEqTrd
					(Lsyl Taddeq2 @ bkE_zeroMul (Lsyl bNatCv anrl) @ wrLe_cancelD ,(bkE_r '(Lsyl bNatCv anrl))
						(La1i pZeroNat) ,(bkE_r '(anwl nb)) @ mEqTrd
						(opsSym (Dmuladd (La1i ,bkE_n10) (anwl nb) (Lsyl bNatCv anrl))) @ mEqTrd
						(Tmuleq2d anrr) @ mEqTrd (anwl e) (opsSym (Dadd02 ,(bkE_r '(anwl nb)))))
					(Dadd02 (anwl nb)))))
		(theorem F bkE_mulCancel
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B")
				(e #"G -> pMul bk_ten A = pMul bk_ten B"))
			#"G -> A = B"
			'(Lmpd (sylc word_compare na nb) @ eord (exp @ bkE_mulLe (anwl nb) anr (anwl e))
				(exp @ opsSym @ bkE_mulLe (anwl na) (word_ltLe (anwl na) anr) (opsSym (anwl e)))))
		(theorem F bk_addrInj ((K J K2 J2 class))
			#"pNat K -> pNat J -> paLT J bk_ten -> pNat K2 -> pNat J2 -> paLT J2 bk_ten -> pAdd (bk_addr K) J = pAdd (bk_addr K2) J2 -> K = K2 /\ J = J2"
			(let* ((n10 `(La1i ,bkE_n10)) (nb '(La1i bkE_baseNat)))
				(let*
					((e2
							`(wrLe_cancelD (sylc pAddNat ,(bkE_r 'an6l) an5lr)
								(sylc pAddNat ,(bkE_r 'an3lr) anllr) ,nb
								(mEqTrd (opsSym (Daddass ,nb ,(bkE_r 'an6l) an5lr)) (mEqTrd anr (Daddass ,nb ,(bkE_r 'an3lr) anllr))))))
					(let*
						((jj
								`(word_canonW ,n10 an5lr anllr an6l an3lr an4lr anlr (mEqTrd (Lsyl Taddeq1 (Dmulcom an6l ,n10)) (mEqTrd ,e2 (Lsyl Taddeq1 (Dmulcom ,n10 an3lr)))))))
						`(exp
							(exp
								(exp (exp (exp (exp (iand (bkE_mulCancel an6l an3lr (wrLe_cancelD ,(bkE_r 'an6l) ,(bkE_r 'an3lr) an5lr (mEqTrd (Daddcom an5lr ,(bkE_r 'an6l)) (mEqTrd ,e2 (mEqTrd (Lsyl Taddeq2 (opsSym ,jj)) (Daddcom ,(bkE_r 'an3lr) an5lr)))))) ,jj)))))))))))
		(def F local bkE_fc ((p set) (dummy a w set)) wff #"E. a E. w (zOp a w p /\ finiteNat a)")
		(def F local bkE_sep ((U C set) (dummy p set)) wff #"A. p (p es. U <-> p es. C /\ bkE_fc p)")
		(theorem F bkE_sepAt ((U C set) (bound p set)) #"bkE_sep U C -> (p es. U <-> p es. C /\ bkE_fc p)"
			'(!! eal p))
		(theorem F bkE_fcFin ((n v p set)) #"bkE_fc p -> zOp n v p -> finiteNat n"
			(fresh '(!! eex a @ !! eex w @ exp @ mpbid (Lsyl bFin (Lsyl anl (sylc opInject anll anr))) anlr)))
		(theorem F bkE_fcI ((bound a w set) (p set)) #"zOp a w p -> finiteNat a -> bkE_fc p"
			'(exp @ Lsyl (!! iex a) @ Lsyl (!! iex w) Lid))
		(theorem F bkE_cellFin ((n v U C set)) #"bkE_sep U C -> cell n v U -> finiteNat n"
			(fresh '(!! opsElim q @ exp @ sylc bkE_fcFin (Lsyl anr (mpbid (Lsyl bkE_sepAt anl) anrr)) anrl)))
		(theorem F bkE_cellIn ((bound m w set) (U C set))
			#"bkE_sep U C -> finiteNat m -> cell m w C -> cell m w U"
			(fresh
				'(exp @ !! opsElim q @ exp @ Lsyl (!! iex q) @ iand anrl
					(mpbird (Lsyl bkE_sepAt (Lsyl anl anl)) (iand anrr (sylc bkE_fcI anrl (Lsyl anr anl)))))))
		(theorem F bkE_closed ((U C set) (bound z set) (R class)) #"bkE_sep U C -> foldClosed C U z R"
			(fresh
				'(iand (!! iald e @ exp @ sylc bkE_cellIn anl (Lsyl finiteZero anr))
					(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ sylc bkE_cellIn an3l
						(sylc finiteStep (sylc bkE_cellFin an3l anllr) anlr)))))
		(theorem F bkE_foldFin ((bound z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			(fresh
				'(!! eex C @ mpi (! separate C U p (bkE_fc p)) @ Lcom12 @ !! eex U @ exp @ sylc bkE_cellFin
					anl (Lmpd (Lsyl bkE_closed anl) (Lsyl (!! eal U) anrr)))))
		(theorem F bkE_timesFin ((a b c set)) #"zTimes a b c -> finiteNat b"
			(fresh '(!! eex e @ Lsyl bkE_foldFin anr)))
		(theorem F bkE_mulNat ((A B class)) #"pNat A -> pNat (pMul A B)"
			(fresh
				'(casesd pMulNat @ La1i @ mpbird
					(Lsyl bNatCong @ !! iald i @ binthd
						(mtbird (La1i (!! opsBit a b c)) @ !! nexd a @ !! nexd b @ !! nexd c @ mtd Lid @ La1i
							@ Lsyl (!! iex b) (iand (Lsyl bkE_timesFin anlr) (Lsyl anr anll))) (La1i mNoBits))
					(La1i pZeroNat))))
		(theorem F bk_addrZero ((K class)) #"pAdd (bk_addr K) mz = bk_addr K"
			`(Tadd0 (pAddNat bkE_baseNat (bkE_mulNat ,bkE_n10))))
		(theorem F bk_imageElf ((L class)) #"bk_ok L -> x_elf (bk_image L)"
			'(Lsyl wr_imageElf anr))
		# `bk_addrWord` for a slot whose ten octets are known
		(theorem F bkE_addrWordSeq ((L K J class))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> bytes_seq (x_at (bk_E L) K) bk_ten -> pNat J -> paLT J bk_ten -> x_word (pAdd (bk_addr K) J)"
			(let*
				((ia '(Lmpd anr (Lmpd anlr (Lmpd anllr (Lmpd an3lr (Lmpd an4lr (Lsyl bk_imageAt an5l)))))))
					(e '(Dadd02 (sylc pAddNat (Lsyl bk_addrNat an4lr) anlr))))
				`(exp
					(exp
						(exp
							(exp
								(exp (mpbid (aneqd (Lsyl bNatCong ,e) (Lsyl word_ltCongL ,e)) (sylc x_rxWord (Lsyl bk_imageElf an5l) (Lsyl anll (Lsyl anl ,ia)))))))))))
		(theorem F bk_e2At ((B C class) (hb #"pNat B") (hc #"pNat C"))
			#"x_at (bk_e2 B C) mz = B /\ x_at (bk_e2 B C) u1 = C"
			'(bkE_e2At hb hc))
		(theorem F bk_addrWord ((L K J class))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> bytes_seq (x_at (bk_E L) K) bk_ten -> pNat J -> paLT J bk_ten -> x_word (pAdd (bk_addr K) J)"
			'bkE_addrWordSeq)))
