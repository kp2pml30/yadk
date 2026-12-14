# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/encM.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk encM)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk inv) F) R3.1.3/stagebe/R3.2.3/bk/inv:)
		(prefix (only (R3.2.3 a64 sem) F) R3.2.3/a64/sem:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-mul bkM-nat))
	(export F bkMp bkMe-4 bkMe-e2 bkMe-e3 bkMe-e4 bkMe-movI bkMe-abs bkMe-w bkMe-fin bkMe-bel bkMe-is bkMe-at bkMe-pad bkMe-th)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/encM"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/inv:F)
		(import-unit F R3.2.3/a64/sem:F)
		# Octets of slot encodings (after R3.2.2 `bk/enc.mm1`)
		(theorem F bkMe_nopNat () #"pNat bk_nopB"
			(bkM-nat 144))
		(theorem F bkMe_padAt ((N class) (i b set))
			#"bytes_at (bk_pad N) i b <-> (word_below N i /\ b = bk_nopB)"
			(fresh '(!! relationAt j c @ exp @ aneqd (Lsyl xBelowIdx anl) (Lsyl bEqSet1 anr))))
		(def F local bkMe_is ((M I V class) (dummy b i set)) wff
			#"A. i A. b (i = I -> (bytes_at M i b <-> b = V))")
		(def F local bkMe_fin ((M class) (dummy b i set)) wff #"A. i A. b (bytes_at M i b -> finiteNat i)")
		(def F local bkMe_bel ((M N class) (dummy b i set)) wff
			#"A. i A. b (bytes_at M i b -> word_below N i)")
		(theorem F bkMe_isUse ((M I V class) (bound i b set))
			#"bkMe_is M I V -> i = I -> (bytes_at M i b <-> b = V)"
			'(Lsyl (!! eal b) (!! eal i)))
		(theorem F bkMe_finUse ((M class) (bound i b set)) #"bkMe_fin M -> bytes_at M i b -> finiteNat i"
			'(Lsyl (!! eal b) (!! eal i)))
		(theorem F bkMe_belUse ((M N class) (bound i b set))
			#"bkMe_bel M N -> bytes_at M i b -> word_below N i"
			'(Lsyl (!! eal b) (!! eal i)))
		(def F local bkMe_one ((M class) (i b set) (dummy c set)) wff #"A. c (bytes_at M i c -> c =s b)")
		(theorem F bkMe_rd ((M class) (i b set)) #"bkMe_one M i b -> bytes_at M i b -> x_at M i = b"
			(fresh
				'(exp @ !! iald k @ bitr3g (bicom (!! x_atEdge c)) (bicom mMember) @ ibid
					(!! opsElim c @ exp @ sylc ax_9 (Lmpd anrl (Lsyl (!! eal c) anll)) anrr)
					(exp @ !! put c @ exp @ iand (mpbird (Lsyl edgeR anl) (Lsyl anlr anr))
						(sylc ax_9 (Lsyl eqcom anl) anrr)))))
		(theorem F bkMe_isAt ((M I V class)) #"pNat I -> pNat V -> bkMe_is M I V -> x_at M I = V"
			(fresh
				'(exp @ exp @ !! opsUseNat i anll @ !! opsUseNat b (Lsyl anlr anl) @ mEqTrd
					(Lsyl x_atCong (Lsyl Teqcom (Lsyl anrr anl))) @ mEqTrd
					(sylc bkMe_rd
						(!! iald c @ exp @ sylc labelUnique
							(mpbid (anwl @ Lmpd (Lsyl anrr anl) @ Lsyl bkMe_isUse @ Lsyl anr anll) anr)
							(anwl anrr))
						(mpbird (Lmpd (Lsyl anrr anl) @ Lsyl bkMe_isUse @ Lsyl anr anll) anrr)) anrr)))
		(theorem F bkMe_isOne ((L class)) #"bkMe_is (bytes_one L) mz L"
			(fresh '(!! ax_gen i @ !! ax_gen b @ syl5bb bytes_oneAt bian1)))
		(theorem F bkMe_isPad ((N J class)) #"pNat J -> paLT J N -> bkMe_is (bk_pad N) J bk_nopB"
			(fresh
				'(exp @ !! iald i @ !! iald b @ exp @ syl5bb bkMe_padAt @ Lsyl bian1 @ iand
					(bytes_catFin anll (Lsyl Teqcom anr)) (mpbird (Lsyl word_ltCongL anr) anlr))))
		(theorem F bkMe_isL ((A N B I V class))
			#"bkMe_fin B -> pNat I -> paLT I N -> bkMe_is A I V -> bkMe_is (bytes_cat A N B) I V"
			(fresh
				'(exp @ exp @ exp @ !! iald i @ !! iald b @ exp @ syl5bb (!! bytes_catAt j) @ bitrd
					(Lsyl bior2 @ !! nexd j @ inotda @ word_noUp (anwl an3lr)
						(Lsyl indNatCv @ Lmpd anrl @ anwl @ Lsyl bkMe_finUse an4l) (anwl anllr)
						(mEqTrd anrr (anwl anr))) (Lmpd anr (Lsyl bkMe_isUse anlr)))))
		(theorem F bkMe_isR ((A N B I J V class))
			#"bkMe_bel A N -> bkMe_fin B -> pNat N -> pNat J -> pAdd N J = I -> bkMe_is B J V -> bkMe_is (bytes_cat A N B) I V"
			(mm1-proof
				(let*
					((wb '(Lmpd anr (anwl (Lsyl bkMe_belUse an6l))))
						(fj '(Lmpd anrl (anwl (Lsyl bkMe_finUse an5lr)))))
					(let*
						((jj
								`(Lmpd (mEqTrd anrr (mEqTrd (anwl anr) (Lsyl Teqcom (anwl anllr)))) (Lmpd (anwl an4lr) (Lmpd (anwl an3lr) (Lsyl word_cancel (Lsyl indNatCv ,fj)))))))
						(fresh
							`(exp
								(exp (exp (exp (exp (!! iald i (!! iald b (exp (syl5bb (!! bytes_catAt j) (bitrd (Lsyl bior1 (inotda (word_noUp (Lsyl indNatCv (Lsyl anl ,wb)) (anwl an3lr) (Lsyl anr ,wb) (mEqTrd (anwl anllr) (Lsyl Teqcom (anwl anr)))))) (ibid (!! opsElim j (exp (mpbid (Lmpd ,jj (Lsyl bkMe_isUse (anwl anlr))) anrl))) (exp (!! opsUseNat k (anwl an3lr) (!! put j (exp (iand (mpbird (Lmpd (sylc Teqtr (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)) (Lsyl bkMe_isUse (Lsyl anlr (Lsyl anll anr)))) (Lsyl anr (Lsyl anl anr))) (mEqTrd (Lsyl Taddeq2 (sylc Teqtr (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))) (mEqTrd (Lsyl anllr (Lsyl anll anr)) (Lsyl Teqcom (Lsyl anr (Lsyl anll anr))))))))))))))))))))))))))
		(theorem F bkMe_finOne ((L class)) #"bkMe_fin (bytes_one L)"
			(fresh
				'(!! ax_gen i @ !! ax_gen b @ Lsyl (bytes_catFin (La1i pZeroNat) (Lsyl Teqcom anl))
					(bi1i bytes_oneAt))))
		(theorem F bkMe_finPad ((N class)) #"bkMe_fin (bk_pad N)"
			(fresh '(!! ax_gen i @ !! ax_gen b @ Lsyl anll (bi1i bkMe_padAt))))
		(theorem F bkMe_belOne ((L class)) #"bkMe_bel (bytes_one L) u1"
			(fresh
				`(!! ax_gen i @ !! ax_gen b @ Lsyl
					(iand (bytes_catFin (La1i pZeroNat) (Lsyl Teqcom anl))
						(mpbird (Lsyl word_ltCongL anl) (La1i ,(bkM-lt 0 1)))) (bi1i bytes_oneAt))))
		(theorem F bkMe_finCat ((A N B class))
			#"pNat N -> bkMe_fin A -> bkMe_fin B -> bkMe_fin (bytes_cat A N B)"
			(fresh
				'(exp @ exp @ !! iald i @ !! iald b @ syl5 (bi1i (!! bytes_catAt j)) @ eord
					(Lsyl bkMe_finUse anlr)
					(!! opsElim j @ exp @ bytes_catFin
						(sylc pAddNat (anwl anll) (Lsyl indNatCv @ Lmpd anrl @ anwl @ Lsyl bkMe_finUse anr))
						anrr))))
		(theorem F bkMe_belCat ((A N B M K class))
			#"pNat N -> pNat M -> pAdd N M = K -> bkMe_bel A N -> bkMe_bel B M -> bkMe_bel (bytes_cat A N B) K"
			(mm1-proof
				(let*
					((wa '(Lmpd anr (anwl (Lsyl bkMe_belUse anlr))))
						(wb '(Lmpd anrl (anwl (Lsyl bkMe_belUse anr)))))
					(fresh
						`(exp
							(exp
								(exp (exp (!! iald i (!! iald b (syl5 (bi1i (!! bytes_catAt j)) (eord (exp (iand (Lsyl anl ,wa) (mpbid (Lsyl ordLtCongR (anwl anllr)) (Lmpd (Lsyl anr ,wa) (Lmpd (anwl an3lr) (Lsyl wrW_ltAddR (Lsyl indNatCv (Lsyl anl ,wa)))))))) (!! opsElim j (exp (iand (bytes_catFin (sylc pAddNat (anwl an4l) (Lsyl indNatCv (Lsyl anl ,wb))) anrr) (mpbid (Lsyl word_ltCongL anrr) (mpbid (Lsyl ordLtCongR (anwl anllr)) (Lmpd (Lsyl anr ,wb) (Lmpd (anwl an4l) (Lsyl wrW_ltAddL (Lsyl indNatCv (Lsyl anl ,wb))))))))))))))))))))))
		(define bkMp
			(mm1-fix-variadic
				(lambda (bkMp %args)
					(let* ((f (list-ref %args 0)) (xs (list-tail %args 1)))
						(foldl xs f (lambda (acc x) (list 'ax_mp x acc)))))))
		(define bkMe-4 '(cat (cat (one) 1 (one)) 2 (cat (one) 1 (one))))
		(define bkMe-e2 '(cat (cat (one) 1 (one)) 2 (pad 8)))
		(define bkMe-e3 '(cat (cat (cat (one) 1 (one)) 2 (one)) 3 (pad 7)))
		(define bkMe-e4 (list 'cat bkMe-4 4 '(pad 6)))
		(define bkMe-movI (list 'cat '(cat (one) 1 (one)) 2 (list 'cat bkMe-4 4 bkMe-4)))
		(define bkMe-abs (list 'cat (list 'cat bkMe-4 4 bkMe-4) 8 '(pad 2)))
		(define (bkMe-w t)
			(let ((%m0 t))
				(cond ((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'one) (mm1-null? (cdr %m0))) 1)
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'pad) (mm1-pair? (cdr %m0))
							(mm1-null? (cdr (cdr %m0)))) (let* ((n (car (cdr %m0)))) n))
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'cat) (mm1-pair? (cdr %m0))
							(mm1-pair? (cdr (cdr %m0))) (mm1-pair? (cdr (cdr (cdr %m0))))
							(mm1-null? (cdr (cdr (cdr (cdr %m0))))))
						(let* ((l (car (cdr %m0))) (n (car (cdr (cdr %m0)))) (r (car (cdr (cdr (cdr %m0))))))
							(+ n (bkMe-w r)))) (else (error "match: no arm matches" %m0)))))
		(define (bkMe-fin t)
			(let ((%m1 t))
				(cond ((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'one) (mm1-null? (cdr %m1))) 'bkMe_finOne)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'pad) (mm1-pair? (cdr %m1))
							(mm1-null? (cdr (cdr %m1)))) (let* ((n (car (cdr %m1)))) 'bkMe_finPad))
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'cat) (mm1-pair? (cdr %m1))
							(mm1-pair? (cdr (cdr %m1))) (mm1-pair? (cdr (cdr (cdr %m1))))
							(mm1-null? (cdr (cdr (cdr (cdr %m1))))))
						(let* ((l (car (cdr %m1))) (n (car (cdr (cdr %m1)))) (r (car (cdr (cdr (cdr %m1))))))
							(bkMp 'bkMe_finCat (bkM-nat n) (bkMe-fin l) (bkMe-fin r))))
					(else (error "match: no arm matches" %m1)))))
		(define (bkMe-bel t)
			(let ((%m2 t))
				(cond ((and (mm1-pair? %m2) (mm1-equal? (car %m2) 'one) (mm1-null? (cdr %m2))) 'bkMe_belOne)
					((and (mm1-pair? %m2) (mm1-equal? (car %m2) 'cat) (mm1-pair? (cdr %m2))
							(mm1-pair? (cdr (cdr %m2))) (mm1-pair? (cdr (cdr (cdr %m2))))
							(mm1-null? (cdr (cdr (cdr (cdr %m2))))))
						(let* ((l (car (cdr %m2))) (n (car (cdr (cdr %m2)))) (r (car (cdr (cdr (cdr %m2))))))
							(let* ((w (bkMe-w r)))
								(bkMp 'bkMe_belCat (bkM-nat n) (bkM-nat w) (bkM-add n w) (bkMe-bel l) (bkMe-bel r)))))
					(else (error "match: no arm matches" %m2)))))
		(define (bkMe-is t k)
			(let ((%m3 t))
				(cond ((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'one) (mm1-null? (cdr %m3))) 'bkMe_isOne)
					((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'pad) (mm1-pair? (cdr %m3))
							(mm1-null? (cdr (cdr %m3))))
						(let* ((n (car (cdr %m3)))) (bkMp 'bkMe_isPad (bkM-nat k) (bkM-lt k n))))
					((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'cat) (mm1-pair? (cdr %m3))
							(mm1-pair? (cdr (cdr %m3))) (mm1-pair? (cdr (cdr (cdr %m3))))
							(mm1-null? (cdr (cdr (cdr (cdr %m3))))))
						(let* ((l (car (cdr %m3))) (n (car (cdr (cdr %m3)))) (r (car (cdr (cdr (cdr %m3))))))
							(if (< k n) (bkMp 'bkMe_isL (bkMe-fin r) (bkM-nat k) (bkM-lt k n) (bkMe-is l k))
								(bkMp 'bkMe_isR (bkMe-bel l) (bkMe-fin r) (bkM-nat n) (bkM-nat (- k n)) (bkM-add n (- k n)) (bkMe-is r (- k n))))))
					(else (error "match: no arm matches" %m3)))))
		(define (bkMe-at t k) `(Lmpd (La1i ,(bkMe-is t k)) (Lmpd Lid (La1i (ax_mp ,(bkM-nat k) bkMe_isAt)))))
		(define (bkMe-pad t)
			(mm1-lazy
				(let ((%m5 t))
					(cond
						((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'cat) (mm1-pair? (cdr %m5))
								(mm1-pair? (cdr (cdr %m5))) (mm1-pair? (cdr (cdr (cdr %m5))))
								(mm1-pair? (car (cdr (cdr (cdr %m5)))))
								(mm1-equal? (car (car (cdr (cdr (cdr %m5))))) 'pad)
								(mm1-pair? (cdr (car (cdr (cdr (cdr %m5))))))
								(mm1-null? (cdr (cdr (car (cdr (cdr (cdr %m5)))))))
								(mm1-null? (cdr (cdr (cdr (cdr %m5))))))
							(let*
								((l (car (cdr %m5))) (s (car (cdr (cdr %m5)))) (n (car (cdr (car (cdr (cdr (cdr %m5))))))))
								(let* ((nd '(Lsyl indNatCv anrl))) (let* ((ltd `(bytes_catUnshift (La1i ,(bkM-nat s)) ,nd (La1i ,(bkM-nat n)) anrr (mpbid (La1i (ordLtCongR (Teqcom ,(bkM-add s n)))) (Lsyl anr anl))))) (let* ((is `(Lmpd (sylc bkMe_isPad ,nd ,ltd) (Lmpd anrr (Lmpd ,nd (La1i ,(bkMp 'bkMe_isR (bkMe-bel l) 'bkMe_finPad (bkM-nat s)))))))) (fresh `(exp (exp (!! opsUse d (bkM_nlt anll (La1i ,(bkM-nat s)) anlr) (Lmpd ,is (Lmpd (La1i bkMe_nopNat) (Lsyl bkMe_isAt (Lsyl anll anl)))))))))))))
						(else (mm1-error "match: no arm matches" %m5))))))
		# Register fields (R3.2.2 `bk_hiLo`)
		(theorem F bkMe_hiNat ((G class)) #"pNat (bk_hi G)"
			'(cases (mpbird (Lsyl bNatCong wr_iteT) (La1i pZeroNat))
				(mpbird (Lsyl bNatCong wr_iteF) (La1i tu1))))
		(theorem F bkMe_loNat ((G class)) #"pNat (bk_lo G)"
			(fresh 'pTheNat))
		(theorem F bkMe_rexNat ((R B class)) #"pNat R -> pNat B -> pNat (a64_rex R B)"
			`(exp @ sylc pAddNat (La1i ,(bkM-nat 72)) (sylc pAddNat (Lsyl (pMulNat tu4) anl) anr)))
		(theorem F bkMe_modrmNat ((G E class)) #"pNat G -> pNat E -> pNat (a64_modrm G E)"
			`(exp @ sylc pAddNat (La1i ,(bkM-nat 192)) (sylc pAddNat (Lsyl (pMulNat tu8) anl) anr)))
		(theorem F bkMe_hiBit ((G class)) #"a64_bit (bk_hi G)"
			'(cases (Lsyl orl wr_iteT) (Lsyl orr wr_iteF)))
		(theorem F bkMe_loAt ((G class) (y set) (bound l set))
			#"finiteNat y -> (pEl y (pAb l (pAdd (pMul u8 (bk_hi G)) l = G)) <-> pAdd (pMul u8 (bk_hi G)) y = G)"
			'(syl5bb (bitr bElCv (!! mBeta l @ aneqd bFin (Lsyl Teqeq1 @ Lsyl Taddeq2 (bi2i mSetEq)))) bian1))
		(theorem F bkMe_loEq ((G L class)) #"pNat L /\ pAdd (pMul u8 (bk_hi G)) L = G -> bk_lo G = L"
			(fresh
				'(sylc (!! pTheid x) anl @ !! iald y @ exp @ bitrd (Lsyl (!! bkMe_loAt l) anr) @ bitrd
					(ibid
						(exp @ Lmpd (mEqTrd anr (Lsyl Teqcom (Lsyl anr anll))) @ Lmpd
							(La1i (pMulNat tu8 bkMe_hiNat)) @ Lmpd (Lsyl anl anll) @ Lsyl word_cancel
							(Lsyl bNatCv anlr)) (exp @ mEqTrd (Lsyl Taddeq2 anr) (Lsyl anr anll)))
					(bicomd (Lsyl bSingleAt anr)))))
		(theorem F bkMe_hiLoOf ((G L class))
			#"(pNat L /\ paLT L u8) /\ pAdd (pMul u8 (bk_hi G)) L = G -> (a64_bit (bk_hi G) /\ a64_low (bk_lo G)) /\ a64_gpr (bk_hi G) (bk_lo G) = G"
			(let* ((e '(Lsyl bkMe_loEq (iand anll anr))))
				`(iand (iand (La1i bkMe_hiBit) (mpbird (aneqd (Lsyl bNatCong ,e) (Lsyl word_ltCongL ,e)) anl))
					(mEqTrd (Lsyl Taddeq2 ,e) anr))))
		(theorem F bkMe_hiLo ((G class))
			#"pNat G -> paLT G u10 -> (a64_bit (bk_hi G) /\ a64_low (bk_lo G)) /\ a64_gpr (bk_hi G) (bk_lo G) = G"
			(fresh
				`(exp @ casesd
					(exp @ Lsyl bkMe_hiLoOf @ iand (iand anll anr)
						(mEqTrd (Lsyl Taddeq1 (Tmuleq2d (Lsyl wr_iteT anr)))
							(mEqTrd (La1i (Taddeq1 (Tmul0 tu8))) (Dadd01 anll))))
					(exp @ Lmpd (sylc word_compare anll (La1i tu8)) @ eord
						(!! opsElim k @ exp @ Lsyl bkMe_hiLoOf @ iand
							(iand (Lsyl indNatCv anrl)
								(bytes_catUnshift (La1i tu8) (Lsyl indNatCv anrl) (La1i tu8) anrr (mpbid (La1i (ordLtCongR (Teqcom ,(bkM-add 8 8)))) (anwl anlr))))
							(mEqTrd (Lsyl Taddeq1 (Tmuleq2d (Lsyl wr_iteF (anwl anr))))
								(mEqTrd (La1i (Taddeq1 ,(bkM-mul 8 1))) anrr)))
						(exp @ sylc absurd (anwl anr) anr)))))
		# `pNat (pMul A B)` for a natural `A` and any `B` (R3.2.2 `bkE_mulNat`)
		(def F local bkMe_fc ((p set) (dummy a w set)) wff #"E. a E. w (zOp a w p /\ finiteNat a)")
		(def F local bkMe_sep ((U C set) (dummy p set)) wff #"A. p (p es. U <-> p es. C /\ bkMe_fc p)")
		(theorem F bkMe_sepAt ((U C set) (bound p set)) #"bkMe_sep U C -> (p es. U <-> p es. C /\ bkMe_fc p)"
			'(!! eal p))
		(theorem F bkMe_fcFin ((n v p set)) #"bkMe_fc p -> zOp n v p -> finiteNat n"
			(fresh '(!! eex a @ !! eex w @ exp @ mpbid (Lsyl bFin (Lsyl anl (sylc opInject anll anr))) anlr)))
		(theorem F bkMe_fcI ((bound a w set) (p set)) #"zOp a w p -> finiteNat a -> bkMe_fc p"
			'(exp @ Lsyl (!! iex a) @ Lsyl (!! iex w) Lid))
		(theorem F bkMe_cellFin ((n v U C set)) #"bkMe_sep U C -> cell n v U -> finiteNat n"
			(fresh '(!! opsElim q @ exp @ sylc bkMe_fcFin (Lsyl anr (mpbid (Lsyl bkMe_sepAt anl) anrr)) anrl)))
		(theorem F bkMe_cellIn ((bound m w set) (U C set))
			#"bkMe_sep U C -> finiteNat m -> cell m w C -> cell m w U"
			(fresh
				'(exp @ !! opsElim q @ exp @ Lsyl (!! iex q) @ iand anrl
					(mpbird (Lsyl bkMe_sepAt (Lsyl anl anl)) (iand anrr (sylc bkMe_fcI anrl (Lsyl anr anl)))))))
		(theorem F bkMe_closed ((U C set) (bound z set) (R class)) #"bkMe_sep U C -> foldClosed C U z R"
			(fresh
				'(iand (!! iald e @ exp @ sylc bkMe_cellIn anl (Lsyl finiteZero anr))
					(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ sylc bkMe_cellIn an3l
						(sylc finiteStep (sylc bkMe_cellFin an3l anllr) anlr)))))
		(theorem F bkMe_foldFin ((bound z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			(fresh
				'(!! eex C @ mpi (! separate C U p (bkMe_fc p)) @ Lcom12 @ !! eex U @ exp @ sylc bkMe_cellFin
					anl (Lmpd (Lsyl bkMe_closed anl) (Lsyl (!! eal U) anrr)))))
		(theorem F bkMe_timesFin ((a b c set)) #"zTimes a b c -> finiteNat b"
			(fresh '(!! eex e @ Lsyl bkMe_foldFin anr)))
		(theorem F bkMe_mulNat ((A B class)) #"pNat A -> pNat (pMul A B)"
			(fresh
				'(casesd pMulNat @ La1i @ mpbird
					(Lsyl bNatCong @ !! iald i @ binthd
						(mtbird (La1i (!! opsBit a b c)) @ !! nexd a @ !! nexd b @ !! nexd c @ mtd Lid @ La1i
							@ Lsyl (!! iex b) (iand (Lsyl bkMe_timesFin anlr) (Lsyl anr anll))) (La1i mNoBits))
					(La1i pZeroNat))))
		# `bk_le32` is little-endian below `2^32`
		(theorem F bkMe_le32 ((A class))
			#"pNat A /\ paLT A u100000000 -> x_digit (wr_lo A) (x_digit (wr_lo (wr_hi A)) (x_digit (wr_lo (wr_hi (wr_hi A))) (wr_lo (wr_hi (wr_hi (wr_hi A)))))) = A"
			(let* ((s1 '(Lsyl (wrLe_hiLt tu1000000 (ax_mp tu1000000 wrLe_scale)) Lid)))
				(let* ((s2 `(Lsyl (wrLe_hiLt tu10000 (ax_mp tu10000 wrLe_scale)) ,s1)))
					(let* ((s3 `(Lsyl (wrLe_hiLt tu100 (ax_mp tu100 wrLe_scale)) ,s2)))
						(let*
							((loW `(Lsyl wrLe_loEq (iand (Lsyl anl ,s3) (Lmpd (Lsyl anr ,s3) (Lmpd (Lsyl anl ,s3) (La1i (ax_mp tu100 word_remSmall))))))))
							(let*
								((d1 `(mEqTrd (Lsyl Taddeq2 (Tmuleq2d ,loW)) (Lsyl wrLe_digit (Lsyl anl ,s2)))))
								(let* ((d2 `(mEqTrd (Lsyl Taddeq2 (Tmuleq2d ,d1)) (Lsyl wrLe_digit (Lsyl anl ,s1))))) `(mEqTrd (Lsyl Taddeq2 (Tmuleq2d ,d2)) (Lsyl wrLe_digit anl)))))))))
		# Padding
		(theorem F bkMe_padE2 ((B C I class))
			#"pNat I -> ~ paLT I u2 -> paLT I bk_ten -> x_at (bk_e2 B C) I = bk_nopB"
			(mm1-proof (bkMe-pad bkMe-e2)))
		(theorem F bkMe_padE3 ((B C D I class))
			#"pNat I -> ~ paLT I (Tb1 u1) -> paLT I bk_ten -> x_at (bk_e3 B C D) I = bk_nopB"
			(mm1-proof (bkMe-pad bkMe-e3)))
		(theorem F bkMe_padE4 ((B C D E I class))
			#"pNat I -> ~ paLT I u4 -> paLT I bk_ten -> x_at (bk_e4 B C D E) I = bk_nopB"
			(mm1-proof (bkMe-pad bkMe-e4)))
		(theorem F bkMe_padAbs ((O G A I class))
			#"pNat I -> ~ paLT I u8 -> paLT I bk_ten -> x_at (bk_eAbs O G A) I = bk_nopB"
			(mm1-proof (bkMe-pad bkMe-abs)))
		# Leading octets
		(theorem F bkMe_e2At0 ((B C class)) #"pNat B -> x_at (bk_e2 B C) mz = B"
			(bkMe-at bkMe-e2 0))
		(theorem F bkMe_e2At1 ((B C class)) #"pNat C -> x_at (bk_e2 B C) u1 = C"
			(bkMe-at bkMe-e2 1))
		(theorem F bkMe_e3At0 ((B C D class)) #"pNat B -> x_at (bk_e3 B C D) mz = B"
			(bkMe-at bkMe-e3 0))
		(theorem F bkMe_e3At1 ((B C D class)) #"pNat C -> x_at (bk_e3 B C D) u1 = C"
			(bkMe-at bkMe-e3 1))
		(theorem F bkMe_e3At2 ((B C D class)) #"pNat D -> x_at (bk_e3 B C D) u2 = D"
			(bkMe-at bkMe-e3 2))
		(theorem F bkMe_e4At0 ((B C D E class)) #"pNat B -> x_at (bk_e4 B C D E) mz = B"
			(bkMe-at bkMe-e4 0))
		(theorem F bkMe_e4At1 ((B C D E class)) #"pNat C -> x_at (bk_e4 B C D E) u1 = C"
			(bkMe-at bkMe-e4 1))
		(theorem F bkMe_e4At2 ((B C D E class)) #"pNat D -> x_at (bk_e4 B C D E) u2 = D"
			(bkMe-at bkMe-e4 2))
		(theorem F bkMe_e4At3 ((B C D E class)) #"pNat E -> x_at (bk_e4 B C D E) (Tb1 u1) = E"
			(bkMe-at bkMe-e4 3))
		(theorem F bkMe_movIAt0 ((G X class))
			#"pNat (a64_rex mz (bk_hi G)) -> x_at (bk_eMovI G X) mz = a64_rex mz (bk_hi G)"
			(bkMe-at bkMe-movI 0))
		(theorem F bkMe_movIAt1 ((G X class))
			#"pNat (pAdd x_movRax (bk_lo G)) -> x_at (bk_eMovI G X) u1 = pAdd x_movRax (bk_lo G)"
			(bkMe-at bkMe-movI 1))
		(theorem F bkMe_absAt0 ((O G A class)) #"pNat x_rexW -> x_at (bk_eAbs O G A) mz = x_rexW"
			(bkMe-at bkMe-abs 0))
		(theorem F bkMe_absAt1 ((O G A class)) #"pNat O -> x_at (bk_eAbs O G A) u1 = O"
			(bkMe-at bkMe-abs 1))
		(theorem F bkMe_absAt2 ((O G A class))
			#"pNat (pAdd (pMul u8 G) u4) -> x_at (bk_eAbs O G A) u2 = pAdd (pMul u8 G) u4"
			(bkMe-at bkMe-abs 2))
		(theorem F bkMe_absAt3 ((O G A class))
			#"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))) -> x_at (bk_eAbs O G A) (Tb1 u1) = Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))"
			(bkMe-at bkMe-abs 3))
		(define (bkMe-th t k) `(La1i (ax_mp pTheNat ,(bkMe-at t k))))
		(theorem F bkMe_movIImm ((G X class))
			#"pNat X -> x_le64 (x_at (bk_eMovI G X) u2) (x_at (bk_eMovI G X) (Tb1 u1)) (x_at (bk_eMovI G X) u4) (x_at (bk_eMovI G X) (Tb1 u2)) (x_at (bk_eMovI G X) (Tb0 (Tb1 u1))) (x_at (bk_eMovI G X) (Tb1 (Tb1 u1))) (x_at (bk_eMovI G X) u8) (x_at (bk_eMovI G X) (Tb1 u4)) = X"
			(mm1-proof
				(let* ((a (lambda (k) (bkMe-th bkMe-movI k))))
					(fresh
						`(mEqTrd
							(x_digitEq ,(a 2)
								(x_digitEq ,(a 3) (x_digitEq ,(a 4) (x_digitEq ,(a 5) (x_digitEq ,(a 6) (x_digitEq ,(a 7) (x_digitEq ,(a 8) ,(a 9))))))))
							wr_le64Value)))))
		(theorem F bkMe_absD32 ((O G A class))
			#"pNat A /\ paLT A u100000000 -> x_digit (x_at (bk_eAbs O G A) u4) (x_digit (x_at (bk_eAbs O G A) (Tb1 u2)) (x_digit (x_at (bk_eAbs O G A) (Tb0 (Tb1 u1))) (x_at (bk_eAbs O G A) (Tb1 (Tb1 u1))))) = A"
			(mm1-proof
				(let* ((a (lambda (k) (bkMe-th bkMe-abs k))))
					(fresh `(mEqTrd (x_digitEq ,(a 4) (x_digitEq ,(a 5) (x_digitEq ,(a 6) ,(a 7)))) bkMe_le32)))))))
