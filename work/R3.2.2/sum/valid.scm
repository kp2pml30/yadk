# Transpiled once from R3.2.2/sum/valid.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 sum valid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 sum prog) F) R3.2.2/sum/prog:)
		(prefix (only (R3.2.2 bk src) F) R3.2.2/bk/src:)
		(prefix (only (R3.2.2 stage R2.3.2b yair sumValid) F) R3.2.2/stage/R2.3.2b/yair/sumValid:)
		(only (R3.2.2 stage R2.3.2b yair sumValid) sv-arg sv-c64 sv-case sv-deref sv-jmp sv-kjmp sv-kop sv-lk sv-op sv-solve))
	(export F sx-nums sx-nats sx-sucs sx-nth sx-num sx-nat sx-suc sx-lt sx-add sx-cnumB sx-cnum sx-solve sx-auto sx-by sx-addr sx-c64 sx-eq)
	(begin
		(define F (unit "R3.2.2/sum/valid"))
		(import-unit F R3.2.2/sum/prog:F)
		(import-unit F R3.2.2/bk/src:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/sumValid:F)
		# Small numerals: `(sx-num k)` is the canonical term, `sx-nat` its `pNat`, `sx-suc` its successor equation,
		# `sx-lt`, `sx-add` evaluate `paLT` and `pAdd`, `sx-cnum` reads a `cS` numeral as `sx-num`
		(define sx-nums
			'(mz u1 u2 (Tb1 u1) u4 (Tb1 u2) (Tb0 (Tb1 u1)) (Tb1 (Tb1 u1)) u8 (Tb1 u4) (Tb0 (Tb1 u2))
				(Tb1 (Tb1 u2)) (Tb0 (Tb0 (Tb1 u1)))))
		(define sx-nats
			'(pZeroNat tu1 tu2 (gd1 tu1) tu4 (gd1 tu2) (gd0 (gd1 tu1)) (gd1 (gd1 tu1)) tu8 (gd1 tu4)
				(gd0 (gd1 tu2)) (gd1 (gd1 tu2)) (gd0 (gd0 (gd1 tu1)))))
		(define sx-sucs
			'(wrW_s0 wrW_s1 wrW_s2 wrW_s3 wrW_s4 wrW_s5 wrW_s6 wrW_s7 wrW_s8
				(Teqtr (Tsucb1 tu4) (Tb0eq wrW_s4)) (Tsucb0 (gd1 tu2))
				(Teqtr (Tsucb1 (gd1 tu2)) (Tb0eq wrW_s5))))
		(define (sx-nth l k) (if (= k 0) (car l) (sx-nth (cdr l) (- k 1))))
		(define (sx-num k) (sx-nth sx-nums k))
		(define (sx-nat k) (sx-nth sx-nats k))
		(define (sx-suc k) (sx-nth sx-sucs k))
		(define (sx-lt a b)
			(if (= b (+ a 1)) `(mpbi (ordLtCongR ,(sx-suc a)) (ordLtSuccSelf ,(sx-nat a)))
				`(ordTrans ,(sx-nat a) ,(sx-lt a (+ a 1)) ,(sx-lt (+ a 1) b))))
		(define (sx-add a b)
			(if (= b 0) `(Tadd0 ,(sx-nat a))
				`(Teqtr (Taddeq2 (Teqcom ,(sx-suc (- b 1))))
					(Teqtr (TaddS2 ,(sx-nat a) ,(sx-nat (- b 1)))
						(Teqtr (Tsuceq ,(sx-add a (- b 1))) ,(sx-suc (- (+ a b) 1)))))))
		(define (sx-cnumB b pb k)
			(if (= k b) pb `(Teqtr (Teqtr mEqId (Tsuceq ,(sx-cnumB b pb (- k 1)))) ,(sx-suc (- k 1)))))
		(define (sx-cnum k) (sx-cnumB 0 'mEqId k))
		# Order of small numerals
		(theorem F sxv_ltSucc ((A Q class)) #"pNat A -> pNat Q -> (paLT A (ms Q) <-> paLT A Q \/ A = Q)"
			'(exp @ ibid
				(exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
					(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr)
					(exp @ orld @ ordSuccDown an3l anllr anr))
				(eord (exp @ word_cmpLtStep anll anr)
					(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr)))))
		(theorem F sxv_step ((Q B C class) (nb #"pNat B") (e #"ms B = C"))
			#"pNat Q -> paLT Q C -> paLT Q B \/ Q = B"
			'(exp @ mpbid (sylc sxv_ltSucc anl (La1i nb)) (mpbird (La1i (ordLtCongR e)) anr)))
		(theorem F sxv_lt4 ((Q class)) #"pNat Q -> paLT Q u4 -> ((Q = mz \/ Q = u1) \/ Q = u2) \/ Q = Tb1 u1"
			'(exp @ Lmpd (sylc (sxv_step (gd1 tu1) wrW_s3) anl anr) @ eord
				(exp @ Lmpd (sylc (sxv_step tu2 wrW_s2) anll anr) @ eord
					(exp @ Lmpd (sylc (sxv_step tu1 wrW_s1) an3l anr) @ eord
						(exp @ Lmpd (sylc (sxv_step pZeroNat wrW_s0) an4l anr) @ eord
							(exp @ sylc absurd (Lsyl ordZeroLeast an5l) anr) (exp @ orld @ orld @ orld anr))
						(exp @ orld @ orld @ orrd anr)) (exp @ orld @ orrd anr)) (exp @ orrd anr)))
		(theorem F sxv_natSet ((A class)) #"pNat A -> ir_isSet A"
			(fresh '(eximi anr)))
		# Lists: congruences, and walking a literal list
		(theorem F sxv_dropCong ((L L2 J J2 class) (l set))
			#"L = L2 -> J = J2 -> (bk_drop L J l <-> bk_drop L2 J2 l)"
			(fresh '(exp @ exeqd @ exeqd @ aneq1d @ aneqd (Lsyl ir_eqeq2 anl) (Lsyl ir_eqeq2 anr))))
		(theorem F sxv_nthCong ((L L2 J J2 X X2 class))
			#"L = L2 -> J = J2 -> X = X2 -> (bk_nth L J X <-> bk_nth L2 J2 X2)"
			(fresh
				'(exp @ exp @ exeqd @ exeqd @ exeqd @ aneq1d @ aneqd (sylc sxv_dropCong anll anlr)
					(Lsyl ir_eqeq2 anr))))
		# `L` dropped `N` times is `R`
		(def F local sxv_dl ((L N R class) (dummy l set)) wff #"E. l (bk_drop L N l /\ l = R)")
		(theorem F sxv_dlCong ((L N N2 R class)) #"N = N2 -> (sxv_dl L N R <-> sxv_dl L N2 R)"
			(fresh '(exeqd @ aneq1d @ sylc sxv_dropCong (La1i mEqId) Lid)))
		(theorem F sxv_dl0 ((L class)) #"ir_isSet L -> sxv_dl L mz L"
			(fresh '(eximi (iand (bi2i bk_dropZero) Lid))))
		(theorem F sxv_dlS ((L N X R class))
			#"pNat N -> ir_isSet X -> ir_isSet R -> sxv_dl L N (ir_pair X R) -> sxv_dl L (ms N) R"
			(fresh
				'(exp @ exp @ exp @ !! ir_use m anr @ Lmpd
					(Lmpd (Lsyl anr anr) @ sylc ir_pairOpC (Lsyl anlr (Lsyl anl anl))
						(Lsyl anr (Lsyl anl anl))) @ Lcom12 @ !! eex a @ !! eex c @ Lcom12 @ exp @ Lsyl
					(!! iex c) @ iand
					(mpbird (Lsyl bk_dropSucc (Lsyl anll (Lsyl anl (Lsyl anl anl))))
						(Lsyl (!! iex m) (iand (Lsyl anl (Lsyl anr anl)) (Lsyl (!! iex a) (Lsyl anr anr)))))
					(Lsyl anlr anr))))
		(theorem F sxv_dlNth ((L N X R class))
			#"ir_isSet X -> ir_isSet R -> sxv_dl L N (ir_pair X R) -> bk_nth L N X"
			(fresh
				'(exp @ exp @ !! ir_use m anr @ Lmpd
					(Lmpd (Lsyl anr anr) @ sylc ir_pairOpC (Lsyl anll anl) (Lsyl anlr anl)) @ Lcom12 @ !! eex
					a @ !! eex c @ Lcom12 @ exp @ Lsyl (!! iex m) @ Lsyl (!! iex c) @ Lsyl (!! iex a) @ iand
					(iand (Lsyl anl (Lsyl anr anl)) (Lsyl anll anr)) (Lsyl anr anr))))
		(theorem F sxv_dlList ((L N class)) #"pNat N -> sxv_dl L N cz -> bk_list L N"
			(fresh '(exp @ iand anl @ Lsyl (eximi @ iand anl @ Lsyl (bi2i ir_emptyCz) anr) anr)))
		# `addr` of a block whose code value is a class
		(theorem F sxv_tyAddr ((bound b set) (P V S class) (f q r set))
			#"ir_isSet V -> ir_isSet S -> f = ir_fAddr V S -> (ir_opTy P f q r <-> q = cz /\ r = ir_tCode S /\ E. b ir_block V S b e. P)"
			(fresh
				'(exp @ exp @ !! ir_use v anll @ bitrd
					(sylc ir_tyAddr (Lsyl anlr anl)
						(sylc ir_eqtr (Lsyl anr anl)
							(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId)))))
					(aneq2d @ exeqd @ Lsyl ir_elCong (sylc ir_pairEq anr (La1i mEqId))))))
		# The literals of `sum`
		(theorem F sxv_c3 () #"c3 = Tb1 u1"
			(fresh (sx-cnum 3)))
		(theorem F sxv_c6 () #"c6 = Tb0 (Tb1 u1)"
			(fresh (sx-cnumB 3 'sxv_c3 6)))
		(theorem F sxv_c3Set () #"ir_isSet c3"
			'(sxv_natSet (mpbir (bNatCong sxv_c3) (gd1 tu1))))
		(theorem F sxv_c6Set () #"ir_isSet c6"
			'(sxv_natSet (mpbir (bNatCong sxv_c6) (gd0 (gd1 tu1)))))
		(define (sx-solve t)
			(mm1-lazy
				(tac-bind (sv-deref t)
					(lambda (%m1)
						(cond
							((and (pair? %m1) (equal? (car %m1) 'ir_isSet) (pair? (cdr %m1)) (pair? (car (cdr %m1))) (equal? (car (car (cdr %m1))) 'c3) (null? (cdr (car (cdr %m1)))) (null? (cdr (cdr %m1))))
								(mm1-refine 'sxv_c3Set))
							((and (pair? %m1) (equal? (car %m1) 'ir_isSet) (pair? (cdr %m1)) (pair? (car (cdr %m1))) (equal? (car (car (cdr %m1))) 'c6) (null? (cdr (car (cdr %m1)))) (null? (cdr (cdr %m1))))
								(mm1-refine 'sxv_c6Set)) (#true (sv-solve t))
							(else (mm1-error "match: no arm matches" %m1)))))))
		(define (sx-auto)
			(mm1-lazy
				(tac-bind (mm1-get-goals)
					(lambda (%m6)
						(cond ((null? %m6) (tac-return mm1-undef))
							((pair? %m6)
								(let* ((g (car %m6)) (gs (cdr %m6))) (tac-bind (tac-bind (tac-bind (mm1-get! g) (lambda (%v8) (tac-return (mm1-goal? %v8)))) (lambda (%v10) (if %v10 (tac-bind (mm1-goal-type g) (lambda (%v9) (sx-solve %v9))) (mm1-apply (mm1-efn mm1-set-goals) gs)))) (lambda (%_) (sx-auto)))))
							(else (mm1-error "match: no arm matches" %m6)))))))
		# `sv-by` with the setness of the `cS` literals of `sum`
		(define (sx-by pf)
			(mm1-lazy
				(mm1-focus
					(tac-bind (tac-bind (mm1-refine pf) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (sx-auto) mm1-refine-value)
								(lambda (%_) (tac-bind (mm1-ref! 0) (lambda (n) (tac-bind (tac-bind (tac-bind (mm1-get-mvars) (lambda (%v28) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v20) (tac-return (+ %v20 1)))) (lambda (%v21) (mm1-set! n %v21))) (lambda (%_) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v22) (tac-return (mm1-string %v22)))) (lambda (%v23) (tac-return (string-append "aux" %v23)))) (lambda (%v24) (tac-return (string->symbol %v24)))) (lambda (%v26) (tac-return (mm1-dummy %v26 (let ((%m24 v)) (cond ((mm1-mvar? %m24) (let* ((s (mm1-mvar-sort %m24))) s)) (else (error "match: no arm matches" %m24)))))))) (lambda (%v27) (mm1-set! v %v27)))))))) %v28))) mm1-refine-value) (lambda (%_) (tac-return mm1-undef))))))))))))
		(def F local sxv_B0 () class #"ir_block cz cz sx_main")
		(def F local sxv_B1 () class #"ir_block ir_n1 sx_sigL sx_loop")
		(def F local sxv_B2 () class #"ir_block ir_n2 sx_sigL sx_step")
		(def F local sxv_B3 () class #"ir_block ir_n3 sx_sigD sx_done")
		(theorem F sxv_d0 () #"sxv_dl sx_L mz sx_L"
			(mm1-proof (sx-by '(sxv_dl0 _))))
		(theorem F sxv_d1 () #"sxv_dl sx_L u1 (ir_pair sxv_B1 (ir_pair sxv_B2 (ir_pair sxv_B3 cz)))"
			(mm1-proof (sx-by '(mpbi (sxv_dlCong wrW_s0) (sxv_dlS pZeroNat _ _ sxv_d0)))))
		(theorem F sxv_d2 () #"sxv_dl sx_L u2 (ir_pair sxv_B2 (ir_pair sxv_B3 cz))"
			(mm1-proof (sx-by '(mpbi (sxv_dlCong wrW_s1) (sxv_dlS tu1 _ _ sxv_d1)))))
		(theorem F sxv_d3 () #"sxv_dl sx_L (Tb1 u1) (ir_pair sxv_B3 cz)"
			(mm1-proof (sx-by '(mpbi (sxv_dlCong wrW_s2) (sxv_dlS tu2 _ _ sxv_d2)))))
		(theorem F sxv_d4 () #"sxv_dl sx_L u4 cz"
			(mm1-proof (sx-by '(mpbi (sxv_dlCong wrW_s3) (sxv_dlS (gd1 tu1) _ _ sxv_d3)))))
		(theorem F sxv_n0 () #"bk_nth sx_L mz sxv_B0"
			(mm1-proof (sx-by '(sxv_dlNth _ _ sxv_d0))))
		(theorem F sxv_n1 () #"bk_nth sx_L u1 sxv_B1"
			(mm1-proof (sx-by '(sxv_dlNth _ _ sxv_d1))))
		(theorem F sxv_n2 () #"bk_nth sx_L u2 sxv_B2"
			(mm1-proof (sx-by '(sxv_dlNth _ _ sxv_d2))))
		(theorem F sxv_n3 () #"bk_nth sx_L (Tb1 u1) sxv_B3"
			(mm1-proof (sx-by '(sxv_dlNth _ _ sxv_d3))))
		(theorem F sxv_list () #"bk_list sx_L u4"
			'(sxv_dlList tu4 sxv_d4))
		(theorem F sxv_nb () #"bk_nb sx_L = u4"
			'(bk_listLen sxv_list))
		# The program of `sum` is the class of its four blocks
		(theorem F sxv_memE ((bound j set) (x set))
			#"E. j (word_below (bk_nb sx_L) j /\ bk_nth sx_L j x) <-> ((x = sxv_B0 \/ x = sxv_B1) \/ x = sxv_B2) \/ x = sxv_B3"
			(mm1-proof
				(let*
					((out
							(lambda (i n)
								`(syl6 ,i (exp (sylc bk_nthFun (mpbid (Lmpd (La1i mEqId) (sylc sxv_nthCong (La1i mEqId) anr)) (Lsyl anr anl)) (La1i ,n))))))
						(inn
							(lambda (k n)
								`(Lmpd (La1i ,(sx-nat k)) (eximd (exp (iand (iand (Lsyl anl anr) (mpbird (La1i (ordLtCongR sxv_nb)) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i ,(sx-lt k 4))))) (mpbird (Lmpd anl (sylc sxv_nthCong (La1i mEqId) (Lsyl anr anr))) (La1i ,n)))))))))
					(fresh
						`(ibii
							(!! eex j
								(Lmpd (sylc sxv_lt4 (Lsyl bNatCv (Lsyl anl anl)) (mpbid (La1i (ordLtCongR sxv_nb)) (Lsyl anr anl))) (eord (eord (eord ,(out '(Lsyl orl (Lsyl orl orl)) 'sxv_n0) ,(out '(Lsyl orl (Lsyl orl orr)) 'sxv_n1)) ,(out '(Lsyl orl orr) 'sxv_n2)) ,(out 'orr 'sxv_n3))))
							(eori (eori (eori ,(inn 0 'sxv_n0) ,(inn 1 'sxv_n1)) ,(inn 2 'sxv_n2))
								,(inn 3 'sxv_n3)))))))
		(theorem F sxv_mem ((x set))
			#"x ec. bk_prog sx_L <-> ((x = sxv_B0 \/ x = sxv_B1) \/ x = sxv_B2) \/ x = sxv_B3"
			(fresh
				'(bitr
					(clabE @ exeqd @ aneq2d @ Lmpd (bi2i mSetEq) (sylc sxv_nthCong (La1i mEqId) (La1i mEqId)))
					sxv_memE)))
		# `addr` of block `in` of `sum`, `in` injecting `x = B` into the disjunction of `sxv_mem`
		(define (sx-addr in) `(sv_tyI3 (ax_mp _ (ax_mp _ sxv_tyAddr)) (sv_blkIn _ _ _ (sylibr sxv_mem ,in))))
		(define (sx-c64 h) `(sv_tyI (ax_mp ,h ir_tyConst64)))
		(define sx-eq '(sv_tyI ir_tyEq64))
		(theorem F sxv_gMain () #"sv_gc (bk_prog sx_L) sx_main cz"
			(mm1-proof
				(sx-by
					(sv-op
						(sv-kop (sx-c64 'sxv_c3Set)
							(sv-op
								(sv-kop sv-c64 (sv-op (sv-kop (sx-addr '(Lsyl orl (Lsyl orl orr))) (sv-jmp (sv-arg 1 (sv-arg 2 (sv-kjmp 0)))))))))))))
		(theorem F sxv_gLoop () #"sv_gc (bk_prog sx_L) sx_loop sx_sigL"
			(mm1-proof
				(sx-by
					(sv-op
						(sv-kop sv-c64
							(sv-op
								(sv-arg 1 (sv-arg 0 (sv-kop sx-eq (sv-op (sv-kop (sx-addr 'orr) (sv-op (sv-kop (sx-addr '(Lsyl orl orr)) `(sv_gBr _ _ _ ,(sv-lk 2) ,(sv-jmp (sv-arg 5 (sv-kjmp 1))) ,(sv-jmp (sv-arg 5 (sv-arg 4 (sv-kjmp 0))))))))))))))))))
		(theorem F sxv_gStep () #"sv_gc (bk_prog sx_L) sx_step sx_sigL"
			(mm1-proof
				(sx-by
					(sv-op
						(sv-arg 1
							(sv-arg 0
								(sv-kop '(sv_tyI ir_tyAdd64) (sv-op (sv-kop sv-c64 (sv-op (sv-arg 2 (sv-arg 0 (sv-kop '(sv_tyI ir_tySub64) (sv-op (sv-kop (sx-addr '(Lsyl orl (Lsyl orl orr))) (sv-jmp (sv-arg 3 (sv-arg 1 (sv-kjmp 0)))))))))))))))))))
		(theorem F sxv_gDone () #"sv_gc (bk_prog sx_L) sx_done sx_sigD"
			(mm1-proof
				(sx-by
					(sv-op
						(sv-kop (sx-c64 'sxv_c6Set)
							(sv-op (sv-arg 1 (sv-arg 0 (sv-kop sx-eq `(sv_gExit _ ,(sv-lk 0)))))))))))
		# The listed blocks of `sum` pass the R2.3.2b type machine
		(theorem F pub sx_valid () #"ir_valid (bk_prog sx_L)"
			(mm1-proof
				(sx-by
					`(ir_validI
						(sv_elE
							(syl5 (bi1i sxv_mem)
								(eord (eord (eord ,(sv-case 'sxv_gMain) ,(sv-case 'sxv_gLoop)) ,(sv-case 'sxv_gStep)) ,(sv-case 'sxv_gDone))))))))))
