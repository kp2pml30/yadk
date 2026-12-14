# Transpiled once from R3.1.3/fe/memFacts.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fe memFacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fe memRun) F) R3.1.3/fe/memRun:)
		(only (R3.1.3 fe mem) fem-app fem-up)
		(only (R3.1.3 stage R3.1.2 fe runKit) fer-exps fer-h)
		(only (R3.1.3 yair wordConv) chain ones tpw))
	(export F fem-cj fem-k fem-core fem-mv kk16)
	(begin
		(define F (unit "R3.1.3/fe/memFacts"))
		(import-unit F R3.1.3/fe/memRun:F)
		# The world after a store: the stored octet at its address, the other octets, the heap shape and all tables
		(def F fem_tsame ((w d set) (dummy j x set)) wff
			#"A. j A. x (state_table d j x <-> state_table w j x)")
		(theorem F fem_updMem ((bound h e k v m set) (w d set))
			#"store_update word_V c64 c8 w h e k v d -> E. m state_mem w h m"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m0 @ !! eex m2 @ !! eex g2 @ Lsyl
					(!! put m (exp @ mpbird (Lsyl state_memCongM anl) anr)) (sylc state_memFrom an4l an3lr))))
		(def F fem_core ((w d set) (E B class) (dummy b e h m n set)) wff
			#"E. h E. e E. b E. m E. n (h = fe_hM /\ e = E /\ b = B /\ state_mem w h m /\ state_mem d h n /\ yOctet n e b /\ fem_away e m n /\ fem_new e b m n /\ fem_tsame w d)")
		(theorem F fem_stCore ((w d set) (E B class))
			#"fe_st w E B d -> pNat E -> paLT E word_mod64 -> pNat B -> paLT B word_mod8 -> fem_core w d E B"
			(fresh
				(begin (define num '(Lsyl anl an5l)) (define upd '(Lsyl anr an5l))
					(define hM '(Lsyl anll an4lr)) (define eE '(Lsyl anlr an4lr))
					(define bB '(Lsyl anr an4lr)) (define we (list 'cv_wLit 'an3lr 'anllr eE))
					(define w8 (list 'sylibr 'word_W8 (list 'cv_bLit 'anlr 'anr bB)))
					(define (up p n) (fem-up p n))
					`(!! eex h
						(!! eex e
							(!! eex b
								(imp (Lcom12 (!! eex k (exp (exp (exp (exp (exp (Lmpd (Lsyl fem_updMem ,upd) (Lcom12 (!! eex m (Lcom12 (exp (Lmpd ,(fem-app 'fem_upMem (list (up upd 1) 'anr (up we 1) (up num 1) (up w8 1))) (Lcom12 (!! eex n (Lcom12 (exp (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (iand (iand (iand (iand (iand ,(up hM 2) ,(up eE 2)) ,(up bB 2)) (Lsyl anr anl)) (Lsyl an3l anr)) (Lsyl anllr anr)) (Lsyl anlr anr)) (Lsyl anr anr)) (!! iald j (!! iald x (Lsyl store_tableFrame ,(up upd 2))))))))))))))))))))))))))))))))))
		# conjunct `i` of a left-nested conjunction of `n`
		(define (fem-cj i n) (if (= i 1) (fem-up 'Lid (- n 1)) (fem-up 'anr (- n i))))
		# conjunct `i` of the `fem_core` body, the last conjunct of the context
		(define (fem-k i) (list 'Lsyl (fem-cj i 9) 'anr))
		# unpack `fem_core` given by `pf`, continue with `body` in the context extended by its body
		(define (fem-core pf body)
			(list 'Lmpd pf
				(list 'Lcom12
					(list '!! 'eex 'h
						(list '!! 'eex 'e
							(list '!! 'eex 'b
								(list '!! 'eex 'm (list '!! 'eex 'n (list 'Lcom12 (list 'exp body))))))))))
		# The stored octet is at its address
		(theorem F pub fe_stHb ((w d set) (E B class))
			#"fe_st w E B d -> pNat E -> paLT E word_mod64 -> pNat B -> paLT B word_mod8 -> fe_hb d E B"
			(fresh
				`(exp @ exp @ exp @ exp
					,(fem-core (fem-app 'fem_stCore '(an4l an3lr anllr anlr anr))
						(list 'Lsyl 'iex
							(list 'Lsyl 'iex
								(list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand (list 'iand (list 'iand (list 'iand (fem-k 1) (fem-k 5)) (fem-k 2)) (fem-k 3)) (list 'cv_bLit '(Lsyl anlr anl) '(Lsyl anr anl) (fem-k 3))) (fem-k 6))))))))))
		# A `fe_hb` witness `h2 m2 q2 b2` moved from memory `mm` (core conjunct `km`) to core memory `tgt` (conjunct
		# `kt`) with `away` relating them, then re-packed; context `((C /\ core) /\ hb)`, `ne` proves `~ J = E` in `C`
		(define (fem-mv ne km kt fwd) (define (k i) (list 'Lsyl (fem-k i) 'anl))
			(define (x i) (list 'Lsyl (fem-cj i 6) 'anr))
			(define hh (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'ir_eqtr (x 1) (list 'Lsyl 'ir_eqcom (k 1)))))
			(define mm
				(list 'sylc 'store_memUnique (list 'mpbid (list 'Lsyl 'state_memCongH hh) (x 2)) (k km)))
			(define oc (list 'mpbid (list 'Lsyl 'octetCongH mm) (x 6)))
			(define neq
				(list 'mtd (fem-up ne 1)
					(list 'exp
						(list 'sylc 'ir_eqtr (list 'Lsyl 'ir_eqcom (list 'Lsyl (x 3) 'anl))
							(list 'sylc 'ir_eqtr '(Lsyl (bi2i mSetEq) anr) (list 'Lsyl (k 2) 'anl))))))
			(define aw (list 'Lmpd neq (list 'Lsyl '(!! eal b2) (list 'Lsyl '(!! eal q2) (k 7)))))
			(list 'Lcom12
				(list '!! 'eex 'h2
					(list '!! 'eex 'm2
						(list '!! 'eex 'q2
							(list '!! 'eex 'b2
								(list 'Lcom12 (list 'exp (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand (list 'iand (list 'iand (list 'iand (k 1) (k kt)) (x 3)) (x 4)) (x 5)) (list (if (mm1-truthy fwd) 'mpbid 'mpbird) aw oc))))))))))))))
		# Octets away from the stored address are unchanged
		(theorem F pub fe_stAway ((w d set) (E B J Y class))
			#"fe_st w E B d -> pNat E -> paLT E word_mod64 -> pNat B -> paLT B word_mod8 -> ~ J = E -> (fe_hb d J Y <-> fe_hb w J Y)"
			(fresh
				`(exp @ exp @ exp @ exp @ exp
					,(fem-core (fem-app 'fem_stCore '(an5l an4lr an3lr anllr anlr))
						(list 'ibid (fem-mv '(Lsyl anr anl) 5 4 #true) (fem-mv '(Lsyl anr anl) 4 5 #false))))))
		# A store into the prefix keeps the heap an octet graph on exactly the prefix
		(theorem F pub fe_stHeap ((w d set) (Z E B class))
			#"fe_st w E B d -> fe_heap Z w -> pNat E -> paLT E Z -> ws_w64 Z -> pNat B -> paLT B word_mod8 -> fe_heap Z d"
			(fresh
				(begin (define (k i n) (fem-up (fem-k i) n))
					(define (x i n) (fem-up (list 'Lsyl (fem-cj i 4) 'anr) n))
					(define (c p n) (fem-up p (+ n 1))) (define le64 '(cv_trD an4lr an3lr (Lsyl anr anllr)))
					(define hh
						(list 'Lsyl '(bi1i mSetEq)
							(list 'sylc 'ir_eqtr (x 1 0) (list 'Lsyl 'ir_eqcom (k 1 1)))))
					(define m3m
						(list 'sylc 'store_memUnique (list 'mpbid (list 'Lsyl 'state_memCongH hh) (x 2 0))
							(k 4 1)))
					(define els
						(list '!! 'iald 't
							(list 'exp
								(list 'Lmpd (list 'Lmpd 'anr (list 'Lsyl '(!! eal t) (k 8 2))) (list 'eord (list 'exp (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand 'anr (list 'cv_bLit (c 'an4lr 3) (c 'an3lr 3) (k 2 3))) (list 'cv_bLit (c 'anlr 3) (c 'anr 3) (k 3 3)))))) (list 'exp (list 'Lmpd (list 'mpbird (list 'Lsyl 'elemEq2 (fem-up m3m 2)) 'anr) (list 'Lsyl '(!! eal t) (x 3 2)))))))))
					(define all
						(list '!! 'iald 'q
							(list 'exp
								(list 'casesda (list 'Lsyl '(!! put c (exp (mpbird (Lsyl fem_octCongB anl) anr))) (list 'mpbird '(Lsyl octetCongQ anr) (k 6 3))) (list 'Lmpd (list 'Lmpd '(Lsyl anr anl) (list 'Lsyl '(!! eal q) (x 4 2))) (list '!! 'eximd 'c (list 'exp (list 'mpbird (list 'Lmpd '(Lsyl anr anl) (list 'Lsyl '(!! eal c) (list 'Lsyl '(!! eal q) (k 7 4)))) (list 'mpbid (list 'Lsyl 'octetCongH (fem-up m3m 3)) 'anr)))))))))
					`(exp
						(exp
							(exp
								(exp (exp (exp ,(fem-core (fem-app 'fem_stCore (list 'an6l 'an4lr le64 'anlr 'anr)) (list 'Lmpd '(Lsyl an5lr anl) (list 'Lcom12 (list '!! 'eex 'h3 (list '!! 'eex 'm3 (list 'Lcom12 (list 'exp (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand (list 'iand (k 1 1) (k 5 1)) els) all)))))))))))))))))))
		# A store leaves every table cell unchanged; a table write leaves the memory bank unchanged
		(theorem F fem_tsCell ((bound h i x set) (w d set))
			#"fem_tsame w d -> (table_cell d h i x <-> table_cell w h i x)"
			(fresh '(!! exeqd t @ aneq1d @ Lsyl (!! eal t) @ Lsyl (!! eal h) Lid)))
		(theorem F fem_tsCells ((V P H E class) (w d set))
			#"fem_tsame w d -> (fe_cells V P H E d <-> fe_cells V P H E w)"
			(fresh '(!! exeqd h @ !! exeqd t @ aneq2d @ !! aleqd i @ imeq2d @ !! exeqd x @ aneq1d fem_tsCell)))
		(theorem F fem_tsFull ((V P class) (w d set)) #"fem_tsame w d -> (fe_full V P d <-> fe_full V P w)"
			'(aneqd
				(aneqd
					(aneqd
						(aneqd
							(aneqd (aneqd (aneqd (aneqd fem_tsCells fem_tsCells) fem_tsCells) fem_tsCells)
								fem_tsCells) fem_tsCells) fem_tsCells) fem_tsCells) fem_tsCells))
		(theorem F fem_tsCl ((w d set) (H I X class)) #"fem_tsame w d -> (fe_cl d H I X <-> fe_cl w H I X)"
			(fresh '(!! exeqd h @ !! exeqd i @ !! exeqd x @ aneq2d fem_tsCell)))
		(theorem F fem_tsBud ((V B class) (w d set)) #"fem_tsame w d -> (fe_budget V B d <-> fe_budget V B w)"
			(fresh '(!! exeqd h @ !! exeqd i @ aneq2d @ !! aleqd x @ imeq1d fem_tsCell)))
		(theorem F fem_stTs ((w d set) (E B class))
			#"fe_st w E B d -> pNat E -> paLT E word_mod64 -> pNat B -> paLT B word_mod8 -> fem_tsame w d"
			(fresh
				`(exp @ exp @ exp @ exp
					,(fem-core (fem-app 'fem_stCore '(an4l an3lr anllr anlr anr)) (fem-k 9)))))
		(theorem F pub fe_stTables ((P B2 class) (w d set) (E B H I X class))
			#"fe_st w E B d -> pNat E -> paLT E word_mod64 -> pNat B -> paLT B word_mod8 -> (fe_full word_V P d <-> fe_full word_V P w) /\ (fe_budget word_V B2 d <-> fe_budget word_V B2 w) /\ (fe_cl d H I X <-> fe_cl w H I X)"
			`(exp @ exp @ exp @ exp @ Lsyl (iand (iand fem_tsFull fem_tsBud) fem_tsCl)
				,(fem-app 'fem_stTs '(an4l an3lr anllr anlr anr))))
		(def F fem_msame ((w d set) (dummy j x set)) wff #"A. j A. x (state_mem d j x <-> state_mem w j x)")
		(theorem F fem_upMs ((w d set) (H I X class)) #"fe_up w H I X d -> fem_msame w d"
			(fresh '(!! eex h @ !! eex i @ !! eex x @ !! iald j @ !! iald y @ Lsyl table_memoryFrame anr)))
		(theorem F fem_msHeap ((Z class) (w d set)) #"fem_msame w d -> (fe_heap Z d <-> fe_heap Z w)"
			(fresh
				'(!! exeqd h @ !! exeqd m @ aneq1d @ aneq1d @ aneq2d @ Lsyl (!! eal m) @ Lsyl (!! eal h) Lid)))
		(theorem F fem_msHb ((w d set) (Q B class)) #"fem_msame w d -> (fe_hb d Q B <-> fe_hb w Q B)"
			(fresh
				'(!! exeqd h @ !! exeqd m @ !! exeqd q @ !! exeqd b @ aneq1d @ aneq1d @ aneq1d @ aneq1d @
					aneq2d @ Lsyl (!! eal m) @ Lsyl (!! eal h) Lid)))
		(theorem F pub fe_upHeap ((w d set) (H I X Z class))
			#"fe_up w H I X d -> (fe_heap Z d <-> fe_heap Z w)"
			'(Lsyl fem_msHeap fem_upMs))
		(theorem F pub fe_upHb ((w d set) (H I X Q B class))
			#"fe_up w H I X d -> (fe_hb d Q B <-> fe_hb w Q B)"
			'(Lsyl fem_msHb fem_upMs))
		# Store 257, reload 1: the octet stored for the i32 257 is 1
		(theorem F fem_hbCongB ((w set) (Q B B2 class)) #"B = B2 -> (fe_hb w Q B <-> fe_hb w Q B2)"
			(fresh '(exeqd @ exeqd @ exeqd @ exeqd @ aneq1d @ aneq1d @ aneq2d @ Lsyl ir_eqeq2 Lid)))
		(theorem F fem_rem257 () #"ws_rem (Tb1 u80) word_mod8 = Tb1 mz"
			'(ws_remOf word_mod8Nat word_tcOneNat word_tc257Rem))
		(theorem F pub fe_stReload ((w d set) (E class))
			#"fe_st w E (ws_rem (Tb1 u80) word_mod8) d -> pNat E -> paLT E word_mod64 -> fe_hb d E (Tb1 mz)"
			`(exp @ exp @ mpbid (La1i (ax_mp fem_rem257 fem_hbCongB))
				,(fem-app 'fe_stHb
					(list 'anll 'anlr 'anr '(La1i (mpbir (ax_mp fem_rem257 bNatCong) word_tcOneNat))
						'(La1i (mpbir (ax_mp fem_rem257 word_ltCongL) word_tcOneLt))))))
		# A load at `0xffffffff + 1` traps: the sum is `2^32`, never below a size of at most `2^32`
		(theorem F fem_notLt ((A B class)) #"pNat A -> pNat B -> paLT B (ms A) -> ~ paLT A B"
			'(exp @ exp @ mtd (Lsyl ordIrrefl anlr) @ exp @ Lmpd (sylc ordSuccBound (Lsyl anll anl) anr) @
				eord (exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl anr (Lsyl anl anl)))
				(exp @ Lmpd anr @ Lmpd (Lsyl anr (Lsyl anl anl)) @ Lsyl ordTrans (Lsyl anlr (Lsyl anl anl)))))
		(theorem F fem_c1w32 () #"ws_w32 c1"
			(fresh
				'(iani word_tag1Nat
					(ordTrans word_tag1Nat word_bound1w1 (ordTrans word_mod1Nat word_bound2w8 cv_m8K)))))
		(theorem F fem_maxSum () #"pAdd conv_i32max c1 = u100000000"
			(begin `(Teqtr (Taddeq2 fe_c1Ms) (Teqtr (Tadd12 cv_nMax) ,(ones 32)))))
		(theorem F pub fe_rLoadWrap ((P Cv SP FP CP U Z R SP1 Xw class) (c o w set))
			#"fe_blk P Cv fe_S0 (fe_tLoad c1 Z R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> ws_isSet R -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 Xw -> pMul conv_i32max u100000000 = Xw -> ws_w64 Z -> paLT Z (ms u100000000) -> (yRun (ir_den word_V P) c o <-> fe_exit word_V c1 o)"
			(begin (define (h k) (fer-h k 11))
				(fer-exps 11
					(fem-app 'fe_rLoadMiss
						(list (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) '(La1i cv_nMax)
							'(La1i cv_ltMax) '(La1i fem_c1w32) '(La1i fem_maxSum) (h 9)
							(list 'Lmpd (h 10)
								(list 'Lmpd (list 'Lsyl 'anl (h 9)) '(La1i (fem_notLt tu100000000)))))))))
		# Store 257, reload: the load at the stored address pushes the i32 1
		(theorem F pub fe_rReload ((P Cv SP FP CP U Off Z R SP1 Xw X E class) (c o w d set) (bound d2 set))
			#"fe_st w E (ws_rem (Tb1 u80) word_mod8) d -> fe_blk P Cv fe_S0 (fe_tLoad Off Z R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U d -> fe_regs SP FP CP U -> fe_full word_V P d -> ws_isSet R -> fe_has P R fe_S0 -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl d fe_hOS SP1 Xw -> pMul X u100000000 = Xw -> pNat X -> paLT X u100000000 -> ws_w32 Off -> pAdd X Off = E -> ws_w64 Z -> paLT E Z -> (yRun (ir_den word_V P) c o <-> E. d2 (fe_up d fe_hOS SP1 (pMul (Tb1 mz) u100000000) d2 /\ fe_go o (fe_cfg R SP FP CP U d2)))"
			(begin (define (h k) (fer-h k 18))
				(define ew
					(fem-app 'fem_w32add
						(list (h 12) (h 13) (list 'Lsyl 'anl (h 14)) (list 'Lsyl 'anr (h 14)) (h 15))))
				(fer-exps 18
					(fem-app 'fe_rLoadHit
						(list (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12)
							(h 13) (h 14) (h 15) (h 16) (h 17)
							(fem-app 'fe_stReload (list (h 0) (list 'Lsyl 'anl ew) (list 'Lsyl 'anr ew)))
							'(La1i mEqId))))))
		# The size literal `Z` is a 64-bit word; for a valid module it is `65536 * pages <= 2^32`
		(theorem F pub fe_hzW ((M class)) #"ws_w64 (fe_hz M)"
			'(cases (sylc fem_w64Eq (Lsyl Teqcom ws_ifT) Lid)
				(sylc fem_w64Eq (Lsyl Teqcom ws_ifF) (La1i (ax_mp fer_w64z (ax_mp fe_czMz fem_w64Eq))))))
		(define (kk16 i)
			(if (= i 0) '(Teqtr (Tmuleq2 Tb10) (Tmul12 tu10000))
				`(cv_mulDbl tu10000 ,(tpw (- i 1)) ,(kk16 (- i 1)))))
		(theorem F fem_kk16 () #"pMul u10000 u10000 = u100000000"
			(kk16 16))
		(theorem F fem_zeroK16 () #"paLT mz u10000"
			(chain 'pZeroNat 'word_bound0w1 1 16))
		(theorem F fem_pageLt ((G wff) (A class) (na #"G -> pNat A") (le #"G -> paLT A (ms u10000)"))
			#"G -> paLT (pMul A u10000) (ms u100000000)"
			'(Lmpd (sylc ordSuccBound na le) @ eord
				(exp @ mpbird
					(Lsyl word_ltCongL @ mEqTrd
						(Lsyl Tmuleq1 @ mpbid (sylc pPeano2 (anwl na) (La1i tu10000)) anr) (La1i fem_kk16))
					(La1i (ordLtSuccSelf tu100000000)))
				(exp @ Lmpd (La1i (ordLtSuccSelf tu100000000)) @ Lmpd
					(mpbid (Lsyl ordLtCongR (La1i fem_kk16))
						(cv_mulMonoD (anwl na) (La1i tu10000) (La1i fem_zeroK16)
							(mpbid (sylc ordSucc (anwl na) (La1i tu10000)) anr))) @ Lsyl ordTrans
					(sylc pMulNat (anwl na) (La1i tu10000)))))
		(theorem F pub fe_hzLe ((M class))
			#"ws_valid M -> pNat (ws_pages M) -> fe_hz M = ws_memSize M /\ paLT (ws_memSize M) (ms u100000000)"
			(fresh
				(begin (define lt '(fem_pageLt anr (Lsyl an3lr anl)))
					(define w64
						(list 'iand '(sylc pMulNat anr (La1i tu10000))
							(list 'Lmpd '(La1i (ordSuccBound tu100000000 cv_kM))
								(list 'eord (list 'exp (list 'mpbid '(Lsyl ordLtCongR anr) (list 'anwl lt))) (list 'exp (list 'Lmpd 'anr (list 'Lmpd (list 'anwl lt) '(Lsyl ordTrans (sylc pMulNat (Lsyl anr anl) (La1i tu10000))))))))))
					`(exp (iand (Lsyl ws_ifT ,w64) ,lt)))))))
