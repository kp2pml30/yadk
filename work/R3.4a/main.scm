# Transpiled once from R3.4a/main.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a term) F) R3.4a/term:)
		(prefix (only (R3.1.2 fg bnd) F) R3.1.2/fg/bnd:)
		(prefix (only (R3.2.3 bk bkScong) bkSc-tab) bkScong:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc)
		(only (R3.1.2 fe valid) fev-by)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe)
		(only (R3.4a inv) r34t-L r34t-S r34t-jC r34t-jD r34t-jH r34t-jR r34t-jS r34t-oLB r34t-oPI r34t-r1 r34t-r2 r34t-r3 r34t-rA)
		(only (R3.4a step) r34t-cong))
	(export F r34t-oNL r34t-FI r34t-O r34t-J r34t-cons r34t-hH)
	(begin
		(define F (unit "R3.4a/main"))
		(import-unit F R3.4a/term:F)
		(import-unit F R3.1.2/fg/bnd:F)
		# The stopped state satisfies the invariant
		(theorem F r34t_doneCong ((M Xc Yc class)) #"Xc = Yc -> (r34_done M Xc <-> r34_done M Yc)"
			(mm1-proof (r34t-cong bkScong:bkSc-tab 'r34_done 1)))
		(theorem F r34t_finInv ((M D class))
			#"ws_valid M -> fg_deep M D -> r34t_inv M (r34_fin M) /\ r34_done M (r34_fin M)"
			(fresh
				'(exp @ Lmpd (sylc r34_halt anl anr) @ !! opsElim z @ !! opsElim n @ !! opsElim s @ exp @ iand
					(mpbird
						(Lsyl r34t_invCong
							(Lmpd (Lsyl anr anr) (Lmpd (Lsyl anlr anr) (Lsyl r34t_fin (Lsyl anll anr)))))
						(Lmpd (Lsyl anlr anr) (Lsyl r34t_runInv (Lsyl anll anr))))
					(mpbird
						(Lsyl r34t_doneCong
							(Lmpd (Lsyl anr anr) (Lmpd (Lsyl anlr anr) (Lsyl r34t_fin (Lsyl anll anr)))))
						(Lsyl anr anr)))))
		# Separation: reachable codes are no helper code values
		(theorem F r34t_elOf ((A B class) (c set)) #"c = A -> c ec. B -> A e. B"
			(fresh
				'(exp @ !! put x @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl anr))
					(mpbird (Lsyl ws_elCong anl) (Lsyl anr anr)))))
		(theorem F r34t_sepC ((M D class) (c set))
			#"ws_valid M -> fg_deep M D -> c ec. fe_sub M -> ((~ c = fe_aEntry /\ ~ c = fe_aZf) /\ ~ c = fe_aCp) /\ ~ c = fe_aRet"
			(fresh
				(begin (define SEP '(sylc r34_sep (Lsyl anl anl) (Lsyl anr anl)))
					(define (P s)
						(list 'mtd (list 'Lsyl s SEP) '(exp (Lmpd (Lsyl anr anl) (Lsyl r34t_elOf anr)))))
					(list 'exp
						(list 'exp
							(list 'iand (list 'iand (list 'iand (P 'an3l) (P 'anllr)) (P 'anlr)) (P 'anr)))))))
		(theorem F r34t_swCz ((B W D class)) #"W = cz -> r34t_sw B W D -> r34_seen B D"
			(fresh '(exp @ Lsyl (eori Lid (!! eex j (absurd r34t_nthCz))) (mpbid (Lsyl r34t_swCongW anl) anr))))
		# A seen reachable code has its block listed
		(theorem F r34t_seenBlk ((bound j set) (M D B class) (c set))
			#"ws_valid M -> fg_deep M D -> r34t_clsAll M B -> c ec. fe_sub M -> r34_seen B c -> E. j bk_nth B j (r34_blk M c)"
			(fresh
				(begin (define SEPC (r34t-L 2 '(Lmpd anlr (sylc r34t_sepC an4l an3lr))))
					(define NB '(mpbird (Lsyl bkS_LnthCongX anr) (Lsyl anr anl)))
					(define CLSb
						(list 'Lmpd NB (list 'Lsyl '(!! eal bb) (list 'Lsyl '(!! eal j1) (r34t-L 2 'anllr)))))
					(define HC '(La1i (r34t_hCode ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
					(define (H sel nsel)
						(list 'exp
							(list 'sylc 'absurd (list 'Lsyl nsel (r34t-L 1 SEPC))
								(list 'Lmpd '(mEqTrd (Lsyl ir_eqcom (Lsyl anr anl)) anr) (list 'Lsyl sel HC)))))
					(define CEQ
						'(Lsyl anl
							(Lmpd (mEqTrd (Lsyl ir_eqcom (Lsyl anr anl)) anrr)
								(La1i (ir_pairInjC ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet) ir_setIsSet (ir_pairIsSet r34t_S0S r34t_tmplS))))))
					(define NTHc
						(list 'mpbird
							(list 'Lsyl 'bkS_LnthCongX
								(list 'mEqTrd (list 'Lsyl 'r34t_blkEq CEQ) '(Lsyl ir_eqcom anrr)))
							(r34t-L 1 NB)))
					(define BLK
						(list '!! 'opsElim 'c4
							(list 'exp
								(list '!! 'put 'j (list 'exp (list 'mpbird '(Lsyl bkS_LnthCongJ (Lsyl (bi2i mSetEq) anl)) (list 'Lsyl NTHc 'anr)))))))
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lmpd 'anr (list '!! 'opsElim 'j1 (list '!! 'opsElim 's1 (list '!! 'opsElim 't1 (list 'exp (list '!! 'ir_use 'bb '(La1i (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))) (list 'Lmpd CLSb (list 'eord (list 'eord (list 'eord (H 'anll 'anllr) (H 'anlr 'anlr)) (H 'anr 'anr)) BLK)))))))))))))))
		# Function bodies beyond the function count are empty code
		(theorem F r34t_fstMz () #"ws_fst mz = mz"
			(fresh
				'(!! ax_gen x @ ibii (Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_fstAt))
					(absurd mNoBits))))
		(theorem F r34t_sndMz () #"ws_snd mz = mz"
			(fresh
				'(!! ax_gen x @ ibii (Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_sndAt))
					(absurd mNoBits))))
		(theorem F r34t_bodyMz () #"ws_body mz = mz"
			'(mEqTr (ws_fstEq @ mEqTr (ws_sndEq @ mEqTr (ws_sndEq r34t_sndMz) r34t_sndMz) r34t_sndMz)
				r34t_fstMz))
		(theorem F r34t_setBodyEq ((A B class)) #"A = B -> fe_set (ws_body A) = fe_set (ws_body B)"
			(mm1-proof (tac-bind (ws-cc '(fe_set (ws_body A)) 'A) (lambda (%v1) (fresh %v1)))))
		(theorem F r34t_setBodyMz () #"fe_set (ws_body mz) = mz"
			(fresh '(mEqTr (ws_ifT (fev_isEq (ir_eqcom r34t_bodyMz) fev_mzS)) r34t_bodyMz)))
		(theorem F r34t_atNone ((S class) (i set) (bound b set)) #"~ E. b bytes_at S i b -> ws_at S i = mz"
			(fresh
				'(Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ binthd
					(ax_mp
						(Lsyl (!! eex j (!! eximi b (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) anll)) anlr)))
							(bi1i (!! ws_atAt j b))) con3) (La1i mNoBits))))
		(theorem F r34t_rootI ((M class) (i set))
			#"ws_valid M -> ~ word_below (ws_len (ws_funcs M)) i -> fe_set (ws_body (fe_fn M i)) = mz"
			(fresh
				'(exp @ mEqTrd
					(Lsyl r34t_setBodyEq @ Lsyl r34t_atNone @ Lmpd (Lsyl anlr anl) @ !! opsElim n @ exp @ !!
						nexd b @ mtd (Lsyl anr anl) @ exp @ mpbird
						(aneq2d (Lsyl ordLtCongR (Lsyl ws_lenOf (Lsyl anr anl))))
						(Lsyl anl (sylc seq_bound (Lsyl anr anl) anr))) (La1i r34t_setBodyMz))))
		# Every reachable code has its block listed: the codes of the closed set `y` with a listed block form a closed set
		(define (r34t-oNL o) (r34t-S 'anlr (r34t-S 'anrr o)))
		(theorem F r34t_cover ((bound j set) (M D class) (c set))
			#"ws_valid M -> fg_deep M D -> c ec. fe_sub M -> E. j bk_nth (r34_B (r34_fin M)) j (r34_blk M c)"
			(mm1-proof
				(tac-bind
					(let ((VA 'an4l))
						(let ((DE 'an3lr))
							(let ((CIN 'anllr))
								(let ((CY 'anlr)) (let ((H 'anr)) (let ((GET '(!! get z (bi1d (bieqd elemEq (aneqd elemEq (aneqd ws_elCong (!! exeqd j (Lsyl bkS_LnthCongX (Lsyl r34t_blkEq (Lsyl (bi2i mSetEq) Lid))))))))))) (let ((FI '(sylc r34t_finInv an4l an3lr))) (let ((INV (list 'Lsyl 'anl FI))) (let ((DONE (list 'Lsyl 'anr FI))) (let ((O (list 'Lsyl 'anl (list 'Lsyl 'anr INV)))) (let ((J (list 'Lsyl 'anr (list 'Lsyl 'anr INV)))) (let ((WCZ (list 'Lsyl 'anl DONE))) (let ((NLT (list 'Lsyl 'anr DONE))) (let ((IFEQ (list 'Lmpd (list 'sylc 'bkS_Ltri '(La1i r34t_lenNat) (r34t-oPI O)) (list 'eord (list 'eord 'idd (list 'exp (list 'sylc 'absurd (list 'Lsyl NLT 'anl) 'anr))) (list 'exp (list 'sylc 'absurd (list 'Lsyl (r34t-oNL O) 'anl) 'anr)))))) (let ((R (r34t-jR J))) (letrec ((K (lambda (sel) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-call sel R) (lambda (%v5) (tac-return (r34t-L 2 %v5)))) (lambda (%v6) (tac-return (list 'mpbird '(Lsyl r34t_swCongD anr) %v6)))) (lambda (%v7) (tac-return (list 'exp %v7)))))))) (let ((YES (list 'mpbird '(Lsyl r34t_swCongD (Lsyl anr anl)) (list 'Lmpd (list 'mpbird (list 'aneq2d (list 'Lsyl 'ordLtCongR (r34t-L 3 IFEQ))) 'anr) (list 'Lsyl '(!! eal i) (r34t-L 3 (r34t-rA R))))))) (let ((NO (list 'mpbird (list 'Lsyl 'r34t_swCongD (list 'mEqTrd '(Lsyl anr anl) (list 'Lmpd 'anr (list 'Lsyl 'r34t_rootI (r34t-L 3 VA))))) (r34t-L 3 (r34t-r2 R))))) (let ((KI (list '!! 'opsElim 'i (list 'exp (list 'casesd (list 'exp YES) (list 'exp NO)))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (K r34t-r1) (lambda (%v8) (tac-bind (K r34t-r2) (lambda (%v9) (tac-return (list 'eord %v8 %v9)))))) (lambda (%v10) (tac-bind (K r34t-r3) (lambda (%v11) (tac-return (list 'eord %v10 %v11)))))) (lambda (%v12) (tac-return (list 'eord %v12 KI)))) (lambda (%v13) (tac-return (list 'Lmpd 'anr %v13)))) (lambda (SW1) (letrec ((BLKOF (lambda (n seen dsub) (list 'Lmpd seen (list 'Lmpd dsub (list 'Lmpd (r34t-L n (r34t-jC J)) (list 'sylc 'r34t_seenBlk (r34t-L n VA) (r34t-L n DE)))))))) (let ((DSUB1 '(Lsyl fev_subRoot anr))) (let ((BLK1 (BLKOF 1 (list 'Lmpd SW1 (list 'Lsyl 'r34t_swCz (r34t-L 1 WCZ))) DSUB1))) (let ((DY1 (list 'Lmpd 'anr (list 'Lsyl '(!! eal d) (list 'Lsyl 'anl (r34t-L 1 CY)))))) (let ((PART1 (list '!! 'iald 'd (list 'exp (list 'mpbird (list 'Lsyl GET (r34t-L 1 H)) (list 'iand DY1 (list 'iand DSUB1 BLK1))))))) (let ((CPH (list 'Lmpd 'anlr (list 'bi1d (list 'Lsyl GET (r34t-L 2 H)))))) (let ((CSUB (list 'Lsyl 'anrl CPH))) (let ((DY2 (list 'Lmpd 'anr (list 'Lmpd (list 'Lsyl 'anl CPH) (list 'Lsyl '(!! eal d) (list 'Lsyl '(!! eal c2) (list 'Lsyl 'anr (r34t-L 2 CY)))))))) (let ((DSUB2 (list 'Lmpd 'anr (list 'Lsyl 'fev_subSucc CSUB)))) (let ((SEPc (list 'Lmpd CSUB (list 'sylc 'r34t_sepC (r34t-L 2 VA) (r34t-L 2 DE))))) (let ((SW2 (list 'Lmpd 'anr (list 'Lmpd (list 'Lsyl 'anr SEPc) (list 'Lmpd (list 'Lsyl 'anlr SEPc) (list 'Lmpd (list 'Lsyl 'anllr SEPc) (list 'Lmpd (list 'Lsyl 'anrr CPH) (list 'Lsyl '(!! eal d) (list 'Lsyl '(!! eal c2) (r34t-L 2 (r34t-jS J))))))))))) (let ((BLK2 (BLKOF 2 (list 'Lmpd SW2 (list 'Lsyl 'r34t_swCz (r34t-L 2 WCZ))) DSUB2))) (let ((PART2 (list '!! 'iald 'c2 (list '!! 'iald 'd (list 'exp (list 'exp (list 'mpbird (list 'Lsyl GET (r34t-L 2 H)) (list 'iand DY2 (list 'iand DSUB2 BLK2))))))))) (let ((CX (list 'Lmpd (list 'iand PART1 PART2) (list 'Lsyl '(!! eal X) (list 'Lsyl '(bi1i fev_subAt) CIN))))) (let ((FINAL (list 'Lsyl 'anrr (list 'Lmpd CX (list 'bi1d (list 'Lsyl GET H)))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-formula #"z ec. fe_sub M /\ E. j bk_nth (r34_B (r34_fin M)) j (r34_blk M z)") (lambda (%v14) (tac-return (list '! 'separate 'y 'X 'z %v14)))) (lambda (%v15) (tac-return (list 'La1i %v15)))) (lambda (%v16) (tac-return (list 'Lmpd %v16 (list '!! 'opsElim 'X (list 'exp FINAL)))))) (lambda (%v17) (tac-return (list 'exp %v17)))) (lambda (%v18) (tac-return (list '!! 'opsElim 'y %v18)))) (lambda (%v19) (tac-return (list 'Lmpd '(Lsyl fg_bndAll anll) %v19)))) (lambda (%v20) (tac-return (list 'exp %v20)))) (lambda (%v21) (tac-return (list 'exp %v21))))))))))))))))))))))))))))))))))))))))
					(lambda (%v22) (fresh %v22)))))
		# The block list: the entry before the emitted blocks
		(theorem F r34t_entS ((M class)) #"ir_isSet (r34_entry M)"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_atIs ((L N X class)) #"bk_nth L N X -> bk_at L N = X"
			(fresh
				'(!! eex l1 @ !! eex r1 @ !! eex x1 @ mEqTrd
					(Lsyl bkS_nthAt (Lmpd anr (Lmpd (La1i mEqId) (Lsyl bkS_LnthI anll)))) anlr)))
		(theorem F pub r34_block0 ((M class)) #"bk_at (r34_blocks M) mz = r34_entry M"
			'(r34t_atIs (r34t_nthHead r34t_entS r34t_fstS)))
		(define r34t-FI '(sylc r34t_finInv anl anr))
		(define r34t-O (list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anl r34t-FI))))
		(define r34t-J (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anl r34t-FI))))
		(theorem F r34t_blList ((M D class))
			#"ws_valid M -> fg_deep M D -> bk_list (r34_blocks M) (ms (bk_len (r34_B (r34_fin M))))"
			(fresh (list 'exp (list 'Lsyl '(r34t_listCons r34t_entS r34t_fstS) (r34t-oLB r34t-O)))))
		(theorem F pub r34_list ((M D class))
			#"ws_valid M -> fg_deep M D -> bk_list (r34_blocks M) (bk_nb (r34_blocks M)) /\ paLT mz (bk_nb (r34_blocks M))"
			(fresh
				(list 'exp
					(list 'iand '(Lsyl r34t_listSelf (sylc r34t_blList anl anr))
						(list 'mpbird '(Lsyl ordLtCongR (Lsyl bkS_listLen (sylc r34t_blList anl anr)))
							(list 'Lsyl 'bkS_NzLtS (list 'Lsyl 'anl (r34t-oLB r34t-O))))))))
		(theorem F r34t_below ((M D class) (j set) (X class))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_blocks M) j X -> word_below (bk_nb (r34_blocks M)) j"
			'(exp @ exp @ iand (Lsyl bkS_Tfin (Lsyl bkS_snthNat anr))
				(Lmpd anr (Lsyl r34t_nthLt (Lsyl r34t_listSelf (Lsyl (sylc r34t_blList anl anr) anl))))))
		(theorem F r34t_atFin ((bound j set) (M D Y J class))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_blocks M) J Y -> E. j (word_below (bk_nb (r34_blocks M)) j /\ bk_at (r34_blocks M) j = Y)"
			(fresh
				(begin
					(define NTHj
						'(mpbird (Lsyl bkS_LnthCongJ (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)))
							(Lsyl anr (Lsyl anl anr)))) (define G '(Lsyl anl (Lsyl anl anr)))
					`(exp
						(exp
							(!! ir_use m (Lsyl ws_natSet (Lsyl bkS_snthNat anr))
								(!! put j (exp (iand (Lmpd ,NTHj (sylc r34t_below (Lsyl anl ,G) (Lsyl anr ,G))) (Lsyl r34t_atIs ,NTHj))))))))))
		(theorem F r34t_atFinK ((bound k set) (M D Y J class))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_blocks M) J Y -> E. k (word_below (bk_nb (r34_blocks M)) k /\ bk_at (r34_blocks M) k = Y)"
			(fresh
				(begin
					(define NTHj
						'(mpbird (Lsyl bkS_LnthCongJ (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)))
							(Lsyl anr (Lsyl anl anr)))) (define G '(Lsyl anl (Lsyl anl anr)))
					`(exp
						(exp
							(!! ir_use m (Lsyl ws_natSet (Lsyl bkS_snthNat anr))
								(!! put k (exp (iand (Lmpd ,NTHj (sylc r34t_below (Lsyl anl ,G) (Lsyl anr ,G))) (Lsyl r34t_atIs ,NTHj))))))))))
		# Listed blocks are blocks of the program
		(theorem F r34t_clsCong ((M Xc Yc class)) #"Xc = Yc -> (r34t_cls M Xc <-> r34t_cls M Yc)"
			(mm1-proof (r34t-cong bkScong:bkSc-tab 'r34t_cls 1)))
		(theorem F r34t_clsExR ((M B class) (x set) (bound k set))
			#"r34t_clsAll M B -> E. k bk_nth B k x -> r34t_cls M x"
			(fresh
				'(Lcom12 @ !! eex k @ Lcom12 @ Lsyl
					(!! get x0
						(bi1d
							(imeqd (Lsyl bkS_LnthCongX (Lsyl (bi2i mSetEq) Lid))
								(Lsyl r34t_clsCong (Lsyl (bi2i mSetEq) Lid))))) (!! eal k))))
		(theorem F r34t_inProg ((M D J class) (y set))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_blocks M) J y -> y ec. fe_prog M"
			(fresh
				(begin (define (P d) (list 'Lsyl '(bi2i fev_progAt) d)) (define (I d) (list 'La1i (P d)))
					(define Z (list 'exp (list 'Lsyl (P '(Lsyl orl (Lsyl orl (Lsyl orl orr)))) 'anrr)))
					(define S
						(list 'exp
							(list 'Lmpd
								(list 'sylc 'r34t_clsExR (r34t-L 2 (r34t-jC r34t-J)) '(Lsyl (!! eximi k anrr) anr))
								(list 'eord (list 'eord (list 'eord (I '(Lsyl orl (Lsyl orl orr))) (I '(Lsyl orl orr))) (I 'orr)) (I '(Lsyl orl (Lsyl orl (Lsyl orl orl))))))))
					(list 'exp
						(list 'exp
							(list 'Lmpd
								(list 'Lmpd 'anr '(sylc r34t_nthPair (La1i r34t_entS) (La1i r34t_fstS)))
								(list 'eord Z S)))))))
		(theorem F pub r34_atProg ((M D class) (j set))
			#"ws_valid M -> fg_deep M D -> word_below (bk_nb (r34_blocks M)) j -> bk_at (r34_blocks M) j e. fe_prog M"
			(fresh
				'(exp @ exp @ Lmpd
					(Lmpd (Lsyl anr anr)
						(Lmpd (Lsyl indNatCv (Lsyl anl anr))
							(Lsyl bkS_listNth (Lsyl r34t_listSelf (Lsyl (sylc r34t_blList anl anr) anl))))) @
					!! opsElim x @ exp @ sylc r34t_elOf (Lsyl ir_eqcom (Lsyl r34t_atIs anr))
					(Lmpd anr (sylc r34t_inProg (Lsyl anll anl) (Lsyl anlr anl))))))
		(theorem F r34t_inBL ((M D J class) (y set))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_blocks M) J y -> y ec. bk_prog (r34_blocks M)"
			(fresh
				'(exp @ exp @ !! ir_use m (Lsyl ws_natSet (Lsyl bkS_snthNat anr)) @ Lsyl (bi2i bkS_fprogEl) @
					Lsyl (!! iex m) @ iand
					(Lmpd (mpbird (Lsyl bkS_LnthCongJ anr) (Lsyl anr anl))
						(sylc r34t_below (Lsyl anll anl) (Lsyl anlr anl)))
					(mpbird (Lsyl bkS_LnthCongJ anr) (Lsyl anr anl)))))
		# From `bk_nth` of the emitted blocks to the block list, from the helper part of `r34t_J` at context depth `n`
		(define r34t-cons '(r34t_nthCons r34t_entS r34t_fstS))
		(define (r34t-hH n sel) (list 'Lsyl sel (r34t-L n (r34t-jH r34t-J))))
		(theorem F pub r34_prog ((M D class))
			#"ws_valid M -> fg_deep M D -> bk_prog (r34_blocks M) = fe_prog M"
			(fresh
				(begin (define (INB nth) (list 'Lmpd nth '(sylc r34t_inBL anll anlr)))
					(define (INB2 nth) (list 'Lmpd nth '(sylc r34t_inBL (Lsyl anll anl) (Lsyl anlr anl))))
					(define C
						(list '!! 'opsElim 'c
							(list 'exp
								(list 'Lmpd '(Lmpd (Lsyl anl anr) (sylc r34t_cover anll anlr)) (list '!! 'opsElim 'j (list 'exp (INB2 (list 'mpbird '(Lsyl bkS_LnthCongX (Lsyl anrr anl)) (list 'Lsyl r34t-cons 'anr)))))))))
					(define E
						(list 'exp
							(INB '(mpbird (Lsyl bkS_LnthCongX anr) (La1i (r34t_nthHead r34t_entS r34t_fstS))))))
					(define (H sel)
						(list 'exp
							(list 'Lmpd (r34t-hH 1 sel)
								(list '!! 'opsElim 'j (list 'exp (INB2 (list 'mpbird '(Lsyl bkS_LnthCongX (Lsyl anr anl)) (list 'Lsyl r34t-cons 'anr))))))))
					(list 'exp
						(list '!! 'iald 'y
							(list 'ibid
								'(syl5 (bi1i bkS_fprogEl) (!! opsElim i (exp (Lmpd (Lsyl anr anr) (sylc r34t_inProg anll anlr)))))
								(list 'syl5 '(bi1i fev_progAt) (list 'eord (list 'eord (list 'eord (list 'eord C E) (H 'anll)) (H 'anlr)) (H 'anr)))))))))
		(theorem F r34t_succD ((c d e set)) #"d = e -> fe_succ c d -> fe_succ c e"
			(fresh
				(begin (define (E o) (list 'exp (list 'Lsyl o '(sylc ir_eqtr3 (Lsyl anl anl) anr))))
					(list 'exp
						(list 'Lsyl '(bi2i r34_succIff)
							(list 'Lmpd '(Lsyl (bi1i r34_succIff) anr)
								(list 'eord (list 'eord (list 'eord (E '(Lsyl orl (Lsyl orl orl))) (E '(Lsyl orl (Lsyl orl orr)))) (E '(Lsyl orl orr))) (E 'orr))))))))
		(theorem F r34t_subSuccR ((M class) (c d set)) #"c ec. fe_sub M -> fe_succ c d -> d ec. fe_sub M"
			(fresh
				'(exp @ !! ir_use c1 (La1i ir_setIsSet) @ !! ir_use d1 (La1i ir_setIsSet) @ mpbid
					(Lsyl ws_elCong (Lsyl (bi1i mSetEq) anr)) @ Lmpd
					(mpbird (Lsyl r34t_succCong (Lsyl anr anl))
						(Lmpd (Lsyl anr (Lsyl anl anl)) (Lsyl r34t_succD (Lsyl ir_eqcom anr))))
					(Lsyl fev_subSucc
						(mpbird (Lsyl ws_elCong (Lsyl (bi1i mSetEq) (Lsyl anr anl))) (Lsyl anl (Lsyl anl anl)))))))
		(theorem F pub r34_subIn ((M D class) (c set) (bound j set))
			#"ws_valid M -> fg_deep M D -> c ec. fe_sub M -> E. j (word_below (bk_nb (r34_blocks M)) j /\ bk_at (r34_blocks M) j = r34_blk M c)"
			(fresh
				(list 'exp
					(list 'exp
						(list 'Lmpd '(Lmpd anr (sylc r34t_cover anll anlr))
							(list '!! 'opsElim 'j0
								(list 'exp (list 'Lmpd (list 'Lsyl r34t-cons 'anr) '(sylc r34t_atFin (Lsyl anll anl) (Lsyl anlr anl))))))))))
		(theorem F pub r34_closed ((M D class) (c d set) (bound k set))
			#"ws_valid M -> fg_deep M D -> c ec. fe_sub M -> fe_succ c d -> E. k (word_below (bk_nb (r34_blocks M)) k /\ bk_at (r34_blocks M) k = r34_blk M d)"
			(fresh
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'Lmpd
								'(Lmpd (Lmpd anr (Lsyl r34t_subSuccR anlr)) (sylc r34t_cover an3l anllr))
								(list '!! 'opsElim 'j0 (list 'exp (list 'Lmpd (list 'Lsyl r34t-cons 'anr) '(sylc r34t_atFinK (Lsyl an3l anl) (Lsyl anllr anl)))))))))))
		(theorem F pub r34_helpers ((M D class) (bound j set))
			#"ws_valid M -> fg_deep M D -> E. j (word_below (bk_nb (r34_blocks M)) j /\ bk_at (r34_blocks M) j = ir_block fe_aZf fe_sZf fe_tZf) /\ E. j (word_below (bk_nb (r34_blocks M)) j /\ bk_at (r34_blocks M) j = ir_block fe_aCp fe_sCp fe_tCp) /\ E. j (word_below (bk_nb (r34_blocks M)) j /\ bk_at (r34_blocks M) j = ir_block fe_aRet fe_S0 fe_tHRet)"
			(fresh
				(begin
					(define (H sel)
						(list 'Lmpd (r34t-hH 0 sel)
							(list '!! 'opsElim 'j0
								(list 'exp (list 'Lmpd (list 'Lsyl r34t-cons 'anr) '(sylc r34t_atFin anll anlr))))))
					(list 'exp (list 'iand (list 'iand (H 'anll) (H 'anlr)) (H 'anr))))))
		(theorem F r34t_lookFin ((M D J class) (v s b0 y set) (bound j b set))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_blocks M) J y -> y = ir_block v s b0 -> E. j E. b (word_below (bk_nb (r34_blocks M)) j /\ bk_at (r34_blocks M) j = ir_block v s b)"
			(fresh
				'(exp @ exp @ exp @ Lmpd
					(Lmpd (Lsyl anr anl) (sylc r34t_atFin (Lsyl anll anl) (Lsyl anlr anl))) @ !! eximd j @ exp
					@ !! put b @ exp @ iand (Lsyl anl (Lsyl anr anr))
					(mEqTrd (Lsyl anr (Lsyl anr anr))
						(mEqTrd (Lsyl anr (Lsyl anl anr))
							(sylc ir_pairEq (La1i mEqId)
								(sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl)))))))))
		(theorem F pub r34_lookup ((M D class) (v s set) (bound j b set))
			#"ws_valid M -> fg_deep M D -> E. b ir_block v s b e. fe_prog M -> E. j E. b (word_below (bk_nb (r34_blocks M)) j /\ bk_at (r34_blocks M) j = ir_block v s b)"
			(fresh
				(begin
					(define (FIN n nth)
						(list 'Lmpd (r34t-L n '(Lsyl anl anr))
							(list 'Lmpd nth
								(list 'sylc 'r34t_lookFin (r34t-L n '(Lsyl anll anl)) (r34t-L n '(Lsyl anlr anl))))))
					(define C
						(list '!! 'opsElim 'c
							(list 'exp
								(list 'Lmpd (list 'Lmpd '(Lsyl anl anr) (list 'sylc 'r34t_cover (r34t-L 1 '(Lsyl anll anl)) (r34t-L 1 '(Lsyl anlr anl)))) (list '!! 'opsElim 'j0 (list 'exp (FIN 2 (list 'mpbird '(Lsyl bkS_LnthCongX (Lsyl anrr anl)) (list 'Lsyl r34t-cons 'anr)))))))))
					(define E
						(list 'exp
							(FIN 1
								'(mpbird (Lsyl bkS_LnthCongX anr) (La1i (r34t_nthHead r34t_entS r34t_fstS))))))
					(define (H sel)
						(list 'exp
							(list 'Lmpd (list 'Lsyl sel (r34t-L 3 (r34t-jH r34t-J)))
								(list '!! 'opsElim 'j0 (list 'exp (FIN 2 (list 'mpbird '(Lsyl bkS_LnthCongX (Lsyl anr anl)) (list 'Lsyl r34t-cons 'anr))))))))
					(define ALPHA
						'(!! eex b
							(!! put b0
								(exp (mpbird (Lsyl (!! exeqd x (aneq1d (Lsyl ir_eqeq2 (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) Lid)))))) anl) anr)))))
					(list 'exp
						(list 'exp
							(list 'Lmpd (list 'Lsyl ALPHA 'anr)
								(list '!! 'opsElim 'b0 (list '!! 'opsElim 'x (list 'exp (list 'Lmpd '(Lsyl (bi1i fev_progAt) (Lsyl anr anr)) (list 'eord (list 'eord (list 'eord (list 'eord C E) (H 'anll)) (H 'anlr)) (H 'anr))))))))))))
		# Code values: listed blocks have set parts; the entry code value is no emitted one
		(theorem F r34t_aEntS () #"ir_isSet fe_aEntry"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_entPS ((M class)) #"ir_isSet (ir_pair fe_S0 (ws_if (ws_fits M) fe_tInvoke fe_tTrap))"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_sZfS () #"ir_isSet fe_sZf"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_tZfS () #"ir_isSet fe_tZf"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_sCpS () #"ir_isSet fe_sCp"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_tCpS () #"ir_isSet fe_tCp"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_tHRetS () #"ir_isSet fe_tHRet"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_neEZ () #"~ fe_aEntry = fe_aZf"
			`(mt (Lsyl anr (ir_pairInjC ir_czIsSet ir_czIsSet ir_czIsSet ir_n1IsSet)) ,(ir_numNe 0 1)))
		(theorem F r34t_neEC () #"~ fe_aEntry = fe_aCp"
			`(mt (Lsyl anr (ir_pairInjC ir_czIsSet ir_czIsSet ir_czIsSet ir_n2IsSet)) ,(ir_numNe 0 2)))
		(theorem F r34t_neER () #"~ fe_aEntry = fe_aRet"
			`(mt (Lsyl anr (ir_pairInjC ir_czIsSet ir_czIsSet ir_czIsSet ir_n3IsSet)) ,(ir_numNe 0 3)))
		(theorem F r34t_blkSet ((V S T class) (x set) (bound c s t set))
			#"ir_isSet V -> ir_isSet S -> ir_isSet T -> x = ir_block V S T -> E. c E. s E. t x = ir_block c s t"
			(fresh
				(begin (define (C6 x) (list 'Lsyl x '(Lsyl anr (Lsyl anr anr))))
					(define VC
						(list 'mEqTrd (list 'Lsyl 'ir_eqcom (C6 '(Lsyl anr (Lsyl anl anl))))
							'(Lsyl ir_eqcom (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))))))
					(define SS
						(list 'mEqTrd (list 'Lsyl 'ir_eqcom (C6 '(Lsyl anr anl)))
							'(Lsyl ir_eqcom (Lsyl (bi2i mSetEq) (Lsyl anl anr)))))
					(define TT
						(list 'mEqTrd (list 'Lsyl 'ir_eqcom (C6 'anr))
							'(Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl))))
					`(exp
						(exp
							(exp
								(!! ir_use c1 an3l (!! ir_use s1 (Lsyl anllr anl) (!! ir_use t1 (Lsyl anlr (Lsyl anl anl)) (!! put c (exp (!! put s (exp (!! put t (exp (mEqTrd ,(C6 '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (sylc ir_pairEq ,VC (sylc ir_pairEq ,SS ,TT))))))))))))))))))
		(theorem F r34t_blkForm ((M D K class) (x set) (bound c s t set))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_B (r34_fin M)) K x -> E. c E. s E. t x = ir_block c s t"
			(fresh
				(begin
					(define (H a b d)
						(list 'exp
							(list 'Lmpd 'anr
								(list 'Lmpd (list 'La1i d) (list 'sylc 'r34t_blkSet (list 'La1i a) (list 'La1i b))))))
					(define B
						'(!! opsElim c4
							(exp
								(Lmpd anrr (Lmpd (La1i r34t_tmplS) (sylc r34t_blkSet (La1i ir_setIsSet) (La1i r34t_S0S)))))))
					(list 'exp
						(list 'exp
							(list '!! 'ir_use 'm '(Lsyl ws_natSet (Lsyl bkS_snthNat anr))
								(list 'Lmpd (list 'Lmpd (list 'Lsyl '(!! iex m) '(mpbird (Lsyl bkS_LnthCongJ anr) (Lsyl anr anl))) (list 'Lsyl 'r34t_clsExR (r34t-L 2 (r34t-jC r34t-J)))) (list 'eord (list 'eord (list 'eord (H 'r34t_aZfS 'r34t_sZfS 'r34t_tZfS) (H 'r34t_aCpS 'r34t_sCpS 'r34t_tCpS)) (H 'r34t_aRetS 'r34t_S0S 'r34t_tHRetS)) B))))))))
		(theorem F r34t_codeNotE ((M D K class) (x set))
			#"ws_valid M -> fg_deep M D -> bk_nth (r34_B (r34_fin M)) K x -> ~ bk_fst x = fe_aEntry"
			(fresh
				(begin
					(define (H a pS ne)
						(list 'exp
							(list 'mtd (list 'La1i ne)
								(list 'exp (list 'sylc 'ir_eqtr3 (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl anr anl)) (list 'La1i (list 'r34t_ffst a pS))) 'anr)))))
					(define SEPC
						'(Lmpd (Lsyl anl anr)
							(sylc r34t_sepC (Lsyl anll (Lsyl anl anl)) (Lsyl anlr (Lsyl anl anl)))))
					(define B
						(list '!! 'opsElim 'c4
							(list 'exp
								(list 'mtd (list 'Lsyl 'an3l SEPC) (list 'exp (list 'sylc 'ir_eqtr3 (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl anrr anl)) '(La1i (r34t_ffst ir_setIsSet (ir_pairIsSet r34t_S0S r34t_tmplS)))) 'anr))))))
					(list 'exp
						(list 'exp
							(list '!! 'ir_use 'm '(Lsyl ws_natSet (Lsyl bkS_snthNat anr))
								(list 'Lmpd (list 'Lmpd (list 'Lsyl '(!! iex m) '(mpbird (Lsyl bkS_LnthCongJ anr) (Lsyl anr anl))) (list 'Lsyl 'r34t_clsExR (r34t-L 2 (r34t-jC r34t-J)))) (list 'eord (list 'eord (list 'eord (H 'r34t_aZfS 'r34t_sZfTS '(mt ir_eqcom r34t_neEZ)) (H 'r34t_aCpS 'r34t_sCpTS '(mt ir_eqcom r34t_neEC))) (H 'r34t_aRetS 'r34t_sRetTS '(mt ir_eqcom r34t_neER))) B))))))))
		(theorem F pub r34_distinct ((M D class) (bound i j set))
			#"ws_valid M -> fg_deep M D -> A. i A. j (word_below (bk_nb (r34_blocks M)) i -> word_below (bk_nb (r34_blocks M)) j -> bk_bv (r34_blocks M) i = bk_bv (r34_blocks M) j -> i = j)"
			(fresh
				(begin (define VA0 '(Lsyl anl an3l)) (define DE0 '(Lsyl anr an3l))
					(define LIST0 (list 'Lsyl 'r34t_listSelf (list 'sylc 'r34t_blList VA0 DE0)))
					(define (EX wb lst)
						(list 'Lmpd (list 'Lsyl 'anr wb)
							(list 'Lmpd (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wb))
								(list 'Lsyl 'bkS_listNth lst))))
					(define CEQ2
						(list 'mEqTrd '(Lsyl ir_eqcom (Lsyl bkS_ffstCong (Lsyl r34t_atIs anlr)))
							(list 'mEqTrd (r34t-L 2 'anr) '(Lsyl bkS_ffstCong (Lsyl r34t_atIs anr)))))
					(define PXI '(Lmpd anlr (sylc r34t_nthPair (La1i r34t_entS) (La1i r34t_fstS))))
					(define PXJ '(Lmpd anr (sylc r34t_nthPair (La1i r34t_entS) (La1i r34t_fstS))))
					(define VA4 (r34t-L 4 VA0)) (define DE4 (r34t-L 4 DE0)) (define CEQ4 (r34t-L 2 CEQ2))
					(define ENTF '(La1i (r34t_ffst r34t_aEntS r34t_entPS)))
					(define (NOTE nth) (list 'Lmpd nth (list 'sylc 'r34t_codeNotE VA4 DE4)))
					(define ZZ '(exp (sylc ir_eqtr4 (Lsyl anrl anl) anrl)))
					(define ZS
						(list '!! 'opsElim 'k2
							(list 'exp
								(list 'sylc 'absurd (NOTE '(Lsyl anrr anr)) (list 'mEqTrd (list 'Lsyl 'ir_eqcom CEQ4) (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl anrr anl)) ENTF))))))
					(define SZ
						(list 'exp
							(list 'sylc 'absurd (NOTE '(Lsyl anrr (Lsyl anr anl)))
								(list 'mEqTrd CEQ4 (list 'mEqTrd '(Lsyl bkS_ffstCong anrr) ENTF)))))
					(define NI4 '(Lsyl anrr (Lsyl anr anl))) (define NJ4 '(Lsyl anrr anr))
					(define FI (list 'Lmpd NI4 (list 'sylc 'r34t_blkForm VA4 DE4)))
					(define FJ (list 'Lmpd NJ4 (list 'sylc 'r34t_blkForm VA4 DE4)))
					(define FSTS '(La1i (r34t_ffst ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
					(define FC (list 'mEqTrd '(Lsyl bkS_ffstCong anlr) FSTS))
					(define FC2 (list 'mEqTrd '(Lsyl bkS_ffstCong anr) FSTS))
					(define C2C
						(list 'mEqTrd (list 'Lsyl 'ir_eqcom FC2)
							(list 'mEqTrd (list 'Lsyl 'ir_eqcom (r34t-L 2 CEQ4)) FC)))
					(define N1 (list 'mpbid '(Lsyl bkS_LnthCongX anlr) (r34t-L 2 NI4)))
					(define N2
						(list 'mpbid
							(list 'Lsyl 'bkS_LnthCongX
								(list 'mEqTrd 'anr (list 'sylc 'ir_pairEq C2C '(La1i mEqId)))) (r34t-L 2 NJ4)))
					(define DIST6 (r34t-L 6 (list 'Lsyl (r34t-jD r34t-J) 'an3l)))
					(define KK
						(list 'Lmpd N2
							(list 'Lmpd N1
								(list 'Lsyl '(!! eal t2) (list 'Lsyl '(!! eal s2) (list 'Lsyl '(!! eal t) (list 'Lsyl '(!! eal s) (list 'Lsyl '(!! eal c) (list 'Lsyl '(!! eal k2) (list 'Lsyl '(!! eal k1) DIST6))))))))))
					(define SS6
						(list 'mEqTrd (r34t-L 2 '(Lsyl anrl (Lsyl anr anl)))
							(list 'mEqTrd (list 'Lsyl 'Tsuceq KK)
								(list 'Lsyl 'ir_eqcom (r34t-L 2 '(Lsyl anrl anr))))))
					(define SS
						(list '!! 'opsElim 'k2
							(list 'exp
								(list 'Lmpd FI (list '!! 'opsElim 'c (list '!! 'opsElim 's (list '!! 'opsElim 't (list 'exp (list 'Lmpd (r34t-L 1 FJ) (list '!! 'opsElim 'c2 (list '!! 'opsElim 's2 (list '!! 'opsElim 't2 (list 'exp SS6)))))))))))))
					(define BODY2
						(list 'Lmpd PXI
							(list 'eord (list 'exp (list 'Lmpd (r34t-L 1 PXJ) (list 'eord ZZ ZS)))
								(list '!! 'opsElim 'k1 (list 'exp (list 'Lmpd (r34t-L 1 PXJ) (list 'eord SZ SS)))))))
					(list 'exp
						(list '!! 'iald 'i
							(list '!! 'iald 'j
								(list 'exp (list 'exp (list 'exp (list 'Lmpd (EX 'anllr LIST0) (list '!! 'opsElim 'xi (list 'exp (list 'Lmpd (EX (r34t-L 1 'anlr) (r34t-L 1 LIST0)) (list '!! 'opsElim 'xj (list 'exp BODY2)))))))))))))))))
