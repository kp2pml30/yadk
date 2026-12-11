# Transpiled once from R3.1.2/fg/run2d.mm1 at 2b1af38; this is the source
(define-library (R3.1.2 fg run2d)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.2 fg run2c) F) R3.1.2/fg/run2c:)
		(prefix (only (R3.1.2 fe xblocks) F) R3.1.2/fe/xblocks:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.1.2 fe runKit) fer-mkpool)
		(only (R3.1.2 fe xblocks) fex-iset)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe))
	(export F fgr-pfresh fgr-helpers fgr-hs fgr-hg fgr-hb fgr-hpos fgr-ne fgr-cases fgr-cases%m fgr-blkH fgr-inj fgr-subA fgr-subH)
	(begin
		(define F (unit "R3.1.2/fg/run2d"))
		(import-unit F R3.1.2/fg/run2c:F)
		(import-unit F R3.1.2/fe/xblocks:F)
		# Blocks of `fe_prog M`
		(theorem F fgr_bTrap () #"ir_isSet fe_tTrap"
			(mm1-proof (fex-iset 'fe_tTrap)))
		(theorem F fgr_bEntry ((M class)) #"ir_isSet (ws_if (ws_fits M) fe_tInvoke fe_tTrap)"
			'(fev_ifS fex_bEntry fgr_bTrap))
		(lisp-step F (tac-return (mm1-set-stack-limit 100000)))
		# `fresh` with set dummies cycling through a pool: MMB allows 55 bound variables, the binders here are local
		(define (fgr-pfresh pf)
			(mm1-lazy
				(tac-bind (mm1-refine pf)
					(lambda (%_)
						(let ((pool (fer-mkpool 24)))
							(tac-bind (mm1-ref! 0)
								(lambda (n) (tac-bind (mm1-get-mvars) (lambda (%v22) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v12) (tac-return (+ %v12 1)))) (lambda (%v13) (mm1-set! n %v13))) (lambda (%_) (tac-bind (let ((%m13 v)) (cond ((mm1-mvar? %m13) (let* ((s (mm1-mvar-sort %m13))) (if (mm1-equal? s 'set) (tac-bind (tac-bind (mm1-get! n) (lambda (%v15) (tac-return (modulo %v15 24)))) (lambda (%v16) (tac-return (nth %v16 pool)))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v17) (tac-return (mm1-string %v17)))) (lambda (%v18) (tac-return (string-append "auz" %v18)))) (lambda (%v19) (tac-return (string->symbol %v19)))) (lambda (%v20) (tac-return (mm1-dummy %v20 s))))))) (else (mm1-error "match: no arm matches" %m13)))) (lambda (%v21) (mm1-set! v %v21)))))))) %v22))))))))))
		(theorem F fgr_tmplEq ((M A B class)) #"A = B -> fe_tmpl M A = fe_tmpl M B"
			(mm1-proof (tac-bind (ws-cc '(fe_tmpl M A) 'A) (lambda (%v23) (fgr-pfresh %v23)))))
		(theorem F fgr_blkEqI ((V1 Q1 B1 V2 Q2 B2 class))
			#"ir_isSet V1 -> ir_isSet Q1 -> ir_isSet B1 -> ir_isSet V2 -> ir_isSet Q2 -> ir_isSet B2 -> ir_block V1 Q1 B1 = ir_block V2 Q2 B2 -> V1 = V2 /\ (Q1 = Q2 /\ B1 = B2)"
			(begin
				(define p1
					'(Lmpd anr
						(Lmpd (sylc ir_pairIsSet (Lsyl anr anll) (Lsyl anr anl))
							(Lmpd (Lsyl anr an3l)
								(Lmpd (sylc ir_pairIsSet (Lsyl anr an5l) (Lsyl anr an4l)) (Lsyl ir_pairInjC an6l))))))
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (list 'iand (list 'Lsyl 'anl p1) (list 'Lmpd (list 'Lsyl 'anr p1) '(Lmpd (Lsyl anr anl) (Lmpd (Lsyl anr anll) (Lmpd (Lsyl anr an4l) (Lsyl ir_pairInjC (Lsyl anr an5l)))))))))))))))
		# A code list (empty or a pair) is no helper code value
		(theorem F fgr_notPair ((C D class))
			#"C = mz \/ C = ws_pr (ws_fst C) (ws_snd C) -> ~ C = ir_pair cz D"
			(fresh
				'(Lmpd Lid @ eord
					(exp @ mtd (La1i (ir_pairNeCz ir_czIsSet)) @ exp @ sylc Teqtr3 anr (Lsyl anr anl))
					(exp @ mtd (La1i (fex_prNeIr ir_czIsSet)) @ exp @ sylc Teqtr3 (Lsyl anr anl) anr))))
		# Helper blocks: code value, its setness, signature, body, and the position in `fev_progAt`
		(define fgr-helpers
			(list (list 'fe_aEntry 'ir_n1IsSet 'fex_gS0 'fgr_bEntry '(Lsyl orl (Lsyl orl (Lsyl orl orr))))
				(list 'fe_aZf 'ir_n2IsSet 'fex_gZf 'fex_bZf '(Lsyl orl (Lsyl orl orr)))
				(list 'fe_aCp 'ir_n3IsSet 'fex_gCp 'fex_bCp '(Lsyl orl orr))
				(list 'fe_aRet 'ir_n4IsSet 'fex_gS0 'fex_bHRet 'orr)))
		(define (fgr-hs j) (nth 1 (nth (- j 1) fgr-helpers)))
		(define (fgr-hg j) (nth 2 (nth (- j 1) fgr-helpers)))
		(define (fgr-hb j) (nth 3 (nth (- j 1) fgr-helpers)))
		(define (fgr-hpos j) (nth 4 (nth (- j 1) fgr-helpers)))
		(define (fgr-ne j k) (ir_numNe j k))
		# The four helper cases of `fev_progAt` (context `K /\ y = block`), each by `(f j eq)` with `eq` the block equation
		(define (fgr-cases acc f j)
			(if (> j 4) acc
				(fgr-cases (list 'eord acc (list 'exp (f j '(sylc Teqtr3 (Lsyl anrl anl) anr)))) f (+ j 1))))
		(define (fgr-cases%m acc f j)
			(mm1-lazy
				(if (> j 4) (tac-return acc)
					(tac-bind
						(tac-bind
							(tac-bind (mm1-call f j '(sylc Teqtr3 (Lsyl anrl anl) anr))
								(lambda (%v24) (tac-return (list 'exp %v24))))
							(lambda (%v25) (tac-return (list 'eord acc %v25))))
						(lambda (%v26) (fgr-cases%m %v26 f (+ j 1)))))))
		# The block of a helper `i`, when its code value is not reachable
		(define (fgr-blkH i)
			(mm1-lazy
				(letrec
					((inj
							(lambda (j eq)
								(list 'Lsyl (list 'fex_blkEq (fgr-hs i) 'ir_setIsSet 'ir_setIsSet (fgr-hs j) (fgr-hg j) (fgr-hb j)) eq))))
					(let
						((caseA
								(list 'Lcom12 (list '!! 'eex 'c (list 'Lcom12 (list 'exp (list 'sylc 'absurd '(Lsyl anll anl) (list 'Lsyl '(!! iex c) (list 'iand (list 'Lsyl 'ir_eqcom (list 'Lsyl 'anl (list 'Lsyl (list 'fex_blkEq (fgr-hs i) 'ir_setIsSet 'ir_setIsSet 'ir_setIsSet 'fex_gS0 'fev_tmplS) '(sylc Teqtr3 (Lsyl anrl anl) anrr)))) 'anrl)))))))))
						(letrec
							((caseH (lambda (j eq) (if (= j i) (list 'Lsyl 'anr (inj j eq)) (list 'Lsyl (list 'ax_mp (fgr-ne i j) 'absurd) (list 'Lsyl 'anl (inj j eq)))))))
							(fresh
								(list '!! 'iald 'q (list '!! 'iald 'b (list 'ibid (list 'exp (list '!! 'opsUse 'y 'anr (list 'Lmpd '(Lsyl (bi1i fev_progAt) anrr) (fgr-cases caseA caseH 1)))) (list 'exp (list '!! 'fgr_elI 'x (list 'La1i (list 'ir_pairIsSet (fgr-hs i) '(ir_pairIsSet ir_setIsSet ir_setIsSet))) (list 'exp (list 'Lsyl '(bi2i fev_progAt) (list 'Lsyl (fgr-hpos i) '(mEqTrd anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl anrl anl) (Lsyl anrr anl))))))))))))))))))
		(theorem F fgr_blkEntry ((M class))
			#"~ fe_aEntry e. fe_sub M -> fe_blk (fe_prog M) fe_aEntry fe_S0 (ws_if (ws_fits M) fe_tInvoke fe_tTrap)"
			(mm1-proof (fgr-blkH 1)))
		(theorem F fgr_blkZf ((M class)) #"~ fe_aZf e. fe_sub M -> fe_blk (fe_prog M) fe_aZf fe_sZf fe_tZf"
			(mm1-proof (fgr-blkH 2)))
		(theorem F fgr_blkCp ((M class)) #"~ fe_aCp e. fe_sub M -> fe_blk (fe_prog M) fe_aCp fe_sCp fe_tCp"
			(mm1-proof (fgr-blkH 3)))
		(theorem F fgr_blkRet ((M class))
			#"~ fe_aRet e. fe_sub M -> fe_blk (fe_prog M) fe_aRet fe_S0 fe_tHRet"
			(mm1-proof (fgr-blkH 4)))
		(theorem F fg_hasSub ((M C class)) #"C e. fe_sub M -> fe_has (fe_prog M) C fe_S0"
			(fresh
				'(!! opsUse c Lid @ Lmpd (Lsyl fev_blkSub anrr) @ !! eximd b @ exp @ mpbid
					(Lsyl ir_catElCong (sylc ir_pairEq (Lsyl anrl anl) (La1i mEqId))) anr)))
		(theorem F fg_hasZf ((M class)) #"fe_has (fe_prog M) fe_aZf fe_sZf"
			(fresh '(!! fev_bZf b)))
		(theorem F fg_hasCp ((M class)) #"fe_has (fe_prog M) fe_aCp fe_sCp"
			(fresh '(!! fev_bCp b)))
		(theorem F fg_hasRet ((M class)) #"fe_has (fe_prog M) fe_aRet fe_S0"
			(fresh '(!! fev_bARet b)))
		# The block of a reachable code list (empty or a pair, so no helper code value)
		# `V1 = V2 /\ (Q1 = Q2 /\ B1 = B2)` from the block equation `eq`, `sC` the setness of `C` and the other setness proofs
		(define (fgr-inj sC s2 s3 s4 eq)
			(list 'Lmpd eq
				(list 'Lmpd (list 'La1i s4)
					(list 'Lmpd (list 'La1i s3)
						(list 'Lmpd (list 'La1i s2)
							(list 'Lmpd '(La1i ir_setIsSet)
								(list 'Lmpd '(La1i ir_setIsSet) (list 'Lsyl 'fgr_blkEqI sC))))))))
		(define (fgr-subA)
			(begin
				(define e
					(fgr-inj '(Lsyl fgr_elSet (Lsyl anl (Lsyl anll anl))) 'ir_setIsSet 'fex_gS0 'fev_tmplS
						'(sylc Teqtr3 (Lsyl anrl anl) anrr)))
				(list 'Lcom12
					(list '!! 'eex 'c
						(list 'Lcom12
							(list 'exp
								(list 'iand (list 'Lsyl 'anl (list 'Lsyl 'anr e)) (list 'mEqTrd (list 'Lsyl 'anr (list 'Lsyl 'anr e)) (list 'Lsyl 'fgr_tmplEq (list 'Lsyl 'ir_eqcom (list 'Lsyl 'anl e)))))))))))
		(define (fgr-subH j eq)
			(list 'sylc 'absurd '(Lsyl fgr_notPair (Lsyl anr (Lsyl anll anl)))
				(list 'Lsyl 'anl
					(fgr-inj '(Lsyl fgr_elSet (Lsyl anl (Lsyl anll anl))) (fgr-hs j) (fgr-hg j) (fgr-hb j) eq))))
		(theorem F fgr_blkSub ((M C class))
			#"C e. fe_sub M -> C = mz \/ C = ws_pr (ws_fst C) (ws_snd C) -> ws_isSet C /\ fe_blk (fe_prog M) C fe_S0 (fe_tmpl M C)"
			(fresh
				(list 'exp
					(list 'iand '(Lsyl fgr_elSet anl)
						(list '!! 'iald 'q
							(list '!! 'iald 'b
								(list 'ibid (list 'exp (list '!! 'opsUse 'y 'anr (list 'Lmpd '(Lsyl (bi1i fev_progAt) anrr) (fgr-cases (fgr-subA) fgr-subH 1)))) (list 'exp (list '!! 'opsUse 'c '(Lsyl anl anl) (list '!! 'fgr_elI 'x '(sylc ir_pairIsSet (Lsyl fgr_elSet an3l) (La1i (ir_pairIsSet ir_setIsSet ir_setIsSet))) '(exp (Lsyl (bi2i fev_progAt) (Lsyl (Lsyl orl (Lsyl orl (Lsyl orl orl))) (Lsyl (!! iex c) (iand (Lsyl anrr anl) (mEqTrd anr (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anrl anl)) (sylc ir_pairEq (Lsyl anrl anll) (mEqTrd (Lsyl anrr anll) (Lsyl fgr_tmplEq (Lsyl ir_eqcom (Lsyl anrl anl))))))))))))))))))))))))
