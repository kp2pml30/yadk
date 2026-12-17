# Transpiled once from R3.1.1/fe/xblocks.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe xblocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 fe vocab) F) R3.1.1/fe/vocab:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-unfold)
		(only (R3.1.1 stage R2.2-zf.1b run step) ws-ne)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe))
	(export F fex-xun fex-nat fex-is fex-iset fex-blocks fex-at fex-ne fex-sym fex-dne fex-inj fex-ord fex-range fex-cl fex-mem fex-cs fex-gs fex-bs fex-into fex-blk fex-has)
	(begin
		(define F (unit "R3.1.1/fe/xblocks"))
		(import-unit F R3.1.1/fe/vocab:F)
		(define (fex-xun e) (if (mm1-atom? e) (list e) e))
		(define (fex-nat e)
			(mm1-lazy
				(let ((%m6 (fex-xun e)))
					(cond
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'mz) (mm1-null? (cdr %m6)))
							(tac-return 'pZeroNat))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'cz) (mm1-null? (cdr %m6)))
							(tac-return 'pZeroNat))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'ms) (mm1-pair? (cdr %m6))
								(mm1-null? (cdr (cdr %m6))))
							(let* ((x (car (cdr %m6))))
								(tac-bind (fex-nat x) (lambda (%v8) (tac-return (list 'pSuccNat %v8))))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'cS) (mm1-pair? (cdr %m6))
								(mm1-null? (cdr (cdr %m6))))
							(let* ((x (car (cdr %m6))))
								(tac-bind (fex-nat x) (lambda (%v9) (tac-return (list 'pSuccNat %v9))))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'u100000000) (mm1-null? (cdr %m6)))
							(tac-return 'tu100000000))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'pMul) (mm1-pair? (cdr %m6))
								(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
							(let* ((a (car (cdr %m6))) (b (car (cdr (cdr %m6)))))
								(tac-bind (fex-nat a) (lambda (%v10) (tac-bind (fex-nat b) (lambda (%v11) (tac-return (list 'pMulNat %v10 %v11))))))))
						(#true (let* ((e2 %m6)) (tac-bind (ws-unfold e2) (lambda (%v12) (fex-nat %v12)))))
						(else (mm1-error "match: no arm matches" %m6))))))
		(define (fex-is e)
			(mm1-lazy
				(let ((%m21 (fex-xun e)))
					(cond
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'ir_pair) (mm1-pair? (cdr %m21))
								(mm1-pair? (cdr (cdr %m21))) (mm1-null? (cdr (cdr (cdr %m21)))))
							(let* ((a (car (cdr %m21))) (b (car (cdr (cdr %m21)))))
								(tac-bind (fex-is a) (lambda (%v23) (tac-bind (fex-is b) (lambda (%v24) (tac-return (list 'ir_pairIsSet %v23 %v24))))))))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'ws_pr) (mm1-pair? (cdr %m21))
								(mm1-pair? (cdr (cdr %m21))) (mm1-null? (cdr (cdr (cdr %m21)))))
							(let* ((a (car (cdr %m21))) (b (car (cdr (cdr %m21)))))
								(tac-bind (fex-is a) (lambda (%v25) (tac-bind (fex-is b) (lambda (%v26) (tac-return (list 'ws_prSet %v25 %v26))))))))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'cz) (mm1-null? (cdr %m21)))
							(tac-return 'ir_czIsSet))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'mz) (mm1-null? (cdr %m21)))
							(tac-return '(ws_natSet pZeroNat)))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'bytes_empty) (mm1-null? (cdr %m21)))
							(tac-return '(ws_natSet pZeroNat)))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'ms) (mm1-pair? (cdr %m21))
								(mm1-null? (cdr (cdr %m21))))
							(tac-bind (fex-nat e) (lambda (%v27) (tac-return (list 'ws_natSet %v27)))))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'cS) (mm1-pair? (cdr %m21))
								(mm1-null? (cdr (cdr %m21))))
							(tac-bind (fex-nat e) (lambda (%v28) (tac-return (list 'ws_natSet %v28)))))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'pMul) (mm1-pair? (cdr %m21))
								(mm1-pair? (cdr (cdr %m21))) (mm1-null? (cdr (cdr (cdr %m21)))))
							(tac-bind (fex-nat e) (lambda (%v29) (tac-return (list 'ws_natSet %v29)))))
						((and (mm1-pair? %m21) (mm1-equal? (car %m21) 'u100000000) (mm1-null? (cdr %m21)))
							(tac-return '(ws_natSet tu100000000)))
						(#true (let* ((e2 %m21)) (tac-bind (ws-unfold e2) (lambda (%v30) (fex-is %v30)))))
						(else (mm1-error "match: no arm matches" %m21))))))
		(define (fex-iset e) (mm1-lazy (tac-bind (fex-is e) (lambda (%v32) (refine %v32)))))
		# Code values, signatures and bodies of `fe_xProg` are sets
		(theorem F pub fe_xsInvoke () #"ws_isSet fe_cInvoke"
			(mm1-proof (fex-iset 'fe_cInvoke)))
		(theorem F pub fe_xsRet () #"ws_isSet ws_xRet"
			(mm1-proof (fex-iset 'ws_xRet)))
		(theorem F pub fe_xsBody () #"ws_isSet ws_xBody"
			(mm1-proof (fex-iset 'ws_xBody)))
		(theorem F pub fe_xsTail () #"ws_isSet ws_xTail"
			(mm1-proof (fex-iset 'ws_xTail)))
		(theorem F pub fe_xsCall () #"ws_isSet ws_xCall"
			(mm1-proof (fex-iset 'ws_xCall)))
		(theorem F pub fe_xsArm () #"ws_isSet ws_xArm"
			(mm1-proof (fex-iset 'ws_xArm)))
		(theorem F pub fe_xsCond () #"ws_isSet ws_xCond"
			(mm1-proof (fex-iset 'ws_xCond)))
		(theorem F pub fe_xsSeven () #"ws_isSet ws_xSeven"
			(mm1-proof (fex-iset 'ws_xSeven)))
		(theorem F pub fe_xsBr () #"ws_isSet (fe_brCode mz ws_xSeven)"
			(mm1-proof (fex-iset '(fe_brCode mz ws_xSeven))))
		(theorem F pub fe_xsEntry () #"ws_isSet fe_aEntry"
			(mm1-proof (fex-iset 'fe_aEntry)))
		(theorem F pub fe_xsZf () #"ws_isSet fe_aZf"
			(mm1-proof (fex-iset 'fe_aZf)))
		(theorem F pub fe_xsCp () #"ws_isSet fe_aCp"
			(mm1-proof (fex-iset 'fe_aCp)))
		(theorem F pub fe_xsHRet () #"ws_isSet fe_aRet"
			(mm1-proof (fex-iset 'fe_aRet)))
		(theorem F fex_gMz () #"ws_isSet mz"
			'(ws_natSet pZeroNat))
		(theorem F fex_gS0 () #"ir_isSet fe_S0"
			(mm1-proof (fex-iset 'fe_S0)))
		(theorem F fex_gZf () #"ir_isSet fe_sZf"
			(mm1-proof (fex-iset 'fe_sZf)))
		(theorem F fex_gCp () #"ir_isSet fe_sCp"
			(mm1-proof (fex-iset 'fe_sCp)))
		(theorem F fex_bInvoke ()
			#"ir_isSet (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz)"
			(mm1-proof (fex-iset '(fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz))))
		(theorem F fex_bEnd () #"ir_isSet fe_tEnd"
			(mm1-proof (fex-iset 'fe_tEnd)))
		(theorem F fex_bRet () #"ir_isSet fe_tRet"
			(mm1-proof (fex-iset 'fe_tRet)))
		(theorem F fex_bBody () #"ir_isSet (fe_tBlock cz mz ws_xArm ws_xTail)"
			(mm1-proof (fex-iset '(fe_tBlock cz mz ws_xArm ws_xTail))))
		(theorem F fex_bTail () #"ir_isSet (fe_tConst mz ws_xCall)"
			(mm1-proof (fex-iset '(fe_tConst mz ws_xCall))))
		(theorem F fex_bCall ()
			#"ir_isSet (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)"
			(mm1-proof (fex-iset '(fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet))))
		(theorem F fex_bArm () #"ir_isSet (fe_tGet mz ws_xCond)"
			(mm1-proof (fex-iset '(fe_tGet mz ws_xCond))))
		(theorem F fex_bCond () #"ir_isSet (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))"
			(mm1-proof (fex-iset '(fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven)))))
		(theorem F fex_bSeven () #"ir_isSet (fe_tConst (pMul ws_n7 u100000000) ws_xRet)"
			(mm1-proof (fex-iset '(fe_tConst (pMul ws_n7 u100000000) ws_xRet))))
		(theorem F fex_bBr () #"ir_isSet fe_tBr0"
			(mm1-proof (fex-iset 'fe_tBr0)))
		(theorem F fex_bEntry () #"ir_isSet fe_tInvoke"
			(mm1-proof (fex-iset 'fe_tInvoke)))
		(theorem F fex_bZf () #"ir_isSet fe_tZf"
			(mm1-proof (fex-iset 'fe_tZf)))
		(theorem F fex_bCp () #"ir_isSet fe_tCp"
			(mm1-proof (fex-iset 'fe_tCp)))
		(theorem F fex_bHRet () #"ir_isSet fe_tHRet"
			(mm1-proof (fex-iset 'fe_tHRet)))
		# A class pair of R2.2-zf.1b holds the empty set, a Kuratowski pair with a set component does not
		(theorem F fex_prNeIr ((A B C D class)) #"ir_isSet C -> ~ ws_pr A B = ir_pair C D"
			'(!! eex c @ mpi emptySet @ Lcom12 @ !! eex e @ exp @ mtd (Lsyl (!! eal c) anl) @ exp @ Lmpd
				(Lsyl (bi1i (!! ir_pairMemC c)) @ mpbid (Lsyl bCEval anr)
					(Lsyl (bi2i (!! ws_prAt aux1 aux2)) (Lsyl orl anll))) @ eord
				(exp @ mpbird (Lsyl (!! eal c) anr) (Lsyl anlr anl))
				(exp @ mpbird (Lsyl (!! eal c) anr) (Lsyl orl (Lsyl anlr anl)))))
		(theorem F fex_eqCongS ((a b set) (A class)) #"a =s b -> (a = A <-> b = A)"
			'(ibid (exp @ sylc ir_eqtr (Lsyl ir_eqcom @ Lsyl (bi2i mSetEq) anl) anr)
				(exp @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl) anr)))
		(theorem F fex_blkEq
			((V1 Q1 B1 V2 Q2 B2 class) (h1 #"ir_isSet V1") (h2 #"ir_isSet Q1") (h3 #"ir_isSet B1")
				(h4 #"ir_isSet V2") (h5 #"ir_isSet Q2") (h6 #"ir_isSet B2"))
			#"ir_block V1 Q1 B1 = ir_block V2 Q2 B2 -> V1 = V2 /\ (Q1 = Q2 /\ B1 = B2)"
			'(Lsyl (anim2 (ir_pairInjC h2 h3 h5 h6))
				(ir_pairInjC h1 (ir_pairIsSet h2 h3) h4 (ir_pairIsSet h5 h6))))
		(define fex-blocks
			'(((pr 16 0 0) fe_xsInvoke fex_gS0 fex_bInvoke) ((mz) fex_gMz fex_gS0 fex_bEnd)
				((pr 17 0 0) fe_xsRet fex_gS0 fex_bRet) ((pr 12 1 1) fe_xsBody fex_gS0 fex_bBody)
				((pr 0 0 1) fe_xsTail fex_gS0 fex_bTail) ((pr 16 0 1) fe_xsCall fex_gS0 fex_bCall)
				((pr 10 0 1) fe_xsArm fex_gS0 fex_bArm) ((pr 15 0 1) fe_xsCond fex_gS0 fex_bCond)
				((pr 0 7 1) fe_xsSeven fex_gS0 fex_bSeven) ((pr 14 0 1) fe_xsBr fex_gS0 fex_bBr)
				((h 1) fe_xsEntry fex_gS0 fex_bEntry) ((h 2) fe_xsZf fex_gZf fex_bZf)
				((h 3) fe_xsCp fex_gCp fex_bCp) ((h 4) fe_xsHRet fex_gS0 fex_bHRet)))
		(define (fex-at k) (nth (- k 1) fex-blocks))
		(define (fex-ne k j) (if (> k j) (ws-ne k j) (list 'mt 'Teqcom (ws-ne j k))))
		(define (fex-sym p) (list 'mt 'Teqcom p))
		(define (fex-dne i j)
			(let ((%m32 (list (car (fex-at i)) (car (fex-at j)))))
				(cond
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'mz)
							(mm1-null? (cdr (car %m32))) (mm1-pair? (cdr %m32)) (mm1-pair? (car (cdr %m32)))
							(mm1-equal? (car (car (cdr %m32))) 'pr) (mm1-null? (cdr (cdr %m32))))
						(fex-sym 'ws_prNe))
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'pr)
							(mm1-pair? (cdr %m32)) (mm1-pair? (car (cdr %m32)))
							(mm1-equal? (car (car (cdr %m32))) 'mz) (mm1-null? (cdr (car (cdr %m32))))
							(mm1-null? (cdr (cdr %m32)))) 'ws_prNe)
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'mz)
							(mm1-null? (cdr (car %m32))) (mm1-pair? (cdr %m32)) (mm1-pair? (car (cdr %m32)))
							(mm1-equal? (car (car (cdr %m32))) 'h) (mm1-pair? (cdr (car (cdr %m32))))
							(mm1-null? (cdr (cdr (car (cdr %m32))))) (mm1-null? (cdr (cdr %m32))))
						(fex-sym '(ir_pairNeCz ir_czIsSet)))
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'h)
							(mm1-pair? (cdr (car %m32))) (mm1-null? (cdr (cdr (car %m32))))
							(mm1-pair? (cdr %m32)) (mm1-pair? (car (cdr %m32)))
							(mm1-equal? (car (car (cdr %m32))) 'mz) (mm1-null? (cdr (car (cdr %m32))))
							(mm1-null? (cdr (cdr %m32)))) '(ir_pairNeCz ir_czIsSet))
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'pr)
							(mm1-pair? (cdr %m32)) (mm1-pair? (car (cdr %m32)))
							(mm1-equal? (car (car (cdr %m32))) 'h) (mm1-pair? (cdr (car (cdr %m32))))
							(mm1-null? (cdr (cdr (car (cdr %m32))))) (mm1-null? (cdr (cdr %m32))))
						'(fex_prNeIr ir_czIsSet))
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'h)
							(mm1-pair? (cdr (car %m32))) (mm1-null? (cdr (cdr (car %m32))))
							(mm1-pair? (cdr %m32)) (mm1-pair? (car (cdr %m32)))
							(mm1-equal? (car (car (cdr %m32))) 'pr) (mm1-null? (cdr (cdr %m32))))
						(fex-sym '(fex_prNeIr ir_czIsSet)))
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'h)
							(mm1-pair? (cdr (car %m32))) (mm1-null? (cdr (cdr (car %m32))))
							(mm1-pair? (cdr %m32)) (mm1-pair? (car (cdr %m32)))
							(mm1-equal? (car (car (cdr %m32))) 'h) (mm1-pair? (cdr (car (cdr %m32))))
							(mm1-null? (cdr (cdr (car (cdr %m32))))) (mm1-null? (cdr (cdr %m32))))
						(let* ((m (car (cdr (car %m32)))) (n (car (cdr (car (cdr %m32)))))) (ir_numNe m n)))
					((and (mm1-pair? %m32) (mm1-pair? (car %m32)) (mm1-equal? (car (car %m32)) 'pr)
							(mm1-pair? (cdr (car %m32))) (mm1-pair? (cdr (cdr (car %m32))))
							(mm1-pair? (cdr (cdr (cdr (car %m32)))))
							(mm1-null? (cdr (cdr (cdr (cdr (car %m32)))))) (mm1-pair? (cdr %m32))
							(mm1-pair? (car (cdr %m32))) (mm1-equal? (car (car (cdr %m32))) 'pr)
							(mm1-pair? (cdr (car (cdr %m32)))) (mm1-pair? (cdr (cdr (car (cdr %m32)))))
							(mm1-pair? (cdr (cdr (cdr (car (cdr %m32))))))
							(mm1-null? (cdr (cdr (cdr (cdr (car (cdr %m32))))))) (mm1-null? (cdr (cdr %m32))))
						(let*
							((t1 (car (cdr (car %m32)))) (i1 (car (cdr (cdr (car %m32)))))
								(r1 (car (cdr (cdr (cdr (car %m32)))))) (t2 (car (cdr (car (cdr %m32)))))
								(i2 (car (cdr (cdr (car (cdr %m32))))))
								(r2 (car (cdr (cdr (cdr (car (cdr %m32))))))))
							(if (mm1-not (= t1 t2))
								(list 'mt '(Lsyl anl (Lsyl ws_prInj (Lsyl anl ws_prInj))) (fex-ne t1 t2))
								(if (mm1-not (= i1 i2)) (list 'mt '(Lsyl anr (Lsyl ws_prInj (Lsyl anl ws_prInj))) (fex-ne i1 i2)) (list 'mt '(Lsyl anr ws_prInj) (if (= r1 0) (fex-sym 'ws_prNe) 'ws_prNe))))))
					(else (error "match: no arm matches" %m32)))))
		(define (fex-inj p n) (if (= n p) (if (= p 1) 'Lid 'orr) (list 'Lsyl 'orl (fex-inj p (- n 1)))))
		(define (fex-ord ps) (foldl (cdr ps) (car ps) (lambda (acc p) (list 'eord acc p))))
		(define (fex-range a b) (if (> a b) '() (cons a (fex-range (+ a 1) b))))
		(define (fex-cl n) (if (= n 1) 'fex_eqCongS (list 'oreqd (fex-cl (- n 1)) 'fex_eqCongS)))
		(define fex-mem (list 'clabE (fex-cl 14)))
		(define (fex-cs k) (nth 1 (fex-at k)))
		(define (fex-gs k) (nth 2 (fex-at k)))
		(define (fex-bs k) (nth 3 (fex-at k)))
		(define (fex-into i eq) (list 'Lsyl (list 'bi2i fex-mem) (list 'Lsyl (fex-inj i 14) eq)))
		(define (fex-blk i)
			(mm1-lazy
				(with-dummies (aux1 aux2)
					(list '!! 'ax_gen 'q
						(list '!! 'ax_gen 'b
							(list 'ibii
								(list '!! 'eex 'x (list 'Lmpd (list 'Lsyl (list 'bi1i fex-mem) 'anr) (fex-ord (map (lambda (k) (list 'exp (list 'Lsyl (if (= k i) 'anr (list 'Lsyl (list 'absurd (fex-dne i k)) 'anl)) (list 'Lsyl (list 'fex_blkEq (fex-cs i) 'ir_setIsSet 'ir_setIsSet (fex-cs k) (fex-gs k) (fex-bs k)) '(sylc Teqtr3 (Lsyl anl anl) anr))))) (fex-range 1 14)))))
								(list 'Lmpd (list 'La1i (list 'ir_pairIsSet (fex-cs i) '(ir_pairIsSet ir_setIsSet ir_setIsSet))) (list '!! 'eximd 'x (list 'exp (list 'iand 'anr (fex-into i '(mEqTrd anr (Lsyl (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr)) anl)))))))))))))
		(define (fex-has i)
			(mm1-lazy
				(with-dummies (aux1)
					(list 'ax_mp (fex-bs i)
						(list '!! 'eximi 'b
							(list 'Lmpd
								(list 'La1i (list 'ir_pairIsSet (fex-cs i) (list 'ir_pairIsSet (fex-gs i) 'ir_setIsSet)))
								(list '!! 'eximd 'x (list 'exp (list 'iand 'anr (fex-into i '(mEqTrd anr (Lsyl (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) Lid)) anl))))))))))))
		# Each code value of `fe_xProg` has exactly one block
		(theorem F pub fe_xbInvoke ()
			#"fe_blk fe_xProg fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz)"
			(mm1-proof (fex-blk 1)))
		(theorem F pub fe_xbEnd () #"fe_blk fe_xProg mz fe_S0 fe_tEnd"
			(mm1-proof (fex-blk 2)))
		(theorem F pub fe_xbRet () #"fe_blk fe_xProg ws_xRet fe_S0 fe_tRet"
			(mm1-proof (fex-blk 3)))
		(theorem F pub fe_xbBody () #"fe_blk fe_xProg ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)"
			(mm1-proof (fex-blk 4)))
		(theorem F pub fe_xbTail () #"fe_blk fe_xProg ws_xTail fe_S0 (fe_tConst mz ws_xCall)"
			(mm1-proof (fex-blk 5)))
		(theorem F pub fe_xbCall ()
			#"fe_blk fe_xProg ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)"
			(mm1-proof (fex-blk 6)))
		(theorem F pub fe_xbArm () #"fe_blk fe_xProg ws_xArm fe_S0 (fe_tGet mz ws_xCond)"
			(mm1-proof (fex-blk 7)))
		(theorem F pub fe_xbCond ()
			#"fe_blk fe_xProg ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))"
			(mm1-proof (fex-blk 8)))
		(theorem F pub fe_xbSeven ()
			#"fe_blk fe_xProg ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)"
			(mm1-proof (fex-blk 9)))
		(theorem F pub fe_xbBr () #"fe_blk fe_xProg (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0"
			(mm1-proof (fex-blk 10)))
		(theorem F pub fe_xbEntry () #"fe_blk fe_xProg fe_aEntry fe_S0 fe_tInvoke"
			(mm1-proof (fex-blk 11)))
		(theorem F pub fe_xbZf () #"fe_blk fe_xProg fe_aZf fe_sZf fe_tZf"
			(mm1-proof (fex-blk 12)))
		(theorem F pub fe_xbCp () #"fe_blk fe_xProg fe_aCp fe_sCp fe_tCp"
			(mm1-proof (fex-blk 13)))
		(theorem F pub fe_xbHRet () #"fe_blk fe_xProg fe_aRet fe_S0 fe_tHRet"
			(mm1-proof (fex-blk 14)))
		# Every code value of `fe_xProg` has a block of its signature
		(theorem F pub fe_xhInvoke () #"fe_has fe_xProg fe_cInvoke fe_S0"
			(mm1-proof (fex-has 1)))
		(theorem F pub fe_xhEnd () #"fe_has fe_xProg mz fe_S0"
			(mm1-proof (fex-has 2)))
		(theorem F pub fe_xhRet () #"fe_has fe_xProg ws_xRet fe_S0"
			(mm1-proof (fex-has 3)))
		(theorem F pub fe_xhBody () #"fe_has fe_xProg ws_xBody fe_S0"
			(mm1-proof (fex-has 4)))
		(theorem F pub fe_xhTail () #"fe_has fe_xProg ws_xTail fe_S0"
			(mm1-proof (fex-has 5)))
		(theorem F pub fe_xhCall () #"fe_has fe_xProg ws_xCall fe_S0"
			(mm1-proof (fex-has 6)))
		(theorem F pub fe_xhArm () #"fe_has fe_xProg ws_xArm fe_S0"
			(mm1-proof (fex-has 7)))
		(theorem F pub fe_xhCond () #"fe_has fe_xProg ws_xCond fe_S0"
			(mm1-proof (fex-has 8)))
		(theorem F pub fe_xhSeven () #"fe_has fe_xProg ws_xSeven fe_S0"
			(mm1-proof (fex-has 9)))
		(theorem F pub fe_xhBr () #"fe_has fe_xProg (fe_brCode mz ws_xSeven) fe_S0"
			(mm1-proof (fex-has 10)))
		(theorem F pub fe_xhEntry () #"fe_has fe_xProg fe_aEntry fe_S0"
			(mm1-proof (fex-has 11)))
		(theorem F pub fe_xhZf () #"fe_has fe_xProg fe_aZf fe_sZf"
			(mm1-proof (fex-has 12)))
		(theorem F pub fe_xhCp () #"fe_has fe_xProg fe_aCp fe_sCp"
			(mm1-proof (fex-has 13)))
		(theorem F pub fe_xhHRet () #"fe_has fe_xProg fe_aRet fe_S0"
			(mm1-proof (fex-has 14)))))
