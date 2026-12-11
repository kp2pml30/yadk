# Transpiled once from R3.1.1/fe/xcompile.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe xcompile)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 fe xprog) F) R3.1.1/fe/xprog:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-any ws-chain ws-cong-table ws-has ws-unfold)
		(only (R3.1.1 stage R2.2-zf.1b run step) ws-ne)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xset)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth))
	(export F fex-tab fex-look fex-hasl fex-find fex-other fex-table fex-cc fex-cw fex-pj fex-range fex-len fex-vars fex-and fex-groups fex-ne fex-neg1 fex-neg fex-mem fex-skip fex-tm fex-inj fex-or fex-ord fex-neg1X fex-negX fex-sc fex-codes fex-bv fex-blkFwd fex-blkBwd fex-opc fex-noMem)
	(begin
		(define F (unit "R3.1.1/fe/xcompile"))
		(import-unit F R3.1.1/fe/xprog:F)
		(define fex-tab
			(mm1-static-map F 'R3.1.1/fe/xcompile:fex-tab '(ir_pair (ir_pairEq (0 1))) '(pNat (bNatCong (0)))
				'(ws_isSet (ws_isSetCong (0)))))
		(define (fex-look h)
			(mm1-lazy
				(tac-bind (mm1-lookup fex-tab h)
					(lambda (%m1)
						(cond
							((and (mm1-pair? %m1) (mm1-pair? (cdr %m1)) (mm1-null? (cdr (cdr %m1))))
								(let* ((lem (car %m1)) (is (car (cdr %m1)))) (tac-return (list lem is))))
							(#true (mm1-lookup ws-cong-table h))
							(else (mm1-error "match: no arm matches" %m1)))))))
		(define (fex-hasl e vs) (ws-any (lambda (v) (ws-has e (car v))) vs))
		(define (fex-find e vs)
			(if (mm1-null? vs) #false
				(if (and (mm1-atom? e) (mm1-equal? e (car (car vs)))) (car (cdr (car vs)))
					(fex-find e (cdr vs)))))
		(define (fex-other as vs is i)
			(if (mm1-null? as) #false
				(if (and (mm1-truthy (fex-hasl (car as) vs)) (mm1-not (ws-any (lambda (j) (= i j)) is))) #true
					(fex-other (cdr as) vs is (+ i 1)))))
		(define-values (fex-table fex-cc fex-cw)
			(letrec
				((fex-table
						(lambda (e vs f)
							(mm1-lazy
								(tac-bind (fex-look (car e)) (lambda (%m6) (cond ((and (mm1-pair? %m6) (mm1-pair? (cdr %m6)) (mm1-null? (cdr (cdr %m6)))) (let* ((lem (car %m6)) (is (car (cdr %m6)))) (if (mm1-truthy (fex-other (cdr e) vs is 0)) (tac-bind (ws-unfold e) (lambda (%v8) (mm1-call f %v8 vs))) (tac-bind (mm1-map (mm1-efn (lambda (i) (mm1-lazy (fex-cc (nth i (cdr e)) vs)))) is) (lambda (%v9) (tac-return (ws-chain lem %v9))))))) (#true (tac-bind (ws-unfold e) (lambda (%v10) (mm1-call f %v10 vs)))) (else (mm1-error "match: no arm matches" %m6))))))))
					(fex-cc
						(lambda (e vs)
							(mm1-lazy
								(if (mm1-not (fex-hasl e vs)) (tac-return '(La1i mEqId)) (let ((r (fex-find e vs))) (if (mm1-truthy r) (tac-return r) (let ((%m15 e)) (cond ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'ws_if) (mm1-pair? (cdr %m15)) (mm1-pair? (cdr (cdr %m15))) (mm1-pair? (cdr (cdr (cdr %m15)))) (mm1-null? (cdr (cdr (cdr (cdr %m15)))))) (let* ((p (car (cdr %m15))) (a (car (cdr (cdr %m15)))) (b (car (cdr (cdr (cdr %m15)))))) (tac-bind (fex-cw p vs) (lambda (%v17) (tac-bind (fex-cc a vs) (lambda (%v18) (tac-bind (fex-cc b vs) (lambda (%v19) (tac-return (list 'ws_ifEqd %v17 %v18 %v19)))))))))) ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'cab) (mm1-pair? (cdr %m15)) (mm1-pair? (cdr (cdr %m15))) (mm1-null? (cdr (cdr (cdr %m15))))) (let* ((p (car (cdr (cdr %m15))))) (tac-bind (fex-cw p vs) (lambda (%v20) (tac-return (list 'mAbsCond %v20)))))) (#true (fex-table e vs (mm1-efn fex-cc))) (else (mm1-error "match: no arm matches" %m15))))))))))
					(fex-cw
						(lambda (p vs)
							(mm1-lazy
								(if (mm1-not (fex-hasl p vs)) (tac-return 'biidd) (let ((%m35 p)) (cond ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wi) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v37) (tac-bind (fex-cw b vs) (lambda (%v38) (tac-return (list 'imeqd %v37 %v38)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wn) (mm1-pair? (cdr %m35)) (mm1-null? (cdr (cdr %m35)))) (let* ((a (car (cdr %m35)))) (tac-bind (fex-cw a vs) (lambda (%v39) (tac-return (list 'noteqd %v39)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wa) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v40) (tac-bind (fex-cw b vs) (lambda (%v41) (tac-return (list 'aneqd %v40 %v41)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'or) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v42) (tac-bind (fex-cw b vs) (lambda (%v43) (tac-return (list 'oreqd %v42 %v43)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wb) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v44) (tac-bind (fex-cw b vs) (lambda (%v45) (tac-return (list 'bieqd %v44 %v45)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wal) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v46) (tac-return (list 'aleqd %v46)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wex) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v47) (tac-return (list 'exeqd %v47)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'welc) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fex-cc a vs) (lambda (%v48) (tac-return (list 'Lsyl 'bCEval %v48)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wceq) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cc a vs) (lambda (%v49) (tac-bind (fex-cc b vs) (lambda (%v50) (tac-return (list 'Teqeqd %v49 %v50)))))))) (#true (fex-table p vs (mm1-efn fex-cw))) (else (mm1-error "match: no arm matches" %m35)))))))))
				(values fex-table fex-cc fex-cw)))
		(define (fex-pj k n) (if (= n 1) 'Lid (if (= k n) 'anr (list 'Lsyl (fex-pj k (- n 1)) 'anl))))
		(define (fex-range a b) (if (> a b) '() (cons a (fex-range (+ a 1) b))))
		(define (fex-len xs) (if (mm1-null? xs) 0 (+ 1 (fex-len (cdr xs)))))
		(define (fex-vars xs)
			(begin (define n (fex-len xs))
				(map (lambda (k) (list (nth (- k 1) xs) (fex-pj k n))) (fex-range 1 n))))
		(define (fex-and ps) (foldl (cdr ps) (car ps) (lambda (acc p) (list 'iani acc p))))
		(theorem F fex_tCallE ((A B C D E F G A2 B2 C2 D2 E2 F2 G2 class))
			#"A = A2 /\ B = B2 /\ C = C2 /\ D = D2 /\ E = E2 /\ F = F2 /\ G = G2 -> fe_tCall A B C D E F G = fe_tCall A2 B2 C2 D2 E2 F2 G2"
			(mm1-proof
				(tac-bind (fex-cc '(fe_tCall A B C D E F G) (fex-vars '(A B C D E F G)))
					(lambda (%v51) (fresh %v51)))))
		(theorem F fex_tConstE ((L R L2 R2 class)) #"L = L2 /\ R = R2 -> fe_tConst L R = fe_tConst L2 R2"
			(mm1-proof (tac-bind (fex-cc '(fe_tConst L R) (fex-vars '(L R))) (lambda (%v52) (fresh %v52)))))
		(theorem F fex_tGetE ((I R I2 R2 class)) #"I = I2 /\ R = R2 -> fe_tGet I R = fe_tGet I2 R2"
			(mm1-proof (tac-bind (fex-cc '(fe_tGet I R) (fex-vars '(I R))) (lambda (%v53) (fresh %v53)))))
		(theorem F fex_tBlockE ((K N B R K2 N2 B2 R2 class))
			#"K = K2 /\ N = N2 /\ B = B2 /\ R = R2 -> fe_tBlock K N B R = fe_tBlock K2 N2 B2 R2"
			(mm1-proof
				(tac-bind (fex-cc '(fe_tBlock K N B R) (fex-vars '(K N B R))) (lambda (%v54) (fresh %v54)))))
		(theorem F fex_tBrIfE ((R B R2 B2 class)) #"R = R2 /\ B = B2 -> fe_tBrIf R B = fe_tBrIf R2 B2"
			(mm1-proof (tac-bind (fex-cc '(fe_tBrIf R B) (fex-vars '(R B))) (lambda (%v55) (fresh %v55)))))
		(theorem F fex_callOfE ((M I R I2 R2 class))
			#"I = I2 /\ R = R2 -> fe_tCallOf M I R = fe_tCallOf M I2 R2"
			(mm1-proof (tac-bind (fex-cc '(fe_tCallOf M I R) (fex-vars '(I R))) (lambda (%v56) (fresh %v56)))))
		(theorem F fex_setEq ((A B class)) #"A = B -> fe_set A = fe_set B"
			(mm1-proof (tac-bind (fex-cc '(fe_set A) '((A Lid))) (lambda (%v57) (fresh %v57)))))
		(theorem F fex_set ((A B class) (h #"A = B") (s #"ws_isSet B")) #"fe_set A = B"
			'(mEqTr (fex_setEq h) (ws_ifT s)))
		(lisp-step F (mm1-insert! fex-tab 'fe_set '(fex_setEq (0))))
		(theorem F fex_l32Eq ((A B class)) #"A = B -> fe_l32 A = fe_l32 B"
			(mm1-proof (tac-bind (fex-cc '(fe_l32 A) '((A Lid))) (lambda (%v58) (fresh %v58)))))
		(theorem F fex_opEq ((A B class)) #"A = B -> fe_op A = fe_op B"
			(mm1-proof (tac-bind (fex-cc '(fe_op A) '((A Lid))) (lambda (%v59) (fresh %v59)))))
		(theorem F fex_tmplEq ((M A B class)) #"A = B -> fe_tmpl M A = fe_tmpl M B"
			(mm1-proof (tac-bind (fex-cc '(fe_tmpl M A) '((A Lid))) (lambda (%v60) (fresh %v60)))))
		(theorem F fex_succCong ((A B class) (d set)) #"A = B -> (fe_succ A d <-> fe_succ B d)"
			(mm1-proof (tac-bind (fex-cw '(fe_succ A d) '((A Lid))) (lambda (%v61) (fresh %v61)))))
		(theorem F fex_bodyEq ((I J class))
			#"I = J -> fe_set (ws_body (fe_fn ws_xMod I)) = fe_set (ws_body (fe_fn ws_xMod J))"
			(mm1-proof
				(tac-bind (fex-cc '(fe_set (ws_body (fe_fn ws_xMod I))) '((I Lid)))
					(lambda (%v62) (fresh %v62)))))
		# Fields of a code list, and of the empty code `mz`
		(theorem F fex_op ((T I R class)) #"fe_op (ws_cons (ws_inst T I) R) = T"
			'(mEqTr (ws_fstEq ws_fstPr) ws_fstPr))
		(theorem F fex_imm ((T I R class)) #"fe_imm (ws_cons (ws_inst T I) R) = I"
			'(mEqTr (ws_sndEq ws_fstPr) ws_sndPr))
		(theorem F fex_rest ((X R class)) #"fe_rest (ws_cons X R) = R"
			'ws_sndPr)
		(theorem F fex_fstMz () #"ws_fst mz = mz"
			(fresh
				'(!! ax_gen x @ ibii (Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_fstAt))
					(absurd mNoBits))))
		(theorem F fex_sndMz () #"ws_snd mz = mz"
			(fresh
				'(!! ax_gen x @ ibii (Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_sndAt))
					(absurd mNoBits))))
		(theorem F fex_opMz () #"fe_op mz = mz"
			'(mEqTr (ws_fstEq fex_fstMz) fex_fstMz))
		# The code lists of `fe_xProg` are sets
		(theorem F fex_sMz () #"ws_isSet mz"
			'(ws_natSet pZeroNat))
		(theorem F fex_sInvoke () #"ws_isSet fe_cInvoke"
			(mm1-proof (ws-xset 'fe_cInvoke)))
		(theorem F fex_sRet () #"ws_isSet ws_xRet"
			(mm1-proof (ws-xset 'ws_xRet)))
		(theorem F fex_sBody () #"ws_isSet ws_xBody"
			(mm1-proof (ws-xset 'ws_xBody)))
		(theorem F fex_sTail () #"ws_isSet ws_xTail"
			(mm1-proof (ws-xset 'ws_xTail)))
		(theorem F fex_sCall () #"ws_isSet ws_xCall"
			(mm1-proof (ws-xset 'ws_xCall)))
		(theorem F fex_sArm () #"ws_isSet ws_xArm"
			(mm1-proof (ws-xset 'ws_xArm)))
		(theorem F fex_sCond () #"ws_isSet ws_xCond"
			(mm1-proof (ws-xset 'ws_xCond)))
		(theorem F fex_sSeven () #"ws_isSet ws_xSeven"
			(mm1-proof (ws-xset 'ws_xSeven)))
		(theorem F fex_sBr () #"ws_isSet (fe_brCode mz ws_xSeven)"
			(mm1-proof (ws-xset '(fe_brCode (mz) (ws_xSeven)))))
		(define fex-groups '((0) (1) (2 3) (4 5) (6) (7) (8) (9) (10) (11) (12) (13) (14) (15) (16) (17) (20)))
		(define (fex-ne k j) (if (> k j) (ws-ne k j) (list 'mt 'Teqcom (ws-ne j k))))
		(define (fex-neg1 k j) (list 'mtbir '(Teqeq1 fex_op) (fex-ne k j)))
		(define (fex-neg k g)
			(if (mm1-null? (cdr g)) (fex-neg1 k (car g))
				(list 'mpbir 'notor (list 'iani (fex-neg1 k (car g)) (fex-neg1 k (car (cdr g)))))))
		(define (fex-mem k g) (ws-any (lambda (j) (= j k)) g))
		(define (fex-skip k gs)
			(if (mm1-truthy (fex-mem k (car gs))) '(ws_ifT fex_op)
				(list 'mEqTr (list 'ws_ifF (fex-neg k (car gs))) (fex-skip k (cdr gs)))))
		(define (fex-tm k) (list 'mEqTr '(ws_ifF ws_prNe) (fex-skip k fex-groups)))
		# Callee `f` of `call 0`: 1 parameter, no locals, 1 result, cost 4, body `ws_xBody`
		(theorem F fex_bodyOf () #"ws_body (fe_fn ws_xMod mz) = ws_xBody"
			'(mEqTr (ws_fstEq @ ws_sndEq @ ws_sndEq @ ws_sndEq ws_xModF) ws_getBody))
		(theorem F fex_lenPs () #"ws_len (ws_params (fe_fn ws_xMod mz)) = ms mz"
			'(mEqTr (ws_lenEq @ mEqTr (ws_fstEq ws_xModF) ws_getParams) (ws_lenOf ws_xI32Seq)))
		(theorem F fex_lenVs () #"ws_len (ws_locals (fe_fn ws_xMod mz)) = mz"
			'(mEqTr (ws_lenEq @ mEqTr (ws_fstEq @ ws_sndEq @ ws_sndEq ws_xModF) ws_getLocals) ws_lenEmpty))
		(theorem F fex_lenRs () #"ws_len (ws_results (fe_fn ws_xMod mz)) = ms mz"
			'(mEqTr (ws_lenEq @ mEqTr (ws_fstEq @ ws_sndEq ws_xModF) ws_getResults) (ws_lenOf ws_xI32Seq)))
		(theorem F fex_peak () #"ws_peak (fe_fn ws_xMod mz) = ms mz"
			'(mEqTr (ws_sndEq @ ws_sndEq @ ws_sndEq @ ws_sndEq ws_xModF) ws_getPeak))
		(theorem F fex_costM1 () #"fe_costM1 (fe_fn ws_xMod mz) = ms (ms (ms mz))"
			'(mEqTr (pAddEq (pAddEq (pAddEq fex_lenPs fex_lenVs) fex_peak) mEqId) @ mEqTr
				(pAddEq
					(mEqTr (pAddEq (pAdd0 (pSuccNat pZeroNat)) mEqId)
						(mEqTr (pAddS (pSuccNat pZeroNat) pZeroNat) (Tsuceq (pAdd0 (pSuccNat pZeroNat)))))
					mEqId)
				(mEqTr (pAddS (pSuccNat @ pSuccNat pZeroNat) pZeroNat)
					(Tsuceq (pAdd0 (pSuccNat @ pSuccNat pZeroNat))))))
		(theorem F fex_callOf ((R class))
			#"fe_tCallOf ws_xMod mz R = fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody R"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_xModF) ws_prNe)) @ fex_tCallE @ iani
				(iani
					(iani
						(iani
							(iani
								(iani (fex_set fex_lenPs (ws_natSet (pSuccNat pZeroNat))) (fex_set fex_lenVs fex_sMz))
								(fex_set fex_lenRs (ws_natSet (pSuccNat pZeroNat))))
							(fex_set (mEqTr (ws_costEq ws_xModF) ws_xCost) (ws_natSet ws_n4Nat)))
						(fex_set fex_costM1 (ws_natSet (pSuccNat @ pSuccNat @ pSuccNat pZeroNat))))
					(fex_set fex_bodyOf fex_sBody)) mEqId))
		# The block body of each of the 10 code lists
		(theorem F fex_tInvoke ()
			#"fe_tmpl ws_xMod fe_cInvoke = fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz"
			(list 'mEqTr (fex-tm 16)
				'(mEqTr (fex_callOfE (iani (fex_set fex_imm fex_sMz) (fex_set fex_rest fex_sMz))) fex_callOf)))
		(theorem F fex_tEnd () #"fe_tmpl ws_xMod mz = fe_tEnd"
			'(ws_ifT mEqId))
		(theorem F fex_tRet () #"fe_tmpl ws_xMod ws_xRet = fe_tRet"
			(fex-tm 17))
		(theorem F fex_tBody () #"fe_tmpl ws_xMod ws_xBody = fe_tBlock cz mz ws_xArm ws_xTail"
			(list 'mEqTr (fex-tm 12)
				'(fex_tBlockE
					(iani
						(iani
							(iani mEqId
								(fex_set (mEqTr (ws_lenEq (mEqTr (ws_fstEq fex_imm) ws_fstPr)) ws_lenEmpty) fex_sMz))
							(fex_set (mEqTr (ws_sndEq fex_imm) ws_sndPr) fex_sArm))
						(fex_set fex_rest fex_sTail)))))
		(theorem F fex_tTail () #"fe_tmpl ws_xMod ws_xTail = fe_tConst mz ws_xCall"
			(list 'mEqTr (fex-tm 0)
				'(fex_tConstE
					(iani
						(fex_set (mEqTr (fex_l32Eq fex_imm) (mEqTr (ws_ifT pZeroNat) (Tmul01 tu100000000)))
							fex_sMz) (fex_set fex_rest fex_sCall)))))
		(theorem F fex_tCall ()
			#"fe_tmpl ws_xMod ws_xCall = fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet"
			(list 'mEqTr (fex-tm 16)
				'(mEqTr (fex_callOfE (iani (fex_set fex_imm fex_sMz) (fex_set fex_rest fex_sRet))) fex_callOf)))
		(theorem F fex_tArm () #"fe_tmpl ws_xMod ws_xArm = fe_tGet mz ws_xCond"
			(list 'mEqTr (fex-tm 10)
				'(fex_tGetE (iani (fex_set fex_imm fex_sMz) (fex_set fex_rest fex_sCond)))))
		(theorem F fex_tCond () #"fe_tmpl ws_xMod ws_xCond = fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven)"
			(list 'mEqTr (fex-tm 15)
				'(fex_tBrIfE
					(iani (fex_set fex_rest fex_sSeven)
						(fex_set (ws_prEq (ws_prEq mEqId fex_imm) fex_rest) fex_sBr)))))
		(theorem F fex_tSeven () #"fe_tmpl ws_xMod ws_xSeven = fe_tConst (pMul ws_n7 u100000000) ws_xRet"
			(list 'mEqTr (fex-tm 0)
				'(fex_tConstE
					(iani
						(fex_set (mEqTr (fex_l32Eq fex_imm) (ws_ifT ws_n7Nat))
							(ws_natSet (pMulNat ws_n7Nat tu100000000))) (fex_set fex_rest fex_sRet)))))
		(theorem F fex_tBr () #"fe_tmpl ws_xMod (fe_brCode mz ws_xSeven) = fe_tBr0"
			(list 'mEqTr (fex-tm 14) '(ws_ifT fex_imm)))
		# The 10 code lists that `fe_sub ws_xMod` is made of
		(def F fex_isK ((A class)) wff
			#"A = fe_cInvoke \/ A = mz \/ A = ws_xRet \/ A = ws_xBody \/ A = ws_xTail \/ A = ws_xCall \/ A = ws_xArm \/ A = ws_xCond \/ A = ws_xSeven \/ A = fe_brCode mz ws_xSeven")
		(def F fex_KC ((dummy t set)) class #"{t | fex_isK t}")
		# Class `A` has an element of set `x` equal to it
		(def F fex_in ((A class) (x set) (dummy a set)) wff #"E. a (a = A /\ a es. x)")
		(define (fex-inj p n) (if (= n p) (if (= p 1) 'Lid 'orr) (list 'Lsyl 'orl (fex-inj p (- n 1)))))
		(define (fex-or ps) (foldl (cdr ps) (car ps) (lambda (acc p) (list 'eori acc p))))
		(define (fex-ord ps) (foldl (cdr ps) (car ps) (lambda (acc p) (list 'eord acc p))))
		(define (fex-neg1X op k j) (list 'mtbir (list 'Teqeq1 op) (fex-ne k j)))
		(define (fex-negX op k g)
			(if (mm1-null? (cdr g)) (fex-neg1X op k (car g))
				(list 'mpbir 'notor (list 'iani (fex-neg1X op k (car g)) (fex-neg1X op k (car (cdr g)))))))
		(define (fex-sc op k r rest blk brif br)
			(list 'eori
				(list 'eori
					(list 'eori (list 'Lsyl (fex-inj r 10) (list 'mEqTrd 'Lid (list 'La1i rest)))
						(if (mm1-truthy blk) blk (list 'Lsyl (list 'absurd (fex-negX op k '(12 13))) 'anl)))
					(if (mm1-truthy brif) brif (list 'Lsyl (list 'absurd (fex-negX op k '(15))) 'anl)))
				(if (mm1-truthy br) br (list 'Lsyl (list 'absurd (fex-negX op k '(14))) 'anll))))
		(theorem F fex_isKCong ((A B class)) #"A = B -> (fex_isK A <-> fex_isK B)"
			(mm1-proof (tac-bind (fex-cw '(fex_isK A) '((A Lid))) (lambda (%v63) (fresh %v63)))))
		(theorem F fex_inKC ((d set)) #"d ec. fex_KC <-> fex_isK d"
			(fresh '(clabE (Lsyl fex_isKCong (bi2i mSetEq)))))
		(theorem F fex_memS ((s d set)) #"s = fex_KC -> (d es. s <-> fex_isK d)"
			'(syl5bbr mMember (bitrd bCEval (La1i fex_inKC))))
		# A set holding the 10 code lists: hulls, then separation
		(theorem F fex_hBase ((bound t U set) (A class)) #"ws_isSet A -> E. U A. t (t = A -> t es. U)"
			(fresh
				'(!! eex a @ mpi (! hullExists a a U) @ !! eximd U @ exp @ !! iald t @ exp @ sylc ax_8
					(Lsyl (bi1i mSetEq) (sylc Teqtr4 anll anr)) (Lsyl anr anlr))))
		(theorem F fex_hGrow ((bound t U V set) (p (wff t)) (A class))
			#"E. U A. t (p -> t es. U) -> ws_isSet A -> E. V A. t (p \/ t = A -> t es. V)"
			(fresh
				'(!! eex U @ Lcom12 @ !! eex a @ exp @ mpi (! hullExists U a V) @ !! eximd V @ exp @ Lmpd anlr
					@ Lsyl
					(!! alimd t @ exp @ eord (exp @ sylc inclAt (Lsyl anl (Lsyl anr anll)) (Lmpd anr anlr))
						(exp @ sylc ax_8 (Lsyl (bi1i mSetEq) (sylc Teqtr4 (Lsyl anl anll) anr))
							(Lsyl anr (Lsyl anr anll)))) (iand anll anr))))
		(theorem F fex_hull ((bound t U set)) #"E. U A. t (fex_isK t -> t es. U)"
			(fresh
				'(fex_hGrow
					(fex_hGrow
						(fex_hGrow
							(fex_hGrow
								(fex_hGrow (fex_hGrow (fex_hGrow (fex_hGrow (fex_hGrow (fex_hBase fex_sInvoke) fex_sMz) fex_sRet) fex_sBody) fex_sTail) fex_sCall)
								fex_sArm) fex_sCond) fex_sSeven) fex_sBr)))
		(theorem F fex_kcSet ((bound s set)) #"E. s s = fex_KC"
			(fresh '(!! eex U (Lsyl (! bsSep fex_KC U s t) (!! alimi t (imim1i (bi1i fex_inKC)))) fex_hull)))
		# The roots are among the 10
		(theorem F fex_atOne ((i set)) #"~ i = mz -> ws_at (seq_cons ws_xFunc bytes_empty) i = mz"
			(fresh
				'(!! iald x @ ibid
					(Lcom12 @ Lsyl
						(!! eex j @ !! eex b @ exp @ sylc absurd anr @ sylc Teqtr3 (Lsyl anll anl) @ Lsyl
							lit_zeroIndex @ Lsyl anl @ Lsyl (seq_bound (ws_xOneSeq ws_xFuncSet))
							(Lsyl anlr anl)) (bi1i ws_atAt)) (La1i (absurd mNoBits)))))
		(theorem F fex_bodyMz () #"ws_body mz = mz"
			'(mEqTr (ws_fstEq @ mEqTr (ws_sndEq @ mEqTr (ws_sndEq fex_sndMz) fex_sndMz) fex_sndMz) fex_fstMz))
		(theorem F fex_bodyVal () #"fe_set (ws_body (fe_fn ws_xMod mz)) = ws_xBody"
			'(fex_set fex_bodyOf fex_sBody))
		(theorem F fex_bodyNz ((i set)) #"~ i = mz -> fe_set (ws_body (fe_fn ws_xMod i)) = mz"
			'(mEqTrd
				(Lsyl fex_setEq @ mEqTrd
					(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ mEqTrd
						(La1i (ws_atEq ws_getFuncs mEqId)) fex_atOne) (La1i fex_bodyMz))
				(La1i (fex_set mEqId fex_sMz))))
		(theorem F fex_bodyCases ((i set))
			#"fe_set (ws_body (fe_fn ws_xMod i)) = ws_xBody \/ fe_set (ws_body (fe_fn ws_xMod i)) = mz"
			'(cases (Lsyl orl (mEqTrd fex_bodyEq (La1i fex_bodyVal))) (Lsyl orr fex_bodyNz)))
		(theorem F fex_rootK ((d set)) #"fe_root ws_xMod d -> fex_isK d"
			(fresh
				`(eori (eori (eori ,(fex-inj 1 10) ,(fex-inj 2 10)) ,(fex-inj 3 10)) @ !! eex i @ Lmpd
					(La1i fex_bodyCases) @ eord (exp @ Lsyl ,(fex-inj 4 10) (sylc Teqtr anl anr))
					(exp @ Lsyl ,(fex-inj 2 10) (sylc Teqtr anl anr)))))
		# Successors of each of the 10 are among the 10
		(theorem F fex_scInvoke ((d set)) #"fe_succ fe_cInvoke d -> fex_isK d"
			(fex-sc 'fex_op 16 2 '(fex_set fex_rest fex_sMz) #false #false #false))
		(theorem F fex_scMz ((d set)) #"fe_succ mz d -> fex_isK d"
			(fex-sc 'fex_opMz 0 2 '(fex_set fex_sndMz fex_sMz) #false #false #false))
		(theorem F fex_scRet ((d set)) #"fe_succ ws_xRet d -> fex_isK d"
			(fex-sc 'fex_op 17 2 '(fex_set fex_rest fex_sMz) #false #false #false))
		(theorem F fex_scBody ((d set)) #"fe_succ ws_xBody d -> fex_isK d"
			(fex-sc 'fex_op 12 5 '(fex_set fex_rest fex_sTail)
				(list 'Lsyl (fex-inj 7 10)
					'(Lsyl (mEqTrd Lid (La1i (fex_set (mEqTr (ws_sndEq fex_imm) ws_sndPr) fex_sArm))) anr))
				#false #false))
		(theorem F fex_scTail ((d set)) #"fe_succ ws_xTail d -> fex_isK d"
			(fex-sc 'fex_op 0 6 '(fex_set fex_rest fex_sCall) #false #false #false))
		(theorem F fex_scCall ((d set)) #"fe_succ ws_xCall d -> fex_isK d"
			(fex-sc 'fex_op 16 3 '(fex_set fex_rest fex_sRet) #false #false #false))
		(theorem F fex_scArm ((d set)) #"fe_succ ws_xArm d -> fex_isK d"
			(fex-sc 'fex_op 10 8 '(fex_set fex_rest fex_sCond) #false #false #false))
		(theorem F fex_scCond ((d set)) #"fe_succ ws_xCond d -> fex_isK d"
			(fex-sc 'fex_op 15 9 '(fex_set fex_rest fex_sSeven) #false
				(list 'Lsyl (fex-inj 10 10)
					'(Lsyl (mEqTrd Lid (La1i (fex_set (ws_prEq (ws_prEq mEqId fex_imm) fex_rest) fex_sBr)))
						anr)) #false))
		(theorem F fex_scSeven ((d set)) #"fe_succ ws_xSeven d -> fex_isK d"
			(fex-sc 'fex_op 0 3 '(fex_set fex_rest fex_sRet) #false #false #false))
		(theorem F fex_scBr ((d set)) #"fe_succ (fe_brCode mz ws_xSeven) d -> fex_isK d"
			(fex-sc 'fex_op 14 9 '(fex_set fex_rest fex_sSeven) #false #false
				'(Lsyl (absurd (notnot1 fex_imm)) anlr)))
		(theorem F fex_succK ((c d set)) #"fex_isK c -> fe_succ c d -> fex_isK d"
			(fex-or
				(map (lambda (s) (list 'exp (list 'Lsyl s '(mpbid (Lsyl fex_succCong anl) anr))))
					'(fex_scInvoke fex_scMz fex_scRet fex_scBody fex_scTail fex_scCall fex_scArm fex_scCond
						fex_scSeven fex_scBr))))
		# `fe_sub ws_xMod` is contained in the 10: the separated set is closed
		(theorem F fex_closedS ((s set)) #"s = fex_KC -> fe_closed ws_xMod s"
			(fresh
				'(iand (!! iald d @ exp @ mpbird (Lsyl fex_memS anl) (Lsyl fex_rootK anr))
					(!! iald c @ !! iald d @ exp @ exp @ mpbird (Lsyl fex_memS anll)
						(sylc fex_succK (mpbid (Lsyl fex_memS anll) anlr) anr)))))
		(theorem F fex_closedCong ((M class) (x y set)) #"x =s y -> (fe_closed M x <-> fe_closed M y)"
			(fresh
				'(aneqd (!! aleqd d (imeq2d elemEq2))
					(!! aleqd c (!! aleqd d (imeqd elemEq2 (imeq2d elemEq2)))))))
		(theorem F fex_inst ((M class) (s t set) (bound x set))
			#"A. x (fe_closed M x -> t es. x) -> fe_closed M s -> t es. s"
			'(!! get x (bi1d (imeqd fex_closedCong elemEq2))))
		(theorem F fex_subAt ((t set) (bound x set))
			#"t ec. fe_sub ws_xMod <-> A. x (fe_closed ws_xMod x -> t es. x)"
			(fresh '(clabE (!! aleqd x (imeq2d elemEq)))))
		(theorem F fex_subK ((t set) (bound x set)) #"A. x (fe_closed ws_xMod x -> t es. x) -> fex_isK t"
			(fresh
				'(ax_mp fex_kcSet
					(!! eex s @ exp @ mpbid (Lsyl fex_memS anl)
						(Lmpd (Lsyl fex_closedS anl) (Lsyl fex_inst anr))))))
		# The 10 are in every closed set: roots, then successors
		(theorem F fex_rootIn ((bound d set) (M class) (x set)) #"fe_closed M x -> fe_root M d -> d es. x"
			(fresh '(Lsyl (!! eal d) anl)))
		(theorem F fex_succIn ((bound c d set) (M class) (x set))
			#"fe_closed M x -> c es. x -> fe_succ c d -> d es. x"
			'(Lsyl (!! eal d) (Lsyl (!! eal c) anr)))
		(theorem F fex_inRoot
			((bound d set) (A class) (x set) (h #"d = A -> fe_root ws_xMod d") (s #"ws_isSet A"))
			#"fe_closed ws_xMod x -> fex_in A x"
			'(Lmpd (La1i s) (!! eximd d (exp (iand anr (sylc fex_rootIn anl (Lsyl h anr)))))))
		(theorem F fex_inSucc
			((bound a d set) (A B class) (x set) (h #"a = A -> d = B -> fe_succ a d") (s #"ws_isSet B"))
			#"fe_closed ws_xMod x -> fex_in A x -> fex_in B x"
			'(Lcom12 @ !! eex a @ exp @ Lmpd (La1i s) @ !! eximd d @ exp @ iand anr @ Lmpd
				(sylc h (Lsyl anl anll) anr) (sylc fex_succIn anlr (Lsyl anr anll))))
		(theorem F fex_inUse ((A class) (x t set)) #"fex_in A x -> t = A -> t es. x"
			(fresh '(!! eex a @ exp @ sylc ax_8 (Lsyl (bi1i mSetEq) (sylc Teqtr4 anll anr)) anlr)))
		(theorem F fex_scOf ((bound a d set) (A B class) (h #"d = B -> fe_succ A d"))
			#"a = A -> d = B -> fe_succ a d"
			'(exp @ mpbird (Lsyl fex_succCong anl) (Lsyl h anr)))
		(theorem F fex_iInvoke ((x set)) #"fe_closed ws_xMod x -> fex_in fe_cInvoke x"
			(fresh (list 'fex_inRoot (fex-inj 1 4) 'fex_sInvoke)))
		(theorem F fex_iMz ((x set)) #"fe_closed ws_xMod x -> fex_in mz x"
			(fresh (list 'fex_inRoot (fex-inj 2 4) 'fex_sMz)))
		(theorem F fex_iRet ((x set)) #"fe_closed ws_xMod x -> fex_in ws_xRet x"
			(fresh (list 'fex_inRoot (fex-inj 3 4) 'fex_sRet)))
		(theorem F fex_iBody ((x set)) #"fe_closed ws_xMod x -> fex_in ws_xBody x"
			(fresh
				'(fex_inRoot
					(Lsyl orr @ mpi emptySet @ !! eximd i @ exp @ mEqTrd anl
						(Lsyl Teqcom (mEqTrd (Lsyl fex_bodyEq (Lsyl mZeroBridge anr)) (La1i fex_bodyVal))))
					fex_sBody)))
		(theorem F fex_iTail ((x set)) #"fe_closed ws_xMod x -> fex_in ws_xTail x"
			(fresh
				(list 'Lmpd 'fex_iBody
					(list 'fex_inSucc
						(list 'fex_scOf
							(list 'Lsyl (fex-inj 1 4)
								'(mEqTrd Lid (La1i (Teqcom (fex_set fex_rest fex_sTail)))))) 'fex_sTail))))
		(theorem F fex_iCall ((x set)) #"fe_closed ws_xMod x -> fex_in ws_xCall x"
			(fresh
				(list 'Lmpd 'fex_iTail
					(list 'fex_inSucc
						(list 'fex_scOf
							(list 'Lsyl (fex-inj 1 4)
								'(mEqTrd Lid (La1i (Teqcom (fex_set fex_rest fex_sCall)))))) 'fex_sCall))))
		(theorem F fex_iArm ((x set)) #"fe_closed ws_xMod x -> fex_in ws_xArm x"
			(fresh
				(list 'Lmpd 'fex_iBody
					(list 'fex_inSucc
						(list 'fex_scOf
							(list 'Lsyl (fex-inj 2 4)
								'(iand (La1i (orl fex_op)) (mEqTrd Lid (La1i (Teqcom (fex_set (mEqTr (ws_sndEq fex_imm) ws_sndPr) fex_sArm)))))))
						'fex_sArm))))
		(theorem F fex_iCond ((x set)) #"fe_closed ws_xMod x -> fex_in ws_xCond x"
			(fresh
				(list 'Lmpd 'fex_iArm
					(list 'fex_inSucc
						(list 'fex_scOf
							(list 'Lsyl (fex-inj 1 4)
								'(mEqTrd Lid (La1i (Teqcom (fex_set fex_rest fex_sCond)))))) 'fex_sCond))))
		(theorem F fex_iSeven ((x set)) #"fe_closed ws_xMod x -> fex_in ws_xSeven x"
			(fresh
				(list 'Lmpd 'fex_iCond
					(list 'fex_inSucc
						(list 'fex_scOf
							(list 'Lsyl (fex-inj 1 4)
								'(mEqTrd Lid (La1i (Teqcom (fex_set fex_rest fex_sSeven)))))) 'fex_sSeven))))
		(theorem F fex_iBr ((x set)) #"fe_closed ws_xMod x -> fex_in (fe_brCode mz ws_xSeven) x"
			(fresh
				(list 'Lmpd 'fex_iCond
					(list 'fex_inSucc
						(list 'fex_scOf
							(list 'Lsyl (fex-inj 3 4)
								'(iand (La1i fex_op) (mEqTrd Lid (La1i (Teqcom (fex_set (ws_prEq (ws_prEq mEqId fex_imm) fex_rest) fex_sBr)))))))
						'fex_sBr))))
		(theorem F fex_supK ((t x set)) #"fex_isK t -> fe_closed ws_xMod x -> t es. x"
			(fex-or
				(map (lambda (i) (list 'Lcom12 (list 'Lsyl 'fex_inUse i)))
					'(fex_iInvoke fex_iMz fex_iRet fex_iBody fex_iTail fex_iCall fex_iArm fex_iCond fex_iSeven
						fex_iBr))))
		(theorem F fex_subEq ((t set)) #"t ec. fe_sub ws_xMod <-> fex_isK t"
			(fresh '(ibii (Lsyl fex_subK (bi1i fex_subAt)) (Lsyl (bi2i fex_subAt) (!! iald x fex_supK)))))
		(theorem F fex_blkOf ((A B class))
			#"A = B -> ir_block A fe_S0 (fe_tmpl ws_xMod A) = ir_block B fe_S0 (fe_tmpl ws_xMod B)"
			'(sylc ir_pairEq Lid (sylc ir_pairEq (La1i mEqId) fex_tmplEq)))
		(define fex-codes
			'((1 fex_sInvoke fex_tInvoke 16) (2 fex_sMz fex_tEnd #false) (3 fex_sRet fex_tRet 17)
				(4 fex_sBody fex_tBody 12) (5 fex_sTail fex_tTail 0) (6 fex_sCall fex_tCall 16)
				(7 fex_sArm fex_tArm 10) (8 fex_sCond fex_tCond 15) (9 fex_sSeven fex_tSeven 0)
				(10 fex_sBr fex_tBr 14)))
		(define (fex-bv t) (list 'ir_pairEq 'mEqId (list 'ir_pairEq 'mEqId t)))
		(define (fex-blkFwd k)
			(let ((%m63 k))
				(cond
					((and (mm1-pair? %m63) (mm1-pair? (cdr %m63)) (mm1-pair? (cdr (cdr %m63)))
							(mm1-pair? (cdr (cdr (cdr %m63)))) (mm1-null? (cdr (cdr (cdr (cdr %m63))))))
						(let* ((i (car %m63)) (s (car (cdr %m63))) (t (car (cdr (cdr %m63)))))
							(list 'exp
								(list 'Lsyl (fex-inj i 10) (list 'mEqTrd '(Lsyl anr anl) (list 'mEqTrd '(Lsyl fex_blkOf anr) (list 'La1i (fex-bv t))))))))
					(else (error "match: no arm matches" %m63)))))
		(define (fex-blkBwd k)
			(let ((%m64 k))
				(cond
					((and (mm1-pair? %m64) (mm1-pair? (cdr %m64)) (mm1-pair? (cdr (cdr %m64)))
							(mm1-pair? (cdr (cdr (cdr %m64)))) (mm1-null? (cdr (cdr (cdr (cdr %m64))))))
						(let* ((i (car %m64)) (s (car (cdr %m64))) (t (car (cdr (cdr %m64)))))
							(list 'mpi s
								(list '!! 'eximd 'c (list 'exp (list 'iand (list 'Lsyl '(bi2i fex_subEq) (list 'Lsyl (fex-inj i 10) 'anr)) (list 'mEqTrd 'anl (list 'Lsyl 'Teqcom (list 'mEqTrd '(Lsyl fex_blkOf anr) (list 'La1i (fex-bv t)))))))))))
					(else (error "match: no arm matches" %m64)))))
		(define fex-opc '(Teqeq1d (mEqTrd fex_opEq (La1i fex_op))))
		(define (fex-noMem k)
			(let ((%m65 k))
				(cond
					((and (mm1-pair? %m65) (mm1-pair? (cdr %m65)) (mm1-pair? (cdr (cdr %m65)))
							(mm1-pair? (cdr (cdr (cdr %m65)))) (mm1-null? (cdr (cdr (cdr (cdr %m65))))))
						(let* ((g (car (cdr (cdr (cdr %m65))))))
							(if (mm1-truthy g)
								(list 'a1d (list 'iand (list 'mtbird fex-opc (list 'La1i (fex-ne g 18))) (list 'mtbird fex-opc (list 'La1i (fex-ne g 19)))))
								'absurdr))) (else (error "match: no arm matches" %m65)))))
		(theorem F pub fe_xProgEq () #"fe_prog ws_xMod = fe_xProg"
			(fresh
				(list '!! 'mAbsCong 'b
					(list 'oreqi
						(list 'oreqi
							(list 'oreqi
								(list 'oreqi (list 'ibii (list '!! 'eex 'c (list 'Lmpd '(Lsyl (bi1i fex_subEq) anl) (fex-ord (map fex-blkFwd fex-codes)))) (fex-or (map fex-blkBwd fex-codes))) '(Teqeq2 (ir_pairEq mEqId (ir_pairEq mEqId (ws_ifT ws_xFits)))))
								'Lbiid) 'Lbiid) 'Lbiid))))
		(theorem F pub fe_xNoMem () #"fe_noMem ws_xMod"
			(fresh (list '!! 'ax_gen 'c (list 'Lsyl (fex-or (map fex-noMem fex-codes)) '(bi1i fex_subEq)))))
		(theorem F pub fe_xCompile () #"fe_compile ws_xMod = fe_ok fe_xProg"
			'(mEqTr (ws_ifT (iani ws_xValid fe_xNoMem)) (ws_prEq mEqId fe_xProgEq)))))
