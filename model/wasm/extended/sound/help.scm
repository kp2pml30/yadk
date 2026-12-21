# Transpiled once from R2.2-zf.3/sound/help.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended sound help)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended sound ctx) F) model/wasm/extended/sound/ctx:)
		(only (model wasm core cong) ws-chain ws-cong ws-cong-add ws-subst ws-unfold)
		(prefix (only (model wasm extended sound ctx) ws-cong-table ws-cw) ctx:)
		(only (model wasm extended validation validation) ws-cat ws-ccw ws-cw-of ws-exps ws-proj))
	(export F ws-hp-dj ws-hp-orn ws-hp-disj ws-hp-uncv ws-hp-ex ws-hp-item ws-hp-andsR ws-hp-ands ws-hp-intro ws-hp-rs ws-hp-fld ws-hp-g ws-hp-tysR ws-hp-hN ws-hp-sr ws-hp-fs ws-hp-xs ws-hp-snds ws-hp-xf ws-hp-mz ws-hp-r ws-hp-a ws-hp-root ws-hp-u ws-hp-sg ws-hp-guest ws-cong-table ws-cc ws-cw)
	(begin
		(define F (unit "model/wasm/extended/sound/help"))
		(import-unit F model/wasm/extended/sound/ctx:F)
		(theorem F ws_hpStkCong ((A K A2 K2 class)) #"A = A2 -> K = K2 -> (ws_stk A K <-> ws_stk A2 K2)"
			(mm1-proof (ws-ccw ctx:ws-cw '(ws_stk A K) '(A K) '(A2 K2) 2)))
		(theorem F ws_hpMemCong ((M X X2 class)) #"X = X2 -> (ws_memInv M X <-> ws_memInv M X2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (ctx:ws-cw '(ws_memInv M X) 'X))))
		(define ws-cong-table1 (ws-cong-add ctx:ws-cong-table '((ws_memInv ws_hpMemCong (1)))))
		(theorem F ws_hpFctxCong ((M Root Fs R Fs2 R2 class))
			#"Fs = Fs2 -> R = R2 -> (ws_fctx M Root Fs R <-> ws_fctx M Root Fs2 R2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3) (ws-ccw (ws-cw-of ws-cong-table1) '(ws_fctx M Root Fs R) '(Fs R) '(Fs2 R2) 2))))
		(theorem F ws_hpLctxCong ((F L R Ls G Z L2 R2 Ls2 G2 Z2 class))
			#"L = L2 -> R = R2 -> Ls = Ls2 -> G = G2 -> Z = Z2 -> (ws_lctx F L R Ls G Z <-> ws_lctx F L2 R2 Ls2 G2 Z2)"
			(mm1-proof
				(ws-ccw (ws-cw-of ws-cong-table1) '(ws_lctx F L R Ls G Z) '(L R Ls G Z) '(L2 R2 Ls2 G2 Z2) 5)))
		(define ws-cong-table2 (ws-cong-add ws-cong-table1 '((ws_fctx ws_hpFctxCong (2 3)))))
		(theorem F ws_hpGuestCong ((M Root L R G Z W Ls Fs Mem L2 R2 G2 Z2 W2 Ls2 Fs2 Mem2 class))
			#"L = L2 -> R = R2 -> G = G2 -> Z = Z2 -> W = W2 -> Ls = Ls2 -> Fs = Fs2 -> Mem = Mem2 -> (ws_guest M Root L R G Z W Ls Fs Mem <-> ws_guest M Root L2 R2 G2 Z2 W2 Ls2 Fs2 Mem2)"
			(mm1-proof
				(ws-ccw (ws-cw-of ws-cong-table2) '(ws_guest M Root L R G Z W Ls Fs Mem) '(L R G Z W Ls Fs Mem)
					'(L2 R2 G2 Z2 W2 Ls2 Fs2 Mem2) 8)))
		(theorem F ws_hpCtypeCong ((F L R G C A Z L2 R2 G2 C2 A2 Z2 class))
			#"L = L2 -> R = R2 -> G = G2 -> C = C2 -> A = A2 -> Z = Z2 -> (ws_ctype F L R G C A Z <-> ws_ctype F L2 R2 G2 C2 A2 Z2)"
			(mm1-proof
				(ws-ccw (ws-cw-of ws-cong-table2) '(ws_ctype F L R G C A Z) '(L R G C A Z) '(L2 R2 G2 C2 A2 Z2) 6)))
		(define ws-cong-table3 (ws-cong-add ws-cong-table2 '((ws_guest ws_hpGuestCong (2 3 4 5 6 7 8 9)))))
		(theorem F ws_hpStyCong ((M Root S S2 class)) #"S = S2 -> (ws_sty M Root S <-> ws_sty M Root S2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) ((ws-cw-of ws-cong-table3) '(ws_sty M Root S) 'S))))
		# the table with all of this unit's rules, and its provers
		(define ws-cong-table (ws-cong-add ws-cong-table3 '((ws_sty ws_hpStyCong (2)) (ws_next ws_nextCong (2)))))
		(define-values (ws-cc ws-cw) (ws-cong ws-cong-table))
		(theorem F ws_hpExd
			((G wff) (bound x set) (A class) (p (wff x)) (q wff) (h #"x = A -> (p <-> q)")
				(hs #"G -> ws_isSet A") (hq #"G -> q"))
			#"G -> E. x p"
			'(!! opsUse a hs @ ! put x a _ _ @ exp @ mpbird
				(Lsyl h @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)) (Lsyl hq (Lsyl anl anr))))
		(theorem F ws_hpRunSet
			((G wff) (C K V L F U Mem class) (h1 #"G -> ws_isSet C") (h2 #"G -> ws_isSet K")
				(h3 #"G -> ws_isSet V") (h4 #"G -> ws_isSet L") (h5 #"G -> ws_isSet F")
				(h6 #"G -> ws_isSet U") (h7 #"G -> ws_isSet Mem"))
			#"G -> ws_isSet (ws_run C K V L F U Mem)"
			'(sylc ws_prSet (La1i (ws_natSet pZeroNat)) @ sylc ws_prSet h1 @ sylc ws_prSet h2 @ sylc ws_prSet
				h3 @ sylc ws_prSet h4 @ sylc ws_prSet h5 @ sylc ws_prSet h6 h7))
		(define (ws-hp-dj k n e) (if (= n 1) e (if (= k n) (mm1-nth 2 e) (ws-hp-dj k (- n 1) (mm1-nth 1 e)))))
		(define (ws-hp-orn k p) (if (= k 0) p (list 'orld (ws-hp-orn (- k 1) p))))
		(define (ws-hp-disj k n p) (ws-hp-orn (- n k) (if (= k 1) p (list 'orrd p))))
		(define (ws-hp-uncv e x)
			(if (pair? e)
				(if (equal? (car e) 'cv) (if (equal? (mm1-nth 1 e) x) x e)
					(map (lambda (y) (ws-hp-uncv y x)) e)) e))
		(define (ws-hp-ex p ws ss pf)
			(mm1-lazy
				(let ((%m10 p))
					(cond
						((and (pair? %m10) (equal? (car %m10) 'wex) (pair? (cdr %m10))
								(pair? (cdr (cdr %m10))) (null? (cdr (cdr (cdr %m10)))))
							(let* ((x (car (cdr %m10))) (b (car (cdr (cdr %m10)))))
								(let* ((c (ws-hp-uncv b x))) (tac-bind (ws-cw c x) (lambda (%v12) (tac-bind (ws-hp-ex (ws-subst c (list x) (list (car ws))) (cdr ws) (cdr ss) pf) (lambda (%v13) (tac-return (list 'ws_hpExd %v12 (car ss) %v13)))))))))
						(#true (tac-return pf)) (else (mm1-error "match: no arm matches" %m10))))))
		(define (ws-hp-item x) (if (equal? x 'e) '(La1i mEqId) x))
		(define (ws-hp-andsR acc xs)
			(if (null? xs) acc (ws-hp-andsR (list 'iand acc (ws-hp-item (car xs))) (cdr xs))))
		(define (ws-hp-ands xs) (ws-hp-andsR (ws-hp-item (car xs)) (cdr xs)))
		(define (ws-hp-intro k s ws ss xs)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (ws-unfold (list 'ws_sty 'M 'Root s))
							(lambda (%v17) (tac-return (ws-hp-dj k 5 %v17))))
						(lambda (%v18) (ws-hp-ex %v18 ws ss (ws-hp-ands xs))))
					(lambda (%v19) (tac-return (ws-hp-disj k 5 %v19))))))
		(define (ws-hp-rs j p) (if (= j 0) p (list 'Lsyl 'ws_prSetR (ws-hp-rs (- j 1) p))))
		(define (ws-hp-fld i p) (if (= i 6) (ws-hp-rs 7 p) (list 'Lsyl 'ws_prSetL (ws-hp-rs (+ i 1) p))))
		# Introductions of the five forms of `ws_sty`
		(theorem F pub ws_styRootCall ((M Root K W U Mem class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tCall mz) mz) K W mz mz U Mem) -> ws_valid M -> ws_stk (ws_rev (ws_params (ws_f0 M))) K -> Root = ws_rev (ws_results (ws_f0 M)) -> ws_memInv M Mem -> ws_sty M Root (ws_run (ws_cons (ws_inst ws_tCall mz) mz) K W mz mz U Mem)"
			(mm1-proof
				(let* ((s (ws-proj 1 5)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(tac-bind
							(ws-hp-intro 1 '(ws_run (ws_cons (ws_inst ws_tCall mz) mz) K W mz mz U Mem)
								'(K W U Mem) (map (lambda (i) (ws-hp-fld i s)) '(1 2 5 6))
								(list 'e (ws-proj 2 5) (ws-proj 3 5) (ws-proj 4 5) (ws-proj 5 5)))
							(lambda (%v20) (tac-return (ws-exps 5 %v20))))))))
		(theorem F pub ws_styRootEnd ((M Root K W U Mem class))
			#"ws_isSet (ws_run mz K W mz mz U Mem) -> ws_stk Root K -> ws_memInv M Mem -> ws_sty M Root (ws_run mz K W mz mz U Mem)"
			(mm1-proof
				(let* ((s (ws-proj 1 3)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(tac-bind
							(ws-hp-intro 2 '(ws_run mz K W mz mz U Mem) '(K W U Mem)
								(map (lambda (i) (ws-hp-fld i s)) '(1 2 5 6))
								(list 'e (ws-proj 2 3) (ws-proj 3 3)))
							(lambda (%v22) (tac-return (ws-exps 3 %v22))))))))
		(theorem F ws_hpLctxSet ((F L R Ls G Z class)) #"ws_lctx F L R Ls G Z -> ws_isSet (ws_lc Ls G Z)"
			'(!! eex s @ !! eex t @ !! eex k @ Lsyl iex (Lsyl anr anl)))
		(theorem F pub ws_styGuest ((M Root L R G Z W Ls Fs Mem C A K U class))
			#"ws_isSet (ws_run C K W Ls Fs U Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_ctype (ws_funcs M) L R G C A Z -> ws_stk A K -> ws_sty M Root (ws_run C K W Ls Fs U Mem)"
			(mm1-proof
				(let*
					((s (ws-proj 1 4))
						(lc (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (ws-proj 2 4)))))
						(lw (list 'Lsyl 'anr (list 'Lsyl 'anl (ws-proj 2 4))))
						(ls (list 'Lsyl 'ws_hpLctxSet lc)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(tac-bind
							(ws-hp-intro 3 '(ws_run C K W Ls Fs U Mem) '(C K W Ls Fs U Mem L R G Z A)
								(ws-cat (map (lambda (i) (ws-hp-fld i s)) '(0 1 2 3 4 5 6)) (list (list 'Lsyl 'ws_tysSet (list 'Lsyl 'ws_stkTys lw)) (list 'Lsyl 'anr (list 'Lsyl 'ws_lctxSeq lc)) (list 'Lsyl 'ws_prSetL (list 'Lsyl 'ws_prSetR ls)) (list 'Lsyl 'ws_prSetR (list 'Lsyl 'ws_prSetR ls)) (list 'Lsyl 'ws_tysSet (list 'Lsyl 'ws_stkTys (ws-proj 4 4)))))
								(list 'e (ws-proj 2 4) (ws-proj 3 4) (ws-proj 4 4)))
							(lambda (%v24) (tac-return (ws-exps 4 %v24))))))))
		(theorem F pub ws_styOk ((M Root K Mem class))
			#"ws_isSet (ws_ok K Mem) -> ws_stk Root K -> ws_memInv M Mem -> ws_sty M Root (ws_ok K Mem)"
			(mm1-proof
				(let* ((s (ws-proj 1 3)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(tac-bind
							(ws-hp-intro 4 '(ws_ok K Mem) '(K Mem)
								(list (list 'Lsyl 'ws_prSetL (list 'Lsyl 'ws_prSetR s)) (list 'Lsyl 'ws_prSetR (list 'Lsyl 'ws_prSetR s)))
								(list 'e (ws-proj 2 3) (ws-proj 3 3)))
							(lambda (%v26) (tac-return (ws-exps 3 %v26))))))))
		(theorem F pub ws_styBudget ((M Root Mem class))
			#"ws_isSet Mem -> ws_memInv M Mem -> ws_sty M Root (ws_budget Mem)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(tac-bind
						(ws-hp-intro 5 '(ws_budget Mem) '(Mem) (list (ws-proj 1 2))
							(list '(orld (La1i mEqId)) (ws-proj 2 2)))
						(lambda (%v28) (tac-return (ws-exps 2 %v28)))))))
		(theorem F pub ws_styBounds ((M Root Mem class))
			#"ws_isSet Mem -> ws_memInv M Mem -> ws_sty M Root (ws_bounds Mem)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(tac-bind
						(ws-hp-intro 5 '(ws_bounds Mem) '(Mem) (list (ws-proj 1 2))
							(list '(orrd (La1i mEqId)) (ws-proj 2 2)))
						(lambda (%v30) (tac-return (ws-exps 2 %v30)))))))
		(theorem F ws_hpLeApp ((R K class)) #"ws_tys R -> ws_tys K -> ws_le (ws_len R) (ws_len (ws_app R K))"
			(let* ((nn '(Lsyl seq_nat (Lsyl ws_tysSeq anl))) (nj '(Lsyl seq_nat (Lsyl ws_tysSeq anr))))
				`(exp
					(mpbird
						(Lsyl ordLtCongR
							(Lsyl Tsuceq
								(Lsyl ws_lenOf (sylc ws_appSeq (Lsyl ws_tysSeq anl) (Lsyl ws_tysSeq anr)))))
						(mpbird (Lsyl ordLtCongR (opsSym (mEqTrd (DaddSass ,nn ,nj) (sylc pAddS ,nn ,nj))))
							(bytes_catBoundA ,nj ,nn (Lsyl ordLtSuccSelf ,nn)))))))
		(theorem F ws_hpRet
			((G wff) (Kr Fs Mem R K class) (h1 #"G -> ~ Fs = mz") (h2 #"G -> ws_fN (ws_fst Fs) = ws_len R")
				(h3 #"G -> ws_tys R") (h4 #"G -> ws_tys K") (h5 #"G -> ws_stk (ws_app R K) Kr"))
			#"G -> ws_return Kr Fs Mem = ws_run (ws_fResume (ws_fst Fs)) (ws_app (seq_take Kr (ws_len R)) (ws_fOuter (ws_fst Fs))) (ws_fVars (ws_fst Fs)) (ws_fLabels (ws_fst Fs)) (ws_snd Fs) (ws_fUsed (ws_fst Fs)) Mem"
			'(mEqTrd (Lsyl ws_ifF h1) @ mEqTrd
				(Lsyl ws_ifT @ mpbird (sylc ws_leCong h2 (Lsyl ws_stkLen h5)) (sylc ws_hpLeApp h3 h4)) @
				ws_runEqd (La1i mEqId) (sylc ws_appEq (sylc ws_takeEq (La1i mEqId) h2) (La1i mEqId))
				(La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId)))
		(define (ws-hp-g k) (list 'Lsyl (ws-proj k 8) 'anl))
		(define ws-hp-tysR '(Lsyl anl (Lsyl anl (Lsyl anr anr))))
		(define ws-hp-hN '(Lsyl anr (Lsyl anl (Lsyl anr anr))))
		(define ws-hp-sr
			`(Lsyl anl (Lsyl anl (Lmpd ,(ws-hp-g 6) (sylc ws_stkSplit ,ws-hp-tysR ,(ws-hp-g 7))))))
		(define ws-hp-fs `(Lsyl anl (Lsyl anl (Lsyl ws_fctxSet ,(ws-hp-g 5)))))
		(define ws-hp-xs `(Lsyl ws_fstSet ,ws-hp-fs))
		(define (ws-hp-snds k p) (if (= k 0) p (list 'Lsyl 'ws_sndSet (ws-hp-snds (- k 1) p))))
		(define (ws-hp-xf k) (list 'Lsyl 'ws_fstSet (ws-hp-snds k ws-hp-xs)))
		(define ws-hp-mz '(La1i (ws_natSet pZeroNat)))
		(define (ws-hp-r k) (list 'Lsyl (ws-proj k 6) 'anr))
		(define (ws-hp-a p) (list 'Lsyl p 'anl))
		(define ws-hp-root
			`(exp
				(mpbird
					(Lsyl ws_hpStyCong
						(ws_runEqd ,(ws-hp-r 4)
							(mEqTrd (sylc ws_appEq (La1i mEqId) ,(ws-hp-r 6))
								(Lsyl ws_appEmptyR (Lsyl ws_stkSeq ,(ws-hp-a ws-hp-sr)))) (La1i mEqId)
							,(ws-hp-r 5) ,(ws-hp-r 1) (La1i mEqId) (La1i mEqId)))
					,(ws-chain 'ws_styRootEnd
						(list
							(list 'ws_hpRunSet ws-hp-mz (list 'Lsyl 'ws_stkSet (ws-hp-a ws-hp-sr))
								(ws-hp-a (ws-hp-xf 3)) ws-hp-mz ws-hp-mz (ws-hp-a (ws-hp-snds 5 ws-hp-xs))
								(ws-hp-a (ws-hp-g 2)))
							(list 'mpbid (list 'sylc 'ws_hpStkCong (ws-hp-r 3) '(La1i mEqId))
								(ws-hp-a ws-hp-sr)) (ws-hp-a (ws-hp-g 8)))))))
		(define (ws-hp-u p) (list 'Lsyl p '(Lsyl anl anl)))
		(define ws-hp-sg (list 'sylc 'ws_stkApp (ws-hp-u ws-hp-sr) '(Lsyl anr (Lsyl anl anr))))
		(define ws-hp-guest
			`(impd
				(exp
					(Lcom12
						(!! eex l1
							(!! eex g1
								(!! eex z1 (!! eex o1 (Lcom12 (exp ,(ws-chain 'ws_styGuest (list (list 'ws_hpRunSet (ws-hp-u (ws-hp-xf 1)) (list 'Lsyl 'ws_stkSet ws-hp-sg) (ws-hp-u (ws-hp-xf 3)) (ws-hp-u (ws-hp-xf 4)) (ws-hp-u (list 'Lsyl 'ws_sndSet ws-hp-fs)) (ws-hp-u (ws-hp-snds 5 ws-hp-xs)) (ws-hp-u (ws-hp-g 2))) (list 'iand (list 'iand (list 'iand (list 'iand (list 'iand (ws-hp-u (ws-hp-g 3)) '(Lsyl anr anl)) (ws-hp-u '(Lsyl anr (Lsyl anl anr)))) '(Lsyl anl (Lsyl anl (Lsyl anl anr)))) '(Lsyl anr anr)) (ws-hp-u (ws-hp-g 8))) '(Lsyl anr (Lsyl anl (Lsyl anl anr))) ws-hp-sg))))))))))))
		# Returning `R ++ K` operands to the top frame gives a typed state
		(theorem F pub ws_hReturn ((M Root R K Kr Fs Mem class))
			#"ws_isSet Kr -> ws_isSet Mem -> ws_valid M -> ~ Fs = mz -> ws_fctx M Root Fs R -> ws_stk (ws_app R K) Kr -> ws_tys K -> ws_memInv M Mem -> ws_sty M Root (ws_return Kr Fs Mem)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28)
				(ws-exps 8
					`(Lmpd (sylc ws_fctxPop ,(ws-proj 5 8) ,(ws-proj 4 8))
						(Lcom12
							(!! eex r
								(Lcom12 (exp (mpbird (Lsyl ws_hpStyCong (ws_hpRet ,(ws-hp-g 4) ,ws-hp-hN ,ws-hp-tysR ,(ws-hp-g 7) ,(ws-hp-g 6))) (Lmpd (Lsyl anr (Lsyl anr anr)) (eord ,ws-hp-root ,ws-hp-guest)))))))))))
		# Entering function `Fn` (table entry `I`) on frames `Fs` typed for its results, with arguments `Ka` (stack order)
		(theorem F pub ws_hEntry ((M Root I Fn Fs Ka U Mem class))
			#"ws_isSet Fs -> ws_isSet U -> ws_isSet Mem -> ws_valid M -> ws_nth (ws_funcs M) I Fn -> ~ Fs = mz -> ws_fctx M Root Fs (ws_rev (ws_results Fn)) -> ws_stk (ws_rev (ws_params Fn)) Ka -> ws_memInv M Mem -> ws_sty M Root (ws_run (ws_body Fn) bytes_empty (ws_app (ws_rev Ka) (seq_rep mz (ws_len (ws_locals Fn)))) mz Fs U Mem)"
			(let*
				((p (lambda (k) (ws-proj k 9))) (vf (list 'sylc 'ws_validFunc (p 4) (p 5)))
					(fo (list 'Lsyl 'anl (list 'Lsyl 'anl vf))) (ty (list 'Lsyl 'ws_funcOkTys fo))
					(sl
						`(sylc ws_stkApp
							(mpbid (sylc ws_hpStkCong (Lsyl ws_revRev (Lsyl anl (Lsyl anl ,ty))) (La1i mEqId))
								(Lsyl ws_stkRev ,(p 8))) (Lsyl ws_stkRep (Lsyl anr ,ty)))))
				(ws-exps 9
					(ws-chain 'ws_styGuest
						(list
							(list 'ws_hpRunSet (list 'Lsyl 'ws_fstSet (ws-hp-snds 3 (list 'Lsyl 'anr vf)))
								'(La1i (ws_tysSet ws_tysEmpty)) (list 'Lsyl 'ws_stkSet sl) ws-hp-mz (p 1)
								(p 2) (p 3))
							(list 'iand
								(list 'iand (list 'iand (list 'iand (list 'iand (p 4) (p 6)) (p 7)) (list 'Lsyl 'ws_lctxBase (list 'Lsyl 'ws_tysRev (list 'Lsyl 'anr (list 'Lsyl 'anl ty))))) sl)
								(p 9)) (list 'Lsyl 'ws_ctypeDer (list 'Lsyl 'ws_derBody fo))
							'(La1i ws_stkEmpty))))))))
