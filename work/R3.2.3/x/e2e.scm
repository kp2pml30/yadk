# Transpiled once from R3.2.3/x/e2e.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 x accept) F) R3.2.3/x/accept:)
		(prefix (only (R3.2.3 x exit) F) R3.2.3/x/exit:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 fe xsim) append)
		(only (R3.1.1 fe xworld) few-cell fl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cong ws-cong-table)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat bkM-suc)
		(only (R3.2.3 x xiLib) xic-w)
		(only (R3.2.3 x xsLib) xic-tab)
		(only (R3.2.3 x xsLib) snum-x xs-ballFrom xs-cnat xs-dropP xs-ev xs-is xs-nth xs-nthP xs-range)
		(only (R3.2.3 x xsPf) xf-tag))
	(export F xe-reg xe-W xe-E xe-RE xe-RU xe-CASES xe-out xe-elim xe-cell xe-tab xe-rep xe-bits xe-ltB xe-nltB xe-selB xe-os xe-ls xe-h xe-at xe-tq xe-ET xe-eel xe-t4 xe-t3 xe-t2 xe-t1 xe-t0 xe-ps xe-eq xe-entA xe-entB)
	(begin
		(define F (unit "R3.2.3/x/e2e"))
		(import-unit F R3.2.3/x/accept:F)
		(import-unit F R3.2.3/x/exit:F)
		# Source side: the machine of `xc_L` is the one of `fe_xProg`; a safe exit is a bit exit
		# R2.2-zf.1b's congruence table with this file's rules, each (xe-reg ..) a new xe-ws, and ws-cw, ws-cc on it
		(define xe-ws ws-cong-table)
		(define (xe-reg tab name lem i) (put tab name (list lem (list i))))
		(define (xe-cw tab e v) (receive (ws-cong tab) (lambda (cc cw) (cw e v))))
		(define (xe-cc tab e v) (receive (ws-cong tab) (lambda (cc cw) (cc e v))))
		(theorem F xe_opTyP ((P P2 class) (f q r set)) #"P = P2 -> (ir_opTy P f q r <-> ir_opTy P2 f q r)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xe-cw xe-ws '(ir_opTy P f q r) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_opTy 'xe_opTyP 0))
		(theorem F xe_valP ((V P P2 class) (t x set)) #"P = P2 -> (ir_val V P t x <-> ir_val V P2 t x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xe-cw xe-ws '(ir_val V P t x) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_val 'xe_valP 1))
		(theorem F xe_gateP ((V P P2 class) (f x set)) #"P = P2 -> (ir_gate V P f x <-> ir_gate V P2 f x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xe-cw xe-ws '(ir_gate V P f x) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_gate 'xe_gateP 1))
		(theorem F xe_effGP ((V P P2 class) (f q set)) #"P = P2 -> (ir_effG V P f q <-> ir_effG V P2 f q)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xe-cw xe-ws '(ir_effG V P f q) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_effG 'xe_effGP 1))
		(theorem F xe_tyStepP ((V P P2 class) (c d set))
			#"P = P2 -> (ir_tyStep V P c d <-> ir_tyStep V P2 c d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xe-cw xe-ws '(ir_tyStep V P c d) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_tyStep 'xe_tyStepP 1))
		(theorem F xe_tyWP ((V P P2 class)) #"P = P2 -> ir_tyW V P = ir_tyW V P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xe-cc xe-ws '(ir_tyW V P) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_tyW 'xe_tyWP 1))
		(theorem F xe_typedP ((V P P2 class) (l L set)) #"P = P2 -> (ir_typed V P l L <-> ir_typed V P2 l L)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (xe-cw xe-ws '(ir_typed V P l L) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_typed 'xe_typedP 1))
		(theorem F xe_stepP ((V P P2 class) (s d set)) #"P = P2 -> (ir_step V P s d <-> ir_step V P2 s d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18) (xe-cw xe-ws '(ir_step V P s d) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_step 'xe_stepP 1))
		(theorem F xe_termP ((V P P2 class) (s o set)) #"P = P2 -> (ir_term V P s o <-> ir_term V P2 s o)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (xe-cw xe-ws '(ir_term V P s o) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_term 'xe_termP 1))
		(theorem F xe_intP ((V P P2 class)) #"P = P2 -> ir_int V P = ir_int V P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xe-cc xe-ws '(ir_int V P) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_int 'xe_intP 1))
		(theorem F xe_outP ((V P P2 class) (s o set)) #"P = P2 -> (ir_out V P s o <-> ir_out V P2 s o)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xe-cw xe-ws '(ir_out V P s o) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_out 'xe_outP 1))
		(theorem F xe_denP ((V P P2 class)) #"P = P2 -> ir_den V P = ir_den V P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (xe-cc xe-ws '(ir_den V P) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_den 'xe_denP 1))
		(theorem F xe_tstepP ((P P2 class) (s d set)) #"P = P2 -> (ir_tstep P s d <-> ir_tstep P2 s d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) (xe-cw xe-ws '(ir_tstep P s d) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_tstep 'xe_tstepP 0))
		(theorem F xe_tWP ((P P2 class)) #"P = P2 -> ir_tW P = ir_tW P2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xe-cc xe-ws '(ir_tW P) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_tW 'xe_tWP 0))
		(theorem F xe_validP ((P P2 class)) #"P = P2 -> (ir_valid P <-> ir_valid P2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) (xe-cw xe-ws '(ir_valid P) 'P))))
		(define xe-ws (xe-reg xe-ws 'ir_valid 'xe_validP 0))
		(theorem F xe_machP ((V P P2 class)) #"P = P2 -> ir_machine V P = ir_machine V P2"
			(mm1-proof (mm1-with-dummies (aux1) (xe-cc xe-ws '(ir_machine V P) 'P))))
		(theorem F xe_mach () #"ir_machine word_V (bk_prog xs_L) = ir_machine word_V fe_xProg"
			'(ax_mp xs_prog xe_machP))
		(theorem F xe_reach ((c d set))
			#"yReach (ir_machine word_V (bk_prog xs_L)) c d -> yReach (ir_machine word_V fe_xProg) c d"
			'(bi1i (ax_mp xe_mach fev_reachP)))
		(theorem F xe_run ((c o set))
			#"yRun (ir_machine word_V (bk_prog xs_L)) c o -> yRun (ir_machine word_V fe_xProg) c o"
			'(bi1i (ax_mp xe_mach fev_runP)))
		# The WASM side: a run of `fe_xProg` from R3.1.1's start that exits does so with bit 0 under budget 8, 1 under 7
		(theorem F xe_wRetC ((M B Args K K2 class)) #"K = K2 -> (fe_wRet M B Args K <-> fe_wRet M B Args K2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xe-cw xe-ws '(fe_wRet M B Args K) 'K))))
		(theorem F xe_wRet8 ((bound k set)) #"E. k fe_wRet ws_xMod ws_n8 ws_xArgs k"
			'(xs_ex1 fes_sevSet xe_wRetC fes_wRet8))
		(define xe-W '(Lsyl anl anl))
		(define xe-E '(Lsyl anr anl))
		(define xe-RE '(Lsyl xe_reach (Lsyl anl (Lsyl anl anr))))
		(define xe-RU '(Lsyl xe_run (Lsyl anr (Lsyl anl anr))))
		(define (xe-CASES sim)
			(list 'Lmpd '(Lsyl anr anr)
				(list 'Lsyl 'xe_exit
					(list 'Lmpd xe-RU
						(list 'Lmpd xe-RE
							(list 'Lsyl 'xe_safeU
								(list 'Lsyl 'anl (list 'Lsyl 'anl (list 'sylc sim xe-W xe-E)))))))))
		(define (xe-out th) (list 'Lmpd xe-RU (list 'Lmpd xe-RE (list 'sylc th xe-W xe-E))))
		(define (xe-elim x)
			(list 'Lmpd '(Lsyl anr anr)
				(list 'Lsyl (list 'Lcom12 (list '!! 'eex 'c (list '!! 'eex 'o (list 'Lcom12 (list 'exp x)))))
					'anl)))
		(theorem F xe_fin8 ((c0 w tr bit set) (bound c o k set))
			#"fe_world word_V fe_xProg ws_n8 w -> fe_entry ws_xMod ws_xArgs c0 w -> zEmpty tr /\ E. c E. o ((yReach (ir_machine word_V (bk_prog xs_L)) c0 c /\ yRun (ir_machine word_V (bk_prog xs_L)) c o) /\ yExit word_V o bit) -> zEmpty tr /\ (bit = mz /\ E. k fe_wRet ws_xMod ws_n8 ws_xArgs k)"
			(with-dummies (aux1 aux2 aux3)
				(list 'exp
					(list 'exp
						(list 'iand '(Lsyl anl anr)
							(list 'iand
								(xe-elim (list 'Lmpd (xe-CASES 'fe_xSim8) (list 'eord '(La1i anl) (list 'exp (list 'sylc 'absurd (list 'Lsyl 'anl (list 'Lsyl (xe-out 'fe_xOut8) 'anl)) '(Lsyl anr anr))))))
								'(La1i xe_wRet8)))))))
		(theorem F xe_fin7 ((c0 w tr bit set) (bound c o set))
			#"fe_world word_V fe_xProg ws_n7 w -> fe_entry ws_xMod ws_xArgs c0 w -> zEmpty tr /\ E. c E. o ((yReach (ir_machine word_V (bk_prog xs_L)) c0 c /\ yRun (ir_machine word_V (bk_prog xs_L)) c o) /\ yExit word_V o bit) -> zEmpty tr /\ (bit = u1 /\ fe_wTrap ws_xMod ws_n7 ws_xArgs)"
			(with-dummies (aux1 aux2 aux3)
				(list 'exp
					(list 'exp
						(list 'iand '(Lsyl anl anr)
							(list 'iand
								(xe-elim (list 'Lmpd (xe-CASES 'fe_xSim7) (list 'eord (list 'exp (list 'sylc 'absurd (list 'Lsyl (xe-out 'fe_xOut7) 'anl) '(Lsyl anr anr))) '(La1i anl))))
								'(La1i fes_wTrap7)))))))
		# The bank of R3.1.1's world witness `fe_xWorld`: the stack table `o`, the budget bits `b`, all other tables `z`
		(def F local xe_G ((B class) (g d w z o b set)) wff
			#"zOp g d w /\ few_bankP d z o b /\ z = few_tab cz mz mz /\ o = few_tab (ms mz) (pMul (ms mz) u100000000) mz /\ b = few_tab (few_lt B) c1 cz")
		(theorem F xe_msMem ((i set)) #"i ec. ms mz -> i = mz"
			'(Lsyl (eori (ax_mp mNoBits absurd) Lid)
				(bi1i (!! mBeta aux1 (oreqd (ibid ax_8b (Lsyl ax_8b eqcom)) (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F xe_sZ ((N class) (i x set)) #"i = N -> x = mz -> few_sel cz mz mz i x"
			'(exp @ orrd @ iand (La1i ir_czNoMem) anr))
		(theorem F xe_sO0 ((i x set))
			#"i = mz -> x = pMul (ms mz) u100000000 -> few_sel (ms mz) (pMul (ms mz) u100000000) mz i x"
			'(exp @ orld @ iand (Lsyl few_inOne anl) anr))
		(theorem F xe_sO1 ((N class) (i x set) (hlt #"paLT mz N"))
			#"i = N -> x = mz -> few_sel (ms mz) (pMul (ms mz) u100000000) mz i x"
			'(exp @ orrd @ iand
				(mtd (La1i (ax_mp pZeroNat ordIrrefl))
					(exp @ mpbid (Lsyl ordLtCongR (mEqTrd (Lsyl Teqcom anll) (Lsyl xe_msMem anr))) (La1i hlt)))
				anr))
		(theorem F xe_sB1 ((B N class) (i x set) (hlt #"paLT N B"))
			#"i = N -> x = c1 -> few_sel (few_lt B) c1 cz i x"
			'(exp @ orld @ iand (Lsyl (bi2i few_ltAt) (mpbird (Lsyl word_ltCongL anl) (La1i hlt))) anr))
		(theorem F xe_sB0 ((B N class) (i x set) (hn #"~ paLT N B"))
			#"i = N -> x = cz -> few_sel (few_lt B) c1 cz i x"
			'(exp @ orrd @ iand
				(mtd (La1i hn) (exp @ mpbid (Lsyl word_ltCongL anll) (Lsyl (bi1i few_ltAt) anr))) anr))
		(theorem F xe_cellI
			((C A K L N X class) (i set) (bound x set) (hn #"bk_nth C N X") (nX #"pNat X")
				(hs #"i = N -> x = X -> few_sel A K L i x"))
			#"i = N -> A. x (bk_nth C i x -> finiteNat x /\ few_sel A K L i x)"
			(let* ((XEQ '(sylc xi_nthFun (mpbid (Lsyl xi_nthCongJ anl) anr) (La1i hn))))
				`(iald (exp (iand (Lsyl xi_fin (mpbird (Lsyl bNatCong ,XEQ) (La1i nX))) (sylc hs anl ,XEQ))))))
		# `xs_bS` with the instance as an implication from `m = N`
		(theorem F xe_bS
			((bound m set) (N N2 class) (P (wff m)) (n #"pNat N") (e #"ms N = N2")
				(h #"A. m (word_below N m -> P)") (q #"m = N -> P"))
			#"A. m (word_below N2 m -> P)"
			'(ax_gen @ Lmpd
				(mpbid (sylc xi_ltSucc (Lsyl indNatCv anl) (La1i n)) (mpbird (La1i (ordLtCongR e)) anr)) @
				eord (exp @ Lsyl (ax_mp h eal) (iand anll anr)) (exp @ Lsyl q anr)))
		(define (xe-cell els k s)
			(mm1-lazy
				(tac-bind (xs-nth (mm1-efn xf-tag) els k)
					(lambda (%v21)
						(tac-bind (xs-cnat (nth k els))
							(lambda (%v22) (tac-return (list 'xe_cellI %v21 %v22 s))))))))
		(define (xe-tab pre)
			(mm1-lazy
				(refine
					(foldl (xs-range 0 16) 'xs_b0
						(lambda (acc k)
							(list 'xe_bS (bkM-nat k) (bkM-suc k) acc
								(string->symbol (string-append pre (mm1-string k)))))))))
		(define (xe-rep n x) (if (= n 0) '() (cons x (xe-rep (- n 1) x))))
		(define (xe-bits n) (append (xe-rep n '(c1)) (xe-rep (- 16 n) '(cz))))
		(define (xe-ltB k b ev) (list 'mpbir (list 'ordLtCongR ev) (bkM-lt k b)))
		(define (xe-nltB k b ev)
			(list 'mt (list 'bi1i (list 'ordLtCongR ev))
				(if (= k b) (list 'ax_mp (bkM-nat b) 'ordIrrefl)
					(list 'ax_mp (bkM-lt b k) (list 'ax_mp (bkM-nat b) 'xs_asym)))))
		(define (xe-selB b bexp k)
			(mm1-lazy
				(tac-bind (tac-bind (xs-ev bexp) (lambda (%v25) (tac-return (nth 1 %v25))))
					(lambda (ev)
						(tac-return
							(if (< k b) (list 'xe_sB1 (xe-ltB k b ev)) (list 'xe_sB0 (xe-nltB k b ev))))))))
		(define xe-os (cons '(pMul (ms (mz)) (u100000000)) (xe-rep 15 '(mz))))
		# Cell `i` of a declared table holds a natural that the bank table holds at `i`
		(def F local xe_PZ ((i set) (dummy x set)) wff
			#"A. x (bk_nth xs_z16 i x -> finiteNat x /\ few_sel cz mz mz i x)")
		(def F local xe_PO ((i set) (dummy x set)) wff
			#"A. x (bk_nth (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz) i x -> finiteNat x /\ few_sel (ms mz) (pMul (ms mz) u100000000) mz i x)")
		(def F local xe_PB8 ((i set) (dummy x set)) wff
			#"A. x (bk_nth (xs_c16 c1 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz) i x -> finiteNat x /\ few_sel (few_lt ws_n8) c1 cz i x)")
		(def F local xe_PB7 ((i set) (dummy x set)) wff
			#"A. x (bk_nth (xs_c16 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz cz) i x -> finiteNat x /\ few_sel (few_lt ws_n7) c1 cz i x)")
		(theorem F xe_cZ_0 ((i set)) #"i = mz -> xe_PZ i"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xe-cell (xe-rep 16 '(mz)) 0 'xe_sZ))))
		(theorem F xe_cZ_1 ((i set)) #"i = Tb1 mz -> xe_PZ i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xe-cell (xe-rep 16 '(mz)) 1 'xe_sZ))))
		(theorem F xe_cZ_2 ((i set)) #"i = Tb0 (Tb1 mz) -> xe_PZ i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xe-cell (xe-rep 16 '(mz)) 2 'xe_sZ))))
		(theorem F xe_cZ_3 ((i set)) #"i = Tb1 (Tb1 mz) -> xe_PZ i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xe-cell (xe-rep 16 '(mz)) 3 'xe_sZ))))
		(theorem F xe_cZ_4 ((i set)) #"i = Tb0 (Tb0 (Tb1 mz)) -> xe_PZ i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xe-cell (xe-rep 16 '(mz)) 4 'xe_sZ))))
		(theorem F xe_cZ_5 ((i set)) #"i = Tb1 (Tb0 (Tb1 mz)) -> xe_PZ i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xe-cell (xe-rep 16 '(mz)) 5 'xe_sZ))))
		(theorem F xe_cZ_6 ((i set)) #"i = Tb0 (Tb1 (Tb1 mz)) -> xe_PZ i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xe-cell (xe-rep 16 '(mz)) 6 'xe_sZ))))
		(theorem F xe_cZ_7 ((i set)) #"i = Tb1 (Tb1 (Tb1 mz)) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (xe-cell (xe-rep 16 '(mz)) 7 'xe_sZ))))
		(theorem F xe_cZ_8 ((i set)) #"i = Tb0 (Tb0 (Tb0 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xe-cell (xe-rep 16 '(mz)) 8 'xe_sZ))))
		(theorem F xe_cZ_9 ((i set)) #"i = Tb1 (Tb0 (Tb0 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xe-cell (xe-rep 16 '(mz)) 9 'xe_sZ))))
		(theorem F xe_cZ_10 ((i set)) #"i = Tb0 (Tb1 (Tb0 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xe-cell (xe-rep 16 '(mz)) 10 'xe_sZ))))
		(theorem F xe_cZ_11 ((i set)) #"i = Tb1 (Tb1 (Tb0 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xe-cell (xe-rep 16 '(mz)) 11 'xe_sZ))))
		(theorem F xe_cZ_12 ((i set)) #"i = Tb0 (Tb0 (Tb1 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xe-cell (xe-rep 16 '(mz)) 12 'xe_sZ))))
		(theorem F xe_cZ_13 ((i set)) #"i = Tb1 (Tb0 (Tb1 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xe-cell (xe-rep 16 '(mz)) 13 'xe_sZ))))
		(theorem F xe_cZ_14 ((i set)) #"i = Tb0 (Tb1 (Tb1 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xe-cell (xe-rep 16 '(mz)) 14 'xe_sZ))))
		(theorem F xe_cZ_15 ((i set)) #"i = Tb1 (Tb1 (Tb1 (Tb1 mz))) -> xe_PZ i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(xe-cell (xe-rep 16 '(mz)) 15 'xe_sZ))))
		(theorem F xe_hcZ ((bound i set)) #"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> xe_PZ i)"
			(mm1-proof (xe-tab "xe_cZ_")))
		(theorem F xe_cO_0 ((i set)) #"i = mz -> xe_PO i"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xe-cell xe-os 0 'xe_sO0))))
		(theorem F xe_cO_1 ((i set)) #"i = Tb1 mz -> xe_PO i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xe-cell xe-os 1 (list 'xe_sO1 (bkM-lt 0 1))))))
		(theorem F xe_cO_2 ((i set)) #"i = Tb0 (Tb1 mz) -> xe_PO i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xe-cell xe-os 2 (list 'xe_sO1 (bkM-lt 0 2))))))
		(theorem F xe_cO_3 ((i set)) #"i = Tb1 (Tb1 mz) -> xe_PO i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xe-cell xe-os 3 (list 'xe_sO1 (bkM-lt 0 3))))))
		(theorem F xe_cO_4 ((i set)) #"i = Tb0 (Tb0 (Tb1 mz)) -> xe_PO i"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xe-cell xe-os 4 (list 'xe_sO1 (bkM-lt 0 4))))))
		(theorem F xe_cO_5 ((i set)) #"i = Tb1 (Tb0 (Tb1 mz)) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xe-cell xe-os 5 (list 'xe_sO1 (bkM-lt 0 5))))))
		(theorem F xe_cO_6 ((i set)) #"i = Tb0 (Tb1 (Tb1 mz)) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xe-cell xe-os 6 (list 'xe_sO1 (bkM-lt 0 6))))))
		(theorem F xe_cO_7 ((i set)) #"i = Tb1 (Tb1 (Tb1 mz)) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xe-cell xe-os 7 (list 'xe_sO1 (bkM-lt 0 7))))))
		(theorem F xe_cO_8 ((i set)) #"i = Tb0 (Tb0 (Tb0 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xe-cell xe-os 8 (list 'xe_sO1 (bkM-lt 0 8))))))
		(theorem F xe_cO_9 ((i set)) #"i = Tb1 (Tb0 (Tb0 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xe-cell xe-os 9 (list 'xe_sO1 (bkM-lt 0 9))))))
		(theorem F xe_cO_10 ((i set)) #"i = Tb0 (Tb1 (Tb0 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xe-cell xe-os 10 (list 'xe_sO1 (bkM-lt 0 10))))))
		(theorem F xe_cO_11 ((i set)) #"i = Tb1 (Tb1 (Tb0 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xe-cell xe-os 11 (list 'xe_sO1 (bkM-lt 0 11))))))
		(theorem F xe_cO_12 ((i set)) #"i = Tb0 (Tb0 (Tb1 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xe-cell xe-os 12 (list 'xe_sO1 (bkM-lt 0 12))))))
		(theorem F xe_cO_13 ((i set)) #"i = Tb1 (Tb0 (Tb1 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xe-cell xe-os 13 (list 'xe_sO1 (bkM-lt 0 13))))))
		(theorem F xe_cO_14 ((i set)) #"i = Tb0 (Tb1 (Tb1 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xe-cell xe-os 14 (list 'xe_sO1 (bkM-lt 0 14))))))
		(theorem F xe_cO_15 ((i set)) #"i = Tb1 (Tb1 (Tb1 (Tb1 mz))) -> xe_PO i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(xe-cell xe-os 15 (list 'xe_sO1 (bkM-lt 0 15))))))
		(theorem F xe_hcO ((bound i set)) #"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> xe_PO i)"
			(mm1-proof (xe-tab "xe_cO_")))
		(theorem F xe_cB8_0 ((i set)) #"i = mz -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(tac-bind (xe-selB 8 'ws_n8 0) (lambda (%v26) (xe-cell (xe-bits 8) 0 %v26))))))
		(theorem F xe_cB8_1 ((i set)) #"i = Tb1 mz -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind (xe-selB 8 'ws_n8 1) (lambda (%v27) (xe-cell (xe-bits 8) 1 %v27))))))
		(theorem F xe_cB8_2 ((i set)) #"i = Tb0 (Tb1 mz) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind (xe-selB 8 'ws_n8 2) (lambda (%v28) (xe-cell (xe-bits 8) 2 %v28))))))
		(theorem F xe_cB8_3 ((i set)) #"i = Tb1 (Tb1 mz) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind (xe-selB 8 'ws_n8 3) (lambda (%v29) (xe-cell (xe-bits 8) 3 %v29))))))
		(theorem F xe_cB8_4 ((i set)) #"i = Tb0 (Tb0 (Tb1 mz)) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(tac-bind (xe-selB 8 'ws_n8 4) (lambda (%v30) (xe-cell (xe-bits 8) 4 %v30))))))
		(theorem F xe_cB8_5 ((i set)) #"i = Tb1 (Tb0 (Tb1 mz)) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(tac-bind (xe-selB 8 'ws_n8 5) (lambda (%v31) (xe-cell (xe-bits 8) 5 %v31))))))
		(theorem F xe_cB8_6 ((i set)) #"i = Tb0 (Tb1 (Tb1 mz)) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(tac-bind (xe-selB 8 'ws_n8 6) (lambda (%v32) (xe-cell (xe-bits 8) 6 %v32))))))
		(theorem F xe_cB8_7 ((i set)) #"i = Tb1 (Tb1 (Tb1 mz)) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(tac-bind (xe-selB 8 'ws_n8 7) (lambda (%v33) (xe-cell (xe-bits 8) 7 %v33))))))
		(theorem F xe_cB8_8 ((i set)) #"i = Tb0 (Tb0 (Tb0 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(tac-bind (xe-selB 8 'ws_n8 8) (lambda (%v34) (xe-cell (xe-bits 8) 8 %v34))))))
		(theorem F xe_cB8_9 ((i set)) #"i = Tb1 (Tb0 (Tb0 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind (xe-selB 8 'ws_n8 9) (lambda (%v35) (xe-cell (xe-bits 8) 9 %v35))))))
		(theorem F xe_cB8_10 ((i set)) #"i = Tb0 (Tb1 (Tb0 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(tac-bind (xe-selB 8 'ws_n8 10) (lambda (%v36) (xe-cell (xe-bits 8) 10 %v36))))))
		(theorem F xe_cB8_11 ((i set)) #"i = Tb1 (Tb1 (Tb0 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(tac-bind (xe-selB 8 'ws_n8 11) (lambda (%v37) (xe-cell (xe-bits 8) 11 %v37))))))
		(theorem F xe_cB8_12 ((i set)) #"i = Tb0 (Tb0 (Tb1 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(tac-bind (xe-selB 8 'ws_n8 12) (lambda (%v38) (xe-cell (xe-bits 8) 12 %v38))))))
		(theorem F xe_cB8_13 ((i set)) #"i = Tb1 (Tb0 (Tb1 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(tac-bind (xe-selB 8 'ws_n8 13) (lambda (%v39) (xe-cell (xe-bits 8) 13 %v39))))))
		(theorem F xe_cB8_14 ((i set)) #"i = Tb0 (Tb1 (Tb1 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(tac-bind (xe-selB 8 'ws_n8 14) (lambda (%v40) (xe-cell (xe-bits 8) 14 %v40))))))
		(theorem F xe_cB8_15 ((i set)) #"i = Tb1 (Tb1 (Tb1 (Tb1 mz))) -> xe_PB8 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(tac-bind (xe-selB 8 'ws_n8 15) (lambda (%v41) (xe-cell (xe-bits 8) 15 %v41))))))
		(theorem F xe_hcB8 ((bound i set)) #"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> xe_PB8 i)"
			(mm1-proof (xe-tab "xe_cB8_")))
		(theorem F xe_cB7_0 ((i set)) #"i = mz -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(tac-bind (xe-selB 7 'ws_n7 0) (lambda (%v42) (xe-cell (xe-bits 7) 0 %v42))))))
		(theorem F xe_cB7_1 ((i set)) #"i = Tb1 mz -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind (xe-selB 7 'ws_n7 1) (lambda (%v43) (xe-cell (xe-bits 7) 1 %v43))))))
		(theorem F xe_cB7_2 ((i set)) #"i = Tb0 (Tb1 mz) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind (xe-selB 7 'ws_n7 2) (lambda (%v44) (xe-cell (xe-bits 7) 2 %v44))))))
		(theorem F xe_cB7_3 ((i set)) #"i = Tb1 (Tb1 mz) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind (xe-selB 7 'ws_n7 3) (lambda (%v45) (xe-cell (xe-bits 7) 3 %v45))))))
		(theorem F xe_cB7_4 ((i set)) #"i = Tb0 (Tb0 (Tb1 mz)) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(tac-bind (xe-selB 7 'ws_n7 4) (lambda (%v46) (xe-cell (xe-bits 7) 4 %v46))))))
		(theorem F xe_cB7_5 ((i set)) #"i = Tb1 (Tb0 (Tb1 mz)) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(tac-bind (xe-selB 7 'ws_n7 5) (lambda (%v47) (xe-cell (xe-bits 7) 5 %v47))))))
		(theorem F xe_cB7_6 ((i set)) #"i = Tb0 (Tb1 (Tb1 mz)) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(tac-bind (xe-selB 7 'ws_n7 6) (lambda (%v48) (xe-cell (xe-bits 7) 6 %v48))))))
		(theorem F xe_cB7_7 ((i set)) #"i = Tb1 (Tb1 (Tb1 mz)) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(tac-bind (xe-selB 7 'ws_n7 7) (lambda (%v49) (xe-cell (xe-bits 7) 7 %v49))))))
		(theorem F xe_cB7_8 ((i set)) #"i = Tb0 (Tb0 (Tb0 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(tac-bind (xe-selB 7 'ws_n7 8) (lambda (%v50) (xe-cell (xe-bits 7) 8 %v50))))))
		(theorem F xe_cB7_9 ((i set)) #"i = Tb1 (Tb0 (Tb0 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind (xe-selB 7 'ws_n7 9) (lambda (%v51) (xe-cell (xe-bits 7) 9 %v51))))))
		(theorem F xe_cB7_10 ((i set)) #"i = Tb0 (Tb1 (Tb0 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(tac-bind (xe-selB 7 'ws_n7 10) (lambda (%v52) (xe-cell (xe-bits 7) 10 %v52))))))
		(theorem F xe_cB7_11 ((i set)) #"i = Tb1 (Tb1 (Tb0 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(tac-bind (xe-selB 7 'ws_n7 11) (lambda (%v53) (xe-cell (xe-bits 7) 11 %v53))))))
		(theorem F xe_cB7_12 ((i set)) #"i = Tb0 (Tb0 (Tb1 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(tac-bind (xe-selB 7 'ws_n7 12) (lambda (%v54) (xe-cell (xe-bits 7) 12 %v54))))))
		(theorem F xe_cB7_13 ((i set)) #"i = Tb1 (Tb0 (Tb1 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(tac-bind (xe-selB 7 'ws_n7 13) (lambda (%v55) (xe-cell (xe-bits 7) 13 %v55))))))
		(theorem F xe_cB7_14 ((i set)) #"i = Tb0 (Tb1 (Tb1 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(tac-bind (xe-selB 7 'ws_n7 14) (lambda (%v56) (xe-cell (xe-bits 7) 14 %v56))))))
		(theorem F xe_cB7_15 ((i set)) #"i = Tb1 (Tb1 (Tb1 (Tb1 mz))) -> xe_PB7 i"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(tac-bind (xe-selB 7 'ws_n7 15) (lambda (%v57) (xe-cell (xe-bits 7) 15 %v57))))))
		(theorem F xe_hcB7 ((bound i set)) #"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> xe_PB7 i)"
			(mm1-proof (xe-tab "xe_cB7_")))
		(define (xe-ls k) (if (= k 1) 'anl (list 'Lsyl (xe-ls (- k 1)) 'anl)))
		(define (xe-h n i) (if (= i 1) (xe-ls (- n 1)) (if (= i n) 'anr (list 'Lsyl 'anr (xe-ls (- n i))))))
		# The declared cells of table `Kn` are cells of the world
		(theorem F xe_tc2 ((H A K L class) (g d w h set) (bound m i x set))
			#"zOp g d w -> few_at d H m -> h = H -> m = few_tab A K L -> finiteNat i -> finiteNat x -> few_sel A K L i x -> table_cell w h i x"
			(let* ((D (lambda (k) (list 'Lsyl (xe-h 7 k) 'anl))))
				`(exp
					(exp
						(exp
							(exp (exp (exp (Lmpd ,(xe-h 7 2) (Lcom12 (!! eex h2 (Lcom12 (exp (Lsyl (!! table_cellIntro m) (iand (sylc table_bankFrom ,(D 1) (mpbid (Lsyl state_atCongH (sylib mSetEq (mEqTrd (Lsyl anl anr) (Lsyl Teqcom ,(D 3))))) (Lsyl anr anr))) (Lmpd ,(D 7) (Lmpd ,(D 6) (Lmpd ,(D 5) (Lsyl few_tabRead ,(D 4))))))))))))))))))))
		(theorem F xe_tc
			((D Kn H C A K L N16 class) (g d w r h set) (bound m i x set) (hth #"bk_th D Kn = H")
				(htc #"bk_tc D Kn = C") (hnc #"bk_ncell D = N16")
				(hc #"A. i (word_below N16 i -> A. x (bk_nth C i x -> finiteNat x /\ few_sel A K L i x))"))
			#"r = Kn -> zOp g d w -> few_at d H m -> m = few_tab A K L -> word_below (bk_ncell D) i -> h = bk_th D r -> bk_nth (bk_tc D r) i x -> table_cell w h i x"
			(mm1-proof
				(let* ((C (lambda (k) (xe-h 7 k))))
					(let*
						((WB (C 5))
							(NTHC
								(list 'mpbid (list 'Lsyl 'xi_k_bk_nth_0 (list 'mEqTrd (list 'Lsyl 'xs_tcC (C 1)) '(La1i htc))) (C 7))))
						(let*
							((FS (list 'Lmpd NTHC (list 'Lsyl 'eal (list 'Lmpd (list 'iand (list 'Lsyl 'anl WB) (list 'mpbid '(La1i (ordLtCongR hnc)) (list 'Lsyl 'anr WB))) '(La1i (ax_mp hc eal)))))))
							(refine
								`(exp (exp (exp (exp (exp (exp (Lmpd (Lsyl anr ,FS) (Lmpd (Lsyl anl ,FS) (Lmpd (Lsyl anl ,WB) (Lmpd ,(C 4) (Lmpd (mEqTrd ,(C 6) (mEqTrd (Lsyl xs_thC ,(C 1)) (La1i hth))) (Lmpd ,(C 3) (Lsyl xe_tc2 ,(C 2))))))))))))))))))))
		(define (xe-at pre k) (string->symbol (string-append pre (mm1-string k))))
		(define (xe-tq k)
			(list 'exp
				(list 'Lmpd (if (= k 0) '(Lsyl anlr anr) (if (= k 8) '(Lsyl anr anr) '(Lsyl anllr anr)))
					(list 'Lmpd (list 'Lsyl (few-cell k) '(Lsyl an3lr anr))
						(list 'Lmpd '(Lsyl an4l anr)
							(list 'Lsyl
								(list 'xe_tc (list (xe-at "xs_th" k) 'sBT) (list (xe-at "xs_tc" k) 'sBT) 'hnc (if (= k 0) 'xe_hcO (if (= k 8) 'hbt 'xe_hcZ)))
								'anl))))))
		# All nine declared tables of `xs_D BT`
		(theorem F xe_tabs
			((BT B class) (g d w h set) (bound z o b r i x set) (sBT #"ir_isSet BT")
				(hnc #"bk_ncell (xs_D BT) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))")
				(hbt
					#"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> A. x (bk_nth BT i x -> finiteNat x /\ few_sel (few_lt B) c1 cz i x))"))
			#"A. r (word_below (bk_nt (xs_D BT)) r -> (xe_G B g d w z o b -> word_below (bk_ncell (xs_D BT)) i -> h = bk_th (xs_D BT) r -> bk_nth (bk_tc (xs_D BT) r) i x -> table_cell w h i x))"
			(list 'xs_ballK '(Teqcom (xs_nt sBT))
				(foldl (xs-range 0 9) 'xs_b0
					(lambda (acc k) (list 'xe_bS (bkM-nat k) (bkM-suc k) acc (xe-tq k))))))
		# The entry `1 0 0 0` of `fe_entry` followed by the world is the declared entry of block 0
		(theorem F xe_entC ((c w set))
			#"fe_entry ws_xMod ws_xArgs c w -> c = fe_cfg fe_aEntry (ms mz) mz mz mz w"
			'(!! eex aux4 @ mEqTrd anl @ sem_pairEqd sem_ceqidd @ sem_pairEqd
				(Lsyl anl @ Lmpd anr @ eord (La1i @ Lsyl (absurd fes_parNe) anll)
					(La1i @ !! eex aux1 @ !! eex aux2 @ !! eex aux3 fes_entB)) sem_ceqidd))
		(define xe-ET '(ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (ir_pair (cv w) (cz)))))))
		# MM1 kept xe-eel, xe-t0..3, xe-ps, xe-entA, xe-entB as values computed once; here each is computed where used
		(define (xe-eel)
				(tac-bind (xs-is (mm1-efn xf-tag) '(ms (mz)))
					(lambda (%v58)
						(tac-bind (xs-is (mm1-efn xf-tag) '(mz))
							(lambda (%v59)
								(tac-bind (xs-is (mm1-efn xf-tag) '(mz)) (lambda (%v60) (tac-bind (xs-is (mm1-efn xf-tag) '(mz)) (lambda (%v61) (tac-return (list %v58 %v59 %v60 %v61 '(! ir_setIsSet w))))))))))))
		(define xe-t4 '(ir_pairIsSet (! ir_setIsSet w) ir_czIsSet))
		(define (xe-t3)
				(tac-bind (tac-bind (xe-eel) (lambda (%v62) (tac-return (nth 3 %v62))))
					(lambda (%v63) (tac-return (list 'ir_pairIsSet %v63 xe-t4)))))
		(define (xe-t2)
				(tac-bind (tac-bind (xe-eel) (lambda (%v64) (tac-return (nth 2 %v64))))
					(lambda (%v65)
						(tac-bind (xe-t3) (lambda (%v66) (tac-return (list 'ir_pairIsSet %v65 %v66)))))))
		(define (xe-t1)
				(tac-bind (tac-bind (xe-eel) (lambda (%v67) (tac-return (nth 1 %v67))))
					(lambda (%v68)
						(tac-bind (xe-t2) (lambda (%v69) (tac-return (list 'ir_pairIsSet %v68 %v69)))))))
		(define (xe-t0)
				(tac-bind (tac-bind (xe-eel) (lambda (%v70) (tac-return (nth 0 %v70))))
					(lambda (%v71)
						(tac-bind (xe-t1) (lambda (%v72) (tac-return (list 'ir_pairIsSet %v71 %v72)))))))
		(define (xe-ps)
				(tac-bind (xe-eel)
					(lambda (%v77)
						(tac-bind
							(tac-bind (xe-t0)
								(lambda (%v73) (tac-bind (xe-t1) (lambda (%v74) (tac-bind (xe-t2) (lambda (%v75) (tac-bind (xe-t3) (lambda (%v76) (tac-return (list %v73 %v74 %v75 %v76 xe-t4 'ir_czIsSet))))))))))
							(lambda (%v78) (tac-return (list %v77 %v78)))))))
		(define (xe-eq k)
			(mm1-lazy
				(tac-bind (tac-bind (xe-eel) (lambda (%v87) (tac-return (nth k %v87))))
					(lambda (%v92)
						(tac-bind
							(xic-w xic-tab
								(list 'wa (list 'bk_nth '(bk_dp D) (snum-x k) '(cv x)) (list 'bk_nth xe-ET (snum-x k) '(cv x)))
								'((x Lid)))
							(lambda (%v93)
								(tac-bind (tac-bind (tac-bind (xs-nth (mm1-efn xf-tag) '((ms (mz)) (mz) (mz) (mz)) k) (lambda (%v88) (tac-return (list 'mpbir '(xi_k_bk_nth_0 hdp) %v88)))) (lambda (%v90) (tac-bind (tac-bind (xe-ps) (lambda (%v89) (tac-return (xs-nthP %v89 k)))) (lambda (%v91) (tac-return (list 'iani %v90 %v91)))))) (lambda (%v94) (tac-return (list 'xs_ex1 %v92 %v93 %v94))))))))))
		(define (xe-entA)
				(tac-bind
					(tac-bind (mm1-map (mm1-efn xe-eq) (xs-range 0 4))
						(lambda (%v95)
							(xs-ballFrom xic-tab 'xs_b0 0 'i
								(list 'wex 'x (list 'wa '(bk_nth (bk_dp D) (cv i) (cv x)) (list 'bk_nth xe-ET '(cv i) '(cv x))))
								%v95))) (lambda (%v96) (tac-return (list 'xs_ballK '(Teqcom xs_k0) %v96)))))
		(define (xe-entB)
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xe-ps) (lambda (%v97) (tac-return (xs-dropP %v97 4)))) (lambda (%v98) (tac-return (list 'ax_mp %v98 'eal)))) (lambda (%v99) (tac-return (list 'bi2i %v99)))) (lambda (%v100) (tac-return (list 'Lsyl %v100 'anl)))) (lambda (%v101) (tac-return (list 'mpbird '(La1i (xi_dropCongJ xs_k0)) %v101)))) (lambda (%v102) (tac-return (list 'iand %v102 '(iand (sylibr ir_pairOp (mEqTrd anl (sylc ir_pairEq (La1i mEqId) (Lsyl Teqcom (Lsyl (bi1i ir_emptyCz) anr))))) anr))))) (lambda (%v103) (tac-return (list 'exp %v103))))
								(lambda (%v104) (tac-return (list '!! 'eximd 'n %v104))))
							(lambda (%v105) (tac-return (list 'Lmpd '(La1i emptySet) %v105))))
						(lambda (%v106) (tac-return (list '!! 'eximi 'l %v106))))
					(lambda (%v107) (tac-return (list 'ax_mp xe-t4 %v107)))))
		(theorem F xe_entE
			((D class) (w set) (bound i x l n set)
				(hdp #"bk_dp D = ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz)))"))
			#"A. i (word_below (bk_k xs_L mz) i -> E. x (bk_nth (bk_dp D) i x /\ bk_nth (ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz (ir_pair w cz))))) i x)) /\ E. l E. n (bk_drop (ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz (ir_pair w cz))))) (bk_k xs_L mz) l /\ (zOp w n l /\ zEmpty n))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
					(tac-bind (xe-entA)
						(lambda (%v108)
							(tac-bind (xe-entB)
								(lambda (%v109) (tac-return (list 'iani %v108 %v109)))))))))
		(theorem F xe_entry
			((D class) (c w set) (bound v e i x l n set)
				(hdp #"bk_dp D = ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz)))"))
			#"c = fe_cfg fe_aEntry (ms mz) mz mz mz w -> E. v E. e ((zOp v e c /\ v = bk_bv xs_L mz) /\ (A. i (word_below (bk_k xs_L mz) i -> E. x (bk_nth (bk_dp D) i x /\ bk_nth e i x)) /\ E. l E. n (bk_drop e (bk_k xs_L mz) l /\ (zOp w n l /\ zEmpty n))))"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (tac-bind (xic-w xic-tab (list 'wa (list 'wal 'i (list 'wi '(word_below (bk_k (xs_L) (mz)) i) (list 'wex 'x (list 'wa '(bk_nth (bk_dp D) (cv i) (cv x)) '(bk_nth (cv e) (cv i) (cv x)))))) (list 'wex 'l (list 'wex 'n (list 'wa '(bk_drop (cv e) (bk_k (xs_L) (mz)) l) '(wa (zOp w n l) (zEmpty n)))))) '((e anlr))) (lambda (%v111) (tac-return (list 'mpbird %v111 '(La1i (xe_entE hdp)))))) (lambda (%v112) (tac-return (list 'iand '(iand anr (mEqTrd anll (La1i (Teqcom xs_bv0)))) %v112))))
							(lambda (%v113) (tac-return (list '!! 'eximi 'e %v113))))
						(lambda (%v114) (tac-return (list '!! 'eximi 'v %v114))))
					(lambda (%v118)
						(tac-bind
							(tac-bind (xe-t0) (lambda (%v116) (tac-bind (tac-bind (xs-is (mm1-efn xf-tag) '(fe_aEntry)) (lambda (%v115) (tac-return (list 'ax_mp %v115 '(!! ir_pairOpC v e))))) (lambda (%v117) (tac-return (list 'ax_mp %v116 %v117))))))
							(lambda (%v119) (tac-return (list 'Lsyl %v118 %v119))))))))
		# R3.1.1's world witness, with the source start of the backend: `bk_init` of `xs_D BT` when `BT` lists the budget bits
		(theorem F xe_initOf
			((bound i x set) (BT B class) (g d w c set) (bound z o b set) (sBT #"ir_isSet BT")
				(hnc #"bk_ncell (xs_D BT) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))")
				(hdp #"bk_dp (xs_D BT) = ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz)))")
				(hbt
					#"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> A. x (bk_nth BT i x -> finiteNat x /\ few_sel (few_lt B) c1 cz i x))"))
			#"xe_G B g d w z o b -> fe_entry ws_xMod ws_xArgs c w -> bk_init xs_L (xs_D BT) c w"
			'(exp @ iand (Lsyl (!! xe_entry aux1 aux2 _ _ aux3 aux4 hdp) (Lsyl xe_entC anr))
				(!! iald r @ !! iald i @ !! iald h @ !! iald x @ Lsyl
					(Lcom12 (ax_mp (xe_tabs sBT hnc hbt) eal)) anl)))
		# The goal with its witnesses as dummies
		(def F local xe_goal ((BT B class) (dummy c w set)) wff
			#"E. c E. w ((bk_init xs_L (xs_D BT) c w /\ fe_world word_V fe_xProg B w) /\ fe_entry ws_xMod ws_xArgs c w)")
		(theorem F xe_goalT
			((bound i x set) (BT B class) (sBT #"ir_isSet BT")
				(hnc #"bk_ncell (xs_D BT) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))")
				(hdp #"bk_dp (xs_D BT) = ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz)))")
				(hbt
					#"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> A. x (bk_nth BT i x -> finiteNat x /\ few_sel (few_lt B) c1 cz i x))"))
			#"xe_goal BT B"
			`(ax_mp tru @ !! opsUse z (La1i (! few_tabSet #"cz" #"mz" #"mz" z)) @ !! opsUse o
				(La1i (! few_tabSet #"ms mz" #"pMul (ms mz) u100000000" #"mz" o)) @ !! opsUse b
				(La1i (! few_tabSet #"few_lt B" #"c1" #"cz" b)) @ !! opsUse d (La1i (! few_bank z o b)) @
				!! opsUse g (La1i emptySet) @ !! opsUse w (La1i (! orderedPairExists g d w)) @ Lmpd
				(Lmpd (Lsyl anr ,(fl 4)) @ sylc few_entry anr (Lsyl ,(few-cell 0) (Lsyl anr anll))) @
				Lcom12 @ !! eex c @ Lcom12 @ exp @ Lsyl (!! iex c) @ Lsyl (!! iex w) @ iand
				(iand
					(Lmpd anr @ Lsyl (xe_initOf sBT hnc hdp hbt)
						(Lsyl
							(iand (iand (iand (iand anr (Lsyl anr anll)) (Lsyl anr ,(fl 5))) (Lsyl anr ,(fl 4))) (Lsyl anr ,(fl 3)))
							anl))
					(Lsyl
						(Lmpd (Lsyl anr ,(fl 3)) @ Lmpd (Lsyl anr ,(fl 4)) @ Lmpd (Lsyl anr ,(fl 5)) @
							sylc few_world anr (Lsyl anr anll)) anl)) anr))
		(theorem F xe_world
			((bound i x set) (BT B class) (bound c w set) (sBT #"ir_isSet BT")
				(hnc #"bk_ncell (xs_D BT) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))")
				(hdp #"bk_dp (xs_D BT) = ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz)))")
				(hbt
					#"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i -> A. x (bk_nth BT i x -> finiteNat x /\ few_sel (few_lt B) c1 cz i x))"))
			#"E. c E. w ((bk_init xs_L (xs_D BT) c w /\ fe_world word_V fe_xProg B w) /\ fe_entry ws_xMod ws_xArgs c w)"
			'(xe_goalT sBT hnc hdp hbt))
		# World witnesses for `xc_D8` / `xc_D7`
		(theorem F xe_world8 ((bound c w set))
			#"E. c E. w ((bk_init xc_L xc_D8 c w /\ fe_world word_V fe_xProg ws_n8 w) /\ fe_entry ws_xMod ws_xArgs c w)"
			'(!! xe_world aux1 aux2 _ _ xs_sBT8 xs_nc8 xs_dp8 xe_hcB8))
		(theorem F xe_world7 ((bound c w set))
			#"E. c E. w ((bk_init xc_L xc_D7 c w /\ fe_world word_V fe_xProg ws_n7 w) /\ fe_entry ws_xMod ws_xArgs c w)"
			'(!! xe_world aux1 aux2 _ _ xs_sBT7 xs_nc7 xs_dp7 xe_hcB7))))
