# Transpiled once from R3.1.3/fg/sCallB.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallA) F) frontend/wasm/module/sCallA:)
		(only (model wasm core cong) ws-cw)
		(only (frontend wasm tactic rules) call-cc call-cw)
		(only (frontend wasm module sCallA) fgk-cc-chain fgk-chain fgk-intro)
		(only (model yair irTyping) irt-app irt-expn irt-iands irt-iexs irt-pj irt-up))
	(export F fgk-pairs fgk-cw-chain call-cc-chain)
	(begin
		(define F (unit "frontend/wasm/module/sCallB"))
		(import-unit F frontend/wasm/module/sCallA:F)
		(define (fgk-pairs i)
			(if (> i 9) '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet))
				(list 'sylc 'ir_pairIsSet (irt-pj 9 i) (fgk-pairs (+ i 1)))))
		(theorem F fgk_aCpSet () #"ws_isSet fe_aCp"
			'(ax_mp ir_n2IsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		(theorem F fgk_aZfSet () #"ws_isSet fe_aZf"
			'(ax_mp ir_n1IsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		# Congruences of configurations and pending copies
		(theorem F fgk_cfgCEq ((V S T N Sp Fp Cp U K S2 T2 N2 Sp2 Fp2 Cp2 U2 K2 W class))
			#"S = S2 -> T = T2 -> N = N2 -> Sp = Sp2 -> Fp = Fp2 -> Cp = Cp2 -> U = U2 -> K = K2 -> fe_cfgC V S T N Sp Fp Cp U K W = fe_cfgC V S2 T2 N2 Sp2 Fp2 Cp2 U2 K2 W"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(tac-bind
						(fgk-cc-chain '(fe_cfgC V S T N Sp Fp Cp U K W) '(S T N Sp Fp Cp U K)
							'(S2 T2 N2 Sp2 Fp2 Cp2 U2 K2) 8 1) (lambda (%v1) (tac-return (irt-expn 8 %v1)))))))
		(theorem F fgk_cfgCSet ((V S T N Sp Fp Cp U K class) (w set))
			#"ws_isSet V -> ws_isSet S -> ws_isSet T -> ws_isSet N -> ws_isSet Sp -> ws_isSet Fp -> ws_isSet Cp -> ws_isSet U -> ws_isSet K -> ws_isSet (fe_cfgC V S T N Sp Fp Cp U K w)"
			(irt-expn 9 (fgk-pairs 1)))
		(theorem F fgk_cpyCong ((M B D X C E class)) #"C = E -> (fg_cpy M B D X C <-> fg_cpy M B D X E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (ws-cw '(fg_cpy M B D X C) 'C))))
		(define fgk-cw-chain (fgk-chain call-cw 'bitrd))
		(define call-cc-chain (fgk-chain call-cc 'mEqTrd))
		(theorem F fgk_cpyAll
			((bound e j x set) (M B D X S T N Sp Fp Cp U K S2 T2 N2 Sp2 Fp2 Cp2 U2 K2 class) (w set))
			#"S = S2 -> T = T2 -> N = N2 -> Sp = Sp2 -> Fp = Fp2 -> Cp = Cp2 -> U = U2 -> K = K2 -> (A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e T N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e)) <-> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e T2 N2 /\ A. j A. x (word_below N2 j -> fe_cl w fe_hOS (pAdd S2 j) x -> fe_cl e fe_hOS (pAdd T2 j) x)) -> fg_rel M B D X (fe_cfg K2 Sp2 Fp2 Cp2 U2 e)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(tac-bind
						(fgk-cw-chain
							'(wal e
								(wi (wa (wa (fe_world word_V (fe_prog M) B e) (fg_same w e T N)) (wal j (wal x (wi (word_below N j) (wi (fe_cl w fe_hOS (pAdd S j) x) (fe_cl e fe_hOS (pAdd T j) x)))))) (fg_rel M B D X (fe_cfg K Sp Fp Cp U e))))
							'(S T N Sp Fp Cp U K) '(S2 T2 N2 Sp2 Fp2 Cp2 U2 K2) 8 1)
						(lambda (%v4) (tac-return (irt-expn 8 %v4)))))))
		# Introduction of a pending copy
		(theorem F fgk_cpyI0 ((bound s t n sp fp cp u k w e j x set) (M B D X d class))
			#"ws_isSet X -> ws_live X -> d = fe_cfgC fe_aCp s t n sp fp cp u k w -> fe_world word_V (fe_prog M) B w -> fe_regs sp fp cp u -> ws_w64 s -> ws_w64 t -> ws_w64 n -> ws_w64 (pAdd s n) -> ws_le t s -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e t n /\ A. j A. x (word_below n j -> fe_cl w fe_hOS (pAdd s j) x -> fe_cl e fe_hOS (pAdd t j) x)) -> fg_rel M B D X (fe_cfg k sp fp cp u e)) -> fg_cpy M B D X d"
			(irt-expn 11
				(list 'iand (list 'iand (irt-pj 11 1) (irt-pj 11 2))
					(irt-iexs 9
						(mm1-apply-variadic irt-iands
							(map (lambda (i) (irt-pj 11 i)) '(3 4 5 6 7 8 9 10 11)))))))
		(theorem F fgk_cpyI ((bound w e j x set) (M B D X S T N Sp Fp Cp U K class))
			#"ws_isSet X -> ws_live X -> ws_isSet S -> ws_isSet T -> ws_isSet N -> ws_isSet K -> fe_world word_V (fe_prog M) B w -> fe_regs Sp Fp Cp U -> ws_w64 S -> ws_w64 T -> ws_w64 N -> ws_w64 (pAdd S N) -> ws_le T S -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e T N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e)) -> fg_cpy M B D X (fe_cfgC fe_aCp S T N Sp Fp Cp U K w)"
			(mm1-proof
				(let*
					((H (lambda (i) (irt-up 9 (irt-pj 14 i)))) (E (lambda (l) (irt-up (- 9 l) 'anr)))
						(rg (lambda (i) (list 'Lsyl 'fgc_w64Set (list 'Lsyl (irt-pj 4 i) (irt-pj 14 8))))))
					(let* ((Q (lambda (l) (list 'Lsyl 'Teqcom (E l)))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
							(irt-expn 14
								(fgk-intro (list (irt-app 'fgk_cfgCSet '(La1i fgk_aCpSet) (irt-pj 14 3) (irt-pj 14 4) (irt-pj 14 5) (rg 1) (rg 2) (rg 3) (rg 4) (irt-pj 14 6)) (irt-pj 14 3) (irt-pj 14 4) (irt-pj 14 5) (rg 1) (rg 2) (rg 3) (rg 4) (irt-pj 14 6)) (list 'mpbid (list 'Lsyl 'fgk_cpyCong (E 1)) (irt-app 'fgk_cpyI0 (H 1) (H 2) (list 'mEqTrd (E 1) (irt-app 'fgk_cfgCEq (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9))) (H 7) (list 'mpbid (irt-app 'fgk_regsEq (Q 5) (Q 6) (Q 7) (Q 8)) (H 8)) (list 'mpbid (list 'Lsyl 'fgc_w64Cong (Q 2)) (H 9)) (list 'mpbid (list 'Lsyl 'fgc_w64Cong (Q 3)) (H 10)) (list 'mpbid (list 'Lsyl 'fgc_w64Cong (Q 4)) (H 11)) (list 'mpbid (list 'Lsyl 'fgc_w64Cong (list 'sylc 'pAddEq (Q 2) (Q 4))) (H 12)) (list 'mpbid (list 'sylc 'ws_leCong (Q 3) (Q 2)) (H 13)) (list 'mpbid (irt-app 'fgk_cpyAll (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9)) (H 14)))) 1)))))))
		# Generic obligation of the return helper: it reads the top frame record at `Bb` and copies `N` results down
		(theorem F fgk_okRet
			((bound w e j x set) (G (wff w)) (M B D S class) (d set)
				(Sp Fp Cp U Bb N OB CFP CU K SRC SP1 class) (hy #"G -> fg_hyp M B D")
				(hd #"G -> d = fe_cfg fe_aRet Sp Fp Cp U w") (hw #"G -> fe_world word_V (fe_prog M) B w")
				(hrg #"G -> fe_regs Sp Fp Cp U") (hb #"G -> pAdd Bb (ms mz) = Cp") (wb #"G -> ws_w64 Bb")
				(cN #"G -> fe_cl w fe_hN Bb N") (wN #"G -> ws_w64 N") (cB #"G -> fe_cl w fe_hB Bb OB")
				(wOB #"G -> ws_w64 OB") (cF #"G -> fe_cl w fe_hF Bb CFP") (wF #"G -> ws_w64 CFP")
				(cU #"G -> fe_cl w fe_hU Bb CU") (wU #"G -> ws_w64 CU") (cK #"G -> fe_cl w fe_hC1 Bb K")
				(hK #"G -> fe_has (fe_prog M) K fe_S0") (sK #"G -> ws_isSet K") (hs #"G -> pAdd SRC N = Sp")
				(ws #"G -> ws_w64 SRC") (h1 #"G -> pAdd OB N = SP1") (w1 #"G -> ws_w64 SP1")
				(hle #"G -> ws_le OB SRC") (hX #"G -> ws_isSet (ws_next M B S) /\ ws_live (ws_next M B S)")
				(hpost
					#"G -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e OB N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd SRC j) x -> fe_cl e fe_hOS (pAdd OB j) x)) -> fg_rel M B D (ws_next M B S) (fe_cfg K SP1 CFP Bb CU e))"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let* ((st (lambda (p) (list 'Lsyl 'fgc_w64Set p))))
					(refine
						(list '!! 'fgc_okGo 'aux1 (irt-app 'fgd_hasCfg '(La1i fg_hasRet) '(La1i fgc_aRetSet) 'hrg 'hd)
							(irt-app 'fe_rHRet '(Lsyl fg_blkRet hy) '(La1i fgc_aRetSet) 'hd 'hrg 'hb 'wb 'cN
								'wN 'cB 'wOB 'cF 'wF 'cU 'wU 'cK 'hK 'hs 'ws 'h1 'w1 '(La1i fg_hasCp))
							(irt-app 'fgk_cfgCSet '(La1i fgk_aCpSet) (st 'ws) (st 'wOB) (st 'wN) (st 'w1)
								(st 'wF) (st 'wb) (st 'wU) 'sK)
							(list 'Lsyl 'orl
								(list 'Lsyl 'orr (irt-app 'fgk_cpyI '(Lsyl anl hX) '(Lsyl anr hX) (st 'ws) (st 'wOB) (st 'wN) 'sK 'hw (irt-iands 'w1 'wF 'wb 'wU) 'ws 'wOB 'wN '(mpbird (Lsyl fgc_w64Cong hs) (Lsyl anl (Lsyl anl (Lsyl anl hrg)))) 'hle 'hpost))))))))))
