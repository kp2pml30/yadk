# Transpiled once from R3.1.3/stage/R3.1.2/fe/runA.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe runA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe runKit) F) R3.1.3/stage/R3.1.2/fe/runKit:)
		(only (R3.1.3 stage R3.1.2 fe runKit) fer-by fer-exps fer-h fer-lift))
	(export F fera-ap fera-conv fera-orin fera-full fera-take fera-mps fera-ok)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/runA"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/runKit:F)
		# Block runs of `block` and `call`: each characterizes every outcome of one block in `word_V`
		(theorem F fera_exA ((bound y set) (P wff) (B (wff y))) #"P /\ E. y B <-> E. y (P /\ B)"
			'(ibii (imp (eximd ian)) (iand (eex anl) (eximi anr))))
		# One level of the walker's nested `set` outcomes to prenex form, accumulating the conjunction in `P`
		(theorem F fera_st ((bound y set) (P wff) (A N Q (wff y)) (h #"P /\ A /\ N <-> Q"))
			#"P /\ E. y (A /\ N) <-> E. y Q"
			'(bitr fera_exA (exeqi (bitr (bicom anass) h))))
		(theorem F fera_pre5
			((bound d1 d2 d3 d4 d5 set) (A1 (wff d1)) (A2 (wff d1 d2)) (A3 (wff d2 d3)) (A4 (wff d3 d4))
				(A5 (wff d4 d5)) (R (wff d5)))
			#"E. d1 (A1 /\ E. d2 (A2 /\ E. d3 (A3 /\ E. d4 (A4 /\ E. d5 (A5 /\ R))))) <-> E. d1 E. d2 E. d3 E. d4 E. d5 (A1 /\ A2 /\ A3 /\ A4 /\ A5 /\ R)"
			'(exeqi @ fera_st @ fera_st @ fera_st @ fera_st biid))
		(theorem F fera_pre6
			((bound d1 d2 d3 d4 d5 d6 set) (A1 (wff d1)) (A2 (wff d1 d2)) (A3 (wff d2 d3)) (A4 (wff d3 d4))
				(A5 (wff d4 d5)) (A6 (wff d5 d6)) (R (wff d6)))
			#"E. d1 (A1 /\ E. d2 (A2 /\ E. d3 (A3 /\ E. d4 (A4 /\ E. d5 (A5 /\ E. d6 (A6 /\ R)))))) <-> E. d1 E. d2 E. d3 E. d4 E. d5 E. d6 (A1 /\ A2 /\ A3 /\ A4 /\ A5 /\ A6 /\ R)"
			'(exeqi @ fera_st @ fera_st @ fera_st @ fera_st @ fera_st biid))
		# `n`-antecedent lemma `th` with its right side rewritten by `conv`
		(define (fera-ap n k th) (if (< k 0) (list 'La1i th) (list 'Lmpd (fer-h k n) (fera-ap n (- k 1) th))))
		(define (fera-conv n th conv) (fer-exps n (list 'bitrd (fera-ap n (- n 1) th) (list 'La1i conv))))
		(define (fera-orin n i p)
			(if (= n 1) p (if (= i n) (list 'ax_mp p 'orr) (list 'ax_mp (fera-orin (- n 1) i p) 'orl))))
		# `fe_full` of the world after the updates with `fe_wv` proofs `wvs` (index `cp`), under the walker's context
		(define (fera-full acc k cp wvs)
			(if (mm1-null? wvs) acc
				(fera-full
					(list 'Lmpd (fer-lift (car wvs) (+ k 1))
						(list 'Lmpd (fer-lift cp (+ k 1))
							(list 'Lmpd 'anr (list 'Lsyl 'fe_upFull (list 'Lsyl acc 'anl))))) (+ k 1) cp
					(cdr wvs))))
		(define (fera-take k l) (if (= k 0) '() (cons (car l) (fera-take (- k 1) (cdr l)))))
		# The `fer_eok` proof of the `k`-th update: `ok` applied to `fe_full`, the index `cp`, then the proofs `rest`
		(define (fera-mps k acc l)
			(if (mm1-null? l) acc (fera-mps k (list 'Lmpd (fer-lift (car l) k) acc) (cdr l))))
		(define (fera-ok k full0 cp wvs ok rest)
			(list 'raw
				(fera-mps k
					(list 'Lmpd (fer-lift cp k) (list 'Lsyl ok (fera-full full0 0 cp (fera-take k wvs)))) rest)))
		(theorem F fera_wvK ((P X class)) #"ws_w64 X -> fe_wv P fe_hK X"
			(fresh (list 'Lsyl 'orl (list 'iand (list 'La1i (fera-orin 6 2 'mEqId)) 'Lid))))
		(theorem F fera_wvN ((P X class)) #"ws_w64 X -> fe_wv P fe_hN X"
			(fresh (list 'Lsyl 'orl (list 'iand (list 'La1i (fera-orin 6 3 'mEqId)) 'Lid))))
		(theorem F fera_wvB ((P X class)) #"ws_w64 X -> fe_wv P fe_hB X"
			(fresh (list 'Lsyl 'orl (list 'iand (list 'La1i (fera-orin 6 4 'mEqId)) 'Lid))))
		(theorem F fera_wvF ((P X class)) #"ws_w64 X -> fe_wv P fe_hF X"
			(fresh (list 'Lsyl 'orl (list 'iand (list 'La1i (fera-orin 6 5 'mEqId)) 'Lid))))
		(theorem F fera_wvU ((P X class)) #"ws_w64 X -> fe_wv P fe_hU X"
			(fresh (list 'Lsyl 'orl (list 'iand (list 'La1i (fera-orin 6 6 'mEqId)) 'Lid))))
		(theorem F fera_wvC1 ((P X class)) #"fe_has P X fe_S0 -> fe_wv P fe_hC1 X"
			(fresh (list 'Lsyl 'orr (list 'iand (list 'La1i (fera-orin 2 1 'mEqId)) 'Lid))))
		(theorem F fera_wvC2 ((P X class)) #"fe_has P X fe_S0 -> fe_wv P fe_hC2 X"
			(fresh (list 'Lsyl 'orr (list 'iand (list 'La1i (fera-orin 2 2 'mEqId)) 'Lid))))
		(theorem F fera_rBlock ((P Cv SP FP CP U Kd N Bd R CP1 class) (c o w set) (bound d1 d2 d3 d4 d5 set))
			#"fe_blk P Cv fe_S0 (fe_tBlock Kd N Bd R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 Kd -> ws_w64 N -> ws_isSet Bd -> ws_isSet R -> fe_has P Bd fe_S0 -> fe_has P R fe_S0 -> pAdd CP (ms mz) = CP1 -> ws_w64 CP1 -> (yRun (ir_den word_V P) c o <-> E. d1 (fe_up w fe_hK CP Kd d1 /\ E. d2 (fe_up d1 fe_hN CP N d2 /\ E. d3 (fe_up d2 fe_hB CP SP d3 /\ E. d4 (fe_up d3 fe_hC1 CP Bd d4 /\ E. d5 (fe_up d4 fe_hC2 CP R d5 /\ fe_go o (fe_cfg Bd SP FP CP1 U d5)))))))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 13))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(let
							((wvs (list (list 'Lsyl 'fera_wvK (h 5)) (list 'Lsyl 'fera_wvN (h 6)) (list 'Lsyl 'fera_wvB (rg 'an3l)) (list 'Lsyl 'fera_wvC1 (h 9)))))
							(letrec ((ok (lambda (k th rest) (fera-ok k (h 4) (rg 'anlr) wvs th rest))))
								(fer-by 13 (list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'Kd 'w (h 5)) (list 'N 'w (h 6)) (list 'Bd 'c (h 7) (h 9)) (list 'R 'c (h 8) (h 10)) (list 'CP1 'w (h 12))) (list '(sylc fer_opTable _ _) (list 'Lsyl 'fer_opConst64 (h 5)) (ok 0 'fer_okK (list (h 5))) '(sylc fer_opTable _ _) (list 'Lsyl 'fer_opConst64 (h 6)) (ok 1 'fer_okN (list (h 6))) '(sylc fer_opTable _ _) (ok 2 'fer_okB (list (rg 'an3l))) '(sylc fer_opTable _ _) '(sylc fer_opAddr _ _) (ok 3 'fer_okC1 (list (h 7) (h 9))) '(sylc fer_opTable _ _) '(sylc fer_opAddr _ _) (ok 4 'fer_okC2 (list (h 8) (h 10))) '(La1i (fer_opConst64 fer_w64u)) (list 'Lmpd (h 12) (list 'Lmpd (h 11) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opAdd (rg 'anlr)))))))))))))
		(theorem F pub fe_rBlock
			((P Cv SP FP CP U Kd N Bd R CP1 class) (c o w set) (bound d1 d2 d3 d4 d5 set))
			#"fe_blk P Cv fe_S0 (fe_tBlock Kd N Bd R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 Kd -> ws_w64 N -> ws_isSet Bd -> ws_isSet R -> fe_has P Bd fe_S0 -> fe_has P R fe_S0 -> pAdd CP (ms mz) = CP1 -> ws_w64 CP1 -> (yRun (ir_den word_V P) c o <-> E. d1 E. d2 E. d3 E. d4 E. d5 (fe_up w fe_hK CP Kd d1 /\ fe_up d1 fe_hN CP N d2 /\ fe_up d2 fe_hB CP SP d3 /\ fe_up d3 fe_hC1 CP Bd d4 /\ fe_up d4 fe_hC2 CP R d5 /\ fe_go o (fe_cfg Bd SP FP CP1 U d5)))"
			(fera-conv 13 'fera_rBlock 'fera_pre5))
		(theorem F pub fe_rCallNoFit ((P Cv SP FP CP U Np Nl Nr C Bd R Bv U1 class) (c o w set))
			#"fe_blk P Cv fe_S0 (fe_tCall Np Nl Nr C Bd R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 Np -> ws_w64 Nl -> ws_w64 Nr -> ws_w64 C -> ws_isSet Bd -> ws_isSet R -> fe_cl w fe_hBT cz Bv -> ws_w64 Bv -> pAdd U C = U1 -> ws_w64 U1 -> paLT Bv U1 -> (yRun (ir_den word_V P) c o <-> fe_exit word_V c1 o)"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 16))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(fer-by 16
							(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
								(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'Np 'w (h 5))
								(list 'Nl 'w (h 6)) (list 'Nr 'w (h 7)) (list 'C 'w (h 8)) (list 'Bd 's (h 9))
								(list 'R 's (h 10)) (list 'Bv 'w (h 12)) (list 'U1 'w (h 14)))
							(list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64z))
								(list 'Lmpd (h 11) (list 'Lmpd (h 12) '(Lmpd (La1i fer_w64z) (Lsyl fer_opGet64 _))))
								(list 'Lsyl 'fer_opConst64 (h 8))
								(list 'Lmpd (h 14) (list 'Lmpd (h 13) (list 'Lmpd (h 8) (list 'Lsyl 'fer_opAdd (rg 'anr)))))
								(list 'Lmpd (h 15) (list 'Lmpd (h 14) (list 'Lsyl 'fer_opLtT (h 12))))
								'(T (La1i fer_bt1)) '(La1i fer_opC1u)))))))
		(theorem F fera_rCallFit
			((P Cv SP FP CP U Np Nl Nr C Bd R Bv OB SP1 CP1 U1 class) (c o w set)
				(bound d1 d2 d3 d4 d5 d6 set))
			#"fe_blk P Cv fe_S0 (fe_tCall Np Nl Nr C Bd R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 Np -> ws_w64 Nl -> ws_w64 Nr -> ws_w64 C -> fe_cl w fe_hBT cz Bv -> ws_w64 Bv -> ~ paLT Bv U1 -> pAdd OB Np = SP -> ws_w64 OB -> pAdd SP Nl = SP1 -> ws_w64 SP1 -> pAdd CP (ms mz) = CP1 -> ws_w64 CP1 -> pAdd U C = U1 -> ws_w64 U1 -> ws_isSet Bd -> ws_isSet R -> fe_has P R fe_S0 -> fe_has P Bd fe_S0 -> fe_has P fe_aZf fe_sZf -> (yRun (ir_den word_V P) c o <-> E. d1 (fe_up w fe_hK CP c2 d1 /\ E. d2 (fe_up d1 fe_hN CP Nr d2 /\ E. d3 (fe_up d2 fe_hB CP OB d3 /\ E. d4 (fe_up d3 fe_hF CP FP d4 /\ E. d5 (fe_up d4 fe_hU CP U d5 /\ E. d6 (fe_up d5 fe_hC1 CP R d6 /\ fe_go o (fe_cfgZ fe_aZf SP Nl SP1 OB CP1 U1 Bd d6))))))))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 25))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 3)))))
						(let
							((wvs (list '(La1i (fera_wvK fer_w64two)) (list 'Lsyl 'fera_wvN (h 7)) (list 'Lsyl 'fera_wvB (h 13)) (list 'Lsyl 'fera_wvF (rg 'anllr)) (list 'Lsyl 'fera_wvU (rg 'anr)))))
							(letrec ((ok (lambda (k th rest) (fera-ok k (h 4) (rg 'anlr) wvs th rest))))
								(begin (mm1-set-timeout 60000) (tac-bind (fer-by 25 (list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr)) (list 'Np 'w (h 5)) (list 'Nl 'w (h 6)) (list 'Nr 'w (h 7)) (list 'C 'w (h 8)) (list 'Bv 'w (h 10)) (list 'OB 'w (h 13)) (list 'SP1 'w (h 15)) (list 'CP1 'w (h 17)) (list 'U1 'w (h 19)) (list 'Bd 'c (h 20) (h 23)) (list 'R 'c (h 21) (h 22))) (list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64z)) (list 'Lmpd (h 9) (list 'Lmpd (h 10) '(Lmpd (La1i fer_w64z) (Lsyl fer_opGet64 _)))) (list 'Lsyl 'fer_opConst64 (h 8)) (list 'Lmpd (h 19) (list 'Lmpd (h 18) (list 'Lmpd (h 8) (list 'Lsyl 'fer_opAdd (rg 'anr))))) (list 'Lmpd (h 11) (list 'Lmpd (h 19) (list 'Lsyl 'fer_opLtF (h 10)))) '(F (La1i fer_bf0)) '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64two)) (ok 0 'fer_okK (list '(La1i fer_w64two))) '(sylc fer_opTable _ _) (list 'Lsyl 'fer_opConst64 (h 7)) (ok 1 'fer_okN (list (h 7))) '(sylc fer_opTable _ _) (list 'Lsyl 'fer_opConst64 (h 5)) (list 'Lmpd (h 12) (list 'Lmpd (h 13) (list 'Lmpd (h 5) (list 'Lsyl 'fer_opSub (rg 'an3l))))) (ok 2 'fer_okB (list (h 13))) '(sylc fer_opTable _ _) (ok 3 'fer_okF (list (rg 'anllr))) '(sylc fer_opTable _ _) (ok 4 'fer_okU (list (rg 'anr))) '(sylc fer_opTable _ _) '(sylc fer_opAddr _ _) (ok 5 'fer_okC1 (list (h 21) (h 22))) (list 'Lsyl 'fer_opConst64 (h 6)) (list 'Lmpd (h 15) (list 'Lmpd (h 14) (list 'Lmpd (h 6) (list 'Lsyl 'fer_opAdd (rg 'an3l))))) '(La1i (fer_opConst64 fer_w64u)) (list 'Lmpd (h 17) (list 'Lmpd (h 16) (list 'Lmpd '(La1i fer_w64u) (list 'Lsyl 'fer_opAdd (rg 'anlr))))) '(sylc fer_opAddr _ _) '(sylc fer_opAddr _ _))) (lambda (%_) (tac-return (mm1-set-timeout 5000)))))))))))
		(theorem F pub fe_rCallFit
			((P Cv SP FP CP U Np Nl Nr C Bd R Bv OB SP1 CP1 U1 class) (c o w set)
				(bound d1 d2 d3 d4 d5 d6 set))
			#"fe_blk P Cv fe_S0 (fe_tCall Np Nl Nr C Bd R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_w64 Np -> ws_w64 Nl -> ws_w64 Nr -> ws_w64 C -> fe_cl w fe_hBT cz Bv -> ws_w64 Bv -> ~ paLT Bv U1 -> pAdd OB Np = SP -> ws_w64 OB -> pAdd SP Nl = SP1 -> ws_w64 SP1 -> pAdd CP (ms mz) = CP1 -> ws_w64 CP1 -> pAdd U C = U1 -> ws_w64 U1 -> ws_isSet Bd -> ws_isSet R -> fe_has P R fe_S0 -> fe_has P Bd fe_S0 -> fe_has P fe_aZf fe_sZf -> (yRun (ir_den word_V P) c o <-> E. d1 E. d2 E. d3 E. d4 E. d5 E. d6 (fe_up w fe_hK CP c2 d1 /\ fe_up d1 fe_hN CP Nr d2 /\ fe_up d2 fe_hB CP OB d3 /\ fe_up d3 fe_hF CP FP d4 /\ fe_up d4 fe_hU CP U d5 /\ fe_up d5 fe_hC1 CP R d6 /\ fe_go o (fe_cfgZ fe_aZf SP Nl SP1 OB CP1 U1 Bd d6)))"
			(fera-conv 25 'fera_rCallFit 'fera_pre6))))
