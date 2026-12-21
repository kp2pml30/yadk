# Transpiled once from R3.1.3/fe/memRun.mm1 at 53d8059; this is the source
(define-library (frontend wasm instr memRun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm instr mem) F) frontend/wasm/instr/mem:)
		(only (frontend wasm instr mem) fem-app fem-by)
		(only (model yair irSem) sem-app)
		(only (frontend wasm instr runKit) fer-h))
	(export F fmr-common fmr-common%m)
	(begin
		(define F (unit "frontend/wasm/instr/memRun"))
		(import-unit F frontend/wasm/instr/mem:F)
		# Block runs of the byte templates in `word_V`, for a stack address `X * 2^32` with `X < 2^32` and an offset below
		# `2^32`: a hit at `E = X + Off < Z` accesses `heap0`, a miss exits 1 before any access
		(define (fmr-common h) (define (rg k) (list 'Lsyl k (h 3)))
			(list (list 'Cv 's (h 1)) (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr))
				(list 'CP 'w (rg 'anlr)) (list 'U 'w (rg 'anr))))
		(define (fmr-common%m h)
			(mm1-lazy
				(letrec
					((rg
							(lambda (k)
								(mm1-lazy (tac-bind (mm1-call h 3) (lambda (%v2) (tac-return (list 'Lsyl k %v2))))))))
					(tac-bind (tac-bind (mm1-call h 1) (lambda (%v3) (tac-return (list 'Cv 's %v3))))
						(lambda (%v8)
							(tac-bind (tac-bind (rg 'an3l) (lambda (%v4) (tac-return (list 'SP 'w %v4))))
								(lambda (%v9) (tac-bind (tac-bind (rg 'anllr) (lambda (%v5) (tac-return (list 'FP 'w %v5)))) (lambda (%v10) (tac-bind (tac-bind (rg 'anlr) (lambda (%v6) (tac-return (list 'CP 'w %v6)))) (lambda (%v11) (tac-bind (tac-bind (rg 'anr) (lambda (%v7) (tac-return (list 'U 'w %v7)))) (lambda (%v12) (tac-return (list %v8 %v9 %v10 %v11 %v12)))))))))))))))
		(theorem F pub fe_rLoadHit ((P Cv SP FP CP U Off Z R SP1 Xw X E B Bw class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tLoad Off Z R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_isSet R -> fe_has P R fe_S0 -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 Xw -> pMul X u100000000 = Xw -> pNat X -> paLT X u100000000 -> ws_w32 Off -> pAdd X Off = E -> ws_w64 Z -> paLT E Z -> fe_hb w E B -> pMul B u100000000 = Bw -> (yRun (ir_den word_V P) c o <-> E. d (fe_up w fe_hOS SP1 Bw d /\ fe_go o (fe_cfg R SP FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 19))))
					(let ((offw (fem-app 'fem_w32 (list (list 'Lsyl 'anl (h 13)) (list 'Lsyl 'anr (h 13))))))
						(let ((xw (fem-app 'fem_w32 (list (h 11) (h 12)))))
							(let
								((ew (fem-app 'fem_w32add (list (h 11) (h 12) (list 'Lsyl 'anl (h 13)) (list 'Lsyl 'anr (h 13)) (h 14)))))
								(let ((oct (list 'Lsyl 'fem_hbOct (h 17)))) (let ((bn (list 'Lsyl 'anl oct))) (let ((b8 (list 'Lsyl 'anr oct))) (let ((b32 (list 'cv_trD bn b8 '(La1i cv_m8K)))) (let ((bww (fem-app 'fem_w32w (list bn b32 (h 18))))) (let ((xww (fem-app 'fem_w32w (list (h 11) (h 12) (h 10))))) (fem-by 19 (sem-app (fmr-common h) (list (list 'R 'c (h 5) (h 6)) (list 'SP1 'w (h 8)) (list 'Xw 'w xww) (list 'X 'w xw) (list 'Off 'w offw) (list 'E 'w ew) (list 'Z 'w (h 15)) (list 'B 's (list 'Lsyl 'ws_natSet bn)) (list 'Bw 'w bww))) (list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u)) (fem-app 'fer_opSub (list (list 'Lsyl 'an3l (h 3)) '(La1i fer_w64u) (h 8) (h 7))) (fem-app 'fer_opGet64 (list '(La1i ir_czIsSet) (h 8) xww (h 9))) (fem-app 'fem_opShrW (list (h 11) (h 12) (h 10))) (list 'Lsyl 'fer_opConst64 offw) (fem-app 'fer_opAdd (list xw offw (h 14) ew)) (list 'Lsyl 'fer_opConst64 (h 15)) (fem-app 'fer_opLtT (list ew (h 15) (h 16))) '(T (La1i fer_bt1)) '(La1i fem_opMem) (fem-app 'fem_opLoad (list (h 17) (list 'Lsyl 'anl ew) (list 'Lsyl 'anr ew))) (fem-app 'fem_opZext (list bn b8)) (fem-app 'fem_opShlW (list bn b32 (h 18))) (fem-app 'fer_okOS (list (h 4) (h 8) bww)) '(sylc fer_opAddr _ _)))))))))))))))
		(theorem F pub fe_rLoadMiss ((P Cv SP FP CP U Off Z R SP1 Xw X E class) (c o w set))
			#"fe_blk P Cv fe_S0 (fe_tLoad Off Z R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> ws_isSet R -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> fe_cl w fe_hOS SP1 Xw -> pMul X u100000000 = Xw -> pNat X -> paLT X u100000000 -> ws_w32 Off -> pAdd X Off = E -> ws_w64 Z -> ~ paLT E Z -> (yRun (ir_den word_V P) c o <-> fe_exit word_V c1 o)"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 15))))
					(let ((offw (fem-app 'fem_w32 (list (list 'Lsyl 'anl (h 11)) (list 'Lsyl 'anr (h 11))))))
						(let ((xw (fem-app 'fem_w32 (list (h 9) (h 10)))))
							(let
								((ew (fem-app 'fem_w32add (list (h 9) (h 10) (list 'Lsyl 'anl (h 11)) (list 'Lsyl 'anr (h 11)) (h 12)))))
								(let ((xww (fem-app 'fem_w32w (list (h 9) (h 10) (h 8))))) (fem-by 15 (sem-app (fmr-common h) (list (list 'R 's (h 4)) (list 'SP1 'w (h 6)) (list 'Xw 'w xww) (list 'X 'w xw) (list 'Off 'w offw) (list 'E 'w ew) (list 'Z 'w (h 13)))) (list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u)) (fem-app 'fer_opSub (list (list 'Lsyl 'an3l (h 3)) '(La1i fer_w64u) (h 6) (h 5))) (fem-app 'fer_opGet64 (list '(La1i ir_czIsSet) (h 6) xww (h 7))) (fem-app 'fem_opShrW (list (h 9) (h 10) (h 8))) (list 'Lsyl 'fer_opConst64 offw) (fem-app 'fer_opAdd (list xw offw (h 12) ew)) (list 'Lsyl 'fer_opConst64 (h 13)) (fem-app 'fer_opLtF (list ew (h 13) (h 14))) '(F (La1i fer_bf0)) '(La1i fer_opC1u))))))))))
		(theorem F pub fe_rStoreHit
			((P Cv SP FP CP U Off Z R SP1 SP2 Vw V Xw X E Bs class) (c o w set) (bound d set))
			#"fe_blk P Cv fe_S0 (fe_tStore Off Z R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> fe_full word_V P w -> ws_isSet R -> fe_has P R fe_S0 -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> pAdd SP2 (ms mz) = SP1 -> ws_w64 SP2 -> fe_cl w fe_hOS SP1 Vw -> pMul V u100000000 = Vw -> pNat V -> paLT V u100000000 -> fe_cl w fe_hOS SP2 Xw -> pMul X u100000000 = Xw -> pNat X -> paLT X u100000000 -> ws_w32 Off -> pAdd X Off = E -> ws_w64 Z -> paLT E Z -> fe_heap Z w -> ws_rem V word_mod8 = Bs -> (yRun (ir_den word_V P) c o <-> E. d (fe_st w E Bs d /\ fe_go o (fe_cfg R SP2 FP CP U d)))"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 25))))
					(let ((offw (fem-app 'fem_w32 (list (list 'Lsyl 'anl (h 19)) (list 'Lsyl 'anr (h 19))))))
						(let ((xw (fem-app 'fem_w32 (list (h 17) (h 18)))))
							(let ((vw (fem-app 'fem_w32 (list (h 13) (h 14)))))
								(let ((ew (fem-app 'fem_w32add (list (h 17) (h 18) (list 'Lsyl 'anl (h 19)) (list 'Lsyl 'anr (h 19)) (h 20))))) (let ((xww (fem-app 'fem_w32w (list (h 17) (h 18) (h 16))))) (let ((vww (fem-app 'fem_w32w (list (h 13) (h 14) (h 12))))) (let ((rem (list 'Lsyl 'anl (list 'Lsyl 'fem_rem (h 13))))) (let ((bsn (list 'mpbid (list 'Lsyl 'bNatCong (h 24)) (list 'Lsyl 'anl rem)))) (let ((bs8 (list 'mpbid (list 'Lsyl 'word_ltCongL (h 24)) (list 'Lsyl 'anr rem)))) (fem-by 25 (sem-app (fmr-common h) (list (list 'R 'c (h 5) (h 6)) (list 'SP1 'w (h 8)) (list 'SP2 'w (h 10)) (list 'Vw 'w vww) (list 'V 'w vw) (list 'Xw 'w xww) (list 'X 'w xw) (list 'Off 'w offw) (list 'E 'w ew) (list 'Z 'w (h 21)) (list 'Bs 's (list 'Lsyl 'ws_natSet bsn)))) (list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u)) (fem-app 'fer_opSub (list (list 'Lsyl 'an3l (h 3)) '(La1i fer_w64u) (h 8) (h 7))) (fem-app 'fer_opGet64 (list '(La1i ir_czIsSet) (h 8) vww (h 11))) (fem-app 'fer_opSub (list (h 8) '(La1i fer_w64u) (h 10) (h 9))) (fem-app 'fer_opGet64 (list '(La1i ir_czIsSet) (h 10) xww (h 15))) (fem-app 'fem_opShrW (list (h 17) (h 18) (h 16))) (list 'Lsyl 'fer_opConst64 offw) (fem-app 'fer_opAdd (list xw offw (h 20) ew)) (list 'Lsyl 'fer_opConst64 (h 21)) (fem-app 'fer_opLtT (list ew (h 21) (h 22))) '(T (La1i fer_bt1)) '(La1i fem_opMem) (fem-app 'fem_opShrW (list (h 13) (h 14) (h 12))) (list 'mpbid (list 'Lsyl 'fem_opCongX (h 24)) (fem-app 'fem_opTrunc (list (h 13) (h 14)))) (fem-app 'fem_sokI (list (h 23) (list 'Lsyl 'anl ew) (h 22) (h 21) bsn bs8)) '(sylc fer_opAddr _ _)))))))))))))))
		(theorem F pub fe_rStoreMiss ((P Cv SP FP CP U Off Z R SP1 SP2 Vw Xw X E class) (c o w set))
			#"fe_blk P Cv fe_S0 (fe_tStore Off Z R) -> ws_isSet Cv -> c = fe_cfg Cv SP FP CP U w -> fe_regs SP FP CP U -> ws_isSet R -> pAdd SP1 (ms mz) = SP -> ws_w64 SP1 -> pAdd SP2 (ms mz) = SP1 -> ws_w64 SP2 -> fe_cl w fe_hOS SP1 Vw -> ws_w64 Vw -> fe_cl w fe_hOS SP2 Xw -> pMul X u100000000 = Xw -> pNat X -> paLT X u100000000 -> ws_w32 Off -> pAdd X Off = E -> ws_w64 Z -> ~ paLT E Z -> (yRun (ir_den word_V P) c o <-> fe_exit word_V c1 o)"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 19))))
					(let ((offw (fem-app 'fem_w32 (list (list 'Lsyl 'anl (h 15)) (list 'Lsyl 'anr (h 15))))))
						(let ((xw (fem-app 'fem_w32 (list (h 13) (h 14)))))
							(let
								((ew (fem-app 'fem_w32add (list (h 13) (h 14) (list 'Lsyl 'anl (h 15)) (list 'Lsyl 'anr (h 15)) (h 16)))))
								(let ((xww (fem-app 'fem_w32w (list (h 13) (h 14) (h 12))))) (fem-by 19 (sem-app (fmr-common h) (list (list 'R 's (h 4)) (list 'SP1 'w (h 6)) (list 'SP2 'w (h 8)) (list 'Vw 'w (h 10)) (list 'Xw 'w xww) (list 'X 'w xw) (list 'Off 'w offw) (list 'E 'w ew) (list 'Z 'w (h 17)))) (list '(sylc fer_opTable _ _) '(La1i (fer_opConst64 fer_w64u)) (fem-app 'fer_opSub (list (list 'Lsyl 'an3l (h 3)) '(La1i fer_w64u) (h 6) (h 5))) (fem-app 'fer_opGet64 (list '(La1i ir_czIsSet) (h 6) (h 10) (h 9))) (fem-app 'fer_opSub (list (h 6) '(La1i fer_w64u) (h 8) (h 7))) (fem-app 'fer_opGet64 (list '(La1i ir_czIsSet) (h 8) xww (h 11))) (fem-app 'fem_opShrW (list (h 13) (h 14) (h 12))) (list 'Lsyl 'fer_opConst64 offw) (fem-app 'fer_opAdd (list xw offw (h 16) ew)) (list 'Lsyl 'fer_opConst64 (h 17)) (fem-app 'fer_opLtF (list ew (h 17) (h 18))) '(F (La1i fer_bf0)) '(La1i fer_opC1u))))))))))))
