# Copied from R3.4b/rangeT.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd rangeT)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd rangeW) F) R3.1.3/fwd/rangeW:)
		(only (R3.1.3 stage R2.3.2b yair sumDen) nth)
		(only (R3.1.3 stage R3.1.2 fe runKit) fer-h)
		(only (R3.1.3 stage R2.3.2b yair irSem) sem-app)
		(only (R3.1.3 fwd rangeW) rg-by rgApp))
	(export F rgtRegs rgtRegs%m rgtB rgtTab rgtAddr rgtOne rgtZero rgtBt rgtBf rgtDec rgtCode rgtWin rgtWinZ rgtWinC rgtBin rgtBin%m)
	(begin
		(define F (unit "R3.1.3/fwd/rangeT"))
		(import-unit F R3.1.3/fwd/rangeW:F)
		# Per template: every table index applied inside the block is below `N`, every jump keeps its window. Entry
		# `sp fp cp u` in `SP FP CP U`; derived indices are class variables given by their defining equations
		# Table entries of the entry registers from the `fe_regs` antecedent `r`
		(define (rgtRegs h r) (define (rg k) (list 'Lsyl k (h r)))
			(list (list 'SP 'w (rg 'an3l)) (list 'FP 'w (rg 'anllr)) (list 'CP 'w (rg 'anlr))
				(list 'U 'w (rg 'anr))))
		(define (rgtRegs%m h r)
			(mm1-lazy
				(letrec
					((rg
							(lambda (k)
								(mm1-lazy (tac-bind (mm1-call h r) (lambda (%v2) (tac-return (list 'Lsyl k %v2))))))))
					(tac-bind (tac-bind (rg 'an3l) (lambda (%v3) (tac-return (list 'SP 'w %v3))))
						(lambda (%v7)
							(tac-bind (tac-bind (rg 'anllr) (lambda (%v4) (tac-return (list 'FP 'w %v4))))
								(lambda (%v8) (tac-bind (tac-bind (rg 'anlr) (lambda (%v5) (tac-return (list 'CP 'w %v5)))) (lambda (%v9) (tac-bind (tac-bind (rg 'anr) (lambda (%v6) (tac-return (list 'U 'w %v6)))) (lambda (%v10) (tac-return (list %v7 %v8 %v9 %v10)))))))))))))
		# `pNat X /\ paLT X N` from `ws_w64 X` and `paLT X N`
		(define (rgtB wp lt) (list 'iand (list 'Lsyl 'anl wp) lt))
		(define rgtTab '(x (sylc fer_opTable _ _)))
		(define rgtAddr '(x (sylc fer_opAddr _ _)))
		(define rgtOne '(x (La1i (fer_opConst64 fer_w64u))))
		(define rgtZero '(x (La1i (fer_opConst64 fer_w64z))))
		(define rgtBt '(T (La1i fer_bt1)))
		(define rgtBf '(F (La1i fer_bf0)))
		# Exact `A - 1 = C`
		(define (rgtDec aw cw eq) (list 'x (rgApp 'fer_opSub aw '(La1i fer_w64u) cw eq)))
		# Exact code read of `X` at `I` in table `hh` (a set-ness proof of the handle)
		(define (rgtCode hh iw has cl pb) (list 'gx (rgApp 'fer_opGetC hh iw has cl) pb))
		(define rgtWin
			(mm1-fix-variadic
				(lambda (rgtWin %args)
					(let* ((w (list-ref %args 0)) (hs (list-tail %args 1))) (list 'j (sem-app w hs))))))
		(define rgtWinZ (list 'rg_winZ '_ '_ '_ '_ '_ '_ '_ '_))
		(define rgtWinC (list 'rg_winCp '_ '_ '_ '_ '_ '_ '_ '_ '_))
		(theorem F pub rgt_const ((P N B L R SP FP CP U class) (w s set))
			#"ws_w64 L -> ir_isSet R -> fe_regs SP FP CP U -> paLT SP N -> ~ R = fe_aRet -> fer_c (fe_tConst L R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 5))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 2)))))
						(rg-by 5 (sem-app (list (list 'L 'w (h 0)) (list 'R 's (h 1))) (rgtRegs h 2))
							(list rgtTab (list 'x (list 'Lsyl 'fer_opConst64 (h 0)))
								(list 's (rgtB (rg 'an3l) (h 3))) 'a 'a rgtAddr (list 'J (h 4))))))))
		(theorem F pub rgt_get ((P N B I R SP FP CP U FI class) (w s set))
			#"ws_w64 I -> ir_isSet R -> fe_regs SP FP CP U -> pAdd FP I = FI -> ws_w64 FI -> paLT FI N -> paLT SP N -> ~ R = fe_aRet -> fer_c (fe_tGet I R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 8))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 2)))))
						(rg-by 8
							(sem-app (list (list 'I 'w (h 0)) (list 'R 's (h 1)) (list 'FI 'w (h 4)))
								(rgtRegs h 2))
							(list rgtTab (list 'x (list 'Lsyl 'fer_opConst64 (h 0)))
								(list 'x (rgApp 'fer_opAdd (rg 'anllr) (h 0) (h 3) (h 4)))
								(list 'g (rgtB (h 4) (h 5))) (list 's (rgtB (rg 'an3l) (h 6))) 'a 'a rgtAddr
								(list 'J (h 7))))))))
		(theorem F pub rgt_set ((P N B I R SP FP CP U S1 FI class) (w s set))
			#"ws_w64 I -> ir_isSet R -> fe_regs SP FP CP U -> ws_w64 S1 -> pAdd S1 c1 = SP -> paLT S1 N -> pAdd FP I = FI -> ws_w64 FI -> paLT FI N -> ~ R = fe_aRet -> fer_c (fe_tSet I R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 10))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 2)))))
						(rg-by 10
							(sem-app
								(list (list 'I 'w (h 0)) (list 'R 's (h 1)) (list 'S1 'w (h 3)) (list 'FI 'w (h 7)))
								(rgtRegs h 2))
							(list rgtTab rgtOne (rgtDec (rg 'an3l) (h 3) (h 4)) (list 'g (rgtB (h 3) (h 5)))
								(list 'x (list 'Lsyl 'fer_opConst64 (h 0)))
								(list 'x (rgApp 'fer_opAdd (rg 'anllr) (h 0) (h 6) (h 7)))
								(list 's (rgtB (h 7) (h 8))) rgtAddr (list 'J (h 9))))))))
		# Binary data templates: two pops at `sp - 1` and `sp - 2`, the result at `sp - 2`; `R` not the return helper at
		# antecedent 8
		(define (rgtBin n tail) (define (h k) (fer-h k n)) (define (rg k) (list 'Lsyl k (h 1)))
			(list (sem-app (list (list 'R 's (h 0)) (list 'S1 'w (h 2)) (list 'S2 'w (h 4))) (rgtRegs h 1))
				(sem-app
					(list rgtTab rgtOne (rgtDec (rg 'an3l) (h 2) (h 3)) (list 'g (rgtB (h 2) (h 6)))
						(rgtDec (h 2) (h 4) (h 5)) (list 'g (rgtB (h 4) (h 7))))
					(tail (list 's (rgtB (h 4) (h 7))) (list 'J (h 8))))))
		(define (rgtBin%m n tail)
			(mm1-lazy
				(letrec ((h (lambda (k) (fer-h k n))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 1)))))
						(tac-bind
							(tac-bind (mm1-call tail (list 's (rgtB (h 4) (h 7))) (list 'J (h 8)))
								(lambda (%v11) (tac-return (sem-app (list rgtTab rgtOne (rgtDec (rg 'an3l) (h 2) (h 3)) (list 'g (rgtB (h 2) (h 6))) (rgtDec (h 2) (h 4) (h 5)) (list 'g (rgtB (h 4) (h 7)))) %v11))))
							(lambda (%v12)
								(tac-return (list (sem-app (list (list 'R 's (h 0)) (list 'S1 'w (h 2)) (list 'S2 'w (h 4))) (rgtRegs h 1)) %v12))))))))
		(theorem F pub rgt_add ((P N B R SP FP CP U S1 S2 class) (w s set))
			#"ir_isSet R -> fe_regs SP FP CP U -> ws_w64 S1 -> pAdd S1 c1 = SP -> ws_w64 S2 -> pAdd S2 c1 = S1 -> paLT S1 N -> paLT S2 N -> ~ R = fe_aRet -> fer_c (fe_tAdd R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(let ((tu (rgtBin 9 (lambda (st j) (list 'a st rgtAddr j))))) (rg-by 9 (car tu) (nth 1 tu)))))
		(theorem F pub rgt_sub ((P N B R SP FP CP U S1 S2 class) (w s set))
			#"ir_isSet R -> fe_regs SP FP CP U -> ws_w64 S1 -> pAdd S1 c1 = SP -> ws_w64 S2 -> pAdd S2 c1 = S1 -> paLT S1 N -> paLT S2 N -> ~ R = fe_aRet -> fer_c (fe_tSub R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(let ((tu (rgtBin 9 (lambda (st j) (list 'a st rgtAddr j))))) (rg-by 9 (car tu) (nth 1 tu)))))
		(theorem F pub rgt_eq ((P N B R SP FP CP U S1 S2 L class) (w s set))
			#"ir_isSet R -> fe_regs SP FP CP U -> ws_w64 S1 -> pAdd S1 c1 = SP -> ws_w64 S2 -> pAdd S2 c1 = S1 -> paLT S1 N -> paLT S2 N -> ~ R = fe_aRet -> ir_isSet L -> fer_c (fe_tEq L R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(let ((tu (rgtBin 10 (lambda (st j) (list 'a 'U 'a st rgtAddr j 'a st rgtAddr j)))))
					(rg-by 10 (cons (list 'L 's (fer-h 9 10)) (car tu)) (nth 1 tu)))))
		(theorem F pub rgt_eqz ((P N B R SP FP CP U S1 L class) (w s set))
			#"ir_isSet R -> fe_regs SP FP CP U -> ws_w64 S1 -> pAdd S1 c1 = SP -> paLT S1 N -> ir_isSet L -> ~ R = fe_aRet -> fer_c (fe_tEqz L R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 7))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 1)))))
						(let ((st (list 's (rgtB (h 2) (h 4)))))
							(let ((j (list 'J (h 6))))
								(rg-by 7 (sem-app (list (list 'R 's (h 0)) (list 'S1 'w (h 2)) (list 'L 's (h 5))) (rgtRegs h 1)) (list rgtTab rgtOne (rgtDec (rg 'an3l) (h 2) (h 3)) (list 'g (rgtB (h 2) (h 4))) 'a 'a 'U 'a st rgtAddr j st rgtAddr j))))))))
		(theorem F pub rgt_brIf ((P N B R Br SP FP CP U S1 class) (w s set))
			#"ir_isSet R -> ir_isSet Br -> fe_regs SP FP CP U -> ws_w64 S1 -> pAdd S1 c1 = SP -> paLT S1 N -> ~ R = fe_aRet -> ~ Br = fe_aRet -> fer_c (fe_tBrIf R Br) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 8))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 2)))))
						(rg-by 8
							(sem-app (list (list 'R 's (h 0)) (list 'Br 's (h 1)) (list 'S1 'w (h 3)))
								(rgtRegs h 2))
							(list rgtTab rgtOne (rgtDec (rg 'an3l) (h 3) (h 4)) (list 'g (rgtB (h 3) (h 5)))
								'a 'a 'U rgtAddr (list 'J (h 6)) rgtAddr (list 'J (h 7))))))))
		(theorem F pub rgt_block ((P N B Kd Na Bd R SP FP CP U class) (w s set))
			#"ir_isSet Kd -> ir_isSet Na -> ir_isSet Bd -> ir_isSet R -> fe_regs SP FP CP U -> paLT CP N -> ~ Bd = fe_aRet -> fer_c (fe_tBlock Kd Na Bd R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 7))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 4)))))
						(let ((st (list 's (rgtB (rg 'anlr) (h 5)))))
							(rg-by 7
								(sem-app (list (list 'Kd 's (h 0)) (list 'Na 's (h 1)) (list 'Bd 's (h 2)) (list 'R 's (h 3))) (rgtRegs h 4))
								(list rgtTab 'a st rgtTab 'a st rgtTab st rgtTab rgtAddr st rgtTab 'a st 'a 'a (list 'J (h 6)))))))))
		(theorem F pub rgt_brUp ((P N B Br SP FP CP U class) (w s set))
			#"ir_isSet Br -> fe_regs SP FP CP U -> ~ Br = fe_aRet -> fer_c (fe_tBrUp Br) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 3))))
					(rg-by 3 (cons (list 'Br 's (h 0)) (rgtRegs h 1)) (list 'a 'a rgtAddr (list 'J (h 2)))))))
		(theorem F pub rgt_trap ((P N B SP FP CP U class) (w s set))
			#"fe_regs SP FP CP U -> fer_c fe_tTrap (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof (letrec ((h (lambda (k) (fer-h k 1)))) (rg-by 1 (rgtRegs h 0) '(a)))))
		(theorem F pub rgt_invoke ((P N B SP FP CP U class) (w s set))
			#"fe_regs SP FP CP U -> ~ fe_cInvoke = fe_aRet -> fer_c fe_tInvoke (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 2)))) (rg-by 2 (rgtRegs h 0) (list rgtAddr (list 'J (h 1)))))))
		# `return`: a frame on top enters the return helper with `sp` at most `B`; a label continues with `return`
		(theorem F pub rgt_ret ((P N B SP FP CP U T class) (w s set))
			#"fe_regs SP FP CP U -> ws_w64 T -> pAdd T c1 = CP -> paLT T N -> ws_le SP B -> ~ fe_cRet = fe_aRet -> fer_c fe_tRet (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 6))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(rg-by 6 (cons (list 'T 'w (h 1)) (rgtRegs h 0))
							(list rgtOne (rgtDec (rg 'anlr) (h 1) (h 2)) rgtTab (list 'g (rgtB (h 1) (h 3)))
								'a 'a 'U rgtAddr (list 'JR (h 4)) rgtAddr (list 'J (h 5))))))))
		# Zero fill: `n = 0` enters the continuation, else the cell at `p` and a jump with `p + 1`, `n - 1`
		(theorem F pub rgt_zf0 ((P N B Pp Nn SP FP CP U K class) (w s set))
			#"ws_w64 Pp -> ws_w64 Nn -> Nn = cz -> fe_regs SP FP CP U -> ir_isSet K -> ~ K = fe_aRet -> fer_c fe_tZf (ir_pair Pp (ir_pair Nn (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_pair K (ir_l1 w)))))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 6))))
					(rg-by 6
						(sem-app (list (list 'Pp 'w (h 0)) (list 'Nn 'w (h 1)) (list 'K 's (h 4)))
							(rgtRegs h 3))
						(list rgtZero (list 'x (rgApp 'fer_opEqT (h 1) '(La1i fer_w64z) (h 2))) rgtBt
							(list 'J (h 5)))))))
		(theorem F pub rgt_zf1 ((P N B Pp Nn SP FP CP U K P1 N1 class) (w s set))
			#"ws_w64 Pp -> ws_w64 Nn -> ~ Nn = cz -> fe_regs SP FP CP U -> ir_isSet K -> pAdd Pp c1 = P1 -> ws_w64 P1 -> pAdd N1 c1 = Nn -> ws_w64 N1 -> paLT Pp N -> ws_le (pAdd P1 N1) B -> ~ K = fe_aRet -> fer_c fe_tZf (ir_pair Pp (ir_pair Nn (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_pair K (ir_l1 w)))))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 12))))
					(rg-by 12
						(sem-app
							(list (list 'Pp 'w (h 0)) (list 'Nn 'w (h 1)) (list 'K 's (h 4))
								(list 'P1 'w (h 6)) (list 'N1 'w (h 8))) (rgtRegs h 3))
						(list rgtZero (list 'x (rgApp 'fer_opEqF (h 1) '(La1i fer_w64z) (h 2))) rgtBf rgtTab
							(list 's (rgtB (h 0) (h 9))) rgtOne
							(list 'x (rgApp 'fer_opAdd (h 0) '(La1i fer_w64u) (h 5) (h 6)))
							(rgtDec (h 1) (h 8) (h 7)) 'a (rgtWin rgtWinZ (h 10) (h 11)))))))
		# Copy: `n = 0` enters the continuation, else the cell `s` to `t` and a jump with `s + 1`, `t + 1`, `n - 1`
		(theorem F pub rgt_cp0 ((P N B Ss Tt Nn SP FP CP U K class) (w s set))
			#"ws_w64 Ss -> ws_w64 Tt -> ws_w64 Nn -> Nn = cz -> fe_regs SP FP CP U -> ir_isSet K -> ~ K = fe_aRet -> fer_c fe_tCp (ir_pair Ss (ir_pair Tt (ir_pair Nn (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_pair K (ir_l1 w))))))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 7))))
					(rg-by 7
						(sem-app
							(list (list 'Ss 'w (h 0)) (list 'Tt 'w (h 1)) (list 'Nn 'w (h 2))
								(list 'K 's (h 5))) (rgtRegs h 4))
						(list rgtZero (list 'x (rgApp 'fer_opEqT (h 2) '(La1i fer_w64z) (h 3))) rgtBt
							(list 'J (h 6)))))))
		(theorem F pub rgt_cp1 ((P N B Ss Tt Nn SP FP CP U K S1 N1 class) (w s set))
			#"ws_w64 Ss -> ws_w64 Tt -> ws_w64 Nn -> ~ Nn = cz -> fe_regs SP FP CP U -> ir_isSet K -> pAdd Ss c1 = S1 -> ws_w64 S1 -> pAdd N1 c1 = Nn -> ws_w64 N1 -> paLT Ss N -> paLT Tt N -> ws_le (pAdd S1 N1) B -> ~ K = fe_aRet -> fer_c fe_tCp (ir_pair Ss (ir_pair Tt (ir_pair Nn (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_pair K (ir_l1 w))))))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 14))))
					(rg-by 14
						(sem-app
							(list (list 'Ss 'w (h 0)) (list 'Tt 'w (h 1)) (list 'Nn 'w (h 2))
								(list 'K 's (h 5)) (list 'S1 'w (h 7)) (list 'N1 'w (h 9))) (rgtRegs h 4))
						(list rgtZero (list 'x (rgApp 'fer_opEqF (h 2) '(La1i fer_w64z) (h 3))) rgtBf rgtTab
							(list 'g (rgtB (h 0) (h 10))) (list 's (rgtB (h 1) (h 11))) rgtOne
							(list 'x (rgApp 'fer_opAdd (h 0) '(La1i fer_w64u) (h 6) (h 7))) 'a
							(rgtDec (h 2) (h 9) (h 8)) 'a (rgtWin rgtWinC (h 12) (h 13)))))))
		# Return helper: reads the frame record at `cp - 1`, copies the `N` results at `sp - N` down, resumes at `Res`
		(theorem F pub rgt_hret ((P N B SP FP CP U T NV SRC Res class) (w s set))
			#"fe_regs SP FP CP U -> ws_w64 T -> pAdd T c1 = CP -> paLT T N -> fe_cl w fe_hN T NV -> ws_w64 NV -> pAdd SRC NV = SP -> ws_w64 SRC -> ws_le SP B -> ir_isSet Res -> fe_has P Res fe_S0 -> fe_cl w fe_hC1 T Res -> ~ Res = fe_aRet -> fer_c fe_tHRet (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 13))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(let ((gT (list 'g (rgtB (h 1) (h 3)))))
							(rg-by 13
								(sem-app (list (list 'T 'w (h 1)) (list 'NV 'w (h 5)) (list 'SRC 'w (h 7)) (list 'Res 's (h 9))) (rgtRegs h 0))
								(list rgtOne (rgtDec (rg 'anlr) (h 1) (h 2)) rgtTab (list 'gx (rgApp 'fer_opGet64 '(La1i ir_n2IsSet) (h 1) (h 5) (h 4)) (rgtB (h 1) (h 3))) rgtTab gT rgtTab gT rgtTab gT rgtTab (rgtCode '(La1i ir_n6IsSet) (h 1) (h 10) (h 11) (rgtB (h 1) (h 3))) (list 'x (rgApp 'fer_opSub (rg 'an3l) (h 5) (h 7) (h 6))) 'a 'a (rgtWin rgtWinC (list 'mpbird (list 'Lsyl 'rg_leCong (h 6)) (h 8)) (h 12)))))))))
		# `br 0` on a frame (kind 2), a loop (kind 1, restarting `Bd`) and a block (kind 0, continuing at `Aft`) record at
		# `cp - 1`
		(theorem F pub rgt_br0F ((P N B SP FP CP U T class) (w s set))
			#"fe_regs SP FP CP U -> ws_w64 T -> pAdd T c1 = CP -> paLT T N -> fe_cl w fe_hK T c2 -> ws_le SP B -> fer_c fe_tBr0 (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 6))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(rg-by 6 (cons (list 'T 'w (h 1)) (rgtRegs h 0))
							(list rgtOne (rgtDec (rg 'anlr) (h 1) (h 2)) rgtTab
								(list 'gx (rgApp 'fer_opGet64 '(La1i ir_n1IsSet) (h 1) '(La1i fer_w64two) (h 4)) (rgtB (h 1) (h 3)))
								'(x (La1i (fer_opConst64 fer_w64two)))
								'(x (La1i (fer_opEqT fer_w64two fer_w64two mEqId))) rgtBt rgtAddr
								(list 'JR (h 5))))))))
		(theorem F pub rgt_br0L ((P N B SP FP CP U T Bd class) (w s set))
			#"fe_regs SP FP CP U -> ws_w64 T -> pAdd T c1 = CP -> paLT T N -> fe_cl w fe_hK T c1 -> ir_isSet Bd -> fe_has P Bd fe_S0 -> fe_cl w fe_hC1 T Bd -> ~ Bd = fe_aRet -> fer_c fe_tBr0 (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 9))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(let ((gT (list 'g (rgtB (h 1) (h 3)))))
							(rg-by 9 (sem-app (list (list 'T 'w (h 1)) (list 'Bd 's (h 5))) (rgtRegs h 0))
								(list rgtOne (rgtDec (rg 'anlr) (h 1) (h 2)) rgtTab (list 'gx (rgApp 'fer_opGet64 '(La1i ir_n1IsSet) (h 1) '(La1i fer_w64u) (h 4)) (rgtB (h 1) (h 3))) '(x (La1i (fer_opConst64 fer_w64two))) '(x (La1i (fer_opEqF fer_w64u fer_w64two word_width1Ne2))) rgtBf '(x (La1i (fer_opEqT fer_w64u fer_w64u mEqId))) rgtBt rgtTab gT rgtTab (rgtCode '(La1i ir_n6IsSet) (h 1) (h 6) (h 7) (rgtB (h 1) (h 3))) (list 'J (h 8)))))))))
		(theorem F pub rgt_br0B ((P N B SP FP CP U T NV SRC Aft class) (w s set))
			#"fe_regs SP FP CP U -> ws_w64 T -> pAdd T c1 = CP -> paLT T N -> fe_cl w fe_hK T cz -> fe_cl w fe_hN T NV -> ws_w64 NV -> pAdd SRC NV = SP -> ws_w64 SRC -> ws_le SP B -> ir_isSet Aft -> fe_has P Aft fe_S0 -> fe_cl w fe_hC2 T Aft -> ~ Aft = fe_aRet -> fer_c fe_tBr0 (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 14))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(let ((gT (list 'g (rgtB (h 1) (h 3)))))
							(rg-by 14
								(sem-app (list (list 'T 'w (h 1)) (list 'NV 'w (h 6)) (list 'SRC 'w (h 8)) (list 'Aft 's (h 10))) (rgtRegs h 0))
								(list rgtOne (rgtDec (rg 'anlr) (h 1) (h 2)) rgtTab (list 'gx (rgApp 'fer_opGet64 '(La1i ir_n1IsSet) (h 1) '(La1i fer_w64z) (h 4)) (rgtB (h 1) (h 3))) '(x (La1i (fer_opConst64 fer_w64two))) '(x (La1i (fer_opEqF fer_w64z fer_w64two word_width0Ne2))) rgtBf '(x (La1i (fer_opEqF fer_w64z fer_w64u word_width0Ne1))) rgtBf rgtTab (list 'gx (rgApp 'fer_opGet64 '(La1i ir_n2IsSet) (h 1) (h 6) (h 5)) (rgtB (h 1) (h 3))) rgtTab gT rgtTab (rgtCode '(La1i ir_n7IsSet) (h 1) (h 11) (h 12) (rgtB (h 1) (h 3))) (list 'x (rgApp 'fer_opSub (rg 'an3l) (h 6) (h 8) (h 7))) 'a 'a (rgtWin rgtWinC (list 'mpbird (list 'Lsyl 'rg_leCong (h 7)) (h 9)) (h 13)))))))))
		# End of code: the root (`cp = 0`) exits; otherwise a frame (kind 2) enters the return helper and a label continues
		# at `Aft`
		(theorem F pub rgt_endR ((P N B SP FP CP U class) (w s set))
			#"fe_regs SP FP CP U -> CP = cz -> fer_c fe_tEnd (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 2))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(rg-by 2 (rgtRegs h 0)
							(list rgtZero (list 'x (rgApp 'fer_opEqT (rg 'anlr) '(La1i fer_w64z) (h 1))) rgtBt
								'a))))))
		(theorem F pub rgt_endF ((P N B SP FP CP U T class) (w s set))
			#"fe_regs SP FP CP U -> ~ CP = cz -> ws_w64 T -> pAdd T c1 = CP -> paLT T N -> fe_cl w fe_hK T c2 -> ws_le SP B -> fer_c fe_tEnd (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 7))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(rg-by 7 (cons (list 'T 'w (h 2)) (rgtRegs h 0))
							(list rgtZero (list 'x (rgApp 'fer_opEqF (rg 'anlr) '(La1i fer_w64z) (h 1))) rgtBf
								rgtOne (rgtDec (rg 'anlr) (h 2) (h 3)) rgtTab
								(list 'gx (rgApp 'fer_opGet64 '(La1i ir_n1IsSet) (h 2) '(La1i fer_w64two) (h 5)) (rgtB (h 2) (h 4)))
								'(x (La1i (fer_opConst64 fer_w64two)))
								'(x (La1i (fer_opEqT fer_w64two fer_w64two mEqId))) rgtBt rgtAddr
								(list 'JR (h 6))))))))
		(theorem F pub rgt_endB ((P N B SP FP CP U T KV Aft class) (w s set))
			#"fe_regs SP FP CP U -> ~ CP = cz -> ws_w64 T -> pAdd T c1 = CP -> paLT T N -> fe_cl w fe_hK T KV -> ws_w64 KV -> ~ KV = c2 -> ir_isSet Aft -> fe_has P Aft fe_S0 -> fe_cl w fe_hC2 T Aft -> ~ Aft = fe_aRet -> fer_c fe_tEnd (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 12))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 0)))))
						(rg-by 12
							(sem-app (list (list 'T 'w (h 2)) (list 'KV 'w (h 6)) (list 'Aft 's (h 8)))
								(rgtRegs h 0))
							(list rgtZero (list 'x (rgApp 'fer_opEqF (rg 'anlr) '(La1i fer_w64z) (h 1))) rgtBf
								rgtOne (rgtDec (rg 'anlr) (h 2) (h 3)) rgtTab
								(list 'gx (rgApp 'fer_opGet64 '(La1i ir_n1IsSet) (h 2) (h 6) (h 5)) (rgtB (h 2) (h 4)))
								'(x (La1i (fer_opConst64 fer_w64two)))
								(list 'x (rgApp 'fer_opEqF (h 6) '(La1i fer_w64two) (h 7))) rgtBf rgtTab
								(rgtCode '(La1i ir_n7IsSet) (h 2) (h 9) (h 10) (rgtB (h 2) (h 4)))
								(list 'J (h 11))))))))
		# `call`: the budget cell 0 is read; a denial exits, an admission writes the frame record at `cp` and zero fills
		# the declared locals `[sp, sp + Nl)`, then runs `Bd`
		(theorem F pub rgt_callD ((P N B Np Nl Nr C Bd R SP FP CP U BV U1 class) (w s set))
			#"ir_isSet Np -> ir_isSet Nl -> ir_isSet Nr -> ws_w64 C -> ir_isSet Bd -> ir_isSet R -> fe_regs SP FP CP U -> fe_cl w fe_hBT cz BV -> ws_w64 BV -> pAdd U C = U1 -> ws_w64 U1 -> paLT BV U1 -> paLT cz N -> fer_c (fe_tCall Np Nl Nr C Bd R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 13))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 6)))))
						(rg-by 13
							(sem-app
								(list (list 'Np 's (h 0)) (list 'Nl 's (h 1)) (list 'Nr 's (h 2)) (list 'C 'w (h 3)) (list 'Bd 's (h 4)) (list 'R 's (h 5)) (list 'BV 'w (h 8)) (list 'U1 'w (h 10)))
								(rgtRegs h 6))
							(list rgtTab rgtZero
								(list 'gx (rgApp 'fer_opGet64 '(La1i ir_n8IsSet) '(La1i fer_w64z) (h 8) (h 7)) (rgtB '(La1i fer_w64z) (h 12)))
								(list 'x (list 'Lsyl 'fer_opConst64 (h 3)))
								(list 'x (rgApp 'fer_opAdd (rg 'anr) (h 3) (h 9) (h 10)))
								(list 'x (rgApp 'fer_opLtT (h 8) (h 10) (h 11))) rgtBt 'a))))))
		(theorem F pub rgt_callA ((P N B Np Nl Nr C Bd R SP FP CP U BV U1 class) (w s set))
			#"ir_isSet Np -> ws_w64 Nl -> ir_isSet Nr -> ws_w64 C -> ir_isSet Bd -> ir_isSet R -> fe_regs SP FP CP U -> fe_cl w fe_hBT cz BV -> ws_w64 BV -> pAdd U C = U1 -> ws_w64 U1 -> ~ paLT BV U1 -> paLT cz N -> paLT CP N -> ws_le (pAdd SP Nl) B -> ~ Bd = fe_aRet -> fer_c (fe_tCall Np Nl Nr C Bd R) (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U (ir_l1 w))))) w s -> rg_all word_V P N B s"
			(mm1-proof
				(letrec ((h (lambda (k) (fer-h k 16))))
					(letrec ((rg (lambda (k) (list 'Lsyl k (h 6)))))
						(let ((st (list 's (rgtB (rg 'anlr) (h 13)))))
							(rg-by 16
								(sem-app (list (list 'Np 's (h 0)) (list 'Nl 'w (h 1)) (list 'Nr 's (h 2)) (list 'C 'w (h 3)) (list 'Bd 's (h 4)) (list 'R 's (h 5)) (list 'BV 'w (h 8)) (list 'U1 'w (h 10))) (rgtRegs h 6))
								(list rgtTab rgtZero (list 'gx (rgApp 'fer_opGet64 '(La1i ir_n8IsSet) '(La1i fer_w64z) (h 8) (h 7)) (rgtB '(La1i fer_w64z) (h 12))) (list 'x (list 'Lsyl 'fer_opConst64 (h 3))) (list 'x (rgApp 'fer_opAdd (rg 'anr) (h 3) (h 9) (h 10))) (list 'x (rgApp 'fer_opLtF (h 8) (h 10) (h 11))) rgtBf rgtTab 'a st rgtTab 'a st rgtTab 'a 'a st rgtTab st rgtTab st rgtTab 'a st (list 'x (list 'Lsyl 'fer_opConst64 (h 1))) 'a 'a 'a rgtAddr 'a (rgtWin rgtWinZ (h 14) (h 15)))))))))))
