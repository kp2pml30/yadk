# Runs of the byte machine built 1 instruction at a time, as R3.4a's `a64fwdPath` and `a64fwdRun` for `a64_step`
(define-library (e2e forward path)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward a64fwdDiff) F) backend/amd64/forward/a64fwdDiff:)
		(prefix (only (backend amd64 step main) F) backend/amd64/step/main:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step unfold) F) backend/amd64/step/unfold:)
		(only (logic zf logic) foldl)
		(only (model amd64 mem sem) bkM-exp bkM-pj))
	(export F af-intro af-elim af-use af-and af-p af-left)
	(begin
		(define F (unit "e2e/forward/path"))
		(import-unit F backend/amd64/forward/a64fwdDiff:F)
		(import-unit F backend/amd64/step/main:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/unfold:F)
		(def F p4f_seen ((I class) (p r tr set) (P S M class) (dummy m n q s w set)) wff
			#"E. n E. w E. q E. s E. m (p4c_reach I p r tr n w /\ a64_cfg q s m tr w /\ q = P /\ s = S /\ m = M)")
		(define (af-intro vs pf)
			(if (mm1-null? vs) pf (list 'Lsyl (list '!! 'iex (car vs)) (af-intro (cdr vs) pf))))
		(define (af-elim vs pf) (if (mm1-null? vs) pf (list '!! 'eex (car vs) (af-elim (cdr vs) pf))))
		(define (af-use vs hs pf)
			(if (mm1-null? vs) pf
				(list '!! 'opsUse (car vs) (list 'La1i (car hs)) (af-use (cdr vs) (cdr hs) pf))))
		(define (af-and ps)
			(if (mm1-null? (cdr ps)) (car ps) (foldl (cdr ps) (car ps) (lambda (a b) (list 'iand a b)))))
		(define (af-p n j) (bkM-pj j n))
		(define (af-left k pf) (if (= k 0) pf (list 'anwl (af-left (- k 1) pf))))
		(theorem F p4f_old ((M P R N S W class)) #"a64_ins M P R N S W -> p4_ins M P R N S W" 'orl)
		(theorem F p4f_insN ((M P R S W X Y class)) #"X = Y -> (p4_ins M P R X S W <-> p4_ins M P R Y S W)"
			(proof (by cong)))
		(theorem F p4f_insS ((M P R N W X Y class)) #"X = Y -> (p4_ins M P R N X W <-> p4_ins M P R N Y W)"
			(proof (by cong)))
		(theorem F p4f_store8W ((M P R N S X Y class)) #"X = Y -> (p4_fxStore8 M P R N S X <-> p4_fxStore8 M P R N S Y)"
			(proof (by cong)))
		(theorem F p4t_cWr3 ((M A X Xc Yc class)) #"Xc = Yc -> (a64_wr M A X Xc <-> a64_wr M A X Yc)"
			'(aneqd
				(aneqd (aneqd (Lsyl bkK_k_x_seq_0 Lid) (Lsyl Teqeq1 (Lsyl bkK_k_x_len_0 Lid)))
					(bkM_rdD Lid (La1i mEqId) (La1i mEqId)))
				(!! aleqd i @ imeq2d @ imeq2d @ Lsyl Teqeq1 @ Lsyl bkK_k_x_at_0 Lid)))
		(theorem F p4f_newW ((M P R N S X Y class)) #"X = Y -> (p4_new M P R N S X <-> p4_new M P R N S Y)"
			(let ((same '(aneq2d (aneq1d (aneq2d Teqeq1)))))
				(with-dummies (aux1)
					`(oreqd ,same (oreqd (aneq2d p4f_store8W)
						(oreqd ,same (oreqd ,same (oreqd ,same (aneq2d (aneq2d p4t_cWr3))))))))))
		(theorem F p4f_insW ((M P R N S X Y class)) #"X = Y -> (p4_ins M P R N S X <-> p4_ins M P R N S Y)"
			'(oreqd a64f_insW p4f_newW))
		(theorem F p4f_edge ((bound p r m t q s m2 set) (u w set))
			#"a64_cfg p r m t u -> a64_cfg q s m2 t w -> p4_ins m p r q s m2 -> iterEdge u w p4c_step"
			(with-dummies (aux1 aux2 aux3 aux4)
				(bkM-exp 3
					(list 'mpbird '(La1i p4cX_stepAt)
						(af-intro '(p r m t q s m2)
							'(!! put t2
								(exp (iand (iand (Lsyl anll anr) (mpbird (Lsyl bkM_cfgT anl) (Lsyl anlr anr))) (orld (iand (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)))))))))))
		(theorem F p4f_snoc ((I class) (p r tr n w n2 w2 set))
			#"p4c_reach I p r tr n w -> zSucc n n2 -> iterEdge w w2 p4c_step -> p4c_reach I p r tr n2 w2"
			'(!! eex m @ !! eex c @ exp @ exp @ Lsyl (!! iex m) @ Lsyl (!! iex c) @ iand (Lsyl anl anll)
				(Lmpd anr (Lmpd anlr (Lsyl xi_foldSuccR (Lsyl anr anll))))))
		(theorem F p4f_reach0 ((I class) (p r tr set) (bound c e m set))
			#"m = I -> a64_cfg p r m tr c -> zEmpty e -> p4c_reach I p r tr e c"
			(bkM-exp 3
				(af-intro '(m)
					'(!! put c2
						(exp
							(iand (iand (Lsyl anll anr) (mpbird (Lsyl bkM_cfgC anl) (Lsyl anlr anr))) (mpbird (Lsyl foldZeroEq (Lsyl anr anr)) (Lsyl eqcom anl))))))))
		(theorem F p4f_cfgPS ((G wff) (p q r s m t w set) (pp #"G -> p =s q") (rr #"G -> r =s s"))
			#"G -> (a64_cfg p r m t w <-> a64_cfg q s m t w)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ aneq2d @ aneqd (Lsyl opCongA rr) (Lsyl opCongA pp)))
		(theorem F p4f_startI ((I P S class) (p r tr set) (bound m c e set))
			#"m = I -> a64_cfg p r m tr c -> zEmpty e -> p = P -> r = S -> p4f_seen I p r tr P S I"
			(let* ((g (lambda (j) (list 'anwr (list 'anwr (af-p 5 j))))))
				(bkM-exp 5
					(af-intro '(e c)
						(list '!! 'put 'q (list 'exp (list '!! 'put 's (list 'exp (af-intro '(m) (af-and (list (list 'Lmpd (g 3) (list 'sylc 'p4f_reach0 (g 1) (g 2))) (list 'mpbird '(p4f_cfgPS (Lsyl anl anr) anl) (g 2)) (list 'mEqTrd '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) (g 4)) (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) (g 5)) (g 1))))))))))))
		(theorem F pub p4f_start ((I P S class) (p r tr set) (si #"ir_isSet I") (ep #"p = P") (er #"r = S"))
			#"p4f_seen I p r tr P S I"
			'(ax_mp tru @ !! opsUse m (La1i si) @ !! opsUse c (La1i bk_cfgExists) @ !! opsUse e
				(La1i emptySet) @ Lmpd (La1i er) @ Lmpd (La1i ep) @ Lmpd anr @ sylc p4f_startI
				(Lsyl anlr anl) anlr))
		(theorem F pub p4f_advance
			((I P R M N S W class) (p r set) (bound tr set) (ns #"ir_isSet N") (ss #"ir_isSet S")
				(ws #"ir_isSet W") (ins #"p4_ins M P R N S W"))
			#"p4f_seen I p r tr P R M -> p4f_seen I p r tr N S W"
			(let*
				((g (lambda (j) (af-left 5 (af-p 5 j)))) (en (af-left 4 'anr)) (es (af-left 3 'anr))
					(ew (af-left 2 'anr)) (cfg (af-left 1 'anr))
					(eq
						(list 'bitrd (list 'p4cX_insD (g 5) (g 3) (g 4)) (list 'bitrd (list 'Lsyl 'p4f_insN en) (list 'bitrd (list 'Lsyl 'p4f_insS es) (list 'Lsyl 'p4f_insW ew)))))
					(edge (list 'Lmpd (list 'mpbird eq '(La1i ins)) (list 'sylc 'p4f_edge (g 2) cfg)))
					(result (af-and (list (list 'Lmpd edge (list 'sylc 'p4f_snoc (g 1) 'anr)) cfg en es ew))))
				(af-elim '(n w a b c) (af-use '(an bs cw) '(ns ss ws) (list '!! 'opsUse 'w2 '(La1i bk_cfgExists) (list '!! 'opsUseSucc 'n2 (af-intro '(n2 w2 an bs cw) result)))))))
		(theorem F p4f_exitD
			((G wff) (M M2 P Q R S B C class) (hm #"G -> M = M2") (hp #"G -> P = Q") (hr #"G -> R = S")
				(hb #"G -> B = C"))
			#"G -> (x_exitStep M P R B <-> x_exitStep M2 Q S C)"
			'(aneqd
				(aneqd
					(aneqd (aneqd (bkM_fetchD hm hp) (bkM_fetchAtD hm hp))
						(aneqd (Teqeq1d (bkM_byteD hm hp)) (Lsyl Teqeq2 (bkM_codeD hm hp))))
					(Lsyl Teqeq1 (bkM_regD hr)))
				(aneqd (Teqeqd (bkM_regD hr) hb) (oreqd (Lsyl Teqeq1 hb) (Lsyl Teqeq1 hb)))))
		(theorem F pub p4f_startG ((I P S class) (p r tr set) (si #"ir_isSet I"))
			#"(p = P /\ r = S) -> p4f_seen I p r tr P S I"
			'(!! opsUse m (La1i si) @ !! opsUse c (La1i bk_cfgExists) @ !! opsUse e (La1i emptySet) @ Lmpd
				(anwl (anwl (anwl anr))) @ Lmpd (anwl (anwl (anwl anl))) @ Lmpd anr @ sylc p4f_startI
				(Lsyl anlr anl) anlr))
		(theorem F pub p4f_endG ((I P R M B class) (p r bit set) (bound tr set) (ex #"x_exitStep M P R B"))
			#"p4f_seen I p r tr P R M -> (zEmpty tr /\ bit = B) -> p4c_run I p r tr bit"
			(af-elim '(n w q s m)
				(list 'exp
					(af-intro '(n w q s m)
						(list '!! 'put 't
							(list 'exp (list 'iand (list 'iand (list 'anwr (list 'anwl (af-p 5 1))) (list 'iand (list 'mpbird '(Lsyl bkM_cfgT anl) (list 'anwr (list 'anwl (af-p 5 2)))) '(mpbird (Lsyl emptyCong anl) (Lsyl anrl anr)))) (list 'anwr (list 'mpbird (list 'p4f_exitD (list 'anwl (af-p 5 5)) (list 'anwl (af-p 5 3)) (list 'anwl (af-p 5 4)) 'anrr) '(La1i ex))))))))))
		(theorem F pub p4f_finish
			((I P R M B class) (p r bit set) (bound tr set) (start #"p4f_seen I p r tr P R M")
				(z #"zEmpty tr") (eb #"bit = B") (ex #"x_exitStep M P R B"))
			#"p4c_run I p r tr bit"
			(list 'ax_mp 'start
				(af-elim '(n w q s m)
					(af-intro '(n w q s m)
						(list '!! 'put 't
							(list 'exp (list 'iand (list 'iand (list 'anwr (af-p 5 1)) (list 'iand (list 'mpbird '(Lsyl bkM_cfgT anl) (list 'anwr (af-p 5 2))) '(mpbird (Lsyl emptyCong anl) (La1i z)))) (list 'anwr (list 'mpbird (list 'p4f_exitD (af-p 5 5) (af-p 5 3) (af-p 5 4) '(La1i eb)) '(La1i ex))))))))))))
