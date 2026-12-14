# Transpiled once from R3.4a/a64fwdPath.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a a64fwdPath)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a a64fwdBank) F) R3.4a/a64fwdBank:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.3 a64 sem) bkM-exp bkM-pj))
	(export F af-intro af-elim af-use af-and af-p)
	(begin
		(define F (unit "R3.4a/a64fwdPath"))
		(import-unit F R3.4a/a64fwdBank:F)
		# A reached configuration with the initial trace still unconsumed
		(def F a64f_seen ((I class) (p r tr set) (P S M class) (dummy m n q s w set)) wff
			#"E. n E. w E. q E. s E. m (a64_reach I p r tr n w /\ a64_cfg q s m tr w /\ q = P /\ s = S /\ m = M)")
		(define (af-intro vs pf)
			(if (mm1-null? vs) pf (list 'Lsyl (list '!! 'iex (car vs)) (af-intro (cdr vs) pf))))
		(define (af-elim vs pf) (if (mm1-null? vs) pf (list '!! 'eex (car vs) (af-elim (cdr vs) pf))))
		(define (af-use vs hs pf)
			(if (mm1-null? vs) pf
				(list '!! 'opsUse (car vs) (list 'La1i (car hs)) (af-use (cdr vs) (cdr hs) pf))))
		(define (af-and ps)
			(if (mm1-null? (cdr ps)) (car ps) (foldl (cdr ps) (car ps) (lambda (a b) (list 'iand a b)))))
		(define (af-p n j) (bkM-pj j n))
		(theorem F a64f_edge ((bound p r m t q s m2 set) (u w set))
			#"a64_cfg p r m t u -> a64_cfg q s m2 t w -> a64_ins m p r q s m2 -> iterEdge u w a64_step"
			(fresh
				(bkM-exp 3
					(list 'mpbird '(La1i bkM_stepAt)
						(af-intro '(p r m t q s m2)
							'(!! put t2
								(exp (iand (iand (Lsyl anll anr) (mpbird (Lsyl bkM_cfgT anl) (Lsyl anlr anr))) (orld (iand (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)))))))))))
		(theorem F a64f_snoc ((I class) (p r tr n w n2 w2 set))
			#"a64_reach I p r tr n w -> zSucc n n2 -> iterEdge w w2 a64_step -> a64_reach I p r tr n2 w2"
			(fresh
				'(!! eex m @ !! eex c @ exp @ exp @ Lsyl (!! iex m) @ Lsyl (!! iex c) @ iand (Lsyl anl anll)
					(Lmpd anr (Lmpd anlr (Lsyl xi_foldSuccR (Lsyl anr anll)))))))
		(theorem F a64f_seenI ((I P S M class) (p r tr set) (bound n w q s m set))
			#"a64_reach I p r tr n w -> a64_cfg q s m tr w -> q = P -> s = S -> m = M -> a64f_seen I p r tr P S M"
			(fresh (bkM-exp 5 (af-intro '(n w q s m) 'Lid))))
		(theorem F a64f_reach0 ((I class) (p r tr set) (bound c e m set))
			#"m = I -> a64_cfg p r m tr c -> zEmpty e -> a64_reach I p r tr e c"
			(fresh
				(bkM-exp 3
					(af-intro '(m)
						'(!! put c2
							(exp
								(iand (iand (Lsyl anll anr) (mpbird (Lsyl bkM_cfgC anl) (Lsyl anlr anr))) (mpbird (Lsyl foldZeroEq (Lsyl anr anr)) (Lsyl eqcom anl)))))))))
		(theorem F a64f_cfgPS ((G wff) (p q r s m t w set) (pp #"G -> p =s q") (rr #"G -> r =s s"))
			#"G -> (a64_cfg p r m t w <-> a64_cfg q s m t w)"
			(fresh '(exeqd @ exeqd @ aneq2d @ aneqd (Lsyl opCongA rr) (Lsyl opCongA pp))))
		(theorem F a64f_startI ((I P S class) (p r tr set) (bound m c e set))
			#"m = I -> a64_cfg p r m tr c -> zEmpty e -> p = P -> r = S -> a64f_seen I p r tr P S I"
			(mm1-proof
				(let* ((g (lambda (j) (list 'anwr (list 'anwr (af-p 5 j))))))
					(fresh
						(bkM-exp 5
							(af-intro '(e c)
								(list '!! 'put 'q (list 'exp (list '!! 'put 's (list 'exp (af-intro '(m) (af-and (list (list 'Lmpd (g 3) (list 'sylc 'a64f_reach0 (g 1) (g 2))) (list 'mpbird '(a64f_cfgPS (Lsyl anl anr) anl) (g 2)) (list 'mEqTrd '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) (g 4)) (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) (g 5)) (g 1))))))))))))))
		(theorem F pub a64f_start ((I P S class) (p r tr set) (si #"ir_isSet I") (ep #"p = P") (er #"r = S"))
			#"a64f_seen I p r tr P S I"
			(fresh
				'(ax_mp tru @ !! opsUse m (La1i si) @ !! opsUse c (La1i bk_cfgExists) @ !! opsUse e
					(La1i emptySet) @ Lmpd (La1i er) @ Lmpd (La1i ep) @ Lmpd anr @ sylc a64f_startI
					(Lsyl anlr anl) anlr)))))
