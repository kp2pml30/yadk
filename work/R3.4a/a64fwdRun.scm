# Transpiled once from R3.4a/a64fwdRun.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a a64fwdRun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a a64fwdPath) F) R3.4a/a64fwdPath:)
		(prefix (only (R3.4a a64fwdCong) F) R3.4a/a64fwdCong:)
		(only (R3.4a a64fwdPath) af-and af-elim af-intro af-p af-use))
	(export F af-left)
	(begin
		(define F (unit "R3.4a/a64fwdRun"))
		(import-unit F R3.4a/a64fwdPath:F)
		(import-unit F R3.4a/a64fwdCong:F)
		(define (af-left k pf) (if (= k 0) pf (list 'anwl (af-left (- k 1) pf))))
		(theorem F pub a64f_advance
			((I P R M N S W class) (p r set) (bound tr set) (ns #"ir_isSet N") (ss #"ir_isSet S")
				(ws #"ir_isSet W") (ins #"a64_ins M P R N S W"))
			#"a64f_seen I p r tr P R M -> a64f_seen I p r tr N S W"
			(mm1-proof
				(let*
					((g (lambda (j) (af-left 5 (af-p 5 j)))) (en (af-left 4 'anr)) (es (af-left 3 'anr))
						(ew (af-left 2 'anr)) (cfg (af-left 1 'anr)))
					(let
						((eq
								(list 'bitrd (list 'bkM_insD (g 5) (g 3) (g 4)) (list 'bitrd (list 'Lsyl 'a64f_insN en) (list 'bitrd (list 'Lsyl 'a64f_insS es) (list 'Lsyl 'a64f_insW ew))))))
						(let
							((edge (list 'Lmpd (list 'mpbird eq '(La1i ins)) (list 'sylc 'a64f_edge (g 2) cfg))))
							(let
								((result (af-and (list (list 'Lmpd edge (list 'sylc 'a64f_snoc (g 1) 'anr)) cfg en es ew))))
								(fresh (af-elim '(n w a b c) (af-use '(an bs cw) '(ns ss ws) (list '!! 'opsUse 'w2 '(La1i bk_cfgExists) (list '!! 'opsUseSucc 'n2 (af-intro '(n2 w2 an bs cw) result))))))))))))
		(theorem F a64f_exitD
			((G wff) (M M2 P Q R S B C class) (hm #"G -> M = M2") (hp #"G -> P = Q") (hr #"G -> R = S")
				(hb #"G -> B = C"))
			#"G -> (x_exitStep M P R B <-> x_exitStep M2 Q S C)"
			'(aneqd
				(aneqd
					(aneqd (aneqd (bkM_fetchD hm hp) (bkM_fetchAtD hm hp))
						(aneqd (Teqeq1d (bkM_byteD hm hp)) (Lsyl Teqeq2 (bkM_codeD hm hp))))
					(Lsyl Teqeq1 (bkM_regD hr)))
				(aneqd (Teqeqd (bkM_regD hr) hb) (oreqd (Lsyl Teqeq1 hb) (Lsyl Teqeq1 hb)))))
		(theorem F pub a64f_startG ((I P S class) (p r tr set) (si #"ir_isSet I"))
			#"(p = P /\ r = S) -> a64f_seen I p r tr P S I"
			(fresh
				'(!! opsUse m (La1i si) @ !! opsUse c (La1i bk_cfgExists) @ !! opsUse e (La1i emptySet) @ Lmpd
					(anwl (anwl (anwl anr))) @ Lmpd (anwl (anwl (anwl anl))) @ Lmpd anr @ sylc a64f_startI
					(Lsyl anlr anl) anlr)))
		(theorem F pub a64f_endG ((I P R M B class) (p r bit set) (bound tr set) (ex #"x_exitStep M P R B"))
			#"a64f_seen I p r tr P R M -> (zEmpty tr /\ bit = B) -> a64_run I p r tr bit"
			(fresh
				(af-elim '(n w q s m)
					(list 'exp
						(af-intro '(n w q s m)
							(list '!! 'put 't
								(list 'exp (list 'iand (list 'iand (list 'anwr (list 'anwl (af-p 5 1))) (list 'iand (list 'mpbird '(Lsyl bkM_cfgT anl) (list 'anwr (list 'anwl (af-p 5 2)))) '(mpbird (Lsyl emptyCong anl) (Lsyl anrl anr)))) (list 'anwr (list 'mpbird (list 'a64f_exitD (list 'anwl (af-p 5 5)) (list 'anwl (af-p 5 3)) (list 'anwl (af-p 5 4)) 'anrr) '(La1i ex)))))))))))
		(theorem F pub a64f_finish
			((I P R M B class) (p r bit set) (bound tr set) (start #"a64f_seen I p r tr P R M")
				(z #"zEmpty tr") (eb #"bit = B") (ex #"x_exitStep M P R B"))
			#"a64_run I p r tr bit"
			(fresh
				(list 'ax_mp 'start
					(af-elim '(n w q s m)
						(af-intro '(n w q s m)
							(list '!! 'put 't
								(list 'exp (list 'iand (list 'iand (list 'anwr (af-p 5 1)) (list 'iand (list 'mpbird '(Lsyl bkM_cfgT anl) (list 'anwr (af-p 5 2))) '(mpbird (Lsyl emptyCong anl) (La1i z)))) (list 'anwr (list 'mpbird (list 'a64f_exitD (af-p 5 5) (af-p 5 3) (af-p 5 4) '(La1i eb)) '(La1i ex)))))))))))))
