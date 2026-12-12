# Transpiled once from R3.2.3/x/exit.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x exit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 bk main) F) R3.2.3/bk/main:)
		(prefix (only (R3.2.3 x xiLib) F) R3.2.3/x/xiLib:))
	(export F)
	(begin
		(define F (unit "R3.2.3/x/exit"))
		(import-unit F R3.2.3/bk/main:F)
		(import-unit F R3.2.3/x/xiLib:F)
		(def F local xe_bitExit ((X class) (o set) (dummy r set)) wff #"E. r (wNum word_V c1 X r /\ yX o r)")
		(theorem F xe_safeU ((Pc D class) (c set) (bound d o set))
			#"ySafeAt Pc D c -> yReach Pc c d -> yRun Pc d o -> ~ yU o"
			'(exp @ exp @ mtd (Lmpd (Lsyl anr anl) (Lsyl (!! eal d) (Lsyl anl anl)))
				(exp @ orld @ orrd @ Lsyl (!! iex o) @ iand (Lsyl anr anl) anr)))
		(theorem F xe_exI ((X class) (o bit set)) #"wNum word_V c1 X bit /\ yX o bit -> xe_bitExit X o"
			(fresh
				'(Lmpd (La1i (! xi_cp bit r)) @ !! eximd r @ exp @ mpbird
					(aneqd (Lsyl bkM_wNumR anr) (Lsyl bkM_yX anr)) anl)))
		(theorem F xe_exit ((o bit set))
			#"~ yU o -> yExit word_V o bit -> (bit = mz /\ xe_bitExit cz o) \/ (bit = u1 /\ xe_bitExit c1 o)"
			'(Lcom12 @ Lsyl
				(eori (Lcom12 absurd) @ a1d @ imp @ eori
					(exp @ orrd @ iand
						(mEqTrd (Lsyl anr (Lsyl (bi1i word_Num1) anl)) (La1i (Teqcom bkM_u1c1))) xe_exI)
					(exp @ orld @ iand
						(mEqTrd (Lsyl anr (Lsyl (bi1i word_Num1) anl)) (La1i (Teqcom bkM_mzcz))) xe_exI))
				exit_onlyBit))))
