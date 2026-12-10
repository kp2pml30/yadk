# Transpiled from R2.5.1/source/fixtureRules.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source fixtureRules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source trace) F) R2.5.1/source/trace:)
		(prefix (only (hello R2.5.1 source fixtureTraces) F) R2.5.1/source/fixtureTraces:)
		(prefix (only (hello R1.2.1 literals one) F) R1.2.1/literals/one:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/fixtureRules.mm1"))
		(import-unit F R2.5.1/source/trace:F)
		(import-unit F R2.5.1/source/fixtureTraces:F)
		(import-unit F R1.2.1/literals/one:F)
		(theorem F fix_push
			((bound o t set) (G wff) (K (wff o t)) (Q (wff o)) (k #"G -> E. o E. t K") (p #"G -> K -> Q"))
			#"G -> E. o Q"
			'(Lmpd k @ !! eximd o @ !! opsElim t p))
		(theorem F fix_cont
			((bound x t set) (s h a n tr set) (B R D class) (K (wff x t)) (P wff) (k #"K -> P"))
			#"src_write s h a n tr B R D x t K -> P"
			(fresh '(!! src_writeElim e x t @ Lsyl k anr)))
		(theorem F fix_cons
			((bound e x t set) (s h a n tr set) (B R D class) (K (wff x t)) (P (wff t)) (k #"K -> P"))
			#"src_write s h a n tr B R D x t K -> E. e E. t (sys_writeEvent c1 B R D e /\ zOp e t tr /\ P)"
			'(!! eximi e @ !! eex x @ !! eximi t @ iand (iand (Lsyl anr an3l) anlr) (Lsyl k anr)))
		(theorem F fix_bit ((b set) (L class) (n #"pNat L") (bound #"paLT L word_mod1"))
			#"b = L -> wNum word_V c1 L b"
			'(sylibr word_Num1 @ iand (lit_belowRep (La1i n) (La1i bound) Lid) Lid))
		(theorem F fix_goodExit ((o b set))
			#"(wNum word_V c1 c1 b \/ wNum word_V c1 cz b) -> yExit word_V o b -> yX o b"
			(fresh
				'(exp @ Lmpd (Lsyl exit_onlyBit anr) @ eord
					(exp @ sylc absurd (Lsyl anl (sylc (! wpExit word_V #"mz" #"mz" #"mz" o b) anll anlr)) anr)
					(La1i anr))))))
