# Transpiled from R0.2b/library/noconfusion.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library noconfusion)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library finite) F) R0.2b/library/finite:)
		(prefix (only (base R0.2b library unique) F) R0.2b/library/unique:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/noconfusion.mm1"))
		(import-unit F R0.2b/library/finite:F)
		(import-unit F R0.2b/library/unique:F)
		(def F local minIn ((m u set) (dummy y set)) wff #"m es. u /\ A. y (y es. m -> ~y es. u)")
		(theorem F minAvoid ((m u t set)) #"minIn m u -> t es. u -> ~t es. m"
			(fresh '(Lsyl Lcon2 @ Lsyl (!! get y @ bi1d @ imeqd elemEq (noteqd elemEq)) anr)))
		(theorem F regMin ((a b u set) (bound m set)) #"upair a b u -> E. m minIn m u"
			(fresh '(Lsyl (!! ax_reg m y) @ Lsyl (!! put m memberFlip) upLeft)))
		(theorem F cutEq ((m a t set)) #"(t es. a /\ ~t es. m) -> ~m =s a"
			'(mtd anr @ Lcom12 @ syl5 anl @ Lsyl ax_9 eqcom))
		(def F local bad ((a b m u set)) wff #"upair a b u /\ minIn m u /\ a es. b /\ b es. a")
		(theorem F badL ((a b m u set)) #"bad a b m u -> ~m =s a"
			'(Lsyl cutEq @ iand anr @ sylc minAvoid anllr (Lsyl upRight an3l)))
		(theorem F badR ((a b m u set)) #"bad a b m u -> ~m =s b"
			'(Lsyl cutEq @ iand anlr @ sylc minAvoid anllr (Lsyl upLeft an3l)))
		(theorem F badFalse ((a b m u set)) #"bad a b m u -> ~T."
			(fresh
				'(Lmpd (mpbid (Lsyl upAt an3l) (Lsyl anl anllr)) @ eord (Lsyl absurd badL) (Lsyl absurd badR))))
		(theorem F cycleMin ((a b m u set)) #"upair a b u -> minIn m u -> a es. b -> ~b es. a"
			'(exp @ exp @ mti (notnot1 tru) @ exp badFalse))
		(theorem F cyclePair ((a b u set)) #"upair a b u -> a es. b -> ~b es. a"
			(fresh '(Lmpd (!! regMin m) @ Lcom12 @ !! eex m @ Lcom12 cycleMin)))
		(theorem F pub noTwoCycle ((a b set)) #"a es. b -> ~b es. a"
			(fresh '(!! eex u cyclePair (! pairExists a b u))))
		(theorem F pub succMember ((a s i set)) #"zSucc a s -> (i es. s <-> i es. a \/ i =s a)"
			'(!! get x @ bi1d @ bieqd elemEq (bitrd (oreq1d elemEq) (oreq2d eqeq1))))
		(theorem F succHas ((a s set)) #"zSucc a s -> a es. s"
			'(mpbiri (orr eqid) succMember))
		(theorem F pub succNonzero ((a s set)) #"zSucc a s -> ~zEmpty s"
			'(Lsyl (Lcon2 emptyNo) succHas))
		(theorem F succInOrder ((a b s set)) #"(zSucc a s /\ zSucc b s) -> (a es. b \/ a =s b)"
			'(mpbid (Lsyl succMember anr) (Lsyl succHas anl)))
		(theorem F orderAnti ((a b set)) #"a es. b -> (b es. a \/ b =s a) -> a =s b"
			'(eord (Lsyl absurd noTwoCycle) (La1i eqcom)))
		(theorem F pub succInjective ((a b s set)) #"zSucc a s -> zSucc b s -> a =s b"
			'(exp @ Lmpd succInOrder @ eord (Lsyl (Lcom12 orderAnti) (Lsyl succInOrder ancom)) idd))))
