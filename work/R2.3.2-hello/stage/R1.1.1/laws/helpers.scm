# Transpiled once from R2.3.2-hello/stage/R1.1.1/laws/helpers.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 laws helpers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 elementary) F) R2.3.2-hello/stage/R1.1.1/elementary:)
		(prefix (only (R2.3.2 yair sum) F) R2.3.2/yair/sum:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/laws/helpers"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/elementary:F)
		(import-unit F R2.3.2/yair/sum:F)
		(theorem F word_m64Positive () #"paLT mz word_mod64"
			'(ordTrans pZeroNat (ordLtSuccSelf pZeroNat) word_bound1w64))
		(theorem F word_numLaw
			((bound x set) (V N L M class) (n #"pNat L") (b #"paLT L M")
				(hn #"wNum V N L x <-> word_below M x /\ x = L") (hw #"wW V N x <-> word_below M x"))
			#"wLawNum V N L"
			(fresh
				'(iani
					(!! eximi x (sylibr hn @ iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i b))) anr) n)
					(!! ax_gen x @ sylibr hw @ sylbi hn anl))))
		(theorem F word_widenBound ((a set)) #"word_below word_mod8 a -> word_below word_mod64 a"
			'(iand anl (Lmpd (La1i word_bound256w64) @ sylc ordTrans (word_belowNat Lid) anr)))
		(theorem F word_nonzeroD ((G wff) (n z set) (ne #"G -> ~ n =s z") (ze #"G -> z = mz"))
			#"G -> ~ n = mz"
			'(mtd ne @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd anr (opsSym (anwl ze))))))
