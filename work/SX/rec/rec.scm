# Generic recursion for exported SX functions: the graph of a step, its equation
(define-library (SX rec rec)
	(import (owl toplevel)
		(core file)
		(prefix (only (R2.2-zf.1b core pair) F) R2.2-zf.1b/core/pair:))
	(export F)
	(begin
		(define F (unit "SX/rec/rec"))
		(import-unit F R2.2-zf.1b/core/pair:F)
		# The value of relation `R` at `A`: the union of every `y` with `(A, y)` in `R`
		(def F rec_app ((R A class) (dummy a y w set)) class #"{w | E. a E. y ((a = A /\ iterEdge a y R) /\ w es. y)}")
		(theorem F rec_appAt ((R A class) (w set) (bound u v set))
			#"w ec. rec_app R A <-> E. u E. v ((u = A /\ iterEdge u v R) /\ w es. v)"
			'(!! mBeta x @ !! exeqd u @ !! exeqd v @ aneq2d elemEq))
		(theorem F rec_appEqR ((R S A class)) #"R = S -> rec_app R A = rec_app S A"
			'(!! mAbsCond w @ !! exeqd u @ !! exeqd y @ aneq1d @ aneq2d seq_edgeCong))
		(theorem F rec_appEqA ((R A B class)) #"A = B -> rec_app R A = rec_app R B"
			'(!! mAbsCond w @ !! exeqd u @ !! exeqd y @ aneq1d @ aneq1d Teqeq2))
		(theorem F rec_appCong ((R S class) (a set) (bound y v u w set))
			#"A. y (iterEdge a y R <-> iterEdge a y S) -> rec_app R a = rec_app S a"
			(proof
				(at #"A. y (iterEdge a y R <-> iterEdge a y S) -> (iterEdge a v R <-> iterEdge a v S)"
					(! get y v _ _ (bi1d (bieqd edgeR edgeR))))
				(ue #"A. y (iterEdge a y R <-> iterEdge a y S) /\ u = a -> u =s a" (Lsyl (bi1i mSetEq) anr))
				(step #"A. y (iterEdge a y R <-> iterEdge a y S) /\ u = a -> (iterEdge u v R <-> iterEdge u v S)"
					(bitr4d (bitrd (Lsyl edgeL ue) (Lsyl at anl)) (Lsyl edgeL ue)))
				(!! mAbsCond w @ !! exeqd u @ !! exeqd v @ aneq1d @ aneq2da step)))
		# A value that is the only one is the value
		(theorem F rec_appVal ((R class) (a y set) (bound v u t w set))
			#"iterEdge a y R -> A. v (iterEdge a v R -> v =s y) -> rec_app R a = y"
			(proof
				(at #"A. v (iterEdge a v R -> v =s y) -> iterEdge a t R -> t =s y"
					(! get v t _ _ (bi1d (imeqd edgeR eqeq1))))
				(one #"(iterEdge a y R /\ A. v (iterEdge a v R -> v =s y)) /\ ((u = a /\ iterEdge u t R) /\ w es. t) -> w es. y"
					(mpbid (Lsyl elemEq2 (Lmpd (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) (Lsyl anll anr))) (Lsyl anlr anr))
						(Lsyl at anlr))) (Lsyl anr anr)))
				(back #"iterEdge a y R /\ w es. y -> E. u E. t ((u = a /\ iterEdge u t R) /\ w es. t)"
					(! put u a _ _ (exp (! put t y _ _ (exp (iand
						(iand (Lsyl (bi2i mSetEq) anrl) (mpbird (bitrd (Lsyl edgeR anl) (Lsyl edgeL anrl)) (Lsyl anl (Lsyl anr anr))))
						(mpbird (Lsyl elemEq2 anl) (Lsyl anr (Lsyl anr anr)))))))))
				(both #"iterEdge a y R /\ A. v (iterEdge a v R -> v =s y) -> (w ec. rec_app R a <-> w ec. y)"
					(syl5bb rec_appAt (syl6bbr mMember (ibid (!! opsElim u (!! opsElim t (exp one))) (exp (Lsyl back (iand anll anr)))))))
				(exp (!! iald w both))))

		# --Induction on a measure in the naturals
		(theorem F rec_hba ((bound x set) (a (wff x))) #"A. x a -> A. x A. x a"
			(proof
				(s1 #"A. x a -> ~ A. x ~ A. x a" (Lcon2 (!! eal x)))
				(s2 #"~ A. x ~ A. x a -> A. x a" (Lcon1 ax_10))
				(s3 #"~ A. x ~ A. x a -> A. x ~ A. x ~ A. x a" ax_10)
				(Lsyl (!! alimi x s2) (Lsyl s3 s1))))
		(theorem F rec_alimd ((bound x set) (G wff) (a b (wff x)) (h #"G -> A. x a -> b")) #"G -> A. x a -> A. x b"
			'(syl5 rec_hba (Lsyl alim (!! iald x h))))
		(theorem F rec_ecEq ((a b set) (A class)) #"a =s b -> (a ec. A <-> b ec. A)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F rec_ltNat ((A B class)) #"pNat A -> paLT A B -> pNat B"
			'(!! opsElim d @ exp @ mpbid (Lsyl bNatCong (Lsyl anr anr))
				(sylc pAddNat (Lsyl pSuccNat anl) (Lsyl bNatCv (Lsyl anl anr)))))
		(theorem F rec_ltS ((A B class)) #"pNat A -> pNat B -> paLT A (ms B) -> paLT A B \/ A = B"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
				(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr) (exp @ orld @ ordSuccDown an3l anllr anr)))
		(theorem F rec_indQ ((bound x z n m set) (A P class) (M (class x)) (Mz (class z)) (L (wff z x))
				(hW #"L -> pNat Mz /\ paLT Mz M") (hM #"x =s z -> M = Mz") (h #"A. z (L -> z ec. P) -> x ec. P"))
			#"pNat A -> A. x (pNat M -> paLT M A -> x ec. P)"
			(proof
				(qz #"A. x (pNat M -> paLT M m -> x ec. P) -> pNat Mz -> paLT Mz m -> z ec. P"
					(! get x z _ _ (bi1d (imeqd (Lsyl bNatCong hM) (imeqd (Lsyl word_ltCongL hM) rec_ecEq)))))
				(sub #"(A. x (pNat M -> paLT M m -> x ec. P) /\ M = m) /\ L -> z ec. P"
					(Lmpd (mpbid (Lsyl ordLtCongR (Lsyl anr anl)) (Lsyl anr (Lsyl hW anr)))
						(Lmpd (Lsyl anl (Lsyl hW anr)) (Lsyl qz (Lsyl anl anl)))))
				(eqc #"A. x (pNat M -> paLT M m -> x ec. P) /\ M = m -> x ec. P" (Lsyl h (!! iald z (exp sub))))
				(k #"((pNat m /\ A. x (pNat M -> paLT M m -> x ec. P)) /\ pNat M) /\ paLT M (ms m) -> x ec. P"
					(Lmpd (Lmpd anr (sylc rec_ltS anlr (Lsyl anll anl))) (eord
						(exp (Lmpd anr (Lmpd (Lsyl anlr anl) (Lsyl (!! eal x) (Lsyl anlr (Lsyl anl anl))))))
						(exp (Lsyl eqc (iand (Lsyl anlr (Lsyl anl anl)) anr))))))
				(s #"pNat m -> A. x (pNat M -> paLT M m -> x ec. P) -> A. x (pNat M -> paLT M (ms m) -> x ec. P)"
					(!! rec_alimd x (exp (exp (exp k)))))
				(b #"A. x (pNat M -> paLT M mz -> x ec. P)" (!! ax_gen x (Lsyl absurd ordZeroLeast)))
				(!! interpInd n m (!! aleqd x @ imeq2d @ imeq1d ordLtCongR) (!! aleqd x @ imeq2d @ imeq1d ordLtCongR)
					(!! aleqd x @ imeq2d @ imeq1d ordLtCongR) (!! aleqd x @ imeq2d @ imeq1d ordLtCongR) b s)))
		# Induction on `L` from a natural measure `M` that `L` decreases
		(theorem F pub rec_ind ((bound x z set) (P class) (M (class x)) (Mz (class z)) (L (wff z x))
				(hW #"L -> pNat Mz /\ paLT Mz M") (hM #"x =s z -> M = Mz") (h #"A. z (L -> z ec. P) -> x ec. P"))
			#"x ec. P"
			(proof
				(chi #"pNat w -> pNat M -> paLT M w -> x ec. P" (Lsyl (!! eal x) (!! rec_indQ x z n m hW hM h)))
				(yes #"pNat M -> x ec. P"
					(!! opsUseNat w pSuccNat (Lmpd (mpbird (Lsyl ordLtCongR (Lsyl anrr Lid)) (Lsyl ordLtSuccSelf anl))
						(Lmpd anl (Lsyl chi (Lsyl bNatCv anrl))))))
				(none #"~ pNat M /\ L -> z ec. P"
					(sylc absurd anl (sylc rec_ltNat (Lsyl anl (Lsyl hW anr)) (Lsyl anr (Lsyl hW anr)))))
				(cases yes (Lsyl h (!! iald z (exp none))))))))
