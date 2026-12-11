# Transpiled once from R2.3.2-hello/stage/R1.1.1/encoding/encoding.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 encoding encoding)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 tags) F) R2.3.2-hello/stage/R1.1.1/tags:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/encoding/encoding"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/tags:F)
		(theorem F word_eqEval
			((bound x set) (a set) (A class) (P (wff x)) (Q wff) (h #"x =s a -> (P <-> Q)"))
			#"a = A -> (E. x (x = A /\ P) <-> Q)"
			'(ibid (Lcom12 @ !! eex x @ exp @ mpbid (Lsyl h @ Lsyl (bi1i mSetEq) @ sylc Teqtr4 anll anr) anlr)
				(exp @ !! put x @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) anrl) (mpbird (Lsyl h anl) anrr))))
		(theorem F word_exAn ((bound x set) (P wff) (Q (wff x))) #"E. x (P /\ Q) <-> P /\ E. x Q"
			'(ibii (iand (eex anl) (eximi anr)) (imp @ eximd ian)))
		(def F word_hit ((A B class) (p set) (dummy a b set)) wff #"E. a E. b (a = A /\ b = B /\ zOp a b p)")
		(theorem F word_keyMem ((A B class) (p set)) #"p ec. wKey A B <-> word_hit A B p"
			(fresh '(clabE @ !! exeqd a @ !! exeqd b @ aneq2d opCongP)))
		(theorem F word_hitAt ((A B class) (a b p set)) #"(a = A /\ b = B) -> (word_hit A B p <-> zOp a b p)"
			(fresh
				'(bitrd
					(!! exeqd x @ bitrd (!! exeqd y @ La1i anass) @ bitrd (La1i word_exAn) @ aneq2d @ Lsyl
						(!! word_eqEval y opCongB) anr) (Lsyl (!! word_eqEval x opCongA) anl))))
		(theorem F word_opBoth ((a b c d p set)) #"(a =s c /\ b =s d) -> (zOp a b p <-> zOp c d p)"
			'(bitrd (Lsyl opCongA anl) (Lsyl opCongB anr)))
		(theorem F word_pairSplit
			((bound x y set) (a b p set) (P (wff x y)) (Q wff) (h #"(x =s a /\ y =s b) -> (P <-> Q)"))
			#"zOp a b p -> (E. x E. y (zOp x y p /\ P) <-> Q)"
			'(ibid (Lcom12 @ !! eex x @ !! eex y @ exp @ mpbid (Lsyl h @ sylc opInject anll anr) anlr)
				(exp @ !! put x @ exp @ !! put y @ exp @ iand
					(mpbird (Lsyl word_opBoth (iand anrl anl)) (Lsyl anl anrr))
					(mpbird (Lsyl h (iand anrl anl)) (Lsyl anr anrr)))))
		(theorem F word_single ((q k i set)) #"upair q q k -> (i es. k <-> i =s q)"
			'(bitrd upAt (La1i oridm)))
		(theorem F word_opIs ((a b q i set)) #"zOp a b q -> (i =s q <-> zOp a b i)"
			'(ibid (exp @ mpbird (Lsyl opCongP anr) anl) (Lcom12 opUnique)))
		(theorem F word_keyWitness ((A B class) (a b q k set))
			#"(a = A /\ b = B) -> (zOp a b q /\ upair q q k) -> k = wKey A B"
			(fresh
				'(exp @ !! iald i @ bitrd (La1i mMember) @ bitrd (Lsyl word_single anrr) @ bitr4d
					(Lsyl word_opIs anrl) (bitrd (La1i word_keyMem) (Lsyl word_hitAt anl)))))
		(def F word_tagged ((T C class) (k t set) (dummy i j q set)) wff
			#"E. q (q es. k /\ E. i E. j (zOp i j q /\ (i = T /\ yRun C j t)))")
		(def F word_arm ((T C class) (p set) (dummy k t set)) wff
			#"E. k E. t (zOp k t p /\ word_tagged T C k t)")
		(theorem F word_tagCong ((T C class) (k k2 t t2 set))
			#"(k =s k2 /\ t =s t2) -> (word_tagged T C k t <-> word_tagged T C k2 t2)"
			(fresh
				'(!! exeqd q @ aneqd (Lsyl elemEq2 anl) @ !! exeqd i @ !! exeqd j @ aneq2d @ aneq2d @ Lsyl
					runCongO anr)))
		(theorem F word_armAt ((T C class) (k t p set))
			#"zOp k t p -> (word_arm T C p <-> word_tagged T C k t)"
			(fresh '(!! word_pairSplit x y word_tagCong)))
		(theorem F word_keyBit ((A N class) (a n k i set))
			#"(a = A /\ n = N /\ k = wKey A N) -> (i es. k <-> zOp a n i)"
			'(bitrd (La1i (bicom mMember)) @ bitrd (Lsyl (!! get j @ bi1d @ bieqd clCong clCong) anr) @ bitrd
				(La1i word_keyMem) (Lsyl word_hitAt anl)))
		(theorem F word_eqEvalSet ((bound x set) (a set) (P (wff x)) (Q wff) (h #"x =s a -> (P <-> Q)"))
			#"E. x (x =s a /\ P) <-> Q"
			'(ibii (eex @ mpbid (Lsyl h anl) anr) (put @ exp @ iand anl (mpbird (Lsyl h anl) anr))))
		(theorem F word_tagAtQ ((bound i j set) (T C class) (a n q t set))
			#"zOp a n q -> (E. i E. j (zOp i j q /\ (i = T /\ yRun C j t)) <-> (a = T /\ yRun C n t))"
			(fresh '(!! word_pairSplit i j @ aneqd (Lsyl Teqeq1 @ Lsyl (bi2i mSetEq) anl) (Lsyl runCongC anr))))
		(theorem F word_tagAt ((T C A N class) (a n k t set))
			#"(a = A /\ n = N /\ k = wKey A N) -> (word_tagged T C k t <-> (a = T /\ yRun C n t))"
			(fresh
				'(mpi (!! orderedPairExists p) @ Lcom12 @ !! eex p @ exp @ bitrd
					(!! exeqd q @ aneq1d @ bitrd (Lsyl word_keyBit anr) (bicomd @ Lsyl word_opIs anl)) @ bitrd
					(La1i (!! word_eqEvalSet q @ !! exeqd i @ !! exeqd j @ aneq1d opCongP))
					(Lsyl word_tagAtQ anl))))
		(theorem F word_guardD
			((bound x set) (G Q wff) (P R (wff x)) (hx #"G -> E. x P") (h #"G /\ P -> (R <-> Q)"))
			#"G -> (E. x (P /\ R) <-> Q)"
			'(ibid (Lcom12 @ eex @ exp @ mpbid (Lsyl h (iand anr anll)) anlr)
				(exp @ Lmpd (Lsyl hx anl) @ eximd @ exp @ iand anr (mpbird (Lsyl h (iand anll anr)) anlr))))
		(theorem F word_guard ((bound x set) (Q wff) (P R (wff x)) (hx #"E. x P") (h #"P -> (R <-> Q)"))
			#"E. x (P /\ R) <-> Q"
			'(ax_mp tru @ word_guardD (La1i hx) (Lsyl h anr)))
		(def F word_graph ((bound i j set) (P (wff i j)) (dummy p set)) class
			#"{p | E. i E. j (zOp i j p /\ P)}")
		(theorem F word_graphMem ((bound i j set) (P (wff i j)) (p set))
			#"p ec. word_graph i j P <-> E. i E. j (zOp i j p /\ P)"
			(fresh '(clabE @ !! exeqd i @ !! exeqd j @ aneq1d opCongP)))
		(theorem F word_runEval
			((bound i j set) (a b set) (P (wff i j)) (Q wff) (h #"(i =s a /\ j =s b) -> (P <-> Q)"))
			#"yRun (word_graph i j P) a b <-> Q"
			(fresh
				'(!! word_guard p (!! orderedPairExists p)
					(bitrd (La1i word_graphMem) (!! word_pairSplit i j h)))))
		(theorem F word_keySetAt ((bound k set) (A B class) (a b set))
			#"(a = A /\ b = B) -> E. k k = wKey A B"
			(fresh
				'(mpi (!! orderedPairExists q) @ Lcom12 @ !! eex q @ exp @ mpi (!! pairExists k) @ !! eximd k
					@ exp @ sylc word_keyWitness anlr (iand anll anr))))
		(theorem F word_keySet
			((bound k set) (A B class) (bound a b set) (ha #"E. a a = A") (hb #"E. b b = B"))
			#"E. k k = wKey A B"
			'(!! eex a (Lcom12 @ !! eex b @ Lcom12 @ exp word_keySetAt) ha hb))
		(theorem F word_RAt
			((bound k p set) (A N V class) (a n t set) (Q wff)
				(h #"(a = A /\ n = N /\ k = wKey A N /\ zOp k t p) -> (p ec. V <-> Q)"))
			#"(a = A /\ n = N) -> (wR V (wKey A N) t <-> Q)"
			'(!! word_guardD k (!! word_keySetAt k) (!! word_guardD p (La1i (!! orderedPairExists p)) h)))
		(theorem F word_neTag ((A B class) (i set) (h #"~ A = B")) #"i = A -> ~ i = B"
			'(mti h Teqtr3))
		(theorem F word_armDec ((A N C T class) (a n k t p set))
			#"(a = A /\ n = N /\ k = wKey A N /\ zOp k t p) -> (word_arm T C p <-> (A = T /\ yRun C n t))"
			'(bitrd (Lsyl word_armAt anr) @ bitrd (Lsyl word_tagAt anl) @ aneq1d @ Lsyl Teqeq1 (Lsyl anll anl)))
		(theorem F word_armHit ((A N C class) (a n k t p set))
			#"(a = A /\ n = N /\ k = wKey A N /\ zOp k t p) -> (word_arm A C p <-> yRun C n t)"
			'(bitrd word_armDec (La1i @ ibii anr (iand (La1i eqcid) Lid))))
		(theorem F word_armMiss ((A N C T class) (a n k t p set) (Q wff) (h #"~ A = T"))
			#"(a = A /\ n = N /\ k = wKey A N /\ zOp k t p) -> word_arm T C p -> Q"
			'(syl6 (Lsyl (absurd h) anl) (bi1d word_armDec)))
		(theorem F word_armCong ((A C class) (p p2 set)) #"p =s p2 -> (word_arm A C p <-> word_arm A C p2)"
			(fresh '(!! exeqd k @ !! exeqd t @ aneq1d opCongP)))))
