# Transpiled once from M-hello.1/stage/R3.3.1/hello/lemmas.mm1 at f3f4c4f670f9; this is the source
(define-library (M-hello.1 stage R3.3.1 hello lemmas)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R3.3.1 writer writer) F) R3.2.1/stage/R3.3.1/writer/writer:)
		(prefix (only (R3.2.1 stage R2.1.1 fixture helpers) F) R3.2.1/stage/R2.1.1/fixture/helpers:))
	(export F)
	(begin
		(define F (unit "M-hello.1/stage/R3.3.1/hello/lemmas"))
		(import-unit F R3.2.1/stage/R3.3.1/writer/writer:F)
		(import-unit F R3.2.1/stage/R2.1.1/fixture/helpers:F)
		(theorem F wrHello_atEq ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			(fresh '(!! exeqd p @ aneq2d tagElt)))
		(theorem F wrHello_catEqd
			((G wff) (A B N M C D class) (ha #"G -> A = B") (hn #"G -> N = M") (hc #"G -> C = D"))
			#"G -> bytes_cat A N C = bytes_cat B M D"
			(fresh
				'(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ oreqd (Lsyl wrHello_atEq ha) @ !! exeqd j
					@ aneqd (Lsyl wrHello_atEq hc) (Lsyl Teqeq1 @ Lsyl Taddeq1 hn))))
		(theorem F wrHello_catEq ((A B N M C D class) (ha #"A = B") (hn #"N = M") (hc #"C = D"))
			#"bytes_cat A N C = bytes_cat B M D"
			'(ax_mp tru @ wrHello_catEqd (La1i ha) (La1i hn) (La1i hc)))
		(theorem F wrHello_oneEq ((A B class) (h #"A = B")) #"bytes_one A = bytes_one B"
			(fresh '(ax_mp h @ !! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d Teqeq2)))
		(theorem F wrHello_offEq ((T K L class)) #"K = L -> wr_off T K = wr_off T L"
			(fresh
				'(!! mAbsCond i @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
					aneq2d @ aneq1d Teqeq2)))
		(theorem F wrHello_codeEq ((T V F N M L class)) #"M = L -> wr_code T V F N M = wr_code T V F N L"
			(fresh '(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ !! exeqd k @ aneq1d lit_belowLen)))
		# One division step, read through an evaluated argument
		(theorem F wrHello_digit
			((X Y R Q class) (e #"X = Y") (nr #"pNat R") (lr #"paLT R word_mod8") (nq #"pNat Q")
				(d #"x_digit R Q = Y"))
			#"wr_lo X = R /\ wr_hi X = Q"
			'(wr_divmodEq nr lr nq @ Teqtr d @ Teqcom e))
		(theorem F wrHello_le64
			((X A0 A1 A2 A3 A4 A5 A6 A7 class) (h0 #"wr_lo X = A0") (h1 #"wr_lo (wr_hi X) = A1")
				(h2 #"wr_lo (wr_hi (wr_hi X)) = A2") (h3 #"wr_lo (wr_hi (wr_hi (wr_hi X))) = A3")
				(h4 #"wr_lo (wr_hi (wr_hi (wr_hi (wr_hi X)))) = A4")
				(h5 #"wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))) = A5")
				(h6 #"wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) = A6")
				(h7 #"wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) = A7"))
			#"wr_le64 X = bytes_cat (bytes_cat (bytes_cat (bytes_one A0) u1 (bytes_one A1)) u2 (bytes_cat (bytes_one A2) u1 (bytes_one A3))) u4 (bytes_cat (bytes_cat (bytes_one A4) u1 (bytes_one A5)) u2 (bytes_cat (bytes_one A6) u1 (bytes_one A7)))"
			'(wrHello_catEq
				(wrHello_catEq (wrHello_catEq (wrHello_oneEq h0) mEqId (wrHello_oneEq h1)) mEqId
					(wrHello_catEq (wrHello_oneEq h2) mEqId (wrHello_oneEq h3))) mEqId
				(wrHello_catEq (wrHello_catEq (wrHello_oneEq h4) mEqId (wrHello_oneEq h5)) mEqId
					(wrHello_catEq (wrHello_oneEq h6) mEqId (wrHello_oneEq h7)))))
		(theorem F wrHello_ne ((X A B class) (e #"X = A") (n #"~ B = A")) #"~ X = B"
			'(mt (Lsyl (Lcom12 Teqtr e) Teqcom) n))
		(theorem F wrHello_immEq ((T V F N K L class)) #"K = L -> wr_imm T V F N K = wr_imm T V F N L"
			'(Taddeqd x_atCong @ Lsyl Tmuleq1 x_atCong))
		(theorem F wrHello_tagEq ((T K L I class)) #"K = L -> (x_at T K = I <-> x_at T L = I)"
			'(Lsyl Teqeq1 x_atCong))
		(theorem F wrHello_insOkEq ((T V F N K L class))
			#"K = L -> (wr_insOk T V F N K <-> wr_insOk T V F N L)"
			'(aneqd
				(aneqd
					(oreqd (oreqd (oreqd wrHello_tagEq wrHello_tagEq) (oreqd wrHello_tagEq wrHello_tagEq))
						wrHello_tagEq) (oreqd wrHello_tagEq wrHello_tagEq))
				(aneqd (aneqd (Lsyl bNatCong x_atCong) (Lsyl word_ltCongL wrHello_immEq))
					(imeqd wrHello_tagEq (aneqd wrHello_tagEq wrHello_tagEq)))))
		# Peel the top index off a bound K < B = A + 1
		(theorem F wrHello_split
			((G wff) (K A B class) (P wff) (na #"pNat A") (s #"ms A = B") (nk #"G -> pNat K")
				(here #"G -> K = A -> P") (below #"G -> paLT K A -> P"))
			#"G -> paLT K B -> P"
			'(exp @ Lmpd (sylc ordSuccBound (anwl nk) (Lsyl (bi2i @ ordLtCongR s) anr)) @ eord
				(exp @ Lmpd (mpbid (sylc pPeano2 (anwll nk) (La1i na)) anr) (anwll here))
				(exp @ Lmpd (ordSuccDown (anwll nk) (La1i na) anr) (anwll below))))
		(theorem F wrHello_none ((G wff) (K class) (P wff) (nk #"G -> pNat K")) #"G -> paLT K mz -> P"
			'(Lsyl absurd @ Lsyl ordZeroLeast nk))))
