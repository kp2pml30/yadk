# Transpiled once from R2.3.2-hello/stage/R1.1.1/concrete/rows.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 concrete rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 concrete payload) F) R2.3.2-hello/stage/R1.1.1/concrete/payload:)
		(prefix (only (R2.3.2-hello stage R1.1.1 encoding encoding) F) R2.3.2-hello/stage/R1.1.1/encoding/encoding:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/concrete/rows"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/concrete/payload:F)
		(import-unit F R2.3.2-hello/stage/R1.1.1/encoding/encoding:F)
		(def F word_row ((A B C class) (dummy n t set)) class
			#"word_graph n t (word_select n (t ec. A) (t ec. B) (t ec. C))")
		(theorem F word_rowAt ((A B C N class) (n t set))
			#"n = N -> (yRun (word_row A B C) n t <-> word_select N (t ec. A) (t ec. B) (t ec. C))"
			(fresh
				'(bitrd
					(La1i
						(!! word_runEval i j @ word_selectCong (word_asClass anl) (Lsyl clCong anr)
							(Lsyl clCong anr) (Lsyl clCong anr))) (word_selectCong Lid biidd biidd biidd))))
		(theorem F word_row1 ((A B C class) (n t set)) #"n = c1 -> (yRun (word_row A B C) n t <-> t ec. A)"
			'(bitrd word_rowAt (La1i word_select1)))
		(theorem F word_row8 ((A B C class) (n t set)) #"n = c8 -> (yRun (word_row A B C) n t <-> t ec. B)"
			'(bitrd word_rowAt (La1i word_select8)))
		(theorem F word_row64 ((A B C class) (n t set)) #"n = c64 -> (yRun (word_row A B C) n t <-> t ec. C)"
			'(bitrd word_rowAt (La1i word_select64)))
		(def F word_domain ((M class) (dummy x set)) class #"{x | word_below M x}")
		(theorem F word_domainAt ((M class) (x set)) #"x ec. word_domain M <-> word_below M x"
			(fresh '(clabE word_belowCong)))
		(def F word_tail ((bound b c set) (P (wff b c)) (s set)) wff #"E. b E. c (zOp b c s /\ P)")
		(def F word_triple ((bound a b c set) (P (wff a b c)) (dummy s set)) class
			#"word_graph a s (word_tail b c P s)")
		(theorem F word_tailCong
			((bound b c set) (P Q (wff b c)) (G wff) (s t set) (e #"G -> s =s t") (h #"G -> (P <-> Q)"))
			#"G -> (word_tail b c P s <-> word_tail b c Q t)"
			'(!! exeqd b @ !! exeqd c @ aneqd (Lsyl opCongP e) h))
		(theorem F word_whole ((bound n set) (N class) (P Q wff) (ne #"E. n n = N") (h #"n = N -> (P <-> Q)"))
			#"P <-> Q"
			'(!! eex n h ne))
		(theorem F word_numClose ((bound l set) (M L class) (x set))
			#"E. l (l = L /\ word_numAt M l x) <-> (word_below M x /\ x = L)"
			(fresh
				'(ibii (!! eex l @ iand anrl (mEqTrd anrr anl))
					(!! put l @ exp @ iand (mEqTrd (word_asClass anl) anrr)
						(iand anrl (opsSym (word_asClass anl)))))))))
