# Transpiled from R1.2.1/length/length.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 length length)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes lookup) F) R1.2.1/bytes/lookup:)
		(prefix (only (hello R1.1.1 order order) F) R1.1.1/order/order:))
	(export F)
	(begin
		(define F (unit "R1.2.1/length/length.mm1"))
		(import-unit F R1.2.1/bytes/lookup:F)
		(import-unit F R1.1.1/order/order:F)
		(theorem F bytes_gapCases
			((G wff) (A B K class) (na #"G -> pNat A") (nk #"G -> pNat K") (eq #"G -> pAdd A K = B"))
			#"G -> (A = B \/ paLT A B)"
			(fresh
				'(Lmpd (Lsyl word_splitNat nk) @ eord
					(exp @ orld @ mEqTrd (opsSym (Dadd02 (anwl na)))
						(mEqTrd (Lsyl Taddeq2 (opsSym anr)) (anwl eq)))
					(!! opsElim k @ exp @ orrd @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
						(DaddSass (anwl na) (Lsyl indNatCv anrl))
						(mEqTrd (Lsyl Taddeq2 (opsSym anrr)) (anwl eq))))))
		(theorem F bytes_leCases ((G wff) (A B class) (na #"G -> pNat A") (le #"G -> word_le A B"))
			#"G -> (A = B \/ paLT A B)"
			(fresh '(!! opsUse k le @ bytes_gapCases (anwl na) (Lsyl indNatCv anrl) anrr)))
		(theorem F bytes_endAbsurd
			((bound i set) (G H (wff i)) (B N M class) (s #"G -> bytes_seq B N") (t #"G -> bytes_seq B M")
				(n #"G -> i = N") (f #"G -> finiteNat i") (lt #"G -> paLT N M"))
			#"G -> H"
			(fresh
				'(!! opsUse b (sylc bytes_total t (iand f (mpbird (Lsyl word_ltCongL n) lt))) @ sylc absurd
					(Lsyl ordIrrefl (anwl (Lsyl bytes_nat s)))
					(mpbid (Lsyl word_ltCongL (anwl n)) (Lsyl anlr (sylc bytes_bound (anwl s) anr))))))
		(theorem F bytes_lengthNotShort
			((G H wff) (B N M class) (s #"G -> bytes_seq B N") (t #"G -> bytes_seq B M") (lt #"G -> paLT N M"))
			#"G -> H"
			(fresh
				'(!! opsUseNat i (Lsyl bytes_nat s) @ !! bytes_endAbsurd i (anwl s) (anwl t) anrr anrl
					(anwl lt))))
		(theorem F pub bytes_lengthUnique ((B N M class)) #"bytes_seq B N -> bytes_seq B M -> N = M"
			'(exp @ Lmpd (sylc word_compare (Lsyl bytes_nat anl) (Lsyl bytes_nat anr)) @ eord
				(exp @ Lmpd (bytes_leCases (Lsyl bytes_nat anlr) anr) @ eord (La1i gSym)
					(exp @ bytes_lengthNotShort anllr an3l anr)) (exp @ bytes_lengthNotShort anll anlr anr)))))
