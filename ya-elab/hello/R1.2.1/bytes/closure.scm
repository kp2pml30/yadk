# Transpiled from R1.2.1/bytes/closure.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 bytes closure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes slice) F) R1.2.1/bytes/slice:)
		(prefix (only (hello R1.2.1 literals one) F) R1.2.1/literals/one:)
		(prefix (only (hello R1.1.1 arith laws) F) R1.1.1/arith/laws:))
	(export F)
	(begin
		(define F (unit "R1.2.1/bytes/closure.mm1"))
		(import-unit F R1.2.1/bytes/slice:F)
		(import-unit F R1.2.1/literals/one:F)
		(import-unit F R1.1.1/arith/laws:F)
		(theorem F bytes_catCases
			((bound j set) (G H wff) (A N B class) (i b set) (at #"G -> bytes_at (bytes_cat A N B) i b")
				(left #"G /\ bytes_at A i b -> H") (right #"G /\ (bytes_at B j b /\ pAdd N j = i) -> H"))
			#"G -> H"
			'(Lmpd (Lsyl (bi1i (!! bytes_catAt j)) at) @ eord (exp left) (!! opsElim j @ exp right)))
		(theorem F bytes_catL ((A N B class) (i b set)) #"bytes_at A i b -> bytes_at (bytes_cat A N B) i b"
			(fresh '(Lsyl (bi2i (!! bytes_catAt j)) orl)))
		(theorem F bytes_catR ((A N B class) (i b set) (bound j set))
			#"bytes_at B j b -> pAdd N j = i -> bytes_at (bytes_cat A N B) i b"
			(fresh '(exp @ Lsyl (bi2i (!! bytes_catAt j)) @ orrd @ !! iex j)))
		(theorem F bytes_catBoundA
			((G wff) (I N M class) (nm #"G -> pNat M") (ni #"G -> pNat I") (lt #"G -> paLT I N"))
			#"G -> paLT I (pAdd N M)"
			(fresh
				'(!! opsUse d lt @ word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwl nm)) @ mEqTrd
					(opsSym (Daddass (Lsyl pSuccNat (anwl ni)) (Lsyl indNatCv anrl) (anwl nm)))
					(Lsyl Taddeq1 anrr))))
		(theorem F bytes_catFin ((G wff) (X class) (i set) (nx #"G -> pNat X") (eq #"G -> X = i"))
			#"G -> finiteNat i"
			(fresh '(!! opsUseNat k nx @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) (mEqTrd anrr (anwl eq)))) anrl)))
		(theorem F bytes_catBR
			((G wff) (N M class) (i j b set) (nn #"G -> pNat N")
				(v #"G -> word_below M j /\ word_below word_mod8 b") (eq #"G -> pAdd N j = i"))
			#"G -> word_below (pAdd N M) i /\ word_below word_mod8 b"
			'(iand
				(iand (bytes_catFin (sylc pAddNat nn (word_belowNat (Lsyl anl v))) eq)
					(mpbid (Lsyl word_ltCongL eq)
						(bytes_shiftLt nn (word_belowNat (Lsyl anl v)) (Lsyl anr (Lsyl anl v))))) (Lsyl anr v)))
		(theorem F bytes_catBA
			((G wff) (N M class) (i b set) (nm #"G -> pNat M")
				(v #"G -> word_below N i /\ word_below word_mod8 b"))
			#"G -> word_below (pAdd N M) i /\ word_below word_mod8 b"
			'(iand
				(iand (Lsyl anl (Lsyl anl v))
					(bytes_catBoundA nm (word_belowNat (Lsyl anl v)) (Lsyl anr (Lsyl anl v)))) (Lsyl anr v)))
		(theorem F bytes_catBound
			((bound i b set) (G (wff i b)) (A N B M class) (a #"G -> bytes_seq A N") (s #"G -> bytes_seq B M")
				(at #"G -> bytes_at (bytes_cat A N B) i b"))
			#"G -> word_below (pAdd N M) i /\ word_below word_mod8 b"
			(fresh
				'(!! bytes_catCases j at
					(bytes_catBA (anwl (Lsyl bytes_nat s)) (sylc (!! bytes_bound i b) (anwl a) anr))
					(bytes_catBR (anwl (Lsyl bytes_nat a)) (sylc (!! bytes_bound j b) (anwl s) anrl) anrr))))
		(theorem F bytes_catLeftOnly
			((bound i b set) (G (wff i b)) (A N B M class) (s #"G -> bytes_seq B M")
				(bi #"G -> word_below N i") (at #"G -> bytes_at (bytes_cat A N B) i b"))
			#"G -> bytes_at A i b"
			(fresh
				'(!! bytes_catCases j at anr
					(word_noUp (anwl (word_belowNat bi))
						(word_belowNat (Lsyl anl (sylc (!! bytes_bound j b) (anwl s) anrl)))
						(anwl (Lsyl anr bi)) anrr))))
		(theorem F bytes_catRightOnly
			((bound i b j set) (G (wff i b j)) (A N B M class) (a #"G -> bytes_seq A N")
				(s #"G -> bytes_seq B M") (nj #"G -> pNat j") (eq #"G -> pAdd N j = i")
				(at #"G -> bytes_at (bytes_cat A N B) i b"))
			#"G -> bytes_at B j b"
			(fresh
				'(!! bytes_catCases k at
					(word_noUp (word_belowNat (Lsyl anl (sylc (!! bytes_bound i b) (anwl a) anr))) (anwl nj)
						(Lsyl anr (Lsyl anl (sylc (!! bytes_bound i b) (anwl a) anr))) (anwl eq))
					(mpbid
						(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ Lmpd (mEqTrd anrr (opsSym (anwl eq))) @ Lmpd
							(anwl (Lsyl bytes_nat a)) @ sylc word_cancel
							(word_belowNat (Lsyl anl (sylc (!! bytes_bound k b) (anwl s) anrl))) (anwl nj))
						anrl))))
		(theorem F bytes_catUnshift
			((G wff) (N J M I class) (nn #"G -> pNat N") (nj #"G -> pNat J") (nm #"G -> pNat M")
				(eq #"G -> pAdd N J = I") (lt #"G -> paLT I (pAdd N M)"))
			#"G -> paLT J M"
			(fresh
				'(!! opsUse d lt @ word_ltI (Lsyl indNatCv anrl) @ Lmpd
					(mEqTrd (opsSym (Daddass (anwl nn) (Lsyl pSuccNat (anwl nj)) (Lsyl indNatCv anrl)))
						(mEqTrd (Lsyl Taddeq1 (mEqTrd (DaddS2 (anwl nn) (anwl nj)) (Tsuceqd (anwl eq)))) anrr))
					@ Lmpd (anwl nn) @ sylc word_cancel
					(sylc pAddNat (Lsyl pSuccNat (anwl nj)) (Lsyl indNatCv anrl)) (anwl nm))))
		(theorem F bytes_catTotal
			((bound i b set) (G (wff i)) (A N B M class) (a #"G -> bytes_seq A N") (s #"G -> bytes_seq B M")
				(bi #"G -> word_below (pAdd N M) i"))
			#"G -> E. b bytes_at (bytes_cat A N B) i b"
			(fresh
				'(Lmpd (sylc word_compare (word_belowNat bi) (Lsyl bytes_nat a)) @ eord
					(!! opsElim j @ exp @ Lmpd
						(sylc (!! bytes_total j b) (anwl s)
							(iand anrl
								(bytes_catUnshift (anwl (Lsyl bytes_nat a)) (Lsyl indNatCv anrl) (anwl (Lsyl bytes_nat s)) anrr (anwl (Lsyl anr bi)))))
						@ !! eximd b @ exp @ sylc (!! bytes_catR j) anr (anwl anrr))
					(exp @ Lsyl (!! eximi b bytes_catL) @ sylc (!! bytes_total i b) (anwl a)
						(iand (anwl (Lsyl anl bi)) anr)))))
		(theorem F bytes_catUnique
			((bound i b c set) (G (wff i b c)) (A N B M class) (a #"G -> bytes_seq A N")
				(s #"G -> bytes_seq B M") (at #"G -> bytes_at (bytes_cat A N B) i b")
				(au #"G -> bytes_at (bytes_cat A N B) i c"))
			#"G -> b =s c"
			(fresh
				'(!! bytes_catCases j at
					(Lmpd
						(bytes_catLeftOnly (anwl s) (Lsyl anl (sylc (!! bytes_bound i b) (anwl a) anr))
							(anwl au)) @ sylc (!! bytes_unique i b c) (anwl a) anr)
					(Lmpd
						(bytes_catRightOnly (anwl a) (anwl s)
							(word_belowNat (Lsyl anl (sylc (!! bytes_bound j b) (anwl s) anrl))) anrr
							(anwl au)) @ sylc (!! bytes_unique j b c) (anwl s) anrl))))
		(theorem F pub bytes_catSeq ((A N B M class))
			#"bytes_seq A N -> bytes_seq B M -> bytes_seq (bytes_cat A N B) (pAdd N M)"
			(fresh
				'(exp @ iand
					(iand
						(iand
							(iand (sylc pAddNat (Lsyl bytes_nat anl) (Lsyl bytes_nat anr))
								(La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ !! bytes_catTotal i b anll anlr anr))
						(!! iald i @ !! iald b @ exp @ bytes_catBound anll anlr anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ bytes_catUnique an3l anllr anlr anr))))))
