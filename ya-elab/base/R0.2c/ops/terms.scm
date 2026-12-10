# Transpiled from R0.2c/ops/terms.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c ops terms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c ops closure) F) R0.2c/ops/closure:))
	(export F)
	(begin
		(define F (unit "R0.2c/ops/terms.mm1"))
		(import-unit F R0.2c/ops/closure:F)
		(def F opsVal ((A B class) (bound a b c set) (R (wff a b c)) (dummy i set)) class
			#"{i | E. a E. b E. c (((a = A /\ b = B) /\ R) /\ i es. c)}")
		(def F pAdd ((A B class) (dummy a b c set)) class #"opsVal A B a b c (zPlus a b c)")
		(def F pMul ((A B class) (dummy a b c set)) class #"opsVal A B a b c (zTimes a b c)")
		(theorem F opsBit ((A B class) (bound a b c set) (R (wff a b c)) (i set))
			#"i ec. opsVal A B a b c R <-> E. a E. b E. c (((a = A /\ b = B) /\ R) /\ i es. c)"
			(fresh '(!! mBeta x @ !! exeqd a @ !! exeqd b @ !! exeqd c @ aneq2d elemEq)))
		(theorem F opsSym ((A B class) (G wff) (h #"G -> A = B")) #"G -> B = A"
			(fresh '(!! iald i @ bicomd @ Lsyl (!! eal i) h)))
		(theorem F opsTag ((A B class) (x set)) #"A = B -> (x = A <-> x = B)"
			(fresh '(!! aleqd i @ bieq2d @ !! eal i)))
		(theorem F opsCong ((A B C D class) (bound a b c set) (R (wff a b c)))
			#"A = B -> C = D -> opsVal A C a b c R = opsVal B D a b c R"
			(fresh
				'(exp @ !! mAbsCond i @ !! exeqd a @ !! exeqd b @ !! exeqd c @ aneq1d @ aneq1d @ aneqd
					(Lsyl opsTag anl) (Lsyl opsTag anr))))
		(theorem F pub pAddEq ((A B C D class)) #"A = B -> C = D -> pAdd A C = pAdd B D"
			(fresh '(!! opsCong a b c)))
		(theorem F pub pMulEq ((A B C D class)) #"A = B -> C = D -> pMul A C = pMul B D"
			(fresh '(!! opsCong a b c)))
		(theorem F opsElim ((G Q wff) (bound x set) (P (wff x)) (h #"G -> P -> Q")) #"G -> (E. x P) -> Q"
			'(Lcom12 @ !! eex x @ Lcom12 h))
		(theorem F opsAt
			((G wff) (A B class) (bound a b c set) (R (wff a b c)) (r set)
				(h #"G -> ((a = A /\ b = B) /\ R) -> c =s r")
				(k #"G -> E. a E. b E. c (((a = A /\ b = B) /\ R) /\ c =s r)"))
			#"G -> r = opsVal A B a b c R"
			(fresh
				'(!! iald i @ bitrd (La1i mMember) @ bitr4d
					(ibid
						(Lcom12 @ syl5 k @ !! eximd a @ !! eximd b @ !! eximd c @ exp @ iand anrl
							(mpbird (Lsyl memREq anrr) anl))
						(!! opsElim a @ !! opsElim b @ !! opsElim c @ exp @ mpbid
							(Lsyl memREq (sylc h anl anrl)) anrr)) (La1i opsBit))))
		(theorem F opsTimesSecond ((x y a r set)) #"x =s y -> (zTimes a x r <-> zTimes a y r)"
			(fresh '(!! exeqd e @ aneq2d foldL)))
		(theorem F opsTimesLast ((c r x y set)) #"c =s r -> (zTimes x y c <-> zTimes x y r)"
			(fresh '(!! exeqd e @ aneq2d foldR)))
		(theorem F opsPack
			((G wff) (x y r set) (bound a b c set) (P (wff a b c))
				(h #"(c =s r /\ (b =s y /\ (a =s x /\ G))) -> P"))
			#"G -> E. a E. b E. c P"
			'(!! put a @ exp @ !! put b @ exp @ !! put c @ exp h))
		(theorem F opsAddFn
			((bound x y u v c r set) (G (wff x y r)) (A B class) (lx #"G -> x = A") (ly #"G -> y = B")
				(fy #"G -> finiteNat y") (t #"G -> zPlus x y r"))
			#"G -> ((u = A /\ v = B) /\ zPlus u v c) -> c =s r"
			'(exp @ Lmpd (anwl t) @ Lmpd
				(mpbid
					(bitrd (Lsyl foldInit (sylc labelUnique (anwr anll) (anwl lx)))
						(Lsyl foldL (sylc labelUnique (anwr anlr) (anwl ly)))) anrr)
				(Lsyl plusUnique (anwl fy))))
		(theorem F opsAddPick
			((bound x y r set) (G (wff x y r)) (A B class) (lx #"G -> x = A") (ly #"G -> y = B")
				(fy #"G -> finiteNat y") (t #"G -> zPlus x y r"))
			#"G -> r = pAdd A B"
			(fresh
				'(!! opsAt a b c (!! opsAddFn x y a b c r lx ly fy t)
					(!! opsPack a b c @ iand
						(iand
							(iand (mEqTrd (Lsyl (bi2i mSetEq) (anwr anrl)) (Lsyl lx (anwr anrr)))
								(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl ly (anwr anrr))))
							(mpbird
								(bitrd (Lsyl foldInit (anwr anrl)) (bitrd (Lsyl foldL anrl) (Lsyl foldR anl)))
								(Lsyl t (anwr anrr)))) anl))))
		(theorem F pub pAddRead ((bound a b c set) (A B class))
			#"a = A -> b = B -> finiteNat a -> finiteNat b -> zPlus a b c -> c = pAdd A B"
			'(exp @ exp @ exp @ exp @ !! opsAddPick a b c an4l an3lr anlr anr))
		(theorem F opsMulFn
			((bound x y u v c r set) (G (wff x y r)) (A B class) (lx #"G -> x = A") (ly #"G -> y = B")
				(fx #"G -> finiteNat x") (fy #"G -> finiteNat y") (t #"G -> zTimes x y r"))
			#"G -> ((u = A /\ v = B) /\ zTimes u v c) -> c =s r"
			'(exp @ Lmpd (anwl t) @ Lmpd
				(mpbid
					(bitrd (Lsyl tFirstArg (sylc labelUnique (anwr anll) (anwl lx)))
						(Lsyl opsTimesSecond (sylc labelUnique (anwr anlr) (anwl ly)))) anrr)
				(Lmpd (anwl fy) (Lsyl timesUnique (anwl fx)))))
		(theorem F opsMulPick
			((bound x y r set) (G (wff x y r)) (A B class) (lx #"G -> x = A") (ly #"G -> y = B")
				(fx #"G -> finiteNat x") (fy #"G -> finiteNat y") (t #"G -> zTimes x y r"))
			#"G -> r = pMul A B"
			(fresh
				'(!! opsAt a b c (!! opsMulFn x y a b c r lx ly fx fy t)
					(!! opsPack a b c @ iand
						(iand
							(iand (mEqTrd (Lsyl (bi2i mSetEq) (anwr anrl)) (Lsyl lx (anwr anrr)))
								(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl ly (anwr anrr))))
							(mpbird
								(bitrd (Lsyl tFirstArg (anwr anrl))
									(bitrd (Lsyl opsTimesSecond anrl) (Lsyl opsTimesLast anl)))
								(Lsyl t (anwr anrr)))) anl))))
		(theorem F pub pMulRead ((bound a b c set) (A B class))
			#"a = A -> b = B -> finiteNat a -> finiteNat b -> zTimes a b c -> c = pMul A B"
			'(exp @ exp @ exp @ exp @ !! opsMulPick a b c an4l an3lr anllr anlr anr))))
