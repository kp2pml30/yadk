# Transpiled once from R3.2.2/bk/flow.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk flow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk inv) F) R3.2.2/bk/inv:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe))
	(export F fwNat fwSuc fwAdd fwLt fwP fwEexs fwElim fwIexs fwLs fwCat fwPl fwPath fwH fwQ fwExps fwApp fwPS fwNe1 fwCl fwEx1 fwEx2 fwb-anl fwb-up fwqOr fwqMul fwqW64 fwqFin fwqFin%m fwqSeq fwqOp fwqOp%m fwqPut fwqUp fwqCp fwqBin fwqBin%m fwqEqP fwqEqP%m fwqKM fwqKM%m fwqRK fwqRK%m fwqRR fwqJr fwqNq fwqNq%m fwqQlt fwqQlt%m fwqNm fwqNm%m fwqG4 fwqG4%m fwqBlk fwqBlk%m fwqNj fwqNj%m)
	(begin
		(define F (unit "R3.2.2/bk/flow"))
		(import-unit F R3.2.2/bk/inv:F)
		(define (fwNat n)
			(if (= n 0) 'pZeroNat
				(if (= (modulo n 2) 0) (list 'gd0 (fwNat (quotient n 2))) (list 'gd1 (fwNat (quotient n 2))))))
		(define (fwSuc n)
			(if (= n 0) '(Teqcom Tb10)
				(if (= (modulo n 2) 0) (list 'Tsucb0 (fwNat (quotient n 2)))
					(list 'Teqtr (list 'Tsucb1 (fwNat (quotient n 2))) (list 'Tb0eq (fwSuc (quotient n 2)))))))
		(define (fwAdd m n)
			(if (= n 0) (list 'Tadd0 (fwNat m))
				(if (= m 0) (list 'Tadd01 (fwNat n))
					(let* ((a (quotient m 2)) (b (quotient n 2)) (r (modulo m 2)) (s (modulo n 2)))
						(if (= r 0)
							(if (= s 0)
								(list 'Teqtr (list 'Taddb00 (fwNat a) (fwNat b)) (list 'Tb0eq (fwAdd a b)))
								(list 'Teqtr (list 'Taddb01 (fwNat a) (fwNat b)) (list 'Tb1eq (fwAdd a b))))
							(if (= s 0)
								(list 'Teqtr (list 'Taddb10 (fwNat a) (fwNat b)) (list 'Tb1eq (fwAdd a b)))
								(list 'Teqtr (list 'Taddb11 (fwNat a) (fwNat b)) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (fwAdd a b)) (fwSuc (+ a b)))))))))))
		(define (fwLt m n)
			(list 'gLt (fwNat (- (- n m) 1))
				(list 'Teqtr (list 'Taddeq1 (fwSuc m)) (fwAdd (+ m 1) (- (- n m) 1)))))
		(define fwP
			(mm1-fix-variadic
				(lambda (fwP %args)
					(let* ((path (list-tail %args 0)))
						(foldl path 'Lid (lambda (acc d) (list 'Lsyl (if (equal? d 'l) 'anl 'anr) acc)))))))
		(define (fwEexs xs p) (if (null? xs) p (list '!! 'eex (car xs) (fwEexs (cdr xs) p))))
		(define (fwElim xs h) (list 'Lcom12 (fwEexs xs (list 'Lcom12 (list 'exp h)))))
		(define (fwIexs xs p) (if (null? xs) p (list 'Lsyl (list '!! 'iex (car xs)) (fwIexs (cdr xs) p))))
		(define (fwLs n) (if (= n 0) '() (cons 'l (fwLs (- n 1)))))
		(define (fwCat a b) (if (null? a) b (cons (car a) (fwCat (cdr a) b))))
		(define (fwPl path) (foldl path 'Lid (lambda (acc d) (list 'Lsyl (if (equal? d 'l) 'anl 'anr) acc))))
		(define (fwPath n k) (if (= k 1) (fwLs (- n 1)) (fwCat (fwLs (- n k)) '(r))))
		(define (fwH n k) (fwPl (fwPath n k)))
		(define (fwQ pre n k) (fwPl (fwCat pre (fwPath n k))))
		(define (fwExps n h) (if (< n 2) h (fwExps (- n 1) (list 'exp h))))
		(define fwApp
			(mm1-fix-variadic
				(lambda (fwApp %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		# Strict order gives inequality, deduction form
		(theorem F fw_ltNe ((G wff) (A B class) (n #"G -> pNat A") (l #"G -> paLT A B")) #"G -> ~ A = B"
			'(mtd (Lsyl ordIrrefl n) (exp @ mpbird (Lsyl ordLtCongR anr) (anwl l))))
		(theorem F fw_ltNe2 ((G wff) (A B class) (n #"G -> pNat A") (l #"G -> paLT A B")) #"G -> ~ B = A"
			'(mtd (Lsyl ordIrrefl n) (exp @ mpbid (Lsyl ordLtCongR anr) (anwl l))))
		# Folds run over naturals only
		(def F local fwFinC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F fwF_finAt ((n v set)) #"iterEdge n v fwFinC <-> finiteNat n"
			'(!! relationAt a b @ exp @ Lsyl bFin anl))
		(theorem F fwF_finStable ((z set) (R class)) #"foldStable z R fwFinC"
			'(iani (!! ax_gen e (Lsyl (bi2i fwF_finAt) finiteZero))
				(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl (bi2i fwF_finAt)
					@ sylc finiteStep (Lsyl (bi1i fwF_finAt) anl) anr)))
		(theorem F fw_foldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i fwF_finAt) (foldInduction fwF_finStable)))
		(theorem F fw_dropNat ((L J class) (l set)) #"bk_drop L J l -> pNat J"
			'(!! eex z @ !! eex j @ opsNatI (Lsyl fw_foldFin anr) (Lsyl anr anl)))
		(theorem F fw_nthNat ((L J X class)) #"bk_nth L J X -> pNat J"
			'(!! eex l @ !! eex r @ !! eex x @ Lsyl fw_dropNat (Lsyl anl anl)))
		# A nonempty node is at a natural position
		(theorem F fw_nodeNat ((L J M class)) #"~ bk_node L J M = cz -> pNat M"
			'(Lcon1 @ !! iald y @ binthd
				(con3 @ Lsyl
					(!! eex b @ !! eex m @ !! eex t @ opsNatI (Lsyl fw_foldFin (Lsyl anl anr))
						(Lsyl anr anl))
					(bi1i @ !! mBeta z @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq2d @ aneq2d elemEq))
				(La1i ir_czNoMem)))
		(theorem F fw_neCz ((A B class) (ne #"~ B = cz")) #"A = B -> ~ A = cz"
			'(mtd (La1i ne) (exp @ sylc ir_eqtr (Lsyl ir_eqcom anl) anr)))
		(theorem F fw_opNe ((F A K class)) #"~ ir_op F A K = cz"
			'(ir_pairNeCz ir_czIsSet))
		(theorem F fw_nodeOpNat ((L J M F A K class)) #"bk_node L J M = ir_op F A K -> pNat M"
			'(Lsyl fw_nodeNat (fw_neCz fw_opNe)))
		# Elements of naturals are naturals
		(def F local fwMemP ((dummy b x set)) class #"{b | finiteNat b /\ A. x (x es. b -> finiteNat x)}")
		(theorem F fwF_memAt ((t set) (bound x set))
			#"t ec. fwMemP <-> finiteNat t /\ A. x (x es. t -> finiteNat x)"
			'(!! mBeta b @ aneqd bFin @ !! aleqd x @ imeq1d memREq))
		(theorem F fwF_memInd () #"zIndC fwMemP"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i fwF_memAt) @ iand finiteZero
					(!! iald x @ Lsyl absurd (!! eal x)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i fwF_memAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! fwF_memAt aux1)) anl)) anr)
					(!! iald x @ exp @ Lmpd (mpbid (Lsyl (!! eal x) (Lsyl anr anl)) anr) @ eord
						(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i fwF_memAt) (Lsyl anl anl))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i (!! fwF_memAt aux2)) (Lsyl anl anll))))))))
		(theorem F fw_memFin ((bound b x set)) #"finiteNat b -> x es. b -> finiteNat x"
			'(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i fwF_memAt) (finiteInduction fwF_memInd)))))
		# `a < B` with `B` natural makes `a` natural
		(def F local fwAddP ((a set) (dummy d set)) class #"{d | finiteNat d /\ a ec. pAdd (ms a) d}")
		(theorem F fwF_addAt ((a t set)) #"t ec. fwAddP a <-> finiteNat t /\ a ec. pAdd (ms a) t"
			'(!! mBeta d @ aneqd bFin @ Lsyl tagElt @ Lsyl Taddeq2 @ bi2i mSetEq))
		(theorem F fw_inSucc ((a set) (Y class)) #"a ec. Y -> a ec. ms Y"
			'(Lsyl (bi2i @ !! mBeta x @ oreqd clCong bEqSet1) orl))
		(theorem F fwF_addInd ((a set)) #"zIndC (fwAddP a)"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i fwF_addAt) @ iand finiteZero @ !! opsUse b
					(La1i (!! successorExists b)) @ mpbird
					(Lsyl tagElt @ mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anl))
						(!! opsUse c (La1i (!! ax_6 c)) @ opsAddBase (Lsyl mSuccBridge anlr) anll
							(mpbird (Lsyl plusZero anll) anr))) (La1i @ mpbir mSuccBit @ orr eqid))
				(!! ax_gen d @ !! ax_gen e @ exp @ Lsyl (bi2i fwF_addAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i fwF_addAt) anl)) anr) @ !! opsUse b
					(La1i (! successorExists a b)) @ !! opsUse y (La1i (! ax_6 y d)) @ !! opsUsePlus y u
					(mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i fwF_addAt) (Lsyl anl anll)))) @ !!
					opsUse v (La1i (! successorExists u v)) @ mpbird
					(Lsyl tagElt @ mEqTrd (Lsyl Taddeq2 (Lsyl mSuccBridge (Lsyl anr an4l)))
						(opsAddStep (Lsyl mSuccBridge an3lr) (Lsyl (bi2i mSetEq) anllr)
							(mpbird (Lsyl bFin anllr) (Lsyl anl (Lsyl (bi1i fwF_addAt) (Lsyl anl an4l))))
							(mpbird (Lsyl succEqL anllr) (Lsyl anr an4l)) anlr anr))
					(Lsyl fw_inSucc (Lsyl anr (Lsyl (bi1i fwF_addAt) (Lsyl anl an4l)))))))
		(theorem F fw_ltFin ((B class) (bound a set)) #"paLT a B -> pNat B -> finiteNat a"
			`(!! eex d @ exp @ !! opsUse n anr @ sylc fw_memFin ,(fwP 'r 'l) @ Lsyl (bi1i mMember) @ mpbid
				(Lsyl tagElt @ mEqTrd ,(fwP 'l 'l 'r) (opsSym ,(fwP 'r 'r))) @ Lsyl anr @ Lsyl
				(bi1i fwF_addAt) @ Lsyl (finiteInduction fwF_addInd) ,(fwP 'l 'l 'l)))
		(theorem F fw_inNat ((B class) (bound a set)) #"a ec. B -> pNat B -> finiteNat a"
			`(exp @ !! opsUse n anr @ sylc fw_memFin ,(fwP 'r 'l) @ Lsyl (bi1i mMember) @ mpbid
				(Lsyl tagElt (opsSym ,(fwP 'r 'r))) ,(fwP 'l 'l)))
		(theorem F fw_inSuccSelf ((a set) (Y class)) #"a = Y -> a ec. ms Y"
			'(Lsyl (bi2i @ !! mBeta x @ oreqd clCong bEqSet1) orr))
		# `c + 1` is the successor for any set `c`
		(theorem F fw_add1S ((bound c set)) #"pAdd c u1 = ms c"
			(mm1-proof
				(let*
					((ez (fwP 'l 'l 'l 'l 'r)) (wc `(Lsyl (bi2i mSetEq) ,(fwP 'l 'l 'l 'r)))
						(uw (fwP 'l 'l 'r)))
					(refine
						`(ax_mp (! mEqId (cv c))
							(!! opsUseZero z
								(!! opsUse w (La1i (! ax_6 w c)) (!! opsUse u (La1i (! ax_6 u w)) (!! opsUse d (La1i (! successorExists z d)) (!! opsUse v (La1i (! successorExists u v)) (mEqTrd (Taddeq2d (La1i (Teqcom wrW_s0))) (mEqTrd (opsAddStep ,wc (Lsyl mZeroBridge ,ez) (Lsyl finiteZero ,ez) ,(fwP 'l 'r) (mpbird (Lsyl plusZero ,ez) ,uw) anr) (Tsuceqd (opsAddBase ,wc ,ez (mpbird (Lsyl plusZero ,ez) ,uw)))))))))))))))
		# `a` is below `a + d + 1`
		(def F local fwAdd2P ((a set) (dummy d set)) class #"{d | finiteNat d /\ a ec. ms (pAdd a d)}")
		(theorem F fwF_add2At ((a t set)) #"t ec. fwAdd2P a <-> finiteNat t /\ a ec. ms (pAdd a t)"
			'(!! mBeta d @ aneqd bFin @ Lsyl tagElt @ Tsuceqd @ Lsyl Taddeq2 @ bi2i mSetEq))
		(theorem F fwF_add2Ind ((a set)) #"zIndC (fwAdd2P a)"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i fwF_add2At) @ iand finiteZero @ !! opsUse w (La1i (! ax_6 w a))
					@ !! opsUse c (La1i (! ax_6 c w)) @ Lsyl fw_inSuccSelf @ opsSym @ mEqTrd
					(Lsyl Taddeq2 (Lsyl mZeroBridge anll))
					(opsAddBase (Lsyl (bi2i mSetEq) anlr) anll (mpbird (Lsyl plusZero anll) anr)))
				(!! ax_gen d @ !! ax_gen e @ exp @ Lsyl (bi2i fwF_add2At) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i fwF_add2At) anl)) anr) @ !! opsUse w
					(La1i (! ax_6 w a)) @ !! opsUse y (La1i (! ax_6 y d)) @ !! opsUsePlus y u
					(mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i fwF_add2At) (Lsyl anl anll)))) @ !!
					opsUse v (La1i (! successorExists u v)) @ mpbird
					(Lsyl tagElt @ Tsuceqd @ mEqTrd (Lsyl Taddeq2 (Lsyl mSuccBridge (Lsyl anr an4l)))
						(opsAddStep (Lsyl (bi2i mSetEq) an3lr) (Lsyl (bi2i mSetEq) anllr)
							(mpbird (Lsyl bFin anllr) (Lsyl anl (Lsyl (bi1i fwF_add2At) (Lsyl anl an4l))))
							(mpbird (Lsyl succEqL anllr) (Lsyl anr an4l)) anlr anr))
					(Lsyl fw_inSucc (Lsyl anr (Lsyl (bi1i fwF_add2At) (Lsyl anl an4l)))))))
		# A slot `s` with `s + y + 1 = B` is natural
		(theorem F fw_slotFin ((B class) (s y set))
			#"finiteNat y -> pAdd (pAdd s y) u1 = B -> pNat B -> finiteNat s"
			(mm1-proof
				(let* ((fy (fwP 'l 'l 'l 'l 'l)) (by (fwP 'l 'r)) (as (fwP 'l 'l 'r)))
					(let*
						((fb `(mpbird (Lsyl bFin ,by) ,fy)) (lx `(Lsyl (bi2i mSetEq) ,as))
							(ly `(Lsyl (bi2i mSetEq) ,by)))
						(let* ((ce `(opsAddPick ,lx ,ly ,fb anr)))
							(refine
								`(exp (exp (!! opsUse a (La1i (! ax_6 a s)) (!! opsUse b (La1i (! ax_6 b y)) (!! opsUsePlus b c (mpbird (Lsyl bFin anr) ,(fwP 'l 'l 'l 'l)) (mpbid (Lsyl bFin ,as) (sylc fw_inNat (mpbid (Lsyl tagElt (mEqTrd (Tsuceqd (Taddeqd ,lx ,ly)) (mEqTrd (Tsuceqd (opsSym ,ce)) (mEqTrd (La1i (Teqcom fw_add1S)) (mEqTrd (Lsyl Taddeq1 ,ce) ,(fwP 'l 'l 'l 'l 'r)))))) (Lsyl anr (Lsyl (bi1i fwF_add2At) (Lsyl (finiteInduction fwF_add2Ind) ,fb)))) ,(fwP 'l 'l 'l 'r))))))))))))))
		# Congruences of the compiler and invariant definitions, deduction form
		(theorem F fwC_edge ((G wff) (a b set) (R S class) (h #"G -> R = S"))
			#"G -> (iterEdge a b R <-> iterEdge a b S)"
			'(!! exeqd p @ aneq2d @ Lsyl (!! eal p) h))
		(theorem F fwC_closed ((G wff) (C I z set) (R S class) (h #"G -> R = S"))
			#"G -> (foldClosed C I z R <-> foldClosed C I z S)"
			(with-dummies (aux1)
				'(aneq2d @ !! aleqd n @ !! aleqd m @ !! aleqd v @ !! aleqd w @ imeq2d @ imeq2d @ imeq1d @
					fwC_edge h)))
		(theorem F fwC_fold ((G wff) (z set) (R S class) (n v set) (h #"G -> R = S"))
			#"G -> (foldVal z R n v <-> foldVal z S n v)"
			'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ fwC_closed h))
		(theorem F fwC_xat ((G wff) (M N I class) (h #"G -> M = N")) #"G -> x_at M I = x_at N I"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd b @ aneq1d @ aneq2d @ fwC_edge h))
		(theorem F fwC_sumStep ((G wff) (F H class) (h #"G -> F = H")) #"G -> bk_sumStep F = bk_sumStep H"
			'(!! mAbsCond aux1 @ !! exeqd s @ !! exeqd t @ aneq2d @ !! exeqd j @ !! exeqd o @ !! exeqd m @ !!
				exeqd p @ aneq2d @ aneq2d @ Lsyl Teqeq2 @ Taddeq2d @ fwC_xat h))
		(theorem F fwC_sum ((G wff) (F H N P class) (hf #"G -> F = H") (hn #"G -> N = P"))
			#"G -> bk_sum F N = bk_sum H P"
			'(!! mAbsCond aux1 @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @ aneq2d
				@ aneqd (Lsyl Teqeq2 hn) (fwC_fold (fwC_sumStep hf))))
		(theorem F fwC_at ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_at L J = bk_at L K"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F fwC_fst ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> bk_fst X = bk_fst Y"
			'(!! mAbsCond aux1 @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F fwC_snd ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> bk_snd X = bk_snd Y"
			'(!! mAbsCond aux1 @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F fwC_bv ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_bv L J = bk_bv L K"
			'(fwC_fst (fwC_at h)))
		(theorem F fwC_sig ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_sig L J = bk_sig L K"
			'(fwC_fst (fwC_snd (fwC_at h))))
		(theorem F fwC_body ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_body L J = bk_body L K"
			'(fwC_snd (fwC_snd (fwC_at h))))
		(theorem F fwC_dropL ((G wff) (L M J class) (l set) (h #"G -> L = M"))
			#"G -> (bk_drop L J l <-> bk_drop M J l)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F fwC_dropJ ((G wff) (L J K class) (l set) (h #"G -> J = K"))
			#"G -> (bk_drop L J l <-> bk_drop L K l)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneq2d @ Lsyl Teqeq2 h))
		(theorem F fwC_nth
			((G wff) (L M J K X Y class) (hl #"G -> L = M") (hj #"G -> J = K") (hx #"G -> X = Y"))
			#"G -> (bk_nth L J X <-> bk_nth M K Y)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneqd (bitrd (fwC_dropL hl) (fwC_dropJ hj))
				(Lsyl Teqeq2 hx)))
		(theorem F fwC_len ((G wff) (L M class) (h #"G -> L = M")) #"G -> bk_len L = bk_len M"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd l @ aneq1d @ fwC_dropL h))
		(theorem F fwC_k ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_k L J = bk_k L K"
			'(fwC_len (fwC_sig h)))
		(theorem F fwC_node ((G wff) (L J K M N class) (hj #"G -> J = K") (hm #"G -> M = N"))
			#"G -> bk_node L J M = bk_node L K N"
			'(!! mAbsCond aux1 @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq1d @ aneqd (Lsyl Teqeq2 (fwC_body hj))
				(Lsyl Teqeq2 hm)))
		(theorem F fwC_isOp ((G wff) (T U class) (h #"G -> T = U")) #"G -> (bk_isOp T <-> bk_isOp U)"
			'(!! exeqd f @ !! exeqd a @ !! exeqd k @ Lsyl Teqeq1 h))
		(theorem F fwC_n ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_n L J = bk_n L K"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ aneq2d @ aneqd
				(noteqd @ fwC_isOp @ fwC_node h (La1i mEqId))
				(!! aleqd i @ imeq2d @ fwC_isOp @ fwC_node h (La1i mEqId))))
		(theorem F fwC_size ((G wff) (L J K M N class) (hj #"G -> J = K") (hm #"G -> M = N"))
			#"G -> bk_size L J M = bk_size L K N"
			(mm1-proof
				(let* ((nd '(Lsyl Teqeq1 (fwC_node hj hm))))
					(with-dummies (aux1 aux2 aux3 aux4)
						`(Lsyl wrCode_theCong
							(mAbsCond
								(aneq2d (oreqd (oreqd (oreqd (!! exeqd f (!! exeqd a (!! exeqd k (aneq1d ,nd)))) (!! exeqd x (aneq1d ,nd))) (!! exeqd x (!! exeqd a (aneq1d ,nd)))) (!! exeqd x (!! exeqd x1 (!! exeqd a1 (!! exeqd x2 (!! exeqd a2 (aneq1d ,nd))))))))))))))
		(theorem F fwC_szG ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_szG L J = bk_szG L K"
			'(!! mAbsCond aux1 @ !! exeqd m @ !! exeqd s @ aneq2d @ Lsyl Teqeq2 @ fwC_size h (La1i mEqId)))
		(theorem F fwC_idx
			((G wff) (L J K M N Q R class) (hj #"G -> J = K") (hm #"G -> M = N") (hq #"G -> Q = R"))
			#"G -> bk_idx L J M Q = bk_idx L K N R"
			'(Taddeqd (fwC_sum (La1i mEqId) hj) (Taddeqd (fwC_sum (fwC_szG hj) hm) hq)))
		(theorem F fwC_resTy ((G wff) (X Y T class) (h #"G -> X = Y")) #"G -> (bk_resTy X T <-> bk_resTy Y T)"
			(with-dummies (aux1 aux2 aux3) '(!! exeqd f @ !! exeqd a @ !! exeqd k @ aneq1d @ Lsyl Teqeq1 h)))
		(theorem F fwC_ty ((G wff) (L J K M N I T class) (hj #"G -> J = K") (hm #"G -> M = N"))
			#"G -> (bk_ty L J M I T <-> bk_ty L K N I T)"
			'(oreqd
				(aneqd (Lsyl ordLtCongR hm)
					(!! exeqd i @ aneqd (Lsyl Teqeq2 hm) (fwC_resTy (fwC_node hj (La1i mEqId)))))
				(aneqd (noteqd (Lsyl ordLtCongR hm))
					(!! exeqd i @ aneqd (Lsyl Teqeq1 (Lsyl Taddeq1 hm))
						(fwC_nth (fwC_sig hj) (La1i mEqId) (La1i mEqId))))))
		(theorem F fwC_tyEnv
			((G wff) (L J K M N class) (g h set) (hj #"G -> J = K") (hm #"G -> M = N") (hg #"G -> g =s h"))
			#"G -> (bk_tyEnv L J M g <-> bk_tyEnv L K N h)"
			'(!! aleqd i @ imeqd (Lsyl lit_belowLen (Taddeqd (fwC_k hj) hm)) @ !! exeqd x @ aneqd
				(fwC_nth (Lsyl (bi2i mSetEq) hg) (La1i mEqId) (La1i mEqId)) @ !! exeqd t @ aneq1d @ fwC_ty
				hj hm))
		(theorem F fwC_regEnv
			((G wff) (L J K M N class) (g h r set) (hj #"G -> J = K") (hm #"G -> M = N") (hg #"G -> g =s h"))
			#"G -> (bk_regEnv L J M g r <-> bk_regEnv L K N h r)"
			'(!! aleqd i @ !! aleqd x @ !! aleqd s @ imeqd (Lsyl lit_belowLen (Taddeqd (fwC_k hj) hm)) @
				imeqd (fwC_nth (Lsyl (bi2i mSetEq) hg) (La1i mEqId) (La1i mEqId)) @ imeqd
				(Lsyl Teqeq2 (Taddeqd (fwC_k hj) hm)) @ imeq1d @ !! exeqd t @ aneq1d @ fwC_ty hj hm))
		(theorem F fwC_out ((G wff) (P class) (s u o set) (h #"G -> s =s u"))
			#"G -> (ir_out word_V P s o <-> ir_out word_V P u o)"
			'(!! exeqd d @ aneq1d @ Lsyl reachCongL h))
		(theorem F fwC_srcAt
			((G wff) (L class) (c0 set) (J K T U class) (g h s u set) (hj #"G -> J = K") (ht #"G -> T = U")
				(hg #"G -> g =s h") (hs #"G -> s =s u"))
			#"G -> (bk_srcAt L c0 J T g s <-> bk_srcAt L c0 K U h u)"
			'(!! exeqd v @ !! exeqd e @ !! exeqd c @ !! exeqd S @ !! exeqd b @ !! exeqd s0 @ !! exeqd w @
				aneqd (aneq1d @ aneq1d @ Lsyl Teqeq2 @ fwC_bv hj) @ aneqd
				(aneqd (aneq1d @ Lsyl Teqeq2 @ fwC_sig hj) (aneq1d @ Lsyl Teqeq2 @ fwC_body hj)) @ aneq2d
				@ aneqd
				(!! exeqd z @ !! exeqd n @ !! exeqd t @ aneq2d @ aneqd (Lsyl Teqeq2 ht)
					(bitrd (Lsyl sem_stCg hg) (Lsyl sem_stCs hs))) (!! aleqd o @ imeq1d @ fwC_out hs)))
		(theorem F fwC_addrEnv
			((G wff) (L J K M N class) (g h set) (hj #"G -> J = K") (hm #"G -> M = N") (hg #"G -> g =s h"))
			#"G -> (bk_addrEnv L J M g <-> bk_addrEnv L K N h)"
			'(!! aleqd i @ !! aleqd n @ !! aleqd v @ !! aleqd s @ !! aleqd k @ imeq2d @ imeqd
				(Lsyl Teqeq2 hm) @ imeqd (Lsyl Teqeq1 (fwC_node hj (La1i mEqId)))
				(fwC_nth (Lsyl (bi2i mSetEq) hg) (La1i mEqId) (La1i mEqId))))
		(theorem F fwC_env
			((G wff) (L class) (c0 set) (J K M N T U class) (g h s u set) (hj #"G -> J = K")
				(hm #"G -> M = N") (ht #"G -> T = U") (hg #"G -> g =s h") (hs #"G -> s =s u"))
			#"G -> (bk_env L c0 J M T g s <-> bk_env L c0 K N U h u)"
			'(aneqd (fwC_srcAt hj ht hg hs) (aneqd (fwC_tyEnv hj hm hg) (fwC_addrEnv hj hm hg))))
		(theorem F fwC_ph ((G wff) (L class) (c0 set) (K N class) (r set) (h #"G -> K = N"))
			#"G -> (bk_ph L c0 K r <-> bk_ph L c0 N r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(!! exeqd j @ !! exeqd m @ !! exeqd q @ aneq1d @ aneq1d @ Lsyl Teqeq1 h)))
		# Registers sit above `A < 5`
		(theorem F fw_regAbove ((A S class) (n #"pNat A") (l #"paLT A (Tb1 u2)"))
			#"pNat S -> paLT A (bk_reg S)"
			'(Lmpd (word_leI Lid (La1i mEqId)) (La1i (wrW_ltLe n l))))
		# Numerals of the two libraries
		(theorem F bk_mzcz () #"mz = cz"
			'mEqId)
		(theorem F bk_u1c1 () #"u1 = c1"
			'(Teqtr (Teqcom wrW_s0) mEqId))
		# Value registers are GPRs 5 .. 15, distinct, none of rax, rcx, RFLAGS
		(theorem F bk_regRange ((S class))
			#"pNat S -> paLT S (Tb1 (Tb1 (Tb0 u1))) -> pNat (bk_reg S) /\ paLT (bk_reg S) u10"
			`(exp @ iand (sylc pAddNat (La1i ,(fwNat 5)) anl)
				(mpbid (La1i (ordLtCongR ,(fwAdd 5 11))) (Lmpd anr (sylc wrW_ltAddL anl (La1i ,(fwNat 5)))))))
		(theorem F bk_regInj ((S T class)) #"pNat S -> pNat T -> bk_reg S = bk_reg T -> S = T"
			`(exp @ Lmpd (La1i ,(fwNat 5)) (sylc word_cancel anl anr)))
		(theorem F bk_regNeRcx ((S class)) #"pNat S -> ~ bk_reg S = x_rcx"
			`(fw_ltNe2 (La1i ,(fwNat 1)) (fw_regAbove ,(fwNat 1) ,(fwLt 1 5))))
		(theorem F bk_regNeRax ((S class)) #"pNat S -> ~ bk_reg S = x_rax"
			`(fw_ltNe2 (La1i pZeroNat) (fw_regAbove pZeroNat ,(fwLt 0 5))))
		(theorem F bk_regNeFlags ((S class)) #"pNat S -> paLT S (Tb1 (Tb1 (Tb0 u1))) -> ~ bk_reg S = x_flags"
			'(exp @ fw_ltNe (Lsyl anl (imp bk_regRange)) (Lsyl anr (imp bk_regRange))))
		(theorem F bk_gprDistinct ()
			#"(~ x_rcx = x_rdi /\ ~ x_rax = x_rdi) /\ (~ x_rax = x_rcx /\ ~ x_rcx = x_flags)"
			`(iani (iani (lit_lessNe ,(fwNat 1) ,(fwLt 1 7)) (lit_lessNe pZeroNat ,(fwLt 0 7)))
				(iani (lit_lessNe pZeroNat ,(fwLt 0 1)) (lit_lessNe ,(fwNat 1) ,(fwLt 1 16)))))
		# Sums and numerals at a non-natural set are empty
		(theorem F fwC_num ((G wff) (A B class) (h #"G -> A = B")) #"G -> bk_num A = bk_num B"
			'(!! mAbsCond aux1 @ !! exeqd z @ !! exeqd n @ !! exeqd v @ aneq1d @ aneq2d @ Lsyl Teqeq2 h))
		(theorem F fw_addMemFin ((A class) (b x set)) #"x ec. pAdd A b -> finiteNat b"
			`(Lsyl
				(!! eex a @ !! eex d @ !! eex c @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) ,(fwP 'l 'l 'r)))
					(Lsyl fw_foldFin ,(fwP 'l 'r))) (bi1i opsBit)))
		(theorem F fw_addInf ((A class) (b set)) #"~ finiteNat b -> pAdd A b = mz"
			'(!! iald x @ binthd (mtd Lid (La1i fw_addMemFin)) (La1i mNoBits)))
		(theorem F fw_numMemFin ((b y set)) #"y ec. bk_num b -> finiteNat b"
			`(Lsyl
				(!! eex z @ !! eex n @ !! eex v @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) ,(fwP 'l 'r)))
					(Lsyl fw_foldFin ,(fwP 'r 'l)))
				(bi1i (!! mBeta w @ !! exeqd z @ !! exeqd n @ !! exeqd v @ aneq2d @ aneq2d elemEq))))
		(theorem F fw_numInf ((b set)) #"~ finiteNat b -> bk_num b = cz"
			'(!! iald x @ binthd (mtd Lid (La1i fw_numMemFin)) (La1i mNoBits)))
		(theorem F fw_add1 ((G wff) (A class) (h #"G -> pNat A")) #"G -> pAdd A u1 = ms A"
			'(mEqTrd (Taddeq2d (La1i (Teqcom wrW_s0))) (Dadd12 h)))
		(theorem F fw_cancelR1 ((A B N class))
			#"pNat A -> pNat B -> pNat N -> pAdd (pAdd A N) u1 = pAdd (pAdd B N) u1 -> A = B"
			(let* ((nA (fwP 'l 'l 'l)) (nB (fwP 'l 'l 'r)) (nN (fwP 'l 'r)))
				(let* ((nAN `(sylc pAddNat ,nA ,nN)) (nBN `(sylc pAddNat ,nB ,nN)))
					`(exp
						(exp
							(exp
								(wrLe_cancelD ,nA ,nB ,nN (mEqTrd (Daddcom ,nN ,nA) (mEqTrd (mpbid (sylc pPeano2 ,nAN ,nBN) (mEqTrd (opsSym (fw_add1 ,nAN)) (mEqTrd anr (fw_add1 ,nBN)))) (Daddcom ,nB ,nN))))))))))
		# A description that names `A`, or names nothing while `A` is zero
		(theorem F fw_theOr ((C A class) (bound x set))
			#"pNat A -> pEl A C -> (A = mz \/ pEqs C (pAb x (x = A))) -> pThe C = A"
			(mm1-proof
				(let*
					((nA (fwP 'l 'l 'l 'l 'l 'l)) (el (fwP 'l 'l 'l 'l 'l 'r)) (pq (fwP 'l 'r))
						(fa (fwP 'r 'l)) (aA (fwP 'r 'r)))
					(let* ((ay `(mpbid (sylc bEvalSingle ,pq ,fa) (mpbird (Lsyl bEl1 ,aA) ,el))))
						(let* ((yA `(mEqTrd (opsSym ,ay) ,aA)))
							(let*
								((all `(!! iald y (exp (mtd (Lsyl anr anl) (exp (!! opsUseNat a ,(fwP 'l 'l 'l 'l 'l) (mpbid (!! aleqd z (imeq2d (bieq2d (Lsyl bSingleCong ,yA)))) ,pq))))))))
								(refine `(exp (eord (exp (casesd (exp (sylc (!! pTheid aux2) ,(fwP 'l 'l 'l) anr)) (exp (mEqTrd (Lsyl (!! pThe0 aux1) (Lsyl notnot1 ,all)) (opsSym ,(fwP 'l 'r)))))) (exp (sylc pTheid (Lsyl anl anl) anr)))))))))))
		(theorem F fwO_at ((K M X class) (y set) (bound s n set))
			#"y ec. pAb s (E. n (X = bk_num n /\ pAdd (pAdd s n) u1 = pAdd K M)) <-> finiteNat y /\ E. n (X = bk_num n /\ pAdd (pAdd y n) u1 = pAdd K M)"
			'(!! mBeta s @ aneqd bFin @ !! exeqd n @ aneq2d @ Lsyl Teqeq1 @ Lsyl Taddeq1 @ Lsyl Taddeq1 @ bi2i
				mSetEq))
		# A natural `y` with a numeral at `y` in the slot description is the slot `s`, unless `s` is zero
		(theorem F fwO_uniq ((K M X class) (s n y set) (bound n2 set))
			#"pNat K -> pNat M -> X = bk_num n -> pNat n -> pAdd (pAdd s n) u1 = pAdd K M -> ~ s = mz -> finiteNat y -> E. n2 (X = bk_num n2 /\ pAdd (pAdd y n2) u1 = pAdd K M) -> y = s"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l l) 7 k))) (eX2 (fwP 'l 'r 'l)) (eY (fwP 'l 'r 'r)))
					(let*
						((ns
								`(Lsyl indNatCv ,(fwApp 'fw_slotFin `(Lsyl lit_fin ,(h 4)) (h 5) `(sylc pAddNat ,(h 1) ,(h 2))))))
						(let*
							((n2n (fwApp 'bk_numInj '(Lsyl indNatCv anr) (h 4) `(mEqTrd (opsSym ,eX2) ,(h 3))))
								(n0 (fwApp 'bk_numInj (h 4) '(La1i pZeroNat) `(mEqTrd (opsSym ,(h 3)) (mEqTrd ,eX2 (mEqTrd (Lsyl fw_numInf anr) (La1i (Teqcom bk_numZero))))))))
							(let*
								((fin (fwApp 'fw_cancelR1 `(Lsyl indNatCv ,(h 7)) ns (h 4) `(mEqTrd (Lsyl Taddeq1 (Taddeq2d (opsSym ,n2n))) (mEqTrd ,eY (opsSym ,(h 5)))))) (inf `(sylc absurd ,(h 6) ,(fwApp 'fw_cancelR1 ns '(La1i pZeroNat) '(La1i pZeroNat) `(mEqTrd (Lsyl Taddeq1 (Taddeq2d (opsSym ,n0))) (mEqTrd ,(h 5) (mEqTrd (opsSym ,eY) (mEqTrd (Lsyl Taddeq1 (Lsyl fw_addInf anr)) (Lsyl Taddeq1 (opsSym (Dadd02 (La1i pZeroNat))))))))))))
								(refine (fwExps 7 (fwElim '(n2) `(casesd (exp ,fin) (exp ,inf)))))))))))
		(theorem F bk_regOfSlot ((K M X class) (s n set))
			#"pNat K -> pNat M -> X = bk_num n -> pNat n -> pAdd (pAdd s n) u1 = pAdd K M -> bk_regOf K M X = bk_reg s"
			(mm1-proof
				(let* ((g (lambda (pre k) (fwQ pre 5 k))))
					(let*
						((fs
								(fwApp 'fw_slotFin `(Lsyl lit_fin ,(g '() 4)) (g '() 5) `(sylc pAddNat ,(g '() 1) ,(g '() 2))))
							(exs
								`(! put n2 n _ _ (exp (iand (mEqTrd (Lsyl ,(g '() 3) anr) (fwC_num (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)))) (mEqTrd (Lsyl Taddeq1 (Taddeq2d (Lsyl (bi2i mSetEq) anl))) (Lsyl ,(g '() 5) anr)))))))
						(let*
							((el `(mpbird (syl5bb bElCv (La1i fwO_at)) (iand ,fs ,exs)))
								(key1 `(exp ,(fwApp 'fwO_uniq (g '(l l l) 1) (g '(l l l) 2) (g '(l l l) 3) (g '(l l l) 4) (g '(l l l) 5) (fwP 'l 'l 'r) (fwP 'r 'l) (fwP 'r 'r))))
								(key2 `(exp (iand (Lsyl anr anl) (mpbird (!! exeqd n2 (aneq2d (Lsyl Teqeq1 (Lsyl Taddeq1 (Lsyl Taddeq1 anr))))) (Lsyl ,exs ,(fwP 'l 'l 'l)))))))
							(let*
								((dis `(exp (!! iald y (exp (bitr4d (syl5bb bElCv (syl5bb fwO_at (ibid ,key1 ,key2))) (Lsyl bSingleAt anr)))))))
								(with-dummies (aux1 aux2) (fwExps 5 `(Lsyl Taddeq2 ,(fwApp 'fw_theOr `(Lsyl indNatCv ,fs) el dis))))))))))
		# Static types at the next node: index 0 is the new result, index `i + 1` the old index `i`
		(theorem F fw_resNat ((L J I T class)) #"bk_resTy (bk_node L J I) T -> pNat I"
			(with-dummies (aux1 aux2 aux3) '(!! eex f @ !! eex a @ !! eex k @ Lsyl fw_nodeOpNat anl)))
		(theorem F bk_tyShift ((L J M I T class))
			#"pNat M -> pNat I -> (bk_ty L J (ms M) (ms I) T <-> bk_ty L J M I T)"
			(mm1-proof
				(let*
					((lt '(sylc ordSucc anr anl)) (ni '(Lsyl fw_resNat anr)) (nX `(sylc pAddNat ,ni anlr))
						(e1
							`(bitr4d
								(bitrd (Lsyl Teqeq1 (mEqTrd (fw_add1 (sylc pAddNat ,ni (Lsyl pSuccNat anlr))) (Tsuceqd (sylc pAddS ,ni anlr)))) (sylc pPeano2 (Lsyl pSuccNat ,nX) anll))
								(Lsyl Teqeq1 (fw_add1 ,nX)))) (nj '(Lsyl fw_nthNat anr))
						(e2
							`(bitrd
								(Lsyl Teqeq1 (mEqTrd (Daddcom (Lsyl pSuccNat anll) ,nj) (mEqTrd (sylc pAddS ,nj anll) (Tsuceqd (Daddcom ,nj anll)))))
								(sylc pPeano2 (sylc pAddNat anll ,nj) anlr))))
					(refine
						`(exp
							(oreqd (aneqd ,lt (!! exeqd i (aneq1da ,e1)))
								(aneqd (noteqd ,lt) (!! exeqd i (aneq1da ,e2)))))))))
		(theorem F fw_zLtS ((M class)) #"pNat M -> paLT mz (ms M)"
			'(Lmpd (word_leI Lid (Dadd11 Lid)) (La1i (wrW_ltLe pZeroNat (ordLtSuccSelf pZeroNat)))))
		(theorem F fwT_top1 ((L J M T class) (bound i set))
			#"pNat M -> E. i (pAdd (pAdd i mz) u1 = ms M /\ bk_resTy (bk_node L J i) T) -> bk_resTy (bk_node L J M) T"
			(fwElim '(i)
				'(mpbid
					(fwC_resTy
						(fwC_node (La1i mEqId)
							(mpbid (sylc pPeano2 (Lsyl fw_resNat anrr) anl)
								(mEqTrd (opsSym (mEqTrd (Lsyl Taddeq1 (Dadd02 (Lsyl fw_resNat anrr))) (fw_add1 (Lsyl fw_resNat anrr)))) anrl))))
					anrr)))
		(def F local fwTopEx ((L J M T class) (dummy i set)) wff
			#"E. i (pAdd (pAdd i mz) u1 = ms M /\ bk_resTy (bk_node L J i) T)")
		(theorem F fwT_top2 ((L J M T class)) #"pNat M -> bk_resTy (bk_node L J M) T -> fwTopEx L J M T"
			'(exp @ !! opsUseNat i anl @ Lsyl (!! iex i) @ iand
				(mEqTrd
					(mEqTrd (Lsyl Taddeq1 @ Dadd02 @ Lsyl indNatCv anrl) (fw_add1 @ Lsyl indNatCv anrl))
					(Tsuceqd anrr)) (mpbird (fwC_resTy @ fwC_node (La1i mEqId) anrr) anlr)))
		(theorem F bk_tyTop ((L J M T class))
			#"pNat M -> (bk_ty L J (ms M) mz T <-> bk_resTy (bk_node L J M) T)"
			(with-dummies (aux1 aux2)
				'(ibid
					(eord (exp @ Lmpd anrr (Lsyl fwT_top1 anl))
						(exp @ sylc absurd (Lsyl anl anr) (Lsyl fw_zLtS anl)))
					(exp @ orld @ iand (Lsyl fw_zLtS anl) (imp fwT_top2)))))
		# Result types are functional: operation kinds by head
		(theorem F fwR_clash ((F1 X F2 Y class) (P wff) (ne #"~ X = Y")) #"F1 = X -> F2 = Y -> F1 = F2 -> P"
			'(exp @ exp @ Lsyl (absurd ne) (sylc ir_eqtr (Lsyl ir_eqcom anll) (sylc ir_eqtr anr anlr))))
		(define fwPS '(ir_pairIsSet ir_setIsSet ir_setIsSet))
		(define (fwNe1 sa sb sc sd ne) `(ir_pairNe1 ,sa ,sb ,sc ,sd ,ne))
		(define (fwCl ne) `(fwR_clash ,ne))
		(define (fwEx1 v h) `(!! eex ,v ,h))
		(define (fwEx2 v h) `(Lcom12 (!! eex ,v (Lcom12 ,h))))
		(def F local fwK1 ((F class) (dummy l set)) wff #"E. l F = ir_fConst1 l \/ F = ir_fEq64")
		(def F local fwK2 ((F class) (dummy l set)) wff
			#"E. l F = ir_fConst64 l \/ (F = ir_fAdd64 \/ F = ir_fSub64)")
		(def F local fwK3 ((F T class) (dummy s v set)) wff #"E. v E. s (F = ir_fAddr v s /\ T = ir_tCode s)")
		(theorem F fwR_12 ((F1 F2 class) (P wff)) #"fwK1 F1 -> fwK2 F2 -> F1 = F2 -> P"
			(mm1-proof
				(let*
					((c64 (fwNe1 'ir_czIsSet 'ir_setIsSet 'ir_n1IsSet 'ir_setIsSet 'ir_czNeS))
						(cad (fwNe1 'ir_czIsSet 'ir_setIsSet 'ir_n3IsSet 'ir_czIsSet 'ir_czNeS))
						(csb (fwNe1 'ir_czIsSet 'ir_setIsSet 'ir_n4IsSet 'ir_czIsSet 'ir_czNeS))
						(e64 (fwNe1 'ir_n2IsSet 'ir_czIsSet 'ir_n1IsSet 'ir_setIsSet (ir_numNe 2 1)))
						(ead (fwNe1 'ir_n2IsSet 'ir_czIsSet 'ir_n3IsSet 'ir_czIsSet (ir_numNe 2 3)))
						(esb (fwNe1 'ir_n2IsSet 'ir_czIsSet 'ir_n4IsSet 'ir_czIsSet (ir_numNe 2 4))))
					(refine
						`(eori ,(fwEx1 'l `(eord ,(fwEx2 'm (fwCl c64)) (eord ,(fwCl cad) ,(fwCl csb))))
							(eord ,(fwEx2 'm (fwCl e64)) (eord ,(fwCl ead) ,(fwCl esb))))))))
		(theorem F fwR_13 ((F1 F2 T class) (P wff)) #"fwK1 F1 -> fwK3 F2 T -> F1 = F2 -> P"
			(mm1-proof
				(let*
					((ca (fwNe1 'ir_czIsSet 'ir_setIsSet 'ir_n8IsSet fwPS 'ir_czNeS))
						(ea (fwNe1 'ir_n2IsSet 'ir_czIsSet 'ir_n8IsSet fwPS (ir_numNe 2 8))))
					(refine
						`(eori ,(fwEx1 'l (fwEx2 'v (fwEx2 's `(syl5 anl ,(fwCl ca)))))
							,(fwEx2 'v (fwEx2 's `(syl5 anl ,(fwCl ea)))))))))
		(theorem F fwR_23 ((F1 F2 T class) (P wff)) #"fwK2 F1 -> fwK3 F2 T -> F1 = F2 -> P"
			(mm1-proof
				(let*
					((ca (fwNe1 'ir_n1IsSet 'ir_setIsSet 'ir_n8IsSet fwPS (ir_numNe 1 8)))
						(aa (fwNe1 'ir_n3IsSet 'ir_czIsSet 'ir_n8IsSet fwPS (ir_numNe 3 8)))
						(sa (fwNe1 'ir_n4IsSet 'ir_czIsSet 'ir_n8IsSet fwPS (ir_numNe 4 8))))
					(refine
						`(eori ,(fwEx1 'l (fwEx2 'v (fwEx2 's `(syl5 anl ,(fwCl ca)))))
							(eori ,(fwEx2 'v (fwEx2 's `(syl5 anl ,(fwCl aa))))
								,(fwEx2 'v (fwEx2 's `(syl5 anl ,(fwCl sa))))))))))
		(theorem F fwR_33 ((F1 F2 T U class)) #"fwK3 F1 T -> fwK3 F2 U -> F1 = F2 -> T = U"
			(fwEexs '(v s)
				(fwElim '(w t)
					`(exp
						(mEqTrd ,(fwP 'l 'l 'r)
							(mEqTrd (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) (Lsyl anr (Lsyl ir_pairInj (Lsyl anr (Lsyl (ir_pairInjC ir_n8IsSet ,fwPS ir_n8IsSet ,fwPS) (sylc ir_eqtr (Lsyl ir_eqcom ,(fwP 'l 'l 'l)) (sylc ir_eqtr anr ,(fwP 'l 'r 'l))))))))) (opsSym ,(fwP 'l 'r 'r))))))))
		# The kind of an operation and its result type
		(theorem F fwR_kind ((F T class) (bound l v s set))
			#"(E. l F = ir_fConst1 l /\ T = ir_tWord ir_w1) \/ (E. l F = ir_fConst64 l /\ T = ir_tWord ir_w64) \/ (F = ir_fEq64 /\ T = ir_tWord ir_w1) \/ ((F = ir_fAdd64 \/ F = ir_fSub64) /\ T = ir_tWord ir_w64) \/ E. v E. s (F = ir_fAddr v s /\ T = ir_tCode s) -> (fwK1 F /\ T = ir_tWord ir_w1) \/ ((fwK2 F /\ T = ir_tWord ir_w64) \/ fwK3 F T)"
			(with-dummies (aux1 aux2)
				'(eori
					(eori
						(eori (eori (orld @ iand (Lsyl orl anl) anr) (orrd @ orld @ iand (Lsyl orl anl) anr))
							(orld @ iand (Lsyl orr anl) anr)) (orrd @ orld @ iand (Lsyl orr anl) anr))
					(orrd orr))))
		(theorem F fwR_bodyK ((F1 F2 T U class))
			#"(fwK1 F1 /\ T = ir_tWord ir_w1) \/ ((fwK2 F1 /\ T = ir_tWord ir_w64) \/ fwK3 F1 T) -> (fwK1 F2 /\ U = ir_tWord ir_w1) \/ ((fwK2 F2 /\ U = ir_tWord ir_w64) \/ fwK3 F2 U) -> F1 = F2 -> T = U"
			(let*
				((same `(exp (exp (mEqTrd ,(fwP 'l 'l 'r) (opsSym ,(fwP 'l 'r 'r))))))
					(sw (lambda (th a b) `(exp (exp (Lmpd (Lsyl ir_eqcom anr) (Lmpd ,a (Lsyl ,th ,b))))))))
				`(eori (eord ,same (eord (Lsyl (syl5 anl fwR_12) anl) (Lsyl fwR_13 anl)))
					(eori (eord ,(sw 'fwR_12 (fwP 'l 'l 'l) (fwP 'l 'r 'l)) (eord ,same (Lsyl fwR_23 anl)))
						(eord ,(sw 'fwR_13 (fwP 'l 'l) (fwP 'l 'r 'l))
							(eord ,(sw 'fwR_23 (fwP 'l 'l) (fwP 'l 'r 'l))
								(exp (exp (Lmpd anr (Lmpd ,(fwP 'l 'r) (Lsyl fwR_33 ,(fwP 'l 'l))))))))))))
		(theorem F fwR_body ((F1 F2 T U class) (bound l v s set))
			#"((E. l F1 = ir_fConst1 l /\ T = ir_tWord ir_w1) \/ (E. l F1 = ir_fConst64 l /\ T = ir_tWord ir_w64) \/ (F1 = ir_fEq64 /\ T = ir_tWord ir_w1) \/ ((F1 = ir_fAdd64 \/ F1 = ir_fSub64) /\ T = ir_tWord ir_w64) \/ E. v E. s (F1 = ir_fAddr v s /\ T = ir_tCode s)) -> ((E. l F2 = ir_fConst1 l /\ U = ir_tWord ir_w1) \/ (E. l F2 = ir_fConst64 l /\ U = ir_tWord ir_w64) \/ (F2 = ir_fEq64 /\ U = ir_tWord ir_w1) \/ ((F2 = ir_fAdd64 \/ F2 = ir_fSub64) /\ U = ir_tWord ir_w64) \/ E. v E. s (F2 = ir_fAddr v s /\ U = ir_tCode s)) -> F1 = F2 -> T = U"
			'(syl5 fwR_kind (Lsyl fwR_bodyK fwR_kind)))
		(theorem F fw_resFun ((X T U class)) #"bk_resTy X T -> bk_resTy X U -> T = U"
			(mm1-proof
				(let* ((s1 `(ir_pairIsSet ir_setIsSet ,fwPS)))
					(with-dummies (aux1 aux2 aux3)
						(fwEexs '(f a k)
							(fwElim '(f2 a2 k2)
								`(Lmpd (Lsyl anl (Lsyl (ir_pairInjC ir_setIsSet ,fwPS ir_setIsSet ,fwPS) (Lsyl anr (Lsyl (ir_pairInjC ir_czIsSet ,s1 ir_czIsSet ,s1) (sylc ir_eqtr (Lsyl ir_eqcom ,(fwP 'l 'l)) ,(fwP 'r 'l)))))) (Lmpd ,(fwP 'r 'r) (Lsyl fwR_body ,(fwP 'l 'r))))))))))
		(theorem F fwT_res ((L J M I T U class) (bound i j set))
			#"pNat I -> E. i (pAdd (pAdd i I) u1 = M /\ bk_resTy (bk_node L J i) T) -> E. j (pAdd (pAdd j I) u1 = M /\ bk_resTy (bk_node L J j) U) -> T = U"
			(mm1-proof
				(let*
					((ni `(Lsyl fw_resNat ,(fwP 'l 'r 'r))) (nj `(Lsyl fw_resNat ,(fwP 'r 'r)))
						(nI (fwP 'l 'l))
						(eqI
							`(mEqTrd (opsSym (fw_add1 (sylc pAddNat ,ni ,nI)))
								(mEqTrd ,(fwP 'l 'r 'l) (mEqTrd (opsSym ,(fwP 'r 'l)) (fw_add1 (sylc pAddNat ,nj ,nI))))))
						(eq2 `(mpbid (sylc pPeano2 (sylc pAddNat ,ni ,nI) (sylc pAddNat ,nj ,nI)) ,eqI))
						(eq3 `(mEqTrd (Daddcom ,nI ,ni) (mEqTrd ,eq2 (Daddcom ,nj ,nI))))
						(ij `(Lmpd ,eq3 (Lmpd ,nI (sylc word_cancel ,ni ,nj)))))
					(refine
						(fwElim '(i)
							(fwElim '(j)
								`(sylc fw_resFun ,(fwP 'l 'r 'r) (mpbird (fwC_resTy (fwC_node (La1i mEqId) ,ij)) ,(fwP 'r 'r)))))))))
		(theorem F fwT_par ((L J M I T U class) (bound i j set))
			#"pNat M -> E. i (pAdd M i = I /\ bk_nth (bk_sig L J) i T) -> E. j (pAdd M j = I /\ bk_nth (bk_sig L J) j U) -> T = U"
			(mm1-proof
				(let*
					((ni `(Lsyl fw_nthNat ,(fwP 'l 'r 'r))) (nj `(Lsyl fw_nthNat ,(fwP 'r 'r)))
						(nM (fwP 'l 'l))
						(ij
							`(Lmpd (mEqTrd ,(fwP 'l 'r 'l) (opsSym ,(fwP 'r 'l)))
								(Lmpd ,nM (sylc word_cancel ,ni ,nj)))))
					(refine
						(fwElim '(i)
							(fwElim '(j)
								`(sylc bk_nthFun ,(fwP 'l 'r 'r) (mpbird (fwC_nth (La1i mEqId) ,ij (La1i mEqId)) ,(fwP 'r 'r)))))))))
		(theorem F bk_tyFun ((L J M I T U class))
			#"pNat M -> pNat I -> bk_ty L J M I T -> bk_ty L J M I U -> T = U"
			`(exp @ eord
				(exp @ eord
					(exp @ Lmpd ,(fwP 'r 'r) @ Lmpd ,(fwP 'l 'r 'r) @ Lsyl (!! fwT_res aux2 aux1) ,(fwP 'l 'l 'r))
					(exp @ sylc absurd ,(fwP 'r 'l) ,(fwP 'l 'r 'l)))
				(exp @ eord (exp @ sylc absurd ,(fwP 'l 'r 'l) ,(fwP 'r 'l))
					(exp @ Lmpd ,(fwP 'r 'r) @ Lmpd ,(fwP 'l 'r 'r) @ Lsyl (!! fwT_par _ aux3) ,(fwP 'l 'l 'l)))))
		# Word subtraction has one result
		(theorem F bk_subUniq ((B C D class))
			#"x_word C -> x_word D -> a64_wrap (pAdd B C) = a64_wrap (pAdd B D) -> pNat B -> C = D"
			(mm1-proof
				(let*
					((nM '(La1i word_mod64Nat)) (nC `(Lsyl anl ,(fwP 'l 'l 'l)))
						(nD `(Lsyl anl ,(fwP 'l 'l 'r))) (lC `(Lsyl anr ,(fwP 'l 'l 'l)))
						(lD `(Lsyl anr ,(fwP 'l 'l 'r))) (nBC `(sylc pAddNat anr ,nC))
						(nBD `(sylc pAddNat anr ,nD)) (rC `(Lsyl anr (Lsyl a64_wrapRem ,nBC)))
						(nW `(Lsyl anl (Lsyl a64_wrapRem ,nBC)))
						(rD `(mpbird (Lsyl word_remCongR ,(fwP 'l 'r)) (Lsyl anr (Lsyl a64_wrapRem ,nBD))))
						(mm
							`(word_modTr ,nM ,nBC ,nW ,nBD (word_modSym (word_modRem ,nM ,nBC ,rC))
								(word_modRem ,nM ,nBD ,rD))))
					(let* ((nk '(Lsyl indNatCv (Lsyl anll anr))) (nl '(Lsyl indNatCv (Lsyl anlr anr))))
						(let* ((nkM `(sylc pMulNat ,nk ,nM)) (nlM `(sylc pMulNat ,nl ,nM)))
							(let*
								((e `(wrLe_cancelD (sylc pAddNat ,nkM (anwl ,nC)) (sylc pAddNat ,nlM (anwl ,nD)) (anwl anr) (mEqTrd (opsSym (Daddlass ,nkM (anwl anr) (anwl ,nC))) (mEqTrd (Lsyl anr anr) (Daddlass ,nlM (anwl anr) (anwl ,nD)))))))
								(refine `(exp (exp (exp (!! word_modElim aux1 aux2 ,mm (word_uniqueD ,nM (anwl ,nC) (anwl ,nD) (Lmpd (anwl ,lC) (sylc word_remSmall ,nM (anwl ,nC))) (word_modToRem ,nM (anwl ,nC) (anwl ,nD) (anwl ,lD) (word_modI ,nk ,nl ,e))))))))))))))
		# `bk_srcAdv` with its existential parts folded, so the eliminated variables never occur in the context
		(def F local fwAll ((L class) (t g s t2 g2 set) (dummy n o s2 w z set)) wff
			#"A. w A. z A. n (zEmpty z -> zEmpty n -> ir_state z t g w n s -> E. s2 (ir_state z t2 g2 w n s2 /\ A. o (ir_out word_V (bk_prog L) s2 o -> ir_out word_V (bk_prog L) s o)))")
		(def F local fwEx ((L class) (c0 set) (J class) (t2 g2 set) (dummy s2 set)) wff
			#"E. s2 bk_srcAt L c0 J t2 g2 s2")
		(theorem F fwS_c ((L class) (c0 set) (J class) (t g s t2 g2 set) (bound v e c S b s0 tt w z n o set))
			#"(zEmpty z /\ zEmpty n) /\ (tt = t /\ ir_state z tt g w n s) -> ((v = bk_bv L J /\ zOp v e c) /\ yReach (bk_mach L) c0 c) -> ((S = bk_sig L J /\ ir_typed word_V (bk_prog L) e S) /\ (b = bk_body L J /\ ir_start b e s0)) -> ir_last e w -> A. o (ir_out word_V (bk_prog L) s o -> ir_out word_V (bk_prog L) s0 o) -> fwAll L t g s t2 g2 -> fwEx L c0 J t2 g2"
			(mm1-proof
				(let*
					((zz (fwP 'l 'l 'l 'l 'l 'l 'l 'l)) (zn (fwP 'l 'l 'l 'l 'l 'l 'l 'r))
						(hh
							'(exp
								(iand (Lsyl anl anr) (iand (Lsyl (bi2i mSetEq) anl) (mpbird (Lsyl sem_stCb anl) (Lsyl anr anr))))))
						(final
							`(Lsyl (!! iex q)
								,(fwIexs '(v e c S b s0 w) `(iand ,(fwP 'l 'l 'l 'l 'l 'r) (iand ,(fwP 'l 'l 'l 'l 'r) (iand ,(fwP 'l 'l 'l 'r) (iand ,(fwIexs '(z n) `(Lsyl (!! put tt ,hh) (iand (iand ,zz ,zn) ,(fwP 'r 'l)))) (sylc (al2imi imim1) ,(fwP 'r 'r) ,(fwP 'l 'l 'r))))))))))
					(refine
						`(exp
							(exp
								(exp (exp (exp (Lmpd (Lmpd (mpbid (Lsyl sem_stCb (Lsyl (bi1i mSetEq) ,(fwP 'l 'l 'l 'l 'l 'r 'l))) ,(fwP 'l 'l 'l 'l 'l 'r 'r)) (Lmpd ,(fwP 'l 'l 'l 'l 'l 'l 'r) (Lmpd ,(fwP 'l 'l 'l 'l 'l 'l 'l) (Lsyl (!! eal n) (Lsyl (!! eal z) (Lsyl (!! eal w) anr)))))) ,(fwElim '(q) final)))))))))))
		(theorem F fwS_c2 ((L class) (c0 set) (J class) (t g s t2 g2 set) (bound v e c S b s0 tt w z n o set))
			#"E. z E. n E. tt ((zEmpty z /\ zEmpty n) /\ (tt = t /\ ir_state z tt g w n s)) -> ((v = bk_bv L J /\ zOp v e c) /\ yReach (bk_mach L) c0 c) -> ((S = bk_sig L J /\ ir_typed word_V (bk_prog L) e S) /\ (b = bk_body L J /\ ir_start b e s0)) -> ir_last e w -> A. o (ir_out word_V (bk_prog L) s o -> ir_out word_V (bk_prog L) s0 o) -> fwAll L t g s t2 g2 -> fwEx L c0 J t2 g2"
			'(!! eex z @ !! eex n @ !! eex tt fwS_c))
		(theorem F fwS_main ((L class) (c0 set) (J class) (t g s t2 g2 set))
			#"bk_srcAt L c0 J t g s -> fwAll L t g s t2 g2 -> fwEx L c0 J t2 g2"
			(with-dummies (aux1 aux2 aux3 aux4)
				(fwEexs '(v e c S b s0 w)
					`(exp
						(Lmpd anr
							(Lmpd ,(fwP 'l 'r 'r 'r 'r)
								(Lmpd ,(fwP 'l 'r 'r 'l) (Lmpd ,(fwP 'l 'r 'l) (Lmpd ,(fwP 'l 'l) (Lsyl fwS_c2 ,(fwP 'l 'r 'r 'r 'l)))))))))))
		# Moving the source: a state transfer for every world keeps the source position
		(theorem F bk_srcAdv ((L class) (c0 set) (J class) (t g s t2 g2 set) (bound w z n s2 o set))
			#"bk_srcAt L c0 J t g s -> A. w A. z A. n (zEmpty z -> zEmpty n -> ir_state z t g w n s -> E. s2 (ir_state z t2 g2 w n s2 /\ A. o (ir_out word_V (bk_prog L) s2 o -> ir_out word_V (bk_prog L) s o))) -> E. s2 bk_srcAt L c0 J t2 g2 s2"
			'fwS_main)
		(theorem F fw_ltS ((A B class)) #"pNat A -> pNat B -> paLT A (ms B) -> paLT A B \/ A = B"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
				(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr) (exp @ orld @ ordSuccDown an3l anllr anr)))
		(theorem F fw_zOrPos ((A class)) #"pNat A -> A = mz \/ paLT mz A"
			'(Lmpd (sylc ordSuccBound (La1i pZeroNat) fw_zLtS) @ eord
				(exp @ orld @ opsSym @ mpbid (sylc pPeano2 (La1i pZeroNat) anl) anr)
				(exp @ orrd @ ordSuccDown (La1i pZeroNat) anl anr)))
		# The phase disjunction of `bk_ph`
		(def F local fwPH ((L class) (c0 set) (J M Q class) (r set) (dummy a1 a2 x x1 x2 set)) wff
			#"(bk_phOp L c0 J M Q r \/ bk_phExit L c0 J M Q r) \/ (bk_phJmp L c0 J M (bk_node L J M) mz Q r \/ (bk_phBr L c0 J M Q r \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ (bk_phJmp L c0 J M (ir_jmp x1 a1) u2 Q r \/ bk_phJmp L c0 J M (ir_jmp x2 a2) (pAdd u2 (bk_jsz a1)) Q r))))")
		(theorem F fwE_mk ((L class) (c0 set) (K class) (r set) (bound j m e set))
			#"K = bk_idx L j m mz -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> zEmpty e -> fwPH L c0 j m e r -> bk_ph L c0 K r"
			(mm1-proof
				(let* ((e0 `(Lsyl mZeroBridge ,(fwH 6 5))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(fwExps 6
							(fwIexs '(j m e)
								`(iand (iand (mEqTrd ,(fwH 6 1) (fwC_idx (La1i mEqId) (La1i mEqId) (opsSym ,e0))) (iand ,(fwH 6 3) (iand ,(fwH 6 4) (iand (Lsyl finiteZero ,(fwH 6 5)) (mpbird (Lsyl word_ltCongL ,e0) (Lsyl anr ,(fwApp 'bk_sizePos (fwH 6 2) (fwH 6 3) (fwH 6 4)))))))) ,(fwH 6 6))))))))
		(theorem F fwE_op ((L class) (c0 set) (K class) (r set) (bound j m g s f a k e set))
			#"K = bk_idx L j m mz -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> zEmpty e -> bk_node L j m = ir_op f a k -> bk_env L c0 j m (bk_node L j m) g s -> bk_regEnv L j m g r -> bk_ph L c0 K r"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				(fwExps 8
					(fwApp 'fwE_mk (fwH 8 1) (fwH 8 2) (fwH 8 3) (fwH 8 4) (fwH 8 5)
						`(orld
							(orld
								,(fwIexs '(f a k g s) `(iand (iand ,(fwH 8 6) ,(fwH 8 7)) (orld (iand (Lsyl mZeroBridge ,(fwH 8 5)) ,(fwH 8 8)))))))))))
		(theorem F fwE_exit ((L class) (c0 set) (K class) (r set) (bound j m g s x c e set))
			#"K = bk_idx L j m mz -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> zEmpty e -> bk_node L j m = ir_exit x -> ir_look g x c -> bk_env L c0 j m (bk_node L j m) g s -> bk_regEnv L j m g r -> bk_ph L c0 K r"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fwExps 9
					(fwApp 'fwE_mk (fwH 9 1) (fwH 9 2) (fwH 9 3) (fwH 9 4) (fwH 9 5)
						`(orld
							(orrd
								,(fwIexs '(x g s c) `(iand (iand ,(fwH 9 6) ,(fwH 9 8)) (iand ,(fwH 9 7) (orld (orld (iand (Lsyl mZeroBridge ,(fwH 9 5)) ,(fwH 9 9)))))))))))))
		(theorem F fwE_br ((L class) (c0 set) (K class) (r set) (bound j m g s x x1 a1 x2 a2 c e set))
			#"K = bk_idx L j m mz -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> zEmpty e -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> ir_look g x c -> bk_env L c0 j m (bk_node L j m) g s -> bk_regEnv L j m g r -> bk_ph L c0 K r"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fwExps 9
					(fwApp 'fwE_mk (fwH 9 1) (fwH 9 2) (fwH 9 3) (fwH 9 4) (fwH 9 5)
						`(orrd
							(orrd
								(orld ,(fwIexs '(x x1 a1 x2 a2 g s c) `(iand (iand ,(fwH 9 6) ,(fwH 9 8)) (iand (iand ,(fwH 9 7) ,(fwH 9 9)) (orld (Lsyl mZeroBridge ,(fwH 9 5)))))))))))))
		(theorem F fwE_jmp ((L class) (c0 set) (K class) (r set) (bound j m g s x a e e2 set))
			#"K = bk_idx L j m mz -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> zEmpty e -> zEmpty e2 -> bk_node L j m = ir_jmp x a -> bk_env L c0 j m (bk_node L j m) g s -> bk_regEnv L j m g r -> bk_ph L c0 K r"
			(mm1-proof
				(let*
					((e0 `(Lsyl mZeroBridge ,(fwH 9 5))) (f0 `(Lsyl mZeroBridge ,(fwH 9 6)))
						(z0 '(La1i (Tadd0 pZeroNat)))
						(vac
							(lambda (lt)
								`(!! iald i2 (!! iald y (!! iald u (exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr))) (mpbid (Lsyl ordLtCongR (Lsyl ,lt anl)) (Lsyl anr anr)))))))))
						(body
							(lambda (ph)
								`(orrd (orld ,(fwIexs '(x a g s) `(iand (iand ,(fwH 10 7) ,(fwH 10 8)) ,ph)))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(fwExps 9
							`(Lmpd (Lsyl fw_zOrPos (La1i pTheNat))
								(eord (exp ,(fwApp 'fwE_mk (fwH 10 1) (fwH 10 2) (fwH 10 3) (fwH 10 4) (fwH 10 5) (body `(orld (orrd (Lsyl (!! iex e2) (iand (iand (Lsyl indNatCv (Lsyl finiteZero ,(fwH 10 6))) (orrd (sylc ir_eqtr (Lsyl mZeroBridge ,(fwH 10 6)) (opsSym anr)))) (iand (mEqTrd (Lsyl mZeroBridge ,(fwH 10 5)) (opsSym (mEqTrd (Taddeq2d (mEqTrd (Taddeqd anr (Lsyl mZeroBridge ,(fwH 10 6))) ,z0)) ,z0))) ,(vac 'anr))))))))) (exp ,(fwApp 'fwE_mk (fwH 10 1) (fwH 10 2) (fwH 10 3) (fwH 10 4) (fwH 10 5) (body `(orld (orld (Lsyl (!! iex e2) (iand (iand (iand (Lsyl finiteZero ,(fwH 10 6)) (mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge ,(fwH 10 6))) anr)) (mEqTrd (Lsyl mZeroBridge ,(fwH 10 5)) (opsSym (mEqTrd (Taddeq2d (Lsyl mZeroBridge ,(fwH 10 6))) ,z0)))) (iand ,(fwH 10 9) ,(vac `(Lsyl mZeroBridge ,(fwH 10 6))))))))))))))))))
		(def F local fwLookEx ((g x set) (dummy c set)) wff #"E. c ir_look g x c")
		(theorem F fwE_look ((L J M class) (g x set) (T class))
			#"bk_tyEnv L J M g -> pNat (pAdd (bk_k L J) M) -> bk_arg L J M x T -> fwLookEx g x"
			(with-dummies (aux1)
				`(exp
					,(fwElim '(n)
						`(Lmpd
							(Lmpd (iand (sylc fw_ltFin ,(fwP 'r 'r 'l) ,(fwP 'l 'r)) ,(fwP 'r 'r 'l))
								(Lsyl (!! eal n) ,(fwP 'l 'l)))
							,(fwElim '(xv)
								`(Lsyl (!! iex xv) (mpbird ,(fwApp 'bk_lookNth `(Lsyl indNatCv (sylc fw_ltFin ,(fwP 'l 'r 'r 'l) ,(fwP 'l 'l 'r))) (fwP 'l 'r 'l)) ,(fwP 'r 'l)))))))))
		(theorem F fwE_brT ((L class) (c0 set) (K class) (r set) (bound j m g s x bb cc x1 a1 x2 a2 e set))
			#"K = bk_idx L j m mz -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> zEmpty e -> m = bk_n L j -> bk_env L c0 j m (bk_node L j m) g s -> bk_regEnv L j m g r -> bk_node L j (bk_n L j) = ir_br x bb cc -> bk_arg L j (bk_n L j) x (ir_tWord ir_w1) -> E. x1 E. a1 E. x2 E. a2 ((bb = ir_jmp x1 a1 /\ cc = ir_jmp x2 a2) /\ (bk_jmpOk L j (bk_n L j) x1 a1 /\ bk_jmpOk L j (bk_n L j) x2 a2)) -> bk_ph L c0 K r"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l) 10 k))) (hc (lambda (k) (fwQ '(l l) 10 k))))
					(with-dummies (aux1 aux2 aux3)
						(fwExps 10
							(fwElim '(x1 a1 x2 a2)
								`(Lmpd ,(fwApp 'fwE_look `(mpbid (fwC_tyEnv (La1i mEqId) ,(h 6) eqidd) (Lsyl anl (Lsyl anr ,(h 7)))) '(La1i (pAddNat pTheNat pTheNat)) (h 10)) ,(fwElim '(c) (fwApp 'fwE_br (hc 1) (hc 2) (hc 3) (hc 4) (hc 5) `(mEqTrd (fwC_node (La1i mEqId) ,(hc 6)) (mEqTrd ,(hc 9) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(fwP 'l 'r 'l 'l) ,(fwP 'l 'r 'l 'r)))))) 'anr (hc 7) (hc 8))))))))))
		# Entering a node at its first phase, all positions bound
		(theorem F fw_enterB ((L class) (c0 set) (K class) (r set) (bound j m g s set))
			#"K = bk_idx L j m mz -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_env L c0 j m (bk_node L j m) g s -> bk_regEnv L j m g r -> bk_ph L c0 K r"
			(mm1-proof
				(let*
					((p (lambda (pre k) (fwQ (fwCat pre '(l l)) 6 k)))
						(bo
							(lambda (pre)
								`(Lmpd ,(p pre 3) (Lsyl (!! eal j) (Lsyl anl (Lsyl anr ,(p pre 2)))))))
						(tye
							(lambda (pre)
								`(mpbid (fwC_tyEnv (La1i mEqId) ,(fwPl (fwCat pre '(r))) eqidd) (Lsyl anl (Lsyl anr ,(p (fwCat pre '(l)) 5))))))
						(nd (lambda (pre q) `(mEqTrd (fwC_node (La1i mEqId) ,(fwPl (fwCat pre '(r)))) ,q))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29)
						(fwExps 6
							`(!! opsUseZero e
								(!! opsUseZero e2 (Lmpd ,(fwApp 'fw_ltS `(Lsyl indNatCv (Lsyl anl ,(p '() 4))) '(La1i pTheNat) `(Lsyl anr ,(p '() 4))) (eord (exp (Lmpd (Lmpd (iand (Lsyl anl ,(p '(l) 4)) anr) (Lsyl (!! eal m) (Lsyl anl (Lsyl anr (Lsyl anr ,(bo '(l))))))) ,(fwElim '(f a k) (fwApp 'fwE_op (p '(l l) 1) (p '(l l) 2) (p '(l l) 3) (p '(l l) 4) (fwP 'l 'l 'l 'r) '(Lsyl anl anr) (p '(l l) 5) (p '(l l) 6))))) (exp (Lmpd (Lsyl anr (Lsyl anr (Lsyl anr ,(bo '(l))))) (eord (eord ,(fwElim '(x) `(Lmpd ,(fwApp 'fwE_look (tye '(l)) '(La1i (pAddNat pTheNat pTheNat)) '(Lsyl anr anr)) ,(fwElim '(c) (fwApp 'fwE_exit (p '(l l l) 1) (p '(l l l) 2) (p '(l l l) 3) (p '(l l l) 4) (fwP 'l 'l 'l 'l 'r) (nd '(l l) `(Lsyl anl ,(fwP 'l 'r))) 'anr (p '(l l l) 5) (p '(l l l) 6))))) ,(fwElim '(x a) (fwApp 'fwE_jmp (p '(l l) 1) (p '(l l) 2) (p '(l l) 3) (p '(l l) 4) (fwP 'l 'l 'l 'r) (fwP 'l 'l 'r) (nd '(l) '(Lsyl anl anr)) (p '(l l) 5) (p '(l l) 6)))) ,(fwElim '(x bb cc) (fwApp 'fwE_brT (p '(l l) 1) (p '(l l) 2) (p '(l l) 3) (p '(l l) 4) (fwP 'l 'l 'l 'r) (fwP 'l 'r) (p '(l l) 5) (p '(l l) 6) '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))))))))))))))))
		# Entering a node at class positions
		(theorem F fw_enterT ((L class) (c0 set) (J M class) (g s r set))
			#"bk_src L -> pNat J -> paLT J (bk_nb L) -> pNat M -> paLT M (ms (bk_n L J)) -> bk_env L c0 J M (bk_node L J M) g s -> bk_regEnv L J M g r -> bk_ph L c0 (bk_idx L J M mz) r"
			(mm1-proof
				(let*
					((h (lambda (k) (fwQ '(l l l l) 7 k))) (jj (fwP 'l 'l 'l 'r 'r)) (mm (fwP 'l 'l 'r 'r))
						(gg (fwP 'l 'r)) (ss 'anr))
					(refine
						(fwExps 7
							`(!! opsUseNat j ,(fwH 7 2)
								(!! opsUseNat m ,(fwQ '(l) 7 4) (!! opsUse g2 (La1i (! ax_6 g2 g)) (!! opsUse s2 (La1i (! ax_6 s2 s)) ,(fwApp 'fw_enterB `(fwC_idx (opsSym ,jj) (opsSym ,mm) (La1i mEqId)) (h 1) `(iand ,(fwP 'l 'l 'l 'r 'l) (mpbird (Lsyl word_ltCongL ,jj) ,(h 3))) `(iand ,(fwP 'l 'l 'r 'l) (mpbird (Lsyl word_ltCongL ,mm) (mpbird (Lsyl ordLtCongR (Tsuceqd (fwC_n ,jj))) ,(h 5)))) `(mpbid (fwC_env (opsSym ,jj) (opsSym ,mm) (fwC_node (opsSym ,jj) (opsSym ,mm)) (Lsyl eqcom ,gg) (Lsyl eqcom ,ss)) ,(h 6)) `(mpbid (fwC_regEnv (opsSym ,jj) (opsSym ,mm) (Lsyl eqcom ,gg)) ,(h 7))))))))))))
		# Entering node `m` of block `j` at its first phase
		(theorem F bk_enter ((L class) (c0 j m g s r set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_env L c0 j m (bk_node L j m) g s -> bk_regEnv L j m g r -> bk_ph L c0 (bk_idx L j m mz) r"
			(fwExps 5
				(fwApp 'fw_enterT (fwH 5 1) `(Lsyl indNatCv (Lsyl anl ,(fwH 5 2))) `(Lsyl anr ,(fwH 5 2))
					`(Lsyl indNatCv (Lsyl anl ,(fwH 5 3))) `(Lsyl anr ,(fwH 5 3)) (fwH 5 4) (fwH 5 5))))
		# Congruences of static types in the index and type positions
		(theorem F fwA_resT ((G wff) (X T U class) (h #"G -> T = U")) #"G -> (bk_resTy X T <-> bk_resTy X U)"
			(mm1-proof
				(let* ((te '(Lsyl Teqeq1 h)))
					(with-dummies (aux1)
						`(!! exeqd f
							(!! exeqd a
								(!! exeqd k (aneq2d (oreqd (oreqd (oreqd (oreqd (aneq2d ,te) (aneq2d ,te)) (aneq2d ,te)) (aneq2d ,te)) (!! exeqd v (!! exeqd s (aneq2d ,te))))))))))))
		(theorem F fwA_tyC ((G wff) (L J M N N2 T T2 class) (hn #"G -> N = N2") (ht #"G -> T = T2"))
			#"G -> (bk_ty L J M N T <-> bk_ty L J M N2 T2)"
			(mm1-proof
				(let* ((lt '(Lsyl word_ltCongL hn)))
					(refine
						`(oreqd
							(aneqd ,lt
								(!! exeqd i (aneqd (Lsyl Teqeq1 (Lsyl Taddeq1 (Taddeq2d hn))) (fwA_resT ht))))
							(aneqd (noteqd ,lt)
								(!! exeqd i (aneqd (Lsyl Teqeq2 hn) (fwC_nth (La1i mEqId) (La1i mEqId) ht)))))))))
		# Pushing a typed result keeps the typed environment
		(theorem F fwA_ty ((L class) (j m g x g2 t set))
			#"pNat m -> bk_tyEnv L j m g -> bk_resTy (bk_node L j m) t -> ir_val word_V (bk_prog L) t x -> zOp x g g2 -> bk_tyEnv L j (ms m) g2"
			(mm1-proof
				(let*
					((z (lambda (k) (fwQ '(r r l l) 5 k))) (z1 (lambda (k) (fwQ '(r l l) 5 k)))
						(p (lambda (k) (fwQ '(l l) 5 k))))
					(let* ((nd `(Lsyl indNatCv ,(fwP 'r 'l))) (nK '(La1i pTheNat)))
						(let*
							((zero `(! put y x _ _ (exp (iand (mpbird (fwC_nth (La1i mEqId) ,(fwP 'r 'r) (Lsyl (bi2i mSetEq) anl)) (Lsyl bk_nthZero ,(z1 5))) (! put u t _ _ (exp (iand (mpbird (fwA_tyC ,(fwP 'r 'r 'r) (Lsyl (bi2i mSetEq) anl)) (mpbird (Lsyl bk_tyTop ,(z 1)) ,(z 3))) (mpbird (sylc ir_valCong anl ,(fwP 'r 'l)) ,(z 4)))))))))
								(id `(mEqTrd (opsSym ,(fwP 'r 'r)) (Dadd11 ,nd))))
							(let*
								((lt `(mpbid (sylc ordSucc ,nd (sylc pAddNat ,nK ,(p 1))) (mpbid (Lsyl ordLtCongR (sylc pAddS ,nK ,(p 1))) (mpbid (Lsyl word_ltCongL ,id) (Lsyl anr ,(fwP 'l 'r)))))))
								(let* ((pos `(mpbird (!! exeqd y (aneqd (bitrd (fwC_nth (La1i mEqId) ,id (La1i mEqId)) (sylc bk_nthSucc ,nd ,(p 5))) (!! exeqd u (aneq1d (bitrd (fwA_tyC ,id (La1i mEqId)) (sylc bk_tyShift ,(p 1) ,nd)))))) (Lmpd (iand ,(fwP 'r 'l) ,lt) (Lsyl (!! eal d) ,(p 2)))))) (with-dummies (aux1 aux2) (fwExps 5 `(!! iald i (exp (Lmpd (Lsyl fw_zOrPos (Lsyl indNatCv (Lsyl anl anr))) (eord (exp ,zero) ,(fwElim '(d) pos))))))))))))))
		# Banks `r2` and `r` agree on the slots below `B`
		(def F local fwA_agree ((r r2 set) (B class) (dummy i set)) wff
			#"A. i (pNat i -> paLT i B -> x_reg r2 (bk_reg i) = x_reg r (bk_reg i))")
		# Pushing a result keeps the register environment
		(theorem F fwA_reg ((L class) (j m g x g2 r r2 t set))
			#"pNat m -> bk_regEnv L j m g r -> bk_resTy (bk_node L j m) t -> zOp x g g2 -> fwA_agree r r2 (pAdd (bk_k L j) m) -> (bk_wordTy t -> x_reg r2 (bk_reg (pAdd (bk_k L j) m)) = x) -> bk_regEnv L j (ms m) g2 r2"
			(mm1-proof
				(let*
					((h (lambda (k) (fwQ '(l l l l) 6 k))) (wb (fwP 'l 'l 'l 'r)) (nth (fwP 'l 'l 'r))
						(eq (fwP 'l 'r)) (ty2 (fwP 'r 'l)) (wt2 (fwP 'r 'r)) (nK '(La1i pTheNat)))
					(let*
						((ni `(Lsyl indNatCv (Lsyl anl ,wb)))
							(ns
								`(Lsyl indNatCv ,(fwApp 'fw_slotFin `(Lsyl anl ,wb) eq `(sylc pAddNat ,nK (Lsyl pSuccNat ,(h 1))))))
							(nKm `(sylc pAddNat ,nK ,(h 1))))
						(let*
							((eq0 `(mpbid (sylc pPeano2 (sylc pAddNat ,ns ,ni) ,nKm) (mEqTrd (opsSym (fw_add1 (sylc pAddNat ,ns ,ni))) (mEqTrd ,eq (sylc pAddS ,nK ,(h 1)))))))
							(let* ((up (lambda (e) (list 'Lsyl e 'anl))))
								(let* ((zero (let* ((iz 'anr)) (let* ((skm `(mEqTrd (opsSym (Dadd02 ,(up ns))) (mEqTrd (Taddeq2d (opsSym ,iz)) ,(up eq0)))) (yx `(sylc bk_nthFun (mpbid (fwC_nth (La1i mEqId) ,iz (La1i mEqId)) ,(up nth)) (Lsyl bk_nthZero ,(up (h 4))))) (tt `(sylc fw_resFun ,(up (h 3)) (mpbid (Lsyl bk_tyTop ,(up (h 1))) (mpbid (fwA_tyC ,iz (La1i mEqId)) ,(up ty2)))))) `(mEqTrd (Lsyl x_atCong (Lsyl Taddeq2 ,skm)) (mEqTrd (Lmpd (mpbird (oreqd (Lsyl Teqeq1 ,tt) (Lsyl Teqeq1 ,tt)) ,(up wt2)) ,(up (h 6))) (opsSym ,yx)))))) (pos (let* ((nd '(Lsyl indNatCv (Lsyl anl anr))) (c (lambda (e) (list 'Lsyl e 'anl)))) (let* ((id `(mEqTrd (opsSym (Lsyl anr anr)) (Dadd11 ,nd)))) (let* ((sd `(mEqTrd (fw_add1 (sylc pAddNat ,(c ns) ,nd)) (mEqTrd (opsSym (sylc pAddS ,(c ns) ,nd)) (mEqTrd (Taddeq2d (opsSym ,id)) ,(c eq0))))) (ltd `(mpbid (sylc ordSucc ,nd ,(c nKm)) (mpbid (Lsyl ordLtCongR (sylc pAddS ,nK ,(c (h 1)))) (mpbid (Lsyl word_ltCongL ,id) (Lsyl anr ,(c wb))))))) (let* ((lts `(Lsyl (!! iex d) (iand (Lsyl anl anr) (mEqTrd (DaddS1 ,(c ns) ,nd) (mEqTrd (opsSym (fw_add1 (sylc pAddNat ,(c ns) ,nd))) ,sd))))) (inst `(Lsyl (!! eal s) (Lsyl (!! eal y) (Lsyl (!! eal d) ,(c (h 2)))))) (nthd `(mpbid (bitrd (fwC_nth (La1i mEqId) ,id (La1i mEqId)) (sylc bk_nthSucc ,nd ,(c (h 4)))) ,(c nth))) (tyd `(mpbid (bitrd (fwA_tyC ,id (La1i mEqId)) (sylc bk_tyShift ,(c (h 1)) ,nd)) ,(c ty2)))) `(mEqTrd (Lmpd ,lts (Lmpd ,(c ns) (Lsyl (!! eal s) ,(c (h 5))))) (Lmpd (Lsyl (!! iex t2) (iand ,tyd ,(c wt2))) (Lmpd ,sd (Lmpd ,nthd (Lmpd (iand (Lsyl anl anr) ,ltd) ,inst))))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24) (fwExps 6 `(!! iald i (!! iald y (!! iald s (exp (exp (exp ,(fwElim '(t2) `(Lmpd (Lsyl fw_zOrPos ,ni) (eord (exp ,zero) ,(fwElim '(d) pos)))))))))))))))))))
		(def F local fwA_xv ((f x set) (dummy s v set)) wff #"A. v A. s (f = ir_fAddr v s -> x = v)")
		# Pushing the result of node `m` keeps the natural-index address environment
		(theorem F fwA_addr ((L class) (j m f a k g x g2 set))
			#"pNat m -> bk_node L j m = ir_op f a k -> bk_addrEnv L j m g -> fwA_xv f x -> zOp x g g2 -> bk_addrEnv L j (ms m) g2"
			(mm1-proof
				(let*
					((h (lambda (k) (fwQ '(l l l) 5 k))) (ni (fwP 'l 'l 'r)) (eq (fwP 'l 'r)) (nd 'anr)
						(c (lambda (e) (list 'Lsyl e 'anl))))
					(let* ((nn `(Lsyl fw_nodeOpNat ,nd)))
						(let*
							((eq0 `(mpbid (sylc pPeano2 (sylc pAddNat ,nn ,ni) ,(h 1)) (mEqTrd (opsSym (fw_add1 (sylc pAddNat ,nn ,ni))) ,eq))))
							(let*
								((zero (let* ((mn `(opsSym (mEqTrd (opsSym (Dadd02 ,(c nn))) (mEqTrd (Taddeq2d (opsSym anr)) ,(c eq0))))) (s1 `(ir_pairIsSet ir_setIsSet ,fwPS)) (s2 `(ir_pairIsSet (ir_pairIsSet ir_n8IsSet ,fwPS) (ir_pairIsSet ir_czIsSet ir_setIsSet)))) (let* ((fe `(Lsyl anl (Lsyl (ir_pairInjC ir_setIsSet ,fwPS (ir_pairIsSet ir_n8IsSet ,fwPS) (ir_pairIsSet ir_czIsSet ir_setIsSet)) (Lsyl anr (Lsyl (ir_pairInjC ir_czIsSet ,s1 ir_czIsSet ,s2) (mEqTrd (opsSym ,(c (h 2))) (mEqTrd (fwC_node (La1i mEqId) ,mn) ,(c nd))))))))) `(mpbird (fwC_nth (La1i mEqId) anr (opsSym (Lmpd ,fe (Lsyl (!! eal s) (Lsyl (!! eal v) ,(c (h 4))))))) (Lsyl bk_nthZero ,(c (h 5))))))) (pos (let* ((pd '(Lsyl indNatCv (Lsyl anl anr)))) (let* ((id `(mEqTrd (opsSym (Lsyl anr anr)) (Dadd11 ,pd)))) (let* ((eqd `(mEqTrd (fw_add1 (sylc pAddNat ,(c nn) ,pd)) (mEqTrd (opsSym (sylc pAddS ,(c nn) ,pd)) (mEqTrd (Taddeq2d (opsSym ,id)) ,(c eq0))))) (inst `(Lsyl (!! eal k2) (Lsyl (!! eal s) (Lsyl (!! eal v) (Lsyl (!! eal n) (Lsyl (!! eal d) ,(c (h 3))))))))) `(mpbird (bitrd (fwC_nth (La1i mEqId) ,id (La1i mEqId)) (sylc bk_nthSucc ,pd ,(c (h 5)))) (Lmpd ,(c nd) (Lmpd ,eqd (Lmpd ,pd ,inst)))))))))
								(refine (fwExps 5 `(!! iald i (!! iald n (!! iald v (!! iald s (!! iald k2 (exp (exp (exp (Lmpd (Lsyl fw_zOrPos ,ni) (eord (exp ,zero) ,(fwElim '(d) pos)))))))))))))))))))
		# The parts of the environment at node `m + 1`
		(theorem F fwA_advance ((L class) (c0 j m f a k g x g2 s2 r r2 t set) (bound i set))
			#"word_below (bk_n L j) m -> bk_node L j m = ir_op f a k -> bk_tyEnv L j m g -> bk_addrEnv L j m g -> bk_regEnv L j m g r -> fwA_xv f x -> bk_resTy (bk_node L j m) t -> ir_val word_V (bk_prog L) t x -> zOp x g g2 -> bk_srcAt L c0 j k g2 s2 -> A. i (pNat i -> paLT i (pAdd (bk_k L j) m) -> x_reg r2 (bk_reg i) = x_reg r (bk_reg i)) -> (bk_wordTy t -> x_reg r2 (bk_reg (pAdd (bk_k L j) m)) = x) -> (bk_srcAt L c0 j (bk_node L j (ms m)) g2 s2 /\ (bk_tyEnv L j (ms m) g2 /\ bk_addrEnv L j (ms m) g2)) /\ bk_regEnv L j (ms m) g2 r2"
			(let* ((h (lambda (k) (fwH 12 k))))
				(let* ((nm `(Lsyl indNatCv (Lsyl anl ,(h 1)))))
					(fwExps 12
						`(iand
							(iand
								(mpbid (fwC_srcAt (La1i mEqId) (opsSym (sylc bk_nodeSucc ,nm ,(h 2))) eqidd eqidd) ,(h 10))
								(iand ,(fwApp 'fwA_ty nm (h 3) (h 7) (h 8) (h 9)) ,(fwApp 'fwA_addr nm (h 2) (h 4) (h 6) (h 9))))
							,(fwApp 'fwA_reg nm (h 5) (h 7) (h 9) (h 11) (h 12)))))))
		# Completing operation node `m`: its result `x` is pushed and, if a word, sits in slot `K + m`
		(theorem F bk_advance ((L class) (c0 j m f a k g x g2 s2 r r2 t set) (bound i v s set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (bk_n L j) m -> bk_node L j m = ir_op f a k -> bk_tyEnv L j m g -> bk_addrEnv L j m g -> bk_regEnv L j m g r -> A. v A. s (f = ir_fAddr v s -> x = v) -> bk_resTy (bk_node L j m) t -> ir_val word_V (bk_prog L) t x -> zOp x g g2 -> bk_srcAt L c0 j k g2 s2 -> A. i (pNat i -> paLT i (pAdd (bk_k L j) m) -> x_reg r2 (bk_reg i) = x_reg r (bk_reg i)) -> (bk_wordTy t -> x_reg r2 (bk_reg (pAdd (bk_k L j) m)) = x) -> bk_ph L c0 (bk_idx L j (ms m) mz) r2"
			(let* ((h (lambda (k) (fwH 14 k))))
				(let*
					((nm `(Lsyl indNatCv (Lsyl anl ,(h 3))))
						(adv
							(fwApp 'fwA_advance (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12)
								(h 13) (h 14))))
					(fwExps 14
						(fwApp 'fw_enterT (h 1) `(Lsyl indNatCv (Lsyl anl ,(h 2))) `(Lsyl anr ,(h 2))
							`(Lsyl pSuccNat ,nm) `(ordSuccUp ,nm (Lsyl anr ,(h 3))) `(Lsyl anl ,adv)
							`(Lsyl anr ,adv))))))
		(define (fwb-anl k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (fwb-anl (- k 1))))))
		(define (fwb-up k e) (if (= k 0) e (list 'Lsyl e (fwb-anl k))))
		# Block `j` is in the program, and the only block at its code value (as facts.mm1's `bkF_blockInB`)
		(theorem F fwB_use3
			((bound x y z set) (G Q wff) (P (wff x y z)) (n #"G -> E. x E. y E. z P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ Lcom12 @ exp h))
		(theorem F fwB_fst ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_fst (ir_pair A B) = A"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux4 @ !! eex aux2 @ mpbid
					(Lsyl eal @ Lsyl anl @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anll anr) (Lsyl anl anl)))))
		(theorem F fwB_snd ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_snd (ir_pair A B) = B"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux2 @ !! eex aux4 @ mpbid
					(Lsyl eal @ Lsyl anr @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anlr anr) (Lsyl anl anl)))))
		(theorem F fwB_blockParts ((L J class) (v s b set))
			#"bk_at L J = ir_block v s b -> bk_bv L J = v /\ (bk_sig L J = s /\ bk_body L J = b)"
			(let*
				((ss '(ir_pairIsSet ir_setIsSet ir_setIsSet))
					(sa (list 'mEqTrd '(fwC_snd Lid) (list 'La1i (list 'fwB_snd 'ir_setIsSet ss)))))
				(list 'iand (list 'mEqTrd '(fwC_fst Lid) (list 'La1i (list 'fwB_fst 'ir_setIsSet ss)))
					(list 'iand (list 'mEqTrd (list 'fwC_fst sa) '(La1i (fwB_fst ir_setIsSet ir_setIsSet)))
						(list 'mEqTrd (list 'fwC_snd sa) '(La1i (fwB_snd ir_setIsSet ir_setIsSet)))))))
		(theorem F fwB_progEl ((L class) (x set) (bound i set))
			#"x ec. bk_prog L <-> E. i (word_below (bk_nb L) i /\ bk_nth L i x)"
			'(!! mBeta y @ !! exeqd i @ aneq2d @ fwC_nth (La1i mEqId) (La1i mEqId)
				(Lsyl (bi2i mSetEq) Lid)))
		(theorem F fwB_blockInB ((bound j S2 b2 set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> ir_block (bk_bv L j) (bk_sig L j) (bk_body L j) e. bk_prog L /\ A. S2 A. b2 (ir_block (bk_bv L j) S2 b2 e. bk_prog L -> S2 = bk_sig L j /\ b2 = bk_body L j)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((src (lambda (k) (fwb-up k 'anl))) (jb (lambda (k) (fwb-up k 'anr)))
						(blk
							(lambda (k)
								(list 'Lmpd (jb k) (list 'Lsyl '(!! eal j) (list 'Lsyl 'anrl (src k))))))
						(pj (lambda (k) (fwb-up k '(Lsyl fwB_blockParts anr)))))
					`(exp
						(!! fwB_use3 v s b (Lsyl anll ,(blk 0))
							(!! opsUse y
								,(fwApp 'bk_listNth (list 'Lsyl 'anll (src 1)) (list 'Lsyl 'bNatCv (list 'Lsyl 'anl (jb 1))) (list 'Lsyl 'anr (jb 1)))
								(iand (Lsyl (!! iex y) (iand (mEqTrd (Lsyl Teqcom (Lsyl bk_nthAt anr)) (mEqTrd (Lsyl anr anl) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anl ,(pj 1))) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anrl ,(pj 1))) (Lsyl Teqcom (Lsyl anrr ,(pj 1))))))) (Lsyl (bi2i fwB_progEl) (Lsyl (!! iex j) (iand ,(jb 2) anr))))) (!! iald S2 (!! iald b2 (exp (!! opsUse x anr (!! opsUse i (Lsyl (bi1i fwB_progEl) (Lsyl anr anr)) (!! fwB_use3 v2 s2 b3 (Lsyl anll (Lmpd (Lsyl anl anr) (Lsyl (!! eal i) (Lsyl anrl ,(src 5))))) ,(let* ((pi '(Lsyl fwB_blockParts anr)) (xb2 '(mEqTrd (Lsyl Teqcom (Lsyl bk_nthAt (Lsyl anr (Lsyl anr anl)))) anr)) (xb1 (list 'mEqTrd '(Lsyl anl (Lsyl anr anll)) (list 'sylc 'ir_pairEq (list 'Lsyl 'anl (fwb-up 5 '(Lsyl fwB_blockParts anr))) '(La1i mEqId)))) (inj (list 'Lsyl '(ir_pairInjC ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet) ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)) (list 'sylc 'Teqtr3 xb1 xb2))) (inj2 (list 'Lsyl '(ir_pairInjC ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet) (list 'Lsyl 'anr inj))) (ij (list 'Lmpd (list 'mEqTrd (list 'Lsyl 'anl pi) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'anl inj)) (list 'Lsyl 'Teqcom (list 'Lsyl 'anl (fwb-up 5 '(Lsyl fwB_blockParts anr)))))) (list 'Lmpd (jb 6) (list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lsyl '(!! eal j) (list 'Lsyl '(!! eal i) (list 'Lsyl 'anll (list 'Lsyl 'anrr (src 6)))))))))) (list 'iand (list 'mEqTrd (list 'Lsyl 'anl inj2) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'anrl pi)) (list 'fwC_sig ij))) (list 'mEqTrd (list 'Lsyl 'anr inj2) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'anrr pi)) (list 'fwC_body ij))))))))))))))))))
		# A successor of a natural is not zero; `A + b` is natural for a natural `A`
		(theorem F fwB_noZ ((X class)) #"pNat X -> ~ pAdd X u1 = mz"
			'(mtd (La1i (ax_mp pZeroNat ordIrrefl)) @ exp @ mpbid
				(Lsyl ordLtCongR (mEqTrd (opsSym (fw_add1 anl)) anr)) (Lsyl fw_zLtS anl)))
		(theorem F fwB_addNat ((A class) (b set)) #"pNat A -> pNat (pAdd A b)"
			'(casesd (exp @ sylc pAddNat anl (Lsyl indNatCv anr))
				(exp @ mpbird (Lsyl bNatCong (Lsyl fw_addInf anr)) (La1i pZeroNat))))
		(theorem F fwB_lastC ((e w e2 w2 set)) #"e =s e2 -> w =s w2 -> (ir_last e w <-> ir_last e2 w2)"
			'(exp @ !! exeqd d @ !! exeqd n @ aneqd (aneq1d (Lsyl fOpL anr)) (Lsyl reachCongL anl)))
		(theorem F fwB_startC ((b e s e2 s2 set))
			#"e =s e2 -> s =s s2 -> (ir_start b e s <-> ir_start b e2 s2)"
			'(exp @ !! exeqd z @ !! exeqd w @ !! exeqd n @ aneqd (aneq2d @ sylc fwB_lastC anl (La1i eqid))
				(bitrd (Lsyl sem_stCg anl) (Lsyl sem_stCs anr))))
		(theorem F fwB_srcF ((L class) (c0 set) (J T class) (g s set) (bound v e c S b s0 w z n t o set))
			#"E. v E. e E. c E. S E. b E. s0 E. w (((v = bk_bv L J /\ zOp v e c) /\ yReach (bk_mach L) c0 c) /\ (((S = bk_sig L J /\ ir_typed word_V (bk_prog L) e S) /\ (b = bk_body L J /\ ir_start b e s0)) /\ (ir_last e w /\ (E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = T /\ ir_state z t g w n s)) /\ A. o (ir_out word_V (bk_prog L) s o -> ir_out word_V (bk_prog L) s0 o))))) -> bk_srcAt L c0 J T g s"
			'Lid)
		# Parameter registers at node 0: `K + 0 = K`
		(theorem F fwB_regImp ((L class) (j e r i x s set) (bound t set))
			#"(word_below (bk_k L j) i -> bk_nth e i x -> pAdd (pAdd s i) u1 = bk_k L j -> x_reg r (bk_reg s) = x) -> word_below (pAdd (bk_k L j) mz) i -> bk_nth e i x -> pAdd (pAdd s i) u1 = pAdd (bk_k L j) mz -> E. t (bk_ty L j mz i t /\ bk_wordTy t) -> x_reg r (bk_reg s) = x"
			(mm1-proof
				(let* ((E '(Tadd02 pTheNat)))
					(with-dummies (aux1 aux2 aux3 aux4)
						(fwExps 5
							`(Lmpd (mpbid (La1i (ax_mp ,E Teqeq2)) ,(fwH 5 4))
								(Lmpd ,(fwH 5 3) (Lmpd (mpbid (La1i (ax_mp ,E lit_belowLen)) ,(fwH 5 2)) ,(fwH 5 1)))))))))
		(theorem F fwB_c9 ((L class) (j j2 e e2 r set) (bound i x s set))
			#"j2 =s j -> e2 =s e -> (A. i A. x A. s (word_below (bk_k L j) i -> bk_nth e i x -> pAdd (pAdd s i) u1 = bk_k L j -> x_reg r (bk_reg s) = x) <-> A. i A. x A. s (word_below (bk_k L j2) i -> bk_nth e2 i x -> pAdd (pAdd s i) u1 = bk_k L j2 -> x_reg r (bk_reg s) = x))"
			(let* ((kk '(fwC_k (opsSym (Lsyl (bi2i mSetEq) anl)))) (ee '(opsSym (Lsyl (bi2i mSetEq) anr))))
				`(exp
					(!! aleqd i
						(!! aleqd x
							(!! aleqd s
								(imeqd (Lsyl lit_belowLen ,kk) (imeqd (fwC_nth ,ee (La1i mEqId) (La1i mEqId)) (imeq1d (Lsyl Teqeq2 ,kk))))))))))
		# A typed value at index `i` of node 0, folded so the eliminated type never occurs in the goal
		(def F local fwBTy ((L J class) (e i set) (dummy t x set)) wff
			#"E. x (bk_nth e i x /\ E. t (bk_ty L J mz i t /\ ir_val word_V (bk_prog L) t x))")
		(theorem F fwB_tyU ((L J class) (e i set) (bound x t set))
			#"fwBTy L J e i -> E. x (bk_nth e i x /\ E. t (bk_ty L J mz i t /\ ir_val word_V (bk_prog L) t x))"
			'Lid)
		# `bk_enterBlock` with all positions bound and the block's signature and body named
		(theorem F fwB_core ((L class) (c0 r set) (bound j v e c w S b i x s set))
			#"bk_src L -> word_below (bk_nb L) j -> v = bk_bv L j -> zOp v e c -> yReach (bk_mach L) c0 c -> ir_block v S b e. bk_prog L -> ir_typed word_V (bk_prog L) e S -> ir_last e w -> A. i A. x A. s (word_below (bk_k L j) i -> bk_nth e i x -> pAdd (pAdd s i) u1 = bk_k L j -> x_reg r (bk_reg s) = x) -> bk_ph L c0 (bk_bs L j) r"
			(mm1-proof
				(let*
					((g (lambda (k) (fwQ '(l l) 9 k))) (st0 (fwP 'l 'r)) (ez (fwP 'r 'l)) (en (fwP 'r 'r 'l))
						(st (fwP 'r 'r 'r)))
					(let*
						((sb
								`(Lmpd (mpbid (Lsyl ir_elCong (sylc ir_pairEq ,(g 3) (La1i mEqId))) ,(g 6)) (Lsyl (!! eal b) (Lsyl (!! eal S) (Lsyl anr ,(fwApp '(!! fwB_blockInB j S b) (g 1) (g 2))))))))
						(let* ((seq `(Lsyl anl ,sb)) (beq `(Lsyl anr ,sb)))
							(let*
								((ezz (fwIexs '(z n) `(! put tt b _ _ (exp (iand (iand (Lsyl ,ez anr) (Lsyl ,en anr)) (iand (mEqTrd (Lsyl (bi2i mSetEq) anl) (mEqTrd (Lsyl ,beq anr) (La1i (Teqcom bk_nodeZero)))) (mpbird (Lsyl sem_stCb anl) (Lsyl ,st anr)))))))))
								(let* ((up (lambda (p) (list 'Lsyl p '(Lsyl anl anl)))) (ee `(Lsyl eqcom ,(fwP 'l 'r))) (ss '(Lsyl eqcom anr))) (let* ((src `(!! opsUse e8 (La1i (! ax_6 e8 e)) (!! opsUse s8 (La1i (! ax_6 s8 s0)) (Lsyl fwB_srcF ,(fwIexs '(v e8 c S b s8 w) `(iand (iand (iand ,(up (g 3)) (mpbid (Lsyl opCongB ,ee) ,(up (g 4)))) ,(up (g 5))) (iand (iand (iand ,(up seq) (mpbid (sylc ir_typedCong ,ee (La1i eqid)) ,(up (g 7)))) (iand ,(up beq) (mpbid (sylc fwB_startC ,ee ,ss) ,(up st0)))) (iand (mpbid (sylc fwB_lastC ,ee (La1i eqid)) ,(up (g 8))) (iand ,(up ezz) (!! iald o (bi1d (fwC_out ,ss))))))))))))) (let* ((wbK '(mpbid (La1i (ax_mp (Tadd02 pTheNat) lit_belowLen)) anr))) (let* ((nI `(Lsyl indNatCv (Lsyl anl ,wbK))) (blk `(Lmpd ,(fwQ '(l l l) 9 2) (Lsyl (!! eal j) (Lsyl anrl ,(fwQ '(l l l) 9 1)))))) (let* ((ty `(orrd (iand (Lsyl ordZeroLeast (Lsyl ,nI ,(fwP 'l 'l))) (! put i4 i3 _ _ (exp (iand (mEqTrd (Taddeq2d (Lsyl (bi2i mSetEq) anl)) (Dadd01 (Lsyl ,nI ,(fwP 'r 'l 'l)))) (mpbird (fwC_nth (La1i mEqId) (Lsyl (bi2i mSetEq) anl) (La1i mEqId)) ,(fwP 'r 'l 'r))))))))) (let* ((body1 `(Lmpd ,(fwApp '(!! bk_typedNth x3) (fwQ '(l l l l) 9 7) `(mpbird (fwC_nth (Lsyl ,seq ,(fwP 'l 'l)) (La1i mEqId) (La1i mEqId)) anr)) (!! eximd x3 (exp (iand (Lsyl anl anr) (Lsyl (!! iex t3) (iand ,ty (Lsyl anr anr))))))))) (let* ((tye `(!! iald i3 (exp (Lsyl fwB_tyU (Lmpd ,(fwApp '(!! bk_listNth t3) `(Lsyl anl (Lsyl anlr ,blk)) nI `(Lsyl anr ,wbK)) ,(fwElim '(t3) body1)))))) (ade '(!! iald i5 (!! iald n5 (!! iald v5 (!! iald s5 (!! iald k5 (exp (exp (exp (sylc absurd (Lsyl fwB_noZ (Lsyl fwB_addNat (Lsyl fw_nodeOpNat anr))) (Lsyl anr anl)))))))))))) (let* ((final `(mpbid (fwC_ph (La1i bk_idxStart)) ,(fwApp 'fw_enterT (g 1) `(Lsyl indNatCv (Lsyl anl ,(g 2))) `(Lsyl anr ,(g 2)) '(La1i pZeroNat) '(La1i (ax_mp pTheNat fw_zLtS)) `(iand ,src (iand ,tye ,ade)) `(Lsyl (alimi (alimi (alimi fwB_regImp))) ,(g 9)))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (fwExps 9 `(Lmpd (Lsyl (!! bk_startExists s0) ,(fwH 9 8)) ,(fwElim '(s0) `(Lmpd (sylc (!! bk_startState z n) anr ,(fwQ '(l) 9 8)) ,(fwElim '(z n) final))))))))))))))))))))
		# Entering block `j` at configuration `<v, e>` reached from `c0`, with its parameters in their slots
		(theorem F bk_enterBlock ((L class) (c0 j v e c w r set) (bound S b i x s set))
			#"bk_src L -> word_below (bk_nb L) j -> v = bk_bv L j -> zOp v e c -> yReach (bk_mach L) c0 c -> E. S E. b (ir_block v S b e. bk_prog L /\ ir_typed word_V (bk_prog L) e S) -> ir_last e w -> A. i A. x A. s (word_below (bk_k L j) i -> bk_nth e i x -> pAdd (pAdd s i) u1 = bk_k L j -> x_reg r (bk_reg s) = x) -> bk_ph L c0 (bk_bs L j) r"
			(mm1-proof
				(let*
					((h (lambda (k) (fwQ '(l l l l l l l l) 5 k)))
						(p8 (lambda (p) (fwPl (fwCat '(l l l l l) p)))) (jc (fwP 'l 'l 'l 'l 'r))
						(vc (fwP 'l 'l 'l 'r)) (ec (fwP 'l 'l 'r)) (cc (fwP 'l 'r)) (wc 'anr))
					(let* ((jj `(Lsyl (bi2i mSetEq) ,jc)))
						(refine
							(fwExps 5
								(fwElim '(S b) `(exp (exp (!! opsUse j2 (La1i (! ax_6 j2 j)) (!! opsUse v2 (La1i (! ax_6 v2 v)) (!! opsUse e2 (La1i (! ax_6 e2 e)) (!! opsUse c2 (La1i (! ax_6 c2 c)) (!! opsUse w2 (La1i (! ax_6 w2 w)) (mpbid (fwC_ph (fwC_sum (La1i mEqId) ,jj)) ,(fwApp '(!! fwB_core j2 v2 e2 c2 w2 S b i x s) (h 1) `(mpbird (Lsyl xBelowIdx ,jc) ,(h 2)) `(mEqTrd (Lsyl (bi2i mSetEq) ,vc) (mEqTrd ,(h 3) (fwC_bv (opsSym ,jj)))) `(mpbid (Lsyl opCongP (Lsyl eqcom ,cc)) (mpbid (Lsyl opCongB (Lsyl eqcom ,ec)) (mpbid (Lsyl opCongA (Lsyl eqcom ,vc)) ,(h 4)))) `(mpbid (Lsyl reachCongR (Lsyl eqcom ,cc)) ,(h 5)) `(mpbid (Lsyl ir_elCong (sylc ir_pairEq (opsSym (Lsyl (bi2i mSetEq) ,vc)) (La1i mEqId))) ,(p8 '(l l r l))) `(mpbid (sylc ir_typedCong (Lsyl eqcom ,ec) (La1i eqid)) ,(p8 '(l l r r))) `(mpbid (sylc fwB_lastC (Lsyl eqcom ,ec) (Lsyl eqcom ,wc)) ,(p8 '(l r))) `(mpbid (sylc fwB_c9 ,jc ,ec) ,(p8 '(r)))))))))))))))))))
		(define (fwqOr path h)
			(if (null? path) h (list (if (equal? (car path) 'l) 'orld 'orrd) (fwqOr (cdr path) h))))
		(define (fwqMul a b)
			(if (= b 0) (list 'Tmul02 (fwNat a))
				(list 'Teqtr (list 'Tmuleq2 (list 'Teqcom (fwSuc (- b 1))))
					(list 'Teqtr (list 'TmulS2 (fwNat a) (fwNat (- b 1)))
						(list 'Teqtr (list 'Taddeq1 (fwqMul a (- b 1))) (fwAdd (* a (- b 1)) a))))))
		# Slots of every node up to the terminator stay below 12 (as `facts.mm1`)
		(theorem F fwQ_fitB ((bound j m set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1)))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27)
				(let*
					((blk '(Lmpd anlr (Lsyl (!! eal j) (Lsyl anrl anll))))
						(nEq '(Lsyl bk_nUniq (Lsyl anl anr))) (pn0 '(Lsyl anl (Lsyl anl anr)))
						(mb '(Lsyl anr anl)) (pm '(Lsyl bNatCv (Lsyl anl (Lsyl anr anl))))
						(pK `(Lsyl anl (Lsyl anl (Lsyl anlr (Lsyl ,blk anl))))) (lt0 '(Lsyl anr anr)))
					`(exp
						(exp
							(!! opsUse n0 (Lsyl anrl ,blk)
								(Lmpd (sylc ordSuccBound ,pm (mpbid (Lsyl ordLtCongR (Lsyl Tsuceq ,nEq)) (Lsyl anr ,mb))) (eord (exp (mpbird (Lsyl word_ltCongL (Lsyl Taddeq2 (mpbid (sylc pPeano2 (Lsyl ,pm anl) (Lsyl ,pn0 anl)) anr))) (Lsyl ,lt0 anl))) (exp (Lmpd (Lsyl ,lt0 anl) (Lmpd (bytes_shiftLt (Lsyl ,pK anl) (Lsyl ,pm anl) (mpbid (sylc ordSucc (Lsyl ,pm anl) (Lsyl ,pn0 anl)) anr)) (Lsyl ordTrans (sylc pAddNat (Lsyl ,pK anl) (Lsyl ,pm anl))))))))))))))
		(theorem F fwQ_fitT ((L J M class))
			#"bk_src L -> pNat J -> paLT J (bk_nb L) -> pNat M -> paLT M (ms (bk_n L J)) -> paLT (pAdd (bk_k L J) M) (Tb0 (Tb0 (Tb1 u1)))"
			(mm1-proof
				(let* ((jj (fwP 'l 'r 'r)) (mm (fwP 'r 'r)))
					(refine
						(fwExps 5
							`(!! opsUseNat j ,(fwH 5 2)
								(!! opsUseNat m ,(fwQ '(l) 5 4) (mpbid (Lsyl word_ltCongL (Taddeqd (fwC_k ,jj) ,mm)) ,(fwApp 'fwQ_fitB (fwQ '(l l) 5 1) `(iand ,(fwP 'l 'r 'l) (mpbird (Lsyl word_ltCongL ,jj) ,(fwQ '(l l) 5 3))) `(iand ,(fwP 'r 'l) (mpbird (Lsyl word_ltCongL ,mm) (mpbird (Lsyl ordLtCongR (Tsuceqd (fwC_n ,jj))) ,(fwQ '(l l) 5 5)))))))))))))
		(theorem F fwQ_lt11s ((A class))
			#"pNat A -> paLT (ms A) (Tb0 (Tb0 (Tb1 u1))) -> paLT A (Tb1 (Tb1 (Tb0 u1)))"
			`(exp @ mpbid (sylc ordSucc anl (La1i ,(fwNat 11))) (mpbird (La1i (ordLtCongR ,(fwSuc 11))) anr)))
		(theorem F fwQ_lt11 ((A B class))
			#"pNat A -> paLT A B -> paLT B (Tb0 (Tb0 (Tb1 u1))) -> paLT A (Tb1 (Tb1 (Tb0 u1)))"
			'(exp @ exp @ Lmpd
				(Lmpd (sylc ordSuccBound anll anlr) @ eord
					(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))
					(exp @ Lmpd (Lsyl anr anl) @ Lmpd anr @ Lsyl ordTrans @ Lsyl pSuccNat (Lsyl anll anl)))
				(Lsyl fwQ_lt11s anll)))
		(theorem F fwQ_fitOp ((L J M class))
			#"bk_src L -> pNat J -> paLT J (bk_nb L) -> pNat M -> paLT M (bk_n L J) -> paLT (pAdd (bk_k L J) M) (Tb1 (Tb1 (Tb0 u1)))"
			(mm1-proof
				(let* ((nK '(La1i pTheNat)) (nM (fwH 5 4)))
					(with-dummies (aux1 aux2 aux3)
						(fwExps 5
							(fwApp 'fwQ_lt11s `(sylc pAddNat ,nK ,nM)
								`(mpbid (Lsyl word_ltCongL (sylc pAddS ,nK ,nM)) ,(fwApp 'fwQ_fitT (fwH 5 1) (fwH 5 2) (fwH 5 3) `(Lsyl pSuccNat ,nM) `(mpbird (sylc ordSucc ,nM (La1i pTheNat)) ,(fwH 5 5))))))))))
		# Congruences of `bk_regOf` and of the jump code in its phase offset
		(theorem F fwQ_cRegOf ((G wff) (K M X Y class) (h #"G -> X = Y"))
			#"G -> bk_regOf K M X = bk_regOf K M Y"
			'(Taddeq2d @ Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd n @ aneq1d @ Lsyl Teqeq1 h))
		(theorem F fwQ_cJc ((G wff) (L J M X A O P Q E class) (h #"G -> O = P"))
			#"G -> (bk_jcode L J M X A O Q E <-> bk_jcode L J M X A P Q E)"
			(mm1-proof
				(let* ((c '(Lsyl Teqeq2 (Lsyl Taddeq1 h))))
					(refine
						`(oreqd
							(oreqd (oreqd (!! exeqd t (aneq1d (aneq2d ,c))) (!! exeqd t (aneq1d (aneq2d ,c))))
								(aneq1d ,c)) (aneq1d ,c))))))
		# The register of an argument of a node whose slots fit
		(theorem F fwQ_regArg ((L J M X T class))
			#"pNat M -> paLT (pAdd (bk_k L J) M) (Tb0 (Tb0 (Tb1 u1))) -> bk_arg L J M X T -> pNat (bk_regOf (bk_k L J) M X) /\ paLT (bk_regOf (bk_k L J) M X) u10"
			(mm1-proof
				(let*
					((nK '(La1i pTheNat)) (nM (fwP 'l 'l 'l)) (fit (fwP 'l 'l 'r)) (eX (fwP 'l 'r 'l))
						(ltn (fwP 'l 'r 'r 'l)) (fe (fwP 'r 'l)) (ed (fwP 'r 'r)))
					(let* ((nKM `(sylc pAddNat ,nK ,nM)) (ne `(Lsyl indNatCv ,fe)))
						(let* ((fnn `(sylc fw_ltFin ,ltn ,nKM)))
							(let* ((nn `(Lsyl indNatCv ,fnn)))
								(let* ((eqS `(mEqTrd (fw_add1 (sylc pAddNat ,ne ,nn)) (mEqTrd (opsSym (sylc pAddS ,ne ,nn)) (mEqTrd (Daddcom ,ne (Lsyl pSuccNat ,nn)) ,ed))))) (let* ((reg (fwApp 'bk_regOfSlot nK nM eX nn eqS)) (lt `(Lsyl (!! iex n) (iand ,fnn (mEqTrd (DaddS1 ,ne ,nn) (mEqTrd (opsSym (fw_add1 (sylc pAddNat ,ne ,nn))) ,eqS)))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32) `(exp ,(fwElim '(n) `(Lmpd ,(fwP 'r 'r 'l) ,(fwElim '(e) `(mpbird (aneqd (Lsyl bNatCong ,reg) (Lsyl word_ltCongL ,reg)) ,(fwApp 'bk_regRange ne (fwApp 'fwQ_lt11 ne lt fit))))))))))))))))
		# Slot shapes: byte 0 exists, and with every block start addressable the slot is ten octets
		(def F local fwQH ((L class) (dummy jj set)) wff
			#"A. jj (pNat jj -> paLT jj (bk_nb L) -> x_word (bk_addr (bk_bs L jj)))")
		(def F local fwQB ((T class) (dummy b i set)) wff #"E. i E. b (i = mz /\ bytes_at T i b)")
		(def F local fwQG ((L T class)) wff #"fwQB T /\ (fwQH L -> bytes_seq T bk_ten)")
		(theorem F fwQ_seqB ((E class)) #"bytes_seq E bk_ten -> fwQB E"
			(mm1-proof
				(let*
					((wb
							`(iand (Lsyl finiteZero anr)
								(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i ,(fwLt 0 10))))))
					(refine
						`(!! opsUseZero z
							(Lmpd (sylc bytes_total anl ,wb)
								(syl6 (!! iex z) (!! eximd b (exp (iand (Lsyl mZeroBridge (Lsyl anr anl)) anr))))))))))
		(theorem F fwQ_both ((L E class)) #"bytes_seq E bk_ten -> fwQG L E"
			'(iand fwQ_seqB ax_1))
		(theorem F fwQ_movIB ((G X class)) #"fwQB (bk_eMovI G X)"
			'(ax_mp (ax_mp bkE_hiNat (ax_mp pZeroNat bkE_rexNat)) @ !! opsUseNat b Lid @ !! opsUseZero z @
				Lsyl (!! iex z) @ Lsyl (!! iex b) @ iand (Lsyl mZeroBridge anr) @ Lsyl bytes_catL @ Lsyl
				bytes_catL @ Lsyl (bi2i bytes_oneAt) @ iand (Lsyl mZeroBridge anr)
				(Lsyl anr (Lsyl anr anl))))
		(theorem F fwQ_finG ((L E class) (j m q set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_ins L j m q E -> fwQG L E -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((e (fwApp 'bk_EAt (fwH 6 1) (fwH 6 2) (fwH 6 3) (fwH 6 4) (fwH 6 5))))
					(refine
						(fwExps 6
							`(mpbird
								(aneqd (!! exeqd i (!! exeqd b (aneq2d (Lsyl wrW_atCongM ,e)))) (imeq2d (Lsyl wrCode_seqCongL ,e)))
								,(fwH 6 6)))))))
		# Small slot ranges
		(theorem F fwQ_q1 ((Q class)) #"pNat Q -> paLT Q u1 -> Q = mz"
			'(exp @ sylc ordLtOne anl (mpbid (La1i (ordLtCongR (Teqcom wrW_s0))) anr)))
		(theorem F fwQ_q2 ((Q class)) #"pNat Q -> paLT Q u2 -> Q = mz \/ Q = u1"
			`(exp @ Lmpd
				,(fwApp 'fw_ltS 'anl '(La1i tu1) `(mpbid (La1i (ordLtCongR (Teqcom ,(fwSuc 1)))) anr)) @ eord
				(exp @ orld @ sylc fwQ_q1 anll anr) (exp @ orrd anr)))
		(theorem F fwQ_q3 ((Q class)) #"pNat Q -> paLT Q (Tb1 u1) -> (Q = mz \/ Q = u1) \/ Q = u2"
			`(exp @ Lmpd
				,(fwApp 'fw_ltS 'anl '(La1i tu2) '(mpbid (La1i (ordLtCongR (Teqcom (Tsucb0 tu1)))) anr)) @
				eord (exp @ orld @ sylc fwQ_q2 anll anr) (exp @ orrd anr)))
		(theorem F fwQ_q4 ((Q class)) #"pNat Q -> paLT Q u4 -> ((Q = mz \/ Q = u1) \/ Q = u2) \/ Q = Tb1 u1"
			`(exp @ Lmpd
				,(fwApp 'fw_ltS 'anl '(La1i (gd1 tu1))
					`(mpbid (La1i (ordLtCongR (Teqcom (Teqtr (Tsucb1 tu1) (Tb0eq ,(fwSuc 1)))))) anr)) @ eord
				(exp @ orld @ sylc fwQ_q3 anll anr) (exp @ orrd anr)))
		(theorem F fwQ_q5 ((Q class))
			#"pNat Q -> paLT Q (Tb1 u2) -> (((Q = mz \/ Q = u1) \/ Q = u2) \/ Q = Tb1 u1) \/ Q = u4"
			`(exp @ Lmpd
				,(fwApp 'fw_ltS 'anl '(La1i tu4) '(mpbid (La1i (ordLtCongR (Teqcom (Tsucb0 tu2)))) anr)) @
				eord (exp @ orld @ sylc fwQ_q4 anll anr) (exp @ orrd anr)))
		# Jump phase offsets: an argument, a parameter copy, the target load, the jump
		(theorem F fwQ_jsplit ((D K class))
			#"pNat D -> pNat K -> paLT D (pAdd (Tb0 K) u2) -> (paLT D K \/ (word_le K D /\ paLT D (Tb0 K))) \/ (D = Tb0 K \/ D = pAdd (Tb0 K) u1)"
			(let*
				((nD (lambda (d) (fwPl (fwCat (fwLs d) '(l l)))))
					(nK (lambda (d) (fwPl (fwCat (fwLs d) '(l r))))))
				(let* ((nT (lambda (d) `(sylc pAddNat ,(nK d) ,(nK d)))))
					(let*
						((e2
								`(mEqTrd (Taddeq2d (La1i (Teqtr (Teqcom ,(fwSuc 1)) (Tsuceq (Teqcom wrW_s0))))) (Dadd22 ,(nT 0)))))
						`(exp
							(exp
								(Lmpd ,(fwApp 'fw_ltS (nD 0) `(Lsyl pSuccNat ,(nT 0)) `(mpbid (Lsyl ordLtCongR ,e2) anr)) (eord (exp (Lmpd ,(fwApp 'fw_ltS (nD 1) (nT 1) 'anr) (eord (exp (orld (Lmpd ,(fwApp 'bkT_tri (nK 2) (nD 2)) (eord (eord (exp (orrd (iand (word_leI (La1i pZeroNat) (mEqTrd (Dadd02 ,(nK 3)) (opsSym anr))) (Lsyl anr anl)))) (exp (orld anr))) (exp (orrd (iand (word_ltLe ,(nK 3) anr) (Lsyl anr anl)))))))) (exp (orrd (orld anr)))))) (exp (orrd (orrd (mEqTrd anr (opsSym (fw_add1 ,(nT 1)))))))))))))))
		# Congruences in the node position
		(theorem F fwQ_cArg ((G wff) (L J M N X T class) (h #"G -> M = N"))
			#"G -> (bk_arg L J M X T <-> bk_arg L J N X T)"
			'(!! exeqd n @ aneq2d @ aneqd (Lsyl ordLtCongR (Taddeq2d h)) (fwC_ty (La1i mEqId) h)))
		(theorem F fwQ_cJmpOk ((G wff) (L J M N X A class) (h #"G -> M = N"))
			#"G -> (bk_jmpOk L J M X A <-> bk_jmpOk L J N X A)"
			(with-dummies (aux1)
				'(aneqd
					(aneqd
						(!! exeqd n @ !! exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @ aneq1d @ aneq2d @
							Lsyl Teqeq2 h)
						(aneq2d @ aneq2d @ Lsyl word_ltCongL @ Taddeqd (Taddeq2d h) (La1i mEqId)))
					(!! aleqd t @ imeq2d @ !! exeqd y @ aneq2d @ !! exeqd t2 @ aneq2d @ fwQ_cArg h))))
		# A jump target is a block
		(theorem F fwQ_tgtAt ((L J M X class) (y set) (bound j set))
			#"y ec. pAb j (word_below (bk_nb L) j /\ bk_bv L j = bk_addrOf L J M X) <-> finiteNat y /\ (word_below (bk_nb L) y /\ bk_bv L y = bk_addrOf L J M X)"
			'(!! mBeta j @ aneqd bFin @ aneqd (aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq)))
				(Lsyl Teqeq1 (fwC_bv (bi2i mSetEq)))))
		(theorem F fwQ_tgtE ((L J M X class) (bound y x j set))
			#"bk_src L -> E. y (finiteNat y /\ pEqs (pAb j (word_below (bk_nb L) j /\ bk_bv L j = bk_addrOf L J M X)) (pAb x (x = y))) -> paLT (bk_tgt L J M X) (bk_nb L)"
			(mm1-proof
				(let*
					((mem
							`(Lsyl (bi1i bElCv)
								(mpbird (sylc bEvalSingle ,(fwP 'r 'r) ,(fwP 'r 'l)) (La1i mEqId)))))
					(refine
						(fwElim '(y)
							`(mpbird
								(Lsyl word_ltCongL (sylc pTheid (Lsyl indNatCv ,(fwP 'r 'l)) ,(fwP 'r 'r)))
								(Lsyl anr (Lsyl anl (Lsyl anr (Lsyl (bi1i fwQ_tgtAt) ,mem))))))))))
		(theorem F fwQ_tgtLt ((L J M X class)) #"bk_src L -> paLT (bk_tgt L J M X) (bk_nb L)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(casesd (exp @ Lmpd (Lsyl (bi2i (noteqi (aleqi notan2))) anr) (Lsyl fwQ_tgtE anl))
					(exp @ mpbird (Lsyl word_ltCongL (Lsyl pThe0 anr)) (Lsyl anr (Lsyl anl anl))))))
		(define fwqW64 (fwNat 18446744073709551616))
		(define (fwqFin h ins gg) (fwApp 'fwQ_finG (h 1) (h 2) (h 3) (h 4) ins gg))
		(define (fwqFin%m h ins gg)
			(mm1-lazy
				(tac-bind (mm1-call h 1)
					(lambda (%v1)
						(tac-bind (mm1-call h 2)
							(lambda (%v2)
								(tac-bind (mm1-call h 3) (lambda (%v3) (tac-bind (mm1-call h 4) (lambda (%v4) (tac-return (fwApp 'fwQ_finG %v1 %v2 %v3 %v4 ins gg))))))))))))
		(define (fwqSeq s) (list 'Lsyl 'fwQ_both s))
		(define (fwqOp h path body) (fwqOr '(l l l) (fwIexs '(f a k) (list 'iand (h 5) (fwqOr path body)))))
		(define (fwqOp%m h path body)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (mm1-call h 5)
							(lambda (%v5) (tac-return (list 'iand %v5 (fwqOr path body)))))
						(lambda (%v6) (tac-return (fwIexs '(f a k) %v6))))
					(lambda (%v7) (tac-return (fwqOr '(l l l) %v7))))))
		(define (fwqPut v t body) (list '! 'put v t '_ '_ (list 'exp body)))
		(define (fwqUp n p) (if (= n 0) p (list 'Lsyl (fwqUp (- n 1) p) 'anr)))
		(define (fwqCp n) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom (fwqUp n 'anl))))
		(define (fwqBin h path hF hQ ee)
			(fwqOp h '(r)
				(fwqPut 'x2 'x
					(fwqPut 'y2 'y
						(list 'orld
							(list 'iand
								(list 'mEqTrd (fwqUp 2 (h 6)) (list 'sylc 'ir_pairEq (fwqCp 1) (list 'sylc 'ir_pairEq (fwqCp 0) '(La1i mEqId))))
								(fwqOr path (list 'iand (fwqUp 2 hF) (list 'iand (fwqUp 2 hQ) ee)))))))))
		(define (fwqBin%m h path hF hQ ee)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (mm1-call h 6) (lambda (%v8) (tac-return (fwqUp 2 %v8)))) (lambda (%v9) (tac-return (list 'mEqTrd %v9 (list 'sylc 'ir_pairEq (fwqCp 1) (list 'sylc 'ir_pairEq (fwqCp 0) '(La1i mEqId))))))) (lambda (%v10) (tac-return (list 'iand %v10 (fwqOr path (list 'iand (fwqUp 2 hF) (list 'iand (fwqUp 2 hQ) ee)))))))
								(lambda (%v11) (tac-return (list 'orld %v11))))
							(lambda (%v12) (tac-return (fwqPut 'y2 'y %v12))))
						(lambda (%v13) (tac-return (fwqPut 'x2 'x %v13))))
					(lambda (%v14) (fwqOp%m h '(r) %v14)))))
		(define (fwqEqP h path hF)
			(fwqOp h '(r) (fwIexs '(x y) (list 'orrd (list 'iand hF (fwqOr path '(iand anr (La1i mEqId))))))))
		(define (fwqEqP%m h path hF)
			(mm1-lazy
				(fwqOp%m h '(r)
					(fwIexs '(x y) (list 'orrd (list 'iand hF (fwqOr path '(iand anr (La1i mEqId)))))))))
		(define (fwqKM h) (list 'sylc 'pAddNat '(La1i pTheNat) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3)))))
		(define (fwqKM%m h)
			(mm1-lazy
				(tac-bind
					(tac-bind (tac-bind (mm1-call h 3) (lambda (%v15) (tac-return (list 'Lsyl 'anl %v15))))
						(lambda (%v16) (tac-return (list 'Lsyl 'indNatCv %v16))))
					(lambda (%v17) (tac-return (list 'sylc 'pAddNat '(La1i pTheNat) %v17))))))
		(define (fwqRK h fit) (fwApp 'bk_regRange (fwqKM h) fit))
		(define (fwqRK%m h fit)
			(mm1-lazy (tac-bind (fwqKM%m h) (lambda (%v18) (tac-return (fwApp 'bk_regRange %v18 fit))))))
		# Congruences of the slot codes and their operands
		(theorem F fwQ_cHi ((G wff) (S T class) (h #"G -> S = T")) #"G -> bk_hi S = bk_hi T"
			'(wrCode_iteCong (Lsyl word_ltCongL h) (La1i mEqId) (La1i mEqId)))
		(theorem F fwQ_cLo ((G wff) (S T class) (h #"G -> S = T")) #"G -> bk_lo S = bk_lo T"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ Teqeqd
				(Taddeqd (Tmuleq2d (fwQ_cHi h)) (La1i mEqId)) h))
		(theorem F fwQ_cE3 ((G wff) (B C D B2 D2 class) (hb #"G -> B = B2") (hd #"G -> D = D2"))
			#"G -> bk_e3 B C D = bk_e3 B2 C D2"
			'(wrCode_catCong
				(wrCode_catCong (wrCode_catCong (Lsyl wrCode_oneCong hb) (La1i mEqId))
					(Lsyl wrCode_oneCong hd)) (La1i mEqId)))
		(define (fwqRR hs hd)
			(list 'fwQ_cE3
				(list 'Taddeq2d (list 'Taddeqd (list 'Tmuleq2d (list 'fwQ_cHi hs)) (list 'fwQ_cHi hd)))
				(list 'Taddeq2d (list 'Taddeqd (list 'Tmuleq2d (list 'fwQ_cLo hs)) (list 'fwQ_cLo hd)))))
		(theorem F fwQ_cMovR ((G wff) (S D S2 D2 class) (hs #"G -> S = S2") (hd #"G -> D = D2"))
			#"G -> bk_eMovR S D = bk_eMovR S2 D2"
			(fwqRR 'hs 'hd))
		(theorem F fwQ_cAdd ((G wff) (S D S2 D2 class) (hs #"G -> S = S2") (hd #"G -> D = D2"))
			#"G -> bk_eAdd S D = bk_eAdd S2 D2"
			(fwqRR 'hs 'hd))
		(theorem F fwQ_cSub ((G wff) (S D S2 D2 class) (hs #"G -> S = S2") (hd #"G -> D = D2"))
			#"G -> bk_eSub S D = bk_eSub S2 D2"
			(fwqRR 'hs 'hd))
		(theorem F fwQ_cMovI ((G wff) (R X Y class) (h #"G -> X = Y")) #"G -> bk_eMovI R X = bk_eMovI R Y"
			'(wrCode_catCong (La1i mEqId) (Lsyl wrCode_le64Cong h)))
		(theorem F fwQ_cAtL ((G wff) (A B J class) (h #"G -> A = B")) #"G -> bk_at A J = bk_at B J"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq2d @ fwC_nth h (La1i mEqId) (La1i mEqId)))
		(theorem F fwQ_cTgt ((G wff) (L J M X Y class) (h #"G -> X = Y"))
			#"G -> bk_tgt L J M X = bk_tgt L J M Y"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ aneq2d @ Lsyl Teqeq2 @ !! mAbsCond aux2 @ !! exeqd n @ !!
				exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @ aneq1d @ aneq1d @ aneq1d @ Lsyl Teqeq1 h))
		(theorem F fwQ_cJc2 ((G wff) (L J M X Y A B O Q E class) (hx #"G -> X = Y") (ha #"G -> A = B"))
			#"G -> (bk_jcode L J M X A O Q E <-> bk_jcode L J M Y B O Q E)"
			(mm1-proof
				(let* ((wb '(Lsyl lit_belowLen (fwC_len ha))) (t0 '(Taddeqd (fwC_len ha) (fwC_len ha))))
					(refine
						`(oreqd
							(oreqd
								(oreqd (!! exeqd t (aneqd (aneq1d ,wb) (Lsyl Teqeq2 (fwQ_cMovR (fwQ_cRegOf (fwQ_cAtL ha)) (La1i mEqId))))) (!! exeqd t (aneq1d (aneqd ,wb (Lsyl Teqeq2 (Taddeq2d (Taddeqd (fwC_len ha) (La1i mEqId))))))))
								(aneqd (Lsyl Teqeq2 (Taddeq2d ,t0)) (Lsyl Teqeq2 (fwQ_cMovI (Taddeq2d (Tmuleq2d (fwC_sum (La1i mEqId) (fwQ_cTgt hx))))))))
							(aneq1d (Lsyl Teqeq2 (Taddeq2d (Taddeqd ,t0 (La1i mEqId))))))))))
		# Operation phases
		(theorem F fwQ_pConst ((L class) (j m q set) (bound f a k l set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> (f = ir_fConst1 l \/ f = ir_fConst64 l) -> (pNat l /\ paLT l word_mod64) -> q = mz -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 9 k))))
					(let* ((r (fwqRK h (h 9))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
							(fwExps 9
								(fwqFin h (fwqOp h '(l l) (fwqPut 'l2 'l (let* ((c (list 'Lsyl 'Teqeq2 (list 'sylc 'ir_pairEq '(La1i mEqId) (fwqCp 0))))) (list 'iand (list 'mpbid (list 'oreqd c c) (fwqUp 1 (h 6))) (list 'iand (fwqUp 1 (h 8)) (list 'fwQ_cMovI (fwqCp 0))))))) (fwqSeq (fwApp 'bk_eMovISeq (list 'Lsyl 'anl r) (list 'Lsyl 'anr r) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)))))))))))
		(theorem F fwQ_pAddr ((L class) (j m q set) (bound f a k v s set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> f = ir_fAddr v s -> q = mz -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 7 k))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						(fwExps 7
							(fwqFin h
								(fwqOp h '(l r) (fwIexs '(v s) (list 'iand (h 6) (list 'iand (h 7) '(La1i mEqId)))))
								'(La1i (ax_mp bk_eNopSeq fwQ_both))))))))
		(theorem F fwQ_pAS ((L class) (j m q set) (bound f a k x y set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> a = ir_l2 x y -> pNat (bk_regOf (bk_k L j) m x) /\ paLT (bk_regOf (bk_k L j) m x) u10 -> pNat (bk_regOf (bk_k L j) m y) /\ paLT (bk_regOf (bk_k L j) m y) u10 -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1))) -> (f = ir_fAdd64 \/ f = ir_fSub64) -> ((q = mz \/ q = u1) \/ q = u2) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let*
					((h (lambda (k) (fwQ '(l) 10 k))) (hh (lambda (k) (fwQ '(l l) 10 k)))
						(rcx `((La1i tu1) (La1i ,(fwLt 1 16)))))
					(let*
						((rx
								(mm1-efn (lambda (h) (mm1-lazy (tac-bind (tac-bind (mm1-call h 7) (lambda (%v19) (tac-return (list 'Lsyl 'anl %v19)))) (lambda (%v21) (tac-bind (tac-bind (mm1-call h 7) (lambda (%v20) (tac-return (list 'Lsyl 'anr %v20)))) (lambda (%v22) (tac-return (list %v21 %v22))))))))))
							(ry
								(mm1-efn (lambda (h) (mm1-lazy (tac-bind (tac-bind (mm1-call h 8) (lambda (%v23) (tac-return (list 'Lsyl 'anl %v23)))) (lambda (%v25) (tac-bind (tac-bind (mm1-call h 8) (lambda (%v24) (tac-return (list 'Lsyl 'anr %v24)))) (lambda (%v26) (tac-return (list %v25 %v26)))))))))))
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (mm1-call rx h) (lambda (%v27) (tac-return (fwCat %v27 rcx)))) (lambda (%v28) (tac-return (mm1-apply-spread fwApp 'bk_eMovRSeq %v28)))) (lambda (%v29) (tac-return (fwqSeq %v29))))
								(lambda (%v30) (tac-return (fwqFin h (fwqBin h '(l l l) (list 'orld (h 10)) 'anr (list 'fwQ_cMovR (list 'fwQ_cRegOf (fwqCp 1)) '(La1i mEqId))) %v30))))
							(lambda (c0)
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call ry hh) (lambda (%v31) (tac-return (fwCat %v31 rcx)))) (lambda (%v32) (tac-return (mm1-apply-spread fwApp 'bk_eAddSeq %v32)))) (lambda (%v33) (tac-return (fwqSeq %v33)))) (lambda (%v34) (tac-return (fwqFin hh (fwqBin hh '(l l r) 'anr (fwP 'l 'r) (list 'fwQ_cAdd (list 'fwQ_cRegOf (fwqCp 0)) '(La1i mEqId))) %v34)))) (lambda (cA) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call ry hh) (lambda (%v35) (tac-return (fwCat %v35 rcx)))) (lambda (%v36) (tac-return (mm1-apply-spread fwApp 'bk_eSubSeq %v36)))) (lambda (%v37) (tac-return (fwqSeq %v37)))) (lambda (%v38) (tac-return (fwqFin hh (fwqBin hh '(l r) '(orld anr) (fwP 'l 'r) (list 'fwQ_cSub (list 'fwQ_cRegOf (fwqCp 0)) '(La1i mEqId))) %v38)))) (lambda (cS) (let ((c2 (let* ((r (fwqRK h (h 9)))) (fwqFin h (fwqBin h '(r) (h 10) 'anr '(La1i mEqId)) (fwqSeq (fwApp 'bk_eMovRSeq '(La1i tu1) `(La1i ,(fwLt 1 16)) (list 'Lsyl 'anl r) (list 'Lsyl 'anr r))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32) (fwExps 10 (list 'eord (list 'eord (list 'exp c0) (list 'exp (list 'Lmpd (h 10) (list 'eord (list 'exp cA) (list 'exp cS))))) (list 'exp c2)))))))))))))))
		(theorem F fwQ_pEq ((L class) (j m q set) (bound f a k x y set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> a = ir_l2 x y -> pNat (bk_regOf (bk_k L j) m x) /\ paLT (bk_regOf (bk_k L j) m x) u10 -> pNat (bk_regOf (bk_k L j) m y) /\ paLT (bk_regOf (bk_k L j) m y) u10 -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1))) -> f = ir_fEq64 -> ((((q = mz \/ q = u1) \/ q = u2) \/ q = Tb1 u1) \/ q = u4) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l) 10 k))) (rcx `((La1i tu1) (La1i ,(fwLt 1 16)))))
					(let* ((r (fwqRK h (h 9))))
						(let*
							((c0 (fwqFin h (fwqBin h '(l l l) (list 'orrd (h 10)) 'anr (list 'fwQ_cMovR (list 'fwQ_cRegOf (fwqCp 1)) '(La1i mEqId))) (fwqSeq (fwApp 'bk_eMovRSeq (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) '(La1i tu1) `(La1i ,(fwLt 1 16))))))
								(c1 (fwqFin h (fwqBin h '(l r) (list 'orrd (h 10)) 'anr (list 'fwQ_cSub (list 'fwQ_cRegOf (fwqCp 0)) '(La1i mEqId))) (fwqSeq (fwApp 'bk_eSubSeq (list 'Lsyl 'anl (h 8)) (list 'Lsyl 'anr (h 8)) '(La1i tu1) `(La1i ,(fwLt 1 16))))))
								(c2 (fwqFin h (fwqEqP h '(l l) (h 10)) (fwqSeq (fwApp 'bk_eMovISeq (list 'Lsyl 'anl r) (list 'Lsyl 'anr r) '(La1i tu1) `(La1i ,(fwLt 1 18446744073709551616))))))
								(c3 (fwqFin h (fwqEqP h '(l r) (h 10)) (fwqSeq `(La1i (ax_mp ,(fwLt 18 256) (ax_mp ,(fwNat 18) bk_eJrcxzSeq))))))
								(c4 (fwqFin h (fwqEqP h '(r) (h 10)) (fwqSeq (fwApp 'bk_eMovISeq (list 'Lsyl 'anl r) (list 'Lsyl 'anr r) '(La1i pZeroNat) `(La1i ,(fwLt 0 18446744073709551616)))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43)
								(fwExps 10 (list 'eord (list 'eord (list 'eord (list 'eord (list 'exp c0) (list 'exp c1)) (list 'exp c2)) (list 'exp c3)) (list 'exp c4)))))))))
		(theorem F fwQ_pExit ((L class) (j m q set) (bound x set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_exit x -> pNat (bk_regOf (bk_k L j) m x) /\ paLT (bk_regOf (bk_k L j) m x) u10 -> ((q = mz \/ q = u1) \/ q = u2) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l) 6 k))))
					(let*
						((ins
								(lambda (path ee) (fwqOr '(l l r) (fwqPut 'x2 'x (list 'iand (list 'mEqTrd (fwqUp 1 (h 5)) (list 'sylc 'ir_pairEq '(La1i mEqId) (fwqCp 0))) (fwqOr path (list 'iand (fwqUp 1 'anr) ee))))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33)
							(fwExps 6
								(list 'eord (list 'eord (list 'exp (fwqFin h (ins '(l l) (list 'fwQ_cMovR (list 'fwQ_cRegOf (fwqCp 0)) '(La1i mEqId))) (fwqSeq (fwApp 'bk_eMovRSeq (list 'Lsyl 'anl (h 6)) (list 'Lsyl 'anr (h 6)) `(La1i ,(fwNat 7)) `(La1i ,(fwLt 7 16)))))) (list 'exp (fwqFin h (ins '(l r) '(La1i mEqId)) (fwqSeq (fwApp 'bk_eMovISeq '(La1i pZeroNat) `(La1i ,(fwLt 0 16)) `(La1i ,(fwNat 60)) `(La1i ,(fwLt 60 18446744073709551616))))))) (list 'exp (fwqFin h (ins '(r) '(La1i mEqId)) '(La1i (ax_mp bk_eSysSeq fwQ_both)))))))))))
		(theorem F fwQ_pBr ((L class) (j m q set) (bound x x1 a1 x2 a2 set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> pNat (bk_regOf (bk_k L j) m x) /\ paLT (bk_regOf (bk_k L j) m x) u10 -> paLT (bk_len a1) (Tb1 u2) -> (q = mz \/ q = u1) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l) 7 k))))
					(let*
						((ins
								(lambda (path ee) (fwqOr '(r) (fwqPut 'xx 'x (list 'Lsyl '(!! iex x1) (fwqPut 'aa 'a1 (list 'Lsyl '(!! iex x2) (list 'Lsyl '(!! iex a2) (list 'iand (list 'mEqTrd (fwqUp 2 (h 5)) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (fwqCp 1) (list 'sylc 'ir_pairEq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (fwqCp 0))) '(La1i mEqId))))) (fwqOr path (list 'iand (fwqUp 2 'anr) ee)))))))))))
							(nA `(La1i (pMulNat ,(fwNat 20) pTheNat))))
						(let*
							((lt1 `(mpbid (La1i (ordLtCongR ,(fwqMul 20 5))) (mpbid (Lsyl word_ltCongL (Dadd02 ,nA)) ,(fwApp 'bkE_dig `(La1i ,(fwNat 20)) '(La1i pZeroNat) `(La1i ,(fwLt 0 20)) '(La1i pTheNat) (h 7))))))
							(let*
								((lt2 `(mpbid (Lsyl word_ltCongL (Daddcom (La1i ,(fwNat 28)) ,nA)) (mpbid (La1i (ordLtCongR ,(fwAdd 28 100))) ,(fwApp 'wrW_ltAddL nA `(La1i ,(fwNat 28)) lt1)))))
								(let* ((nB `(La1i (pAddNat (pMulNat ,(fwNat 20) pTheNat) ,(fwNat 28))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16) (fwExps 7 (list 'eord (list 'exp (fwqFin h (ins '(l l l) (list 'fwQ_cMovR (list 'fwQ_cRegOf (fwqCp 1)) '(La1i mEqId))) (fwqSeq (fwApp 'bk_eMovRSeq (list 'Lsyl 'anl (h 6)) (list 'Lsyl 'anr (h 6)) '(La1i tu1) `(La1i ,(fwLt 1 16)))))) (list 'exp (fwqFin h (ins '(l l r) (list 'wrCode_catCong (list 'wrCode_catCong '(La1i mEqId) (list 'Lsyl 'wrCode_oneCong (list 'Taddeqd (list 'Tmuleq2d (list 'fwC_len (fwqCp 0))) '(La1i mEqId)))) '(La1i mEqId))) (fwqSeq (fwApp 'bk_eJrcxzSeq nB (fwApp 'ordTrans nB lt2 (list 'La1i (fwLt 128 256)))))))))))))))))
		(theorem F fwQ_qhAt ((L J class))
			#"fwQH L -> pNat J -> paLT J (bk_nb L) -> x_word (bk_addr (bk_bs L J))"
			(mm1-proof
				(let* ((e `(Taddeq2d (Tmuleq2d (fwC_sum (La1i mEqId) ,(fwP 'r 'r))))))
					(refine
						`(exp
							(exp
								(!! opsUseNat jj ,(fwP 'l 'r) (mpbid (aneqd (Lsyl bNatCong ,e) (Lsyl word_ltCongL ,e)) (Lmpd (mpbird (Lsyl word_ltCongL ,(fwP 'r 'r)) ,(fwP 'l 'r)) (Lmpd (Lsyl indNatCv ,(fwP 'r 'l)) (Lsyl (!! eal jj) ,(fwP 'l 'l 'l))))))))))))
		# Jump phases: the jump at offset `O` is the node, or the then / else jump of a branch
		(def F local fwQsh ((L class) (j m x a set) (O class) (dummy a1 a2 x0 x1 x2 set)) wff
			#"(bk_node L j m = ir_jmp x a /\ O = mz) \/ (E. x0 E. x2 E. a2 (bk_node L j m = ir_br x0 (ir_jmp x a) (ir_jmp x2 a2) /\ O = u2) \/ E. x0 E. x1 E. a1 (bk_node L j m = ir_br x0 (ir_jmp x1 a1) (ir_jmp x a) /\ O = pAdd u2 (bk_jsz a1)))")
		(theorem F fwQ_jIns ((L E class) (j m q x a set) (O class))
			#"fwQsh L j m x a O -> bk_jcode L j m x a O q E -> bk_ins L j m q E"
			(mm1-proof
				(let* ((pe '(La1i mEqId)))
					(let*
						((jc (fwqUp 2 'anr)) (o (fwqUp 2 '(Lsyl anr anl))) (nd (fwqUp 2 '(Lsyl anl anl)))
							(jxa (list 'sylc 'ir_pairEq pe (list 'sylc 'ir_pairEq (fwqCp 1) (fwqCp 0)))))
						(let*
							((jc2 (list 'mpbid (list 'fwQ_cJc2 (fwqCp 1) (fwqCp 0)) (list 'mpbid (list 'fwQ_cJc o) jc))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
								(list 'eori (list 'exp (fwqOr '(l r) (fwqPut 'xc 'x (fwqPut 'ac 'a (list 'iand (list 'mEqTrd nd jxa) jc2))))) (list 'eori (list '!! 'eex 'x0 (list '!! 'eex 'x2 (list '!! 'eex 'a2 (list 'exp (fwqOr '(r) (list 'Lsyl '(!! iex x0) (fwqPut 'xc 'x (fwqPut 'ac 'a (list 'Lsyl '(!! iex x2) (list 'Lsyl '(!! iex a2) (list 'iand (list 'mEqTrd nd (list 'sylc 'ir_pairEq pe (list 'sylc 'ir_pairEq pe (list 'sylc 'ir_pairEq jxa pe)))) (fwqOr '(l r) jc2)))))))))))) (list '!! 'eex 'x0 (list '!! 'eex 'x1 (list '!! 'eex 'a1 (list 'exp (fwqOr '(r) (list 'Lsyl '(!! iex x0) (list 'Lsyl '(!! iex x1) (list 'Lsyl '(!! iex a1) (fwqPut 'xc 'x (fwqPut 'ac 'a (list 'iand (list 'mEqTrd nd (list 'sylc 'ir_pairEq pe (list 'sylc 'ir_pairEq pe (list 'sylc 'ir_pairEq pe jxa)))) (fwqOr '(r) jc2))))))))))))))))))))
		(theorem F fwQ_jc1 ((L class) (j m x a q t set) (O class))
			#"word_below (bk_len a) t -> q = pAdd O (pAdd (bk_len a) t) -> bk_jcode L j m x a O q (bk_eMovR (bk_reg (pAdd (pAdd (bk_k L j) m) t)) (bk_reg t))"
			(mm1-proof
				(let* ((cp (fwqCp 0)))
					(refine
						(list 'exp
							(fwqOr '(l l r)
								(fwqPut 't2 't (list 'iand (list 'iand (list 'mpbid (list 'aneqd (list 'Lsyl 'bFin (list 'Lsyl 'eqcom 'anl)) (list 'Lsyl 'word_ltCongL cp)) (fwqUp 1 'anl)) (list 'mEqTrd (fwqUp 1 'anr) (list 'Taddeq2d (list 'Taddeq2d cp)))) (list 'fwQ_cMovR (list 'Taddeq2d (list 'Taddeq2d cp)) (list 'Taddeq2d cp))))))))))
		(theorem F fwQ_jc1Seq ((L J A M T class))
			#"pNat M -> paLT (pAdd (pAdd (bk_k L J) M) (bk_len A)) (Tb0 (Tb0 (Tb1 u1))) -> paLT (bk_len A) (Tb1 u2) -> pNat T -> paLT T (bk_len A) -> bytes_seq (bk_eMovR (bk_reg (pAdd (pAdd (bk_k L J) M) T)) (bk_reg T)) bk_ten"
			(mm1-proof
				(let* ((nKM `(sylc pAddNat (La1i pTheNat) ,(fwH 5 1))) (nt (fwH 5 4)) (tlt (fwH 5 5)))
					(let* ((s `(sylc pAddNat ,nKM ,nt)))
						(let*
							((r (fwApp 'bk_regRange s (fwApp 'fwQ_lt11 s (list 'bytes_shiftLt nKM nt tlt) (fwH 5 2))))
								(r5 (fwApp 'bk_regRange nt (fwApp 'fwQ_lt11 nt tlt (fwApp 'ordTrans '(La1i pTheNat) (fwH 5 3) (list 'La1i (fwLt 5 12)))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
								(fwExps 5 (fwApp 'bk_eMovRSeq (list 'Lsyl 'anl r) (list 'Lsyl 'anr r) (list 'Lsyl 'anl r5) (list 'Lsyl 'anr r5)))))))))
		(define (fwqJr kk)
			(let* ((g (lambda (d k) (fwQ (fwLs d) 11 k))) (pe '(La1i mEqId)) (cp (fwqCp 0)))
				(let* ((nm (lambda (d) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g d 3))))))
					(let*
						((nKM (lambda (d) (list 'sylc 'pAddNat '(La1i pTheNat) (nm d))))
							(lt5 (lambda (d) (list 'Lsyl (fwP 'l 'r 'r 'l) (g d 6))))
							(fitJ (lambda (d) (list 'Lsyl (fwP 'l 'r 'r 'r) (g d 6)))))
						(let*
							((rt (lambda (d nt tlt) (let* ((s (list 'sylc 'pAddNat (nKM d) nt))) (fwApp 'bk_regRange s (fwApp 'fwQ_lt11 s (list 'bytes_shiftLt (nKM d) nt tlt) (fitJ d))))))
								(wbc (lambda (wb) (list 'mpbid (list 'aneqd (list 'Lsyl 'bFin (list 'Lsyl 'eqcom 'anl)) (list 'Lsyl 'word_ltCongL cp)) (fwqUp 1 wb)))))
							(let*
								((c0 (let* ((ft (fwP 'l 'l 'r 'l)) (tD (fwP 'l 'l 'r 'r)) (dl (fwP 'l 'l 'l 'r))) (let* ((wbt (list 'iand ft (list 'mpbird (list 'Lsyl 'word_ltCongL tD) dl))) (nt (list 'Lsyl 'indNatCv ft))) (let* ((qe (list 'mEqTrd (g 4 10) (list 'Taddeq2d (list 'opsSym tD)))) (rx (fwApp 'fwQ_regArg (nm 4) (g 4 7) (fwP 'r 'r))) (re (list 'fwQ_cRegOf (list 'Lsyl 'bk_nthAt (fwP 'l 'r 'l)))) (r (rt 4 nt (list 'Lsyl 'anr wbt)))) (let* ((rxa (list 'mpbird (list 'aneqd (list 'Lsyl 'bNatCong re) (list 'Lsyl 'word_ltCongL re)) rx))) (let* ((jc (fwqOr '(l l l) (fwqPut 't2 't (list 'iand (list 'iand (wbc wbt) (list 'mEqTrd (fwqUp 1 qe) (list 'Taddeq2d cp))) (list 'fwQ_cMovR (list 'fwQ_cRegOf (list 'fwC_at cp)) (list 'Taddeq2d (list 'Taddeq2d cp)))))))) (list 'exp (list '!! 'opsUseNat 't (g 1 9) (list 'Lmpd (list 'Lmpd (list 'iand (fwP 'r 'l) (list 'mpbird (list 'Lsyl 'word_ltCongL (fwP 'r 'r)) (fwP 'l 'r))) (list 'Lsyl '(!! eal t) (list 'Lsyl 'anr (g 2 6)))) (fwElim '(y) (list 'Lmpd '(Lsyl anr anr) (fwElim '(tw) (fwqFin (lambda (k) (g 4 k)) (fwApp 'fwQ_jIns (g 4 5) jc) (fwqSeq (fwApp 'bk_eMovRSeq (list 'Lsyl 'anl rxa) (list 'Lsyl 'anr rxa) (list 'Lsyl 'anl r) (list 'Lsyl 'anr r)))))))))))))))) (c1 (let* ((ft (fwP 'r 'l)) (et (fwP 'r 'r)) (nt `(Lsyl indNatCv ,(fwP 'r 'l)))) (let* ((tlt (list 'bytes_catUnshift '(La1i pTheNat) nt '(La1i pTheNat) et (list 'Lsyl 'anr (fwP 'l 'r))))) (let* ((wbt (list 'iand ft tlt)) (qe (list 'mEqTrd (g 2 10) (list 'Taddeq2d (list 'opsSym et)))) (r (rt 2 nt tlt)) (rt5 (fwApp 'bk_regRange nt (fwApp 'fwQ_lt11 nt tlt (fwApp 'ordTrans '(La1i pTheNat) (lt5 2) (list 'La1i (fwLt 5 12))))))) (let* ((jc (fwApp 'fwQ_jc1 wbt qe))) (list 'exp (list 'Lmpd '(Lsyl anl anr) (fwElim '(t) (fwqFin (lambda (k) (g 2 k)) (fwApp 'fwQ_jIns (g 2 5) jc) (fwqSeq (fwApp 'fwQ_jc1Seq (nm 2) (fitJ 2) (lt5 2) nt tlt))))))))))) (c2 (let* ((xw (fwApp 'fwQ_qhAt 'anr '(La1i pTheNat) (list 'Lsyl 'fwQ_tgtLt (g 2 1))))) (list 'exp (fwqFin (lambda (k) (g 1 k)) (fwApp 'fwQ_jIns (g 1 5) (fwqOr '(l r) (list 'iand (list 'mEqTrd (g 1 10) '(Taddeq2d anr)) pe))) (list 'iand '(La1i fwQ_movIB) (list 'exp (fwApp 'bk_eMovISeq '(La1i tu1) (list 'La1i (fwLt 1 16)) (list 'Lsyl 'anl xw) (list 'Lsyl 'anr xw)))))))) (c3 (list 'exp (fwqFin (lambda (k) (g 1 k)) (fwApp 'fwQ_jIns (g 1 5) (fwqOr '(r) (list 'iand (list 'mEqTrd (g 1 10) '(Taddeq2d anr)) pe))) '(La1i (ax_mp bk_eJmpSeq fwQ_both))))))
								(car (cdr (if (= kk 0) c0 (if (= kk 1) c1 (if (= kk 2) c2 c3)))))))))))
		(theorem F fwQ_jr0 ((L class) (j m q set) (bound x a set) (O D class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> fwQsh L j m x a O -> bk_jmpOk L j m x a -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> pNat O -> pNat D -> q = pAdd O D -> paLT D (bk_jsz a) -> paLT D (bk_len a) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24) (fwExps 12 (fwqJr 0))))
		(theorem F fwQ_jr1 ((L class) (j m q set) (bound x a set) (O D class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> fwQsh L j m x a O -> bk_jmpOk L j m x a -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> pNat O -> pNat D -> q = pAdd O D -> paLT D (bk_jsz a) -> (word_le (bk_len a) D /\ paLT D (Tb0 (bk_len a))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24) (fwExps 12 (fwqJr 1))))
		(theorem F fwQ_jr2 ((L class) (j m q set) (bound x a set) (O D class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> fwQsh L j m x a O -> bk_jmpOk L j m x a -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> pNat O -> pNat D -> q = pAdd O D -> paLT D (bk_jsz a) -> D = Tb0 (bk_len a) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(with-dummies (aux1 aux2) (fwExps 12 (fwqJr 2))))
		(theorem F fwQ_jr3 ((L class) (j m q set) (bound x a set) (O D class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> fwQsh L j m x a O -> bk_jmpOk L j m x a -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> pNat O -> pNat D -> q = pAdd O D -> paLT D (bk_jsz a) -> D = pAdd (Tb0 (bk_len a)) u1 -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(with-dummies (aux1) (fwExps 12 (fwqJr 3))))
		(theorem F fwQ_jr ((L class) (j m q set) (bound x a set) (O D class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> fwQsh L j m x a O -> bk_jmpOk L j m x a -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> pNat O -> pNat D -> q = pAdd O D -> paLT D (bk_jsz a) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let*
					((br
							(lambda (th)
								(list 'exp (mm1-apply-spread fwApp th (fwCat (map (lambda (k) (fwQ '(l) 11 k)) '(1 2 3 4 5 6 7 8 9 10 11)) '(anr)))))))
					(with-dummies (aux1 aux2)
						(fwExps 11
							(list 'Lmpd (fwApp 'fwQ_jsplit (fwH 11 9) '(La1i pTheNat) (fwH 11 11))
								(list 'eord (list 'eord (br 'fwQ_jr0) (br 'fwQ_jr1)) (list 'eord (br 'fwQ_jr2) (br 'fwQ_jr3)))))))))
		# Node kinds: the slot count bounds the phase
		(define (fwqNq h) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 4))))
		(define (fwqNq%m h)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-call h 4) (lambda (%v39) (tac-return (list 'Lsyl 'anl %v39))))
					(lambda (%v40) (tac-return (list 'Lsyl 'indNatCv %v40))))))
		(define (fwqQlt h sz) (list 'mpbid (list 'Lsyl 'ordLtCongR sz) (list 'Lsyl 'anr (h 4))))
		(define (fwqQlt%m h sz)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-call h 4) (lambda (%v41) (tac-return (list 'Lsyl 'anr %v41))))
					(lambda (%v42) (tac-return (list 'mpbid (list 'Lsyl 'ordLtCongR sz) %v42))))))
		(define (fwqNm h) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3))))
		(define (fwqNm%m h)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-call h 3) (lambda (%v43) (tac-return (list 'Lsyl 'anl %v43))))
					(lambda (%v44) (tac-return (list 'Lsyl 'indNatCv %v44))))))
		(define (fwqG4 h) (list (h 1) (h 2) (h 3) (h 4)))
		(define (fwqG4%m h)
			(mm1-lazy
				(tac-bind (mm1-call h 1)
					(lambda (%v45)
						(tac-bind (mm1-call h 2)
							(lambda (%v46)
								(tac-bind (mm1-call h 3) (lambda (%v47) (tac-bind (mm1-call h 4) (lambda (%v48) (tac-return (list %v45 %v46 %v47 %v48))))))))))))
		(theorem F fwQ_split2 ((Q class)) #"pNat Q -> (Q = mz \/ Q = u1) \/ word_le u2 Q"
			'(Lmpd (sylc bkT_tri (La1i tu2) Lid) @ eord
				(eord (exp @ orrd @ word_leI (La1i pZeroNat) (mEqTrd (Dadd02 (La1i tu2)) (opsSym anr)))
					(exp @ orld @ sylc fwQ_q2 anl anr)) (exp @ orrd @ word_ltLe (La1i tu2) anr)))
		(theorem F fwQ_kC1 ((L class) (j m q set) (bound f a k l set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> ((f = ir_fConst1 l /\ a = cz) /\ word_below word_mod1 l) -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 7 k))))
					(let* ((fc (list 'Lsyl 'anl (list 'Lsyl 'anl (h 6)))) (wb (list 'Lsyl 'anr (h 6))))
						(let*
							((nl (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wb)))
								(sz (fwApp 'bk_sizeK1 (h 5) (list 'orld (list 'orld (list 'Lsyl '(!! iex l) fc))))))
							(with-dummies (aux1 aux2)
								(fwExps 7 (mm1-apply-spread fwApp 'fwQ_pConst (fwCat (fwqG4 h) (list (h 5) (list 'orld fc) (list 'iand nl (fwApp 'ordTrans nl (list 'Lsyl 'anr wb) (list 'La1i (fwLt 2 18446744073709551616)))) (fwApp 'fwQ_q1 (fwqNq h) (fwqQlt h sz)) (h 7)))))))))))
		(theorem F fwQ_kC64 ((L class) (j m q set) (bound f a k l set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l) -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 7 k))))
					(let* ((fc (list 'Lsyl 'anl (list 'Lsyl 'anl (h 6)))) (wb (list 'Lsyl 'anr (h 6))))
						(let*
							((nl (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wb)))
								(sz (fwApp 'bk_sizeK1 (h 5) (list 'orld (list 'orrd (list 'Lsyl '(!! iex l) fc))))))
							(with-dummies (aux1 aux2)
								(fwExps 7 (mm1-apply-spread fwApp 'fwQ_pConst (fwCat (fwqG4 h) (list (h 5) (list 'orrd fc) (list 'iand nl (list 'Lsyl 'anr wb)) (fwApp 'fwQ_q1 (fwqNq h) (fwqQlt h sz)) (h 7)))))))))))
		(theorem F fwQ_kAddr ((L class) (j m q set) (bound f a k v s set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> f = ir_fAddr v s -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 6 k))))
					(let* ((sz (fwApp 'bk_sizeK1 (h 5) (list 'orrd (fwIexs '(v s) (h 6))))))
						(with-dummies (aux1)
							(fwExps 6
								(mm1-apply-spread fwApp 'fwQ_pAddr (fwCat (fwqG4 h) (list (h 5) (h 6) (fwApp 'fwQ_q1 (fwqNq h) (fwqQlt h sz)))))))))))
		(theorem F fwQ_kBin ((L class) (j m q set) (bound f a k x y set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_op f a k -> a = ir_l2 x y -> bk_arg L j m x (ir_tWord ir_w64) -> bk_arg L j m y (ir_tWord ir_w64) -> paLT (pAdd (bk_k L j) m) (Tb1 (Tb1 (Tb0 u1))) -> ((f = ir_fEq64 \/ f = ir_fAdd64) \/ f = ir_fSub64) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l) 9 k))))
					(let* ((nKM (list 'sylc 'pAddNat '(La1i pTheNat) (fwqNm h))))
						(let* ((f12 (fwApp 'ordTrans nKM (h 9) (list 'La1i (fwLt 11 12)))))
							(let*
								((rx (fwApp 'fwQ_regArg (fwqNm h) f12 (h 7))) (ry (fwApp 'fwQ_regArg (fwqNm h) f12 (h 8))) (s3 (lambda (fd) (fwApp 'fwQ_q3 (fwqNq h) (fwqQlt h (fwApp 'bk_sizeK3 (h 5) fd))))))
								(let* ((as (lambda (fd) (list 'exp (mm1-apply-spread fwApp 'fwQ_pAS (fwCat (fwqG4 h) (list (h 5) (h 6) rx ry (h 9) fd (s3 fd)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (fwExps 9 (list 'eord (list 'eord (list 'exp (mm1-apply-spread fwApp 'fwQ_pEq (fwCat (fwqG4 h) (list (h 5) (h 6) rx ry (h 9) 'anr (fwApp 'fwQ_q5 (fwqNq h) (fwqQlt h (list 'Lsyl 'bk_sizeK5 (list 'mEqTrd (h 5) '(bkN_opEq anr (La1i mEqId) (La1i mEqId)))))))))) (as '(orld anr))) (as '(orrd anr))))))))))))
		(theorem F fwQ_kExit ((L class) (j m q set) (bound x set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_exit x -> bk_arg L j m x (ir_tWord ir_w1) -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 7 k))))
					(refine
						(fwExps 7
							(mm1-apply-spread fwApp 'fwQ_pExit
								(fwCat (fwqG4 h) (list (h 5) (fwApp 'fwQ_regArg (fwqNm h) (h 7) (h 6)) (fwApp 'fwQ_q3 (fwqNq h) (fwqQlt h (list 'Lsyl 'bk_sizeExit (h 5))))))))))))
		(theorem F fwQ_kJmp ((L class) (j m q set) (bound x a set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_jmp x a -> bk_jmpOk L j m x a -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 7 k))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(fwExps 7
							(mm1-apply-spread fwApp 'fwQ_jr
								(fwCat (fwqG4 h) (list (list 'orld (list 'iand (h 5) '(La1i mEqId))) (h 6) (h 7) '(La1i pZeroNat) (fwqNq h) (list 'opsSym (list 'Dadd01 (fwqNq h))) (fwqQlt h (list 'Lsyl 'bk_sizeJmp (h 5)))))))))))
		(theorem F fwQ_kBrE ((L class) (j m q set) (bound x x1 a1 x2 a2 d set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_jmpOk L j m x2 a2 -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> finiteNat d -> pAdd u2 d = q -> paLT d (pAdd (bk_jsz a1) (bk_jsz a2)) -> word_le (bk_jsz a1) d -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let*
					((h (lambda (k) (fwQ '(l) 10 k))) (nJ '(La1i bkZ_jszNat))
						(ne `(Lsyl indNatCv ,(fwP 'r 'l))))
					(with-dummies (aux1 aux2)
						(fwExps 10
							(fwElim '(e)
								(mm1-apply-spread fwApp 'fwQ_jr (fwCat (fwqG4 h) (list (list 'orrd (list 'orrd (list 'Lsyl '(!! iex x) (list 'Lsyl '(!! iex x1) (fwqPut 'ab 'a1 (list 'iand (list 'mEqTrd (fwqUp 1 (h 5)) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (fwqCp 0))) '(La1i mEqId))))) (list 'Taddeq2d (list 'Taddeqd (list 'Taddeqd (list 'fwC_len (fwqCp 0)) (list 'fwC_len (fwqCp 0))) '(La1i mEqId))))))))) (h 6) (h 7) '(La1i (pAddNat tu2 bkZ_jszNat)) ne (list 'mEqTrd (list 'opsSym (h 9)) (list 'mEqTrd (list 'Taddeq2d (list 'opsSym (fwP 'r 'r))) (list 'opsSym (list 'Daddass '(La1i tu2) nJ ne)))) (list 'bytes_catUnshift nJ ne nJ (fwP 'r 'r) (h 10)))))))))))
		(theorem F fwQ_kBrJ ((L class) (j m q set) (bound x x1 a1 x2 a2 d set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_jmpOk L j m x1 a1 -> bk_jmpOk L j m x2 a2 -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> finiteNat d -> pAdd u2 d = q -> paLT q (pAdd u2 (pAdd (bk_jsz a1) (bk_jsz a2))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l) 11 k))) (h0 (lambda (k) (fwH 11 k))) (nJ '(La1i bkZ_jszNat)))
					(let*
						((nd
								(mm1-efn (lambda (h) (mm1-lazy (tac-bind (mm1-call h 9) (lambda (%v49) (tac-return (list 'Lsyl 'indNatCv %v49)))))))))
						(let*
							((dlt (mm1-efn (lambda (h) (mm1-lazy (tac-bind (mm1-call nd h) (lambda (%v50) (tac-bind (mm1-call h 10) (lambda (%v51) (tac-bind (mm1-call h 11) (lambda (%v52) (tac-return (list 'bytes_catUnshift '(La1i tu2) %v50 '(La1i (pAddNat bkZ_jszNat bkZ_jszNat)) %v51 %v52))))))))))))
								(els (mm1-efn (lambda (le) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nd h) (lambda (%v53) (tac-return (list 'bytes_catUnshift '(La1i tu2) %v53 '(La1i (pAddNat bkZ_jszNat bkZ_jszNat)) (h 10) (h 11))))) (lambda (%v54) (tac-return (list (h 5) (h 7) (h 8) (h 9) (h 10) %v54 le)))) (lambda (%v55) (tac-return (fwCat (fwqG4 h) %v55)))) (lambda (%v56) (tac-return (mm1-apply-spread fwApp 'fwQ_kBrE %v56)))) (lambda (%v57) (tac-return (list 'exp %v57)))))))))
							(mm1-with-dummies (aux1 aux2)
								(tac-bind (tac-bind (tac-bind (mm1-call nd h0) (lambda (%v58) (tac-return (fwApp 'bkT_tri nJ %v58)))) (lambda (%v67) (tac-bind (tac-bind (tac-bind (mm1-call els (list 'word_leI '(La1i pZeroNat) (list 'mEqTrd (list 'Dadd02 nJ) '(opsSym anr)))) (lambda (%v63) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nd h) (lambda (%v59) (tac-return (list (list 'orrd (list 'orld (fwIexs '(x x2 a2) (list 'iand (h 5) '(La1i mEqId))))) (h 6) (h 8) '(La1i tu2) %v59 (list 'opsSym (h 10)) 'anr)))) (lambda (%v60) (tac-return (fwCat (fwqG4 h) %v60)))) (lambda (%v61) (tac-return (mm1-apply-spread fwApp 'fwQ_jr %v61)))) (lambda (%v62) (tac-return (list 'exp %v62)))) (lambda (%v64) (tac-return (list 'eord %v63 %v64)))))) (lambda (%v65) (tac-bind (mm1-call els (list 'word_ltLe nJ 'anr)) (lambda (%v66) (tac-return (list 'eord %v65 %v66)))))) (lambda (%v68) (tac-return (list 'Lmpd %v67 %v68)))))) (lambda (%v69) (tac-return (fwExps 11 %v69))))))))))
		(theorem F fwQ_kBr ((L class) (j m q set) (bound x x1 a1 x2 a2 set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_arg L j m x (ir_tWord ir_w1) -> bk_jmpOk L j m x1 a1 -> bk_jmpOk L j m x2 a2 -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1))) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwQ '(l) 9 k))) (h0 (lambda (k) (fwH 9 k))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						(fwExps 9
							(list 'Lmpd (fwApp 'fwQ_split2 (fwqNq h0))
								(list 'eord (list 'exp (mm1-apply-spread fwApp 'fwQ_pBr (fwCat (fwqG4 h) (list (h 5) (fwApp 'fwQ_regArg (fwqNm h) (h 9) (h 6)) (list 'Lsyl (fwP 'l 'r 'r 'l) (h 7)) 'anr)))) (fwElim '(d) (mm1-apply-spread fwApp 'fwQ_kBrJ (fwCat (fwqG4 h) (list (h 5) (h 7) (h 8) (h 9) (fwP 'r 'l) (fwP 'r 'r) (fwqQlt h (list 'Lsyl 'bk_sizeBr (h 5))))))))))))))
		# The core: every phase, with block and node bound
		(define (fwqBlk h) (list 'Lmpd (h 2) (list 'Lsyl '(!! eal j) (list 'Lsyl 'anrl (h 1)))))
		(define (fwqBlk%m h)
			(mm1-lazy
				(tac-bind (mm1-call h 2)
					(lambda (%v73)
						(tac-bind
							(tac-bind
								(tac-bind (mm1-call h 1) (lambda (%v71) (tac-return (list 'Lsyl 'anrl %v71))))
								(lambda (%v72) (tac-return (list 'Lsyl '(!! eal j) %v72))))
							(lambda (%v74) (tac-return (list 'Lmpd %v73 %v74))))))))
		(define (fwqNj h) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2))))
		(define (fwqNj%m h)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-call h 2) (lambda (%v75) (tac-return (list 'Lsyl 'anl %v75))))
					(lambda (%v76) (tac-return (list 'Lsyl 'indNatCv %v76))))))
		(theorem F fwQ_coreOp ((bound j m set) (L class) (q set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> paLT m (bk_n L j) -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let*
					((h0 (lambda (k) (fwH 5 k))) (h (lambda (k) (fwQ '(l) 5 k)))
						(h2 (lambda (k) (fwQ '(l l) 5 k))))
					(let*
						((fit
								(mm1-efn (lambda (h) (mm1-lazy (tac-bind (mm1-call h 1) (lambda (%v78) (tac-bind (fwqNj%m h) (lambda (%v79) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v77) (tac-return (list 'Lsyl 'anr %v77)))) (lambda (%v80) (tac-bind (fwqNm%m h) (lambda (%v81) (tac-bind (mm1-call h 5) (lambda (%v82) (tac-return (fwApp 'fwQ_fitOp %v78 %v79 %v80 %v81 %v82)))))))))))))))))
						(let*
							((opok (list 'Lmpd (list 'iand (list 'Lsyl 'anl (h0 3)) (h0 5)) (list 'Lsyl '(!! eal m) (list 'Lsyl 'anl (list 'Lsyl 'anrr (fwqBlk h0))))))
								(kc (mm1-efn (lambda (th) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call fit h2) (lambda (%v83) (tac-return (list (fwP 'l 'r) 'anr %v83)))) (lambda (%v84) (tac-return (fwCat (fwqG4 h2) %v84)))) (lambda (%v85) (tac-return (mm1-apply-spread fwApp th %v85)))) (lambda (%v86) (tac-return (fwElim '(l) %v86)))))))))
							(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call kc 'fwQ_kC1) (lambda (%v87) (tac-bind (mm1-call kc 'fwQ_kC64) (lambda (%v88) (tac-return (list 'eord %v87 %v88)))))) (lambda (%v95) (tac-bind (tac-bind (tac-bind (tac-bind (let* ((h3 (lambda (k) (fwQ '(l l l) 5 k)))) (tac-bind (tac-bind (tac-bind (mm1-call fit h3) (lambda (%v89) (tac-return (list (fwP 'l 'l 'r) (fwP 'r 'l) (fwP 'r 'r 'l) (fwP 'r 'r 'r) %v89 (fwP 'l 'r))))) (lambda (%v90) (tac-return (fwCat (fwqG4 h3) %v90)))) (lambda (%v91) (tac-return (mm1-apply-spread fwApp 'fwQ_kBin %v91))))) (lambda (%v92) (tac-return (fwElim '(x y) %v92)))) (lambda (%v93) (tac-return (list 'exp %v93)))) (lambda (%v94) (tac-return (list 'impd %v94)))) (lambda (%v96) (tac-return (list 'eord %v95 %v96)))))) (lambda (%v97) (tac-return (list 'eord %v97 (fwElim '(v s) (mm1-apply-spread fwApp 'fwQ_kAddr (fwCat (fwqG4 h2) (list (fwP 'l 'r) (fwP 'r 'l 'l))))))))) (lambda (%v98) (tac-return (list 'exp %v98)))) (lambda (%v99) (tac-return (list 'Lsyl %v99 'anl)))) (lambda (%v100) (tac-return (list 'Lmpd '(Lsyl anl anr) %v100)))) (lambda (%v101) (tac-return (list 'Lmpd '(Lsyl anr anr) %v101)))) (lambda (%v102) (tac-return (fwElim '(f a k) %v102)))) (lambda (%v103) (tac-return (list 'Lmpd opok %v103)))) (lambda (%v104) (tac-return (fwExps 5 %v104))))))))))
		(theorem F fwQ_coreT ((bound j m set) (L class) (q set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> m = bk_n L j -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h0 (lambda (k) (fwH 5 k))) (h (lambda (k) (fwQ '(l) 5 k))))
					(let*
						((fit
								(mm1-efn (lambda (h) (mm1-lazy (tac-bind (mm1-call h 1) (lambda (%v108) (tac-bind (fwqNj%m h) (lambda (%v109) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v106) (tac-return (list 'Lsyl 'anr %v106)))) (lambda (%v110) (tac-bind (fwqNm%m h) (lambda (%v111) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v107) (tac-return (list 'Lsyl 'anr %v107)))) (lambda (%v112) (tac-return (fwApp 'fwQ_fitT %v108 %v109 %v110 %v111 %v112))))))))))))))))
							(nd
								(mm1-efn (lambda (h nn) (mm1-lazy (tac-bind (tac-bind (mm1-call h 5) (lambda (%v113) (tac-return (list 'fwC_node '(La1i mEqId) %v113)))) (lambda (%v114) (tac-return (list 'mEqTrd %v114 nn))))))))
							(cg
								(mm1-efn (lambda (h e) (mm1-lazy (tac-bind (tac-bind (mm1-call h 5) (lambda (%v115) (tac-return (list 'fwQ_cJmpOk %v115)))) (lambda (%v116) (tac-return (list 'mpbird %v116 e)))))))))
						(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nd h (fwP 'r 'l)) (lambda (%v117) (tac-bind (mm1-call fit h) (lambda (%v118) (tac-return (list %v117 (list 'mpbird (list 'fwQ_cArg (h 5)) (fwP 'r 'r)) %v118)))))) (lambda (%v119) (tac-return (fwCat (fwqG4 h) %v119)))) (lambda (%v120) (tac-return (mm1-apply-spread fwApp 'fwQ_kExit %v120)))) (lambda (%v121) (tac-return (fwElim '(x) %v121)))) (lambda (%v128) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nd h (fwP 'r 'l)) (lambda (%v122) (tac-bind (mm1-call cg h (fwP 'r 'r)) (lambda (%v123) (tac-bind (mm1-call fit h) (lambda (%v124) (tac-return (list %v122 %v123 %v124)))))))) (lambda (%v125) (tac-return (fwCat (fwqG4 h) %v125)))) (lambda (%v126) (tac-return (mm1-apply-spread fwApp 'fwQ_kJmp %v126)))) (lambda (%v127) (tac-return (fwElim '(x a) %v127)))) (lambda (%v129) (tac-return (list 'eord %v128 %v129)))))) (lambda (%v144) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (let* ((h4 (lambda (k) (fwQ '(l l l) 5 k)))) (tac-bind (tac-bind (tac-bind (mm1-call nd h4 (list 'mEqTrd (fwP 'l 'l 'r) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (fwP 'r 'l 'l) (fwP 'r 'l 'r)))))) (lambda (%v130) (tac-bind (mm1-call cg h4 (fwP 'r 'r 'l)) (lambda (%v131) (tac-bind (mm1-call cg h4 (fwP 'r 'r 'r)) (lambda (%v132) (tac-bind (mm1-call fit h4) (lambda (%v133) (tac-return (list %v130 (list 'mpbird (list 'fwQ_cArg (h4 5)) (fwP 'l 'r)) %v131 %v132 %v133)))))))))) (lambda (%v134) (tac-return (fwCat (fwqG4 h4) %v134)))) (lambda (%v135) (tac-return (mm1-apply-spread fwApp 'fwQ_kBr %v135))))) (lambda (%v136) (tac-return (fwElim '(x1 a1 x2 a2) %v136)))) (lambda (%v137) (tac-return (list 'exp %v137)))) (lambda (%v138) (tac-return (list 'exp %v138)))) (lambda (%v139) (tac-return (list 'Lsyl %v139 'anl)))) (lambda (%v140) (tac-return (list 'Lmpd (fwP 'r 'l) %v140)))) (lambda (%v141) (tac-return (list 'Lmpd (fwP 'r 'r 'l) %v141)))) (lambda (%v142) (tac-return (list 'Lmpd (fwP 'r 'r 'r) %v142)))) (lambda (%v143) (tac-return (fwElim '(x b c) %v143)))) (lambda (%v145) (tac-return (list 'eord %v144 %v145)))))) (lambda (%v146) (tac-return (list 'Lmpd (list 'Lsyl 'anr (list 'Lsyl 'anrr (fwqBlk h0))) %v146))))
								(lambda (%v147) (tac-return (fwExps 5 %v147)))))))))
		(theorem F fwQ_core ((bound j m set) (L class) (q set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> fwQG L (x_at (bk_E L) (bk_idx L j m q))"
			(mm1-proof
				(let* ((h (lambda (k) (fwH 4 k))) (hh (lambda (k) (fwQ '(l) 4 k))))
					(with-dummies (aux1)
						(fwExps 4
							(list 'Lmpd (fwApp 'fw_ltS (fwqNm h) '(La1i pTheNat) (list 'Lsyl 'anr (h 3)))
								(list 'eord (list 'exp (mm1-apply-spread fwApp 'fwQ_coreOp (fwCat (fwqG4 hh) '(anr)))) (list 'exp (mm1-apply-spread fwApp 'fwQ_coreT (fwCat (fwqG4 hh) '(anr)))))))))))
		# An accepted image maps every block start: its first octet is in the code
		(theorem F fwQ_qh ((L class)) #"bk_ok L -> fwQH L"
			(mm1-proof
				(let*
					((ok (fwP 'l 'l 'l 'l 'l)) (nj (fwP 'l 'l 'l 'l 'r)) (ltj (fwP 'l 'l 'l 'r))
						(ez (fwP 'l 'l 'r)) (ew (fwP 'l 'r)))
					(let*
						((src (list 'Lsyl 'anl ok)) (jb (list 'iand (list 'Lsyl 'lit_fin nj) ltj))
							(mb
								(list 'iand (list 'Lsyl 'finiteZero ez) (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Lsyl 'mZeroBridge ez)) '(La1i (ax_mp pTheNat fw_zLtS))))))
						(let*
							((qb (list 'iand (list 'Lsyl 'finiteZero ew) (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Lsyl 'mZeroBridge ew)) (list 'Lsyl 'anr (fwApp 'bk_sizePos src jb mb)))))
								(e1 (list 'mEqTrd (list 'fwC_idx '(La1i mEqId) (list 'Lsyl 'mZeroBridge ez) (list 'Lsyl 'mZeroBridge ew)) '(La1i bk_idxStart))))
							(let* ((idxLt (fwApp 'bk_idxLt src jb mb qb)) (kkbs (fwP 'r 'r)))
								(let* ((body (let* ((u (lambda (p) (list 'Lsyl p 'anl))) (ieq (fwP 'r 'l))) (let* ((kki (list 'mEqTrd (u kkbs) (list 'opsSym (u e1))))) (list 'Lsyl '(sylc x_rxWord (Lsyl bk_imageElf anl) anr) (list 'iand (u ok) (list 'Lsyl 'anl (fwApp 'bkE_imgByte (u ok) (list 'iand (u (fwP 'r 'l)) (list 'mpbird (list 'Lsyl 'word_ltCongL kki) (list 'Lsyl 'anr (u idxLt)))) (list 'iand (list 'Lsyl 'lit_fin (list 'mpbird (list 'Lsyl 'bNatCong ieq) '(La1i pZeroNat))) (list 'mpbird (list 'Lsyl 'word_ltCongL ieq) (list 'La1i (fwLt 0 10)))) (list 'mpbid (list 'Lsyl 'wrW_atCongM (list 'Lsyl 'x_atCong (list 'opsSym kki))) (fwP 'r 'r)) (list 'mEqTrd (list 'Taddeqd (list 'Tmuleq2d (u kkbs)) ieq) (list 'Dadd02 `(La1i (pMulNat ,(fwNat 10) bkS_natAll)))))))))))) (with-dummies (aux1 aux2 aux3 aux4) (list '!! 'iald 'jj (list 'exp (list 'exp (list '!! 'opsUseZero 'z (list '!! 'opsUseZero 'w (list '!! 'opsUseNat 'kk '(La1i bkS_natAll) (list 'Lmpd (list 'Lsyl 'anl (fwApp 'fwQ_core src jb mb qb)) (fwElim '(i b) body))))))))))))))))
		# Every valid phase has a ten-octet slot
		(theorem F bk_slotSeq ((L class) (j m q set))
			#"bk_ok L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bytes_seq (x_at (bk_E L) (bk_idx L j m q)) bk_ten"
			(mm1-proof
				(let*
					((g (lambda (k) (fwQ '(l l) 4 k))) (jj `(Lsyl (bi2i mSetEq) ,(fwP 'l 'r)))
						(mm '(Lsyl (bi2i mSetEq) anr)))
					(let*
						((jb
								(list 'mpbird (list 'aneqd (list 'Lsyl 'bFin (fwP 'l 'r)) (list 'Lsyl 'word_ltCongL jj)) (g 2)))
							(mb
								(list 'mpbird (list 'aneqd '(Lsyl bFin anr) (list 'bitrd (list 'Lsyl 'word_ltCongL mm) (list 'Lsyl 'ordLtCongR (list 'Tsuceqd (list 'fwC_n jj))))) (g 3)))
							(qb
								(list 'mpbird (list 'aneq2d (list 'Lsyl 'ordLtCongR (list 'fwC_size jj mm))) (g 4))))
						(refine
							(fwExps 4
								(list '!! 'opsUse 'j2 '(La1i (!! ax_6 j2)) (list '!! 'opsUse 'm2 '(La1i (!! ax_6 m2)) (list 'mpbid (list 'Lsyl 'wrCode_seqCongL (list 'Lsyl 'x_atCong (list 'fwC_idx jj mm '(La1i mEqId)))) (list 'Lmpd (list 'Lsyl 'fwQ_qh (g 1)) (list 'Lsyl 'anr (fwApp 'fwQ_core (list 'Lsyl 'anl (g 1)) jb mb qb))))))))))))))
