# Walks of R3.1.3's `bk_sx`, `bk_tx` from an arbitrary start term, one node peeled at the start
(define-library (bootstrap sx-compiler bridge fold)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair irData) ir_numSet)
		(prefix (only (bootstrap sx-compiler bridge node) F) bootstrap/sx-compiler/bridge/node:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/fold"))
		(import-unit F bootstrap/sx-compiler/bridge/node:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		# conjunct K (0 the newest) of a left-nested context, its base K additions down
		(define (ctx k) (if (= k 0) 'anr (Ll (append (list 'anr) (rep 'anl k)))))
		(define (base k) (Ll (rep 'anl k)))
		(define (app thm . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,thm) ps))
		# from example/hello/quote/reach.scm
		(def F local sxbw_shiftP ((z w set) (R class) (dummy m n v set)) class
			#"{n | A. v A. m (foldVal w R n v -> zSucc n m -> foldVal z R m v)}")
		(theorem F sxbw_shiftAt ((bound z w set) (R class) (n set) (bound v m set))
			#"n ec. sxbw_shiftP z w R <-> A. v A. m (foldVal w R n v -> zSucc n m -> foldVal z R m v)"
			'(!! foldBeta x @ !! aleqd v @ !! aleqd m @ imeqd foldL (imeq1d succEqL)))
		(theorem F sxbw_shiftGet ((bound z w set) (R class) (n set) (bound v m set))
			#"n ec. sxbw_shiftP z w R -> foldVal w R n v -> zSucc n m -> foldVal z R m v"
			'(Lsyl (!! eal m) @ Lsyl (!! eal v) @ bi1i sxbw_shiftAt))
		(theorem F sxbw_shiftBase ((bound z w set) (R class) (bound e set))
			#"iterEdge z w R -> zEmpty e -> e ec. sxbw_shiftP z w R"
			'(exp @ Lsyl (bi2i sxbw_shiftAt) @ !! iald v @ !! iald m @ exp @ exp @ mpbird
				(Lsyl foldSuccEq anr) @ Lsyl
				(!! put y @ exp @ iand (mpbird (Lsyl foldR anl) anrl) (mpbird (Lsyl edgeL anl) anrr)) @
				iand (Lsyl foldZero anllr) (mpbird (Lsyl edgeR @ mpbid (Lsyl foldZeroEq anllr) anlr) an3l)))
		(theorem F sxbw_shiftStep ((bound z w set) (R class) (bound a b set))
			#"a ec. sxbw_shiftP z w R -> zSucc a b -> b ec. sxbw_shiftP z w R"
			'(exp @ Lsyl (bi2i sxbw_shiftAt) @ !! iald v @ !! iald m @ exp @ exp @ !! opsUse u
				(mpbid (Lsyl foldSuccEq anllr) anlr) @ Lmpd anrr @ Lmpd (Lsyl anr anl) @ Lsyl foldSucc @
				Lmpd (Lsyl anllr anl) (sylc sxbw_shiftGet (Lsyl an3l anl) anrl)))
		(theorem F sxbw_shiftInd ((bound z w set) (R class)) #"iterEdge z w R -> zIndC (sxbw_shiftP z w R)"
			'(iand (!! iald e sxbw_shiftBase) (La1i @ !! ax_gen a @ !! ax_gen b sxbw_shiftStep)))
		(theorem F pub sxbw_foldCons ((bound z w set) (R class) (bound n m v set))
			#"iterEdge z w R -> finiteNat n -> foldVal w R n v -> zSucc n m -> foldVal z R m v"
			'(syl6 sxbw_shiftGet @ Lsyl finiteInduction sxbw_shiftInd))
		(def F local sxbw_unconsP ((z set) (R class) (dummy m n v w set)) class
			#"{n | A. v A. m (foldVal z R m v -> zSucc n m -> E. w (iterEdge z w R /\ foldVal w R n v))}")
		(theorem F sxbw_unconsAt ((bound z set) (R class) (n set) (bound v m w set))
			#"n ec. sxbw_unconsP z R <-> A. v A. m (foldVal z R m v -> zSucc n m -> E. w (iterEdge z w R /\ foldVal w R n v))"
			'(!! foldBeta x @ !! aleqd v @ !! aleqd m @ imeq2d @ imeqd succEqL (!! exeqd w @ aneq2d foldL)))
		(theorem F sxbw_unconsGet ((bound z set) (R class) (n set) (bound v m w set))
			#"n ec. sxbw_unconsP z R -> foldVal z R m v -> zSucc n m -> E. w (iterEdge z w R /\ foldVal w R n v)"
			'(Lsyl (!! eal m) @ Lsyl (!! eal v) @ bi1i sxbw_unconsAt))
		(theorem F sxbw_unconsBase ((bound z set) (R class) (bound e set))
			#"zEmpty e -> e ec. sxbw_unconsP z R"
			'(Lsyl (bi2i sxbw_unconsAt) @ !! iald v @ !! iald m @ exp @ exp @ !! opsUse u
				(mpbid (Lsyl foldSuccEq anr) anlr) @ Lsyl
				(!! put w @ exp @ iand (mpbird (Lsyl edgeR anl) anrl)
					(mpbird (Lsyl xi_foldBase anl) anrr)) @ iand
				(mpbid (Lsyl edgeL @ mpbid (Lsyl foldZeroEq (Lsyl anll anl)) anrl) anrr)
				(Lsyl foldZero (Lsyl anll anl))))
		(theorem F sxbw_unconsStep ((bound z set) (R class) (bound c b set))
			#"c ec. sxbw_unconsP z R -> zSucc c b -> b ec. sxbw_unconsP z R"
			'(exp @ Lsyl (bi2i sxbw_unconsAt) @ !! iald v @ !! iald m @ exp @ exp @ !! opsUse u
				(mpbid (Lsyl foldSuccEq anr) anlr) @ Lmpd
				(Lmpd (Lsyl anllr anl) (sylc sxbw_unconsGet (Lsyl an3l anl) anrl)) @ !! eximd w @ exp @
				iand anrl (Lmpd (Lsyl anrr anl) @ Lmpd (Lsyl anllr @ Lsyl anl anl) @ Lsyl foldSucc anrr)))
		(theorem F sxbw_unconsInd ((bound z set) (R class)) #"zIndC (sxbw_unconsP z R)"
			'(iani (!! ax_gen e sxbw_unconsBase) (!! ax_gen c @ !! ax_gen b sxbw_unconsStep)))
		(theorem F pub sxbw_foldUncons ((bound z set) (R class) (bound n m v w set))
			#"finiteNat n -> zSucc n m -> foldVal z R m v -> E. w (iterEdge z w R /\ foldVal w R n v)"
			'(Lsyl (bi1i com12b) @ Lsyl sxbw_unconsGet @ finiteInduction sxbw_unconsInd))
		# a fold is empty or starts with an edge
		(theorem F pub sxbw_first ((R class) (bound z m v a w set))
			#"foldVal z R m v -> (zEmpty m /\ v =s z) \/ E. a E. w ((finiteNat a /\ zSucc a m) /\ (iterEdge z w R /\ foldVal w R a v))"
			(lets ((fin '(Lsyl xi_foldFin (Lsyl anl anl))) (suc '(Lsyl anr anl))
					(fm `(Lmpd anr (Lmpd ,suc (Lsyl foldSucc (Lsyl anl anl)))))
					(unc `(Lmpd ,fm (Lmpd ,suc (Lsyl sxbw_foldUncons ,fin)))))
				`(Lsyl (eori orl (Lsyl orr @ !! eximi a @ !! eex b @ Lmpd ,unc @
					!! eximd w @ exp @ iand (iand (Lsyl ,fin anl) (Lsyl ,suc anl)) anr)) (bi1i foldUnfold))))
		(theorem F sxbw_ruE ((R class) (bound x u v set)) #"rightUnique R -> iterEdge x u R -> iterEdge x v R -> u =s v"
			'(Lsyl (!! eal v) @ Lsyl (!! eal u) (!! eal x)))
		# past an edge `x` to `k`, an `m`-step fold from `x` is an `n`-step fold from `k`, `m = n + 1`
		(theorem F pub sxbw_stepEq ((R class) (bound x k n m v set))
			#"rightUnique R -> iterEdge x k R -> finiteNat n -> zSucc n m -> (foldVal x R m v <-> foldVal k R n v)"
			(lets ((g (λ (p) `(Lsyl ,p ,(base 2))))
					(wk `(Lmpd ,(g (ctx 2)) (Lmpd (Lsyl anl (Lsyl anr anr)) (Lsyl sxbw_ruE ,(g (base 3))))))
					(an `(sylc succInjective (Lsyl anr (Lsyl anl anr)) ,(g (ctx 0)))))
				`(exp @ exp @ exp @ ibid
					(exp @ Lmpd (Lsyl sxbw_first anr) @ eord
						(exp (sylc absurd (Lsyl succNonzero ,(g (ctx 0))) (Lsyl anl anr)))
						(Lcom12 @ !! eex a @ !! eex w @ Lcom12 @ exp @
							mpbid (bitrd (Lsyl xi_foldBase ,wk) (Lsyl foldL ,an)) (Lsyl anr (Lsyl anr anr))))
					(exp @ Lmpd (Lsyl ,(ctx 0) anl) @ Lmpd anr @ Lmpd (Lsyl ,(ctx 1) anl) @
						Lsyl sxbw_foldCons (Lsyl ,(ctx 2) anl)))))
		(theorem F sxbw_nm ((u set) (bound z set)) #"u = mz -> ~ z es. u"
			'(mtd (La1i mNoBits) (syl5 (bi2i mMember) (bi1d (!! eal z)))))
		# no then-arm fold from the empty set reaches a member
		(theorem F sxbw_tz ((bound c t u z set)) #"foldVal c bk_tx t u -> c = mz -> ~ z es. u"
			'(exp @ Lmpd (Lsyl sxbw_first anl) @ eord
				(exp @ Lsyl sxbw_nm @ mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anr anr)) (Lsyl anr anl))
				(Lcom12 @ !! eex a @ !! eex w @ Lcom12 @ exp @
					sylc absurd (Lsyl xi_txNe (Lsyl anl (Lsyl anr anr))) (Lsyl anr anl))))
		(def F pub sxbw_sn ((B M class) (dummy z b m s set)) class
			#"{z | E. b E. m E. s ((b = B /\ m = M) /\ (foldVal b bk_sx m s /\ z es. s))}")
		(def F pub sxbw_tn ((B M class) (dummy z b m s set)) class
			#"{z | E. b E. m E. s ((b = B /\ m = M) /\ (foldVal b bk_tx m s /\ z es. s))}")
		(define at-pf
			(lets ((bb '(opsSame (Lsyl anl (Lsyl anl anr)) (Lsyl anl anl) (La1i mEqId)))
					(mm '(opsSame (Lsyl anr (Lsyl anl anr)) (Lsyl anr anl) (La1i mEqId)))
					(fwd `(mpbid (bitrd (Lsyl xi_foldBase ,bb) (Lsyl foldL ,mm)) (Lsyl anl (Lsyl anr anr)))))
				`(ibid
					(syl5 (bi1i (!! mBeta w (!! exeqd b2 (!! exeqd m2 (!! exeqd s (aneq2d (aneq2d elemEq)))))))
						(Lcom12 (!! eex b2 (!! eex m2 (Lcom12 (!! eximd s (exp (iand ,fwd (Lsyl anr (Lsyl anr anr))))))))))
					(syl6 (bi2i (!! mBeta w (!! exeqd b (!! exeqd m (!! exeqd s (aneq2d (aneq2d elemEq)))))))
						(syl6 (!! iex b) (syl6 (!! iex m) (!! eximd s (exp (iand anl anr)))))))))
		(define (val-pf at fun)
			`(exp @ !! iald z @ syl6bbr mMember @ bitrd (Lsyl ,at anl) @ ibid
				(Lcom12 @ !! eex s @ Lcom12 @ exp @
					mpbid (Lsyl memREq (sylc (xi_funR ,fun) (Lsyl anl anr) (Lsyl anr anl))) (Lsyl anr anr))
				(exp @ !! put s @ exp @
					iand (mpbird (Lsyl foldR anl) (Lsyl anr (Lsyl anl anr))) (mpbird (Lsyl memREq anl) (Lsyl anr anr)))))
		(define none-pf
			'(!! iald z @ binthd
				(ax_mp (Lsyl (!! eximi b @ !! eximi m @ !! eximi s @ iand anl (Lsyl anl anr))
					(bi1i @ !! mBeta w @ !! exeqd b @ !! exeqd m @ !! exeqd s @ aneq2d @ aneq2d elemEq)) con3)
				(La1i mNoBits)))
		(define (no-pf at)
			`(exp @ !! iald z @ binthd
				(mtd (Lsyl (ax_mp (!! eximi s anl) con3) anr) (bi1d (Lsyl ,at anl))) (La1i mNoBits)))
		(define (eq-pf at)
			`(exp @ exp @ !! iald z @ bitr4d
				(bitrd (Lsyl ,at ,(base 2)) (Lsyl exeq (Lsyl (!! alimi s (aneq1d Lid)) anr)))
				(Lsyl ,at ,(ctx 1))))
		(theorem F sxbw_snAt ((B M class) (z set) (bound b m s set))
			#"(b = B /\ m = M) -> (z ec. sxbw_sn B M <-> E. s (foldVal b bk_sx m s /\ z es. s))" at-pf)
		(theorem F sxbw_tnAt ((B M class) (z set) (bound b m s set))
			#"(b = B /\ m = M) -> (z ec. sxbw_tn B M <-> E. s (foldVal b bk_tx m s /\ z es. s))" at-pf)
		(theorem F sxbw_snVal ((B M class) (u set) (bound b m set))
			#"(b = B /\ m = M) -> foldVal b bk_sx m u -> sxbw_sn B M = u" (val-pf 'sxbw_snAt 'xi_sxFun))
		(theorem F sxbw_tnVal ((B M class) (u set) (bound b m set))
			#"(b = B /\ m = M) -> foldVal b bk_tx m u -> sxbw_tn B M = u" (val-pf 'sxbw_tnAt 'xi_txFun))
		(theorem F sxbw_snNone ((B M class) (bound b m s set))
			#"~ E. b E. m E. s ((b = B /\ m = M) /\ foldVal b bk_sx m s) -> sxbw_sn B M = mz" none-pf)
		(theorem F sxbw_snNo ((B M class) (bound b m s set))
			#"(b = B /\ m = M) -> ~ E. s foldVal b bk_sx m s -> sxbw_sn B M = mz" (no-pf 'sxbw_snAt))
		(theorem F sxbw_tnNo ((B M class) (bound b m s set))
			#"(b = B /\ m = M) -> ~ E. s foldVal b bk_tx m s -> sxbw_tn B M = mz" (no-pf 'sxbw_tnAt))
		(theorem F sxbw_snEq ((B M C N class) (bound b m c n s set))
			#"(b = B /\ m = M) -> (c = C /\ n = N) -> A. s (foldVal b bk_sx m s <-> foldVal c bk_sx n s) -> sxbw_sn B M = sxbw_sn C N"
			(eq-pf 'sxbw_snAt))
		(theorem F sxbw_tnEq ((B M C N class) (bound b m c n s set))
			#"(b = B /\ m = M) -> (c = C /\ n = N) -> A. s (foldVal b bk_tx m s <-> foldVal c bk_tx n s) -> sxbw_tn B M = sxbw_tn C N"
			(eq-pf 'sxbw_tnAt))
		(define (zero-pf val)
			`(!! ir_use b Lid @ !! opsUseZero e @ !! opsUse u (La1i (! xi_cp b u)) @ mEqTrd
				(Lmpd (mpbird (Lsyl foldR ,(ctx 0)) (Lsyl foldZero ,(ctx 1)))
					(Lsyl ,val (iand ,(ctx 2) (Lsyl mZeroBridge ,(ctx 1)))))
				(mEqTrd (Lsyl (bi2i mSetEq) ,(ctx 0)) ,(ctx 2))))
		(theorem F pub sxbw_sn0 ((B class)) #"ir_isSet B -> sxbw_sn B mz = B" (zero-pf 'sxbw_snVal))
		(theorem F pub sxbw_tn0 ((B class)) #"ir_isSet B -> sxbw_tn B mz = B" (zero-pf 'sxbw_tnVal))
		# a node of three set arguments, tag `tag`, continuation its argument `kc` (2 or 3), edge lemma `edge`
		(define (step-pf eq fun edge tag kc)
			(lets ((xeq `(mEqTrd ,(ctx 2) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(ctx 5) (sylc ir_pairEq ,(ctx 4) ,(ctx 3))))))
					(yeq `(opsSucTag ,(ctx 0) (Lsyl anr ,(ctx 1))))
					(keq (if (= kc 3) (ctx 3) (ctx 4)))
					(al `(!! iald s (Lmpd ,(ctx 0) (Lmpd (Lsyl anl ,(ctx 1)) (Lmpd (Lsyl ,edge ,(ctx 2))
						(Lsyl sxbw_stepEq (La1i ,fun))))))))
				`(exp @ exp @ exp @ !! ir_use p ,(ctx 2) @ !! ir_use q ,(ctx 2) @ !! ir_use r ,(ctx 2) @
					!! ir_use x (La1i (ir_pairIsSet ,(ir_numSet tag) (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))) @
					!! opsUseNat n ,(base 7) @ !! opsUseSucc y @
					Lmpd ,al @ Lmpd (iand ,keq (Lsyl anr ,(ctx 1))) @ Lsyl ,eq (iand ,xeq ,yeq))))
		(theorem F pub sxbw_snO ((F A K M class))
			#"pNat M -> ir_isSet F -> ir_isSet A -> ir_isSet K -> sxbw_sn (ir_op F A K) (ms M) = sxbw_sn K M"
			(step-pf 'sxbw_snEq 'xi_sxFun 'xi_sxO 0 3))
		(theorem F pub sxbw_snE ((F A K M class))
			#"pNat M -> ir_isSet F -> ir_isSet A -> ir_isSet K -> sxbw_sn (ir_eff F A K) (ms M) = sxbw_sn K M"
			(step-pf 'sxbw_snEq 'xi_sxFun 'xi_sxE 1 3))
		(theorem F pub sxbw_snB ((I C K M class))
			#"pNat M -> ir_isSet I -> ir_isSet C -> ir_isSet K -> sxbw_sn (ir_br I C K) (ms M) = sxbw_sn K M"
			(step-pf 'sxbw_snEq 'xi_sxFun 'xi_sxB 2 3))
		(theorem F pub sxbw_tnO ((F A K T class))
			#"pNat T -> ir_isSet F -> ir_isSet A -> ir_isSet K -> sxbw_tn (ir_op F A K) (ms T) = sxbw_tn K T"
			(step-pf 'sxbw_tnEq 'xi_txFun 'xi_txO 0 3))
		(theorem F pub sxbw_tnE ((F A K T class))
			#"pNat T -> ir_isSet F -> ir_isSet A -> ir_isSet K -> sxbw_tn (ir_eff F A K) (ms T) = sxbw_tn K T"
			(step-pf 'sxbw_tnEq 'xi_txFun 'xi_txE 1 3))
		(theorem F pub sxbw_tnB ((I K C T class))
			#"pNat T -> ir_isSet I -> ir_isSet K -> ir_isSet C -> sxbw_tn (ir_br I K C) (ms T) = sxbw_tn K T"
			(step-pf 'sxbw_tnEq 'xi_txFun 'xi_txB 2 2))
		# a terminator of `n` set arguments, `noedge` its `sxbn_` lemma; past it the walk is empty
		(define (end-pf no noedge n)
			(lets ((isset (if (= n 2)
						(app 'ir_pairIsSet `(La1i ,(ir_numSet 3)) (app 'ir_pairIsSet (ctx 1) (ctx 0)))
						(app 'ir_pairIsSet `(La1i ,(ir_numSet 4)) (ctx 0))))
					(hs (if (= n 2) (list (ctx 4) (ctx 3)) (list (ctx 3))))
					(ne `(!! nexd a @ !! nexd w @ mtd ,(apply app (cons noedge (append hs (list (ctx 2))))) (La1i (Lsyl anl anr))))
					(nz `(mtd (Lsyl succNonzero ,(ctx 0)) (La1i anl)))
					(nof `(!! nexd s (mtd (Lsyl (bi2i notor) (iand ,nz ,ne)) (La1i sxbw_first)))))
				(fold (λ (acc _) `(exp ,acc))
					`(!! ir_use x ,isset @ !! opsUseNat n ,(base (+ n 1)) @ !! opsUseSucc y @
						Lmpd ,nof @ Lsyl ,no (iand ,(ctx 2) (opsSucTag ,(ctx 0) (Lsyl anr ,(ctx 1)))))
					(rep 'exp n))))
		(theorem F pub sxbw_snJ ((X A M class)) #"pNat M -> ir_isSet X -> ir_isSet A -> sxbw_sn (ir_jmp X A) (ms M) = mz"
			(end-pf 'sxbw_snNo 'sxbn_jmpS 2))
		(theorem F pub sxbw_snX ((X M class)) #"pNat M -> ir_isSet X -> sxbw_sn (ir_exit X) (ms M) = mz"
			(end-pf 'sxbw_snNo 'sxbn_exitS 1))
		(theorem F pub sxbw_tnJ ((X A T class)) #"pNat T -> ir_isSet X -> ir_isSet A -> sxbw_tn (ir_jmp X A) (ms T) = mz"
			(end-pf 'sxbw_tnNo 'sxbn_jmpT 2))
		(theorem F pub sxbw_tnX ((X T class)) #"pNat T -> ir_isSet X -> sxbw_tn (ir_exit X) (ms T) = mz"
			(end-pf 'sxbw_tnNo 'sxbn_exitT 1))
		# node `(M, T)` is node `T` of the then-arm walk from spine node `M`; no spine node leaves the empty walk
		(theorem F pub sxbw_node ((L J M T class))
			#"bk_node L J M T = sxbw_tn (sxbw_sn (bk_body L J) M) T"
			(lets ((nb '(!! mBeta w (!! exeqd b (!! exeqd m (!! exeqd s (!! exeqd t (!! exeqd u (aneq2d (aneq2d (aneq2d elemEq))))))))))
					(tb '(!! mBeta w (!! exeqd c (!! exeqd t (!! exeqd u (aneq2d (aneq2d elemEq)))))))
					(val '(Lmpd (Lsyl anl (Lsyl anl anr)) (Lsyl sxbw_snVal anl)))
					(fwd `(mpbird (Lsyl sxbw_tnAt (iand (opsSym ,val) (Lsyl anr (Lsyl anl anr))))
						(Lsyl (!! iex u) (iand (Lsyl anl (Lsyl anr anr)) (Lsyl anr (Lsyl anr anr))))))
					(val2 '(Lmpd (Lsyl anr anr) (Lsyl sxbw_snVal (Lsyl anl anr))))
					(fs `(mpbid (Lsyl xi_foldBase (opsSame (Lsyl anl (Lsyl anl anl)) (La1i mEqId) ,val2)) (Lsyl anl (Lsyl anr anl))))
					(yes `(Lcom12 @ !! eex b @ !! eex m @ !! eex s @ Lcom12 @ exp @ Lsyl (bi2i ,nb) @
						Lsyl (!! iex b) @ Lsyl (!! iex m) @ Lsyl (!! iex s) @ Lsyl (!! iex t) @ Lsyl (!! iex u) @
						iand (Lsyl anl anr) (iand (iand (Lsyl anr anr) (Lsyl anr (Lsyl anl anl))) (iand ,fs (Lsyl anr (Lsyl anr anl))))))
					(cmz '(mEqTrd (Lsyl anl (Lsyl anl anl)) (Lsyl sxbw_snNone anr)))
					(no `(exp @ sylc absurd (Lmpd ,cmz (Lsyl sxbw_tz (Lsyl anl (Lsyl anr anl)))) (Lsyl anr (Lsyl anr anl)))))
				`(!! ax_gen z @ ibii
					(Lsyl (!! eex b @ !! eex m @ !! eex s @ !! eex t @ !! eex u ,fwd) (bi1i ,nb))
					(Lsyl (!! eex c @ !! eex t @ !! eex u @ casesd ,yes ,no) (bi1i ,tb)))))))
