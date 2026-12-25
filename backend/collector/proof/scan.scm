# A copy from its first 2 words to its end
(define-library (backend collector proof scan)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym meet)
		(prefix (only (backend collector proof clear) F) backend/collector/proof/clear:)
		(prefix (only (backend collector proof copy) F) backend/collector/proof/copy:)
		(prefix (only (backend collector proof kept) F) backend/collector/proof/kept:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/scan"))
		(import-unit F backend/collector/proof/copy:F)
		(import-unit F backend/collector/proof/kept:F)
		(import-unit F backend/collector/proof/clear:F)
		(define str string-append)
		(define n8 `(La1i ,(bkM-nat 8)))
		(define n0 '(La1i pZeroNat))
		(define obj (pS V V V V V))

		# --The slots as they lie
		(theorem F cgc_fillsFun ((S R class) (bound i x y set)) #"cgc_fills S R -> pr i x e. S -> pr i y e. S -> x = y" `(Lsyl ,(inst '(i x y)) anl))
		(theorem F cgc_fillsDom ((S R class) (bound i x set)) #"cgc_fills S R -> (E. x pr i x e. S <-> word_below R i)" (named '(Lsyl (!! eal i) anr)))
		(theorem F cgc_atIs ((S class) (i x set)) #"bytes_at S i x <-> pr i x e. S" 'xEdge)
		(theorem F cgc_fillsSeq ((S N class) (bound t i b set))
			#"(pNat N /\ cgc_fills S N) /\ A. t (t ec. S -> E. i E. b zOp i b t) -> seq_of S N seq_univ"
			(let ((is '(bi1i cgc_atIs)) (fills '(Lsyl anr anl)))
				(named `(iand (iand (iand (iand anll anr)
						(Lsyl ,(all '(i) `(exp (Lsyl (!! eximi b (bi2i cgc_atIs)) (mpbird ,(mps '(!! cgc_fillsDom i b) fills) anr)))) anl))
						(Lsyl ,(all '(i b) `(exp (iand (mpbid ,(mps '(!! cgc_fillsDom i b) fills) (Lsyl (!! iex b) (Lsyl ,is anr))) (La1i seq_univAt)))) anl))
					(Lsyl ,(all '(i b c) `(exp (exp (Lsyl (bi1i mSetEq) (mpd (Lsyl ,is anr) (mpd (Lsyl ,is anlr) (Lsyl (!! cgc_fillsFun i b c) (Lsyl ,fills anl)))))))) anl)))))
		(theorem F cgc_turnedC ((R S class) (a b j x set) (bound i set))
			#"a = j /\ b = x -> (E. i (pAdd (ms a) i = R /\ pr i b e. S) <-> E. i (pAdd (ms j) i = R /\ pr i x e. S))" (proof (by congr)))
		(theorem F cgc_turnedE ((R S class) (j x set) (bound i set)) #"pr j x e. cgc_turned R S -> E. i (pAdd (ms j) i = R /\ pr i x e. S)"
			`(Lsyl (!! eex a (!! eex b (mpbid (Lsyl cgc_turnedC anl) anr))) (!! xRelE a b ,V ,V)))
		(theorem F cgc_turnedI ((R S class) (j x set) (bound i set)) #"pAdd (ms j) i = R /\ pr i x e. S -> pr j x e. cgc_turned R S"
			`(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V
				(iand (iand anlr anr) (mpbird (Lsyl cgc_turnedC (iand anlr anr)) (Lsyl (!! iex i) anll)))))))
		(theorem F cgc_posNe ((R I class)) #"pNat R /\ pNat I -> paLT I R -> ~ R = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F cgc_turnedLt ((R I J class)) #"(pNat R /\ pNat I) /\ pNat J -> pAdd (ms J) I = R -> paLT J R" (proof (by lia :cert ((0 1)))))
		(theorem F cgc_turnedOne ((R I J K class)) #"((pNat R /\ pNat I) /\ pNat K) /\ pNat J -> pAdd (ms J) I = R -> pAdd (ms J) K = R -> I = K" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F cgc_msNat ((bound x n i set)) #"pNat (ms x) -> pNat x"
			(let ((bits `(!! iald i @ bitrd (La1i (bicom mMember)) @ bitrd (Lsyl (!! eal i) ,(snd 'anr)) (La1i mSuccBit))))
				`(!! opsUseNat n Lid @ Lsyl indNatCv (sylc finitePred ,bits ,(fst 'anr)))))
		# where the slot i of S lies
		(theorem F cgc_turnedIs ((R S class) (bound i j x set))
			#"(pNat R /\ cgc_fills S R) /\ (pAdd (ms j) i = R /\ pr i x e. S) -> (pNat i /\ pNat j) /\ paLT j R"
			(named `(Lmpd (mpbid (Lsyl (!! cgc_fillsDom i x) anlr) (Lsyl (!! iex x) anrr)) (exp
				,(let* ((ni '(word_belowNat anr)) (nr '(Lsyl anl anll)) (eq '(Lsyl anl anlr))
						(nj `(Lsyl (!! cgc_msNat j n k) ,(mps 'pAddNatL `(mpbird (noteqd (Lsyl Teqeq1 ,eq)) ,(mps 'cgc_posNe `(iand ,nr ,ni) '(Lsyl anr anr))) ni `(mpbird (Lsyl obl_natC ,eq) ,nr)))))
					`(iand (iand ,ni ,nj) ,(mps 'cgc_turnedLt `(iand (iand ,nr ,ni) ,nj) eq)))))))
		(theorem F cgc_leftOver ((R J D class)) #"(pNat R /\ pNat J) /\ pNat D -> pAdd (ms J) D = R -> paLT D R" (proof (by lia :cert ((0 1)))))
		(theorem F cgc_turnedFills ((R S class)) #"pNat R /\ cgc_fills S R -> cgc_fills (cgc_turned R S) R"
				(named `(iand
					,(all '(j x y) `(exp (exp (Lmpd (Lsyl (!! cgc_turnedE i) anlr) ,(elim '(i) `(Lmpd (Lsyl (!! cgc_turnedE k) ,(at 3 2)) ,(elim '(k)
						(let* ((one (at 4 3)) (two (at 4 4)) (i-is `(Lsyl (!! cgc_turnedIs i j x) (iand ,(up 4) ,one))) (k-is `(Lsyl (!! cgc_turnedIs k j y) (iand ,(up 4) ,two)))
								(i=k (mps 'cgc_turnedOne `(iand (iand (iand (Lsyl anl ,(up 4)) ,(pth i-is 'anl 'anl)) ,(pth k-is 'anl 'anl)) ,(pth i-is 'anl 'anr)) (fst one) (fst two))))
							(mps '(!! cgc_fillsFun k x y) (snd (up 4)) `(sylc xElL (Lsyl xEq1 ,i=k) ,(snd one)) (snd two))))))))))
					,(all '(j) `(ibid
						(!! opsElim x (exp (Lmpd (Lsyl (!! cgc_turnedE i) anr) ,(elim '(i)
							(let ((is `(Lsyl (!! cgc_turnedIs i j x) (iand ,(up 2) anr)))) `(iand (Lsyl powFin ,(pth is 'anl 'anr)) ,(snd is)))))))
						(exp (Lmpd (Lsyl anr anr) ,(elim '(d)
							`(Lmpd (mpbird (Lsyl (!! cgc_fillsDom d x) (Lsyl anr anll))
									(iand (Lsyl anl anr) ,(mps 'cgc_leftOver '(iand (iand (Lsyl anl anll) (word_belowNat anlr)) (Lsyl indNatCv (Lsyl anl anr))) '(Lsyl anr anr))))
								(!! eximd x (exp (Lsyl (!! cgc_turnedI d) (iand (Lsyl anr anlr) anr)))))))))))))
		(theorem F cgc_turnedSet ((R S class) (bound z set)) #"pNat R /\ cgc_fills S R -> E. z z = cgc_turned R S"
			(named `(Lsyl (!! seq_materialize z) (Lsyl (!! cgc_fillsSeq t i b) (iand (iand anl cgc_turnedFills) (La1i (!! ax_gen t (Lsyl (!! eximi i (!! eximi b anl)) (bi1i relationBit)))))))))

		# --Names that are the same
		(theorem F cgc_soundFun ((I class) (bound o x y set)) #"cgc_sound I -> pr o x e. I -> pr o y e. I -> x = y" (named `(Lsyl ,(inst '(o x y)) anl)))
		(theorem F cgc_soundEq ((I X Y class) (bound o set) (hX #"xSet X") (hY #"xSet Y")) #"cgc_sound I -> pr o X e. I -> pr o Y e. I -> X = Y"
			(of-names '((x hX) (y hY)) '(imp (cgc_sound I) (imp (wcel (pr o x) I) (imp (wcel (pr o y) I) (= x y)))) '(!! cgc_soundFun o x y)))
		(theorem F cgc_objOne ((I class) (r b s d f t e u set) (bound v set))
			#"cgc_sound I -> cgc_obj I v r b s d -> cgc_obj I v f t e u -> (r = f /\ b = t) /\ (s = e /\ d = u)"
			(named `(exp (exp (Lmpd (Lsyl anr anlr) ,(elim '(k) `(Lmpd (Lsyl anr ,(at 3 2)) ,(elim '(l) `(Lsyl obl_objInj ,(mps `(!! cgc_soundEq v ,obj ,obj) (up 4) (at 4 3) 'anr))))))))))
		(theorem F cgc_mapFun ((I F class) (bound v n m set)) #"cgc_map I F -> pr v n e. F -> pr v m e. F -> n = m" (named `(Lsyl ,(inst '(v n m)) ,(pth 'anr 'anr 'anl))))
		(theorem F cgc_soundAt ((I class) (k r b s d set) (bound v set)) #"cgc_sound I -> yo_has I v k r b s d -> cgc_fills s r /\ (v = mz <-> (r = mz /\ b = mz))"
			(named `(exp (!! opsUse x (La1i ,obj)
				(Lmpd ,(mps (inst '(v x)) (pth (up 2) 'anr) `(sylc xElL (Lsyl xEq2 (opsSym anr)) anlr)) ,(elim '(l f t e u)
					(let* ((eqs `(Lsyl obl_objInj ,(meet '(Lsyl anr anl) '(Lsyl anl anr)))) (r-is (pth eqs 'anl 'anl)) (b-is (pth eqs 'anl 'anr)) (s-is (pth eqs 'anr 'anl)))
						`(iand (mpbird ,(congr 'congr_cgc_fills s-is r-is) ,(pth 'anr 'anr 'anl))
							(mpbird (bieqd (La1i Lbiid) (aneqd (Lsyl Teqeq1 ,r-is) (Lsyl Teqeq1 ,b-is))) ,(pth 'anr 'anr 'anr))))))))))
		(theorem F cgc_objFills ((I class) (r b s d set) (bound v set)) #"cgc_sound I -> cgc_obj I v r b s d -> cgc_fills s r /\ ~ (r = mz /\ b = mz)"
			(let ((sound (mps '(!! cgc_soundAt v) (up 2) 'anr)))
				(named `(exp (Lmpd (Lsyl anr anr) ,(elim '(k) `(iand ,(fst sound) (mtd ,(fst (at 2 1)) (bi2d ,(snd sound))))))))))

		# --Tiles
		(theorem F cgc_sumNe ((C D class)) #"pNat C /\ pNat D -> ~ pAdd (ms C) D = mz" (proof (by lia)))
		(theorem F cgc_roundNatB ((B C class)) #"cgc_round B C -> pNat B"
			(named `(Lmpd (Lsyl anr anr) ,(elim '(d)
				(let ((sum '(iand (Lsyl cgc_roundNat anl) (Lsyl indNatCv (Lsyl anl anr)))))
					(mps 'pAddNatL `(mpbid (noteqd (Lsyl Teqeq1 (Lsyl anr anr))) (Lsyl cgc_sumNe ,sum)) n8
						`(mpbid (Lsyl obl_natC (Lsyl anr anr)) (sylc pAddNat (Lsyl pSuccNat (Lsyl anl ,sum)) (Lsyl anr ,sum)))))))))
		(theorem F cgc_antisym ((K L class)) #"pNat K /\ pNat L -> ~ paLT K L -> ~ paLT L K -> K = L"
			`(exp (exp (Lmpd ,(mps 'word_compare (pth (up 2) 'anl) (pth (up 2) 'anr)) (eord
				(exp (Lmpd ,(mps 'obl_leNe (up 3) 'anr) (eord (exp (opsSym anr)) (exp (sylc absurd ,(at 4 2) anr)))))
				(exp (sylc absurd ,(at 3 1) anr)))))))
		(theorem F cgc_roundsLe ((B C D K L class))
			#"(pNat B /\ (pNat K /\ pNat L)) /\ (C = pMul u8 K /\ D = pMul u8 L) -> paLT D (pAdd B u8) -> paLT K L -> paLT C B" (proof (by lia :cert ((0 1) (3 8) (1 -1) (2 1)))))
		(theorem F cgc_roundOne ((B C D class)) #"cgc_round B C /\ cgc_round B D -> C = D"
			(let* ((c (pth (up 2) 'anl)) (d (pth (up 2) 'anr)) (k (at 2 1)) (l (at 2 2))
					# not K < L, from C the round of K and D that of L
					(ge (λ (c d k l) `(mtd ,(pth c 'anr 'anl)
						,(mps 'cgc_roundsLe `(iand (iand (Lsyl cgc_roundNatB ,c) (iand ,(fst k) ,(fst l))) (iand ,(snd k) ,(snd l))) (pth d 'anr 'anr))))))
				(named `(Lmpd (Lsyl anl anl) ,(elim '(k) `(Lmpd (Lsyl anl (Lsyl anr anl)) ,(elim '(l)
					`(mEqTrd ,(snd k) (mEqTrd (Lsyl Tmuleq2 ,(mps 'cgc_antisym `(iand ,(fst k) ,(fst l)) (ge c d k l) (ge d c l k))) (opsSym ,(snd l)))))))))))
		(theorem F cgc_regionOne ((V R B U N T M class)) #"obl_region V R B U N -> obl_region V R B T M -> U = T /\ N = M" (proof (by lia :cert (((2 -1) (0 1)) ((3 -1) (1 1) (2 1) (0 -1))))))
		(theorem F cgc_regionPos ((V R B U N class)) #"obl_region V R B U N -> paLT mz N" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F cgc_regionBig ((V R B U N class)) #"obl_region V R B U N -> (pNat U /\ pNat N) /\ paLT mz N" '(iand obl_regionNat cgc_regionPos))
		(theorem F cgc_tileBig ((N R B Q M class)) #"cgc_tile N R B Q M -> (pNat Q /\ pNat M) /\ paLT mz M" (named '(!! eex c (Lsyl cgc_regionBig anr))))
		(theorem F cgc_tileOne ((N R B Q M T L class)) #"cgc_tile N R B Q M -> cgc_tile N R B T L -> Q = T /\ M = L"
			`(exp (Lmpd anl ,(elim '(c) `(Lmpd (Lsyl anr anl) ,(elim '(e)
				(mps 'cgc_regionOne (snd (at 2 1)) `(mpbird ,(congr 'congr_obl_region same same `(Lsyl cgc_roundOne (iand ,(fst (at 2 1)) (Lsyl anl anr))) same same) (Lsyl anr anr)))))))))
		(theorem F cgc_copyOne ((I F Q M T L class) (r b s d f t e u set) (bound v w n c set))
			#"cgc_sound I /\ cgc_map I F -> cgc_copy I F v n r b s d Q M /\ cgc_copy I F w c f t e u T L -> v = w -> (n = c /\ ((r = f /\ b = t) /\ (s = e /\ d = u))) /\ (Q = T /\ M = L)"
			(let* ((one (pth (at 2 1) 'anl)) (two (pth (at 2 1) 'anr)) (v-is (sym 'anr))
					(n-is (mps '(!! cgc_mapFun v n c) (pth (up 2) 'anr) (pth one 'anl 'anl) `(sylc xElL (Lsyl xEq1 ,v-is) ,(pth two 'anl 'anl))))
					(o-is (mps '(!! cgc_objOne v) (pth (up 2) 'anl) (pth one 'anl 'anr) `(mpbird ,(congr 'congr_cgc_obj same 'anr same same same same) ,(pth two 'anl 'anr)))))
				`(exp (exp (Lmpd (iand ,n-is ,o-is) (exp (iand anr
					,(mps 'cgc_tileOne '(Lsyl (Lsyl anr (Lsyl anl anlr)) anl)
						`(mpbird ,(congr 'congr_cgc_tile '(Lsyl anl anr) (pth 'anr 'anr 'anl 'anl) (pth 'anr 'anr 'anl 'anr) same same) (Lsyl (Lsyl anr (Lsyl anr anlr)) anl))))))))))

		# --A copy under way: it is the one that is being filled, whole, or begun
		(def F local cgc_state ((U L F X Y S V N R B T D Q M class)) wff
			#"(Q = X /\ M = Y \/ ~ paLT X (pAdd Q M) /\ cgc_whole U L F N R B T D) \/ ~ paLT Q S /\ cgc_begun U V R B Q")
		(define copies #"cgc_copies U L I F T X Y S G -> ")
		(define copy-names '(v n r b s d q m))
		(define copy-is #"cgc_copy I F v n r b s d q m -> ")
		(theorem F cgc_tiled ((U L I F T X Y S G class) (bound v n r b s d q m set)) (str copies #"pr v n e. F /\ cgc_obj I v r b s d -> E. q E. m cgc_tile n r b q m")
			(named `(Lsyl ,(inst '(v n r b s d)) anll)))
		(define (copy-at base) `(Lmpd anr (Lsyl ,(inst copy-names) ,(pth base 'anl 'anr))))
		(theorem F cgc_copyAt ((U L I F T X Y S G class) (bound v n r b s d q m set))
			(str copies copy-is #"(~ paLT q T /\ ~ paLT G (pAdd q m)) /\ cgc_state U L F X Y S v n r b s d q m")
			(named `(exp (Lsyl anl ,(copy-at 'anl)))))
		(theorem F cgc_copyNe ((U L I F T X Y S G class) (bound v n r b s d q m w c f t e u k l set))
			(str copies copy-is #"cgc_copy I F w c f t e u k l -> ~ v = w -> obl_clear q m k l")
			(named `(exp (Lsyl ,(inst '(w c f t e u k l)) (Lsyl anr ,(copy-at 'anl))))))
		(theorem F cgc_copyNeAt ((U L I F T X Y S G K N class) (bound v n r b s d q m w c f t e u set) (hK #"xSet K") (hN #"xSet N"))
			(str copies copy-is #"cgc_copy I F w c f t e u K N -> ~ v = w -> obl_clear q m K N")
			(of-names '((k hK) (l hN))
				'(imp (cgc_copies U L I F T X Y S G) (imp (cgc_copy I F v n r b s d q m) (imp (cgc_copy I F w c f t e u k l) (imp (not (= v w)) (obl_clear q m k l)))))
				'(!! cgc_copyNe v n r b s d q m w c f t e u k l)))
		(theorem F cgc_winIn ((Q M J A class)) #"((pNat Q /\ pNat M) /\ pNat J) /\ pNat A -> paLT A M -> pAdd Q A = J -> ~ paLT J Q /\ paLT J (pAdd Q M)" (proof (by lia :cert (((0 1)) ((0 -1) (1 1))))))
		(theorem F cgc_winIs ((Q M J class) (i set)) #"((pNat Q /\ pNat M) /\ pNat J) /\ i = J -> seq_win Q M i -> ~ paLT J Q /\ paLT J (pAdd Q M)"
			`(exp (Lmpd anr ,(elim '(a) (mps 'cgc_winIn '(iand (Lsyl anl anll) (word_belowNat (Lsyl anl anr))) '(Lsyl anr (Lsyl anl anr)) '(mEqTrd (Lsyl anr anr) (Lsyl anr anll)))))))
		(theorem F cgc_covered ((U L I F T X Y S G J class) (bound v n r b s d q m set))
			(str copies #"pNat J /\ (~ paLT J T /\ paLT J G) -> E. v E. n E. r E. b E. s E. d E. q E. m (cgc_copy I F v n r b s d q m /\ (~ paLT J q /\ paLT J (pAdd q m)))")
			(named `(exp (!! opsUseNat i (Lsyl anl anr) (Lmpd
				,(mps '(!! eal i) '(Lsyl anr anll) `(iand (Lsyl indNatCv (Lsyl anl anr)) (iand (mpbird (noteqd ,(congr 'congr_paLT '(Lsyl anr anr) same)) (Lsyl (Lsyl anl anr) anlr)) (mpbird ,(congr 'congr_paLT '(Lsyl anr anr) same) (Lsyl (Lsyl anr anr) anlr)))))
				,(foldr (λ (x p) `(!! eximd ,x ,p))
					`(exp (iand (Lsyl anl anr) ,(mps 'cgc_winIs '(iand (iand (Lsyl anl (Lsyl cgc_tileBig (Lsyl anr (Lsyl anl anr)))) (Lsyl (Lsyl anl anlr) anl)) (Lsyl (Lsyl anr anr) anl)) '(Lsyl anr anr)))) copy-names))))))
		(theorem F cgc_copiesTo ((W wff) (U L I F T X Y S G O P R class) (bound v n r b s d q m set) (c #"W -> cgc_copies U L I F T X Y S G")
				(h #"W -> cgc_copy I F v n r b s d q m -> cgc_state U L F X Y S v n r b s d q m -> cgc_state U L F O P R v n r b s d q m"))
			#"W -> cgc_copies U L I F T O P R G"
			(with-dummies ,(names-of 27) `(iand (iand ,(pth 'c 'anl 'anl)
				,(all copy-names `(exp (Lmpd ,(copy-at '(Lsyl c anl)) (exp (iand (iand (Lsyl anl (Lsyl anl anr)) (Lmpd (Lsyl anr (Lsyl anl anr)) (Lmpd anlr (Lsyl h anll)))) (Lsyl anr anr)))))))
				(Lsyl anr c))))

		# --The start: there is no copy
		(theorem F cgc_inNone ((A class) (Q wff)) #"A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F cgc_noneIs ((v n set)) #"pr v n e. cgc_none -> v = mz /\ n = mz"
			`(Lsyl (eori Lid (Lsyl cgc_inNone anr)) (bi1i (obl_setAt ,V ,V))))
		(theorem F cgc_noneNull () #"pr mz mz e. cgc_none" `(ax_mp tru (mpbird (La1i (obl_setAt ,(num 0) ,(num 0))) (orld (iand ,same ,same)))))
		(theorem F cgc_noneCopy ((I class) (v n r b s d set) (Q wff)) #"pr v n e. cgc_none /\ cgc_obj I v r b s d -> Q"
			(named '(sylc absurd (Lsyl anl anr) (Lsyl anl (Lsyl cgc_noneIs anl)))))
		(theorem F cgc_domC ((H A B class) (bound e set)) #"A = B -> E. e pr A e e. H -> E. e pr B e e. H" '(!! eximd e (Lsyl xElL xEq1)))
		(theorem F pub cgc_start ((U L C A I O P T E class) (bound k set))
			#"cgc_rest U L C A I O P /\ cgc_halves U C O P T E -> E. k (obl_space U T k /\ pAdd T k = E) -> cgc_inv U L C A I cgc_none O P T E T mz T T"
			(let* ((nt `(Lsyl (!! eex k ,(pth 'anl 'anl 'anl)) anr)) (irr `(Lsyl ordIrrefl ,nt)) (is (λ (p) `(Lsyl cgc_noneIs ,p)))
					(both (λ (part) `(exp (exp (mEqTrd ,(part (is 'anlr)) (opsSym ,(part (is 'anr)))))))))
				(named `(exp (iand (iand (Lsyl anl anll) anlr) (iand
					(iand
						(iand (La1i cgc_noneNull) (iand
							,(all '(v n) `(exp ,(mps '(!! cgc_domC e) (sym (fst (is 'anr))) (pth (up 3) 'anl 'anl 'anr 'anl 'anl))))
							(iand ,(all '(v n m) (both snd)) ,(all '(v w n) (both fst)))))
						(Lsyl anr anll))
					(iand
						(iand
							(iand ,(all '(v n r b s d) '(exp (Lsyl cgc_noneCopy anr))) ,(all copy-names '(exp (Lsyl cgc_noneCopy (Lsyl anl anr)))))
							,(all '(i) `(exp (sylc absurd ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr)))))
						(iand (iand (iand ,nt ,n0) (iand (Lsyl pAdd0 ,nt) (iand ,irr ,irr))) anr))))))))

		# --The next copy
		(theorem F cgc_nextNot ((S P M class)) #"pNat S /\ pNat P -> P = S /\ M = mz -> ~ paLT S (pAdd P M)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgc_nextAt ((U L I F T S G class) (bound v n r b s d q m set))
			#"cgc_copies U L I F T S mz S G -> pNat S /\ (~ paLT S T /\ paLT S G) -> E. v E. n E. r E. b E. s E. d E. q E. m (cgc_copy I F v n r b s d q m /\ (q = S /\ cgc_begun U v r b q))"
			(let* ((ns (fst (at 3 1))) (cov (at 3 2)) (nats `(iand ,ns ,(pth `(Lsyl cgc_tileBig ,(pth cov 'anl 'anr)) 'anl 'anl))) (past (pth cov 'anr 'anr)))
				`(exp (Lmpd ,(mps `(!! cgc_covered ,@copy-names) 'anl 'anr) ,(foldr (λ (x p) `(!! eximd ,x ,p))
					`(exp (iand (Lsyl anl anr) (Lmpd ,(snd (mps `(!! cgc_copyAt ,@copy-names) (up 2) '(Lsyl anl anr))) (eord
						(eord (exp (sylc absurd ,(mps 'cgc_nextNot nats 'anr) ,past)) (exp (sylc absurd (Lsyl anl anr) ,past)))
						(exp (iand ,(sym (mps 'cgc_antisym nats (pth cov 'anr 'anl) '(Lsyl anl anr))) (Lsyl anr anr)))))))
					copy-names)))))

		(define inv-names '(a c e f g h i j))
		(define (inv p . path) (apply pth (cons p path)))
		(define facts '(anl anl))
		(define olds '(anr anl anr))
		(define copies-of '(anr anr anl))
		(define sums '(anr anr anr anl))
		(define (part d path . more) (apply pth (append (list d) path more)))
		(theorem F cgc_noPos ((M class)) #"M = mz -> ~ paLT mz M" `(mpbird (noteqd ,(congr 'congr_paLT same 'Lid)) (La1i (ax_mp pZeroNat ordIrrefl))))
		(theorem F cgc_beyond ((Q M P S class)) #"((pNat Q /\ pNat M) /\ paLT mz M) /\ (pNat P /\ P = S) -> ~ paLT Q S -> paLT P (pAdd Q M)" (proof (by lia :cert ((0 1) (2 1) (1 1)))))
		(theorem F cgc_invNext ((U L C A I F O P T E S G class) (s set) (bound v n r b w d p y set))
			#"(cgc_inv U L C A I F O P T E S mz S G /\ cgc_copy I F v n r b w d p y) /\ (p = S /\ pAdd S y = s) -> cgc_inv U L C A I F O P T E S y s G"
			(let* ((cp (λ (d) (pth (up d) 'anl 'anr))) (iv (λ (d path . more) (apply part (cons (pth (up d) 'anl 'anl) (cons path more))))) (p-is (λ (d) (pth (up d) 'anr 'anl)))
					(end (λ (d) `(mEqTrd (Lsyl Taddeq1 ,(p-is d)) ,(pth (up d) 'anr 'anr))))
					(one (mps '(!! cgc_copyOne a v c n) `(iand ,(iv 3 facts 'anl 'anr 'anr) ,(iv 3 '(anr anl anl))) `(iand ,(at 3 1) ,(cp 3)) 'anr))
					(big `(Lsyl cgc_tileBig (Lsyl anr ,(at 4 1)))))
				(named `(iand (Lsyl anl anll) (iand ,(iv 0 '(anr anl)) (iand
					(!! cgc_copiesTo ,@inv-names ,(iv 0 copies-of) (exp (exp (casesd
						(exp (orld (orld (iand (mEqTrd ,(pth one 'anr 'anl) ,(p-is 3)) ,(pth one 'anr 'anr)))))
						(exp (Lmpd ,(at 3 2) (eord
							(eord (exp (sylc absurd (Lsyl cgc_noPos (Lsyl anr anr)) ,(snd big))) (exp (orld (orrd anr))))
							(exp (orrd (iand
								(Lmpd ,(mps `(!! cgc_copyNe ,@inv-names v n r b w d p y) (iv 4 copies-of) (at 4 1) (cp 4) (at 4 3)) (eord
									(exp (sylc absurd anr (Lsyl ,(mps 'cgc_beyond `(iand ,big (iand ,(pth `(Lsyl cgc_tileBig (Lsyl anr ,(cp 4))) 'anl 'anl) ,(p-is 4))) '(Lsyl anl anr)) anl)))
									(exp (mpbid (noteqd ,(congr 'congr_paLT same (end 5))) anr))))
								(Lsyl anr anr)))))))))))
					(iand
						(iand (iand ,(iv 0 sums 'anl 'anl) ,(pth `(Lsyl cgc_tileBig (Lsyl anr ,(cp 0))) 'anl 'anr)) (iand (Lsyl anr anr) (iand ,(iv 0 sums 'anr 'anr 'anl)
							(mpbid (noteqd ,(congr 'congr_paLT same (end 0))) ,(pth (mps `(!! cgc_copyAt v n r b w d p y) (iv 0 copies-of) (cp 0)) 'anl 'anr)))))
						,(iv 0 '(anr anr anr anr)))))))))

		# --What is to be swept
		(theorem F cgc_wordAt_ ((V R C Q M I J W class)) #"obl_region V R C Q M /\ (pNat I /\ pNat J) -> pAdd (ms I) J = R -> W = pAdd Q (pMul u8 I) -> pNat W -> (pNat J /\ pNat W) /\ pAdd W (pAdd (pMul u8 J) u10) = V" (proof (by lia :cert (#false ((0 1) (3 1) (2 8))))))
		(theorem F cgc_wordAt ((V R C Q M I J W class)) #"obl_region V R C Q M /\ (pNat I /\ pNat J) -> pAdd (ms I) J = R -> W = pAdd Q (pMul u8 I) -> pNat W -> obl_slotAt V J W" 'cgc_wordAt_)
		(theorem F cgc_notZero ((I class)) #"pNat I -> ~ paLT I mz" (proof (by lia)))
		(theorem F cgc_sweepStart ((U L A F X C M class) (v r b w d q z set))
			#"((obl_body U L A v r b w d /\ obl_region v r C q M) /\ (pNat r /\ cgc_fills w r)) /\ z = cgc_turned r w -> cgc_sweep U L A F q X z mz"
			(let* ((turned (λ (body) (all '(i x) `(exp (Lmpd (Lsyl (!! cgc_turnedE j) (sylc xElR anlr (Lsyl anl anr))) ,(elim '(j) body))))))
					(fills (λ (d) (pth (up d) 'anl 'anr))) (nats (λ (d) `(Lsyl (!! cgc_turnedIs j i x) (iand ,(fills d) ,(at d 2))))) (nj (pth (nats 3) 'anl 'anl)) (ni (λ (d) (pth (nats d) 'anl 'anr))) (reg (λ (d) (pth (up d) 'anl 'anl 'anr))))
				(named `(iand
					,(turned `(!! opsUseNat t (sylc pAddNat ,(pth (reg 2) 'anl 'anr 'anr 'anl) (sylc pMulNat ,n8 ,(ni 2))) (Lmpd
						,(mps '(!! obl_slotsAt j x t y) (pth (up 3) 'anl 'anl 'anl 'anr 'anl) (mps 'cgc_leftOver `(iand (iand ,(fst (fills 3)) ,(ni 3)) ,nj) (fst (at 3 2))) (snd (at 3 2))
							(mps 'cgc_wordAt `(iand ,(reg 3) (iand ,(ni 3) ,nj)) (fst (at 3 2)) '(Lsyl anr anr) '(Lsyl indNatCv (Lsyl anl anr))))
						(!! eximd y (anim2d (exp (mpbid ,(congr 'congr_mem_raw_loadRel same '(Lsyl anr anlr) same same) anr)))))))
					,(turned `(sylc absurd (Lsyl cgc_notZero ,(ni 2)) ,(snd (at 2 1))))))))
		(theorem F cgc_regionLike_ ((V R B U N P C Q Y class)) #"obl_region V R B U N -> obl_region P R C Q Y -> ((pNat V /\ pNat R) /\ (pNat C /\ (pNat U /\ pNat Y))) /\ (pAdd (pAdd U (pMul u8 R)) u8 = V /\ pAdd U Y = pAdd V C)" (proof (by lia :cert (#false (((0 1)) ((0 1) (3 1) (2 -1)))))))
		(theorem F cgc_regionLike ((V R B U N P C Q Y class)) #"obl_region V R B U N -> obl_region P R C Q Y -> obl_region V R C U Y" 'cgc_regionLike_)
		(theorem F cgc_holeI ((I F X Y H Q R K Z class) (bound v n b s d set))
			#"(pr v n e. F /\ cgc_obj I v R b s d) /\ ((cgc_head R b H /\ cgc_round b K) /\ ((obl_region v R K Q Y /\ obl_region n R K X Y) /\ Z = cgc_turned R s)) -> cgc_hole I F X Y H Q R K Z"
			(named (ex '(v n b s d) 'Lid)))
		(define next-is
			'(and (and (and (cgc_word U S v) (cgc_word U (pAdd S (u8)) h)) (and (and (cgc_hole I F S y h q r c z) (cgc_fills z r)) (= (pAdd (pAdd q (pMul (u8) r)) (u8)) v)))
				(and (and (= (pAdd S y) s) (cgc_inv U L C A I F O P T E S y s G)) (cgc_sweep U L A F q S z (mz)))))
		(theorem F pub cgc_scanNext ((U L C A I F O P T E S G class) (bound v h q r c y s z set))
			#"cgc_inv U L C A I F O P T E S mz S G /\ paLT S G -> E. v E. h E. q E. r E. c E. y E. s E. z (((cgc_word U S v /\ cgc_word U (pAdd S u8) h) /\ ((cgc_hole I F S y h q r c z /\ cgc_fills z r) /\ pAdd (pAdd q (pMul u8 r)) u8 = v)) /\ ((pAdd S y = s /\ cgc_inv U L C A I F O P T E S y s G) /\ cgc_sweep U L A F q S z mz))"
			(let* ((iv (λ (d path . more) (apply part (cons (pth (up d) 'anl) (cons path more))))) (copy (λ (d) (fst (at d 1)))) (o-is (λ (d) (pth (copy d) 'anl 'anr)))
					(p-is (λ (d) (pth (at d 1) 'anr 'anl))) (begun (λ (d) (pth (at d 1) 'anr 'anr)))
					(kept (λ (d) (mps '(!! cgc_oldsAt av ar b w d k l) (iv d olds) (o-is d)))) (reg (λ (d) (fst (at d 3)))) (tile (λ (d) (at d 4)))
					(fills (λ (d) (fst (mps '(!! cgc_objFills av) (iv d facts 'anl 'anr 'anr) (o-is d))))) (nr (λ (d) (pth (reg d) 'anl 'anl 'anr)))
					(old-reg (mps 'cgc_regionLike (reg 6) (snd (tile 6)))) (z-is (at 6 5)) (s-is (sym (snd (at 6 6)))))
				(named `(Lmpd ,(mps '(!! cgc_nextAt av n ar b w d p ay) (iv 0 copies-of) `(iand ,(iv 0 sums 'anl 'anl) (iand ,(iv 0 sums 'anr 'anr 'anl) anr))) ,(elim '(av n ar b w d p ay)
					`(Lmpd ,(snd (begun 1)) ,(elim '(ah) `(Lmpd ,(pth (kept 2) 'anl 'anl) ,(elim '(aq e) `(Lmpd ,(snd (copy 3)) ,(elim '(ac)
						`(!! opsUse az (Lsyl (!! cgc_turnedSet az) (iand ,(nr 4) ,(fills 4)))
							(!! opsUseNat as (sylc pAddNat ,(iv 5 sums 'anl 'anl) ,(pth (tile 5) 'anr 'anl 'anr 'anr 'anr))
								,(put-names '() (map (λ (x) `(,x ,V)) '(v h q r c y s z)) (λ (lf eq) (lf next-is `(iand
									(iand
										(iand (mpbid ,(congr 'congr_mem_raw_loadRel same (p-is 6) same same) ,(fst (begun 6)))
											(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl Taddeq1 ,(p-is 6)) same same) ,(fst (at 6 2))))
										(iand
											(iand
												(Lsyl (!! cgc_holeI av n b w d) (iand ,(fst (copy 6)) (iand (iand ,(snd (at 6 2)) ,(fst (tile 6)))
													(iand (iand ,old-reg (mpbid ,(congr 'congr_obl_region same same same (p-is 6) same) ,(snd (tile 6)))) ,z-is))))
												(mpbird ,(congr 'congr_cgc_fills z-is same) (Lsyl cgc_turnedFills (iand ,(nr 6) ,(fills 6)))))
											,(pth (reg 6) 'anr 'anl)))
									(iand
										(iand ,s-is (Lsyl (!! cgc_invNext av n ar b w d p ay) (iand (iand ,(pth (up 6) 'anl) ,(copy 6)) (iand ,(p-is 6) ,s-is))))
										(Lsyl cgc_sweepStart (iand (iand (iand ,(fst (kept 6)) ,old-reg) (iand ,(nr 6) ,(fills 6))) ,z-is))))))))))))))))))))

		# --Where the slots are
		(theorem F cgc_leOr ((N M class)) #"pNat N /\ pNat M -> ~ paLT N M -> (M = N \/ paLT M N)"
			`(exp (Lmpd ,(mps 'word_compare 'anll 'anlr) (eord (exp ,(mps 'obl_leNe 'anll 'anr)) (exp (sylc absurd anlr anr))))))
		(theorem F cgc_withinFit ((A N Q K D class)) #"((pNat A /\ pNat N) /\ (pNat Q /\ pNat K)) /\ pNat D -> pAdd A D = Q -> ~ paLT (pAdd A N) (pAdd Q K) -> ~ paLT N (pAdd D K)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgc_readIn ((U A N Q K class)) #"mem_raw_readable U A N /\ (pNat A /\ pNat N) -> obl_within Q K A N -> mem_raw_readable U Q K"
			(let* ((nd '(Lsyl indNatCv (Lsyl anl anr))) (an '(Lsyl anr anll)) (qk '(Lsyl anl anlr))
					(fit (mps 'cgc_withinFit `(iand (iand ,an ,qk) ,nd) '(Lsyl anr anr) (pth 'anlr 'anr 'anr))))
				`(exp (Lmpd ,(mps '(!! cgc_left d) '(iand (Lsyl anl (Lsyl anr anl)) (Lsyl anl (Lsyl anl anr))) (pth 'anr 'anr 'anl)) ,(elim '(d)
					`(mpbid ,(congr 'congr_bytes_seq
							`(mEqTrd (Lsyl obl_sliceSlice (iand (iand (iand ,(fst an) ,nd) (iand ,(snd qk) ,(snd an))) ,fit)) ,(congr 'congr_bytes_slice same '(Lsyl anr anr) same)) same)
						,(mps 'bytes_sliceSeq (pth 'anll 'anl) nd (snd qk) (mps 'cgc_leOr `(iand ,(snd an) (sylc pAddNat ,nd ,(snd qk))) fit))))))))
		(theorem F cgc_regionLen ((V R K Q Y class)) #"obl_region V R K Q Y -> pAdd (pAdd (pMul u8 R) u8) K = Y" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F cgc_oldEnd ((Q Y O N P class)) #"pAdd O N = P -> ~ paLT P (pAdd Q Y) -> ~ paLT (pAdd O N) (pAdd Q Y)" `(bi2d (noteqd ,(congr 'congr_paLT 'Lid same))))
		(theorem F cgc_newEnd ((X Y S G K E class)) #"((pNat X /\ pNat Y) /\ (pNat K /\ pNat G)) /\ (pAdd X Y = S /\ pAdd G K = E) -> ~ paLT G S -> ~ paLT E (pAdd X Y)" (proof (by lia :cert ((0 1) (2 1) (1 1)))))
		(theorem F cgc_holeE ((I F X Y H Q R K Z class) (bound v n b s d set))
			#"cgc_hole I F X Y H Q R K Z -> E. v E. n E. b E. s E. d ((pr v n e. F /\ cgc_obj I v R b s d) /\ ((cgc_head R b H /\ cgc_round b K) /\ ((obl_region v R K Q Y /\ obl_region n R K X Y) /\ Z = cgc_turned R s)))" 'Lid)
		(theorem F cgc_headNumNat ((R B H class)) #"pNat R /\ pNat B -> cgc_head R B H -> pNat H"
			`(exp (mpbird (Lsyl obl_natC (Lsyl anr anr)) (sylc pAddNat (sylc pAddNat (La1i ,(bkM-nat (expt 2 63))) (sylc pMulNat (La1i ,(bkM-nat (expt 2 32))) anll)) anlr))))
		(theorem F cgc_holeNat ((I F X Y H Q R K Z class)) #"cgc_hole I F X Y H Q R K Z -> ((pNat X /\ pNat Y) /\ (pNat Q /\ (pNat R /\ pNat K))) /\ pNat H"
			(let ((reg (λ (k) (pth 'anr 'anr 'anr 'anl k))) (head (pth 'anr 'anr 'anl 'anl)))
				`(Lmpd (!! cgc_holeE v n b s d) ,(elim '(v n b s d)
					`(iand (iand (Lsyl obl_regionNat ,(reg 'anr)) (iand (Lsyl anl (Lsyl obl_regionNat ,(reg 'anl))) (iand ,(pth (reg 'anl) 'anl 'anl 'anr) ,(pth (reg 'anl) 'anl 'anr 'anl))))
						,(mps 'cgc_headNumNat `(iand ,(pth (reg 'anl) 'anl 'anl 'anr) (Lsyl cgc_roundNatB ,(pth 'anr 'anr 'anl 'anr))) head))))))
		(define hole-at #"(((pNat Q /\ pNat R) /\ (pNat K /\ pAdd (pAdd (pMul u8 R) u8) K = Y)) /\ (~ paLT Q O /\ ~ paLT P (pAdd Q Y))) /\ (mem_raw_readable U Q Y /\ mem_raw_readable U X Y)")
		(theorem F cgc_holeAt1 ((U L C A I F O P T E X S G H Z class) (bound y q r k set))
			#"cgc_inv U L C A I F O P T E X y S G /\ cgc_hole I F X y H q r k Z -> (((pNat q /\ pNat r) /\ (pNat k /\ pAdd (pAdd (pMul u8 r) u8) k = y)) /\ (~ paLT q O /\ ~ paLT P (pAdd q y))) /\ (mem_raw_readable U q y /\ mem_raw_readable U X y)"
			(let* ((iv (λ (d path . more) (apply part (cons (pth (up d) 'anl) (cons path more))))) (h (λ (d . path) (apply pth (cons (at d 1) path))))
					(old (λ (d) (h d 'anr 'anr 'anl 'anl))) (new (λ (d) (h d 'anr 'anr 'anl 'anr))) (nats (λ (reg) (fst reg)))
					(in (λ (d) (mps '(!! cgc_apartAt v r b s d q y) (iv d facts 'anr 'anl) `(iand ,(h d 'anl 'anr) (Lsyl (!! iex k) (iand ,(h d 'anr 'anl 'anr) ,(old d)))))))
					(halves (λ path (apply pth (cons (at 3 2) path)))) (rests (at 3 3)))
				(named `(Lmpd (Lsyl (!! cgc_holeE v n b s d) anr) ,(elim '(v n b s d) `(iand
					(iand (iand (iand ,(pth (old 1) 'anl 'anr 'anr 'anl) ,(pth (old 1) 'anl 'anl 'anr)) (iand ,(pth (old 1) 'anl 'anr 'anl) (Lsyl cgc_regionLen ,(old 1)))) ,(in 1))
					(Lmpd ,(iv 1 '(anl anr)) ,(elim '(i j) `(Lmpd ,(iv 2 '(anr anr anr anr)) ,(elim '(l) `(iand
						,(mps 'cgc_readIn `(iand ,(halves 'anr 'anr 'anl 'anl) ,(halves 'anl 'anl))
							`(iand (Lsyl obl_regionNat ,(old 3)) (iand ,(fst (in 3)) ,(mps 'cgc_oldEnd (halves 'anr 'anl 'anl 'anl) (snd (in 3))))))
						,(mps 'cgc_readIn `(iand ,(halves 'anr 'anr 'anl 'anr) ,(halves 'anl 'anr))
							`(iand (Lsyl obl_regionNat ,(new 3)) (iand ,(iv 3 sums 'anr 'anr 'anl)
								,(mps 'cgc_oldEnd (halves 'anr 'anl 'anl 'anr)
									(mps 'cgc_newEnd `(iand (iand (Lsyl obl_regionNat ,(new 3)) (iand ,(pth rests 'anl 'anl 'anr) ,(pth rests 'anl 'anl 'anl)))
										(iand ,(iv 3 sums 'anr 'anl) ,(snd rests))) (iv 3 sums 'anr 'anr 'anr)))))))))))))))))
		(theorem F cgc_holeAtC ((U L C A I F O P T E X Y S G H Q R K Z class) (y q r k set))
			(str #"y = Y /\ (q = Q /\ (r = R /\ k = K)) -> ((cgc_inv U L C A I F O P T E X y S G /\ cgc_hole I F X y H q r k Z -> (((pNat q /\ pNat r) /\ (pNat k /\ pAdd (pAdd (pMul u8 r) u8) k = y)) /\ (~ paLT q O /\ ~ paLT P (pAdd q y))) /\ (mem_raw_readable U q y /\ mem_raw_readable U X y)) <-> (cgc_inv U L C A I F O P T E X Y S G /\ cgc_hole I F X Y H Q R K Z -> "
				hole-at "))") (proof (by congr)))
		(theorem F pub cgc_holeAt ((U L C A I F O P T E X Y S G H Q R K Z class))
			(str #"cgc_inv U L C A I F O P T E X Y S G /\ cgc_hole I F X Y H Q R K Z -> " hole-at)
			(let ((nat (λ (d . path) (apply pth (cons `(Lsyl cgc_holeNat (Lsyl anr ,(up d))) (cons 'anl path))))) (is (λ (i) `(Lsyl anr ,(at 4 i)))))
				`(!! opsUseNat y ,(nat 0 'anl 'anr) (!! opsUseNat q ,(nat 1 'anr 'anl) (!! opsUseNat r ,(nat 2 'anr 'anr 'anl) (!! opsUseNat k ,(nat 3 'anr 'anr 'anr)
					(Lmpd ,(up 4) (mpbid (Lsyl cgc_holeAtC (iand ,(is 1) (iand ,(is 2) (iand ,(is 3) ,(is 4))))) (La1i (!! cgc_holeAt1 y q r k))))))))))

		# --Octets by words
		(theorem F cgc_octetsBelow ((Q D N J class))
			#"((pNat Q /\ pNat D) /\ (pNat N /\ pNat J)) /\ ~ paLT N (pAdd J u8) -> ~ paLT D (pAdd Q N) -> ~ paLT (pAdd D J) (pAdd Q J) /\ ~ paLT (pAdd D J) (pAdd (pAdd Q J) u8)" (proof (by lia :cert (((1 1)) ((1 1) (0 1))))))
		(theorem F cgc_octetsAbove ((Q D N J class))
			#"((pNat Q /\ pNat D) /\ (pNat N /\ pNat J)) /\ ~ paLT N (pAdd J u8) -> ~ paLT Q (pAdd D N) -> ~ paLT Q (pAdd (pAdd D J) u8) /\ ~ paLT (pAdd Q J) (pAdd (pAdd D J) u8)" (proof (by lia :cert (((0 1) (1 1)) ((1 1) (0 1))))))
		(theorem F cgc_octetsClear ((Q D N J class))
			#"((pNat Q /\ pNat D) /\ (pNat N /\ pNat J)) /\ ~ paLT N (pAdd J u8) -> obl_clear Q N D N -> obl_clear (pAdd D J) u8 Q J /\ obl_clear (pAdd D J) u8 (pAdd Q J) u8"
			(let ((below (mps 'cgc_octetsBelow 'anll 'anr)) (above (mps 'cgc_octetsAbove 'anll 'anr)))
				`(exp (Lmpd anr (eord (exp (iand (orrd ,(fst below)) (orrd ,(snd below)))) (exp (iand (orld ,(fst above)) (orld ,(snd above)))))))))
		(theorem F pub cgc_octetsNext ((U Q D N J X U2 class))
			#"bytes_slice U Q J = bytes_slice U D J /\ ((pNat Q /\ pNat D) /\ (pNat N /\ pNat J)) -> obl_clear Q N D N /\ ~ paLT N (pAdd J u8) -> cgc_word U (pAdd Q J) X /\ mem_raw_storeRel U (pAdd D J) u8 X U2 -> bytes_slice U2 Q (pAdd J u8) = bytes_slice U2 D (pAdd J u8)"
			(let* ((nats (snd (up 2))) (nq (pth nats 'anl 'anl)) (nd (pth nats 'anl 'anr)) (nj (pth nats 'anr 'anr)) (nqj `(sylc pAddNat ,nq ,nj)) (ndj `(sylc pAddNat ,nd ,nj))
					(clr (mps 'cgc_octetsClear `(iand ,nats ,(snd (at 2 1))) (fst (at 2 1)))) (st (snd (at 2 2)))
					(keep (λ (nb clear) `(Lsyl cgc_storeSlice (iand ,st (iand (iand ,ndj ,nb) ,clear))))))
				`(exp (exp (Lsyl cgc_join (iand (iand (iand ,nq ,nd) (iand ,nj ,n8)) (iand
					(mEqTrd ,(keep nq (fst clr)) (mEqTrd ,(fst (up 2)) ,(sym (keep nd `(Lsyl cgc_past (iand (iand ,nd ,nj) ,n8))))))
					(mEqTrd ,(keep nqj (snd clr)) (mEqTrd ,(pth (at 2 2) 'anl 'anr 'anr) ,(sym `(Lsyl cgc_storedSlice (iand ,ndj ,st))))))))))))

		# --The copy is whole
		(theorem F cgc_wholeIn_ ((V R K U N B class))
			#"obl_region V R K U N -> pNat B -> ~ paLT K B -> ((pNat U /\ pNat (pMul u8 R)) /\ (~ paLT U U /\ ~ paLT (pAdd U N) (pAdd U (pMul u8 R)))) /\ ((pNat V /\ pNat B) /\ (~ paLT V U /\ ~ paLT (pAdd U N) (pAdd V B)))" (proof (by lia :cert ((#false (#false ((0 1) (1 -1)))) (#false (((0 1)) ((1 -1) (2 1))))))))
		(theorem F cgc_wholeIn ((V R K U N B class)) #"obl_region V R K U N -> pNat B -> ~ paLT K B -> obl_within U (pMul u8 R) U N /\ obl_within V B U N" 'cgc_wholeIn_)
		(theorem F cgc_wholeHeld1 ((U N R B K Y class) (bound u n set))
			#"obl_region N R K u Y /\ ((pNat B /\ ~ paLT K B) /\ mem_raw_readable U u Y) -> obl_held U N R B"
			(let* ((nb '(Lsyl anl anrl)) (in (mps 'cgc_wholeIn 'anl nb '(Lsyl anr anrl))) (read (λ (p) (mps 'cgc_readIn '(iand anrr (Lsyl obl_regionNat anl)) p)))
					(reg (mps 'cgc_regionTo 'anl nb)))
				(named `(!! opsUseNat n ,(pth reg 'anl 'anr 'anr 'anr) ,(ex '(u n) `(iand
					(mpbird ,(congr 'congr_obl_region same same same same '(Lsyl anr anr)) (Lsyl ,reg anl))
					(Lsyl (iand ,(read (fst in)) ,(read (snd in))) anl)))))))
		(theorem F cgc_wholeHeldC ((U N R B K X Y class) (u set))
			#"u = X -> ((obl_region N R K u Y /\ ((pNat B /\ ~ paLT K B) /\ mem_raw_readable U u Y) -> obl_held U N R B) <-> (obl_region N R K X Y /\ ((pNat B /\ ~ paLT K B) /\ mem_raw_readable U X Y) -> obl_held U N R B))" (proof (by congr)))
		(theorem F cgc_wholeHeld ((U N R B K X Y class))
			#"obl_region N R K X Y /\ ((pNat B /\ ~ paLT K B) /\ mem_raw_readable U X Y) -> obl_held U N R B"
			(named '(!! opsUseNat u (Lsyl (Lsyl anl obl_regionNat) anl) (Lmpd anl (mpbid (Lsyl cgc_wholeHeldC (Lsyl anr anr)) (La1i (!! cgc_wholeHeld1 u n)))))))
		(theorem F cgc_slotBelow ((I R class)) #"pNat I /\ pNat R -> paLT I R -> ~ paLT R (ms I)" (proof (by lia :cert ((0 1)))))
		(theorem F cgc_slotSwap ((I D R class)) #"pNat I /\ pNat D -> pAdd (ms I) D = R -> pAdd (ms D) I = R" (proof (by lia :cert ((0 1)))))
		(theorem F cgc_slotFrom ((V R K X Y I Q D class)) #"(obl_region V R K X Y /\ obl_slotAt V I Q) /\ pNat D -> pAdd (ms I) D = R -> pAdd X (pMul u8 D) = Q" (proof (by lia :cert ((2 -1) (0 1) (3 8)))))
		(theorem F cgc_wholeSlots ((U L F N R K X Y Z S class) (bound i x q y d set))
			#"(obl_region N R K X Y /\ Z = cgc_turned R S) /\ cgc_sent U L F X Z R -> obl_slots U L F N R S"
			(let* ((reg (λ (d) (pth (up d) 'anl 'anl))) (slot (λ (d) (at d 3))) (ni (λ (d) (pth (slot d) 'anl 'anl))) (nr (λ (d) (pth (reg d) 'anl 'anl 'anr)))
					(nd '(Lsyl indNatCv (Lsyl anl anr))) (is '(Lsyl anr anr)))
				(named (all '(i x q) `(exp (exp (exp (Lmpd ,(mps '(!! cgc_left d) `(iand (Lsyl pSuccNat ,(ni 3)) ,(nr 3)) (mps 'cgc_slotBelow `(iand ,(ni 3) ,(nr 3)) (at 3 1))) ,(elim '(d)
					`(Lmpd (Lmpd (iand
							(mpbird ,(congr 'congr_wcel same (pth (up 4) 'anl 'anr)) (Lsyl (!! cgc_turnedI i) (iand ,(mps 'cgc_slotSwap `(iand ,(ni 4) ,nd) is) ,(at 4 2))))
							,(mps 'cgc_leftOver `(iand (iand ,(nr 4) ,(ni 4)) ,nd) is))
							(Lsyl ,(inst '(d x)) ,(snd (up 4)))) (!! eximd y (exp (iand (Lsyl anl anr) (mpbid ,(congr 'congr_mem_raw_loadRel same
							(mps 'cgc_slotFrom `(iand (iand ,(reg 5) ,(slot 5)) (Lsyl ,nd anl)) `(Lsyl ,is anl)) same same) (Lsyl anr anr)))))))))))))))
		(theorem F cgc_zeroFit ((K B class)) #"pNat K /\ pNat B -> ~ paLT K B -> ~ paLT K (pAdd mz B)" (proof (by lia :cert ((0 1)))))
		(theorem F cgc_prefix ((U V N K B class))
			#"((pNat V /\ pNat N) /\ (pNat K /\ pNat B)) /\ ~ paLT K B -> bytes_slice U V K = bytes_slice U N K -> bytes_slice U V B = bytes_slice U N B"
			(let* ((kb (pth 'anll 'anr)) (part (λ (na) `(mEqTrd (Lsyl obl_sliceSlice (iand (iand (iand ,na ,n0) (iand ,(snd kb) ,(fst kb))) ,(mps 'cgc_zeroFit kb '(Lsyl anr anl))))
					,(congr 'congr_bytes_slice same `(Lsyl pAdd0 ,na) same)))))
				`(exp (mEqTrd ,(sym (part (pth 'anll 'anl 'anl))) (mEqTrd ,(congr 'congr_bytes_slice 'anr same same) ,(part (pth 'anll 'anl 'anr)))))))
		(theorem F cgc_wholeHead ((U N R B K X Y H class) (bound q h j set))
			#"(obl_region N R K X Y /\ cgc_head R B H) /\ (pNat H /\ cgc_word U (pAdd X (pMul u8 R)) H) -> E. h (cgc_headAt U N h /\ cgc_head R B h)"
			(let ((reg (λ (d) (pth (up d) 'anl 'anl))) (h-is '(Lsyl anr anlr)) (q-is '(Lsyl anr anr)))
				(named `(!! opsUseNat j (Lsyl anl anr) (!! opsUseNat q (sylc pAddNat ,(pth (reg 1) 'anl 'anr 'anr 'anl) (sylc pMulNat ,n8 ,(pth (reg 1) 'anl 'anl 'anr)))
					,(put-names '() `((h ,V)) (λ (lf eq) (lf '(and (cgc_headAt U N h) (cgc_head R B h)) `(iand
						(Lsyl (!! iex q) (iand (mEqTrd (Lsyl Taddeq1 ,q-is) ,(pth (reg 2) 'anr 'anl))
							(mpbird ,(congr 'congr_mem_raw_loadRel same q-is same h-is) ,(pth (up 2) 'anr 'anr))))
						(mpbird ,(congr 'congr_cgc_head same same h-is) ,(pth (up 2) 'anl 'anr)))))))))))
		(theorem F cgc_wholeIs ((U L F N V R B K Q X Y Z S D H class))
			#"((obl_region V R K Q Y /\ obl_region N R K X Y) /\ Z = cgc_turned R S) /\ ((cgc_head R B H /\ cgc_round B K) /\ (mem_raw_readable U X Y /\ bytes_slice U V B = D)) -> (cgc_sent U L F X Z R /\ cgc_word U (pAdd X (pMul u8 R)) H) /\ bytes_slice U (pAdd (pAdd Q (pMul u8 R)) u8) K = bytes_slice U (pAdd (pAdd X (pMul u8 R)) u8) K -> cgc_whole U L F N R B S D"
			(let* ((g (λ path (apply pth (cons 'anl path)))) (old (g 'anl 'anl 'anl)) (new (g 'anl 'anl 'anr)) (hd (g 'anr 'anl 'anl)) (rnd (g 'anr 'anl 'anr))
					(nb `(Lsyl cgc_roundNatB ,rnd)) (bk (pth rnd 'anr 'anl)) (nr (pth new 'anl 'anl 'anr)))
				(named `(exp (iand
					(iand (Lsyl cgc_wholeHeld (iand ,new (iand (iand ,nb ,bk) ,(g 'anr 'anr 'anl)))) (iand
						(Lsyl cgc_wholeSlots (iand (iand ,new ,(g 'anl 'anr)) (Lsyl anl anrl)))
						(mEqTrd ,(mps 'cgc_prefix `(iand (iand (iand ,(pth new 'anl 'anl 'anl) ,(pth old 'anl 'anl 'anl)) (iand ,(pth new 'anl 'anr 'anl) ,nb)) ,bk)
							`(mEqTrd ,(congr 'congr_bytes_slice same (sym (pth new 'anr 'anl)) same) (mEqTrd ,(sym '(Lsyl anr anr)) ,(congr 'congr_bytes_slice same (pth old 'anr 'anl) same))))
							,(g 'anr 'anr 'anr))))
					(Lsyl cgc_wholeHead (iand (iand ,new ,hd) (iand ,(mps 'cgc_headNumNat `(iand ,nr ,nb) hd) (Lsyl anr anrl)))))))))
		(theorem F cgc_movedOn ((X Y S I J class)) #"((pNat X /\ pNat Y) /\ (pNat I /\ pNat J)) /\ pAdd X Y = S -> ~ paLT X (pAdd I J) -> ~ paLT S (pAdd I J)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgc_movedAt ((X Y S I J class)) #"((pNat X /\ pNat Y) /\ (pNat I /\ pNat J)) /\ pAdd X Y = S -> I = X /\ J = Y -> ~ paLT S (pAdd I J)" (proof (by lia :cert ((2 1) (1 1) (0 1)))))
		(theorem F cgc_movedT ((X Y S T class)) #"((pNat X /\ pNat Y) /\ pNat T) /\ pAdd X Y = S -> ~ paLT X T -> ~ paLT S T" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgc_meets ((X Y I J class)) #"((pNat I /\ pNat J) /\ paLT mz J) /\ (pNat X /\ pNat Y) -> I = X /\ J = Y -> paLT X (pAdd I J) /\ paLT I (pAdd X Y)" (proof (by lia :cert (((0 -1) (2 1)) ((0 1) (2 1) (1 1))))))
		(theorem F cgc_halvesNat ((U C O P T E class)) #"cgc_halves U C O P T E -> pNat T" (named `(!! eex n (!! eex m ,(pth 'anl 'anr 'anl)))))
		(define scanned-of (λ (and x y r k)
			(str "(cgc_inv U L C A I F O P T E " x " " y " S G /\\ cgc_hole I F " x " " y " H Q " r " " k " Z) " and " ((cgc_sent U L F " x " Z " r " /\\ cgc_word U (pAdd " x " (pMul u8 " r ")) H) /\\ bytes_slice U (pAdd (pAdd Q (pMul u8 " r
				")) u8) " k " = bytes_slice U (pAdd (pAdd " x " (pMul u8 " r ")) u8) " k ") -> cgc_inv U L C A I F O P T E S mz S G")))
		(theorem F cgc_scanned1 ((U L C A I F O P T E S G H Q Z class) (bound x y r k set)) (scanned-of "/\\" "x" "y" "r" "k")
			# at depth d, 1 where the names of the object are known
			(let* ((iv (λ (d path . more) (apply part (cons (pth (up d) 'anl 'anl) (cons path more))))) (h (λ (d . path) (apply pth (cons (at d 1) path))))
					(xy (λ (d) (iv d sums 'anl))) (xs (λ (d) (iv d sums 'anr 'anl))) (rnd (λ (d) (h d 'anr 'anl 'anr))) (new (λ (d) (h d 'anr 'anr 'anl 'anr)))
					(cp (λ (d) `(iand ,(h d 'anl) (Lsyl (!! iex k) (iand ,(rnd d) ,(new d))))))
					(whole (λ (d) (mps 'cgc_wholeIs
						`(iand ,(h d 'anr 'anr) (iand ,(h d 'anr 'anl) (iand (Lsyl anr (Lsyl anr (Lsyl cgc_holeAt ,(pth (up d) 'anl))))
							,(pth (mps '(!! cgc_oldsAt av r ab as ad e n) (iv d olds) (h d 'anl 'anr)) 'anl 'anr 'anr))))
						(pth (up d) 'anr))))
					(big (λ (d) `(Lsyl cgc_tileBig (Lsyl anr ,(at d 2))))) (nats (λ (d) `(iand (iand ,(xy d) ,(fst (big d))) ,(xs d))))
					(one (mps '(!! cgc_copyOne a av c an) `(iand ,(iv 5 facts 'anl 'anr 'anr) ,(iv 5 '(anr anl anl))) `(iand ,(at 5 2) ,(cp 5)) 'anr))
					(meets (mps 'cgc_meets `(iand ,(big 5) ,(xy 5)) (at 5 4)))
					(ns `(mpbid (Lsyl obl_natC ,(xs 1)) (sylc pAddNat ,(fst (xy 1)) ,(snd (xy 1))))))
				(with-dummies ,(names-of 33) `(Lmpd (Lsyl (!! cgc_holeE av an ab as ad) (Lsyl anr anl)) ,(elim '(av an ab as ad) `(iand ,(iv 1 '(anl)) (iand ,(iv 1 '(anr anl)) (iand
					(!! cgc_copiesTo ,@inv-names ,(iv 1 copies-of) (exp (exp (Lmpd anr (eord
						(eord
							(exp (orld (orrd (iand ,(mps 'cgc_movedAt (nats 4) 'anr) (casesd
								(exp (mpbird ,(congr 'congr_cgc_whole same same same (pth one 'anl 'anl) (pth one 'anl 'anr 'anl 'anl) (pth one 'anl 'anr 'anl 'anr) (pth one 'anl 'anr 'anr 'anl) (pth one 'anl 'anr 'anr 'anr)) ,(whole 5)))
								(exp (Lmpd ,(mps `(!! cgc_copyNeAt ,@inv-names av an r ab as ad ,V ,V) (iv 5 copies-of) (at 5 2) (cp 5) 'anr) (eord
									(exp (sylc absurd anr (Lsyl ,(fst meets) anl))) (exp (sylc absurd anr (Lsyl ,(snd meets) anl)))))))))))
							(exp (orld (orrd (iand ,(mps 'cgc_movedOn (nats 4) (fst 'anr)) (Lsyl anr anr))))))
						(exp (orrd anr)))))))
					(iand
						(iand (iand ,ns ,n0) (iand (Lsyl pAdd0 ,ns) (iand
							,(mps 'cgc_movedT `(iand (iand ,(xy 1) (Lsyl cgc_halvesNat ,(iv 1 '(anl anr)))) ,(xs 1)) (iv 1 sums 'anr 'anr 'anl))
							,(iv 1 sums 'anr 'anr 'anr))))
						,(iv 1 '(anr anr anr anr)))))))))))
		(theorem F cgc_scannedC ((U L C A I F O P T E X Y S G H Q R K Z class) (x y r k set))
			(str #"x = X /\ (y = Y /\ (r = R /\ k = K)) -> ((" (scanned-of "/\\" "x" "y" "r" "k") ") <-> (" (scanned-of "/\\" "X" "Y" "R" "K") "))") (proof (by congr)))
		(theorem F pub cgc_scanned ((U L C A I F O P T E X Y S G H Q R K Z class)) (scanned-of "->" "X" "Y" "R" "K")
			(let ((nat (λ (d . path) (apply pth (cons `(Lsyl cgc_holeNat (Lsyl anr (Lsyl anl ,(up d)))) (cons 'anl path))))) (is (λ (i) `(Lsyl anr ,(at 4 i)))))
				`(exp (!! opsUseNat x ,(nat 0 'anl 'anl) (!! opsUseNat y ,(nat 1 'anl 'anr) (!! opsUseNat r ,(nat 2 'anr 'anr 'anl) (!! opsUseNat k ,(nat 3 'anr 'anr 'anr)
					(Lmpd ,(up 4) (mpbid (Lsyl cgc_scannedC (iand ,(is 1) (iand ,(is 2) (iand ,(is 3) ,(is 4))))) (La1i (!! cgc_scanned1 x y r k)))))))))))
		))
