# The nodes of a datum #u8(…) as the places that its F octets are read from, the Ith from the node at P. There are no more nodes than places for them
(define-library (frontend lisp reader proof octetnodes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (backend object proof tac) named)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof listed) F) frontend/lisp/reader/proof/listed:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/octetnodes"))
		(import-unit F frontend/lisp/reader/proof/listed:F)
		(define str string-append)

		# -- The first node of a list from S on is not below S
		(def F local lrcAboveAt ((B P S A class)) wff #"P = lrn_at B A /\ (pNat A /\ ~ paLT A S)")
		(theorem F lrcAboveAtC ((B P S A C class)) "A = C -> (lrcAboveAt B P S A <-> lrcAboveAt B P S C)" (proof (by congr)))
		(def F local lrcAbove ((B P S class) (dummy a set)) wff "E. a lrcAboveAt B P S a")
		(def F local lrcFrom ((B W P S class)) wff #"(W = u4 \/ P = mz) \/ lrcAbove B P S")
		(theorem F lrcNodesFromC ((B W P S V O R class)) #"W = V /\ (P = O /\ S = R) -> (lrcFrom B W P S <-> lrcFrom B V O R)" (proof (by congr)))
		(theorem F lrcFromNone ((B class) (s set)) "lrcFrom B (Tb1 u1) mz s" `(ax_mp tru (orld (orrd ,refl))))
		(theorem F lrcFromLast ((B class) (p s set)) "lrcFrom B u4 p s" `(ax_mp tru (orld (orld ,refl))))
		(theorem F lrcFromMore ((M B Q class) (w s e p r a b c d set))
			#"((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r) /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d) -> lrcFrom B w p s"
			`(orrd (!! xPut a1 xSetS (mpbird (Lsyl lrcAboveAtC anr)
				,(down `(iand ,(fst (fst 'anl)) (iand (Lsyl anl (Lsyl anl (Lsyl lrn_isEnds ,(fst 'anr)))) ,(snd (snd (fst 'anl))))))))))
		(theorem F lrcFromStep ((M B Q class) (w p s e d i z set) (bound u set)) #"(A. u (u es. i -> u ec. sxuOf (lrn_rule M B Q)) /\ lrnStep M B Q i z) /\ z = lrn_row w p s e d -> lrcFrom B w p s"
			'(:steps (by decide lrn_slot lrn_is lrn_list lrn_listing lp_octets lrcFrom (through lrnIsOut lrnListOut lrcFromMore) (back lrcFromNone lrcFromLast)
				(same lrcNodesFromC lrnSlotC lrnAtC lrnIsC lrnListC lrnListingC lrnOctetsC))))
		(theorem F lrcFromOf ((M B Q class) (w p s e d set)) "lrn_list M B Q w p s e d -> lrcFrom B w p s" '(!! sxuInv z i u lrnMono (Lsyl (!! lrcFromStep u) (anim1 (anim2 (bi1i lrnAt))))))
		(theorem F lrcListFrom ((M B Q class) (p s e d set)) #"lrn_list M B Q (Tb1 u1) p s e d -> p = mz \/ lrcAbove B p s"
			(cases* `(!! opsUse k (La1i ,(num-set 3)) (mpbid (Lsyl lrcNodesFromC (iand anr (iand ,refl ,refl)))
					(Lsyl lrcFromOf (mpbird (Lsyl lrnListC (iand anr (iand ,refl (iand ,refl (iand ,refl ,refl))))) anl))))
				(cases* 'anr `(sylc absurd (La1i ,(ne 3 4)) anr) '(orld anr)) '(orrd anr)))
		(define (node x) (str "(pAdd B (pMul u20 " x "))"))
		(define never `(La1i (ordIrrefl ,(nat 0))))
		(define both (str #"((pNat B /\ (pNat A /\ pNat C)) /\ (P = " (node "A") #" /\ P = " (node "C") #")) /\ (pNat S /\ ~ paLT C S)"))
		(theorem F lrcAtNe ((B A C class)) (str #"(pNat B /\ (pNat A /\ pNat C)) /\ paLT A C -> ~ " (node "A") " = " (node "C")) (proof (by lia :cert (lt ((0 32))))))
		(theorem F lrcAtUp ((A S C class)) #"((pNat A /\ pNat S) /\ pNat C) /\ (paLT A S /\ ~ paLT C S) -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrcAtOne ((B A C P S class)) (str both " -> ~ paLT A S")
			(let ((n (λ (p) (down p))) (b (fst (fst 'anl))) (a (fst (snd (fst 'anl)))) (c (snd (snd (fst 'anl)))))
				`(Lmpd (La1i em) (eord
					(exp (sylc absurd
						(Lsyl lrcAtNe (iand (iand ,(n b) (iand ,(n a) ,(n c))) (Lsyl lrcAtUp (iand (iand (iand ,(n a) ,(n (fst 'anr))) ,(n c)) (iand anr ,(n (snd 'anr)))))))
						(mEqTrd (opsSym ,(n (fst (snd 'anl)))) ,(n (snd (snd 'anl))))))
					(exp anr)))))
		(theorem F lrcAtLow ((B A P class)) (str #"(pNat B /\ pNat A) /\ (P = " (node "A") #" /\ P = mz) -> ~ paLT mz B") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lrcAtSome ((B A P class)) (str #"(pNat B /\ pNat A) /\ (P = " (node "A") #" /\ P = mz) -> B = mz")
			`(Lmpd (La1i em) (eord (exp anr) (exp (sylc absurd (Lsyl lrcAtLow anl) (sylc ordNonzero ,(down (fst 'anl)) anr))))))
		(theorem F lrcOpenEnds ((M B Q class) (p s e d set)) #"lrn_list M B Q (Tb1 u1) p s e d -> (pNat s /\ pNat e) /\ ~ paLT e s"
			`(!! opsUse k (La1i ,(num-set 3)) (Lsyl lrn_listEnds (mpbird (Lsyl lrnListC (iand anr (iand ,refl (iand ,refl (iand ,refl ,refl))))) anl))))

		# -- The length of a list of octets
		(theorem F lrcOctsC ((A B N class)) "A = B -> (bytes_seq A N <-> bytes_seq B N)" (proof (by congr)))
		(theorem F lrcSeqAtC ((B N M class)) "N = M -> (bytes_seq B N <-> bytes_seq B M)" (proof (by congr)))
		(theorem F lrcLengthNone ((C N class)) #"C = bytes_empty /\ bytes_seq C N -> N = mz" `(sylc bytes_lengthUnique anr (mpbird (Lsyl lrcOctsC anl) (La1i bytes_emptySeq))))
		(theorem F lrcMsOne ((A C class)) #"(pNat A /\ pNat C) /\ ms A = ms C -> A = C" (proof (by lia :cert ((0 1)))))
		(theorem F lrcMsNot ((A class)) #"pNat A /\ ms A = mz -> paLT mz mz" (proof (by lia :cert ((0 1)))))
		(theorem F lrcLengthMore ((C N class) (b t set)) #"(C = seq_cons b t /\ bytes_seq C N) /\ (word_below word_mod8 b /\ x_seq t) -> N = ms (x_len t)"
			`(sylc bytes_lengthUnique ,(snd 'anl) (mpbird (Lsyl lrcOctsC ,(fst 'anl)) (Lsyl (bi2i seq_bytes) (sylc seq_consSeq (Lsyl (bi1i seq_bytes) ,(snd 'anr)) (Lsyl (bi2i seq_octetsAt) ,(fst 'anr)))))))

		(def F local lrcShortAt ((M B Q E K P S D C class)) wff #"((lrn_list M B Q (Tb1 u1) P S E D /\ lp_octets D C) /\ bytes_seq C K) -> ~ paLT E (pAdd S K)")
		(theorem F lrcShortAtC ((M B Q E K P S D C O R G T class)) #"P = O /\ (S = R /\ (D = G /\ C = T)) -> (lrcShortAt M B Q E K P S D C <-> lrcShortAt M B Q E K O R G T)" (proof (by congr)))
		(def F local lrcShort ((M B Q E K class) (dummy p s d c set)) wff "A. p A. s A. d A. c lrcShortAt M B Q E K p s d c")
		(theorem F lrcShortC ((M B Q E K L class)) "K = L -> (lrcShort M B Q E K <-> lrcShort M B Q E L)" (proof (by congr)))
		(theorem F lrcShortUse ((M B Q E K class) (p s d c set)) "lrcShort M B Q E K -> lrcShortAt M B Q E K p s d c" (use-all '(p1 s1 d1 c1) '(p s d c) 'lrcShortAtC))
		(theorem F lrcShortNoneLia ((E S class)) #"(pNat S /\ pNat E) /\ ~ paLT E S -> ~ paLT E (pAdd S mz)" (proof (by lia :cert ((0 1)))))
		(theorem F lrcShortMoreLia ((E S A O K class)) #"((pNat E /\ pNat S) /\ ((pNat A /\ pNat O) /\ pNat K)) /\ ((~ paLT A S /\ paLT A O) /\ ~ paLT E (pAdd O K)) -> ~ paLT E (pAdd S (ms K))" (proof (by lia :cert ((0 1) (2 1) (1 1)))))
		(theorem F lrcShortNone ((M B Q class) (e set)) "lrcShort M B Q e mz"
			`(!! ax_gen p (!! ax_gen s (!! ax_gen d (!! ax_gen c (Lsyl lrcShortNoneLia (Lsyl lrcOpenEnds ,(fst 'anl))))))))
		(theorem F lrcShortStep ((M B Y T class) (e k p s d c set)) #"((pNat B /\ ~ B = mz) /\ (pNat k /\ lrcShort M B (lrn_leafs Y T) e k)) -> lrcShortAt M B (lrn_leafs Y T) e (ms k) p s d c"
			(let* ((list-of (fst (fst 'anr))) (nat-b (fst (fst 'anl))) (not-b (snd (fst 'anl))) (nat-k (fst (snd 'anl))) (short (snd (snd 'anl))) (seq-c (snd 'anr)) (in (λ (p) (downs 2 p)))
					# behind the first octet
					(is-at (fst (fst 'anr))) (nat-a (fst (snd is-at))) (of (snd 'anr)) (rest (snd of)) (seq-t `(Lsyl lz_listedSeq ,(snd rest))) (ends `(Lsyl lrcOpenEnds ,(in list-of)))
					(length `(Lsyl lrcMsOne (iand (iand ,(in nat-k) (Lsyl bytes_nat ,seq-t)) (Lsyl lrcLengthMore (iand (iand ,(snd (fst of)) ,(in seq-c)) (iand ,(fst (fst of)) ,seq-t))))))
					(low (cases* `(Lsyl lrcListFrom ,(in list-of))
						`(sylc absurd ,(downs 3 not-b) (Lsyl lrcAtSome (iand (iand ,(downs 3 nat-b) ,(down nat-a)) (iand ,(down (fst is-at)) anr))))
						(open 'anr (list '(a2) `(Lsyl lrcAtOne (iand (iand (iand ,(downs 4 nat-b) (iand ,(downs 2 nat-a) ,(fst (snd 'anr)))) (iand ,(downs 2 (fst is-at)) ,(fst 'anr)))
							(iand ,(downs 2 (fst (fst ends))) ,(snd (snd 'anr))))))))))
				`(exp ,(cases* `(Lsyl lrc_octetsNext ,(fst 'anr))
					`(sylc absurd ,never (Lsyl lrcMsNot (iand ,(down nat-k) (Lsyl lrcLengthNone (iand ,(snd 'anr) ,(down seq-c))))))
					(open 'anr (list '(a r b o g t)
						`(Lsyl lrcShortMoreLia (iand
							(iand (iand ,(snd (fst ends)) ,(fst (fst ends))) (iand (iand ,nat-a (Lsyl anl (Lsyl anl (Lsyl lrcOpenEnds ,(fst rest))))) ,(in nat-k)))
							(iand (iand ,low ,(snd (snd is-at)))
								(Lmpd (iand ,rest (mpbird (Lsyl lrcSeqAtC ,length) ,seq-t)) (Lsyl lrcShortUse ,(in short))))))))))))
		(theorem F lrcShortAll ((M B Y T K class) (e set)) #"(pNat B /\ ~ B = mz) -> pNat K -> lrcShort M B (lrn_leafs Y T) e K"
			`(!! interpIndD x y lrcShortC lrcShortC lrcShortC lrcShortC (La1i lrcShortNone)
				(exp (!! iald p (!! iald s (!! iald d (!! iald c (Lsyl lrcShortStep (iand ,(fst 'anl) (iand ,(snd 'anl) anr))))))))))
		(theorem F lrc_nodesEnough ((M B Y T K class) (p s e d c set))
			#"(pNat B /\ ~ B = mz) /\ ((lrn_list M B (lrn_leafs Y T) (Tb1 u1) p s e d /\ lp_octets d c) /\ bytes_seq c K) -> ~ paLT e (pAdd s K)"
			`(Lmpd anr (Lsyl lrcShortUse (sylc lrcShortAll anl (Lsyl bytes_nat ,(snd 'anr))))))

		# -- T is what the F octets Z have from the index I on
		(def F lrc_left ((F I T class) (dummy n set)) wff #"E. n (bytes_seq T n /\ pAdd I n = F)")
		(def F lrc_tail ((Z F I T class) (dummy j c k set)) wff #"(pNat I /\ lrc_left F I T) /\ A. j A. c A. k ((bytes_at T j c /\ k = pAdd I j) -> bytes_at Z k c)")
		(theorem F lrcLeftOf ((F I T N class) (bound m set)) #"bytes_seq T N /\ pAdd I N = F -> lrc_left F I T"
			`(!! opsUseNat m (Lsyl bytes_nat anl) (Lsyl (!! iex m) (iand (mpbird (Lsyl lrcSeqAtC ,(snd 'anr)) ,(down 'anl)) (mEqTrd (Lsyl Taddeq2 ,(snd 'anr)) ,(down 'anr))))))
		(theorem F lrcTailUse ((Z F I T class) (bound j c k set)) #"lrc_tail Z F I T -> (bytes_at T j c /\ k = pAdd I j) -> bytes_at Z k c" '(Lsyl (!! eal k) (Lsyl (!! eal c) (Lsyl (!! eal j) anr))))
		(theorem F lrcTailZero ((I N F class)) #"(pNat I /\ N = mz) /\ pAdd I N = F -> I = F" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lrcTailLess ((I N F class)) #"(pNat I /\ pNat N) /\ pAdd I (ms N) = F -> pNat (pAdd u1 I) /\ (pAdd (pAdd u1 I) N = F /\ paLT I F)" (proof (by lia :cert (#false (((0 1)) ((0 1)))))))
		(theorem F lrcTailHas ((Z F I T class)) #"lrc_tail Z F I T -> pNat I /\ lrc_left F I T" (named 'anl))
		(theorem F lrcTailNone ((Z F I T class)) #"lrc_tail Z F I T /\ T = bytes_empty -> I = F"
			(open '(Lsyl anr (Lsyl lrcTailHas anl)) (list '(n1) `(Lsyl lrcTailZero (iand (iand (Lsyl anl (Lsyl lrcTailHas ,(down 'anl))) (Lsyl lrcLengthNone (iand ,(down 'anr) ,(fst 'anr)))) ,(snd 'anr))))))
		(theorem F lrcTailNat ((Z F I T class)) "lrc_tail Z F I T -> pNat I" '(Lsyl anl lrcTailHas))
		(define more #"(lrc_tail Z F i T /\ T = seq_cons b t) /\ (word_below word_mod8 b /\ x_seq t)")
		(theorem F lrcConsAtC ((S T class) (j b set)) "S = T -> (bytes_at S j b <-> bytes_at T j b)" (proof (by congr)))
		(theorem F lrcTailFirst ((I J K class)) #"pNat I /\ (J = mz /\ K = I) -> K = pAdd I J" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lrcTailShift ((I J K L class)) #"(pNat I /\ pNat J) /\ (L = ms J /\ K = pAdd (pAdd u1 I) J) -> K = pAdd I L" (proof (by lia :cert ((0 -1) (1 1)))))
		(define seq-t `(Lsyl (bi1i seq_bytes) ,(snd 'anr)))
		(theorem F lrcTailHead ((Z F T class) (i b t set) (bound j c k set)) (str more " -> bytes_at Z i b")
			`(!! opsUse j (La1i ,(num-set 0)) (!! opsUse c (La1i xSetS) (!! opsUse k (La1i xSetS) ,(let ((zero (at 3 1)) (c-is (at 3 2)) (k-is 'anr) (g (λ (p) (downs 3 p))))
				`(mpbid (Lsyl lrcByteC (iand ,k-is ,c-is)) (Lmpd
					(iand (mpbird (Lsyl lrcConsAtC ,(g (snd 'anl))) (mpbird (sylc seq_consHead ,(g seq-t) ,zero) ,c-is)) (Lsyl lrcTailFirst (iand ,(g `(Lsyl lrcTailNat ,(fst 'anl))) (iand ,zero ,k-is))))
					(Lsyl (!! lrcTailUse j c k) ,(g (fst 'anl))))))))))
		(theorem F lrcTailSize ((Z F T class) (i b t set)) (str more #" -> pNat (pAdd u1 i) /\ (pAdd (pAdd u1 i) (x_len t) = F /\ paLT i F)")
			(open `(Lsyl anr (Lsyl lrcTailHas ,(fst 'anl))) (list '(n1) (let ((g (λ (p) (down p))))
				`(Lsyl lrcTailLess (iand (iand ,(g `(Lsyl lrcTailNat ,(fst 'anl))) (Lsyl bytes_nat ,(g (snd 'anr))))
					(mEqTrd (opsSym (Lsyl Taddeq2 (Lsyl lrcLengthMore (iand (iand ,(g (snd 'anl)) ,(fst 'anr)) ,(g 'anr))))) ,(snd 'anr))))))))
		(theorem F lrcTailRest ((Z F T class) (i b t set) (bound j c k l m set)) (str more " -> lrc_tail Z F (pAdd u1 i) t")
			`(iand
				(iand ,(fst 'lrcTailSize) (Lsyl (!! lrcLeftOf m) (iand ,(snd 'anr) ,(fst (snd 'lrcTailSize)))))
				(!! iald j (!! iald c (!! iald k (exp (!! opsUse l (La1i smMsSet) ,(let* ((g (λ (p) (downs 2 p))) (here (down (fst 'anr))) (fin `(Lsyl anl (Lsyl anl (sylc bytes_bound ,(g (snd 'anr)) ,here)))))
					`(Lmpd
						(iand (mpbird (Lsyl lrcConsAtC ,(g (snd 'anl))) (mpbird (Lmpd anr (sylc seq_consTail ,(g seq-t) ,fin)) ,here))
							(Lsyl lrcTailShift (iand (iand ,(g `(Lsyl lrcTailNat ,(fst 'anl))) (Lsyl indNatCv ,fin)) (iand anr ,(down (snd 'anr))))))
						(Lsyl (!! lrcTailUse l c k) ,(g (fst 'anl))))))))))))

		# -- The nodes from P on have the octets from the index I on
		(def F lrc_rest ((M B Q E Z F I P class) (dummy o g t set)) wff #"E. o E. g E. t ((lrn_list M B Q (Tb1 u1) P o E g /\ lp_octets g t) /\ lrc_tail Z F I t)")
		(define rest "lrc_rest M B (lrn_leafs Y T) e Z F ")
		(theorem F lrcLessSelf ((I F class)) #"pNat I /\ (I = F /\ paLT I F) -> paLT mz mz" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lrcLessThrough ((A O E class)) #"((pNat A /\ pNat O) /\ pNat E) /\ (paLT A O /\ ~ paLT E O) -> paLT A E" (proof (by lia :cert ((0 1) (1 1)))))
		# what `more` says, where the tail is D facts back and the parts of `lrc_nextOctet` are the last one
		(define (tail-at d) `(iand (iand ,(downs d (snd 'anr)) ,(snd (fst (snd 'anr)))) (iand ,(fst (fst (snd 'anr))) (Lsyl lz_listedSeq ,(snd (snd (snd 'anr)))))))
		(define none-left `(Lsyl lrcTailNone (iand ,(down (snd 'anr)) ,(snd 'anr))))
		(def F lrc_restMore ((M B Q E Z F I P class) (dummy a r b x set)) wff (flat #"E. a E. r E. b E. x (((P = lrn_at B a /\ (pNat a /\ paLT a E)) /\ (lrn_slot M B a u2 r /\ lrc_octetAt M B a b)) /\
			((I = x /\ bytes_at Z x b) /\ lrc_rest M B Q E Z F (pAdd u1 I) r))"))
		(theorem F lrc_restNext ((M B Y T Z F class) (e i p set) (bound j c k l m set)) (str rest #"i p /\ paLT i F -> lrc_restMore M B (lrn_leafs Y T) e Z F i p")
			(open 'anl (list '(o1 g1 t1) (cases* `(Lsyl lrc_octetsNext ,(fst 'anr))
				`(sylc absurd ,never (Lsyl lrcLessSelf (iand ,(down `(Lsyl lrcTailNat ,(snd 'anr))) (iand ,none-left ,(downs 2 'anr)))))
				(open 'anr (list '(a r b o g t)
					(let* ((is-at (fst (fst 'anr))) (nodes (snd (snd 'anr))) (ends `(Lsyl lrcOpenEnds ,(fst nodes))) (with-tail (tail-at 2)))
						(ex '(a r b) `(!! xPut x xSetS (iand
							,(down `(iand (iand ,(fst is-at) (iand ,(fst (snd is-at)) (Lsyl lrcLessThrough (iand (iand (iand ,(fst (snd is-at)) ,(fst (fst ends))) ,(snd (fst ends))) (iand ,(snd (snd is-at)) ,(snd ends))))))
								,(snd (fst 'anr))))
							(iand (iand (opsSym anr) (mpbird (Lsyl lrcByteC (iand anr ,refl)) ,(down `(Lsyl (!! lrcTailHead j c k) ,with-tail)))) ,(down (ex '(o g t) `(iand ,nodes (Lsyl (!! lrcTailRest j c k l m) ,with-tail)))))))))))))))
		(theorem F lrc_restEnd ((M B Y T Z F class) (e i p set)) (str rest #"i p /\ ~ paLT i F -> p = mz")
			(open 'anl (list '(o1 g1 t1) (cases* `(Lsyl lrc_octetsNext ,(fst 'anr)) (fst 'anr)
				(open 'anr (list '(a r b o g t) `(sylc absurd ,(downs 3 'anr) ,(snd (snd `(Lsyl lrcTailSize ,(tail-at 2)))))))))))
		(theorem F lrcAddNone0 ((J K class)) #"pNat J /\ K = pAdd mz J -> K = J" (proof (by lia :cert ((0 1)))))
		(theorem F lrcNoneAdd0 ((N class)) "pNat N -> pAdd mz N = N" (proof (by lia)))
		(theorem F lrcTailAll ((F class) (c set) (bound j x k m set)) "bytes_seq c F -> lrc_tail c F mz c"
			`(iand
				(iand (La1i ,(nat 0)) (Lsyl (!! lrcLeftOf m) (iand Lid (Lsyl lrcNoneAdd0 bytes_nat))))
				(!! iald j (!! iald x (!! iald k (exp (mpbird (Lsyl lrcByteC (iand (Lsyl lrcAddNone0 (iand (Lsyl indNatCv (Lsyl anl (Lsyl anl (sylc bytes_bound anl ,(fst 'anr))))) ,(snd 'anr))) ,refl)) ,(fst 'anr))))))))
		(theorem F lrcTailC ((Z F I S T class)) "S = T -> (lrc_tail Z F I S <-> lrc_tail Z F I T)" (proof (by congr)))
		(theorem F lrc_restStart ((M B Q F class) (p e c set) (bound s d t j x k m set)) #"(lrn_list M B Q (Tb1 u1) p s e d /\ lp_octets d c) /\ bytes_seq c F -> lrc_rest M B Q e c F mz p"
			(ex '(s d) `(!! xPut t xSetS (iand
				(iand ,(down (fst 'anl)) (mpbird (Lsyl lrcListedC (iand ,refl anr)) ,(down (snd 'anl))))
				(mpbird (Lsyl lrcTailC anr) ,(down '(Lsyl (!! lrcTailAll j x k m) anr)))))))
))
