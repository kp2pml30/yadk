# What is open, from an octet to the next one: a node comes, lists are complete, a list is opened. The run of the machine is that of the text
(define-library (frontend lisp reader proof turns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof rest) F) frontend/lisp/reader/proof/rest:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/turns"))
		(import-unit F frontend/lisp/reader/proof/rest:F)
		(define nil-set (tset '(0 . 0)))
		(define (tagged n x) `(xSetP ,(num-set n) ,x))
		(define (pair p q) `(sylc xPairEq ,p ,q))
		(define slot-is (λ (p) `(Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,p)))))))

		# -- Before the octet at P: nothing is being read, a datum is to come into its list, or the token is that of the row R
		(def F lrn_waits ((T P M B Q O L E class) (dummy j set)) wff #"E. j (lrn_top M B Q O L E j /\ lrn_sofar T P lr_none j)")
		(def F lrn_comes ((T P M B Q O X E class) (dummy d j set)) wff
			#"E. d E. j ((lrn_given M B Q O X E d j /\ (lrn_slot M B O mz (Tb1 u2) -> lrn_octet d)) /\ lrn_sofar T P (lr_give d) j)")
		(def F lrn_ready ((T P M B Y R G N S W O L E class) (dummy x k set)) wff
			#"E. x E. k (lrn_state M B Y T P R G N S W O L E x k /\ lrn_sofar T P x k)")
		(theorem F lrnWaitsC ((T P M B Q O L E K J class)) #"K = J -> (lrn_top M B Q O L E K /\ lrn_sofar T P lr_none K <-> lrn_top M B Q O L E J /\ lrn_sofar T P lr_none J)" (proof (by congr)))
		(theorem F lrnWaitsPut ((T P M B Q O L E K class) (hk #"xSet K")) #"lrn_top M B Q O L E K /\ lrn_sofar T P lr_none K -> lrn_waits T P M B Q O L E"
			`(!! xPut j1 hk (mpbird (Lsyl lrnWaitsC anr) anl)))
		(theorem F lrnComesC ((T P M B Q O X E D K C J class)) (flat #"D = C /\ K = J ->
			((lrn_given M B Q O X E D K /\ (lrn_slot M B O mz (Tb1 u2) -> lrn_octet D)) /\ lrn_sofar T P (lr_give D) K <->
				(lrn_given M B Q O X E C J /\ (lrn_slot M B O mz (Tb1 u2) -> lrn_octet C)) /\ lrn_sofar T P (lr_give C) J)") (proof (by congr)))
		(theorem F lrnComesPut ((T P M B Q O X E D class) (j set) (hd #"xSet D"))
			#"(lrn_given M B Q O X E D j /\ (lrn_slot M B O mz (Tb1 u2) -> lrn_octet D)) /\ lrn_sofar T P (lr_give D) j -> lrn_comes T P M B Q O X E"
			`(!! xPut d1 hd (!! xPut j1 xSetS (mpbird (Lsyl lrnComesC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lrnReadyC ((T P M B Y R G N S W O L E X K Z J class)) (flat #"X = Z /\ K = J ->
			(lrn_state M B Y T P R G N S W O L E X K /\ lrn_sofar T P X K <-> lrn_state M B Y T P R G N S W O L E Z J /\ lrn_sofar T P Z J)") (proof (by congr)))
		(theorem F lrnReadyPut ((T P M B Y R G N S W O L E X K class) (hx #"xSet X") (hk #"xSet K"))
			#"lrn_state M B Y T P R G N S W O L E X K /\ lrn_sofar T P X K -> lrn_ready T P M B Y R G N S W O L E"
			`(!! xPut x1 hx (!! xPut k1 hk (mpbird (Lsyl lrnReadyC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lrnSofarTokenC ((T P X Z K class)) #"X = Z -> (lrn_sofar T P X K <-> lrn_sofar T P Z K)" (proof (by congr)))
		(theorem F lrnReadyOf ((T P M B Y R G N S W O L E class) (x k set))
			(flat #"lrn_state M B Y T P R G N S W O L E x k -> (lrn_token T P R G N S W x /\ lrn_owns Y) /\ (~ R = Tb1 u1 -> lrn_top M B (lrn_leafs Y T) O L E k)")
			'lrnStateOf)

		# the row 0
		(theorem F pub lrn_waitsReady ((T P M B Y G N S W O L E class))
			#"lrn_waits T P M B (lrn_leafs Y T) O L E /\ lrn_owns Y -> lrn_ready T P M B Y mz G N S W O L E"
			(open 'anl (list '(j)
				`(Lsyl (lrnReadyPut ,(num-set 0) xSetS) (iand
					(Lsyl lrnStatePut (iand (iand (iand (Lsyl lrnTokenPut0 ,refl) ,(snd (up 1))) (La1i ,(ne 0 3))) ,(fst 'anr))) ,(snd 'anr))))))
		(theorem F pub lrn_readyWaits ((T P M B Y G N S W O L E class))
			#"lrn_ready T P M B Y mz G N S W O L E -> lrn_waits T P M B (lrn_leafs Y T) O L E /\ lrn_owns Y"
			(open 'Lid (list '(x k)
				(let ((state `(Lsyl lrnStateOf ,(fst 'anr))))
					`(iand (Lsyl (lrnWaitsPut xSetS) (iand (mpd (La1i ,(ne 0 3)) ,(snd state))
							(mpbid (Lsyl lrnSofarTokenC (Lsyl lrnTokenOf0 ,(fst (fst state)))) ,(snd 'anr))))
						,(snd (fst state)))))))

		# -- The octet at P
		(define octet #"(pNat P /\ pr P c e. T)")
		(define (reads sofar here) `(iand (iand ,(fst here) ,sofar) ,(snd here)))
		(theorem F lrnReadsHeld ((T P X K Z J class) (c set)) (str "(lrn_sofar T P X K /\\ " octet #") /\ lrn_goHeld c X K Z J -> lrn_sofar T P Z J")
			`(Lsyl lrn_sofarHeld (iand ,(reads (fst 'anl) (snd 'anl)) anr)))
		(theorem F lrnReadsPath ((T P X K Z J class) (c set)) (str "(lrn_sofar T P X K /\\ " octet #") /\ lrn_goPath c X K Z J -> lrn_sofar T (ms P) Z J")
			`(Lsyl lrn_sofarPath (iand ,(reads (fst 'anl) (snd 'anl)) anr)))
		(theorem F lrnGoPathToC ((C M K N X J class)) #"N = X -> (lrn_goPath C M K N J <-> lrn_goPath C M K X J)" (proof (by congr)))
		(theorem F lrnLeafyKC ((Z T K J V G D class)) #"K = J -> (lrn_leafy Z T K V G D <-> lrn_leafy Z T J V G D)" (proof (by congr)))
		(theorem F lrnGoesNone ((T P G N S W C X K J class)) #"lrnGoes T P mz G N S W C X K J -> lrn_goPath C X K lr_none J"
			(open 'Lid (list '(z) `(mpbid (Lsyl lrnGoPathToC (Lsyl lrnTokenOf0 ,(fst 'anr))) ,(snd 'anr)))))

		# -- What is open stays when the nodes do
		(define kept #"lrn_kept M N B mz e e /\ lrn_less Q R")
		(theorem F pub lrn_waitsStays ((T P M N B Q R class) (o l e set)) (str "lrn_waits T P M B Q o l e /\\ (" kept ") -> lrn_waits T P N B R o l e")
			(open 'anl (list '(j) `(Lsyl (lrnWaitsPut xSetS) (iand (Lsyl lrn_topStays (iand (iand ,(fst 'anr) ,(fst (snd (up 1)))) ,(snd (snd (up 1))))) ,(snd 'anr))))))

		# -- The octet behind the dot ends it
		(theorem F lrnPointsOf ((T P M B Y G N S W O L E class) (x k set) (bound a j set))
			#"lrn_state M B Y T P (Tb1 u1) G N S W O L E x k -> x = lr_dot /\ E. a E. j lrn_pointed M B (lrn_leafs Y T) O L E k a j"
			`(iand (Lsyl lrnTokenOf3 ,(fst (fst 'lrnStateOf))) (mpd ,refl (Lsyl anr anr))))
		(theorem F pub lrn_dotWaits ((T P M B Y G N S W O L E class) (c r set))
			(str "(lrn_ready T P M B Y (Tb1 u1) G N S W O L E /\\ " octet #") /\ ((pNat c /\ pNat r) /\ (lrn_class c r /\ paLT r u4)) -> lrn_waits T P M B (lrn_leafs Y T) O L E")
			(open '(Lsyl anl anl) (list '(x k)
				(let ((points `(Lsyl (!! lrnPointsOf a j) ,(fst 'anr))))
					(open (snd points) (list '(a j)
						(let ((end `(Lsyl lrnAt3End (iand ,(snd (up 2)) anr))))
							`(Lsyl (lrnWaitsPut (xSetP ,(tagged 1 'xSetS) xSetS)) (iand ,(fst end)
								(Lsyl lrnReadsHeld (iand (iand (mpbid (Lsyl lrnSofarTokenC ,(down (fst points))) ,(snd (at 2 1))) ,(snd (fst (up 2)))) ,(snd end))))))))))))

		# -- A leaf is the new last node E of the list O: its kind K, its value V and its place G
		(def F lrn_adds ((M N B O L E K V G class)) wff
			#"lrn_linked M N B O L E /\ ((lrn_slot N B E mz K /\ lrn_slot N B E u1 V) /\ (lrn_slot N B E u2 mz /\ lrn_slot N B E (Tb1 u1) G))")
		# what may come into the list O
		(def F lrn_fits ((M B O K V class)) wff #"~ lrn_slot M B O mz u4 /\ (lrn_slot M B O mz (Tb1 u2) -> K = u1 /\ paLT V u200)")
		(theorem F lrnKindBack ((M N B Q class) (o l e k set)) #"(lrn_top M B Q o l e k /\ lrn_linked M N B o l e) /\ lrn_slot N B o mz (Tb1 u2) -> lrn_slot M B o mz (Tb1 u2)"
			(open '(Lsyl anl anl) (list '(c v a f j)
				(let ((slot (fst (fst (fst (fst 'anr))))) (kinds `(Lsyl lrnLinkedKind ,(snd (fst (up 1))))))
					(cases* '(La1i em)
						`(sylc absurd (La1i ,(ne 4 5)) (Lsyl lrnSlotOne (iand (mpd anr ,(down (snd kinds))) ,(snd (up 2)))))
						`(mpbid ,(slot-is `(Lsyl lrnSlotOne (iand (Lsyl lrnStays (iand (mpd anr ,(down (fst kinds))) ,(down slot))) ,(snd (up 2))))) ,(down slot)))))))
		(theorem F lrnEndsTopNat ((M B Q class) (o l e k set)) #"lrn_top M B Q o l e k -> pNat e"
			(open 'Lid (list '(c v a f j) `(Lsyl (Lsyl (Lsyl anr anl) lrnPartEnds) ,(snd (fst (fst 'anr)))))))
		(define base #"(pNat B /\ ~ B = mz)")
		(theorem F lrnNextNode ((e f set)) #"pNat e /\ f = ms e -> (pNat e /\ pNat f) /\ paLT e f"
			`(iand (iand anl (mpbird (Lsyl lrnNatC anr) (Lsyl pSuccNat anl))) (mpbird (Lsyl lrnLtRightC anr) (Lsyl ordLtSuccSelf anl))))
		(theorem F lrnLeafKC ((K J class) (v q d set) (R class)) #"K = J -> (pr K (pr v (pr q d)) e. R <-> pr J (pr v (pr q d)) e. R)" (proof (by congr)))
		(theorem F lrnLeafIs ((N B Z T K class) (e f d v q set) (hk #"xSet K"))
			(flat #"((pNat e /\ f = ms e) /\ lrn_leafy Z T K v q d) /\ ((lrn_slot N B e mz K /\ lrn_slot N B e u1 v) /\ lrn_slot N B e (Tb1 u1) q) -> lrn_is N B (lrn_leafs Z T) e f d")
			`(!! opsUse k1 (La1i hk) (Lsyl lrn_leaf (iand
				(iand (Lsyl lrn_leafsIn (mpbird (Lsyl lrnLeafyKC anr) ,(snd (fst (up 1))))) (Lsyl lrnNextNode ,(fst (fst (up 1)))))
				(iand (mpbird ,(slot-is 'anr) ,(fst (fst (snd (up 1))))) (iand ,(snd (fst (snd (up 1)))) ,(snd (snd (up 1)))))))))
		(theorem F lrnLeafSmall ((Z T K class) (v q d set)) #"lrn_leafy Z T K v q d /\ (K = u1 /\ paLT v u200) -> lrn_octet d"
			(let ((not (λ (n k) `(sylc absurd (La1i ,(ne n 1)) ,(tr (sym (fst 'anr)) (fst k))))))
				(cases* 'anl (not 0 (snd 'anl))
					(cases* 'anr `(Lsyl lrnSmallLeaf (iand ,(snd 'anr) ,(downs 2 (snd (snd 'Lid))))) (not 2 (down (snd 'anl)))))))
		(define adding #"(((pNat B /\ ~ B = mz) /\ lrn_less Y Z) /\ f = ms e)")
		(theorem F lrnLeafGiven ((M N B Y Z T K class) (o l e f k d v q set) (hk #"xSet K"))
			(str "(" adding #" /\ (lrn_top M B (lrn_leafs Y T) o l e k /\ lrn_leafy Z T K v q d)) /\ (lrn_adds M N B o l e K v q /\ lrn_fits M B o K v) -> "
				#"lrn_given N B (lrn_leafs Z T) o e f d k /\ (lrn_slot N B o mz (Tb1 u2) -> lrn_octet d)")
			(let* ((top (fst (snd 'anl))) (leaf (snd (snd 'anl))) (adds (fst 'anr)) (linked (fst adds)) (slots (snd adds)) (fits (snd 'anr)) (nat-e `(Lsyl lrnEndsTopNat ,top)) (start (fst 'anl)))
				`(iand
					(iand (Lsyl lrn_joins (iand (iand (iand ,(fst (fst start)) (Lsyl lrn_leafsGrow ,(snd (fst start)))) ,top) (iand ,linked ,(fst fits))))
						(iand (Lsyl (lrnLeafIs hk) (iand (iand (iand ,nat-e ,(snd start)) ,leaf) (iand ,(fst slots) ,(snd (snd slots))))) ,(fst (snd slots))))
					(exp (Lsyl lrnLeafSmall (iand ,(down leaf) (mpd (Lsyl lrnKindBack (iand (iand ,(down top) ,(down linked)) anr)) ,(down (snd fits)))))))))
		# the machine goes to the datum of the leaf, at the octet or behind it
		(def F lrn_leafed ((Z T P K V G J class) (dummy d set)) wff #"E. d (lrn_leafy Z T K V G d /\ lrn_sofar T P (lr_give d) J)")
		(theorem F lrnLeafedC ((Z T P K V G J D C class)) #"D = C -> (lrn_leafy Z T K V G D /\ lrn_sofar T P (lr_give D) J <-> lrn_leafy Z T K V G C /\ lrn_sofar T P (lr_give C) J)" (proof (by congr)))
		(theorem F lrnLeafedPut ((Z T P K V G J class) (d set)) #"lrn_leafy Z T K V G d /\ lrn_sofar T P (lr_give d) J -> lrn_leafed Z T P K V G J"
			`(!! xPut d1 xSetS (mpbird (Lsyl lrnLeafedC anr) anl)))
		(theorem F lrnStopLeafed ((Z T P X K V G J class) (c set)) (str "(lrn_sofar T P X J /\\ " octet #") /\ lrnStop Z T c X J K V G -> lrn_leafed Z T P K V G J")
			(open 'anr (list '(d) `(Lsyl lrnLeafedPut (iand ,(fst 'anr) (Lsyl lrnReadsHeld (iand ,(fst (up 1)) ,(snd 'anr))))))))
		(theorem F lrnQuoteLeafed ((Z T P X V G J D class) (c d set)) (str "(lrn_sofar T P X J /\\ " octet #") /\ lrnQuoteStop Z T c X V G J d -> lrn_leafed Z T (ms P) u2 V G J")
			`(Lsyl lrnLeafedPut (iand ,(fst 'anr) (Lsyl lrnReadsPath (iand anl ,(snd 'anr))))))
		(theorem F pub lrn_leafComes ((P M N B Y Z T K class) (o l e f k v q set) (hk #"xSet K"))
			(str "(" adding #" /\ (lrn_top M B (lrn_leafs Y T) o l e k /\ lrn_leafed Z T P K v q k)) /\ (lrn_adds M N B o l e K v q /\ lrn_fits M B o K v) -> "
				"lrn_comes T P N B (lrn_leafs Z T) o e f")
			(open (snd (snd 'anl)) (list '(d)
				`(Lsyl (lrnComesPut xSetS) (iand
					(Lsyl (lrnLeafGiven hk) (iand (iand ,(fst (fst (up 1))) (iand ,(fst (snd (fst (up 1)))) ,(fst 'anr))) ,(snd (up 1))))
					,(snd 'anr))))))

		# -- A datum that came into a list that is no ' stays there
		(theorem F pub lrn_comesWaits ((T P M B Q class) (o x e set)) #"lrn_comes T P M B Q o x e /\ ~ lrn_slot M B o mz u8 -> lrn_waits T P M B Q o (lrn_at B x) e"
			(open 'anl (list '(d j)
				(let ((given (fst (fst 'anr))))
					(open (fst given) (list '(f i) (open (fst (fst 'anr)) (list '(c v a)
						(let ((slot (fst (fst 'anr))))
							(open `(Lsyl lrnTakesGiven (iand ,(downs 2 given) (iand
									(iand ,slot (mtand ,(snd (up 3)) (mpbid ,(slot-is 'anr) ,(down slot))))
									(exp (mpd (mpbid ,(slot-is 'anr) ,(down slot)) ,(downs 3 (snd (fst 'anr))))))))
								(list '(h) `(Lsyl (lrnWaitsPut xSetS) (iand ,(fst 'anr) (Lsyl lrn_sofarGo (iand ,(downs 3 (snd 'anr)) ,(snd 'anr))))))))))))))))

		# -- A list is complete: its datum comes into the list around it
		(def F lrn_out ((M T P N B Q O E class) (dummy p set)) wff #"E. p (lrn_slot M B O u2 (lrn_at B p) /\ lrn_comes T P N B Q p O E)")
		(theorem F lrnOutC ((M T P N B Q O E R S class)) (flat #"R = S -> (lrn_slot M B O u2 (lrn_at B R) /\ lrn_comes T P N B Q R O E <->
			lrn_slot M B O u2 (lrn_at B S) /\ lrn_comes T P N B Q S O E)") (proof (by congr)))
		(theorem F lrnOutPut ((M N T P B Q class) (o e j set) (D class) (hd #"xSet D")) #"lrnGiven M N B Q o e D j /\ lrn_sofar T P (lr_give D) j -> lrn_out M T P N B Q o e"
			(open 'anl (list '(p)
				`(!! xPut p1 xSetS (mpbird (Lsyl lrnOutC anr) ,(down `(iand ,(fst 'anr) (Lsyl (lrnComesPut hd) (iand
					(iand ,(fst (snd 'anr)) (exp (sylc absurd ,(down (snd (snd 'anr))) anr))) ,(snd (up 1)))))))))))
		(theorem F pub lrn_comesMark ((T P M N B Q class) (o x e set))
			#"(lrn_comes T P M B Q o x e /\ lrn_slot M B o mz u8) /\ lrn_shuts M N B o e (Tb1 u1) -> lrn_out M T P N B Q o e"
			(open (fst 'anl) (list '(d k)
				(open `(Lsyl lrn_closesMark (iand (iand ,(fst (fst 'anr)) ,(snd (fst (up 1)))) ,(snd (up 1)))) (list '(j)
					`(Lsyl (lrnOutPut ,(tset `(2 (10 2 (8 . 113) 2 (8 . 117) 2 (8 . 111) 2 (8 . 116) 2 (8 . 101) 0 . 0) 2 d 0 . 0))) (iand ,(fst 'anr)
						(Lsyl lrn_sofarGo (iand ,(down (snd 'anr)) ,(snd 'anr))))))))))

		# a ) with the list O open, whose kind is that of a list, of octets, or of one that has its datum behind the dot
		(define closing (str octet #" /\ (pNat c /\ lrn_class c (Tb1 u1))"))
		(theorem F lrnPathOctetC ((C E M K N J class)) #"C = E -> (lrn_goPath C M K N J <-> lrn_goPath E M K N J)" (proof (by congr)))
		(theorem F lrnDoneOut ((T P M N B Q class) (o e k c set)) (str "(lrn_sofar T P lr_none k /\\ (" closing ")) /\\ lrnDone M N B Q o e k -> lrn_out M T (ms P) N B Q o e")
			(open 'anr (list '(d j)
				`(Lsyl (lrnOutPut xSetS) (iand ,(fst 'anr) (Lsyl lrnReadsPath (iand
					(iand ,(fst (fst (up 1))) ,(fst (snd (fst (up 1)))))
					(mpbird (Lsyl lrnPathOctetC (Lsyl lrnClassOf3 ,(down (snd (snd (snd 'anl)))))) ,(snd 'anr)))))))))
		(define (closes kind theorem)
			(open '(Lsyl anl anl) (list '(k)
				`(Lsyl lrnDoneOut (iand (iand ,(snd 'anr) ,(snd (fst (up 1)))) (Lsyl ,theorem (iand (iand ,(fst 'anr) ,(fst (snd (up 1)))) ,(snd (snd (up 1))))))))))
		(define (closed kind) (str "(lrn_waits T P M B Q o l e /\\ (" closing ")) /\\ (lrn_slot M B o mz " kind " /\\ lrn_shuts M N B o e " kind ") -> lrn_out M T (ms P) N B Q o e"))
		(theorem F pub lrn_waitsClose ((T P M N B Q class) (o l e c set)) (closed "(Tb1 u1)") (closes 3 'lrn_closesList))
		(theorem F pub lrn_waitsOctets ((T P M N B Q class) (o l e c set)) (closed "(Tb1 u2)") (closes 5 'lrn_closesOctets))
		# Z is the last node before the dot, and A the one behind it
		(def F lrn_ties ((T P M B Q O L E Z A class) (dummy k set)) wff #"E. k (lrn_dotted M B Q O L E k Z A /\ lrn_sofar T P lr_none k)")
		(theorem F lrnTiesC ((T P M B Q O L E K Z A J Y C class)) (flat #"K = J /\ (Z = Y /\ A = C) ->
			(lrn_dotted M B Q O L E K Z A /\ lrn_sofar T P lr_none K <-> lrn_dotted M B Q O L E J Y C /\ lrn_sofar T P lr_none J)") (proof (by congr)))
		(theorem F pub lrn_waitsTies ((bound z a set) (T P M B Q class) (o l e set)) #"lrn_waits T P M B Q o l e /\ lrn_slot M B o mz u4 -> E. z E. a lrn_ties T P M B Q o l e z a"
			(open 'anl (list '(k)
				(open `(Lsyl (!! lrn_topDotted x1 y1) (iand ,(fst 'anr) ,(snd (up 1)))) (list '(x1 y1)
					`(!! xPut z xSetS (!! xPut a xSetS (!! xPut k1 xSetS
						(mpbird (Lsyl lrnTiesC (iand anr (iand ,(at 3 1) ,(at 3 2)))) (iand ,(snd (up 3)),(downs 4 (snd 'anr))))))))))))
		(theorem F pub lrn_tiesLooks ((bound b set) (T P M B Q class) (o l e z a set)) #"lrn_ties T P M B Q o l e z a -> E. b lrn_looksFrom M B Q o z a b"
			(open 'Lid (list '(k) `(Lsyl (!! lrn_dotLoop b) ,(fst 'anr)))))
		(define tied (str "((lrn_ties T P M B Q o l e z a /\\ lrn_slot M B o mz u4) /\\ (" closing "))"))
		(theorem F pub lrn_tiesClose ((T P M N B Q class) (o l e z a c set)) (str tied #" /\ lrn_shuts M N B o e u4 -> lrn_out M T (ms P) N B Q o e")
			(open '(Lsyl anl (Lsyl anl anl)) (list '(k)
				`(Lsyl lrnDoneOut (iand (iand ,(snd 'anr) ,(snd (fst (up 1))))
					(Lsyl lrn_closesDot (iand (iand ,(fst 'anr) ,(snd (fst (fst (up 1))))) ,(snd (up 1)))))))))
		(theorem F pub lrn_tiesSplice ((T P M N B Y S class) (o l e z a w p c set))
			(str #"((lrn_ties T P M B (lrn_leafs Y S) o l e z a /\ lrn_slot M B o mz u4) /\ (" closing #")) /\ "
				#"(((lrn_slot M B a mz w /\ lrn_slot M B a u1 p) /\ lrn_listed w) /\ lrn_splices M N B o e w z p) -> lrn_out M T (ms P) N B (lrn_leafs Y S) o e")
			(open '(Lsyl anl (Lsyl anl anl)) (list '(k)
				`(Lsyl lrnDoneOut (iand (iand ,(snd 'anr) ,(snd (fst (up 1))))
					(Lsyl lrn_closesTail (iand
						(iand (iand ,(fst 'anr) ,(snd (fst (fst (up 1))))) (iand ,(fst (fst (snd (up 1)))) (iand ,(snd (fst (snd (up 1)))) (La1i lrn_leafsKinds))))
						,(snd (snd (up 1))))))))))

		# -- A list is opened: the new last node E of the list O, of the kind K
		(def F lrn_nests ((M N B O L E K class)) wff
			#"lrn_linked M N B O L E /\ (lrn_slot N B E u2 (lrn_at B O) /\ (lrn_slot N B E mz K /\ lrn_slot N B E u1 mz))")
		(def F lrn_holdsLists ((M B O class)) wff #"~ lrn_slot M B O mz u4 /\ ~ lrn_slot M B O mz (Tb1 u2)")
		(define placed (str "((" base #" /\ f = ms e) /\ lrn_holdsLists M B o)"))
		(define opening (str placed #" /\ (lrn_top M B Q o l e k /\ lrn_linked M N B o l e)"))
		(theorem F lrnOpensIn ((M N B Q class) (o l e f k set)) (str opening #" -> (lrn_joined N B Q o e k /\ ~ lrn_slot N B o mz (Tb1 u2)) /\ pNat e")
			(let* ((top (fst 'anr)) (linked (snd 'anr)) (kinds (snd 'anl)))
				`(iand (iand (Lsyl lrn_joins (iand (iand (iand ,(fst (fst 'anl)) (La1i lrnLessSelf)) ,top) (iand ,linked ,(fst kinds))))
						(mtand ,(snd kinds) (Lsyl lrnKindBack (iand ,(down 'anr) anr))))
					(Lsyl lrnEndsTopNat ,top))))
		(theorem F lrnTopFreeC ((M B Q O L E K F class)) #"E = F -> (lrn_top M B Q O L E K <-> lrn_top M B Q O L F K)" (proof (by congr)))
		(theorem F lrnNestsTop ((M N B Q K F class) (o l e f k set) (hk #"xSet K") (hf #"xSet F") (h #"lrn_opens K F lm_nil"))
			(str placed #" /\ (lrn_top M B Q o l e k /\ lrn_nests M N B o l e K) -> lrn_top N B Q e mz f (pr F k)")
			(let* ((nests (snd 'anr)) (in `(Lsyl lrnOpensIn (iand anl (iand ,(fst 'anr) ,(fst nests))))))
				`(mpbird (Lsyl lrnTopFreeC ,(snd (fst 'anl))) (Lsyl (lrnOpened hk hf h) (iand ,(fst in) (iand (iand ,(snd in) ,(fst (snd nests))) ,(snd (snd nests))))))))
		(define (nested class kind) (str "(lrn_waits T P M B Q o l e /\\ (" octet #" /\ (pNat c /\ lrn_class c " class ")))"))
		(define list-set `(xSetP ,(num-set 0) ,nil-set))
		(theorem F pub lrn_waitsOpen ((T P M N B Q class) (o l e f c set))
			(str (nested "u2" 3) #" /\ (" placed #" /\ lrn_nests M N B o l e (Tb1 u1)) -> lrn_waits T (ms P) N B Q e mz f")
			(open '(Lsyl anl anl) (list '(k)
				`(Lsyl (lrnWaitsPut (xSetP ,(tagged 0 list-set) xSetS)) (iand
					(Lsyl (lrnNestsTop ,(num-set 3) ,(tagged 0 list-set) lrnOpensList) (iand ,(fst (snd (up 1))) (iand ,(fst 'anr) ,(snd (snd (up 1))))))
					(Lsyl lrnReadsPath (iand (iand ,(snd 'anr) ,(fst (snd (fst (up 1)))))
						(Lsyl lrnGoesNone (Lsyl (! lrnAt0Open mz mz mz mz mz mz _ _) ,(snd (snd (fst (up 1)))))))))))))
		(define fields "G J S w")
		(theorem F pub lrn_readyOctets ((T P M N B Y G J S class) (o l e f w c set))
			(str "((lrn_ready T P M B Y u4 " fields " o l e /\\ pr w (Tb1 (Tb1 (Tb1 u2))) e. Y) /\\ (" octet #" /\ (pNat c /\ lrn_class c u2))) /\ (" placed
				#" /\ lrn_nests M N B o l e (Tb1 u2)) -> lrn_waits T (ms P) N B (lrn_leafs Y T) e mz f")
			(open '(Lsyl anl (Lsyl anl anl)) (list '(x k)
				(let ((state `(Lsyl lrnStateOf ,(fst 'anr))) (before (fst (up 1))) (open-set (tset '(0 56 0 . 0))))
					`(Lsyl (lrnWaitsPut (xSetP ,open-set xSetS)) (iand
						(Lsyl (lrnNestsTop ,(num-set 5) ,open-set (ax_mp lrn_eachNil lrnOpensOctets))
							(iand ,(fst (snd (up 1))) (iand (mpd (La1i ,(ne 4 3)) ,(snd state)) ,(snd (snd (up 1))))))
						(Lsyl lrnReadsPath (iand (iand ,(snd 'anr) ,(fst (snd before)))
							(Lsyl lrnGoesNone (Lsyl (! lrnAt4Octets _ _ _ _ _ _ mz mz mz mz mz _ _ _ _)
								(iand (iand (iand ,(fst (fst state)) ,(snd (fst before))) ,(snd (fst state))) ,(snd (snd before)))))))))))))

		# a ' is a list with the symbol `quote` in it, the node Z
		(def F lrn_quotes ((M N B O L E Z G class)) wff
			(flat #"lrn_linked M N B O L E /\ ((lrn_slot N B E u2 (lrn_at B O) /\ (lrn_slot N B E mz u8 /\ lrn_slot N B E u1 (lrn_at B Z))) /\
				(((lrn_slot N B Z mz mz /\ lrn_slot N B Z u1 (Tb0 (Tb0 (Tb1 u1)))) /\ lrn_slot N B Z (Tb1 u1) G) /\ lrn_slot N B Z u2 mz))"))
		(define quote-set (tset '(10 2 (8 . 113) 2 (8 . 117) 2 (8 . 111) 2 (8 . 116) 2 (8 . 101) 0 . 0)))
		(theorem F lrnSymbolC ((Y V W D C class)) #"V = W /\ D = C -> (lrn_symbol Y V D <-> lrn_symbol Y W C)" (proof (by congr)))
		(theorem F lrnQuoteIs ((N B Y T class) (f g q set))
			(flat #"((pNat f /\ g = ms f) /\ lrn_owns Y) /\ ((lrn_slot N B f mz mz /\ lrn_slot N B f u1 (Tb0 (Tb0 (Tb1 u1)))) /\ lrn_slot N B f (Tb1 u1) q) ->
				lrn_is N B (lrn_leafs Y T) f g lr_quote")
			(let ((slots (snd (up 2))))
				`(!! opsUse d1 (La1i ,quote-set) (!! opsUse v1 (La1i ,(num-set 12))
					(mpbid (Lsyl lrnIsC (iand ,refl (iand ,refl ,(at 2 1)))) (Lsyl (lrnLeafIs ,(num-set 0)) (iand
						(iand ,(fst (fst (up 2))) (orld (iand ,refl (mpbird (Lsyl lrnSymbolC (iand ,(at 2 2) ,(at 2 1))) (Lsyl lrn_quoteLeaf ,(snd (fst (up 2))))))))
						(iand (iand ,(fst (fst slots)) (mpbird ,(slot-is (at 2 2)) ,(snd (fst slots)))) ,(snd slots)))))))))
		(theorem F pub lrn_waitsQuote ((T P M N B Y class) (o l e f g q c set))
			(str "(lrn_waits T P M B (lrn_leafs Y T) o l e /\\ (" octet #" /\ (pNat c /\ lrn_class c u8))) /\ (((" placed
				#" /\ g = ms f) /\ lrn_owns Y) /\ lrn_quotes M N B o l e f q) -> lrn_waits T (ms P) N B (lrn_leafs Y T) e (lrn_at B f) g")
			(open '(Lsyl anl anl) (list '(k)
				(let* ((before (snd (fst (up 1)))) (nodes (snd (up 1))) (start (fst (fst (fst nodes)))) (quotes (snd nodes)) (mark (fst (snd quotes))) (leaf (snd (snd quotes)))
						(in `(Lsyl lrnOpensIn (iand ,start (iand ,(fst 'anr) ,(fst quotes))))) (f-is (snd (fst start)))
						(nat-f (snd (fst `(Lsyl lrnNextNode (iand ,(snd in) ,f-is))))))
					`(Lsyl (lrnWaitsPut (xSetP (xSetP ,(num-set 3) ,quote-set) xSetS)) (iand
						(Lsyl lrn_opensMark (iand
							(iand ,(fst in) (iand (iand ,(snd in) ,(fst mark)) ,(snd mark)))
							(iand
								(iand (Lsyl lrnQuoteIs (iand (iand (iand ,nat-f ,(snd (fst (fst nodes)))) ,(snd (fst nodes))) ,(fst leaf))) ,(snd leaf))
								(mpbid (noteqd (Lsyl lrnLtRightC ,f-is)) (Lsyl ordIrrefl ,nat-f)))))
						(Lsyl lrnReadsPath (iand (iand ,(snd 'anr) ,(fst before)) (Lsyl lrnGoesNone (Lsyl (! lrnAt0Quote mz mz mz mz mz mz _ _) ,(snd before)))))))))))

		# a dot: the list O waits for what is behind it
		(theorem F lrnStatePointed ((M B Y T P G N S W O L E X K class) (bound a j set))
			(flat #"(lrn_token T P (Tb1 u1) G N S W X /\ lrn_owns Y) /\ E. a E. j lrn_pointed M B (lrn_leafs Y T) O L E K a j -> lrn_state M B Y T P (Tb1 u1) G N S W O L E X K")
			`(iand anl (iand (exp (sylc absurd anr ,refl)) (Lsyl ax_1 anr))))
		(theorem F lrnGoesDot ((T P G N S W C X K J class)) #"lrnGoes T P (Tb1 u1) G N S W C X K J -> lrn_goPath C X K lr_dot J"
			(open 'Lid (list '(z) `(mpbid (Lsyl lrnGoPathToC (Lsyl lrnTokenOf3 ,(fst 'anr))) ,(snd 'anr)))))
		(theorem F pub lrn_waitsDot ((T P M N B Y G J S W class) (o l e c set))
			(str "(lrn_waits T P M B (lrn_leafs Y T) o l e /\\ (" octet #" /\ (pNat c /\ lrn_class c (Tb1 u4)))) /\ "
				#"(((lrn_slot M B o mz (Tb1 u1) /\ ~ l = mz) /\ lrn_points M N B o e) /\ lrn_owns Y) -> lrn_ready T (ms P) N B Y (Tb1 u1) G J S W o l e")
			(open '(Lsyl anl anl) (list '(k)
				(let ((before (snd (fst (up 1)))) (list-is (fst (snd (up 1)))))
					`(Lsyl (lrnReadyPut ,(tset '(6 . 0)) xSetS) (iand
						(Lsyl (!! lrnStatePointed a1 j1) (iand (iand (Lsyl lrnTokenPut3 ,refl) ,(snd (snd (up 1))))
							(Lsyl (!! lrn_setsPoint a1 j1) (iand (iand ,(fst 'anr) ,(fst (fst list-is))) (iand ,(snd (fst list-is)) ,(snd list-is))))))
						(Lsyl lrnReadsPath (iand (iand ,(snd 'anr) ,(fst before)) (Lsyl lrnGoesDot (Lsyl (! lrnAt0Dot mz mz mz mz mz mz _ _) ,(snd before)))))))))))

		# -- The begin and the end of the text
		(theorem F pub lrn_waitsStart ((I M B Q class))
			#"x_seq I /\ ((lrn_slot M B mz mz (Tb0 (Tb1 u1)) /\ lrn_slot M B mz u1 mz) /\ lrn_slot M B mz u2 mz) -> lrn_waits (io_cat I (bytes_one sxt_lf)) mz M B Q mz mz u1"
			`(Lsyl (lrnWaitsPut ,(tset '((0 1 0 . 0) . 0))) (iand (Lsyl lrn_topRoot anr) (Lsyl lrn_sofarStart anl))))
		(def F lrn_reads ((I M B Q O E V D class)) wff #"(lrn_slot M B O u1 V /\ lrn_list M B Q (Tb1 u1) V (ms O) E D) /\ lr_reads I D")
		(theorem F lrnReadsC ((I M B Q O E V D W C class)) #"V = W /\ D = C -> (lrn_reads I M B Q O E V D <-> lrn_reads I M B Q O E W C)" (proof (by congr)))
		(theorem F pub lrn_waitsEnd ((I P M B Q class) (o l e set) (bound v d c set))
			(str "(lrn_waits (io_cat I (bytes_one sxt_lf)) P M B Q o l e /\\ (" base #" /\ (lrn_slot M B o mz (Tb0 (Tb1 u1)) /\ lrn_slot M B o u2 mz))) /\ "
				#"(x_seq I /\ (pNat P /\ ~ E. c pr P c e. io_cat I (bytes_one sxt_lf))) -> E. v E. d lrn_reads I M B Q o e v d")
			(open '(Lsyl anl anl) (list '(k)
				(let ((root (snd (fst (up 1)))))
					(open `(Lsyl (!! lrn_textEnds x1 y1) (iand (iand ,(fst root) ,(fst 'anr)) ,(snd root))) (list '(x1 y1)
						`(!! xPut v xSetS (!! xPut d xSetS (mpbird (Lsyl lrnReadsC (iand ,(at 2 1) ,(at 2 2))) ,(downs 2 `(iand ,(fst 'anr)
							(Lsyl (!! lrn_sofarEnds c) (iand (iand ,(snd (up 2)) ,(down (snd 'anr))) ,(snd 'anr))))))))))))))
))
