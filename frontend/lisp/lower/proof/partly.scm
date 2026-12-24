# A new object that gets its octets 1 by 1
(define-library (frontend lisp lower proof partly)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof filled) F) frontend/lisp/lower/proof/filled:)
		(prefix (only (frontend lisp lower proof stored) F) frontend/lisp/lower/proof/stored:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/partly"))
		(import-unit F frontend/lisp/lower/proof/filled:F)
		(import-unit F frontend/lisp/lower/proof/stored:F)
		(define V 'xSetS)
		(define qs '(i b t j k q))
		(define nat0 `(La1i ,(bkM-nat 0)))
		(define nat1 `(La1i ,(bkM-nat 1)))
		(define nat8 `(La1i ,(bkM-nat 8)))

		# -- Octets

		(theorem F lzKeptSeq ((D B A K X E class) (bound g y set)) #"(pNat A /\ ~ paLT B (pAdd A K)) /\ (bytes_seq D B /\ mem_raw_storeRel D A K X E) -> bytes_seq E B"
			(let* ((put (λ (d . path) (apply pth `(,(up d) anr anr ,@path)))) (size (λ (d) (put d 'anl 'anl))))
				(uses '(g) `(Lsyl (!! skmGap g) (iand (iand (sylc pAddNat ,(pth 'anl 'anl) (Lsyl lzSizeNat ,(size 0))) (Lsyl bytes_nat ,(pth 'anr 'anl))) ,(pth 'anl 'anr)))
					`(mpbird (Lsyl xSeqC ,(put 1 'anr 'anr)) (Lsyl (bi2i seq_bytes)
						(Lmpd ,(snd 'anr) (Lmpd (Lsyl indNatCv ,(fst 'anr)) (Lmpd ,(pth (up 1) 'anl 'anl)
							(Lmpd (Lsyl (bi1i seq_bytes) (Lsyl (!! lzStoredSeq y) (iand ,(size 1) ,(put 1 'anr 'anl))))
								(Lsyl seq_writeSeq (Lsyl (bi1i seq_bytes) ,(pth (up 1) 'anr 'anl))))))))))))
		(theorem F lzReadIn ((E A K B class)) #"(pNat A /\ pNat K) /\ (bytes_seq E B /\ ~ paLT B (pAdd A K)) -> mem_raw_readable E A K"
			`(Lmpd (Lsyl skmNotOver (iand anl (iand (Lsyl bytes_nat ,(pth 'anr 'anl)) ,(pth 'anr 'anr))))
				(Lmpd ,(snd 'anl) (Lmpd ,(fst 'anl) (Lsyl bytes_sliceSeq ,(pth 'anr 'anl))))))
		(theorem F lzNoLen () #"x_len mz = mz" '(ax_mp bytes_emptySeq x_seqLength))
		(theorem F lzNoneBelow ((N class)) #"pNat N -> ~ paLT N mz" (proof (by lia)))
		(theorem F lzNoneBuf ((M A N class) (bound i b t j k q set)) #"pNat A /\ mem_raw_readable M A N -> skm_buf M A N mz"
			(let* ((nat-n '(Lsyl bytes_nat anr)) (least `(Lsyl lzNoneBelow ,nat-n)))
				`(iand
					(iand (iand anl ,nat-n) (iand (La1i (ax_mp bytes_emptySeq x_seqView)) (mtbird (La1i (ax_mp lzNoLen ordLtCongR)) ,least)))
					(iand anr (mEqTrd (La1i (ax_mp lzNoLen skmSliceLenC)) (Lsyl (!! sklSliceAt0 i b j)
						(Lsyl (!! skmReadHead ,@qs) (iand (iand anl (iand (iand ,nat0 ,nat-n) ,least)) anr))))))))
		(theorem F lzRepOctets ((N class)) #"pNat N -> bytes_seq (seq_rep mz N) N" (named '(Lsyl (bi2i seq_bytes) skmRepSeq)))
		(theorem F lzEightBits ((X class)) #"yb_bits u40 X -> yb_bits (pMul u8 u8) X" '(bi2i (ax_mp lzEight8 skvBitsC)))
		(theorem F lzOctetBits ((c set)) #"word_below word_mod8 c -> yb_bits (pMul u8 u1) c" '(Lsyl (bi2i (ax_mp skn8Is skvBitsC)) (Lsyl skn_bits8 (iand (word_belowNat Lid) anr))))
		(theorem F lzCatTailC ((M A N D X W class)) #"X = W -> (skm_buf M A N (io_cat D X) <-> skm_buf M A N (io_cat D W))" (proof (by congr)))

		(define room "(pNat N /\\ pNat Q) /\\ ~ paLT Q (pAdd u8 N)")
		(theorem F lzRoomSome ((N Q class)) (str room " -> ~ Q = mz") (proof (by lia :cert (gt ((0 1))))))
		(theorem F lzRoomWord ((N Q class)) (str room " -> ~ paLT Q (pAdd mz u8)") (proof (by lia :cert ((0 1)))))
		(theorem F lzRoomAll ((Q class)) #"pNat Q -> ~ paLT Q (pAdd mz Q)" (proof (by lia)))
		(theorem F lzRoomNext ((L N Q class)) (str "(pNat L /\\ paLT L N) /\\ (" room ") -> ~ paLT Q (pAdd (pAdd u8 L) u1)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzNextFits ((L N class)) #"(pNat L /\ pNat N) /\ paLT L N -> ~ paLT N (pAdd L u1)" (proof (by lia :cert ((0 1)))))
		(theorem F lzPastWord ((L class)) #"pNat L -> ~ paLT (pAdd u8 L) (pAdd mz u8)" (proof (by lia)))
		(theorem F lzZeroSum () #"mz = pAdd mz mz" (proof (by lia)))

		# -- The object

		(define none "(seq_rep (yo_ofObj mz) mz)")
		(define (object q d) (str "(yb_set J o (yo_object yo_refKind mz " q " " none " " d "))"))
		(define (octets q d) (str "(((bytes_seq " d " " q " /\\ ~ paLT " q " (pAdd u8 N)) /\\ skm_buf " d " u8 N D) /\\ mem_raw_loadRel " d " mz u8 (lz_isBytes N))"))
		(define (inside g q d) (str "(skv_obj " g " o mz " q " " none " " d " /\\ " (octets q d) ")"))
		(define store "((lz_storeOnce H /\\ lz_storeOk H) /\\ (lz_newIn H G o /\\ pNat o))")
		(define text (str store " /\\ E. q E. d " (inside "G" "q" "d")))
		(def F lz_partly ((H G N D class) (o set) (dummy q d set)) wff text)
		(theorem F lzPartlyI ((H G N D class) (o set) (bound q d set)) (str text " -> lz_partly H G N D o") 'Lid)
		(theorem F lzPartlyE ((H G N D class) (o set) (bound q d set)) (str "lz_partly H G N D o -> " text) 'Lid)
		(theorem F lzPartlyC ((H G I N D class) (o set)) #"G = I -> (lz_partly H G N D o <-> lz_partly H I N D o)" (proof (by congr)))
		(theorem F lzPartsC ((G N D Q E class) (o q d set)) (str "q = Q /\\ d = E -> (" (inside "G" "q" "d") " <-> " (inside "G" "Q" "E") ")") (proof (by congr)))
		(theorem F lzOpStoreC ((P O J M G H I class)) #"H = I -> (skv_op P O J M G mz H M <-> skv_op P O J M G mz I M)" (proof (by congr)))
		(define none-set `(ax_mp (iani ,(bkM-nat 0) (xSetP ,(num 1) ,(num 0))) skv_repSet))
		(theorem F lzPutStore ((P O J M G H N D Q class) (o e set) (bound i q d set))
			(str "((((lz_storeOnce H /\\ lz_storeOk H) /\\ (lz_newIn H J o /\\ pNat o)) /\\ xSet J) /\\ (skv_op P O J M G mz " (object "Q" "e") " M /\\ " (octets "Q" "e")
				")) -> E. i (skv_op P O J M G mz i M /\\ lz_partly H i N D o)")
			(let* ((object-set `(La1i (ax_mp ,V lzObjectSet))) (q-set `(Lsyl abpD_natSet (Lsyl bytes_nat ,(pth 'anr 'anr 'anl 'anl 'anl)))))
				(map-ex '(i) `(Lsyl skvSetSet (iand ,(snd 'anl) (iand (La1i ,V) ,object-set)))
					`(iand (mpbird (Lsyl lzOpStoreC anr) ,(pth (up 1) 'anr 'anl))
						(mpbird (Lsyl lzPartlyC anr) (Lsyl (!! lzPartlyI q d) (iand
							(iand ,(pth (up 1) 'anl 'anl 'anl) (iand (Lsyl lz_newSet ,(pth (up 1) 'anl 'anl 'anr 'anl)) ,(pth (up 1) 'anl 'anl 'anr 'anr)))
							,(map-ex '(q) `(Lsyl ,q-set anl) (put-as 'd V
								`(mpbird (Lsyl lzPartsC (iand anlr anr))
									(iand (iand (iand (La1i ,V) (iand (iand (La1i ,(num 0)) (Lsyl ,q-set ,(up 3))) (La1i (iani ,none-set ,V)))) (Lsyl skv_here (iand (La1i ,V) ,object-set)))
										,(pth (up 3) 'anr 'anr))))))))))))

		(define names #"((skv_is G A (pr yo_any (yo_ofObj o)) /\ skv_is G B (pr (yb_bv u40) ")
		(define (goes size at d) (str "E. i (skv_op P (yo_writeOctets " size " A B C) J M G mz i M /\\ lz_partly H i N " d " o)"))
		(define zero-buf `(Lsyl lzNoneBuf Lid))
		# the store of K octets, W bits by IS, of a word with the set X-SET to the place with the set W-SET
		(define (write k w is stores object at store w-set x-set)
			`(Lsyl (skv_opWriteOctets hA hB hC ,(num k) ,(num w) ,is)
				(iand ,stores (iand (iand (iand ,(car at) ,object) (iand (iand ,(cadr at) ,(caddr at)) ,store)) (iand (iand ,w-set ,x-set) (La1i ,V))))))
		(define (names-at d) (list (pth (up d) 'anr 'anl 'anl) (pth (up d) 'anr 'anl 'anr) (pth (up d) 'anr 'anr)))

		(define start-text
			(str #"(((xSet J /\ xSet M) /\ ((lz_storeOnce H /\ lz_storeOk H) /\ yo_makes H mz Q o J)) /\ ((pNat N /\ pNat Q) /\ (~ paLT Q (pAdd u8 N) /\ yb_bits u40 (lz_isBytes N)))) /\ "
				names "mz)) /\\ skv_is G C (pr (yb_bv u40) (lz_isBytes N))) -> " (goes "u8" "mz" "mz")))
		(theorem F lzPartlyStart ((P H J M G A B C N Q class) (o set) (bound e i q d g y b t j k set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) start-text
			(let*
				((stores (λ (d) (pth (up d) 'anl 'anl 'anl))) (ok (λ (d) (pth (up d) 'anl 'anl 'anr 'anl))) (makes (λ (d) (pth (up d) 'anl 'anl 'anr 'anr)))
					(nat-n (λ (d) (pth (up d) 'anl 'anr 'anl 'anl))) (nat-q (λ (d) (pth (up d) 'anl 'anr 'anl 'anr))) (fits (λ (d) (pth (up d) 'anl 'anr 'anr 'anl)))
					(bits (λ (d) (pth (up d) 'anl 'anr 'anr 'anr))) (room (λ (d) `(iand (iand ,(nat-n d) ,(nat-q d)) ,(fits d))))
					(not-empty (λ (d) `(mtd (Lsyl lzRoomSome ,(room d)) (exp ,(snd 'anr)))))
					(bufs '(i b t j k q)) (stored (λ (d) (fst (at d 2)))))
				(note `(Lsyl lzRepOctets ,(nat-q 0))
					(uses '(e)
						`(Lsyl (!! lz_bufStore e) (iand
							(iand (iand (Lsyl skv_repSet (iand ,(nat-q 1) (La1i ,(num 0))))
									(Lsyl (!! lzNoneBuf ,@bufs) (iand ,nat0 (Lsyl lzReadIn (iand (iand ,nat0 ,(nat-q 1)) (iand anr (Lsyl lzRoomAll ,(nat-q 1))))))))
								(La1i (iani lzNoLen lzZeroSum)))
							(iand (iand (La1i (ax_mp mEqId orr)) (Lsyl lzEightBits ,(bits 1))) (Lsyl lzRoomWord ,(room 1)))))
						(note `(Lsyl (!! lzKeptSeq g y) (iand (iand ,nat0 (Lsyl lzRoomWord ,(room 2))) (iand ,(at 2 1) ,(stored 2))))
							`(Lsyl (!! lzPutStore i q d) (iand
								(iand (iand ,(ok 3) (Lsyl lz_newMade (iand ,(makes 3) ,(not-empty 3)))) ,(fst (stores 3)))
								(iand
									,(write 8 64 'lzEight8 (stores 3) `(Lsyl skv_made (iand ,(makes 3) (iand ,(not-empty 3) (iand ,nat0 ,(nat-q 3))))) (names-at 3) (stored 3)
										`(La1i ,(num 0)) `(Lsyl abpD_natSet (Lsyl ,(pth 'anr 'anl) ,(bits 3))))
									(iand (iand (iand anr ,(fits 3)) (Lsyl (!! lzNoneBuf ,@bufs) (iand ,nat8 (Lsyl lzReadIn (iand (iand ,nat8 ,(nat-n 3)) (iand anr ,(fits 3)))))))
										(Lmpd ,(stored 3) (La1i (ax_mp pZeroNat mem_raw_storeLoad))))))))))))
		(theorem F pub lz_partlyStart ((P H J M G A B C N Q class) (o set) (bound i set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) start-text
			(named '(!! lzPartlyStart q1 i q2 q3 q4 q5 q6 q7 q8 q9 hA hB hC)))

		(define next-text
			(str #"(lz_partly H J N D o /\ ((xSet J /\ xSet M) /\ (word_below word_mod8 c /\ paLT (x_len D) N))) /\ " names
				"(pAdd u8 (x_len D)))) /\\ skv_is G C (pr (yb_bv u8) c)) -> " (goes "u1" "(pAdd u8 (x_len D))" "(io_cat D (bytes_one c))")))
		(theorem F lzPartlyNext ((P H J M G A B C N D class) (c o set) (bound r s e i q d g y set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) next-text
			(let*
				((partly (λ (d) `(Lsyl (!! lzPartlyE r s) ,(pth (up d) 'anl 'anl)))) (stores (λ (d) (pth (up d) 'anl 'anr 'anl))) (octet (λ (d) (pth (up d) 'anl 'anr 'anr 'anl)))
					(less (λ (d) (pth (up d) 'anl 'anr 'anr 'anr)))
					(obj (λ (d) (fst (at d 1)))) (seq (λ (d) (pth (at d 1) 'anr 'anl 'anl 'anl))) (fits (λ (d) (pth (at d 1) 'anr 'anl 'anl 'anr)))
					(buf (λ (d) (pth (at d 1) 'anr 'anl 'anr))) (load (λ (d) (pth (at d 1) 'anr 'anr))) (nat-n (λ (d) `(Lsyl ,(pth 'anl 'anl 'anr) ,(buf d))))
					(nat-l (λ (d) `(Lsyl bytes_nat (Lsyl ,(pth 'anl 'anr 'anl) ,(buf d))))) (nat-w (λ (d) `(sylc pAddNat ,nat8 ,(nat-l d)))) (stored (λ (d) (fst (at d 2)))))
				(uses '(r s) (snd (partly 0))
					(uses '(e)
						`(Lsyl (!! lz_bufStore e) (iand (iand (iand (La1i ,V) ,(buf 1)) (La1i (iani mEqId mEqId)))
							(iand (iand (La1i (ax_mp mEqId orl)) (Lsyl lzOctetBits ,(octet 1))) (Lsyl lzNextFits (iand (iand ,(nat-l 1) ,(nat-n 1)) ,(less 1))))))
						`(Lsyl (!! lzPutStore i q d) (iand
							(iand ,(fst (partly 2)) ,(fst (stores 2)))
							(iand
								,(write 1 8 'skn8Is (stores 2) (obj 2) (names-at 2) (stored 2) `(Lsyl abpD_natSet ,(nat-w 2)) `(La1i ,V))
								(iand
									(iand
										(iand (Lsyl (!! lzKeptSeq g y) (iand (iand ,(nat-w 2) (Lsyl lzRoomNext (iand (iand ,(nat-l 2) ,(less 2)) (iand (iand ,(nat-n 2) (Lsyl bytes_nat ,(seq 2))) ,(fits 2)))))
												(iand ,(seq 2) ,(stored 2)))) ,(fits 2))
										(mpbid (Lsyl lzCatTailC (Lsyl sknLe1 ,(octet 2))) ,(pth (at 2 2) 'anr 'anl)))
									(Lmpd ,(load 2) (Lmpd ,(stored 2) (Lmpd (orrd (Lsyl lzPastWord ,(nat-l 2))) (Lmpd ,nat0 (Lsyl abp_loadKeep ,(nat-w 2))))))))))))))
		(theorem F pub lz_partlyNext ((P H J M G A B C N D class) (c o set) (bound i set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) next-text
			(named '(!! lzPartlyNext q1 q2 q3 i q4 q5 q6 q7 hA hB hC)))

		(theorem F lzPartlyStore ((H G N D class) (o set) (bound r s set)) #"lz_partly H G N D o -> (lz_storeOnce G /\ lz_storeOk G) /\ lz_grows H G"
			(uses '(r s) '(Lsyl anr (!! lzPartlyE r s))
				`(iand (Lsyl lz_newStore (iand (Lsyl anl (Lsyl (!! lzPartlyE r s) anl)) (iand ,(fst 'anr) (Lsyl lzZeroSlots ,(pth 'anr 'anr 'anl 'anl 'anl)))))
					(Lsyl lzGrowsNew (Lsyl ,(pth 'anl 'anr 'anl) (Lsyl (!! lzPartlyE r s) anl))))))
		(theorem F pub lz_partlyStore ((H G N D class) (o set)) #"lz_partly H G N D o -> (lz_storeOnce G /\ lz_storeOk G) /\ lz_grows H G" (named 'lzPartlyStore))
		(theorem F lzPartlySeq ((H G N D class) (o set) (bound r s set)) #"lz_partly H G N D o -> x_seq D"
			(uses '(r s) '(Lsyl anr (!! lzPartlyE r s)) (pth 'anr 'anr 'anl 'anr 'anl 'anr 'anl)))
		(theorem F pub lz_partlySeq ((H G N D class) (o set)) #"lz_partly H G N D o -> x_seq D" (named 'lzPartlySeq))
		(define whole-text#"(lz_partly H G N D o /\ paLT N u8000000) /\ bytes_seq D N -> lz_rep Y C G (yo_ofObj o) (lp_bytes D)")
		(theorem F lzPartlyWhole ((Y C H G N D class) (o set) (bound r s set) (hN #"xSet N") (hD #"xSet D")) whole-text
			(uses '(r s) `(Lsyl anr (Lsyl (!! lzPartlyE r s) ,(fst 'anl)))
				`(Lsyl (lz_bytesIs (xSetP ,(num 1) ,V) hD hN)
					(iand (iand ,(pth (up 1) 'anl 'anr) (Lsyl lz_objectWord (iand ,(fst 'anr) ,(pth 'anr 'anr 'anr))))
						(Lsyl lz_objectOctets (iand ,(fst 'anr) (iand ,(snd (up 1))
							(mEqTrd (Lsyl skmSliceLenC (opsSym (Lsyl x_seqLength ,(snd (up 1))))) ,(pth 'anr 'anr 'anl 'anr 'anr 'anr)))))))))
		(theorem F pub lz_partlyWhole ((Y C H G N D class) (o set) (hN #"xSet N") (hD #"xSet D")) whole-text (named '(lzPartlyWhole hN hD)))
))
