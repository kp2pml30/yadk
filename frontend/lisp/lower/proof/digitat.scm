# Where an object has the digits of an integer
(define-library (frontend lisp lower proof digitat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (backend object proof zeros) F) backend/object/proof/zeros:)
		(prefix (only (frontend lisp lower proof partly) F) frontend/lisp/lower/proof/partly:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitat"))
		(import-unit F frontend/lisp/lower/proof/partly:F)
		(import-unit F backend/object/proof/zeros:F)
		(define (nat n) `(La1i ,(bkM-nat n)))

		(def F lz_base () class "u100000000")
		(def F lz_digitPlace ((I class)) class "pMul u8 (ms I)")
		(def F lz_room ((N class)) class "pMul u8 (ms N)")
		(def F lz_digitAt ((D I X class)) wff #"(pNat I /\ (pNat X /\ paLT X lz_base)) /\ mem_raw_loadRel D (lz_digitPlace I) u8 X")
		(define room-text #"E. q (bytes_seq D q /\ (pNat N /\ ~ paLT q (lz_room N)))")
		(def F lz_roomFor ((D N class) (dummy q set)) wff room-text)
		(define but-text #"A. j A. d (~ j = I /\ lz_digitAt D j d -> lz_digitAt E j d)")
		(def F lz_digitsBut ((D E I class) (dummy j d set)) wff but-text)

		# -- The numbers

		(theorem F lzPlaceNat ((I class)) "pNat I -> pNat (pMul u8 (ms I))" (proof (by lia)))
		(theorem F lzPlaceRoom ((Q N I class)) #"((pNat Q /\ pNat N) /\ ~ paLT Q (pMul u8 (ms N))) /\ (pNat I /\ paLT I N) -> ~ paLT Q (pAdd (pMul u8 (ms I)) u8)" (proof (by lia :cert ((0 1) (1 8)))))
		(theorem F lzPlaceBelow ((I J class)) #"(pNat I /\ pNat J) /\ paLT J I -> ~ paLT (pMul u8 (ms I)) (pAdd (pMul u8 (ms J)) u8)" (proof (by lia :cert ((0 8)))))
		(theorem F lzPlaceHead ((I class)) "pNat I -> ~ paLT (pMul u8 (ms I)) (pAdd mz u8)" (proof (by lia)))
		(theorem F lzRoomNone ((Q N class)) #"(pNat Q /\ pNat N) /\ ~ paLT Q (pMul u8 (ms N)) -> ~ Q = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F lzPlaceApart ((I J class))
			#"(pNat I /\ pNat J) /\ ~ J = I -> ~ paLT (pMul u8 (ms J)) (pAdd (pMul u8 (ms I)) u8) \/ ~ paLT (pMul u8 (ms I)) (pAdd (pMul u8 (ms J)) u8)"
			`(Lmpd (sylc word_compare ,(pth 'anl 'anr) ,(pth 'anl 'anl)) (eord
				(exp (Lmpd (bytes_leCases (Lsyl ,(pth 'anl 'anl) anl) anr) (eord
					(exp (sylc absurd (Lsyl anr ,(up 2)) (opsSym anr)))
					(exp (orld (Lsyl lzPlaceBelow (iand (iand (Lsyl ,(pth 'anl 'anr) ,(up 2)) (Lsyl ,(pth 'anl 'anl) ,(up 2))) anr)))))))
				(exp (orrd (Lsyl lzPlaceBelow (iand (Lsyl anl anl) anr)))))))
		(theorem F lzBaseLow ((X class)) #"pNat X /\ paLT X u100000000 -> paLT X word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lzDigitBits ((X class)) #"pNat X /\ paLT X u100000000 -> yb_bits (pMul u8 u8) X" '(Lsyl lzEightBits (Lsyl skxBits (iand anl lzBaseLow))))

		# -- The parts of the definitions

		(theorem F lzDigitAtC ((D I J X Z class)) #"I = J /\ X = Z -> (lz_digitAt D I X <-> lz_digitAt D J Z)" (proof (by congr)))
		(theorem F lzRoomForE ((D N class) (bound q set)) (str "lz_roomFor D N -> " room-text) 'Lid)
		(theorem F lzRoomForI ((D N class) (bound q set)) (str room-text " -> lz_roomFor D N") 'Lid)
		(theorem F lzDigitsButE ((D E I class) (bound j d set)) (str "lz_digitsBut D E I -> " but-text) 'Lid)
		(theorem F lzDigitsButI ((D E I class) (bound j d set)) (str but-text " -> lz_digitsBut D E I") 'Lid)
		(theorem F lzOtherC ((J K I class)) #"J = K -> (~ J = I <-> ~ K = I)" (proof (by congr)))
		(theorem F lzButOneC ((D E I X Z class) (j d set)) #"j = X /\ d = Z -> ((~ j = I /\ lz_digitAt D j d -> lz_digitAt E j d) <-> (~ X = I /\ lz_digitAt D X Z -> lz_digitAt E X Z))" (proof (by congr)))

		(theorem F pub lz_digitOnce ((D I X Z class)) #"lz_digitAt D I X /\ lz_digitAt D I Z -> X = Z" '(sylc abp_loadUniq anlr anrr))
		(theorem F lzDigitsButAt ((D E I J X class) (bound j d set)) #"lz_digitsBut D E I /\ (~ J = I /\ lz_digitAt D J X) -> lz_digitAt E J X"
			`(!! opsUse j (Lsyl abpD_natSet ,(pth 'anr 'anr 'anl 'anl)) (!! opsUse d (Lsyl abpD_natSet (Lsyl ,(pth 'anr 'anr 'anl 'anr 'anl) anl))
				(Lmpd ,(pth (up 2) 'anr) (mpbid (Lsyl lzButOneC (iand anlr anr)) ,(all-of '(j d) `(Lsyl (!! lzDigitsButE j d) (Lsyl anl ,(up 2)))))))))
		(theorem F pub lz_digitButAt ((D E I J X class)) #"lz_digitsBut D E I /\ (~ J = I /\ lz_digitAt D J X) -> lz_digitAt E J X" (named '(!! lzDigitsButAt j d)))

		# -- Stores

		(define place-in `(Lsyl lzPlaceRoom(iand (iand (iand (Lsyl bytes_nat ,(fst 'anr)) ,(pth 'anr 'anr 'anl)) ,(pth 'anr 'anr 'anr)) ,(pth (up 1) 'anl 'anr))))
		(theorem F lzDigitFit ((D N I X class) (bound e q set) (hD #"xSet D"))
			#"(lz_roomFor D N /\ (pNat I /\ paLT I N)) /\ (pNat X /\ paLT X lz_base) -> E. e mem_raw_storeRel D (lz_digitPlace I) u8 X e"
			(uses '(q) `(Lsyl (!! lzRoomForE q) ,(pth 'anl 'anl))
				`(Lmpd
					(iand
						(iand (orrd ,refl) (Lsyl lzReadIn (iand (iand (Lsyl lzPlaceNat ,(pth (up 1) 'anl 'anr 'anl)) ,(nat 8)) (iand ,(fst 'anr) ,place-in))))
						(Lsyl lzDigitBits ,(pth (up 1) 'anr)))
					(Lmpd (Lsyl lzPlaceNat ,(pth (up 1) 'anl 'anr 'anl)) (La1i (!! abp_storeSet e hD))))))
		(theorem F pub lz_digitFits ((D N I X class) (bound e set) (hD #"xSet D"))
			#"(lz_roomFor D N /\ (pNat I /\ paLT I N)) /\ (pNat X /\ paLT X lz_base) -> E. e mem_raw_storeRel D (lz_digitPlace I) u8 X e"
			(named '(!! lzDigitFit e q hD)))
		(theorem F lzDigitKeep ((D I J X Z E class)) #"((pNat I /\ mem_raw_storeRel D (lz_digitPlace I) u8 X E) /\ ~ J = I) /\ lz_digitAt D J Z -> lz_digitAt E J Z"
			(let ((nat-i (pth 'anl 'anl 'anl)) (nat-j (pth 'anr 'anl 'anl)))
				`(iand ,(fst 'anr)
					(Lmpd ,(snd 'anr) (Lmpd ,(pth 'anl 'anl 'anr) (Lmpd (Lsyl lzPlaceApart (iand (iand ,nat-i ,nat-j) ,(pth 'anl 'anr)))
						(Lmpd (Lsyl lzPlaceNat ,nat-j) (Lsyl abp_loadKeep (Lsyl lzPlaceNat ,nat-i)))))))))
		(theorem F lzDigitPut ((D N I X E class) (bound j d q g y set))
			#"((lz_roomFor D N /\ (pNat I /\ paLT I N)) /\ (pNat X /\ paLT X lz_base)) /\ mem_raw_storeRel D (lz_digitPlace I) u8 X E -> lz_roomFor E N /\ (lz_digitAt E I X /\ lz_digitsBut D E I)"
			(let ((nat-i (pth 'anl 'anl 'anr 'anl)))
				`(iand
					,(uses '(q) `(Lsyl (!! lzRoomForE q) ,(pth 'anl 'anl 'anl))
						`(Lsyl (!! lzRoomForI q) ,(ex '(q) `(iand
							(Lsyl (!! lzKeptSeq g y) (iand
								(iand (Lsyl lzPlaceNat (Lsyl ,nat-i anl))
									(Lsyl lzPlaceRoom (iand (iand (iand (Lsyl bytes_nat ,(fst 'anr)) ,(pth 'anr 'anr 'anl)) ,(pth 'anr 'anr 'anr)) ,(pth (up 1) 'anl 'anl 'anr))))
								(iand ,(fst 'anr) ,(pth (up 1) 'anr))))
							,(snd 'anr)))))
					(iand
						(iand (iand ,nat-i ,(pth 'anl 'anr)) (sylc mem_raw_storeLoad (Lsyl lzPlaceNat ,nat-i) anr))
						(Lsyl (!! lzDigitsButI j d) (!! iald j (!! iald d (exp (Lsyl lzDigitKeep (iand (iand (iand (Lsyl ,nat-i anl) anlr) ,(fst 'anr)) ,(snd 'anr)))))))))))
		(theorem F pub lz_digitPut ((D N I X E class))
			#"((lz_roomFor D N /\ (pNat I /\ paLT I N)) /\ (pNat X /\ paLT X lz_base)) /\ mem_raw_storeRel D (lz_digitPlace I) u8 X E -> lz_roomFor E N /\ (lz_digitAt E I X /\ lz_digitsBut D E I)"
			(named '(!! lzDigitPut j d q g y)))
		(theorem F pub lz_digitHead ((D I X E W class)) #"(pNat I /\ mem_raw_storeRel D (lz_digitPlace I) u8 X E) /\ mem_raw_loadRel D mz u8 W -> mem_raw_loadRel E mz u8 W"
			`(Lmpd anr (Lmpd anlr (Lmpd (orrd (Lsyl lzPlaceHead ,(fst 'anl))) (Lmpd ,(nat 0) (Lsyl abp_loadKeep (Lsyl lzPlaceNat ,(fst 'anl))))))))
		(theorem F pub lz_headDigit ((D W E I X class)) #"mem_raw_storeRel D mz u8 W E /\ lz_digitAt D I X -> lz_digitAt E I X"
			`(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (Lmpd anl (Lmpd (orld (Lsyl lzPlaceHead ,(pth 'anr 'anl 'anl))) (Lmpd (Lsyl lzPlaceNat ,(pth 'anr 'anl 'anl)) (Lsyl abp_loadKeep ,(nat 0))))))))

		# -- The octets of an object with room

		(theorem F pub lz_digitPlaceNat ((I class)) "pNat I -> pNat (lz_digitPlace I)" (named 'lzPlaceNat))
		(theorem F lzSeqOne ((D Q R class)) #"bytes_seq D Q /\ bytes_seq D R -> Q = R" '(mEqTrd (opsSym (Lsyl x_seqLength anl)) (Lsyl x_seqLength anr)))
		(theorem F lzRoomNat ((D N class) (bound q set)) "lz_roomFor D N -> pNat N" (uses '(q) '(!! lzRoomForE q) (pth 'anr 'anr 'anl)))
		(theorem F lzRoomSmaller ((Q N M class)) #"((pNat Q /\ pNat N) /\ pNat M) /\ (~ paLT Q (pMul u8 (ms N)) /\ ~ paLT N M) -> ~ paLT Q (pMul u8 (ms M))" (proof (by lia :cert ((0 1) (1 8)))))
		(theorem F lzRoomLess ((D N M class) (bound q set)) #"lz_roomFor D N /\ (pNat M /\ ~ paLT N M) -> lz_roomFor D M"
			(uses '(q) `(Lsyl (!! lzRoomForE q) anl)
				`(Lsyl (!! lzRoomForI q) ,(ex '(q) `(iand ,(fst 'anr) (iand ,(pth (up 1) 'anr 'anl)
					(Lsyl lzRoomSmaller (iand (iand (iand (Lsyl bytes_nat ,(fst 'anr)) ,(pth 'anr 'anr 'anl)) ,(pth (up 1) 'anr 'anl)) (iand ,(pth 'anr 'anr 'anr) ,(pth (up 1) 'anr 'anr))))))))))
		(theorem F pub lz_roomLess ((D N M class)) #"lz_roomFor D N /\ (pNat M /\ ~ paLT N M) -> lz_roomFor D M" (named '(!! lzRoomLess q)))
		(theorem F lzRoomPast ((Q N A class)) #"((pNat Q /\ pNat N) /\ pNat A) /\ (~ paLT Q (pMul u8 (ms N)) /\ ~ paLT (pMul u8 (ms N)) (pAdd A u8)) -> ~ paLT Q (pAdd A u8)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(define stored #"(pNat A /\ ~ paLT (lz_room N) (pAdd A u8)) /\ (lz_roomFor D N /\ mem_raw_storeRel D A u8 X E)")
		(theorem F lzRoomKept ((D N A X E Q class) (bound q g y set)) (str "(" stored #") /\ bytes_seq D Q -> bytes_seq E Q")
			(uses '(q) `(Lsyl (!! lzRoomForE q) ,(pth 'anl 'anr 'anl))
				(let ((over `(Lsyl lzRoomPast (iand (iand (iand (Lsyl bytes_nat ,(fst 'anr)) ,(pth 'anr 'anr 'anl)) ,(pth (up 1) 'anl 'anl 'anl)) (iand ,(pth 'anr 'anr 'anr) ,(pth (up 1) 'anl 'anl 'anr))))))
					`(Lsyl (!! lzKeptSeq g y) (iand
						(iand ,(pth (up 1) 'anl 'anl 'anl) (mpbid (noteqd (Lsyl word_ltCongL (Lsyl lzSeqOne (iand ,(fst 'anr) ,(pth (up 1) 'anr))))) ,over))
						(iand ,(pth (up 1) 'anr) ,(pth (up 1) 'anl 'anr 'anr)))))))
		(theorem F lzRoomStays ((D N A X E class) (bound q r g y set)) (str stored " -> lz_roomFor E N")
			(uses '(q) `(Lsyl (!! lzRoomForE q) ,(pth 'anr 'anl))
				`(Lsyl (!! lzRoomForI q) ,(ex '(q) `(iand (Lsyl (!! lzRoomKept r g y) (iand ,(up 1) ,(fst 'anr))) ,(snd 'anr))))))
		(theorem F lzPlaceUnder ((I N class)) #"(pNat I /\ pNat N) /\ paLT I N -> ~ paLT (pMul u8 (ms N)) (pAdd (pMul u8 (ms I)) u8)" (proof (by lia :cert ((0 8)))))
		(theorem F lzDigitSeq ((D N I X E Q class) (bound q g y r set))
			#"((lz_roomFor D N /\ (pNat I /\ paLT I N)) /\ mem_raw_storeRel D (lz_digitPlace I) u8 X E) /\ bytes_seq D Q -> bytes_seq E Q"
			(let ((nat-i (pth 'anl 'anl 'anr 'anl)) (room (pth 'anl 'anl 'anl)))
				`(Lsyl (!! lzRoomKept q g y) (iand
					(iand (iand (Lsyl lzPlaceNat ,nat-i) (Lsyl lzPlaceUnder (iand (iand ,nat-i (Lsyl (!! lzRoomNat r) ,room)) ,(pth 'anl 'anl 'anr 'anr)))) (iand ,room ,(pth 'anl 'anr)))
					anr))))
		(theorem F pub lz_digitSeq ((D N I X E Q class))
			#"((lz_roomFor D N /\ (pNat I /\ paLT I N)) /\ mem_raw_storeRel D (lz_digitPlace I) u8 X E) /\ bytes_seq D Q -> bytes_seq E Q" (named '(!! lzDigitSeq q g y r)))

		(define (head room store) `(iand (iand ,(nat 0) (Lsyl lzPlaceHead (Lsyl (!! lzRoomNat r) ,room))) (iand ,room ,store)))
		(theorem F lzHeadFit ((D N W class) (bound e q r set) (hD #"xSet D")) #"lz_roomFor D N /\ (pNat W /\ paLT W word_mod64) -> E. e mem_raw_storeRel D mz u8 W e"
			(uses '(q) '(Lsyl (!! lzRoomForE q) anl)
				`(Lmpd
					(iand
						(iand (orrd ,refl) (Lsyl lzReadIn (iand (iand ,(nat 0) ,(nat 8)) (iand ,(fst 'anr)
							(Lsyl lzRoomPast (iand (iand (iand (Lsyl bytes_nat ,(fst 'anr)) ,(pth 'anr 'anr 'anl)) ,(nat 0)) (iand ,(pth 'anr 'anr 'anr) (Lsyl lzPlaceHead ,(pth 'anr 'anr 'anl)))))))))
						(Lsyl lzEightBits (Lsyl skxBits ,(pth (up 1) 'anr))))
					(La1i (ax_mp ,(bkM-nat 0) (!! abp_storeSet e hD))))))
		(theorem F pub lz_headFits ((D N W class) (bound e set) (hD #"xSet D")) #"lz_roomFor D N /\ (pNat W /\ paLT W word_mod64) -> E. e mem_raw_storeRel D mz u8 W e"
			(named '(!! lzHeadFit e q r hD)))
		(theorem F lzHeadPut ((D N W E class) (bound q s r g y set)) #"lz_roomFor D N /\ mem_raw_storeRel D mz u8 W E -> lz_roomFor E N /\ mem_raw_loadRel E mz u8 W"
			`(iand (Lsyl (!! lzRoomStays q s g y) ,(head 'anl 'anr)) (Lmpd anr (La1i (ax_mp pZeroNat mem_raw_storeLoad)))))
		(theorem F pub lz_headPut ((D N W E class)) #"lz_roomFor D N /\ mem_raw_storeRel D mz u8 W E -> lz_roomFor E N /\ mem_raw_loadRel E mz u8 W"
			(named '(!! lzHeadPut q s r g y)))
		(theorem F lzHeadSeq ((D N W E Q class) (bound q r g y set)) #"(lz_roomFor D N /\ mem_raw_storeRel D mz u8 W E) /\ bytes_seq D Q -> bytes_seq E Q"
			`(Lsyl (!! lzRoomKept q g y) (iand ,(head (fst 'anl) (snd 'anl)) anr)))
		(theorem F pub lz_headSeq ((D N W E Q class)) #"(lz_roomFor D N /\ mem_raw_storeRel D mz u8 W E) /\ bytes_seq D Q -> bytes_seq E Q"
			(named '(!! lzHeadSeq q r g y)))

		# -- A new object

		(theorem F pub lz_roomSome ((Q N class)) #"(pNat Q /\ pNat N) /\ ~ paLT Q (lz_room N) -> ~ Q = mz" (named 'lzRoomNone))

		(theorem F lzSeqCountC ((B N M class)) #"N = M -> (bytes_seq B N <-> bytes_seq B M)" (proof (by congr)))
		(theorem F lzDigitsNew ((Q N class) (bound q set)) #"(pNat Q /\ pNat N) /\ ~ paLT Q (lz_room N) -> lz_roomFor (seq_rep mz Q) N"
			`(!! opsUseNat q ,(pth 'anl 'anl) (Lsyl (!! lzRoomForI q) ,(ex '(q) `(iand
				(mpbird (Lsyl lzSeqCountC anrr) (Lsyl lzRepOctets ,(pth 'anl 'anl 'anl)))
				(iand ,(pth 'anl 'anl 'anr) (mpbird (noteqd (Lsyl word_ltCongL anrr)) anlr)))))))
		(theorem F pub lz_digitsNew ((Q N class)) #"(pNat Q /\ pNat N) /\ ~ paLT Q (lz_room N) -> lz_roomFor (seq_rep mz Q) N" (named '(!! lzDigitsNew q)))
		(theorem F lzZerosLoad ((Q P class)) #"(pNat P /\ pNat Q) /\ ~ paLT Q (pAdd P u8) -> mem_raw_loadRel (seq_rep mz Q) P u8 mz"
			`(Lsyl obl_spaceLoad (iand (iand ,(fst 'anl) ,(nat 8)) (iand
				(Lsyl lzReadIn (iand (iand ,(fst 'anl) ,(nat 8)) (iand (Lsyl lzRepOctets ,(snd 'anl)) anr)))
				(Lsyl obl_repSlice (iand (iand ,(fst 'anl) (iand ,(nat 8) ,(snd 'anl))) anr))))))
		(theorem F lzNoneInBase () #"paLT mz u100000000" (proof (by lia)))
		(theorem F pub lz_digitNew ((Q N I class)) #"((pNat Q /\ pNat N) /\ ~ paLT Q (lz_room N)) /\ (pNat I /\ paLT I N) -> lz_digitAt (seq_rep mz Q) I mz"
			`(iand (iand ,(fst 'anr) (iand ,(nat 0) (La1i lzNoneInBase))) (Lsyl lzZerosLoad (iand (iand (Lsyl lzPlaceNat ,(fst 'anr)) ,(pth 'anl 'anl 'anl)) lzPlaceRoom))))
))
