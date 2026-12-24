# The blocks that make 1 constant each
(define-library (frontend lisp lower proof makers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof laid) F) frontend/lisp/lower/proof/laid:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/makers"))
		(import-unit F frontend/lisp/lower/proof/laid:F)
		(define V 'xSetS)
		(define OBJ (pS (num 1) V))
		(define ANYOBJ (pS ANY OBJ))
		(define vars '(k h i s d z o g))
		(define fresh
			(flat #"((lz_begun U Y C L k h M N s d V z /\ lz_makingOf h i R O (lz_empty R) (seq_rep mz O) o) /\
				(skv_is g u1 (pr yo_any (yo_ofObj o)) /\ skv_is g u2 (pr yo_any (yo_ofObj z))) -> skr_run I T P X i M g J B)"))
		(define all #"A. k A. h A. i A. s A. d A. z A. o A. g ")
		(def F lz_madeFor ((I T P X U Y C L M N V R O J B class) (dummy k h i s d z o g set)) wff (str all fresh))
		(theorem F lzwMadeAt ((I T P X U Y C L M N V R O J B class) (bound k h i s d z o g set)) (str "lz_madeFor I T P X U Y C L M N V R O J B -> " fresh) (all-of vars 'Lid))
		(theorem F lzwMadeI ((I T P X U Y C L M N V R O J B class) (bound k h i s d z o g set)) (str all fresh " -> lz_madeFor I T P X U Y C L M N V R O J B") 'Lid)
		(def F lz_mayGiveUp ((I T P X M B class) (dummy h set)) wff #"A. h skr_run I T P X h M (sxd_from1 mz) lzb_1 B")
		(theorem F lzwGivesUp ((I T P X M B class) (bound h set)) #"lz_mayGiveUp I T P X M B -> skr_run I T P X h M (sxd_from1 mz) lzb_1 B" (all-of '(h) 'Lid))
		(define starting #"(lz_begun U Y C L k h M N s d V z /\ skv_is g u2 (pr yo_any (yo_ofObj z)) -> skr_run I T P X h M g J B)")
		(theorem F lzwStartingI ((I T P X U Y C L M N V J B class) (bound k h s d z g set)) (str "A. k A. h A. s A. d A. z A. g " starting " -> lz_starting I T P X U Y C L M N V J B") 'Lid)
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))

		(define starts (str #"(((yb_bits u40 R /\ yb_bits u40 O) /\ ~ O = mz) /\ (skv_is P A (pr lz_anys2 J) /\ skv_is P u1 (pr (sxd_from1 mz) lzb_1))) /\ "
			#"(lz_madeFor I T P X U Y C L M N V R O J B /\ lz_mayGiveUp I T P X M B) -> lz_starting I T P X U Y C L M N V (lz_makeNew R O A) B"))
		(theorem F lzwNextStarts ((I T P X U Y C L M N V R O J B A class) (bound k h i s d z o g f set) (hR #"xSet R") (hO #"xSet O") (hA #"xSet A") (hJ #"xSet J")) starts
			`(Lsyl (!! lzwStartingI k h s d z g) ,(all-in '(k h s d z g)
				`(!! lz_makeNewRun o i f ,V hR hO hA hJ ,OBJ
					(iand ,(snd 'anr) (Lsyl ,(pth 'anl 'anl) anl))
					(Lsyl ,(pth 'anl 'anr) anl)
					(Lmpd (iand (iand ,(fst (at 2 1)) ,(fst 'anr)) ,(snd 'anr)) (Lsyl (!! lzwMadeAt k h i s d z o f) (Lsyl ,(pth 'anr 'anl) ,(up 2))))
					(Lsyl (!! lzwGivesUp h) (Lsyl ,(pth 'anr 'anr) anl))))))
		(theorem F pub lz_nextStarts ((I T P X U Y C L M N V R O J B A class) (hR #"xSet R") (hO #"xSet O") (hA #"xSet A") (hJ #"xSet J")) starts
			(named '(!! lzwNextStarts k h i s d z o g f hR hO hA hJ)))

		# -- The value of the new object

		(define obj "(yo_object yo_refKind R N S D)")
		(theorem F lzwSelf ((K H G R N S D class) (o set)) (str "lz_makingOf H G R N S D o -> skv_obj (yb_set K o " obj ") o R N S D")
			`(iand (Lsyl anl anr) (Lsyl skv_here (iand (La1i ,V) (Lsyl lzObjectSet ,(pth 'anr 'anl 'anr 'anr 'anr))))))
		(theorem F lzwSmallRep ((Y C K H G R N S D W E class) (o set) (hE #"xSet E") (hW #"xSet W"))
			(str #"lz_makingOf H G R N S D o /\ (mem_raw_loadRel D mz u8 W /\ lz_small Y E W) -> lz_rep Y C (yb_set K o " obj ") (yo_ofObj o) E")
			`(Lsyl (lz_smallIs ,OBJ hE hW) (iand (Lsyl lz_objectWord (iand (Lsyl lzwSelf anl) ,(fst 'anr))) ,(snd 'anr))))
		(theorem F lzwInC ((Y C H X P Z W E class)) #"Z = W -> (lz_slot H X P Z /\ lz_rep Y C H Z E <-> lz_slot H X P W /\ lz_rep Y C H W E)" (proof (by congr)))
		(theorem F lzwRepInI ((Y C H X P Z E class) (bound a set) (hZ #"xSet Z")) #"lz_slot H X P Z /\ lz_rep Y C H Z E -> E. a (lz_slot H X P a /\ lz_rep Y C H a E)"
			(put-as 'a 'hZ '(mpbird (Lsyl lzwInC anr) anl)))
		(theorem F lzwIn ((Y C H X P Z E class) (hZ #"xSet Z")) #"lz_slot H X P Z /\ lz_rep Y C H Z E -> lz_repIn Y C H X P E" (named '(!! lzwRepInI a hZ)))
		(theorem F lzwWordC ((H X W V class)) #"W = V -> (lz_word H X W <-> lz_word H X V)" (proof (by congr)))
		(define kind #"(W = lz_isPair /\ D = lm_pair E F \/ W = lz_isTyped /\ D = lp_typed E F)")
		(theorem F lzwKind ((Y C H X W D E F class) (hX #"xSet X") (hE #"xSet E") (hF #"xSet F"))
			(str kind #" /\ (lz_word H X W /\ (lz_repIn Y C H X mz E /\ lz_repIn Y C H X u1 F)) -> lz_rep Y C H X D")
			(let ((one (λ (rule) `(exp (mpbird (Lsyl lzzRepC ,(snd 'anr)) (Lsyl (,rule hX hE hF)
					(iand (mpbid (Lsyl lzwWordC ,(fst 'anr)) ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr))))))))
				`(Lmpd anl (eord ,(one 'lz_pairIs) ,(one 'lz_typedIs)))))
		(define slots "(yb_set (yb_set S mz x) u1 y)")
		(define two (str "(yb_set K o (yo_object yo_refKind u2 N " slots " A))"))
		(theorem F lzwTwoRep ((Y C K H G N S A W D E F class) (o x y set) (hE #"xSet E") (hF #"xSet F"))
			(str "((lz_makingOf H G u2 N " slots " A o /\\ lz_grows K " two ") /\\ (mem_raw_loadRel A mz u8 W /\\ " kind ")) /\\ (lz_rep Y C K x E /\\ lz_rep Y C K y F) -> "
				"lz_rep Y C " two " (yo_ofObj o) D")
			(let* ((self `(Lsyl lzwSelf ,(pth 'anl 'anl 'anl))) (grown (λ (side) `(Lmpd ,(pth 'anr side) (Lsyl lz_repKeep ,(pth 'anl 'anl 'anr)))))
					(slot (λ (n is side) `(Lsyl (lzwIn ,V) (iand (Lsyl lz_objectSlot (iand ,self (La1i (iani ,(bkM-lt n 2) ,is)))) ,(grown side))))))
				`(Lsyl (lzwKind ,OBJ hE hF) (iand ,(pth 'anl 'anr 'anr) (iand
					(Lsyl lz_objectWord (iand ,self ,(pth 'anl 'anr 'anl)))
					(iand ,(slot 0 `(ax_mp (iani ,(ne 0 1) (ax_mp (iani ,(num 0) ,V) skv_here)) skv_there) 'anl) ,(slot 1 `(ax_mp (iani ,(num 1) ,V) skv_here) 'anr)))))))
		(theorem F lzwHasC ((L I A X B Z class)) #"A = B /\ X = Z -> (pr A X e. L /\ paLT A I <-> pr B Z e. L /\ paLT B I)" (proof (by congr)))
		(theorem F lzwAtC ((Y C K S A X B Z class) (x set)) #"A = B /\ X = Z -> (skv_is S A x /\ lz_rep Y C K x X <-> skv_is S B x /\ lz_rep Y C K x Z)" (proof (by congr)))
		(theorem F lzwReadyAt ((Y C L K S I class) (bound i v x set)) #"lz_slotsReady Y C L K S I -> pr i v e. L /\ paLT i I -> E. x (skv_is S i x /\ lz_rep Y C K x v)" (all-of '(i v) 'Lid))
		(theorem F lzwHas ((Y C L K S I A X class) (bound x i v set) (hA #"xSet A") (hX #"xSet X"))
			#"lz_slotsReady Y C L K S I /\ (pr A X e. L /\ paLT A I) -> E. x (skv_is S A x /\ lz_rep Y C K x X)"
			`(!! opsUse i (La1i hA) (!! opsUse v (La1i hX) ,(map-ex '(x)
				`(Lmpd (mpbird (Lsyl lzwHasC (iand ,(at 2 1) ,(at 2 2))) ,(snd (up 2))) (Lsyl (!! lzwReadyAt i v x) ,(fst (up 2))))
				`(mpbid (Lsyl lzwAtC (iand ,(at 3 1) ,(at 3 2))) anr)))))

		# -- The bodies

		(define (number n) (pS (num 0) (num 0) (num 64) n))
		(define (place-set a v y j) (pS (num 5) (num 3) (number v) (pS (num 6) (pS (num 10) (num 7) (num a) (num 3) (num y)) j)))
		(define (take-set v j) (pS (num 5) (num 3) (number v) (pS (num 5) (num 4) (pS (num 10) (num 6) (num 2) (num 3)) j)))
		(define (bits n) `(La1i (ax_mp (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 64))) skxBits)))
		(define eight `(ax_mp ,(bkM-nat 8) lz_laidNone))
		(theorem F lzwFits () #"~ paLT u8 (pAdd mz u8)" (proof (by lia)))
		(define next #"(lz_starting I T P X U Y C L M N (ms V) J B /\ ((pNat V /\ yb_bits u40 V) /\ (paLT V N /\ lz_onlyAt L V D)))")
		# what the context of D facts says: 1 of the block's start, by its path, and the object NAME after the environments kept by KEPT
		(define (start d . path) (apply pth (cons (at d 1) path)))
		(define (object name d kept)
			(fold (λ (p c) `(Lsyl (,(if (= name 1) 'lzCarriesOne 'lzCarriesTwo) ,ANYOBJ) (iand ,c ,p))) (start d 'anr (if (= name 1) 'anl 'anr)) kept))
		(define (body-of put) `(Lsyl (!! lzwMadeI k h i s d z o g) ,(all-in vars put)))
		(define (put-word word-bits body go)
			`(!! lz_storeWordRun h1 d1 f1 ,V ,(num 0) hW ,body
				(iand (iand ,(start 1 'anr 'anl) ,(start 1 'anl 'anr)) (iand (La1i ,eight) (iand (iand ,(bits 0) ,word-bits) (La1i lzwFits))))
				,(note `(Lsyl lz_laidFirst (iand ,(pth 'anr 'anl 'anr) (Lsyl ,word-bits anl))) go)))
		(define (moved d making) `(Lsyl anr (Lsyl lz_moved (iand (Lsyl ,(pth 'lzbBegunE 'anl 'anl 'anr) ,(start d 'anl 'anl)) ,making))))

		(theorem F lzwMadeSmall ((I T P X U Y C L M N V J B D W class) (bound k h i s d z o g h1 d1 f1 h2 f2 set)
				(hV #"xSet V") (hJ #"xSet J") (hD #"xSet D") (hW #"xSet W"))
			(str next #" /\ (lz_small Y D W /\ yb_bits u40 W) -> lz_madeFor I T P X U Y C L M N V mz u8 (lz_storeWord mz W (lz_place u2 V u1 J)) B")
			(body-of (put-word (pth (up 1) 'anr 'anr) (place-set 2 'hV 1 'hJ)
				(let ((making (pth (at 3 2) 'anl 'anl)) (kept (list (snd (at 3 2)))))
					`(!! lz_fillNext h2 f2 ,V ,V hV hJ
						,(fst (up 3))
						(iand ,(start 3 'anl 'anl) (iand ,making (Lsyl lzZeroSlots ,(pth (at 3 2) 'anl 'anr 'anr))))
						(iand ,(object 1 3 kept) ,(object 2 3 kept))
						(Lsyl (lzwSmallRep hD hW) (iand ,making (iand ,(snd 'anr) ,(pth (up 3) 'anr 'anl)))))))))
		(theorem F pub lz_madeSmall ((I T P X U Y C L M N V J B E W class) (hV #"xSet V") (hJ #"xSet J") (hE #"xSet E") (hW #"xSet W"))
			(flat #"(lz_starting I T P X U Y C L M N (ms V) J B /\ ((pNat V /\ yb_bits u40 V) /\ (paLT V N /\ lz_onlyAt L V E))) /\ (lz_small Y E W /\ yb_bits u40 W) ->
				lz_madeFor I T P X U Y C L M N V mz u8 (lz_storeWord mz W (lz_place u2 V u1 J)) B")
			'(!! lzwMadeSmall k h i s d z o g h1 d1 f1 h2 f2 hV hJ hE hW))

		# the slot N of `rt`, by the constant that INFO says it has, then BODY with it as the name 4; D facts before it, STORE the last making
		(theorem F lzwUnder ((A I N class)) #"yb_bits u40 A /\ (paLT A I /\ paLT I N) -> paLT A N" `(Lmpd ,(snd 'anr) (Lmpd ,(fst 'anr) (Lsyl ordTrans ,(pth 'anl 'anr 'anl)))))
		(define two-info #"((W = lz_isPair /\ D = lm_pair E F \/ W = lz_isTyped /\ D = lp_typed E F) /\ yb_bits u40 W) /\ ((pr A E e. L /\ (paLT A V /\ yb_bits u40 A)) /\ (pr G F e. L /\ (paLT G V /\ yb_bits u40 G)))")
		(define two-goal #"lz_madeFor I T P X U Y C L M N V u2 u8 (lz_storeWord mz W (lz_take A (lz_place u1 mz u4 (lz_take G (lz_place u1 u1 u4 (lz_place u2 V u1 J)))))) B")
		(theorem F lzwMadeTwo ((I T P X U Y C L M N V J B W A E G F D class) (bound k h i s d z o g h1 d1 f1 f2 h2 f3 f4 h3 f5 h4 f6 x y i1 v1 set)
				(hV #"xSet V") (hJ #"xSet J") (hW #"xSet W") (hA #"xSet A") (hE #"xSet E") (hG #"xSet G") (hF #"xSet F"))
			(str next " /\\ (" two-info ") -> " two-goal)
			(let* ((last (place-set 2 'hV 1 'hJ)) (body4 (place-set 1 (num 1) 4 last)) (body3 (take-set 'hG body4)) (body2 (place-set 1 (num 0) 4 body3)) (body1 (take-set 'hA body2))
					# the facts: 1 the start, 2 the word stored, 3 what it is, 4 the first constant, 5 it is read, 6 stored, 7 to 9 so for the second
					(prem (λ (d . path) (apply pth (cons (up d) path)))) (info (λ (d side . path) (apply prem (append (list d 'anr 'anr side) path))))
					(making (λ (d) (cond ((< d 6) (pth (at d 2) 'anl 'anl)) ((< d 9) (fst (at d 6))) (else (fst (at d 9))))))
					(kept (λ (d) (map (λ (c) (pth (at d (car c)) (cdr c))) (filter (λ (c) (<= (car c) d)) '((2 . anr) (5 . anl) (6 . anr) (8 . anl) (9 . anr))))))
					(has (λ (d side var ha hx) `(Lsyl (!! lzwHas ,var i1 v1 ,ha ,hx) (iand (Lsyl ,(pth 'lzbBegunE 'anr 'anr) ,(start d 'anl 'anl)) (iand ,(info d side 'anl) ,(info d side 'anr 'anl))))))
					(take (λ (d side ha hx var f body go)
						`(!! lz_takeRun ,f ,V ,ha ,V ,body
							(iand (iand ,(object 2 d (kept d)) ,(moved d (making d)))
								(iand (iand ,(info d side 'anr 'anr) (Lsyl lzwUnder (iand ,(info d side 'anr 'anr) (iand ,(info d side 'anr 'anl) ,(prem d 'anl 'anr 'anr 'anl))))) ,(fst 'anr)))
							,go)))
					(place (λ (d n h f body go)
						`(!! lz_placeRun ,h ,f ,V ,(num 1) ,(num n) ,(num 4) ,V ,body
							(iand (iand ,(object 1 d (kept d)) ,(making d)) (iand (iand ,(bits n) (La1i ,(bkM-lt n 2))) (iand ,(snd 'anr) (La1i (iani ,(ne 4 3) ,(ne 1 3))))))
							,go)))
					(whole `(Lsyl (lz_wholeSet ,(num 1) ,V) (Lsyl (lz_wholeSet ,(num 0) ,V) (Lsyl lz_wholeNew (iand (La1i ,(bkM-nat 2)) ,(pth (at 9 2) 'anl 'anr 'anr))))))
					(state `(iand ,(start 9 'anl 'anl) (iand ,(making 9) ,whole))))
				(body-of (put-word (pth (up 1) 'anr 'anl 'anr) body1
					(uses '(x) (has 3 'anl 'x 'hA 'hE) (take 4 'anl 'hA 'hE 'x 'f2 body2 (place 5 0 'h2 'f3 body3
						(uses '(y) (has 6 'anr 'y 'hG 'hF) (take 7 'anr 'hG 'hF 'y 'f4 body4 (place 8 1 'h3 'f5 last
							`(!! lz_fillNext h4 f6 ,V ,V hV hJ
								,(prem 9 'anl) ,state
								(iand ,(object 1 9 (kept 9)) ,(object 2 9 (kept 9)))
								(Lsyl (lzwTwoRep hE hF) (iand
									(iand (iand ,(making 9) (Lsyl anr (Lsyl lz_begunMore ,state))) (iand ,(snd (at 9 3)) ,(prem 9 'anr 'anl 'anl)))
									(iand ,(snd (at 9 4)) ,(snd (at 9 7))))))))))))))))
		(theorem F pub lz_madeTwo ((I T P X U Y C L M N V J B W A E G F D class) (hV #"xSet V") (hJ #"xSet J") (hW #"xSet W") (hA #"xSet A") (hE #"xSet E")
				(hG #"xSet G") (hF #"xSet F"))
			(str next " /\\ (" two-info ") -> " two-goal)
			'(!! lzwMadeTwo k h i s d z o g h1 d1 f1 f2 h2 f3 f4 h3 f5 h4 f6 x y i1 v1 hV hJ hW hA hE hG hF))
		))
