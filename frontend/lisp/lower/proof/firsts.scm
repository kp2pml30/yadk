# The slots of `rt` are filled from the first on
(define-library (frontend lisp lower proof firsts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof strides) F) frontend/lisp/lower/proof/strides:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/firsts"))
		(import-unit F frontend/lisp/lower/proof/strides:F)
		(define V 'xSetS)
		(define OBJ (pS (num 1) V))

		(define vars '(k h s d z g))
		(define starting #"(lz_begun U Y C L k h M N s d V z /\ skv_is g u2 (pr yo_any (yo_ofObj z)) -> skr_run I T P X h M g J B)")
		(def F lz_starting ((I T P X U Y C L M N V J B class) (dummy k h s d z g set)) wff (str "A. k A. h A. s A. d A. z A. g " starting))
		(theorem F lzzAt ((I T P X U Y C L M N V J B class) (bound k h s d z g set)) (str "lz_starting I T P X U Y C L M N V J B -> " starting) (all-of vars 'Lid))
		(theorem F lzzBegunC ((U Y C L K H M N S D V K1 H1 S1 D1 G G1 class) (y z set))
			(flat #"((K = K1 /\ H = H1) /\ (S = S1 /\ D = D1)) /\ (y = z /\ G = G1) ->
				(lz_begun U Y C L K H M N S D V y /\ skv_is G u2 (pr yo_any (yo_ofObj y)) <-> lz_begun U Y C L K1 H1 M N S1 D1 V z /\ skv_is G1 u2 (pr yo_any (yo_ofObj z)))")
			(proof (by congr)))
		(theorem F lzzSets ((U Y C L K H M N S D V class) (z set)) #"lz_begun U Y C L K H M N S D V z -> xSet S /\ xSet D"
			(pth 'lzbBegunE 'anl 'anl 'anr 'anr 'anl 'anr 'anr))
		(define starts (str "lz_starting I T P X U Y C L M N V J B -> "
			"lz_begun U Y C L K H M N S D V z /\\ (skv_is G u2 (pr yo_any (yo_ofObj z)) /\\ xSet K) -> skr_run I T P X H M G J B"))
		(theorem F lzzStartingAt ((I T P X U Y C L M N V J B K H S D G class) (z set) (bound k h s d y g set) (hG #"xSet G")) starts
			`(exp (skr_sets
				(!! opsUse k ,(pth 'anl 'anr 'anr 'anr) (!! opsUse h ,(pth (up 1) 'anr 'anl)
					(!! opsUse s (Lsyl anl (Lsyl lzzSets ,(pth (up 2) 'anl 'anr 'anl))) (!! opsUse d (Lsyl anr (Lsyl lzzSets ,(pth (up 3) 'anl 'anr 'anl)))
						(!! opsUse y (La1i ,V) (!! opsUse g (La1i hG)
							(mpbid (Lsyl lzRunSame (iand ,(at 6 2) anr))
								(Lmpd
									(mpbird (Lsyl lzzBegunC (iand (iand (iand ,(at 6 1) ,(at 6 2)) (iand ,(at 6 3) ,(at 6 4))) (iand ,(at 6 5) anr)))
										(iand ,(pth (up 6) 'anl 'anr 'anl) ,(pth (up 6) 'anl 'anr 'anr 'anl)))
									(Lsyl (!! lzzAt k h s d y g) ,(pth (up 6) 'anl 'anl)))))))))))))
		(theorem F pub lz_startingAt ((I T P X U Y C L M N V J B K H S D G class) (z set) (hG #"xSet G")) starts (named '(!! lzzStartingAt k h s d y g hG)))

		(def F lz_onlyAt ((L V E class) (dummy v set)) wff #"A. v (pr V v e. L -> v = E)")
		(theorem F lzzOnly ((L V E class) (bound v set)) #"lz_onlyAt L V E -> pr V v e. L -> v = E" (all-of '(v) 'Lid))
		(theorem F lzzRepC ((Y C H X V W class)) #"V = W -> (lz_rep Y C H X V <-> lz_rep Y C H X W)" (proof (by congr)))
		(theorem F lzzNext ((L V E Y C K X class) (bound v set)) #"lz_onlyAt L V E /\ lz_rep Y C K X E -> A. v (pr V v e. L -> lz_rep Y C K X v)"
			`(!! iald v (exp (mpbird (Lsyl lzzRepC (Lmpd anr (Lsyl (!! lzzOnly v) ,(fst 'anl)))) ,(snd 'anl)))))
		(theorem F lzzMaking ((U Y C L K H M N S D V class) (z set)) #"lz_begun U Y C L K H M N S D V z -> lz_makingOf K H N u8 S D z"
			(pth 'lzbBegunE 'anl 'anl 'anr))
		(theorem F pub lz_fillNext ((Q wff) (I T P X U Y C L M N J B V K H G S D R O W A F E class) (o z set) (bound h f set)
				(hK #"xSet K") (hF #"xSet F") (hV #"xSet V") (hJ #"xSet J")
				(is #"Q -> lz_starting I T P X U Y C L M N (ms V) J B /\ ((pNat V /\ yb_bits u40 V) /\ (paLT V N /\ lz_onlyAt L V E))")
				(st #"Q -> lz_begun U Y C L K H M N S D V z /\ (lz_makingOf H G R O W A o /\ lz_whole R O W A)")
				(en #"Q -> skv_is F u1 (pr yo_any (yo_ofObj o)) /\ skv_is F u2 (pr yo_any (yo_ofObj z))")
				(re #"Q -> lz_rep Y C (yb_set K o (yo_object yo_refKind R O W A)) (yo_ofObj o) E"))
			#"Q -> skr_run I T P X G M F (lz_place u2 V u1 J) B"
			(let ((more '(Lsyl anl (Lsyl lz_begunMore st))) (grown `(Lsyl skvSetSet (iand (La1i hK) (iand (La1i ,V) (Lsyl lzObjectSet (Lsyl ,(pth 'st 'anr 'anl 'anr 'anl 'anr 'anr 'anr) anl)))))))
				`(!! lz_placeRun h f hF ,(num 2) hV ,(num 1) ,OBJ hJ
					(iand (iand (Lsyl anr en) (Lsyl lzzMaking ,more))
						(iand (iand ,(pth 'is 'anr 'anl 'anr) ,(pth 'is 'anr 'anr 'anl)) (iand (Lsyl anl en) (La1i (iani ,(ne 1 3) ,(ne 2 3))))))
					(Lmpd
						(iand
							(Lsyl (!! lz_begunPut v) (iand
								(iand (Lsyl ,more anl) (iand (Lsyl ,(pth 'is 'anr 'anl 'anl) anl) (La1i ,OBJ)))
								(iand (Lsyl (!! lzzNext v) (iand (Lsyl ,(pth 'is 'anr 'anr 'anr) anl) (Lsyl re anl))) ,(fst 'anr))))
							(iand (Lsyl (lzCarriesTwo ,(pS ANY OBJ)) (iand ,(snd 'anr) (Lsyl (Lsyl anr en) anl))) ,grown))
						(Lsyl (lz_startingAt ,V) (Lsyl ,(fst 'is) anl))))))
		))
