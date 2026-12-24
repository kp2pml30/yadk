# Which op a datum without parts to push is, by its head: a quoted datum, a name with a place, a primitive or itself
(define-library (frontend lisp push simple)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend lisp push places) mp* head-ne in-class)
		(prefix (only (frontend lisp push leaves) F) frontend/lisp/push/leaves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/simple"))
		(import-unit F frontend/lisp/push/leaves:F)
		(define (never p q) `(sylc absurd ,p ,q))
		(define (head-of is) (tr `(Lsyl sx_headEq ,is) '(La1i sx_headNode)))
		# HEAD proves that a head is NAME, so it is no TO
		(define (other head name to) `(Lsyl inot (exp ,(never `(La1i ,(sx-sym-ne name to)) (tr (sym (down head)) 'anr)))))
		(define (some-is p) `(Lsyl sx_Some_inj1 ,p))

		# -- Words, places and data by their heads
		(theorem F lwsQuoteWord ((X class)) #"sx_isLWord X /\ sx_head X = sym_lwQuote -> X = sx_lwQuote"
			(apply open
				(cons '(Lsyl sx_isLWordInv anl)
					(map (λ (name) (list '() (if (eq? name 'lwQuote) 'anr (never `(La1i ,(sx-sym-ne name 'lwQuote)) (tr (sym (head-of 'anr)) (down 'anr))))))
						'(lwNone lwQuote lwIf lwLambda lwLetrec lwDefine lwRecord)))))
		(def F local lwsAt ((P class)) wff #"sx_head P = sym_lpAt -> P = sx_lpAt (sx_arg1 P) (sx_arg2 P)")
		(theorem F lwsAtC ((P Q class)) #"P = Q -> (lwsAt P <-> lwsAt Q)" (proof (by congr)))
		(theorem F lwsAtAll ((P class)) #"sx_isLPlace P -> lwsAt P"
			`(Lsyl (!! sx_abE u v lwsAtC)
				(!! sx_isLPlaceInd a b
					,(in-class 'lwsAtC 'sx_lpNone_set (never `(La1i ,(sx-sym-ne 'lpNone 'lpAt)) (tr (sym '(La1i sx_headNode)) 'Lid)))
					(La1i (La1i ,(in-class 'lwsAtC '(ax_mp ws_setSet (ax_mp ws_setSet sx_lpAt_set)) `(La1i (ax_mp tru ,(sym '(sylc sx_lpAt_eq (La1i sx_arg1Node) (La1i sx_arg2Node)))))))))))
		(theorem F lwsPair ((D class))
			#"sx_isLDatum D /\ sx_head D = sym_ldPair -> D = sx_ldPair (sx_arg1 D) (sx_arg2 D) /\ (sx_isLDatum (sx_arg1 D) /\ sx_isLDatum (sx_arg2 D))"
			`(Lmpd anr ,(fst (snd '(Lsyl lwnWholeAll anl)))))
		(theorem F lwsPairIs ((D class)) #"sx_isLDatum D /\ sx_head D = sym_ldPair -> lpd_datum D = lm_pair (lpd_datum (sx_arg1 D)) (lpd_datum (sx_arg2 D))"
			(tr `(Lsyl lwkDatumC ,(fst 'lwsPair)) (mp* 'lpd_datumPair (fst (snd 'lwsPair)) (snd (snd 'lwsPair)))))
		(theorem F lwsNilIs ((D class)) #"sx_isLDatum D /\ sx_head D = sym_ldNil -> lpd_datum D = lm_nil"
			(tr `(Lsyl lwkDatumC (Lmpd anr ,(fst '(Lsyl lwnWholeAll anl)))) '(La1i lpd_datumNil)))

		(def F local lwsGiven ((D S G O class)) wff #"((sx_isLDatum D /\ lwiScope S) /\ sx_isNat G) /\ (lps_simple__p D = sx_True /\ lps_simple D S G = sx_Some O)")
		(define datum (fst (fst (fst 'anl))))
		(define op-is (snd (snd 'anl)))

		# -- A quoted datum
		(theorem F lwsPairOp ((D S G O class))
			#"lps_simple D S G = sx_Some O /\ sx_head D = sym_ldPair -> (sx_head (sx_arg2 D) = sym_ldPair /\ sx_head (sx_arg2 (sx_arg2 D)) = sym_ldNil) /\ sx_loConst (sx_lvDatum (sx_arg1 (sx_arg2 D))) = O"
			(cases* '(La1i em)
				`(iand ,(snd 'anr) ,(some-is (tr (sym '(Lsyl ws_ifT anr)) (down 'anl))))
				(never '(La1i lwiNoSome) (tr (sym (tr '(Lsyl ws_ifF anr) `(Lsyl ws_ifT ,(down 'anr)))) (down 'anl)))))
		(theorem F lwsPairWord ((D class)) #"lps_simple__p D = sx_True /\ sx_head D = sym_ldPair -> sx_head (lps_word (sx_arg1 D)) = sym_lwQuote"
			`(Lsyl anl (Lsyl (lwnIf ,(head-ne 'False 'True)) ,(tr (sym '(Lsyl ws_ifT anr)) 'anl))))
		(def F local lwsQuoted ((D O A X class)) wff #"(sx_isLDatum X /\ O = sx_loConst (sx_lvDatum X)) /\ (lpd_datum A = lr_quote /\ lpd_datum D = lp_two (lpd_datum A) (lpd_datum X))")
		(theorem F lwsPairQuoted ((D S G O class)) #"lwsGiven D S G O /\ sx_head D = sym_ldPair -> lwsQuoted D O (sx_arg1 D) (sx_arg1 (sx_arg2 D))"
			(let* ((form `(Lsyl lwsPairOp (iand ,op-is anr))) (here `(iand ,datum anr)) (parts (snd `(Lsyl lwsPair ,here)))
					(rest `(iand ,(snd parts) ,(fst (fst form)))) (behind (snd `(Lsyl lwsPair ,rest))) (second (λ (p) `(Lsyl xEq2 (Lsyl xEq2 ,p)))))
				`(iand
					(iand ,(fst behind) ,(sym (snd form)))
					(iand
						(mpbid ,(fst (fst (snd `(Lsyl lwkWords ,(fst parts)))))
							(Lsyl lwsQuoteWord (iand (Lsyl lps_wordTy ,(fst parts)) (Lsyl lwsPairWord (iand ,(fst (snd 'anl)) anr)))))
						,(tr `(Lsyl lwsPairIs ,here) (second (tr `(Lsyl lwsPairIs ,rest) (second `(Lsyl lwsNilIs (iand ,(snd behind) ,(snd (fst form))))))))))))

		# -- A name: P is its place, and X its number among the primitives
		(theorem F lwsNotPair ((D class)) #"sx_head D = sym_ldSym -> ~ sx_head D = sym_ldPair" (other 'Lid 'ldSym 'ldPair))
		(def F local lwsNameIf ((P X G class)) class
			#"ws_if (sx_head P = sym_lpAt) (sx_Some (sx_loVar G (sx_arg1 P) (sx_arg2 P))) (ws_if (sx_head X = sym_Some) (sx_Some (sx_loConst (sx_lvPrim (sx_arg1 X)))) sx_None)")
		(theorem F lwsSymOp ((D S G O class))
			#"lps_simple D S G = sx_Some O /\ sx_head D = sym_ldSym -> sx_head (lps_word D) = sym_lwNone /\ lwsNameIf (lps_place (sx_arg1 D) S sx_Z) (lps_index (sx_arg1 D) lps_globals sx_Z) G = sx_Some O"
			(let ((no '(Lsyl lwsNotPair anr)))
				`(Lsyl (lwnIf lwiNoSome) ,(tr (sym (tr `(Lsyl ws_ifF (Lsyl (ax_mp anl con3) ,no)) (tr `(Lsyl ws_ifF ,no) '(Lsyl ws_ifT anr)))) 'anl))))
		(def F local lwsPlaced ((P G O I J class)) wff #"(P = sx_lpAt I J /\ (sx_isNat I /\ sx_isNat J)) /\ O = sx_loVar G I J")
		(def F local lwsPrim ((P X O J class)) wff #"P = sx_lpNone /\ ((X = sx_Some J /\ sx_isNat J) /\ O = sx_loConst (sx_lvPrim J))")
		(theorem F lwsNameOp ((P X G O class))
			#"(sx_isLPlace P /\ lwiPartOf sxt_Nat X) /\ lwsNameIf P X G = sx_Some O -> lwsPlaced P G O (sx_arg1 P) (sx_arg2 P) \/ lwsPrim P X O (sx_arg1 X)"
			(cases* `(Lsyl sx_isLPlaceInv ,(fst 'anl))
				(let ((prim `(Lsyl (lwnIf lwiNoSome) ,(tr (sym `(Lsyl ws_ifF ,(other (head-of 'anr) 'lpNone 'lpAt))) (down 'anr)))))
					`(orrd (iand anr ,(cases* (down (snd 'anl))
						(never `(La1i ,(sx-sym-ne 'None 'Some)) (tr (sym (head-of 'anr)) (down (fst prim))))
						`(iand (iand ,(fst 'anr) (Lsyl sx_isNat_elE ,(snd 'anr))) ,(sym (some-is (down (snd prim)))))))))
				`(orld (iand
					(iand (Lmpd ,(fst 'anr) (Lsyl lwsAtAll ,(down (fst 'anl)))) ,(snd 'anr))
					,(sym (some-is (tr (sym `(Lsyl ws_ifT ,(fst 'anr))) (down 'anr))))))))
		(def F local lwsNamed ((D S G O W class)) wff
			#"(lpd_datum D = lp_sym (lpd_chars W) /\ (lwiWord W /\ lwnFree W)) /\ (lwsPlaced (lps_place W S sx_Z) G O (sx_arg1 (lps_place W S sx_Z)) (sx_arg2 (lps_place W S sx_Z)) \/ lwsPrim (lps_place W S sx_Z) (lps_index W lps_globals sx_Z) O (sx_arg1 (lps_index W lps_globals sx_Z)))")
		(theorem F lwsSymNamed ((D S G O class)) #"lwsGiven D S G O /\ sx_head D = sym_ldSym -> lwsNamed D S G O (sx_arg1 D)"
			(let* ((whole `(Lmpd anr ,(snd (snd `(Lsyl lwnWholeAll ,datum))))) (word (snd whole)) (op `(Lsyl lwsSymOp (iand ,op-is anr))))
				`(iand
					(iand ,(tr `(Lsyl lwkDatumC ,(fst whole)) `(Lsyl lpd_datumSym ,word))
						(iand ,word ,(tr `(Lsyl sx_headEq (Lsyl lps_wordEq ,(sym (fst whole)))) (fst op))))
					(Lsyl lwsNameOp (iand
						(iand ,(mp* 'lps_placeTy word (snd (fst (fst 'anl))) '(La1i sx_isNat_Z)) (Lsyl lwiIndexCases (iand ,word (La1i lps_globalsTy))))
						,(snd op))))))

		# -- Any other datum
		(theorem F lwsOther ((D S G O class)) #"lps_simple D S G = sx_Some O /\ (~ sx_head D = sym_ldPair /\ ~ sx_head D = sym_ldSym) -> O = sx_loConst (sx_lvDatum D)"
			(sym (some-is
				(tr (sym (tr `(Lsyl ws_ifF (Lsyl (ax_mp anl con3) ,(fst 'anr))) (tr `(Lsyl ws_ifF ,(fst 'anr)) `(Lsyl ws_ifF ,(snd 'anr))))) 'anl))))))
