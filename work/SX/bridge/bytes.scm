# Bytes: SX octet lists `(List Nat)` decoded to R1.2.1's byte strings (`seq_cons` chains ending in `bytes_empty`),
# `bytes_cat` laws, the decoded `append`, lookup as `bk_nth` of the `ir_pair` chain, and flattening of old
# `bytes_cat` trees
(define-library (SX bridge bytes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge bridge) F) SX/bridge/bridge:))
	(export F)
	(begin
		(define F (unit "SX/bridge/bytes"))
		(import-unit F SX/bridge/bridge:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(theorem F pub sxb_seqN ((S N M V class)) #"N = M -> (seq_of S N V <-> seq_of S M V)"
			(with-dummies (t c)
				(lets ((wb '(aneq2d @ !! exeqd p @ aneq2d Teqeq2)))
					`(aneqd (aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d ,wb)) (!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d ,wb))
						biidd))))
		# the decoder: a cons is `seq_cons` where that is a set, else `mz` (never on typed values)
		(def F sxb_scG ((A D class)) class #"ws_if (ws_isSet (seq_cons A D)) (seq_cons A D) mz")
		(theorem F sxb_scGEq ((A D C E class)) #"A = C -> D = E -> sxb_scG A D = sxb_scG C E"
			(lets ((e '(sylc ws_consEq2 anl anr)))
				`(exp @ sxn_syl3 ws_ifEq (ibid (Lsyl sxb_setEq ,e) (Lsyl sxb_setEq ,(sym e))) ,e ,refl)))
		(theorem F sxb_scGSet ((A D class)) #"ws_isSet (sxb_scG A D)"
			'(cases (sylc sxb_setEq (Lsyl Teqcom ws_ifT) Lid) (sylc sxb_setEq (Lsyl Teqcom ws_ifF) (La1i sx_nilSet))))
		(def F sxb_byK ((dummy a d set)) class #"sxb_fn2 a d (sxb_scG a d)")
		(def F sxb_bytes ((X class)) class #"sxb_lst sym_Nil sxb_natE sxb_byK bytes_empty X")
		(theorem F pub sxb_bytesEq ((X Y class)) #"X = Y -> sxb_bytes X = sxb_bytes Y" 'sxb_spEq)
		(theorem F sxb_byKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxb_byK (ws_pr A D) = sxb_scG A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc sxb_scGEq anl anr)) anl anr (La1i sxb_scGSet))))
		(theorem F sxb_byKs ((bound a d set)) #"ws_isSet (sxb_ap sxb_byK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxb_byKAt Lid (La1i ws_setSet))) (La1i sxb_scGSet)))
		(theorem F pub sxb_bytesNil () #"sxb_bytes sx_Nil = bytes_empty"
			'(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxb_elT ((T H class) (bound a set) (hT #"a ec. T -> sx_isNat a")) #"H e. T -> sx_isNat H"
			'(Lsyl (!! eex a @ mpbid (Lsyl sx_indCong anl) (Lsyl hT anr)) (bi1i (!! df_clel a))))
		(theorem F pub sxb_elV ((T V H class) (bound a set) (hV #"a ec. T -> natv a e. V")) #"H e. T -> natv H e. V"
			'(Lsyl (!! eex a @ mpbid (Lsyl sxb_elEq (Lsyl natvEq anl)) (Lsyl hV anr)) (bi1i (!! df_clel a))))
		(theorem F sxb_byE ((T class) (bound a set) (hT #"a ec. T -> sx_isNat a")) #"a ec. T -> ws_isSet (sxb_ap sxb_natE a)"
			'(Lsyl (sylc sxb_setEq (Lsyl Teqcom sxb_natEAt) (Lsyl ws_natSet natvNat)) hT))
		(theorem F sxb_bytesConsG ((T H L class) (bound i y z b a c d set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> sxb_bytes (sx_Cons H L) = sxb_scG (natv H) (sxb_bytes L)"
			(lets ((hE '(!! sxb_byE a hT))
					(lc `(!! sxb_lstCons i y z b a c d ,hE sxb_byKs sx_nilSet))
					(setV `(Lsyl (!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d ,hE sxb_byKs) sx_nilSet) anr)))
				`(exp ,(tr `(Lmpd anr (Lmpd anl (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet)) (La1i ,lc)))))
					`(sylc sxb_byKAt (Lsyl (sxb_apSet1T ,hE) anl) ,setV)
					`(sylc sxb_scGEq (Lsyl sxb_natEAt (Lsyl (!! sxb_elT a hT) anl)) ,refl)))))
		# a typed list decodes to a sequence of its length, the elements in `V`
		(def F sxbr_ok ((V X class)) wff #"seq_of (sxb_bytes X) (ws_len (sxb_bytes X)) V")
		(theorem F sxbr_okCong ((V X Y class)) #"X = Y -> (sxbr_ok V X <-> sxbr_ok V Y)"
			'(bitrd (Lsyl seq_ofCong sxb_bytesEq) (Lsyl sxb_seqN (Lsyl ws_lenEq sxb_bytesEq))))
		(theorem F sxbr_okPAt ((V class) (t set) (bound w set)) #"t ec. {w | sxbr_ok V w} <-> sxbr_ok V t"
			'(!! mBeta w @ Lsyl sxbr_okCong (bi2i mSetEq)))
		(theorem F sxbr_okNil ((V class)) #"sxbr_ok V sx_Nil"
			'(mpbir (ax_mp (mEqTr (ax_mp sxb_bytesNil ws_lenEq) ws_lenEmpty) sxb_seqN)
				(mpbir (ax_mp sxb_bytesNil seq_ofCong) seq_emptySeq)))
		(define consG '(sylc (!! sxb_bytesConsG i y z b a c d hT) an3l anllr))
		(define consSq '(sylc ws_consSeq anlr anr))
		(theorem F sxbr_okConsEq ((T V H L class) (bound i y z b a c d set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> natv H e. V -> sxbr_ok V L -> sxb_bytes (sx_Cons H L) = seq_cons (natv H) (sxb_bytes L)"
			`(exp @ exp @ exp @ mEqTrd ,consG (Lsyl ws_ifT (Lsyl ws_seqSet ,consSq))))
		(theorem F sxbr_okCons ((T V H L class) (bound i y z b a c d set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> natv H e. V -> sxbr_ok V L -> sxbr_ok V (sx_Cons H L)"
			(lets ((s1 `(mpbird (Lsyl seq_ofCong (imp @ imp @ imp @ !! sxbr_okConsEq i y z b a c d hT)) ,consSq)))
				`(exp @ exp @ exp @ mpbird (Lsyl sxb_seqN (Lsyl ws_lenOf ,s1)) ,s1)))
		(theorem F pub sxb_bytesSeq ((T V X class) (bound i y z b a c d x l w v set)
				(hT #"a ec. T -> sx_isNat a") (hV #"a ec. T -> natv a e. V"))
			#"sx_isList T X -> seq_of (sxb_bytes X) (ws_len (sxb_bytes X)) V"
			(lets ((okl '(Lsyl (bi1i (!! sxbr_okPAt w)) anr))
					(okc `(Lmpd ,okl (Lmpd (Lsyl (!! sxb_elV a hV) (Lsyl sx_elOf anll)) (sylc (!! sxbr_okCons i y z b a c d hT) (Lsyl sx_elOf anll) anlr))))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))))
				`(Lsyl (!! sx_abE w v sxbr_okCong) @ !! sx_isListInd x l
					(ax_mp sxbr_okNil (ax_mp sx_Nil_set (!! sx_abI w v sxbr_okCong)))
					(exp @ exp @ sylc (!! sx_abI w v sxbr_okCong) ,set ,okc))))
		(theorem F sxb_univV ((T class) (bound a set) (hT #"a ec. T -> sx_isNat a")) #"a ec. T -> natv a e. seq_univ"
			'(Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat hT))))
		(define univ '(!! sxb_bytesSeq i y z b a c d x l w v hT (!! sxb_univV a hT)))
		(theorem F pub sxb_bytesCons ((T H L class) (bound i y z b a c d x l w v set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> sxb_bytes (sx_Cons H L) = seq_cons (natv H) (sxb_bytes L)"
			`(exp @ Lmpd (Lsyl ,univ anr) @ Lmpd (Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat (Lsyl (!! sxb_elT a hT) anl))))
				(sylc (!! sxbr_okConsEq i y z b a c d hT) anl anr)))
		(theorem F pub sxb_bytesSet ((T X class) (bound i y z b a c d x l w v set) (hT #"a ec. T -> sx_isNat a"))
			#"sx_isList T X -> ws_isSet (sxb_bytes X)"
			`(Lsyl ws_seqSet ,univ))
		(theorem F pub sxb_bytesLenNil () #"ws_len (sxb_bytes sx_Nil) = mz" '(mEqTr (ax_mp sxb_bytesNil ws_lenEq) ws_lenEmpty))
		(theorem F pub sxb_bytesLen ((T H L class) (bound i y z b a c d x l w v set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> ws_len (sxb_bytes (sx_Cons H L)) = ms (ws_len (sxb_bytes L))"
			`(exp @ mEqTrd (Lsyl ws_lenEq (sylc (!! sxb_bytesCons i y z b a c d x l w v hT) anl anr))
				(Lsyl ws_lenOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat (Lsyl (!! sxb_elT a hT) anl))))
					(Lsyl ,univ anr)))))
		# the SX type `(List Nat)`
		(theorem F pub sxb_natTE ((bound a set)) #"a ec. sxt_Nat -> sx_isNat a" '(Lsyl sx_isNat_elE sx_elOf))
		(theorem F pub sxb_bytesNCons ((H L class) (bound i y z b a c d x l w v set))
			#"sx_isNat H -> sx_isList sxt_Nat L -> sxb_bytes (sx_Cons H L) = seq_cons (natv H) (sxb_bytes L)"
			'(Lsyl (!! sxb_bytesCons i y z b a c d x l w v sxb_natTE) sx_isNat_el))))
