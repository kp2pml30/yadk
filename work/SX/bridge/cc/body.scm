# Block bodies: the SX `c_bk_body L J` of the block list `L` to R3.1.3's `bk_body` of its decoding, by induction on
# `L` over all `J`; `hS` gives sized blocks, `hG` the code-value decoding graph sets on `T`, `hP` carries `nat_pred`'s
# homomorphism. On the decoders' `SX/cc/export` (`cc/eqs` and `nat/arith` are on `SX/cc/full`, which clashes with it),
# so the case equations of `c_bk_opt_blocks`, `c_irl_nth_or` are `cc/eqs`' again, local
(define-library (SX bridge cc body)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX bridge nat eqs) sxn-case)
		(prefix (only (SX bridge cc walk) F) SX/bridge/cc/walk:)
		(prefix (only (SX bridge cc nat) F) SX/bridge/cc/nat:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/body"))
		(import-unit F SX/bridge/cc/walk:F)
		(import-unit F SX/bridge/cc/nat:F)
		(define (c . xs) (λ (env) (apply sxn-case (append (cons env xs) (list '() #t)))))
		(define (is X s) (list 'wceq (list 'sx_head X) (list s)))
		(define (isnt X s) (list 'wn (is X s)))
		(define l3 '((ws_isSet L) (ws_isSet N) (ws_isSet D) (sx_sized L)))
		(generate F
			(λ (env m)
				(map (λ (c) (cons 'local (cdr (c env))))
					(list
						(c 'sxbb_eBlocksNil 'c_bk_opt_blocks '(X) (list '(ws_isSet X) '(sx_sized X) (is 'X 'sym_nil)) '(sx_nil))
						(c 'sxbb_eBlocksPair 'c_bk_opt_blocks '(X) (list '(ws_isSet X) '(sx_sized X) (isnt 'X 'sym_nil))
							'(sx_pair (sx_Some (sx_arg1 X)) (c_bk_opt_blocks (sx_arg2 X))))
						(c 'sxbb_eIrlNil 'c_irl_nth_or '(L N D) (append l3 (list (is 'L 'sym_nil))) 'D)
						(c 'sxbb_eIrlZ 'c_irl_nth_or '(L N D) (append l3 (list (isnt 'L 'sym_nil) (is 'N 'sym_Z))) '(sx_arg1 L))
						(c 'sxbb_eIrlS 'c_irl_nth_or '(L N D) (append l3 (list (isnt 'L 'sym_nil) (isnt 'N 'sym_Z)))
							'(c_irl_nth_or (sx_arg2 L) (nat_pred N) D))))))
		(define (Q L J)
			(string-append "sxbb_R T K (bk_at (sxb_gl (sxb_blkG K) " L ") (natv " J ")) (c_bk_at " L " " J ")"))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define cz1 '(La1i ir_czIsSet))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (app thm . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,thm) ps))
		(define (mpl thm hs) (fold (λ (acc h) `(ax_mp ,h ,acc)) thm hs))
		# premise `i` of `n` in the context `exp` makes of `n` premises
		(define (pj n i) (cond ((= n 1) 'Lid) ((= i n) 'anr) (else `(Lsyl ,(pj (- n 1) i) anl))))
		(define (wrap n body) (if (= n 1) body `(exp ,(wrap (- n 1) body))))
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		(define (node h n) `(La1i ,(mpl (string->symbol (string-append "sx_" (symbol->string h) "_set")) (rep 'ws_setSet n))))
		# sethood of a decoded `IrList Ty`
		(theorem F sxbb_iltCg ((X Y class)) #"X = Y -> (sx_isc_IrList__c_Ty X <-> sx_isc_IrList__c_Ty Y)"
			`(aneqd sx_indCong (oreqd ,(hq 'Lid) ,(hq 'Lid))))
		(theorem F sxbb_iltT ((X class)) #"sx_isc_IrList sxt_c_Ty X -> sx_isc_IrList__c_Ty X"
			(lets ((e (hq '(bi2i mSetEq)))
					(ty `(Lsyl (bi1i (!! mBeta x (aneqd (Lsyl sx_indCong (bi2i mSetEq)) (oreqd (oreqd (oreqd ,e ,e) ,e) ,e)))) anll))
					(ih '(Lsyl (bi1i (!! mBeta x (Lsyl sxbb_iltCg (bi2i mSetEq)))) anr)))
				`(Lsyl (!! sx_abE x v sxbb_iltCg) (!! sx_isc_IrListInd a b
					(ax_mp sx_isc_IrList__c_Ty_nil (ax_mp sx_nil_set (!! sx_abI x v sxbb_iltCg)))
					(exp @ exp @ sylc (!! sx_abI x v sxbb_iltCg) ,(node 'pair 2) (sylc sx_isc_IrList__c_Ty_pair ,ty ,ih))))))
		(theorem F sxbb_tylSet ((X class)) #"sx_isc_IrList sxt_c_Ty X -> ws_isSet (sxb_ty X)" '(Lsyl sxb_tySet (Lsyl anl sxbb_iltT)))
		# old side: `bk_at` by `bk_nth`, `bk_snd` of the empty set
		(theorem F sxbb_atCg ((L M J class)) #"L = M -> bk_at L J = bk_at M J"
			'(!! mAbsCond z @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq2d sxb_nthEq))
		(theorem F sxbb_atCgJ ((L J M class)) #"J = M -> bk_at L J = bk_at L M"
			'(!! mAbsCond z @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq1d Teqeq2))
		(theorem F sxbb_atNo ((L J class) (bound x set)) #"~ E. x bk_nth L J x -> bk_at L J = mz"
			'(!! iald w @ binthd
				(mtbird (La1i (!! mBeta z (!! exeqd j (!! exeqd x (aneq2d elemEq)))))
					(ax_mp (!! eex j (!! eximi x (mpbid (Lsyl bkS_LnthCongJ anll) anlr))) con3))
				(La1i mNoBits)))
		(theorem F sxbb_atNil ((J class)) #"bk_at cz J = mz"
			'(ax_mp (ax_mp ir_czIsSet (!! nexd x (La1i sxb_nthNil))) sxbb_atNo))
		(theorem F sxbb_at0 ((A R class)) #"ir_isSet A -> ir_isSet R -> bk_at (ir_pair A R) mz = A"
			'(exp @ !! opsUse a (Lsyl (!! sxb_setE a) anl) @
				mEqTrd (Lsyl bkS_nthAt (mpbird (sylc sxb_nthZ anll anlr) anr)) anr))
		(theorem F sxbb_atS ((A R N class)) #"ir_isSet A -> ir_isSet R -> pNat N -> bk_at (ir_pair A R) (ms N) = bk_at R N"
			(lets ((nth '(sxn_syl3 sxb_nthS (Lsyl anll anl) (Lsyl anlr anl) (Lsyl anr anl))))
				`(exp @ exp @ casesd
					(Lcom12 @ !! eex x @ Lcom12 @ exp @
						mEqTrd (Lsyl bkS_nthAt (mpbird ,nth anr)) ,(sym '(Lsyl bkS_nthAt anr)))
					(exp @ mEqTrd (Lsyl sxbb_atNo (mtbird (Lsyl (!! exeqd x (sxn_syl3 sxb_nthS anll anlr anr)) anl) anr)) ,(sym '(Lsyl sxbb_atNo anr))))))
		(define zero-pf
			(lets ((e1 '(Lsyl (bi2i ir_emptyCz) anll))
					(e2 '(Lsyl (!! bkS_LexPairNE a b) (Lsyl (!! iex a) (Lsyl (!! iex b) anlr))))
					(ne `(ax_mp (mtd ,e2 (La1i ,e1)) inot)))
				`(!! ax_gen w @ ax_mp mNoBits @ ax_mp
					(mtbir (!! mBeta z (!! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq))
						(ax_mp ir_czIsSet (!! nexd x @ !! nexd a @ !! nexd b @ La1i ,ne)))
					binth)))
		(theorem F sxbb_sndZ () #"bk_snd mz = mz" zero-pf)
		# sizes of the list nodes
		(theorem F sxbb_szPair ((A B class)) #"ws_isSet A -> ws_isSet B -> sx_sized A -> sx_sized B -> sx_sized (sx_pair A B)"
			(lets ((h (λ (i) (pj 4 i)))
					(sprB `(sylc ws_prSet ,(h 2) ,cz1))
					(lszB `(Lsyl anl ,(app 'sx_lsizedCons (h 2) cz1 (h 4) '(La1i sx_lsizedZ))))
					(lsz `(Lsyl anl ,(app 'sx_lsizedCons (h 1) sprB (h 3) lszB))))
				(wrap 4 `(Lsyl anl ,(app 'sx_sizedNode '(La1i (ax_mp sym_pair_nat ws_natSet)) `(sylc ws_prSet ,(h 1) ,sprB) lsz)))))
		(theorem F sxbb_szSome ((A class)) #"ws_isSet A -> sx_sized A -> sx_sized (sx_Some A)"
			`(exp @ Lsyl anl ,(app 'sx_sizedNode '(La1i (ax_mp sym_Some_nat ws_natSet)) `(sylc ws_prSet anl ,cz1)
				`(Lsyl anl ,(app 'sx_lsizedCons 'anl cz1 'anr '(La1i sx_lsizedZ))))))
		(theorem F sxbb_nilSz () #"sx_sized sx_nil"
			'(anli (ax_mp sx_lsizedZ (ax_mp ir_czIsSet (ax_mp (ax_mp sym_nil_nat ws_natSet) sx_sizedNode)))))
		(theorem F sxbb_optNil () #"c_bk_opt_blocks sx_nil = sx_nil"
			'(ax_mp sx_headNode (ax_mp sxbb_nilSz (ax_mp sx_nil_set sxbb_eBlocksNil))))
		(define pair-ne '(mtbir (ax_mp sx_headNode Teqeq1) sym_pair_ne_nil))
		(theorem F sxbb_optPair ((A B class))
			#"ws_isSet A -> ws_isSet B -> sx_sized (sx_pair A B) -> c_bk_opt_blocks (sx_pair A B) = sx_pair (sx_Some A) (c_bk_opt_blocks B)"
			`(exp @ exp @ mEqTrd (sxn_syl3 sxbb_eBlocksPair (sylc sx_pair_set anll anlr) anr (La1i ,pair-ne))
				(La1i (ax_mp (ax_mp sx_arg2Node c_bk_opt_blocksEq) (ax_mp (ax_mp sx_arg1Node sx_Some_eq) sx_pair_eq)))))
		(theorem F sxbb_szCg ((X Y class))
			#"X = Y -> (sx_sized X /\ sx_sized (c_bk_opt_blocks X) <-> sx_sized Y /\ sx_sized (c_bk_opt_blocks Y))"
			'(aneqd sx_sizedEq (Lsyl sx_sizedEq c_bk_opt_blocksEq)))
		(theorem F sxbb_sized ((T L class) (bound a set) (hS #"a ec. sxt_c_Block T -> sx_sized a"))
			#"sx_isc_IrList (sxt_c_Block T) L -> sx_sized L /\ sx_sized (c_bk_opt_blocks L)"
			(lets ((ih '(Lsyl (bi1i (!! mBeta x (Lsyl sxbb_szCg (bi2i mSetEq)))) anr))
					(st '(La1i ws_setSet))
					(za '(Lsyl hS anll))
					(zp (app 'sxbb_szPair st st za `(Lsyl anl ,ih)))
					(zo `(mpbird (Lsyl sx_sizedEq ,(app 'sxbb_optPair st st zp))
						,(app 'sxbb_szPair '(La1i (ax_mp ws_setSet sx_Some_set)) '(La1i (ax_mp ws_setSet c_bk_opt_blocksSet))
							`(sylc sxbb_szSome ,st ,za) `(Lsyl anr ,ih)))))
				`(Lsyl (!! sx_abE x v sxbb_szCg) (!! sx_isc_IrListInd a b
					(ax_mp (iani sxbb_nilSz (mpbir (ax_mp sxbb_optNil sx_sizedEq) sxbb_nilSz)) (ax_mp sx_nil_set (!! sx_abI x v sxbb_szCg)))
					(exp @ exp @ sylc (!! sx_abI x v sxbb_szCg) ,(node 'pair 2) (iand ,zp ,zo))))))
		# SX side: `c_bk_at` at the list cases, `c_bk_body` by `c_bk_at`
		(def F local sxbb_bodyOf ((X class)) class
			#"ws_if (sx_head X = sym_Some /\ sx_head (sx_arg1 X) = sym_block) (sx_Some (sx_arg3 (sx_arg1 X))) sx_None")
		(theorem F sxbb_bodyAt ((L J class)) #"c_bk_body L J = sxbb_bodyOf (c_bk_at L J)" 'mEqId)
		(theorem F sxbb_bodyOfEq ((X Y class)) #"X = Y -> sxbb_bodyOf X = sxbb_bodyOf Y"
			'(sxn_syl3 ws_ifEq (aneqd (Lsyl Teqeq1 sx_headEq) (Lsyl Teqeq1 (Lsyl sx_headEq sxx_arg1Eq)))
				(Lsyl sx_Some_eq (Lsyl sxx_arg3Eq sxx_arg1Eq)) (La1i mEqId)))
		# the test of `sxbb_bodyOf`, `sxbb_sigOf` false at None, true at Some block
		(define none-ne '(ax_mp (mtbir (ax_mp sx_headNode Teqeq1) (ax_mp sym_Some_ne_None (ax_mp Teqcom con3))) (ax_mp anl con3)))
		(define some-hd '(iand (La1i sx_headNode) (mEqTrd (La1i (ax_mp sx_arg1Node sx_headEq)) Lid)))
		(theorem F sxbb_bodyNone () #"sxbb_bodyOf sx_None = sx_None" (list 'ax_mp none-ne 'ws_ifF))
		(theorem F sxbb_bodySome ((A class)) #"sx_head A = sym_block -> sxbb_bodyOf (sx_Some A) = sx_Some (sx_arg3 A)"
			`(mEqTrd (Lsyl ws_ifT ,some-hd) (La1i (ax_mp (ax_mp sx_arg1Node sxx_arg3Eq) sx_Some_eq))))
		(theorem F sxbb_cAtNil ((J class)) #"ws_isSet J -> c_bk_at sx_nil J = sx_None"
			`(mEqTrd (sxn_syl3 c_irl_nth_orEq (La1i sxbb_optNil) ,refl ,refl)
				,(app 'sxbb_eIrlNil '(La1i sx_nil_set) 'Lid '(La1i sx_None_set) '(La1i sxbb_nilSz) '(La1i sx_headNode))))
		# premises: A, B sets, A, B, `c_bk_opt_blocks B` sized, J a set, the head test of J
		(define (cat-pf last)
			(lets ((h (λ (i) (pj 7 i)))
					(sS `(Lsyl sx_Some_set ,(h 1)))
					(sO `(Lsyl c_bk_opt_blocksSet ,(h 2)))
					(sM `(sylc sx_pair_set ,sS ,sO))
					(zM (app 'sxbb_szPair sS sO `(sylc sxbb_szSome ,(h 1) ,(h 3)) (h 5)))
					(eo (app 'sxbb_optPair (h 1) (h 2) (app 'sxbb_szPair (h 1) (h 2) (h 3) (h 4)))))
				(wrap 7 `(mEqTrd (sxn_syl3 c_irl_nth_orEq ,eo ,refl ,refl) ,(last sM zM (h 6) (h 7))))))
		(theorem F sxbb_cAtZ ((A B J class))
			#"ws_isSet A -> ws_isSet B -> sx_sized A -> sx_sized B -> sx_sized (c_bk_opt_blocks B) -> ws_isSet J -> sx_head J = sym_Z -> c_bk_at (sx_pair A B) J = sx_Some A"
			(cat-pf (λ (sM zM sJ hz) `(mEqTrd ,(app 'sxbb_eIrlZ sM sJ '(La1i sx_None_set) zM `(La1i ,pair-ne) hz) (La1i sx_arg1Node)))))
		(theorem F sxbb_cAtS ((A B J class))
			#"ws_isSet A -> ws_isSet B -> sx_sized A -> sx_sized B -> sx_sized (c_bk_opt_blocks B) -> ws_isSet J -> ~ sx_head J = sym_Z -> c_bk_at (sx_pair A B) J = c_bk_at B (nat_pred J)"
			(cat-pf (λ (sM zM sJ hz) `(mEqTrd ,(app 'sxbb_eIrlS sM sJ '(La1i sx_None_set) zM `(La1i ,pair-ne) hz)
				(sxn_syl3 c_irl_nth_orEq (La1i sx_arg2Node) ,refl ,refl)))))
		# the decoders: Option of a term, block sethood and body
		(def F sxbb_tmG ((K class) (dummy x set)) class #"sxb_fn x (sxb_tm (sxb_cvG K) x)")
		(theorem F sxbb_tmGAt ((K X class)) #"ws_isSet X -> ws_isSet (sxb_tm (sxb_cvG K) X) -> sxb_ap (sxbb_tmG K) X = sxb_tm (sxb_cvG K) X"
			(with-dummies (x) '(sxb_apFn sxb_trEq)))
		(theorem F sxbb_optCg ((E N X Y class)) #"X = Y -> sxb_opt E N X = sxb_opt E N Y"
			'(sxn_syl3 ws_ifEq (Lsyl Teqeq1 sx_headEq) (sylc sxb_apEq (La1i mEqId) sxx_arg1Eq) (La1i mEqId)))
		(theorem F sxbb_blk ((T K X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			#"sx_isc_Block T X -> ws_isSet (sxb_blk K X) /\ (bk_snd (bk_snd (sxb_blk K X)) = sxb_tm (sxb_cvG K) (sx_arg3 X) /\ bk_fst (bk_snd (sxb_blk K X)) = sxb_ty (sx_arg2 X))"
			(lets ((sV '(Lsyl (!! sxb_apSet1T g hG) (Lsyl anrl sx_isc_BlockInv)))
					(sS '(Lsyl sxbb_tylSet (Lsyl anl (Lsyl anrr sx_isc_BlockInv))))
					(sB '(Lsyl sxb_tmSet (Lsyl anr (Lsyl anrr sx_isc_BlockInv))))
					(sSB `(sylc ir_pairIsSet ,sS ,sB)))
				`(iand (sylc ir_pairIsSet ,sV ,sSB) (iand (mEqTrd (Lsyl sxb_sndCg (sylc sxb_sndPr ,sV ,sSB)) (sylc sxb_sndPr ,sS ,sB))
					(mEqTrd (Lsyl sxb_fstCg (sylc sxb_sndPr ,sV ,sSB)) (sylc sxb_fstPr ,sS ,sB))))))
		# the claim at `(L, J)`: the old entry `X` is the decoded `Y = c_bk_at L J`, and `Y` is None or Some block
		(def F local sxbb_R ((T K X Y class)) wff
			#"X = sxb_opt (sxb_blkG K) mz Y /\ (Y = sx_None \/ sx_isc_Block T (sx_arg1 Y) /\ Y = sx_Some (sx_arg1 Y))")
		(theorem F sxbb_Rl ((T K X Y class)) #"sxbb_R T K X Y -> X = sxb_opt (sxb_blkG K) mz Y" 'anl)
		(theorem F sxbb_Rr ((T K X Y class)) #"sxbb_R T K X Y -> Y = sx_None \/ sx_isc_Block T (sx_arg1 Y) /\ Y = sx_Some (sx_arg1 Y)" 'anr)
		(theorem F sxbb_RCg ((T K X Y Z W class)) #"X = Z -> Y = W -> (sxbb_R T K X Y <-> sxbb_R T K Z W)"
			'(exp @ aneqd (bitrd (Lsyl Teqeq1 anl) (Lsyl Teqeq2 (Lsyl sxbb_optCg anr)))
				(oreqd (Lsyl Teqeq1 anr) (aneqd (Lsyl sx_indCong (Lsyl sxx_arg1Eq anr))
					(bitrd (Lsyl Teqeq1 anr) (Lsyl Teqeq2 (Lsyl sx_Some_eq (Lsyl sxx_arg1Eq anr))))))))
		(theorem F sxbb_atCg2 ((L M J N class)) #"L = M -> J = N -> bk_at L J = bk_at M N"
			'(exp @ mEqTrd (Lsyl sxbb_atCg anl) (Lsyl sxbb_atCgJ anr)))
		(theorem F sxbb_QCgL ((T K X Y J class)) (string-append "X = Y -> (" (Q "X" "J") " <-> " (Q "Y" "J") ")")
			'(sylc sxbb_RCg (Lsyl sxbb_atCg sxb_glEq) (sylc c_bk_atEq Lid (La1i mEqId))))
		(theorem F sxbb_QCgJ ((T K L J M class)) (string-append "J = M -> (" (Q "L" "J") " <-> " (Q "L" "M") ")")
			'(sylc sxbb_RCg (Lsyl sxbb_atCgJ natvEq) (sylc c_bk_atEq (La1i mEqId) Lid)))
		(define (P L v) (string-append "A. " v " (sx_isNat " v " -> " (Q L v) ")"))
		(theorem F sxbb_PCg ((T K X Y class) (bound q set)) (string-append "X = Y -> (" (P "X" "q") " <-> " (P "Y" "q") ")")
			'(!! aleqd q @ imeq2d sxbb_QCgL))
		(theorem F sxbb_inst ((T K L M class) (bound p set)) (string-append "ws_isSet M -> " (P "L" "p") " -> sx_isNat M -> " (Q "L" "M"))
			(lets ((h '(exp @ exp @ mpbid (Lsyl sxbb_QCgJ (Lsyl (bi2i mSetEq) anll))
						(Lmpd (mpbird (Lsyl sx_indCong (Lsyl (bi2i mSetEq) anll)) anr) anlr)))
					(qk `(Lsyl (!! get p ,h) (Lsyl anlr anl)))
					(nk '(mpbird (Lsyl sx_indCong anr) (Lsyl anr anl))))
				`(exp @ exp @ !! opsUse k (Lsyl (!! sxb_setE k) anll) @ mpbid (Lsyl sxbb_QCgJ anr) (Lmpd ,nk ,qk))))
		(theorem F sxbb_alpha ((T K L class) (bound p q set)) (string-append (P "L" "p") " -> " (P "L" "q"))
			'(!! iald q @ exp @ sxn_syl3 sxbb_inst (La1i ws_setSet) anl anr))
		(theorem F sxbb_nilQ ((T K J class)) (string-append "ws_isSet J -> " (Q "sx_nil" "J"))
			(lets ((ea '(mEqTrd (La1i (ax_mp sxb_glNil sxbb_atCg)) (La1i sxbb_atNil)))
					(cn '(Lsyl sxbb_cAtNil Lid)))
				`(iand ,(tr ea (sym (tr `(Lsyl sxbb_optCg ,cn) '(La1i sxb_optNone)))) (Lsyl orl ,cn))))
		# a step at the cons `sx_pair A B`: block A, list B, the sizes of A, B, `c_bk_opt_blocks B`, `sx_isNat J`, J's head test
		(define (step-facts h)
			(lets ((sA `(Lsyl sx_indSet ,(h 1)))
					(blk `(Lsyl (!! sxbb_blk g hG) ,(h 1)))
					(eap `(sylc sxb_blkGAt ,sA (Lsyl anl ,blk)))
					(sBA `(sylc sxb_setEq ,(sym eap) (Lsyl anl ,blk))))
				(values sA `(Lsyl sx_indSet ,(h 2)) blk eap sBA `(Lsyl sxb_glSet ,(h 2))
					`(sxn_syl3 sxb_glCons (Lsyl sxc_blkT ,(h 1)) ,(h 2) ,sBA) `(Lsyl sx_isc_BlockInv ,(h 1)))))
		(define step-pre
			"sx_isc_Block T A -> sx_isc_IrList (sxt_c_Block T) B -> sx_sized A -> sx_sized B -> sx_sized (c_bk_opt_blocks B) -> sx_isNat J -> ")
		(theorem F sxbb_stepZ ((T K A B J class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			(string-append step-pre "sx_head J = sym_Z -> " (Q "(sx_pair A B)" "J"))
			(lets ((h (λ (i) (pj 7 i)))
					(sA sB blk eap sBA sGB egl inv (step-facts h))
					(en `(mEqTrd (Lsyl natvEq (sylc sxc_natHeadZ ,(h 6) ,(h 7))) (La1i natv_Z)))
					(lhs (tr `(sylc sxbb_atCg2 ,egl ,en) `(sylc sxbb_at0 ,sBA ,sGB)))
					(cat (app 'sxbb_cAtZ sA sB (h 3) (h 4) (h 5) `(Lsyl sx_indSet ,(h 6)) (h 7)))
					(rhs (tr `(Lsyl sxbb_optCg ,cat) '(La1i sxb_optSome)))
					(a1 (tr `(Lsyl sxx_arg1Eq ,cat) '(La1i sx_arg1Node))))
				(wrap 7 `(iand ,(tr lhs (sym rhs))
					(Lsyl orr (iand (mpbird (Lsyl sx_indCong ,a1) ,(h 1)) ,(tr cat (sym `(Lsyl sx_Some_eq ,a1)))))))))
		(theorem F sxbb_stepS ((T K A B J class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			(string-append step-pre "~ sx_head J = sym_Z -> ms (natv (nat_pred J)) = natv J -> " (Q "B" "(nat_pred J)") " -> "
				(Q "(sx_pair A B)" "J"))
			(lets ((h (λ (i) (pj 9 i)))
					(sA sB blk eap sBA sGB egl inv (step-facts h))
					(pP `(Lsyl natvNat (Lsyl nat_predTy ,(h 6))))
					(lhs (tr `(sylc sxbb_atCg2 ,egl ,(sym (h 8))) `(sxn_syl3 sxbb_atS ,sBA ,sGB ,pP)))
					(cat (app 'sxbb_cAtS sA sB (h 3) (h 4) (h 5) `(Lsyl sx_indSet ,(h 6)) (h 7))))
				(wrap 9 `(mpbird (sylc sxbb_RCg ,lhs ,cat) ,(h 9)))))
		(theorem F sxbb_ind ((T K L class) (bound a g p q set) (hS #"a ec. sxt_c_Block T -> sx_sized a")
				(hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)") (hP #"sx_isNat p -> ~ p = sx_Z -> ms (natv (nat_pred p)) = natv p"))
			(string-append "sx_isc_IrList (sxt_c_Block T) L -> " (P "L" "q"))
			(lets ((sh (λ (q) `(Lsyl ,q anl)))
					(aT '(Lsyl anll anl)) (Lb '(Lsyl anlr anl)) (bP '(Lsyl anr anl)) (nj 'anr)
					(sz `(Lsyl (!! sxbb_sized a hS) ,Lb))
					(facts (list `(Lsyl sx_isc_Block_elE (Lsyl sx_elOf ,aT)) Lb `(Lsyl hS ,aT) `(Lsyl anl ,sz) `(Lsyl anr ,sz) nj))
					(zc `(exp ,(apply app (cons '(!! sxbb_stepZ g hG) (append (map sh facts) '(anr))))))
					(jnz '(Lsyl (ax_mp (mEqTrd sx_headEq (La1i sx_headNode)) con3) anr))
					(ih `(Lsyl (bi1i (!! mBeta x (Lsyl sxbb_PCg (bi2i mSetEq)))) ,(sh bP)))
					(pn `(Lsyl nat_predTy ,(sh nj)))
					(ihp `(sxn_syl3 sxbb_inst (Lsyl sx_indSet ,pn) ,ih ,pn))
					(sc `(exp ,(apply app (cons '(!! sxbb_stepS g hG)
						(append (map sh facts) (list 'anr `(Lmpd ,jnz (Lsyl hP ,(sh nj))) ihp)))))))
				`(Lsyl (!! sx_abE x v sxbb_PCg) (!! sx_isc_IrListInd a b
					(ax_mp (!! ax_gen q (La1i (ax_mp ws_setSet sxbb_nilQ))) (ax_mp sx_nil_set (!! sx_abI x v sxbb_PCg)))
					(exp @ exp @ sylc (!! sx_abI x v sxbb_PCg) ,(node 'pair 2) (Lsyl sxbb_alpha (!! iald p @ exp @ casesd ,zc ,sc)))))))
		(theorem F sxbb_atR ((T K L J class) (bound a g p set) (hS #"a ec. sxt_c_Block T -> sx_sized a")
				(hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)") (hP #"sx_isNat p -> ~ p = sx_Z -> ms (natv (nat_pred p)) = natv p"))
			(string-append "sx_isc_IrList (sxt_c_Block T) L -> sx_isNat J -> " (Q "L" "J"))
			'(exp @ sxn_syl3 sxbb_inst (Lsyl sx_indSet anr) (Lsyl (!! sxbb_ind a g p q hS hG hP) anl) anr))
		(theorem F pub sxbb_at ((T K L J class) (bound a g p set) (hS #"a ec. sxt_c_Block T -> sx_sized a")
				(hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)") (hP #"sx_isNat p -> ~ p = sx_Z -> ms (natv (nat_pred p)) = natv p"))
			#"sx_isc_IrList (sxt_c_Block T) L -> sx_isNat J -> bk_at (sxb_gl (sxb_blkG K) L) (natv J) = sxb_opt (sxb_blkG K) mz (c_bk_at L J)"
			'(exp @ Lsyl sxbb_Rl @ sylc (!! sxbb_atR a g p hS hG hP) anl anr))
		# a field of the entry from the claim: None gives the empty set, Some block its field
		(theorem F sxbb_fstZ () #"bk_fst mz = mz" zero-pf)
		(def F local sxbb_sigOf ((X class)) class
			#"ws_if (sx_head X = sym_Some /\ sx_head (sx_arg1 X) = sym_block) (sx_arg2 (sx_arg1 X)) sx_nil")
		(theorem F sxbb_sigAt ((L J class)) #"c_bk_sig L J = sxbb_sigOf (c_bk_at L J)" 'mEqId)
		(theorem F sxbb_sigOfEq ((X Y class)) #"X = Y -> sxbb_sigOf X = sxbb_sigOf Y"
			'(sxn_syl3 ws_ifEq (aneqd (Lsyl Teqeq1 sx_headEq) (Lsyl Teqeq1 (Lsyl sx_headEq sxx_arg1Eq)))
				(Lsyl sxx_arg2Eq sxx_arg1Eq) (La1i mEqId)))
		(theorem F sxbb_sigNone () #"sxbb_sigOf sx_None = sx_nil" (list 'ax_mp none-ne 'ws_ifF))
		(theorem F sxbb_sigSome ((A class)) #"sx_head A = sym_block -> sxbb_sigOf (sx_Some A) = sx_arg2 A"
			`(mEqTrd (Lsyl ws_ifT ,some-hd) (La1i (ax_mp sx_arg1Node sxx_arg2Eq))))
		# contexts: the claim, then `Y = sx_None` or `sx_isc_Block T (sx_arg1 Y) /\ Y = sx_Some (sx_arg1 Y)`
		(define xm '(mEqTrd (Lsyl sxbb_Rl anl) (mEqTrd (Lsyl sxbb_optCg anr) (La1i sxb_optNone))))
		(define bl '(Lsyl anl anr))
		(define ys '(Lsyl anr anr))
		(define blkS `(Lsyl (!! sxbb_blk g hG) ,bl))
		(define invS `(Lsyl sx_isc_BlockInv ,bl))
		(define xa (tr '(Lsyl sxbb_Rl anl) `(Lsyl sxbb_optCg ,ys) '(La1i sxb_optSome) `(sylc sxb_blkGAt (Lsyl sx_indSet ,bl) (Lsyl anl ,blkS))))
		(define (by-cases none some) `(Lmpd (Lsyl sxbb_Rr Lid) (eord (exp ,none) (exp ,some))))
		(theorem F sxbb_bodyR ((T K X Y class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			#"sxbb_R T K X Y -> bk_snd (bk_snd X) = sxb_opt (sxbb_tmG K) mz (sxbb_bodyOf Y)"
			(lets ((term `(Lsyl anr (Lsyl anrr ,invS))))
				(by-cases
					(tr `(Lsyl sxb_sndCg (Lsyl sxb_sndCg ,xm)) '(La1i (ax_mp sxbb_sndZ sxb_sndCg)) '(La1i sxbb_sndZ)
						(sym (tr `(Lsyl sxbb_optCg ,(tr '(Lsyl sxbb_bodyOfEq anr) '(La1i sxbb_bodyNone))) '(La1i sxb_optNone))))
					(tr `(Lsyl sxb_sndCg (Lsyl sxb_sndCg ,xa)) `(Lsyl anl (Lsyl anr ,blkS))
						(sym (tr `(Lsyl sxbb_optCg ,(tr `(Lsyl sxbb_bodyOfEq ,ys) `(Lsyl sxbb_bodySome (Lsyl anl ,invS))))
							'(La1i sxb_optSome) `(sylc sxbb_tmGAt (Lsyl sx_indSet ,term) (Lsyl sxb_tmSet ,term))))))))
		(theorem F sxbb_sigR ((T K X Y class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			#"sxbb_R T K X Y -> bk_fst (bk_snd X) = sxb_ty (sxbb_sigOf Y)"
			(by-cases
				(tr `(Lsyl sxb_fstCg (Lsyl sxb_sndCg ,xm)) '(La1i (ax_mp sxbb_sndZ sxb_fstCg)) '(La1i sxbb_fstZ)
					(sym (tr `(Lsyl sxb_trEq ,(tr '(Lsyl sxbb_sigOfEq anr) '(La1i sxbb_sigNone))) '(La1i sxb_tyNil))))
				(tr `(Lsyl sxb_fstCg (Lsyl sxb_sndCg ,xa)) `(Lsyl anr (Lsyl anr ,blkS))
					(sym `(Lsyl sxb_trEq ,(tr `(Lsyl sxbb_sigOfEq ,ys) `(Lsyl sxbb_sigSome (Lsyl anl ,invS))))))))
		(theorem F pub sxbb_body ((T K L J class) (bound a g p set) (hS #"a ec. sxt_c_Block T -> sx_sized a")
				(hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)") (hP #"sx_isNat p -> ~ p = sx_Z -> ms (natv (nat_pred p)) = natv p"))
			#"sx_isc_IrList (sxt_c_Block T) L -> sx_isNat J -> bk_body (sxb_gl (sxb_blkG K) L) (natv J) = sxb_opt (sxbb_tmG K) mz (c_bk_body L J)"
			`(exp @ mEqTrd (Lsyl (!! sxbb_bodyR g hG) (sylc (!! sxbb_atR a g p hS hG hP) anl anr))
				(Lsyl sxbb_optCg ,(sym '(La1i sxbb_bodyAt)))))
		(theorem F pub sxbb_sig ((T K L J class) (bound a g p set) (hS #"a ec. sxt_c_Block T -> sx_sized a")
				(hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)") (hP #"sx_isNat p -> ~ p = sx_Z -> ms (natv (nat_pred p)) = natv p"))
			#"sx_isc_IrList (sxt_c_Block T) L -> sx_isNat J -> bk_sig (sxb_gl (sxb_blkG K) L) (natv J) = sxb_ty (c_bk_sig L J)"
			`(exp @ mEqTrd (Lsyl (!! sxbb_sigR g hG) (sylc (!! sxbb_atR a g p hS hG hP) anl anr))
				(Lsyl sxb_trEq ,(sym '(La1i sxbb_sigAt)))))))
