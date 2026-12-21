# Decoders of the generated YAIR types to R3.1.3's `yair/irDefs` encodings, and the bridges of its constants
(define-library (bootstrap sx-compiler bridge yair)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler bridge nat) F) bootstrap/sx-compiler/bridge/nat:)
		(prefix (only (bootstrap sx-compiler export yair) F) bootstrap/sx-compiler/export/yair:))
	(export F sxc-idx)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/yair"))
		(import-unit F bootstrap/sx-compiler/bridge/nat:F)
		(import-unit F bootstrap/sx-compiler/export/yair:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(theorem F sxc_esEl ((a i set) (bound x set)) #"a es. i -> a e. i"
			'(Lsyl (bi2i (!! df_clel x)) @ put @ exp @ iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mMember) (sylc ax_8 (Lsyl eqcom anl) anr))))
		# Idx: `cz` to `cz`, `(s x)` to `ir_s x`
		(def F sxb_idxR ((dummy y set)) class #"sxb_fn y (sx_arg1 y)")
		(def F sxb_idxC ((dummy y d set)) class #"sxb_fn2 y d (ir_pair cz d)")
		(def F sxb_idx ((X class)) class #"sxb_sp sxb_idxR sxb_idxC sym_cz cz X")
		(theorem F sxbr_idxAt ((i y set) (bound a set))
			#"iterEdge i y sxr_c_Idx <-> y = sx_cz \/ E. a (a es. i /\ y = sx_s a)"
			'(!! relationAt p q @ exp @ oreqd (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)
				(!! exeqd a @ aneqd (Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl) (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))))
		(theorem F sxb_idxRAt ((X class)) #"ws_isSet X -> ws_isSet (sx_arg1 X) -> sxb_ap sxb_idxR X = sx_arg1 X"
			(with-dummies (y) '(sxb_apFn (Lsyl ws_fstEq sx_argsEq))))
		(theorem F sxb_idxCAt ((X V class)) #"ws_isSet X -> ws_isSet V -> sxb_ap sxb_idxC (ws_pr X V) = ir_pair cz V"
			(with-dummies (y d)
				`(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc ir_pairEq ,refl anr)) anl anr (sylc ir_pairIsSet (La1i ir_czIsSet) anr))))
		(theorem F sxbr_idxT ((i y set) (bound a set)) #"iterEdge i y sxr_c_Idx -> ~ sx_head y = sym_cz -> sxb_ap sxb_idxR y e. i"
			(lets ((a1 '(mEqTrd (Lsyl ws_fstEq (Lsyl sx_argsEq anrr)) (La1i sx_arg1Node)))
					(eq (tr `(sylc sxb_idxRAt (La1i ws_setSet) (sylc sxb_setEq ,(sym a1) (La1i ws_setSet))) a1)))
				`(exp @ Lmpd (Lsyl (bi1i (!! sxbr_idxAt a)) anl) @ eord
					(exp @ sylc absurd (Lsyl anr anl) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))
					(Lcom12 @ !! eex a @ Lcom12 @ exp @ mpbird (Lsyl sxb_elEq ,eq) (Lsyl (!! sxc_esEl x) (Lsyl anl anr))))))
		(theorem F sxbr_idxCs ((y b set)) #"ws_isSet (sxb_ap sxb_idxC (ws_pr y b))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxb_idxCAt Lid (La1i ws_setSet)))
				(La1i (ax_mp ws_setSet (ax_mp ir_czIsSet ir_pairIsSet)))))
		(theorem F sxbr_idxS ((i y b set)) #"iterEdge i y sxr_c_Idx -> ~ sx_head y = sym_cz -> ws_isSet (sxb_ap sxb_idxC (ws_pr y b))"
			'(La1i (La1i sxbr_idxCs)))
		(theorem F pub sxb_idxZ () #"sxb_idx sx_cz = cz" '(ax_mp sx_headNode (ax_mp ir_czIsSet (ax_mp sx_cz_set sxb_spZ))))
		(theorem F pub sxb_idxSet ((X class)) #"sx_isc_Idx X -> ws_isSet (sxb_idx X)"
			'(!! sxb_spSet i y z b (!! sxbr_idxT a) sxbr_idxS ir_czIsSet))
		(theorem F pub sxb_idxS ((X class)) #"sx_isc_Idx X -> sxb_idx (sx_s X) = ir_s (sxb_idx X)"
			(lets ((sX '(Lsyl sx_s_set sx_indSet))
					(a1 '(La1i sx_arg1Node))
					(rX (tr `(sylc sxb_idxRAt ,sX (sylc sxb_setEq ,(sym a1) sx_indSet)) a1))
					(S `(sylc (!! sxb_spS i y z b (!! sxbr_idxT a) sxbr_idxS ir_czIsSet) sx_isc_Idx_s
						(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i (sxn_necom sym_cz_ne_s))))))
				(tr S `(sylc sxb_apEq ,refl (sylc ws_prEq ,refl (Lsyl sxb_spEq ,rX)))
					`(sylc sxb_idxCAt ,sX sxb_idxSet))))
		(theorem F pub sxc_ifSet ((p wff) (A B class)) #"ws_isSet A -> ws_isSet B -> ws_isSet (ws_if p A B)"
			'(exp @ casesd (exp @ sylc sxb_setEq (Lsyl Teqcom (Lsyl ws_ifT anr)) anll)
				(exp @ sylc sxb_setEq (Lsyl Teqcom (Lsyl ws_ifF anr)) anlr)))
		# Width: `w1 w8 w64` to `ir_w1 ir_w8 ir_w64`
		(def F sxb_wd ((X class)) class #"sxb_case sym_w1 ir_w1 (sxb_case sym_w8 ir_w8 ir_w64 X) X")
		(theorem F pub sxb_wd1 () #"sxb_wd sx_w1 = ir_w1" 'sxb_caseT)
		(theorem F pub sxb_wd8 () #"sxb_wd sx_w8 = ir_w8" '(mEqTr (ax_mp (sxn_necom sym_w1_ne_w8) sxb_caseF) sxb_caseT))
		(theorem F pub sxb_wd64 () #"sxb_wd sx_w64 = ir_w64"
			'(mEqTr (ax_mp (sxn_necom sym_w1_ne_w64) sxb_caseF) (ax_mp (sxn_necom sym_w8_ne_w64) sxb_caseF)))
		(theorem F pub sxb_wdSet ((X class)) #"ws_isSet (sxb_wd X)"
			(lets ((n1 '(ax_mp ir_czIsSet (ax_mp ir_czIsSet ir_pairIsSet)))
					(n2 `(ax_mp ,n1 (ax_mp ir_czIsSet ir_pairIsSet))))
				`(ax_mp (ax_mp ,n2 (ax_mp ,n1 sxc_ifSet)) (ax_mp ir_czIsSet sxc_ifSet))))
		# the Idx constant `(s P)`, P with k `s` over `cz`, from the bridge `pb` of P
		(define (sxc-idx k pb)
			(let loop ((k k) (t 'sx_isc_Idx_cz))
				(if (= k 0)
					`(mEqTr (ax_mp ,t sxb_idxS) (ax_mp ,pb (ax_mp mEqId ir_pairEq)))
					(loop (- k 1) `(ax_mp ,t sx_isc_Idx_s)))))
		(theorem F pub sxc_ir_n1 () #"sxb_idx c_ir_n1 = ir_n1" (sxc-idx 0 'sxb_idxZ))
		(theorem F pub sxc_ir_n2 () #"sxb_idx c_ir_n2 = ir_n2" (sxc-idx 1 'sxc_ir_n1))
		(theorem F pub sxc_ir_n3 () #"sxb_idx c_ir_n3 = ir_n3" (sxc-idx 2 'sxc_ir_n2))
		(theorem F pub sxc_ir_n4 () #"sxb_idx c_ir_n4 = ir_n4" (sxc-idx 3 'sxc_ir_n3))
		(theorem F pub sxc_ir_n5 () #"sxb_idx c_ir_n5 = ir_n5" (sxc-idx 4 'sxc_ir_n4))
		(theorem F pub sxc_ir_n6 () #"sxb_idx c_ir_n6 = ir_n6" (sxc-idx 5 'sxc_ir_n5))
		(theorem F pub sxc_ir_n7 () #"sxb_idx c_ir_n7 = ir_n7" (sxc-idx 6 'sxc_ir_n6))
		(theorem F pub sxc_ir_n8 () #"sxb_idx c_ir_n8 = ir_n8" (sxc-idx 7 'sxc_ir_n7))
		(theorem F pub sxc_ir_n9 () #"sxb_idx c_ir_n9 = ir_n9" (sxc-idx 8 'sxc_ir_n8))
		(theorem F pub sxc_ir_n10 () #"sxb_idx c_ir_n10 = ir_n10" (sxc-idx 9 'sxc_ir_n9))
		(theorem F pub sxc_ir_n11 () #"sxb_idx c_ir_n11 = ir_n11" (sxc-idx 10 'sxc_ir_n10))
		(theorem F pub sxc_ir_n12 () #"sxb_idx c_ir_n12 = ir_n12" (sxc-idx 11 'sxc_ir_n11))
		(theorem F pub sxc_ir_n13 () #"sxb_idx c_ir_n13 = ir_n13" (sxc-idx 12 'sxc_ir_n12))
		(theorem F pub sxc_ir_n14 () #"sxb_idx c_ir_n14 = ir_n14" (sxc-idx 13 'sxc_ir_n13))))
