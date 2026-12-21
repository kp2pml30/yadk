# The heaps clause of `sxs_srcFrom`: a `True` `c_src_heaps` gives R3.1.3's `p4c_heapsOk` at the decoded data. The
# check admits no heap or 1 of handle `cz` whose octets are below 256 and no more than its length
(define-library (bootstrap sx-compiler bridge srch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode bridge) sxb-natv sxb-isnat)
		(prefix (only (bootstrap sx-compiler bridge src) F) bootstrap/sx-compiler/bridge/src:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/srch"))
		(import-unit F bootstrap/sx-compiler/bridge/src:F)
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (up p k) (if (= k 0) p `(Lsyl ,(up p (- k 1)) anl)))
		(define (hdIs e) `(mEqTrd (Lsyl sx_headEq ,e) (La1i sx_headNode)))
		# G -> P from G -> sx_head X = sym_True and G -> sx_head X = sym_False
		(define (tf t f) `(sylc absurd (La1i sym_True_ne_False) (mEqTrd (Lsyl Teqcom ,t) ,f)))
		(define refl '(La1i mEqId))
		(define (sxc-arg j ye)
			`(mEqTrd ,(case j
					((1) `(Lsyl ws_fstEq (Lsyl sx_argsEq ,ye)))
					((2) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,ye))))
					(else `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,ye))))))
				(La1i ,(case j ((1) 'sx_arg1Node) ((2) 'sx_arg2Node) (else 'sx_arg3Node)))))
		(theorem F sxs_lenCg ((A B class)) #"A = B -> bk_len A = bk_len B" '(:steps (by cong)))
		(theorem F sxs_atCg ((L K J class)) #"L = K -> bk_at L J = bk_at K J" '(:steps (by cong)))
		(theorem F sxs_atCgJ ((L I J class)) #"I = J -> bk_at L I = bk_at L J" '(:steps (by cong)))
		# model/linux/host/delivery's `sys_atEq`, `sys_seqEq`
		(theorem F sxs_atEqB ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			'(!! exeqd t @ aneq2d (!! eal t)))
		(theorem F sxs_bsCgB ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)"
			'(aneqd
				(aneqd
					(aneqd (aneq2d (!! aleqd t @ imeq1d (!! eal t)))
						(!! aleqd i @ imeq2d @ !! exeqd b sxs_atEqB))
					(!! aleqd i @ !! aleqd b @ imeq1d sxs_atEqB))
				(!! aleqd i @ !! aleqd b @ !! aleqd c @ imeqd sxs_atEqB (imeq1d sxs_atEqB))))
		(theorem F sxs_bsCgN ((B N M class)) #"N = M -> (bytes_seq B N <-> bytes_seq B M)"
			(let ((wb '(aneq2d (Lsyl ordLtCongR Lid))))
				(with-dummies (t1 c1) `(aneqd (aneqd (aneqd (aneqd (Lsyl bNatCong Lid) biidd) (!! aleqd i (imeq1d ,wb)))
					(!! aleqd i (!! aleqd b (imeq2d (aneq1d ,wb))))) biidd))))
		(theorem F sxs_bsCg ((B C N M class)) #"B = C -> N = M -> (bytes_seq B N <-> bytes_seq C M)"
			'(exp (bitrd (Lsyl sxs_bsCgB anl) (Lsyl sxs_bsCgN anr))))
		(theorem F sxs_ltL ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)" '(:steps (by cong)))
		(theorem F sxs_ltC ((A B C D class)) #"A = B -> C = D -> (paLT A C <-> paLT B D)"
			'(exp (bitrd (Lsyl sxs_ltL anl) (Lsyl ordLtCongR anr))))
		(theorem F sxs_xsCg ((A B class)) #"A = B -> (x_seq A <-> x_seq B)" '(:steps (by cong)))
		(theorem F sxs_xlCg ((A B class)) #"A = B -> x_len A = x_len B" '(:steps (by cong)))
		# a heap's octets are a sequence no longer than its length
		(theorem F sxs_hwCg ((A B class))
			#"A = B -> (x_seq (bk_snd (bk_snd (bk_snd A))) /\ (pNat (bk_fst (bk_snd A)) /\ ~ paLT (bk_fst (bk_snd A)) (x_len (bk_snd (bk_snd (bk_snd A))))) <-> x_seq (bk_snd (bk_snd (bk_snd B))) /\ (pNat (bk_fst (bk_snd B)) /\ ~ paLT (bk_fst (bk_snd B)) (x_len (bk_snd (bk_snd (bk_snd B))))))"
			'(:steps (by cong)))
		(theorem F sxs_lt1 () #"paLT (ms mz) u2"
			'(mpbir (ax_mp (mEqTr sxb_u2 (ax_mp sxb_u1 Tsuceq)) ordLtCongR) (ax_mp (ax_mp pZeroNat pSuccNat) ordLtSuccSelf)))
		(theorem F sxs_lt0 () #"paLT mz u2" '(ax_mp sxs_lt1 (ax_mp (ax_mp pZeroNat ordLtSuccSelf) (ax_mp pZeroNat ordTrans))))
		# R3.1.3's side: no heap, or 1 of handle `cz` and well-formed octets
		(define len-cz '(ax_mp sxbl_list0 bkS_listLen))
		(theorem F sxs_nh0 ((D class)) #"p4_heaps D = cz -> p4_nh D = mz" `(mEqTrd (Lsyl sxs_lenCg Lid) (La1i ,len-cz)))
		(theorem F sxs_wb0 ((D class) (x set) (P wff)) #"p4_heaps D = cz -> word_below (p4_nh D) x -> P"
			'(exp (sylc absurd (Lsyl ordZeroLeast (Lsyl sxc_finNat (Lsyl anl anr)))
				(mpbid (Lsyl ordLtCongR (Lsyl sxs_nh0 anl)) (Lsyl anr anr)))))
		(theorem F sxs_hOk0 ((D class) (bound i r s set)) #"p4_heaps D = cz -> p4c_heapsOk D"
			(let ((list '(mpbird (bitrd (Lsyl sxbl_listCongL Lid) (Lsyl sxbl_listCongN (Lsyl sxs_nh0 Lid))) (La1i sxbl_list0))))
				`(iand (iand (iand ,list (iand (mpbird (Lsyl sxs_ltL (Lsyl sxs_nh0 Lid)) (La1i sxs_lt0)) (!! iald i sxs_wb0)))
					(!! iald r (!! iald s sxs_wb0))) (!! iald r sxs_wb0))))
		(define c0 `(mpbir (ax_mp ,len-cz sxbl_listCongN) sxbl_list0))
		(define lp `(Lmpd (La1i ,c0) (sylc sxbl_lenP anr (La1i ir_czIsSet))))
		(theorem F sxs_nh1 ((D A class)) #"p4_heaps D = ir_pair A cz -> ir_isSet A -> p4_nh D = ms mz"
			`(exp (mEqTrd (Lsyl sxs_lenCg anl) (mEqTrd (Lsyl anr ,lp) (La1i (ax_mp ,len-cz Tsuceq))))))
		(theorem F sxs_list1 ((D A class)) #"p4_heaps D = ir_pair A cz -> ir_isSet A -> bk_list (p4_heaps D) (p4_nh D)"
			`(exp (mpbird (bitrd (Lsyl sxbl_listCongL anl) (Lsyl sxbl_listCongN (Lsyl sxs_lenCg anl))) (Lsyl anl ,lp))))
		(theorem F sxs_wbZ ((D A class) (x set)) #"p4_heaps D = ir_pair A cz -> ir_isSet A -> word_below (p4_nh D) x -> x = mz"
			(curry 3 '(sylc ordLtOne (Lsyl sxc_finNat (Lsyl anl anr))
				(mpbid (Lsyl ordLtCongR (sylc sxs_nh1 (Lsyl anl anl) (Lsyl anr anl))) (Lsyl anr anr)))))
		(theorem F sxs_at1 ((D A class)) #"p4_heaps D = ir_pair A cz -> ir_isSet A -> bk_at (p4_heaps D) mz = A"
			'(exp (mEqTrd (Lsyl sxs_atCg anl) (Lsyl sxc_atIs (sylc r34t_nthHead anr (La1i ir_czIsSet))))))
		(theorem F sxs_hOk1 ((D A class) (bound i r s set))
			#"p4_heaps D = ir_pair A cz -> ir_isSet A -> bk_fst A = cz -> x_seq (bk_snd (bk_snd (bk_snd A))) /\ (pNat (bk_fst (bk_snd A)) /\ ~ paLT (bk_fst (bk_snd A)) (x_len (bk_snd (bk_snd (bk_snd A))))) -> p4c_heapsOk D"
			(lets ((h (λ (i) (hyp 4 i)))
					(at (λ (k w) `(mEqTrd (Lsyl sxs_atCgJ ,(mp* 'sxs_wbZ (up (h 1) k) (up (h 2) k) w)) (sylc sxs_at1 ,(up (h 1) k) ,(up (h 2) k)))))
					(list `(sylc sxs_list1 ,(h 1) ,(h 2)))
					(lt `(mpbird (Lsyl sxs_ltL (sylc sxs_nh1 ,(h 1) ,(h 2))) (La1i sxs_lt1)))
					(aI (at 1 'anr))
					(bytes `(mpbird (Lsyl sxs_hwCg ,aI) (Lsyl ,(h 4) anl)))
					(z (λ (w) (mp* 'sxs_wbZ (up (h 1) 3) (up (h 2) 3) w)))
					(uniq `(!! iald r (!! iald s (exp (exp (exp (mEqTrd ,(z '(Lsyl anr (Lsyl anl anl))) (Lsyl Teqcom ,(z '(Lsyl anr anl))))))))))
					(hnd `(!! iald r (exp (mEqTrd (Lsyl bkS_ffstCong ,(at 1 'anr)) (Lsyl ,(h 3) anl))))))
				(curry 4 `(iand (iand (iand ,list (iand ,lt (!! iald i (exp ,bytes)))) ,uniq) ,hnd))))
		# the SX side
		(theorem F sxs_idxCz ((X class)) #"sx_head (c_idx_eq X sx_cz) = sym_True -> X = sx_cz"
			`(casesd (exp anr) (exp ,(tf 'anl (hdIs '(Lsyl ws_ifF anr))))))
		(theorem F sxs_eqN ((X Y class)) #"sx_isNat X -> sx_isNat Y -> sx_head (nat_eq X Y) = sym_True -> X = Y"
			(let ((h (λ (i) (hyp 3 i))))
				(curry 3 `(mpbid (bitrd (Lsyl sxs_boolHd (sylc nat_eqTy ,(h 1) ,(h 2))) (sylc sxa_eqV ,(h 1) ,(h 2))) ,(h 3)))))
		(theorem F sxs_leN ((X Y class)) #"sx_isNat X -> sx_isNat Y -> sx_head (nat_le X Y) = sym_True -> ~ paLT (natv Y) (natv X)"
			(let ((h (λ (i) (hyp 3 i))))
				(curry 3 `(mpbid (bitrd (Lsyl sxs_boolHd (sylc nat_leTy ,(h 1) ,(h 2))) (sylc sxa_leV ,(h 1) ,(h 2))) ,(h 3)))))
		(theorem F sxs_nilOf ((T R class)) #"sx_isc_IrList T R -> sx_head (ws_if (sx_head R = sym_nil) sx_True sx_False) = sym_True -> R = sx_nil"
			(let ((nN '(mtbird (Lsyl Teqeq1 (Lsyl anl anr)) (La1i sym_pair_ne_nil))))
				`(exp (Lmpd (Lsyl sx_isc_IrListInv anl) (eord (exp anr) (exp ,(tf '(Lsyl anr anl) (hdIs `(Lsyl ws_ifF ,nN)))))))))
		(def F local sxs_hlV ((X class)) wff
			#"X = sx_nil \/ X = sx_pair (sx_arg1 X) (sx_arg2 X) /\ (sx_isc_Heap (sx_arg1 X) /\ sx_isc_IrList sxt_c_Heap (sx_arg2 X))")
		(define aq1 '(Lsyl ws_fstEq (Lsyl sx_argsEq Lid)))
		(define aq2 '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq Lid))))
		(theorem F sxs_hlVCg ((X Y class)) #"X = Y -> (sxs_hlV X <-> sxs_hlV Y)"
			`(oreqd Teqeq1 (aneqd (Teqeqd Lid (sylc sx_pair_eq ,aq1 ,aq2)) (aneqd (Lsyl sx_indCong ,aq1) (Lsyl sx_indCong ,aq2)))))
		(theorem F sxs_hlInvB ((X class) (bound a b x v set)) #"sx_isc_IrList sxt_c_Heap X -> sxs_hlV X"
			(lets ((ab '(!! sx_abI x v sxs_hlVCg)) (a1e (sxc-arg 1 refl)) (a2e (sxc-arg 2 refl)))
				`(Lsyl (!! sx_abE x v sxs_hlVCg) (!! sx_isc_IrListInd a b
					(ax_mp (ax_mp mEqId orl) (ax_mp sx_nil_set ,ab))
					(exp (exp (sylc ,ab (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_pair_set)))
						(Lsyl orr (iand (Lsyl Teqcom (sylc sx_pair_eq ,a1e ,a2e))
							(iand (mpbird (Lsyl sx_indCong ,a1e) (Lsyl sx_isc_Heap_elE (Lsyl sx_elOf anll))) (mpbird (Lsyl sx_indCong ,a2e) anlr)))))))))))
		(theorem F sxs_hlInv ((X class)) #"sx_isc_IrList sxt_c_Heap X -> sxs_hlV X" (with-dummies (a1 b1 x1 v1) 'sxs_hlInvB))
		# octets checked below 256 are bytes
		(def F local sxs_btQ ((X class)) wff #"sx_sized X /\ (sx_head (c_src_bytes X) = sym_True -> sx_isList sxa_byteT X)")
		(theorem F sxs_btQCg ((A B class)) #"A = B -> (sxs_btQ A <-> sxs_btQ B)" '(:steps (by cong)))
		(theorem F sxs_byCg ((A B class)) #"A = B -> (sx_isNat A /\ paLT (natv A) word_mod8 <-> sx_isNat B /\ paLT (natv B) word_mod8)"
			'(:steps (by cong)))
		(theorem F sxs_btNil () #"sxs_btQ sx_Nil" '(iani sxbl_sizedNil (a1i sx_isList_Nil)))
		(define sC '(ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
		(theorem F sxs_bytesTB ((B class) (bound x l w v set)) #"sx_isList sxt_Nat B -> sxs_btQ B"
			(lets ((ab '(!! sx_abI w v sxs_btQCg)) (ae '(!! sx_abE w v sxs_btQCg))
					# S0, the step's context: x a Nat, l a list of them, l in the class
					(nx '(Lsyl sx_isNat_elE (Lsyl sx_elOf anll)))
					(ih `(Lsyl ,ae (Lsyl sx_elOf anr)))
					(szC (mp* 'sxbl_sizedCons '(La1i ws_setSet) '(La1i ws_setSet) `(Lsyl sx_natSized ,nx) `(Lsyl anl ,ih)))
					(nN '(mtbir (ax_mp sx_headNode Teqeq1) sym_Cons_ne_Nil))
					# S1 = S0 /\ hc: the check at the cons is the octet's test
					(e1 `(mEqTrd (La1i (ax_mp ,sC c_src_bytes_eq)) (mEqTrd (Lsyl ws_ifT (Lsyl ,szC anl)) (La1i (ax_mp ,nN ws_ifF)))))
					# S2 = S1 /\ the test: the check at l, and x a byte
					(cb `(mEqTrd (Lsyl ,e1 anl) (mEqTrd (Lsyl ws_ifT anr) (La1i (mEqTr c_src_bytes__rc_app (ax_mp sx_arg2Node c_src_bytes__rcEq))))))
					(hl `(mpbid (Lsyl Teqeq1 (Lsyl sx_headEq ,cb)) (Lsyl anr anl)))
					(tl `(Lmpd ,hl (Lsyl anr (Lsyl ,ih (Lsyl anl anl)))))
					(nx2 `(Lsyl ,nx (Lsyl anl anl)))
					(px '(mpbid (La1i (ax_mp (ax_mp mEqId (ax_mp sx_arg1Node nat_ltEq)) Teqeq1)) anr))
					(pl `(mpbid (sylc sxa_ltV ,nx2 (La1i ,(sxb-isnat 256))) ,px))
					(pm `(mpbid (La1i (ax_mp (ax_mp sx_isNat_Z ,(sxb-natv 256)) ordLtCongR)) ,pl))
					(inT `(sylc (!! sx_abI w v sxs_byCg) (La1i ws_setSet) (iand ,nx2 ,pm)))
					(step `(iand ,szC (exp (casesd
						(exp (sylc sx_isList_Cons ,inT ,tl))
						(exp ,(tf '(Lsyl anr anl) (hdIs `(mEqTrd (Lsyl ,e1 anl) (Lsyl ws_ifF anr))))))))))
				`(Lsyl ,ae (!! sx_isListInd x l (ax_mp sxs_btNil (ax_mp sx_Nil_set ,ab))
					(exp (exp (sylc ,ab (La1i ,sC) ,step)))))))
		(theorem F sxs_bytesT ((B class)) #"sx_isList sxt_Nat B -> sx_head (c_src_bytes B) = sym_True -> sx_isList sxa_byteT B"
			(with-dummies (x1 l1 w1 v1) '(exp (Lmpd anr (Lsyl anr (Lsyl sxs_bytesTB anl))))))
		(theorem F sxs_bytesSeq ((B M class))
			#"sx_isList sxt_Nat B -> sx_head (c_src_bytes B) = sym_True -> list_len B = M -> bytes_seq (sxb_ix (sxb_natl B)) (natv M)"
			(lets ((h (λ (i) (hyp 3 i)))
					(sq `(Lsyl sxa_seqBytes (Lsyl (!! sxb_bytesSeq i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1 (!! sxa_byteNat a1) (!! sxa_byteIn a1))
						(sylc sxs_bytesT ,(h 1) ,(h 2)))))
					(ix `(Lsyl (!! sxb_bytesIx i2 y2 z2 b2 a2 c2 d2 x2 l2 w2 v2 k2) ,(h 1)))
					(ln `(mEqTrd (Lsyl sxa_bytesLenV ,(h 1)) (Lsyl natvEq ,(h 3)))))
				(curry 3 `(mpbid (sylc sxs_bsCg ,ix ,ln) ,sq))))
		(define aH '(bi1i sxs_andH))
		(theorem F pub sxs_heaps ((T G D class) (bound y set))
			#"sx_isc_Data T D -> sx_head (c_src_heaps (c_p4_heaps D)) = sym_True -> p4c_heapsOk (sxb_data G D)"
			(lets ((tyX '(Lsyl c_p4_heapsTy anl))
					(eP '(Lsyl Teqcom (Lsyl sxc_p4_heaps anl)))
					(c0 `(exp (Lsyl sxs_hOk0 (mEqTrd (Lsyl ,eP anl) (mEqTrd (Lsyl sxb_glEq anr) (La1i sxb_glNil))))))
					# C = G /\ (X = sx_pair H R /\ (H a heap /\ R a heap list)), H = sx_arg1 X, R = sx_arg2 X
					(xe '(Lsyl anl anr)) (hH '(Lsyl anl (Lsyl anr anr))) (tR '(Lsyl anr (Lsyl anr anr)))
					(nN `(mtbird (Lsyl Teqeq1 ,(hdIs xe)) (La1i sym_pair_ne_nil)))
					(hB `(mpbid (Lsyl Teqeq1 (Lsyl sx_headEq (Lsyl ws_ifF ,nN))) (Lsyl anr anl)))
					(sp `(Lsyl (Lsyl (ax_mp ,aH (ax_mp ,aH anim)) ,aH) ,hB))
					(hI `(Lsyl anl (Lsyl anl ,sp))) (hN `(Lsyl anr (Lsyl anl ,sp)))
					(hBy `(Lsyl anl (Lsyl anr ,sp))) (hNR `(Lsyl anr (Lsyl anr ,sp)))
					(rN `(sylc sxs_nilOf ,tR ,hNR))
					(inv `(Lsyl sx_isc_HeapInv ,hH))
					(iI `(Lsyl anl (Lsyl anr ,inv))) (iN `(Lsyl anl (Lsyl anr (Lsyl anr ,inv))))
					(iX `(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anr ,inv))))) (iB `(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anr ,inv)))))
					(le (mp* 'sxs_leN `(sylc list_lenTy ,iB (La1i sxt_NatSized)) iN hN))
					(bseq (mp* 'sxs_bytesSeq iB hBy '(La1i mEqId)))
					(sI `(Lsyl sxb_idxSet ,iI)) (sN `(Lsyl ws_natSet (Lsyl natvNat ,iN))) (sB `(Lsyl sxc_natlS ,iB))
					(sX `(Lsyl ws_natSet (Lsyl natvNat ,iX))) (sXB `(sylc ir_pairIsSet ,sX ,sB))
					(sP `(sylc ir_pairIsSet ,sN ,sXB)) (sH `(sylc ir_pairIsSet ,sI ,sP))
					(apH `(sylc (!! sxb_apFn y sxc_heapEq) (Lsyl sx_indSet ,hH) ,sH))
					(sA `(sylc sxb_setEq (Lsyl Teqcom ,apH) ,sH))
					(eQ (tr `(Lsyl ,eP anl) `(Lsyl sxb_glEq ,xe) (mp* 'sxb_glCons `(Lsyl sx_isc_Heap_el ,hH) tR sA)
						`(sylc ir_pairEq (La1i mEqId) (mEqTrd (Lsyl sxb_glEq ,rN) (La1i sxb_glNil)))))
					(fC (tr `(Lsyl bkS_ffstCong ,apH) `(sylc r34t_ffst ,sI ,sP) `(Lsyl sxb_idxEq (Lsyl sxs_idxCz ,hI)) '(La1i sxb_idxZ)))
					(sndA (tr `(Lsyl bkS_fsndCong ,apH) `(sylc r34t_fsnd ,sI ,sP)))
					(bb (tr `(Lsyl bkS_fsndCong (Lsyl bkS_fsndCong ,sndA)) `(Lsyl bkS_fsndCong (sylc r34t_fsnd ,sN ,sXB)) `(sylc r34t_fsnd ,sX ,sB)))
					(bf (tr `(Lsyl bkS_ffstCong ,sndA) `(sylc r34t_ffst ,sN ,sXB)))
					(xl (tr `(Lsyl sxs_xlCg ,bb) `(Lsyl x_seqLength ,bseq)))
					(hw `(iand (mpbird (Lsyl sxs_xsCg ,bb) (Lsyl x_seqView ,bseq))
						(iand (mpbird (Lsyl bNatCong ,bf) (Lsyl natvNat ,iN)) (mtbird (sylc sxs_ltC ,bf ,xl) ,le))))
					(c1 `(exp ,(mp* 'sxs_hOk1 eQ sA fC hw))))
				(with-dummies (i1 r1 s1 i2 r2 s2) `(exp (Lmpd (Lsyl sxs_hlInv ,tyX) (eord ,c0 ,c1))))))
		))
