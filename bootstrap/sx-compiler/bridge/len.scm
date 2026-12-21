# The bridge of `c_irl_len`: the count of an `IrList` is R3.1.3's `bk_len` of the decoded `ir_pair` chain, by
# induction on `IrList`, for elements that are sized and decode to sets; this discharges `arith`'s `sxc_hLen`
(define-library (bootstrap sx-compiler bridge len)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(prefix (only (bootstrap sx-compiler bridge arith) F) bootstrap/sx-compiler/bridge/arith:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/len"))
		(import-unit F bootstrap/sx-compiler/bridge/arith:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(theorem F sxc_nilSized () #"sx_sized sx_nil"
			'(anli (ax_mp sx_lsizedZ (ax_mp sx_nilSet (ax_mp (ax_mp sym_nil_nat ws_natSet) sx_sizedNode)))))
		(theorem F sxc_lenNil () #"c_irl_len sx_nil = sx_Z"
			'(mEqTr (ax_mp sx_nil_set c_irl_len_eq) (mEqTr (ax_mp sxc_nilSized ws_ifT) (ax_mp sx_headNode ws_ifT))))
		(theorem F sxc_lenPair ((H L class))
			#"ws_isSet H -> ws_isSet L -> sx_sized (sx_pair H L) -> c_irl_len (sx_pair H L) = nat_inc (c_irl_len L)"
			(curried 3 (λ (h)
				(tr `(Lsyl c_irl_len_eq (sylc sx_pair_set ,(h 0) ,(h 1))) `(Lsyl ws_ifT ,(h 2))
					'(La1i (ax_mp (mtbir (ax_mp sx_headNode Teqeq1) sym_pair_ne_nil) ws_ifF))
					'(La1i (ax_mp (mEqTr c_irl_len__rc_app (ax_mp sx_arg2Node c_irl_len__rcEq)) nat_incEq))))))
		(theorem F sxc_pairSized ((H L class)) #"ws_isSet H -> ws_isSet L -> sx_sized H -> sx_sized L -> sx_sized (sx_pair H L)"
			(curried 4 (λ (h)
				(let ((t `(sylc ws_prSet ,(h 1) (La1i sx_nilSet))))
					`(Lsyl anl ,(mp* 'sx_sizedNode '(La1i (ax_mp sym_pair_nat ws_natSet)) `(sylc ws_prSet ,(h 0) ,t)
						`(Lsyl anl ,(mp* 'sx_lsizedCons (h 0) t (h 2)
							`(Lsyl anl ,(mp* 'sx_lsizedCons (h 1) '(La1i sx_nilSet) (h 3) '(La1i sx_lsizedZ)))))))))))
		# `bk_list` of `cz` and of a cons, as e2e/term's `r34h_list0`, `r34h_cons` (that unit pulls in the top tree)
		(theorem F sxc_listCongL ((L K N class)) #"L = K -> (bk_list L N <-> bk_list K N)" '(:steps (by cong)))
		(theorem F sxc_listCongN ((L N K class)) #"N = K -> (bk_list L N <-> bk_list L K)" '(:steps (by cong)))
		(theorem F sxc_list0 () #"bk_list cz mz"
			(let ((X '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl (bi1i ir_emptyCz) anr))))
				`(iani pZeroNat (ax_mp emptySet
					(!! eex e (!! put l (exp (iand (mpbird (La1i bkS_dropZero) ,X) (Lsyl (bi2i ir_emptyCz) ,X)))))))))
		(theorem F sxc_listS ((x r l set) (Y class)) #"zOp x r l -> bk_list r Y -> bk_list l (ms Y)"
			(with-dummies (aux1 aux2)
				'(exp @ iand (Lsyl pSuccNat (Lsyl anl anr)) @ Lmpd (Lsyl anr anr) @ !! eximd a @ anim1d @ bi2d
					@ Lsyl bkS_LshGet (sylc bkS_LshInd anl (Lsyl anl anr)))))
		(theorem F sxc_consS ((a v set) (Y class)) #"bk_list v Y -> bk_list (ir_pair a v) (ms Y)"
			'(!! opsUse p (La1i ir_catPS) @ mpbid (Lsyl sxc_listCongL anr)
				(sylc sxc_listS (Lsyl (bi2i ir_pairOp) anr) anl)))
		(theorem F sxc_cons ((A V Y class)) #"ir_isSet A -> ir_isSet V -> bk_list V Y -> bk_list (ir_pair A V) (ms Y)"
			'(!! eex a @ Lcom12 @ !! eex v @ exp @ exp @ mpbid
				(Lsyl sxc_listCongL (Lsyl (sylc ir_pairEq anr anl) anl))
				(Lsyl sxc_consS (mpbird (Lsyl sxc_listCongL (Lsyl anl anl)) anr))))
		(def F sxc_lenP ((E X class)) wff
			#"sx_sized X /\ (sx_isNat (c_irl_len X) /\ bk_list (sxb_gl E X) (natv (c_irl_len X)))")
		(theorem F sxc_lenPCong ((E A B class)) #"A = B -> (sxc_lenP E A <-> sxc_lenP E B)"
			'(aneqd (Lsyl sx_sizedEq Lid) (aneqd (Lsyl sx_indCong (Lsyl c_irl_lenEq Lid))
				(bitrd (Lsyl sxc_listCongL (Lsyl sxb_glEq Lid)) (Lsyl sxc_listCongN (Lsyl natvEq (Lsyl c_irl_lenEq Lid)))))))
		(theorem F sxc_lenP0 ((E class)) #"sxc_lenP E sx_nil"
			'(iani sxc_nilSized (iani (mpbir (ax_mp sxc_lenNil sx_indCong) sx_isNat_Z)
				(mpbir (bitr (ax_mp sxb_glNil sxc_listCongL) (ax_mp (mEqTr (ax_mp sxc_lenNil natvEq) natv_Z) sxc_listCongN))
					sxc_list0))))
		# H an element in T, decoding to a set, sized
		(theorem F sxc_lenPS ((T E H L class))
			#"H e. T -> sx_isc_IrList T L -> ws_isSet (sxb_ap E H) -> sx_sized H -> ws_isSet H -> sxc_lenP E L -> sxc_lenP E (sx_pair H L)"
			(curried 6 (λ (h)
				(lets ((setL `(Lsyl sx_indSet ,(h 1)))
						(p (h 5))
						(sz (mp* 'sxc_pairSized (h 4) setL (h 3) `(Lsyl anl ,p)))
						(nt `(Lsyl anl (Lsyl anr ,p)))
						(c (mp* 'sxc_lenPair (h 4) setL sz))
						(lst (mp* 'sxc_cons(h 2) `(Lsyl sxb_glSet ,(h 1)) `(Lsyl anr (Lsyl anr ,p))))
						(rw `(bitrd (Lsyl sxc_listCongL ,(mp* 'sxb_glCons (h 0) (h 1) (h 2)))
							(Lsyl sxc_listCongN ,(tr `(Lsyl natvEq ,c) `(Lsyl sxa_incV ,nt))))))
					`(iand ,sz (iand (mpbird (Lsyl sx_indCong ,c) (Lsyl nat_incTy ,nt)) (mpbird ,rw ,lst)))))))
		(theorem F pub sxc_irlLen ((T E X class) (bound a b w v set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_IrList T X -> sx_isNat (c_irl_len X) /\ natv (c_irl_len X) = bk_len (sxb_gl E X)"
			(let ((ab '(!! sx_abI w v sxc_lenPCong)) (ae '(!! sx_abE w v sxc_lenPCong)))
				`(Lsyl (iand (Lsyl anl anr) (Lsyl Teqcom (Lsyl bkS_listLen (Lsyl anr anr)))) (Lsyl ,ae (!! sx_isc_IrListInd a b
					(ax_mp sxc_lenP0 (ax_mp sx_nil_set ,ab))
					(exp (exp (sylc ,ab (sylc sx_pair_set (La1i ws_setSet) (Lsyl sx_indSet (Lsyl anr anl)))
						,(mp* 'sxc_lenPS '(Lsyl sx_elOf (Lsyl anl anl)) '(Lsyl anr anl) '(Lsyl hE (Lsyl anl anl))
							'(Lsyl hS (Lsyl anl anl)) '(La1i ws_setSet) `(Lsyl ,ae (Lsyl sx_elOf anr)))))))))))
		(theorem F pub sxc_hLenP ((T E class) (bound a b w v x set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hS #"a ec. T -> sx_sized a"))
			#"sxc_hLen E T" '(!! ax_gen x (!! sxc_irlLen a b w v hE hS)))
		(theorem F pub sxc_irlList ((T E X class) (bound a b w v set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_IrList T X -> bk_list (sxb_gl E X) (bk_len (sxb_gl E X))"
			(let ((ab '(!! sx_abI w v sxc_lenPCong)) (ae '(!! sx_abE w v sxc_lenPCong)) (q '(Lsyl anr anr)))
				`(Lsyl (mpbid (Lsyl sxc_listCongN (Lsyl Teqcom (Lsyl bkS_listLen ,q))) ,q) (Lsyl ,ae (!! sx_isc_IrListInd a b
					(ax_mp sxc_lenP0 (ax_mp sx_nil_set ,ab))
					(exp (exp (sylc ,ab (sylc sx_pair_set (La1i ws_setSet) (Lsyl sx_indSet (Lsyl anr anl)))
						,(mp* 'sxc_lenPS '(Lsyl sx_elOf (Lsyl anl anl)) '(Lsyl anr anl) '(Lsyl hE (Lsyl anl anl))
							'(Lsyl hS (Lsyl anl anl)) '(La1i ws_setSet) `(Lsyl ,ae (Lsyl sx_elOf anr)))))))))))))
