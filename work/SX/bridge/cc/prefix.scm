# The bridge of `c_p4_prefix`: the prefix sums of the heap lengths against R3.1.3's `p4_prefix`, a `bk_sum` over the
# lengths graph. The old side splits the first term off a sum over `ir_pair A B` (`sxc_split`, by Nat induction,
# over the shift of `bk_at` along the list); the SX side is an induction on the heap list for every Nat `r`.
# This discharges `arith`'s premise `sxc_hPre`
(define-library (SX bridge cc prefix)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(SX bridge nat tac)
		(prefix (only (R3.1.3 top step) F) R3.1.3/top/step:)
		(prefix (only (SX bridge cc heap) F) SX/bridge/cc/heap:)
		(prefix (only (SX bridge bytes) F) SX/bridge/bytes:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/prefix"))
		(import-unit F R3.1.3/top/step:F)
		(import-unit F SX/bridge/cc/heap:F)
		(import-unit F SX/bridge/bytes:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		# the length at index I of a heap chain L, and the graph of all of them (`p4_hlen`, `p4_lengths` at `p4_heaps D`)
		(def F sxc_hl ((L I class)) class #"bk_fst (bk_snd (bk_at L I))")
		(def F sxc_fl ((L class) (dummy i n set)) class #"relationClass i n (n = sxc_hl L i)")
		(theorem F sxc_hlEq ((L A B class)) #"A = B -> sxc_hl L A = sxc_hl L B" '(:steps (by cong)))
		(theorem F sxc_hlEqL ((L K A class)) #"L = K -> sxc_hl L A = sxc_hl K A" '(:steps (by cong)))
		(theorem F sxc_flEq ((L K class)) #"L = K -> sxc_fl L = sxc_fl K" '(:steps (by cong)))
		(theorem F sxc_xatB ((L class) (i set) (bound c e t s set)) #"x_at (sxc_fl L) i = sxc_hl L i"
			'(ax_mp (!! ax_gen c (!! relationAt t s (exp (Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl sxc_hlEq (Lsyl (bi2i mSetEq) anl))))))
				(ax_mp r34t_fstS (!! xi_xatSet c e))))
		(theorem F sxc_xatNB ((L I class) (bound x set)) #"pNat I -> x_at (sxc_fl L) I = sxc_hl L I"
			(with-dummies (c1 e1 t1 s1)
				`(!! opsUseNat x Lid (mEqTrd (Lsyl x_atCong (Lsyl Teqcom ,(an 'r 'r)))
					(mEqTrd (La1i sxc_xatB) (Lsyl sxc_hlEq ,(an 'r 'r)))))))
		(theorem F sxc_xatN ((L I class)) #"pNat I -> x_at (sxc_fl L) I = sxc_hl L I" (with-dummies (x1) 'sxc_xatNB))
		# no element at J: `bk_at` is empty
		# R3.1.3/top/main's `r34t_atIs` (that unit is the whole top tree)
		(theorem F sxc_atIs ((L N X class)) #"bk_nth L N X -> bk_at L N = X"
			'(!! eex l1 @ !! eex r1 @ !! eex x1 @ mEqTrd
				(Lsyl bkS_nthAt (Lmpd anr (Lmpd (La1i mEqId) (Lsyl bkS_LnthI anll)))) anlr))
		(theorem F sxc_atNoneB ((L J class) (bound x j z w set)) #"~ E. x bk_nth L J x -> bk_at L J = mz"
			(let ((b '(!! eex j (!! eex w (Lsyl (!! put x (exp (mpbird (Lsyl bkS_LnthCongX (Lsyl (bi2i mSetEq) anl)) anr)))
						(mpbid (Lsyl bkS_LnthCongJ (Lsyl anl anl)) (Lsyl anr anl)))))))
				`(!! mAbsCond z (ibid (exp (sylc absurd anl (Lsyl ,b anr))) (exp (sylc absurd anr (La1i eqid)))))))
		(theorem F sxc_atNone ((L J class) (bound x set)) #"~ E. x bk_nth L J x -> bk_at L J = mz"
			(with-dummies (j1 z1 w1) '(!! sxc_atNoneB x)))
		(theorem F sxc_noNthCz ((I class) (bound x set)) #"~ E. x bk_nth cz I x"
			'(mt (!! eex x (sylc absurd (La1i r34t_nthCz) Lid)) (notnot1 tru)))
		(define mz-bot '(sylc absurd (Lsyl opNonEmpty (Lsyl anr anl)) (Lsyl (bi2i ir_emptyCz) (Lsyl anl anl))))
		(theorem F sxc_fstMzB ((bound z x a b set)) #"bk_fst mz = mz"
			`(ax_mp tru (!! mAbsCond z (ibid (exp (Lsyl (!! eex x (!! eex a (!! eex b ,mz-bot))) anr)) (exp (sylc absurd anr (La1i eqid)))))))
		(theorem F sxc_sndMzB ((bound z x a b set)) #"bk_snd mz = mz"
			`(ax_mp tru (!! mAbsCond z (ibid (exp (Lsyl (!! eex x (!! eex a (!! eex b ,mz-bot))) anr)) (exp (sylc absurd anr (La1i eqid)))))))
		(theorem F sxc_hlCzB ((I class) (bound x set)) #"sxc_hl cz I = mz"
			(with-dummies (z1 x1 a1 b1 z2 x2 a2 b2)
				'(mEqTr (ax_mp (ax_mp (ax_mp (!! sxc_noNthCz x) (!! sxc_atNone x)) bkS_fsndCong) bkS_ffstCong)
					(mEqTr (ax_mp sxc_sndMzB bkS_ffstCong) sxc_fstMzB))))
		(theorem F sxc_hlCz ((I class)) #"sxc_hl cz I = mz" (with-dummies (x1) 'sxc_hlCzB))
		# the shift of `bk_nth` and `bk_at` along a cons
		(theorem F sxc_nthSp ((a b p set) (N X class) (bound l r x set))
			#"zOp a b p -> pNat N -> (bk_nth p (ms N) X <-> bk_nth b N X)"
			'(exp (!! exeqd l (!! exeqd r (!! exeqd x (aneq1d (aneq1d (Lsyl bkS_LshGet (sylc bkS_LshInd anl anr)))))))))
		(theorem F sxc_nthSB ((A B N X class) (bound a b p set))
			#"ir_isSet A -> ir_isSet B -> pNat N -> (bk_nth (ir_pair A B) (ms N) X <-> bk_nth B N X)"
			(lets ((c (λ (p) `(Lsyl ,p (Lsyl anl (Lsyl anl anl)))))
					(aA '(Lsyl anr (Lsyl anl anl))) (bB '(Lsyl anr anl)) (pp 'anr)
					(eq `(mEqTrd (sylc ir_pairEq (Lsyl Teqcom ,aA) (Lsyl Teqcom ,bB)) (Lsyl Teqcom ,pp))))
				(with-dummies (l1 r1 x1)
					`(exp (exp (!! ir_use a (Lsyl anl anl) (!! ir_use b (Lsyl anr (Lsyl anl anl)) (!! ir_use p (La1i (! ir_catPS a b))
						(bitrd (Lsyl bkS_LnthCongL ,eq) (bitrd (sylc sxc_nthSp (Lsyl (bi2i ir_pairOp) ,pp) ,(c 'anr)) (Lsyl bkS_LnthCongL ,bB)))))))))))
		(theorem F sxc_nthS ((A B N X class)) #"ir_isSet A -> ir_isSet B -> pNat N -> (bk_nth (ir_pair A B) (ms N) X <-> bk_nth B N X)"
			(with-dummies (a1 b1 p1) 'sxc_nthSB))
		(theorem F sxc_atS ((A B N class) (bound x set))
			#"ir_isSet A -> ir_isSet B -> pNat N -> bk_at (ir_pair A B) (ms N) = bk_at B N"
			(curried 3 (λ (h)
				(let ((sh (λ (k) `(Lsyl ,(h k) anr))) (sl (λ (k) `(Lsyl ,(h k) anl))))
					`(casesd
						(Lcom12 (!! eex x (exp (mEqTrd (Lsyl sxc_atIs (mpbird ,(mp* 'sxc_nthS (sh 0) (sh 1) (sh 2)) anl))
							(Lsyl Teqcom (Lsyl sxc_atIs anl))))))
						(exp (mEqTrd (Lsyl (!! sxc_atNone x) (mpbird (noteqd (Lsyl (!! exeqd x ,(mp* 'sxc_nthS (h 0) (h 1) (h 2))) anl)) anr))
							(Lsyl Teqcom (Lsyl (!! sxc_atNone x) anr)))))))))
		(theorem F sxc_hlS ((A B N class))
			#"ir_isSet A -> ir_isSet B -> pNat N -> sxc_hl (ir_pair A B) (ms N) = sxc_hl B N"
			(with-dummies (x1)
				(curried 3 (λ (h) `(Lsyl bkS_ffstCong (Lsyl bkS_fsndCong ,(mp* 'sxc_atS (h 0) (h 1) (h 2))))))))
		(theorem F sxc_hl0 ((A B class)) #"ir_isSet A -> ir_isSet B -> sxc_hl (ir_pair A B) mz = bk_fst (bk_snd A)"
			'(exp (Lsyl bkS_ffstCong (Lsyl bkS_fsndCong (Lsyl sxc_atIs (sylc r34t_nthHead anl anr))))))
		# every index of L has a natural length
		(def F sxc_natsP ((L class) (dummy i set)) wff #"A. i (pNat i -> pNat (sxc_hl L i))")
		(theorem F sxc_natsIB ((L I class) (bound x set)) #"sxc_natsP L -> pNat I -> pNat (sxc_hl L I)"
			(let ((xI (an 'r 'r)))
				`(exp (!! opsUseNat x anr (mpbid (Lsyl bNatCong (Lsyl sxc_hlEq ,xI))
					(Lmpd (mpbird (Lsyl bNatCong ,xI) (Lsyl anr anl)) (Lsyl (!! eal x) (Lsyl anl anl))))))))
		(theorem F sxc_natsI ((L I class)) #"sxc_natsP L -> pNat I -> pNat (sxc_hl L I)" (with-dummies (x1) 'sxc_natsIB))
		# a sum over the empty chain
		(def F sxc_czP ((K class)) wff #"bk_sum (sxc_fl cz) K = mz")
		(theorem F sxc_czPCong ((X Y class)) #"X = Y -> (sxc_czP X <-> sxc_czP Y)" '(Lsyl Teqeq1 bkS_ucong))
		(theorem F sxc_sumCzB ((K class) (bound x y set)) #"pNat K -> bk_sum (sxc_fl cz) K = mz"
			'(sylc (!! interpIndD x y sxc_czPCong sxc_czPCong sxc_czPCong sxc_czPCong (La1i bkS_sumZero)
					(exp (mEqTrd (Lsyl bkS_sumSucc (Lsyl anr anl)) (mEqTrd (Taddeqd anr (mEqTrd (Lsyl sxc_xatN (Lsyl anr anl)) (La1i sxc_hlCz)))
						(Dadd02 (La1i pZeroNat))))))
				Lid Lid))
		(theorem F sxc_sumCz ((K class)) #"pNat K -> bk_sum (sxc_fl cz) K = mz" (with-dummies (x1 y1) 'sxc_sumCzB))
		# the first term off a sum over a cons
		(def F sxc_splitP ((A B K class)) wff
			#"bk_sum (sxc_fl (ir_pair A B)) (ms K) = pAdd (sxc_hl (ir_pair A B) mz) (bk_sum (sxc_fl B) K)")
		(theorem F sxc_splitPCong ((A B X Y class)) #"X = Y -> (sxc_splitP A B X <-> sxc_splitP A B Y)" '(:steps (by cong)))
		(theorem F sxc_splitB ((A B K class) (bound x y set))
			#"ir_isSet A -> ir_isSet B -> pNat (sxc_hl (ir_pair A B) mz) -> sxc_natsP B -> pNat K -> sxc_splitP A B K"
			(lets ((g (λ (k) `(Lsyl ,(proj k 4) (Lsyl anl anl))))
					(ny '(Lsyl anr anl))
					(h0 (proj 2 4))
					(b `(mEqTrd (Lsyl bkS_sumSucc (La1i pZeroNat)) (mEqTrd (Taddeqd (La1i bkS_sumZero) (La1i (sxc_xatN pZeroNat)))
						(mEqTrd (Dadd01 ,h0) (mEqTrd (Lsyl Teqcom (Dadd02 ,h0)) (Taddeq2d (La1i (ax_mp bkS_sumZero Teqcom))))))))
					(s `(exp ,(tr '(Lsyl bkS_sumSucc (Lsyl pSuccNat (Lsyl anr anl)))
						`(Taddeqd anr (mEqTrd (Lsyl sxc_xatN (Lsyl pSuccNat ,ny)) ,(mp* 'sxc_hlS (g 0) (g 1) ny)))
						`(Daddass ,(g 2) (La1i bkS_sumNat) (sylc sxc_natsI ,(g 3) ,ny))
						`(Taddeq2d (Lsyl Teqcom (mEqTrd (Lsyl bkS_sumSucc ,ny) (Taddeq2d (Lsyl sxc_xatN ,ny))))))))
					(ind `(!! interpIndD x y sxc_splitPCong sxc_splitPCong sxc_splitPCong sxc_splitPCong ,b ,s)))
				(curried 5 (λ (h) `(sylc ,ind (iand (iand (iand ,(h 0) ,(h 1)) ,(h 2)) ,(h 3)) ,(h 4))))))
		(theorem F sxc_split ((A B K class))
			#"ir_isSet A -> ir_isSet B -> pNat (sxc_hl (ir_pair A B) mz) -> sxc_natsP B -> pNat K -> sxc_splitP A B K"
			(with-dummies (x1 y1) 'sxc_splitB))
		(theorem F sxc_finNat ((k set) (bound n set)) #"finiteNat k -> pNat k"
			'(!! put n (exp (iand (mpbird (Lsyl bFin anl) anr) (Lsyl (bi2i mSetEq) anl)))))
		# a decoded heap is a set whose length field is the SX one's
		(theorem F sxc_heapEq ((A B class)) #"A = B -> sxb_heap A = sxb_heap B" '(:steps (by cong)))
		(theorem F sxc_natlS ((X class)) #"sx_isList sxt_Nat X -> ws_isSet (sxb_ix (sxb_natl X))"
			(with-dummies (i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1 i2 y2 z2 b2 a2 c2 d2 x2 l2 w2 v2 k2)
				'(sylc sxb_setEq sxb_bytesIx (sxb_bytesSet sxb_natTE))))
		(theorem F sxc_heapDec ((X class) (bound y set))
			#"sx_isc_Heap X -> ws_isSet (sxb_ap sxb_heapG X) /\ bk_fst (bk_snd (sxb_ap sxb_heapG X)) = natv (sx_arg2 X)"
			(lets ((inv '(Lsyl anr sx_isc_HeapInv))
					(sI `(Lsyl sxb_idxSet (Lsyl anl ,inv)))
					(sN `(Lsyl ws_natSet (Lsyl natvNat (Lsyl anl (Lsyl anr ,inv)))))
					(sB `(Lsyl sxc_natlS (Lsyl anr (Lsyl anr ,inv))))
					(sP `(sylc ir_pairIsSet ,sN ,sB))
					(sH `(sylc ir_pairIsSet ,sI ,sP))
					(ap `(sylc (!! sxb_apFn y sxc_heapEq) sx_indSet ,sH)))
				`(iand (sylc sxb_setEq (Lsyl Teqcom ,ap) ,sH)
					,(tr `(Lsyl bkS_ffstCong (Lsyl bkS_fsndCong ,ap)) `(Lsyl bkS_ffstCong (sylc r34t_fsnd ,sI ,sP)) `(sylc r34t_ffst ,sN ,sB)))))
		(theorem F sxc_heapSz ((X class)) #"sx_isc_Heap X -> sx_sized X" (with-dummies (i1 y1 z1 w1 v1 x1 a1 b1 c1) 'sxc_heapSized))
		(theorem F sxc_nzHead ((X class)) #"sx_isNat X -> ~ X = sx_Z -> ~ sx_head X = sym_Z"
			(let ((c (λ (s) `(exp (mpbird (noteqd (Lsyl Teqeq1 (Lsyl anl anr))) (La1i (sxn_necom ,s)))))))
				`(exp (Lmpd (Lsyl sx_isNatInv anl)
					(eord (eord (exp (sylc absurd (Lsyl anr anl) anr)) ,(c 'sym_Z_ne_B0)) ,(c 'sym_Z_ne_B1))))))
		# the case equations of `c_p4_prefix_heaps`
		(theorem F sxc_preNil ((R class)) #"ws_isSet R -> c_p4_prefix_heaps sx_nil R = sx_Z"
			(tr '(sylc c_p4_prefix_heaps_eq (La1i sx_nil_set) Lid)
				'(La1i (ax_mp (mpbir (ax_mp ws_fstPr sx_sizedEq) sxc_nilSized) ws_ifT))
				'(La1i (ax_mp (mEqTr (ax_mp ws_fstPr sx_headEq) sx_headNode) ws_ifT))))
		(define pair-head '(mEqTr (ax_mp ws_fstPr sx_headEq) sx_headNode))
		(define not-nil `(La1i (ax_mp (mtbir (ax_mp ,pair-head Teqeq1) sym_pair_ne_nil) ws_ifF)))
		(theorem F sxc_preZ ((H L class))
			#"ws_isSet H -> ws_isSet L -> sx_sized (sx_pair H L) -> c_p4_prefix_heaps (sx_pair H L) sx_Z = sx_Z"
			(curried 3 (λ (h)
				(tr `(sylc c_p4_prefix_heaps_eq (sylc sx_pair_set ,(h 0) ,(h 1)) (La1i sx_Z_set))
					`(Lsyl ws_ifT (mpbird (La1i (ax_mp ws_fstPr sx_sizedEq)) ,(h 2))) not-nil
					'(La1i (ax_mp (mEqTr (ax_mp ws_sndPr sx_headEq) sx_headNode) ws_ifT))))))
		(theorem F sxc_preS ((H L R class))
			#"ws_isSet H -> ws_isSet L -> ws_isSet R -> sx_sized (sx_pair H L) -> ~ sx_head R = sym_Z -> c_p4_prefix_heaps (sx_pair H L) R = nat_add (sx_arg2 H) (c_p4_prefix_heaps L (nat_pred R))"
			(curried 5 (λ (h)
				(let ((a1 '(mEqTr (ax_mp ws_fstPr sxx_arg1Eq) sx_arg1Node)) (a2 '(mEqTr (ax_mp ws_fstPr sxx_arg2Eq) sx_arg2Node)))
					(tr `(sylc c_p4_prefix_heaps_eq (sylc sx_pair_set ,(h 0) ,(h 1)) ,(h 2))
						`(Lsyl ws_ifT (mpbird (La1i (ax_mp ws_fstPr sx_sizedEq)) ,(h 3))) not-nil
						`(Lsyl ws_ifF (mpbird (noteqd (La1i (ax_mp (ax_mp ws_sndPr sx_headEq) Teqeq1))) ,(h 4)))
						`(La1i (ax_mp (mEqTr c_p4_prefix_heaps__rc_app (ax_mp (ax_mp (ax_mp ws_sndPr nat_predEq) (ax_mp ,a2 ws_prEq)) c_p4_prefix_heaps__rcEq))
							(ax_mp (ax_mp ,a1 sxx_arg2Eq) nat_addEq))))))))))
