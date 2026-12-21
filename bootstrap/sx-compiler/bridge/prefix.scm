# The bridge of `c_p4_prefix`: the prefix sums of the heap lengths against R3.1.3's `p4_prefix`, a `bk_sum` over the
# lengths graph. The old side splits the first term off a sum over `ir_pair A B` (`sxc_split`, by Nat induction,
# over the shift of `bk_at` along the list); the SX side is an induction on the heap list for every Nat `r`.
# This discharges `arith`'s premise `sxc_hPre`
(define-library (bootstrap sx-compiler bridge prefix)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(prefix (only (e2e step) F) e2e/step:)
		(prefix (only (bootstrap sx-compiler bridge heap) F) bootstrap/sx-compiler/bridge/heap:)
		(prefix (only (bootstrap sx-compiler decode bytes) F) bootstrap/sx-compiler/decode/bytes:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/prefix"))
		(import-unit F e2e/step:F)
		(import-unit F bootstrap/sx-compiler/bridge/heap:F)
		(import-unit F bootstrap/sx-compiler/decode/bytes:F)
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
		# e2e/main's `r34t_atIs` (that unit is the whole top tree)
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
		(theorem F sxc_finNatB ((k set) (bound n set)) #"finiteNat k -> pNat k"
			'(!! put n (exp (iand (mpbird (Lsyl bFin anl) anr) (Lsyl (bi2i mSetEq) anl)))))
		(theorem F sxc_finNat ((k set)) #"finiteNat k -> pNat k" (with-dummies (n1) 'sxc_finNatB))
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
					(sX `(Lsyl ws_natSet (Lsyl natvNat (Lsyl anl (Lsyl anr (Lsyl anr ,inv))))))
					(sB `(Lsyl sxc_natlS (Lsyl anr (Lsyl anr (Lsyl anr ,inv)))))
					(sXB `(sylc ir_pairIsSet ,sX ,sB))
					(sP `(sylc ir_pairIsSet ,sN ,sXB))
					(sH `(sylc ir_pairIsSet ,sI ,sP))
					(ap `(sylc (!! sxb_apFn y sxc_heapEq) sx_indSet ,sH)))
				`(iand (sylc sxb_setEq (Lsyl Teqcom ,ap) ,sH)
					,(tr `(Lsyl bkS_ffstCong (Lsyl bkS_fsndCong ,ap)) `(Lsyl bkS_ffstCong (sylc r34t_fsnd ,sI ,sP)) `(sylc r34t_ffst ,sN ,sXB)))))
		(theorem F sxc_heapSz ((X class)) #"sx_isc_Heap X -> sx_sized X" 'sx_isc_HeapSized)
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
							(ax_mp (ax_mp ,a1 sxx_arg2Eq) nat_addEq))))))))
		# the induction on the heap list, for every Nat `r`
		(def F sxc_preR ((L R class)) wff
			#"sx_isNat (c_p4_prefix_heaps L R) /\ natv (c_p4_prefix_heaps L R) = bk_sum (sxc_fl (sxb_gl sxb_heapG L)) (natv R)")
		(theorem F sxc_preRCong ((L A B class)) #"A = B -> (sxc_preR L A <-> sxc_preR L B)"
			'(aneqd (Lsyl sx_indCong (sylc c_p4_prefix_heapsEq (La1i mEqId) Lid))
				(Teqeqd (Lsyl natvEq (sylc c_p4_prefix_heapsEq (La1i mEqId) Lid)) (Lsyl bkS_ucong (Lsyl natvEq Lid)))))
		(theorem F sxc_preRIB ((L K class) (bound r x set)) #"A. r (sx_isNat r -> sxc_preR L r) -> sx_isNat K -> sxc_preR L K"
			(lets ((eq '(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anl anl))) (Lsyl anr anl)))
					(h `(exp (exp (exp (mpbid (Lsyl sxc_preRCong ,eq)
						(Lmpd (mpbird (Lsyl sx_indCong ,eq) anr) (Lsyl anr (Lsyl anl anl)))))))))
				`(exp (!! opsUse x (Lsyl sx_indSet anr) ,(mp* `(!! get r ,h) '(Lsyl anl anl) 'anr '(Lsyl anr anl))))))
		(theorem F sxc_preRI ((L K class) (bound r set)) #"A. r (sx_isNat r -> sxc_preR L r) -> sx_isNat K -> sxc_preR L K"
			(with-dummies (x1) '(!! sxc_preRIB r)))
		(def F sxc_preA ((X class) (dummy r set)) wff #"A. r (sx_isNat r -> sxc_preR X r)")
		(def F sxc_preQ ((X class)) wff #"sx_sized X /\ (sxc_natsP (sxb_gl sxb_heapG X) /\ sxc_preA X)")
		(theorem F sxc_preRCongL ((A B R class)) #"A = B -> (sxc_preR A R <-> sxc_preR B R)" '(:steps (by cong)))
		(theorem F sxc_natsPCong ((A B class)) #"A = B -> (sxc_natsP A <-> sxc_natsP B)" '(:steps (by cong)))
		(theorem F sxc_preACong ((A B class)) #"A = B -> (sxc_preA A <-> sxc_preA B)" '(:steps (by cong)))
		(theorem F sxc_preQCong ((A B class)) #"A = B -> (sxc_preQ A <-> sxc_preQ B)" '(:steps (by cong)))
		(theorem F sxc_preAIB ((X K class) (bound r set)) #"sxc_preA X -> sx_isNat K -> sxc_preR X K" '(!! sxc_preRI r))
		(theorem F sxc_preQA ((X K class)) #"sxc_preQ X -> sx_isNat K -> sxc_preR X K"
			(with-dummies (r1) '(exp (sylc sxc_preAIB (Lsyl anr (Lsyl anr anl)) anr))))
		(theorem F sxc_heapD ((X class))
			#"sx_isc_Heap X -> ws_isSet (sxb_ap sxb_heapG X) /\ bk_fst (bk_snd (sxb_ap sxb_heapG X)) = natv (sx_arg2 X)"
			(with-dummies (y1) 'sxc_heapDec))
		(theorem F sxc_preQ0B ((bound i r set)) #"sxc_preQ sx_nil"
			(lets ((c '(Lsyl sxc_preNil sx_indSet))
					(eqv (tr `(Lsyl natvEq ,c) '(La1i natv_Z) (sym '(Lsyl sxc_sumCz natvNat))
						'(La1i (ax_mp (ax_mp (ax_mp sxb_glNil Teqcom) sxc_flEq) bkLc_k_bk_sum_0)))))
				`(iani sxc_nilSized (iani
					(!! ax_gen i (a1i (mpbir (ax_mp (mEqTr (ax_mp sxb_glNil sxc_hlEqL) sxc_hlCz) bNatCong) pZeroNat)))
					(!! ax_gen r (iand (mpbird (Lsyl sx_indCong ,c) (La1i sx_isNat_Z)) ,eqv))))))
		(theorem F sxc_preQ0 () #"sxc_preQ sx_nil" (with-dummies (i1 r1) 'sxc_preQ0B))
		(define (up p n) (if (= n 0) p `(Lsyl ,(up p (- n 1)) anl)))
		(theorem F sxc_preQSB ((H L class) (bound i k r set))
			#"sx_isc_Heap H -> sx_isc_IrList sxt_c_Heap L -> sxc_preQ L -> sxc_preQ (sx_pair H L)"
			(curried 3 (λ (h)
				(lets ((setH `(Lsyl sx_indSet ,(h 0))) (setL `(Lsyl sx_indSet ,(h 1)))
						(szP (mp* 'sxc_pairSized setH setL `(Lsyl sxc_heapSz ,(h 0)) `(Lsyl anl ,(h 2))))
						(natsL `(Lsyl anl (Lsyl anr ,(h 2)))) (dec `(Lsyl sxc_heapD ,(h 0))) (setHd `(Lsyl anl ,dec))
						(nA2 `(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl sx_isc_HeapInv ,(h 0))))))
						(setTl `(Lsyl sxb_glSet ,(h 1)))
						(glC (mp* 'sxb_glCons `(Lsyl sx_isc_Heap_el ,(h 0)) (h 1) setHd))
						(hl0b (tr (mp* 'sxc_hl0 setHd setTl) `(Lsyl anr ,dec)))
						(hl0 (tr `(Lsyl sxc_hlEqL ,glC) hl0b))
						# indices: C /\ pNat i, then i = mz or i = ms k
						(cz `(exp (mpbird (Lsyl bNatCong ,(tr '(Lsyl sxc_hlEq anr) (up hl0 2))) (Lsyl natvNat ,(up nA2 2)))))
						(cs (lets ((pk (quote (Lsyl sxc_finNat (Lsyl anl anl)))) (ik '(Lsyl anr anl)) (c2 (λ (p) `(Lsyl ,p (Lsyl anl anr)))))
							`(Lcom12 (!! eex k (exp (mpbird (Lsyl bNatCong ,(tr `(Lsyl sxc_hlEqL ,(c2 glC)) `(Lsyl sxc_hlEq ,ik)
									(mp* 'sxc_hlS (c2 setHd) (c2 setTl) pk)))
								(sylc sxc_natsI ,(c2 natsL) ,pk)))))))
						(nats `(!! iald i (exp (Lmpd (Lsyl r34t_natCase anr) (eord ,cz ,cs)))))
						# Nats r: C /\ sx_isNat r, then r = sx_Z or not
						(rz (lets ((c (tr '(sylc c_p4_prefix_heapsEq (La1i mEqId) anr) (mp* 'sxc_preZ (up setH 2) (up setL 2) (up szP 2)))))
							`(exp (iand (mpbird (Lsyl sx_indCong ,c) (La1i sx_isNat_Z))
								,(tr `(Lsyl natvEq ,c) '(La1i natv_Z) '(La1i (ax_mp bkS_sumZero Teqcom))
									`(Lsyl bkS_ucong ,(sym (tr '(Lsyl natvEq anr) '(La1i natv_Z)))))))))
						(rs (lets ((nr '(Lsyl anr anl)) (nz 'anr) (u (λ (p) (up p 2)))
								(c (mp* 'sxc_preS (u setH) (u setL) `(Lsyl sx_indSet ,nr) (u szP) (mp* 'sxc_nzHead nr nz)))
								(pr `(Lsyl nat_predTy ,nr))
								(ih `(sylc sxc_preQA ,(u (h 2)) ,pr))
								(pnH `(mpbird (Lsyl bNatCong ,(u hl0b)) (Lsyl natvNat ,(u nA2))))
								(sp (mp* 'sxc_split (u setHd) (u setTl) pnH (u natsL) `(Lsyl natvNat ,pr))))
							`(exp (iand (mpbird (Lsyl sx_indCong ,c) (sylc nat_addTy ,(u nA2) (Lsyl anl ,ih)))
								,(tr `(Lsyl natvEq ,c) `(sylc sxa_addV ,(u nA2) (Lsyl anl ,ih)) `(Taddeq2d (Lsyl anr ,ih))
									`(sylc pAddEq ,(sym (u hl0b)) (La1i mEqId)) (sym sp)
									`(Lsyl bkS_ucong (sylc sxa_predV ,nr ,nz))
									`(Lsyl bkLc_k_bk_sum_0 (Lsyl sxc_flEq ,(sym (u glC)))))))))
						(all `(!! iald r (exp (casesd ,rz ,rs)))))
					`(iand ,szP (iand ,nats ,all))))))
		(theorem F sxc_preQS ((H L class)) #"sx_isc_Heap H -> sx_isc_IrList sxt_c_Heap L -> sxc_preQ L -> sxc_preQ (sx_pair H L)"
			(with-dummies (i1 k1 r1) 'sxc_preQSB))
		(theorem F sxc_preAllB ((X class) (bound a b w v set)) #"sx_isc_IrList sxt_c_Heap X -> sxc_preQ X"
			(let ((ab '(!! sx_abI w v sxc_preQCong)) (ae '(!! sx_abE w v sxc_preQCong)))
				`(Lsyl ,ae (!! sx_isc_IrListInd a b (ax_mp sxc_preQ0 (ax_mp sx_nil_set ,ab))
					(exp (exp (sylc ,ab (sylc sx_pair_set (La1i ws_setSet) (Lsyl sx_indSet (Lsyl anr anl)))
						,(mp* 'sxc_preQS '(Lsyl sx_isc_Heap_elE (Lsyl sx_elOf (Lsyl anl anl))) '(Lsyl anr anl) `(Lsyl ,ae (Lsyl sx_elOf anr))))))))))
		(theorem F sxc_preAll ((X class)) #"sx_isc_IrList sxt_c_Heap X -> sxc_preQ X" (with-dummies (a1 b1 w1 v1) 'sxc_preAllB))
		(theorem F pub sxc_pre0 ((G T X R class))
			#"sx_isc_Data T X -> sx_isNat R -> sx_isNat (c_p4_prefix X R) /\ natv (c_p4_prefix X R) = p4_prefix (sxb_data G X) (natv R)"
			(curried 2 (λ (h)
				(lets ((q `(Lsyl sxc_preAll (Lsyl c_p4_heapsTy ,(h 0))))
						(p `(sylc sxc_preQA ,q ,(h 1))))
					`(iand (Lsyl anl ,p) ,(tr `(Lsyl anr ,p) `(Lsyl bkLc_k_bk_sum_0 (Lsyl sxc_flEq (Lsyl sxc_p4_heaps ,(h 0))))))))))
		(theorem F pub sxc_hPreP ((G T class)) #"sxc_hPre G T" (with-dummies (x1 y1) '(ax_gen (ax_gen sxc_pre0))))))
