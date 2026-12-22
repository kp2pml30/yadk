# The bridge of `c_p4_hlen`: the length of heap `R` against R3.1.3's `p4_hlen`, by induction on the heap list for
# every Nat `r` over `bridge/prefix`'s `sxc_hl` lemmas; past the end both are 0. Then `c_p4c_lim64` against `p4_lim64`
(define-library (bootstrap sx-compiler bridge hlen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(prefix (only (bootstrap sx-compiler bridge prefix) F) bootstrap/sx-compiler/bridge/prefix:)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (bootstrap sx-compiler export bk image) F) bootstrap/sx-compiler/export/bk/image:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (bootstrap sx-compiler decode nat lcase) F) bootstrap/sx-compiler/decode/nat/lcase:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/hlen"))
		(import-unit F bootstrap/sx-compiler/bridge/prefix:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/lcase:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F bootstrap/sx-compiler/export/bk/image:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(define (up p n) (if (= n 0) p `(Lsyl ,(up p (- n 1)) anl)))
		# the claim at `(L, R)`, for every Nat `r`, with the sizedness of `L`
		(define dh "(sx_heap sx_cz sx_Z sx_Z sx_Nil)")
		(def F local sxh_R ((L R class)) wff
			(string-append "natv (sx_arg2 (c_irl_nth_or L R " dh ")) = sxc_hl (sxb_gl sxb_heapG L) (natv R)"))
		(theorem F sxh_RCong ((L A B class)) #"A = B -> (sxh_R L A <-> sxh_R L B)" '(:steps (by cong)))
		(theorem F sxh_RIB ((L K class) (bound r x set)) #"A. r (sx_isNat r -> sxh_R L r) -> sx_isNat K -> sxh_R L K"
			(lets ((eq '(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anl anl))) (Lsyl anr anl)))
					(h `(exp (exp (exp (mpbid (Lsyl sxh_RCong ,eq)
						(Lmpd (mpbird (Lsyl sx_indCong ,eq) anr) (Lsyl anr (Lsyl anl anl)))))))))
				`(exp (!! opsUse x (Lsyl sx_indSet anr) ,(mp* `(!! get r ,h) '(Lsyl anl anl) 'anr '(Lsyl anr anl))))))
		(theorem F sxh_RI ((L K class) (bound r set)) #"A. r (sx_isNat r -> sxh_R L r) -> sx_isNat K -> sxh_R L K"
			(with-dummies (x1) '(!! sxh_RIB r)))
		(def F local sxh_A ((X class) (dummy r set)) wff #"A. r (sx_isNat r -> sxh_R X r)")
		(def F local sxh_Q ((X class)) wff #"sx_sized X /\ sxh_A X")
		(theorem F sxh_ACong ((A B class)) #"A = B -> (sxh_A A <-> sxh_A B)" '(:steps (by cong)))
		(theorem F sxh_QCong ((A B class)) #"A = B -> (sxh_Q A <-> sxh_Q B)" '(:steps (by cong)))
		(theorem F sxh_AIB ((X K class) (bound r set)) #"sxh_A X -> sx_isNat K -> sxh_R X K" '(!! sxh_RI r))
		(theorem F sxh_QA ((X K class)) #"sxh_Q X -> sx_isNat K -> sxh_R X K"
			(with-dummies (r1) '(exp (sylc sxh_AIB (Lsyl anr anl) anr))))
		(define sD '(ax_mp sx_Nil_set (ax_mp sx_Z_set (ax_mp sx_Z_set (ax_mp sx_cz_set sx_heap_set)))))
		(define dh-len '(La1i (mEqTr (ax_mp sx_arg2Node natvEq) natv_Z)))
		(theorem F sxh_Q0B ((bound r set)) #"sxh_Q sx_nil"
			(let ((c (mp* 'sxa_irlNthN '(La1i sxc_nilSized) 'sx_indSet `(La1i ,sD))))
				`(iani sxc_nilSized (!! ax_gen r
					,(tr `(Lsyl natvEq (Lsyl sxx_arg2Eq ,c)) dh-len
						(sym '(La1i (mEqTr (ax_mp sxb_glNil sxc_hlEqL) sxc_hlCz))))))))
		(theorem F sxh_Q0 () #"sxh_Q sx_nil" (with-dummies (r1) 'sxh_Q0B))
		(theorem F sxh_QSB ((H L class) (bound r set))
			#"sx_isc_Heap H -> sx_isc_IrList sxt_c_Heap L -> sxh_Q L -> sxh_Q (sx_pair H L)"
			(curried 3 (λ (h)
				(lets ((setH `(Lsyl sx_indSet ,(h 0))) (setL `(Lsyl sx_indSet ,(h 1)))
						(szP (mp* 'sxc_pairSized setH setL `(Lsyl sxc_heapSz ,(h 0)) `(Lsyl anl ,(h 2))))
						(dec `(Lsyl sxc_heapD ,(h 0))) (setHd `(Lsyl anl ,dec))
						(setTl `(Lsyl sxb_glSet ,(h 1)))
						(glC (mp* 'sxb_glCons `(Lsyl sx_isc_Heap_el ,(h 0)) (h 1) setHd))
						(u (λ (p) (up p 2)))
						# Nats r: C /\ sx_isNat r, then r = sx_Z or not
						(rz (lets ((c (tr (mp* 'c_irl_nth_orEq '(La1i mEqId) 'anr '(La1i mEqId))
									(mp* 'sxa_irlNthZ (u setH) (u setL) (u szP) `(La1i ,sD)))))
							`(exp ,(tr `(Lsyl natvEq (Lsyl sxx_arg2Eq ,c)) (sym `(Lsyl anr ,(u dec)))
								(sym (mp* 'sxc_hl0 (u setHd) (u setTl)))
								(sym `(Lsyl sxc_hlEq (mEqTrd (Lsyl natvEq anr) (La1i natv_Z))))
								(sym `(Lsyl sxc_hlEqL ,(u glC)))))))
						(rs (lets ((nr '(Lsyl anr anl)) (nz 'anr)
								(c (mp* 'sxa_irlNthS (u setH) (u setL) (u szP) `(La1i ,sD) nr (mp* 'sxc_nzHead nr nz)))
								(pr `(Lsyl nat_predTy ,nr))
								(ih `(sylc sxh_QA ,(u (h 2)) ,pr)))
							`(exp ,(tr `(Lsyl natvEq (Lsyl sxx_arg2Eq ,c)) ih
								(sym (mp* 'sxc_hlS (u setHd) (u setTl) `(Lsyl natvNat ,pr)))
								`(Lsyl sxc_hlEq (sylc sxa_predV ,nr ,nz))
								(sym `(Lsyl sxc_hlEqL ,(u glC)))))))
						(all `(!! iald r (exp (casesd ,rz ,rs)))))
					`(iand ,szP ,all)))))
		(theorem F sxh_QS ((H L class)) #"sx_isc_Heap H -> sx_isc_IrList sxt_c_Heap L -> sxh_Q L -> sxh_Q (sx_pair H L)"
			(with-dummies (r1) 'sxh_QSB))
		(theorem F sxh_allB ((X class) (bound a b w v set)) #"sx_isc_IrList sxt_c_Heap X -> sxh_Q X"
			(let ((ab '(!! sx_abI w v sxh_QCong)) (ae '(!! sx_abE w v sxh_QCong)))
				`(Lsyl ,ae (!! sx_isc_IrListInd a b (ax_mp sxh_Q0 (ax_mp sx_nil_set ,ab))
					(exp (exp (sylc ,ab (sylc sx_pair_set (La1i ws_setSet) (Lsyl sx_indSet (Lsyl anr anl)))
						,(mp* 'sxh_QS '(Lsyl sx_isc_Heap_elE (Lsyl sx_elOf (Lsyl anl anl))) '(Lsyl anr anl) `(Lsyl ,ae (Lsyl sx_elOf anr))))))))))
		(theorem F sxh_all ((X class)) #"sx_isc_IrList sxt_c_Heap X -> sxh_Q X" (with-dummies (a1 b1 w1 v1) 'sxh_allB))
		(theorem F pub sxh_hlen ((T G X H class))
			#"sx_isc_Data T X -> sx_isNat H -> natv (c_p4_hlen X H) = p4_hlen (sxb_data G X) (natv H)"
			(curried 2 (λ (h)
				(tr `(sylc sxh_QA (Lsyl sxh_all (Lsyl c_p4_heapsTy ,(h 0))) ,(h 1))
					`(Lsyl sxc_hlEqL (Lsyl sxc_p4_heaps ,(h 0)))))))
		# the bound of the 64-bit accesses: `nat_sub` by 7, at 0 when there are fewer
		(theorem F pub sxh_lim64 ((X class)) #"sx_isNat X -> natv (c_p4c_lim64 X) = p4_lim64 (natv X)"
			(lets ((s7 `(La1i ,(sxb-isnat 7))) (v7 (sxb-natv 7)))
				`(casesd
					(exp ,(tr `(Lsyl natvEq ,(mp* 'sxa_subZ 'anl s7 'anr)) '(La1i natv_Z)
						(sym `(Lsyl p4_lim64Small (mpbid (Lsyl ordLtCongR ,v7) anr)))))
					(exp ,(sym (mp* 'p4_lim64Sub `(Lsyl natvNat (sylc nat_subTy anl ,s7))
						(tr `(Lsyl Taddeq1 ,(sym v7)) (mp* 'sxa_subV 'anl s7 'anr))))))))))
