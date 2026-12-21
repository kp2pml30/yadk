# The direct handle of a byte access: R3.1.3's `p4c_direct` at index `U` holds exactly at the heap index
# `c_p4c_direct` computes, given that its handles are distinct (`p4c_unique`, a conjunct of `p4c_heapsOk`), that some
# handle is direct there (`p4c_op1`, `p4c_eff1`), and that the definitions list `X7` holds the definition at `U`
(define-library (bootstrap sx-compiler bridge dir)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(bootstrap sx-compiler bridge cases)
		(prefix (only (bootstrap sx-compiler bridge hlen) F) bootstrap/sx-compiler/bridge/hlen:)
		(prefix (only (bootstrap sx-compiler bridge pred) F) bootstrap/sx-compiler/bridge/pred:)
		(prefix (only (bootstrap sx-compiler bridge ins) F) bootstrap/sx-compiler/bridge/ins:)
		(prefix (only (bootstrap sx-compiler bridge uix) F) bootstrap/sx-compiler/bridge/uix:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/dir"))
		(import-unit F bootstrap/sx-compiler/bridge/hlen:F)
		(import-unit F bootstrap/sx-compiler/bridge/pred:F)
		(import-unit F bootstrap/sx-compiler/bridge/ins:F)
		(import-unit F bootstrap/sx-compiler/bridge/uix:F)
		(define (cat xs) (apply string-append xs))
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(define (up p n) (if (= n 0) p `(Lsyl ,(up p (- n 1)) anl)))
		(define (L x) `(Lsyl ,x anl))
		# the decoded `ir_fMem h`, `ir_pair cz k` and `ir_op (ir_fMem h) cz k` are sets for sets `h`, `k`
		(define fM (ps (nset 9) st1))
		(define ck (ps cz1 st1))
		(define oS (ps cz1 (ps fM ck)))
		# an op decoding to `ir_fMem h` is `fMem` of an index decoding to `h`
		(define (opq X) (cat (list "(sxb_op G " X " = ir_fMem h -> sx_head " X " = sym_fMem /\\ (sx_isc_Idx (sx_arg1 " X ") /\\ h = sxb_idx (sx_arg1 " X ")))")))
		(theorem F sxh_opMemCg ((G X Y class) (h set)) (cat (list "X = Y -> (" (opq "X") " <-> " (opq "Y") ")"))
			`(imeqd (Lsyl Teqeq1 sxb_opCg) (aneqd ,(hq 'Lid) (aneqd (Lsyl sx_indCong sxx_arg1Eq) (Lsyl Teqeq2 (Lsyl sxb_idxEq sxx_arg1Eq))))))
		(theorem F sxh_opMem ((T G X class) (h set) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			(cat (list "sx_isc_Op T X -> " (opq "X")))
			(op-ind 'sxh_opMemCg
				(λ (k e tag r)
					(if (eq? k 'fMem)
						(lets ((eq `(mEqTrd (Lsyl Teqcom ,e) anr))
								(inj (app 'ir_pairInjC (nset 9) (L r) (nset 9) st1 eq)))
							`(exp (iand ,hd (iand (mpbird (Lsyl sx_indCong (La1i sx_arg1Node)) anl)
								(mEqTrd (Lsyl Teqcom (Lsyl anr ,inj)) (Lsyl sxb_idxEq (La1i (ax_mp sx_arg1Node Teqcom))))))))
						`(exp (sylc absurd ,(app 'ir_pairNe1 (nset tag) (L r) (nset 9) st1 (nne tag 9)) (mEqTrd (Lsyl Teqcom ,e) anr)))))))
		# an index list decoding to `cz` is `nil`
		(theorem F sxh_ilNilCg ((X Y class)) #"X = Y -> ((sxb_il X = cz -> sx_head X = sym_nil) <-> (sxb_il Y = cz -> sx_head Y = sym_nil))"
			`(imeqd (Lsyl Teqeq1 sxb_ilEq) ,(hq 'Lid)))
		(theorem F sxh_ilNilB ((B class) (bound a b w v set)) #"sx_isc_IrList sxt_c_Idx B -> sxb_il B = cz -> sx_head B = sym_nil"
			(lets ((ab '(!! sx_abI w v sxh_ilNilCg)) (ae '(!! sx_abE w v sxh_ilNilCg))
					(ia '(Lsyl sx_isc_Idx_elE (Lsyl sx_elOf (Lsyl anl anl))))
					(ilc `(sylc sxb_ilCons ,ia (Lsyl anr anl))))
				`(Lsyl ,ae (!! sx_isc_IrListInd a b (ax_mp (a1i sx_headNode) (ax_mp sx_nil_set ,ab))
					(exp (exp (sylc ,ab (sylc sx_pair_set (La1i ws_setSet) (Lsyl sx_indSet (Lsyl anr anl)))
						(exp (sylc absurd ,(L `(Lsyl ir_pairNeCz (Lsyl sxb_idxSet ,ia))) (mEqTrd (Lsyl Teqcom ,(L ilc)) anr))))))))))
		(theorem F sxh_ilNil ((B class)) #"sx_isc_IrList sxt_c_Idx B -> sxb_il B = cz -> sx_head B = sym_nil"
			(with-dummies (a1 b1 w1 v1) 'sxh_ilNilB))
		# a term decoding to `ir_op (ir_fMem h) cz k`: its heads, and its handle an index decoding to `h`
		(define (tmq Y)
			(cat (list "(sxb_tm G " Y " = ir_op (ir_fMem h) cz k -> (sx_head " Y " = sym_op /\\ sx_head (sx_arg1 " Y ") = sym_fMem /\\ "
				"sx_head (sx_arg2 " Y ") = sym_nil) /\\ (sx_isc_Idx (sx_arg1 (sx_arg1 " Y ")) /\\ h = sxb_idx (sx_arg1 (sx_arg1 " Y "))))")))
		(theorem F sxh_tmMemCg ((G X Y class) (h k set)) (cat (list "X = Y -> (" (tmq "X") " <-> " (tmq "Y") ")"))
			(let ((a11 '(Lsyl sxx_arg1Eq sxx_arg1Eq)))
				`(imeqd (Lsyl Teqeq1 sxb_trEq)
					(aneqd (aneqd (aneqd ,(hq 'Lid) ,(hq 'sxx_arg1Eq)) ,(hq 'sxx_arg2Eq))
						(aneqd (Lsyl sx_indCong ,a11) (Lsyl Teqeq2 (Lsyl sxb_idxEq ,a11)))))))
		(define (tm-op-body i)
			(lets ((q (λ (k) (pj 4 k)))
					(e (car i)) (cs (cadr i)) (o (car cs)) (il (cadr cs)) (tm (caddr cs))
					(eq `(mEqTrd (Lsyl Teqcom ,(L e)) anr))
					(e1 `(Lsyl anr ,(app 'ir_pairInjC cz1 (L (list-ref i 3)) cz1 (ps fM ck) eq)))
					(i2 (app 'ir_pairInjC (L o) (L (ps il tm)) fM ck e1))
					(i3 (app 'ir_pairInjC (L il) (L tm) cz1 st1 `(Lsyl anr ,i2)))
					(inv (app '(!! sxh_opMem g hG) (L (q 1)) `(Lsyl anl ,i2)))
					(nil (app 'sxh_ilNil (L (q 2)) `(Lsyl anl ,i3)))
					(a11 '(La1i (ax_mp sx_arg1Node sxx_arg1Eq))))
				`(exp (iand (iand (iand ,hd (mEqTrd (Lsyl sx_headEq (La1i sx_arg1Node)) (Lsyl anl ,inv)))
						(mEqTrd (Lsyl sx_headEq (La1i sx_arg2Node)) ,nil))
					(iand (mpbird (Lsyl sx_indCong ,a11) (Lsyl anl (Lsyl anr ,inv)))
						(mEqTrd (Lsyl anr (Lsyl anr ,inv)) (Lsyl sxb_idxEq (Lsyl Teqcom ,a11))))))))
		(theorem F sxh_tmMem ((T G Y class) (h k set) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			(cat (list "sx_isc_Term T Y -> " (tmq "Y")))
			`(Lsyl (!! sx_abE x v sxh_tmMemCg) (!! sx_isc_TermInd a b c
				,@(map (λ (c) (lets ((h (car c)) (n (cadr c)) (i (tm-info h n)))
						(wrap n `(sylc (!! sx_abI x v sxh_tmMemCg) ,(node h (list-ref i 4))
							,(if (eq? h 'op) (tm-op-body i)
								`(exp (sylc absurd ,(app 'ir_pairNe1 (nset (caddr i)) (L (list-ref i 3)) cz1 (ps fM ck) (nne (caddr i) 0))
									(mEqTrd (Lsyl Teqcom ,(L (car i))) anr))))))))
					tm-cases))))
		# a `Some` entry of an `Option (Term T)` holds a term
		(theorem F sxh_some ((T E class)) #"E e. sxt_Option (sxt_c_Term T) -> sx_head E = sym_Some -> sx_isc_Term T (sx_arg1 E)"
			`(exp (Lmpd (Lsyl sx_isOptionInv (Lsyl sx_isOption_elE anl))
				(eord (exp (sylc absurd (La1i ,(sx-sym-ne 'Some 'None))
						(mEqTrd (Lsyl Teqcom (Lsyl anr anl)) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))))
					(exp (Lsyl sx_isc_Term_elE (Lsyl anr anr)))))))
		# the definition premise at `ir_op (ir_fMem h) cz k`
		(define (defq A) (cat (list "(p4c_defAt L J M T X " A " -> sx_head E = sym_Some /\\ " A " = sxb_tm G Y)")))
		(theorem F sxh_defCg ((L J M T X E G Y A B class)) (cat (list "A = B -> (" (defq "A") " <-> " (defq "B") ")"))
			'(:steps (by cong)))
		(theorem F sxh_instB ((L J M T X E G Y class) (h k set) (bound o t set))
			(cat (list "A. o " (defq "o") " -> " (defq "(ir_op (ir_fMem h) cz k)")))
			(lets ((gp `(!! get o (exp (mpbid (Lsyl sxh_defCg (Lsyl (bi2i mSetEq) anl)) anr))))
					(pt `(Lsyl ,gp (Lsyl anl anl)))
					(po `(mpbid (Lsyl sxh_defCg anr) ,pt)))
				`(exp (!! opsUse t ,oS (Lmpd (Lsyl anr anl) ,po)))))
		(theorem F sxh_inst ((L J M T X E G Y class) (h k set) (bound o set))
			(cat (list "A. o " (defq "o") " -> " (defq "(ir_op (ir_fMem h) cz k)")))
			(with-dummies (t1) '(!! sxh_instB o)))
		# distinct handles and the heap index of a handle
		(theorem F sxh_ltCg ((A B M class)) #"A = B -> (paLT A M <-> paLT B M)" '(:steps (by cong)))
		(theorem F sxh_hdCg ((D A B class)) #"A = B -> p4_handle D A = p4_handle D B" '(:steps (by cong)))
		(theorem F sxh_wbCg ((M class) (a b set)) #"a = b -> (word_below M a <-> word_below M b)"
			'(aneqd (Lsyl bFin (bi1i mSetEq)) sxh_ltCg))
		(define (uqf A C) (cat (list "(word_below (p4_nh D) " A " -> word_below (p4_nh D) " C " -> p4_handle D " A " = p4_handle D " C " -> " A " = " C ")")))
		(theorem F sxh_uqCg ((D class) (a b c e set)) (cat (list "a = b -> c = e -> (" (uqf "a" "c") " <-> " (uqf "b" "e") ")"))
			'(exp (imeqd (Lsyl sxh_wbCg anl) (imeqd (Lsyl sxh_wbCg anr)
				(imeqd (Teqeqd (Lsyl sxh_hdCg anl) (Lsyl sxh_hdCg anr)) (Teqeqd anl anr))))))
		(theorem F sxh_uqB ((D class) (a b set) (bound r s set))
			(cat (list "p4c_unique D -> " (uqf "a" "b")))
			(let ((inner `(!! get s (exp (mpbid (sylc sxh_uqCg (La1i mEqId) (Lsyl (bi2i mSetEq) anl)) anr)))))
				`(!! get r (exp (mpbid (sylc sxh_uqCg (Lsyl (bi2i mSetEq) anl) (La1i mEqId)) (Lsyl ,inner anr))))))
		(theorem F sxh_uq ((D class) (a b set)) (cat (list "p4c_unique D -> " (uqf "a" "b")))
			(with-dummies (r1 s1) 'sxh_uqB))
		(define (hixq D H A) (cat (list "(word_below (p4_nh " D ") " A " /\\ p4_handle " D " " A " = " H ")")))
		(theorem F sxh_hixQCg ((D H class) (a b set)) (cat (list "a = b -> (" (hixq "D" "H" "a") " <-> " (hixq "D" "H" "b") ")"))
			'(aneqd sxh_wbCg (Lsyl Teqeq1 sxh_hdCg)))
		(theorem F sxh_hixB ((D H class) (w set) (bound n y set))
			#"p4c_unique D -> word_below (p4_nh D) w -> p4_handle D w = H -> p4c_hix D H = w"
			(curried 3 (λ (h)
				(lets ((fwd `(exp ,(mp* 'sxh_uq (up (h 0) 2) '(Lsyl anl anr) (up (h 1) 2) (tr '(Lsyl anr anr) (sym (up (h 2) 2))))))
						(bwd `(exp (mpbird (Lsyl sxh_hixQCg anr) (iand ,(up (h 1) 2) ,(up (h 2) 2)))))
						(all `(!! iald y (exp (ibid ,fwd ,bwd)))))
					(mp* '(!! xi_the n y (Lsyl sxh_hixQCg (bi2i mSetEq))) `(Lsyl sxc_finNat (Lsyl anl ,(h 1))) all)))))
		(theorem F sxh_hix ((D H class) (w set)) #"p4c_unique D -> word_below (p4_nh D) w -> p4_handle D w = H -> p4c_hix D H = w"
			(with-dummies (n1 y1) 'sxh_hixB))
		# a direct handle at index `U` is the heap of `X7`'s definition there
		(define E "(list_nth_or X7 (c_idx_nat U) sx_None)")
		(define HH (cat (list "(sx_arg1 (sx_arg1 (sx_arg1 " E ")))")))
		(define test (cat (list "sx_head " E " = sym_Some /\\ (sx_head (sx_arg1 " E ") = sym_op /\\ sx_head (sx_arg1 (sx_arg1 " E ")) = sym_fMem /\\ "
			"sx_head (sx_arg2 (sx_arg1 " E ")) = sym_nil)")))
		(define defP (cat (list "A. o (p4c_defAt L J M T (sxb_idx U) o -> sx_head " E " = sym_Some /\\ o = sxb_tm G (sx_arg1 " E "))")))
		(define at-stmt
			(cat (list "sx_isList (sxt_Option (sxt_c_Term Tt)) X7 -> sx_isc_Idx U -> sxx_allSized Tt -> " defP
				" -> p4c_direct L D J M T (sxb_idx U) w -> ((" test ") /\\ (sx_isc_Idx " HH " /\\ p4_handle D w = sxb_idx " HH ")) /\\ "
				"word_below (p4_nh D) w")))
		(define core-stmt
			(cat (list "(hh = p4_handle D w /\\ p4c_defAt L J M T (sxb_idx U) (ir_op (ir_fMem hh) cz kk)) -> "
				"sx_isList (sxt_Option (sxt_c_Term Tt)) X7 -> sx_isc_Idx U -> sxx_allSized Tt -> " defP
				" -> (" test ") /\\ (sx_isc_Idx " HH " /\\ p4_handle D w = sxb_idx " HH ")")))
		(theorem F sxh_dirCore ((Tt G L D J M T X7 U class) (w hh kk set) (bound g o set) (hG #"g ec. Tt -> ws_isSet (sxb_ap G g)"))
			core-stmt
			(curried 5 (λ (h)
				(lets ((eo (mp* 'list_nth_orTy (h 1) `(Lsyl c_idx_natTy ,(h 2)) '(La1i (ax_mp sx_isOption_None sx_isOption_el))
							`(Lsyl sxt_OptionSized (Lsyl sxt_c_TermSized ,(h 3)))))
						(ins (mp* 'sxh_inst (h 4) `(Lsyl anr ,(h 0))))
						(some `(Lsyl anl ,ins))
						(ty (mp* 'sxh_some eo some))
						(tm (mp* '(!! sxh_tmMem g hG) ty (sym `(Lsyl anr ,ins)))))
					`(iand (iand ,some (Lsyl anl ,tm))
						(iand (Lsyl anl (Lsyl anr ,tm)) ,(tr (sym `(Lsyl anl ,(h 0))) `(Lsyl anr (Lsyl anr ,tm)))))))))
		(theorem F sxh_dirEx ((L D J M T X class) (w set) (bound hh kk set))
			#"p4c_direct L D J M T X w -> E. hh E. kk (hh = p4_handle D w /\ p4c_defAt L J M T X (ir_op (ir_fMem hh) cz kk))" 'anr)
		(theorem F sxh_dirWb ((L D J M T X class) (w set)) #"p4c_direct L D J M T X w -> word_below (p4_nh D) w"
			(with-dummies (h1 k1) 'anl))
		(theorem F sxh_dirAtB ((Tt G L D J M T X7 U class) (w set) (bound g o hh kk set) (hG #"g ec. Tt -> ws_isSet (sxb_ap G g)"))
			at-stmt
			(curried 5 (λ (h)
				`(iand ,(mp* '(!! eex hh (!! eex kk (!! sxh_dirCore g o hG))) `(Lsyl (!! sxh_dirEx hh kk) ,(h 4)) (h 0) (h 1) (h 2) (h 3))
					(Lsyl sxh_dirWb ,(h 4))))))
		(theorem F sxh_dirAt ((Tt G L D J M T X7 U class) (w set) (bound g o set) (hG #"g ec. Tt -> ws_isSet (sxb_ap G g)"))
			at-stmt (with-dummies (h1 k1) '(!! sxh_dirAtB g o _ _ hG)))
		(theorem F sxh_dirCg ((L D J M T X class) (a b set)) #"a = b -> (p4c_direct L D J M T X a <-> p4c_direct L D J M T X b)"
			(with-dummies (h1 k1) '(aneqd sxh_wbCg (exeqd (exeqd (aneq1d (Lsyl Teqeq2 sxh_hdCg)))))))
		(define D "(sxb_data Gd X2)")
		(define R "(natv (c_p4c_direct X2 X7 U))")
		(define dir-stmt
			(cat (list "sx_isc_Data Tt X2 -> sx_isList (sxt_Option (sxt_c_Term Tt)) X7 -> sx_isc_Idx U -> sxx_allSized Tt -> "
				"p4c_unique " D " -> E. r p4c_direct L " D " J M T (sxb_idx U) r -> " defP " -> "
				"sxbi_dir L " D " J M T (sxb_idx U) " R)))
		# at a direct handle `w`
		(define w-stmt
			(cat (list "p4c_direct L " D " J M T (sxb_idx U) w -> sx_isc_Data Tt X2 -> sx_isList (sxt_Option (sxt_c_Term Tt)) X7 -> "
				"sx_isc_Idx U -> sxx_allSized Tt -> p4c_unique " D " -> " defP " -> sxbi_dir L " D " J M T (sxb_idx U) " R)))
		(theorem F sxh_dirW ((Tt G Gd L J M T X2 X7 U class) (w set) (bound g o s n set) (hG #"g ec. Tt -> ws_isSet (sxb_ap G g)"))
			w-stmt
			(curried 7 (λ (h)
				(lets ((u1 (λ (p) (up p 1)))
						(at (mp* '(!! sxh_dirAt g o hG) (h 2) (h 3) (h 4) (h 6) (h 0)))
						(tst `(Lsyl anl (Lsyl anl ,at))) (idx `(Lsyl anl (Lsyl anr (Lsyl anl ,at))))
						(heq `(Lsyl anr (Lsyl anr (Lsyl anl ,at)))) (wb `(Lsyl anr ,at))
						(rv (tr `(Lsyl natvEq (Lsyl ws_ifT ,tst))
							(mp* '(!! sxf_p4c_hix n) (h 1) idx)
							`(Lsyl sxbi_hixCg ,(sym heq))
							(mp* 'sxh_hix (h 5) wb '(La1i mEqId))))
						(ats (mp* '(!! sxh_dirAt g o hG) (u1 (h 2)) (u1 (h 3)) (u1 (h 4)) (u1 (h 6)) 'anr))
						(fwd `(exp ,(tr (mp* 'sxh_uq (u1 (h 5)) `(Lsyl anr ,ats) (u1 wb)
								(tr `(Lsyl anr (Lsyl anr (Lsyl anl ,ats))) (sym (u1 heq))))
							(sym (u1 rv)))))
						(bwd `(exp (mpbird (Lsyl sxh_dirCg ,(tr 'anr (u1 rv))) ,(u1 (h 0))))))
					`(!! iald s (ibid ,fwd ,bwd))))))
		(theorem F pub sxh_dir ((Tt G Gd L J M T X2 X7 U class) (bound g o r set) (hG #"g ec. Tt -> ws_isSet (sxb_ap G g)"))
			dir-stmt
			(with-dummies (s1 n1)
				(curried 7 (λ (h)
					(mp* '(!! eex r (!! sxh_dirW g o _ _ hG)) (h 5) (h 0) (h 1) (h 2) (h 3) (h 4) (h 6))))))))
