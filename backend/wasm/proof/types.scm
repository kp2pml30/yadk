# The stack of `bw-valid` as a stack of the model
(define-library (backend wasm proof types)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth)
		(only (backend object proof eval) equation)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof stack) F) backend/wasm/proof/stack:)
		(prefix (only (backend wasm proof dec) F) backend/wasm/proof/dec:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/types"))
		(import-unit F backend/wasm/proof/stack:F)
		(import-unit F backend/wasm/proof/dec:F)
		(define (tr a b) `(mEqTrd ,a ,b))

		(def F bwv_ty ((X class)) class "ws_if (sx_head X = sym_wI32) u20 u40")
		(def F bwv_tyE ((dummy x set)) class "sxb_fn x (bwv_ty x)")
		(def F bwv_st ((X class)) class "sxb_lst sym_Nil bwv_tyE sxd_byK mz X")
		(def F bwv_vs ((S class)) class "bwv_st (sx_arg1 S)")
		(def F bwv_on ((S class)) wff "sx_head S = sym_wIs")
		(def F bwv_low ((S class)) wff "bwv_on S -> ~ paLT u1000 (natv (list_len (sx_arg1 S)))")
		(def F bwv_popOk ((T N S class)) wff
			#"(bwv_low S -> bwv_low (bw_pop T S)) /\ (bwv_on (bw_pop T S) -> bwv_on S /\ bwv_vs S = seq_cons N (bwv_vs (bw_pop T S)))")
		(def F bwv_pushOk ((T N S class)) wff
			#"bwv_low (bw_push T S) /\ (bwv_on (bw_push T S) -> bwv_on S /\ bwv_vs (bw_push T S) = seq_cons N (bwv_vs S))")

		# -- The types of the operands as a vector

		(theorem F bwv_tyEq ((X Y class)) "X = Y -> bwv_ty X = bwv_ty Y" `(sxn_syl3 ws_ifEq (Lsyl Teqeq1 sx_headEq) ,same ,same))
		(theorem F bwv_ty32 () "bwv_ty sx_wI32 = u20" '(ax_mp sx_headNode ws_ifT))
		(theorem F bwv_ty64 () "bwv_ty sx_wI64 = u40" `(ax_mp (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne 'wI64 'wI32)) ws_ifF))
		(theorem F bwv_widthEq ((A B class)) "A = B -> (w32_width A <-> w32_width B)" 'congr_w32_width)
		(theorem F bwv_tyWidth ((X class)) "sx_isWTy X -> w32_width (bwv_ty X)"
			`(Lsyl (ax_mp tru (eord (La1i (mpbird (Lsyl bwv_widthEq (mEqTrd bwv_tyEq (La1i bwv_ty32))) (La1i (orl (! mEqId u20)))))
				(La1i (mpbird (Lsyl bwv_widthEq (mEqTrd bwv_tyEq (La1i bwv_ty64))) (La1i (orr (! mEqId u40)))))))
				sx_isWTyInv))
		(theorem F bwv_tySet ((X class)) "sx_isWTy X -> ws_isSet (bwv_ty X)" '(Lsyl bwv_widthSet bwv_tyWidth))
		(theorem F bwv_tyEAt ((X class)) "sx_isWTy X -> sxb_ap bwv_tyE X = bwv_ty X" (with-dummies (x) '(sylc (sxb_apFn bwv_tyEq) sx_indSet bwv_tySet)))
		(theorem F bwv_tyEs ((bound a set)) "a ec. sxt_WTy -> ws_isSet (sxb_ap bwv_tyE a)"
			'(Lsyl (sylc sxb_setEq (Lsyl Teqcom bwv_tyEAt) bwv_tySet) (Lsyl sx_isWTy_elE sx_elOf)))
		(theorem F bwv_stNil () "bwv_st sx_Nil = mz" '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F bwv_stConsG ((H L class)) #"sx_isWTy H /\ sx_isList sxt_WTy L -> bwv_st (sx_Cons H L) = sxd_scG (bwv_ty H) (bwv_st L)"
			(tr `(Lmpd anr (Lmpd (Lsyl sx_isWTy_el anl) (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet))
					(La1i (!! sxb_lstCons i y z b a c d bwv_tyEs sxd_byKs sx_nilSet))))))
				(tr `(sylc sxd_byKAt (sylc sxb_setEq (Lsyl Teqcom (Lsyl bwv_tyEAt anl)) (Lsyl bwv_tySet anl)) (La1i sxd_spSet)) `(sylc sxd_scGEq (Lsyl bwv_tyEAt anl) ,same))))
		(generate F (λ (env mutation) (list
			(equation env '(bwv_len0 (H L) ((sx_isList (sxt_WTy) (sx_Cons H L))) (list_len (sx_Cons H L))) 'nat_inc)
			(equation env '(bwv_lenNil0 () ((sx_isList (sxt_WTy) (sx_Nil))) (list_len (sx_Nil)))))))
		(theorem F bwv_lenNil () "natv (list_len sx_Nil) = mz" '(mEqTr (ax_mp (ax_mp sx_isList_Nil bwv_lenNil0) natvEq) natv_Z))
		(theorem F bwv_lenTy ((L class)) "sx_isList sxt_WTy L -> sx_isNat (list_len L)" '(sylc list_lenTy Lid (La1i sxt_WTySized)))
		(theorem F bwv_lenCons ((H L class)) #"sx_isWTy H /\ sx_isList sxt_WTy L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			(tr '(Lsyl natvEq (Lsyl bwv_len0 (sylc sx_isList_Cons (Lsyl sx_isWTy_el anl) anr))) '(Lsyl sxa_incV (Lsyl bwv_lenTy anr))))
		(def F local bwv_stOk ((X class)) wff "seq_of (bwv_st X) (natv (list_len X)) bwv_tys")
		(theorem F bwv_stOkEq ((X Y class)) "X = Y -> (bwv_stOk X <-> bwv_stOk Y)" '(bitrd (Lsyl seq_ofCong sxb_spEq) (Lsyl seq_lenCong (Lsyl natvEq list_lenEq))))
		(theorem F bwv_stCons0 ((H L class)) #"(sx_isWTy H /\ sx_isList sxt_WTy L) /\ bwv_stOk L -> bwv_st (sx_Cons H L) = seq_cons (bwv_ty H) (bwv_st L)"
			(tr '(Lsyl bwv_stConsG anl) `(sylc sxd_scGT (Lsyl bwv_tySet ,(pth 'anl 'anl)) (Lsyl ws_univSeq anr))))
		(define (in-of c) `(!! sx_abI w v ,c))
		(define (out-of c p) `(Lsyl (!! sx_abE w v ,c) (Lsyl sx_elOf ,p)))
		(theorem F bwv_stSeq ((X class)) "sx_isList sxt_WTy X -> bwv_stOk X"
			(let ((g `(iand (iand (Lsyl sx_isWTy_elE (Lsyl sx_elOf anll)) anlr) ,(out-of 'bwv_stOkEq 'anr))))
				`(Lsyl (!! sx_abE w v bwv_stOkEq) (!! sx_isListInd x l
					(ax_mp (mpbir (ax_mp bwv_stNil seq_ofCong) (mpbir (ax_mp bwv_lenNil seq_lenCong) bwv_tysNil)) (ax_mp sx_Nil_set ,(in-of 'bwv_stOkEq)))
					(exp (exp (sylc ,(in-of 'bwv_stOkEq) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))
						(Lsyl (mpbird (Lsyl seq_ofCong bwv_stCons0) (mpbird (Lsyl seq_lenCong (Lsyl bwv_lenCons anl))
							(Lsyl bwv_tysCons (iand (Lsyl bwv_tyWidth ,(pth 'anl 'anl)) anr)))) ,g))))))))
		(theorem F bwv_stCons ((H L class)) #"sx_isWTy H /\ sx_isList sxt_WTy L -> bwv_st (sx_Cons H L) = seq_cons (bwv_ty H) (bwv_st L)"
			'(Lsyl bwv_stCons0 (iand Lid (Lsyl bwv_stSeq anr))))

		# -- The forms of a stack

		(theorem F congr_bwv_on ((X Y class)) "X = Y -> (bwv_on X <-> bwv_on Y)" '(Lsyl Teqeq1 sx_headEq))
		(theorem F congr_bwv_vs ((X Y class)) "X = Y -> bwv_vs X = bwv_vs Y" '(Lsyl sxb_spEq sxx_arg1Eq))
		(theorem F congr_bwv_low ((X Y class)) "X = Y -> (bwv_low X <-> bwv_low Y)"
			'(imeqd congr_bwv_on (noteqd (Lsyl ordLtCongR (Lsyl natvEq (Lsyl list_lenEq sxx_arg1Eq))))))
		(theorem F bwv_consEq ((N A B class)) "A = B -> seq_cons N A = seq_cons N B" 'seq_consCong)
		(theorem F pub bwv_onIs ((L class)) "bwv_on (sx_wIs L)" 'sx_headNode)
		(theorem F bwv_vsIs ((L class)) "bwv_vs (sx_wIs L) = bwv_st L" '(ax_mp sx_arg1Node sxb_spEq))
		(theorem F pub bwv_vsNil () "bwv_vs (sx_wIs sx_Nil) = mz" '(mEqTr bwv_vsIs bwv_stNil))
		(theorem F pub bwv_offNo () "~ bwv_on sx_wNo" `(mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne 'wNo 'wIs)))
		(theorem F bwv_lowNo () "bwv_low sx_wNo" '(ax_mp bwv_offNo absurd))
		(theorem F bwv_lowIs ((L class)) "bwv_low (sx_wIs L) <-> ~ paLT u1000 (natv (list_len L))"
			(let ((c '(noteqd (Lsyl ordLtCongR (Lsyl natvEq (Lsyl list_lenEq (La1i sx_arg1Node)))))))
				`(ax_mp tru (ibid (exp (mpbid ,c (Lmpd (La1i bwv_onIs) anr))) (exp (exp (mpbird ,c (Lsyl anr anl))))))))
		(theorem F bwv_notLt0 () "~ paLT u1000 mz" (proof (by lia)))
		(theorem F pub bwv_lowNil () "bwv_low (sx_wIs sx_Nil)" '(mpbir bwv_lowIs (mpbir (noteqi (ax_mp bwv_lenNil ordLtCongR)) bwv_notLt0)))

		# -- `bw-if`

		(generate F (λ (env mutation) (list
			(equation env '(bwv_ifT (S) () (bw_if (sx_True) S)))
			(equation env '(bwv_ifF (S) () (bw_if (sx_False) S)))
			(equation env '(bwv_popNo0 (T) () (bw_pop T (sx_wNo))))
			(equation env '(bwv_popNil0 (T) () (bw_pop T (sx_wIs (sx_Nil)))))
			(equation env '(bwv_pop0 (R) () (bw_pop (sx_wI32) (sx_wIs (sx_Cons (sx_wI32) R)))))
			(equation env '(bwv_pop1 (R) () (bw_pop (sx_wI32) (sx_wIs (sx_Cons (sx_wI64) R)))))
			(equation env '(bwv_pop2 (R) () (bw_pop (sx_wI64) (sx_wIs (sx_Cons (sx_wI32) R)))))
			(equation env '(bwv_pop3 (R) () (bw_pop (sx_wI64) (sx_wIs (sx_Cons (sx_wI64) R)))))
			(equation env '(bwv_pushNo0 (T) () (bw_push T (sx_wNo))) 'nat_lt 'list_len 'bw_if)
			(equation env '(bwv_push0 (T L) () (bw_push T (sx_wIs L))) 'nat_lt 'list_len 'bw_if))))
		(theorem F bwv_ifEq ((B C S class)) "B = C -> bw_if B S = bw_if C S" `(sylc bw_ifEq Lid ,same))
		(theorem F pub bwv_ifOk ((B S class)) #"sx_isBool B -> (bwv_low S -> bwv_low (bw_if B S)) /\ (bwv_on (bw_if B S) -> B = sx_True /\ bw_if B S = S)"
			(let ((t '(mEqTrd bwv_ifEq (La1i bwv_ifT))) (f '(mEqTrd bwv_ifEq (La1i bwv_ifF))))
				`(Lsyl (ax_mp tru (eord
						(La1i (iand (exp (mpbird (Lsyl congr_bwv_low (Lsyl ,t anl)) anr)) (exp (iand anl (Lsyl ,t anl)))))
						(La1i (iand (exp (mpbird (Lsyl congr_bwv_low (Lsyl ,f anl)) (La1i bwv_lowNo)))
							(exp (sylc absurd (La1i bwv_offNo) (mpbid (Lsyl congr_bwv_on (Lsyl ,f anl)) anr)))))))
					sx_isBoolInv)))

		# -- `bw-pop`

		(theorem F bwv_popNo ((T N S class)) "bw_pop T S = sx_wNo -> bwv_popOk T N S"
			'(iand (exp (mpbird (Lsyl congr_bwv_low anl) (La1i bwv_lowNo))) (exp (sylc absurd (La1i bwv_offNo) (mpbid (Lsyl congr_bwv_on anl) anr)))))
		(theorem F bwv_lowTail ((N class)) #"pNat N /\ ~ paLT u1000 (ms N) -> ~ paLT u1000 N" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_popYes ((T N S R class))
			#"((sx_isWTy T /\ sx_isList sxt_WTy R) /\ bwv_ty T = N) /\ (S = sx_wIs (sx_Cons T R) /\ bw_pop T S = sx_wIs R) -> bwv_popOk T N S"
			(let ((ty (pth 'anl 'anl)) (s (pth 'anr 'anl)) (p (pth 'anr 'anr)))
				`(iand
					(exp (mpbird (Lsyl (bitrd congr_bwv_low (La1i bwv_lowIs)) (Lsyl ,p anl)) (Lsyl bwv_lowTail (iand (Lsyl natvNat (Lsyl bwv_lenTy (Lsyl anr (Lsyl ,ty anl))))
						(mpbid (noteqd (Lsyl ordLtCongR (Lsyl bwv_lenCons (Lsyl ,ty anl)))) (mpbid (Lsyl (bitrd congr_bwv_low (La1i bwv_lowIs)) (Lsyl ,s anl)) anr))))))
					(a1d (iand (mpbird (Lsyl congr_bwv_on ,s) (La1i bwv_onIs))
						,(tr `(Lsyl congr_bwv_vs ,s) (tr '(La1i bwv_vsIs) (tr `(Lsyl bwv_stCons ,ty)
							(tr '(Lsyl seq_consCongX (Lsyl anr anl)) `(opsSym (Lsyl bwv_consEq ,(tr `(Lsyl congr_bwv_vs ,p) '(La1i bwv_vsIs)))))))))))))
		(theorem F bwv_popOkEq ((T N X Y class)) "X = Y -> (bwv_popOk T N X <-> bwv_popOk T N Y)"
			(let ((p `(sylc bw_popEq ,same Lid)))
				`(aneqd (imeqd congr_bwv_low (Lsyl congr_bwv_low ,p)) (imeqd (Lsyl congr_bwv_on ,p) (aneqd congr_bwv_on (Teqeqd congr_bwv_vs (Lsyl bwv_consEq (Lsyl congr_bwv_vs ,p))))))))
		(theorem F bwv_popListEq ((T N X Y class)) "X = Y -> (bwv_popOk T N (sx_wIs X) <-> bwv_popOk T N (sx_wIs Y))" '(Lsyl bwv_popOkEq sx_wIs_eq))
		# from the equation where the head has the type popped, by its typing and value T and N, and that where it has another
		(define (consed t n yes no first?)
			(let* ((at-head (λ (eqn) (tr `(sylc bw_popEq ,same (Lsyl sx_wIs_eq (sylc sx_Cons_eq anr ,same))) `(La1i ,eqn))))
					(hit `(exp (Lsyl bwv_popYes (iand (iand (iand (La1i ,t) (Lsyl anr anl)) (La1i ,n)) (iand (Lsyl sx_wIs_eq (sylc sx_Cons_eq anr ,same)) ,(at-head yes))))))
					(miss `(exp (Lsyl bwv_popNo ,(at-head no)))))
				`(Lmpd (Lsyl sx_isWTyInv anl) (eord ,(if first? hit miss) ,(if first? miss hit)))))
		(theorem F bwv_popCons32 ((H R class)) #"sx_isWTy H /\ sx_isList sxt_WTy R -> bwv_popOk sx_wI32 u20 (sx_wIs (sx_Cons H R))"
			(consed 'sx_isWTy_wI32 'bwv_ty32 'bwv_pop0 'bwv_pop1 #t))
		(theorem F bwv_popCons64 ((H R class)) #"sx_isWTy H /\ sx_isList sxt_WTy R -> bwv_popOk sx_wI64 u40 (sx_wIs (sx_Cons H R))"
			(consed 'sx_isWTy_wI64 'bwv_ty64 'bwv_pop3 'bwv_pop2 #f))
		(theorem F bwv_popAll ((T N S class) (bound h r set) (c #"sx_isWTy h /\ sx_isList sxt_WTy r -> bwv_popOk T N (sx_wIs (sx_Cons h r))"))
			"sx_isWStack S -> bwv_popOk T N S"
			`(Lsyl (!! sx_abE w v bwv_popOkEq) (!! sx_isWStackInd a
				(ax_mp (ax_mp bwv_popNo0 bwv_popNo) (ax_mp sx_wNo_set ,(in-of 'bwv_popOkEq)))
				(sylc ,(in-of 'bwv_popOkEq) (Lsyl sx_wIs_set sx_indSet)
					(Lsyl (!! sx_abE w v bwv_popListEq) (!! sx_isListInd h r
						(ax_mp (ax_mp bwv_popNil0 bwv_popNo) (ax_mp sx_Nil_set ,(in-of 'bwv_popListEq)))
						(exp (a1d (sylc ,(in-of 'bwv_popListEq) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anr)) (Lsyl c (iand (Lsyl sx_isWTy_elE (Lsyl sx_elOf anl)) anr)))))))))))
		(theorem F pub bwv_pop32 ((S class)) "sx_isWStack S -> bwv_popOk sx_wI32 u20 S" '(!! bwv_popAll h r bwv_popCons32))
		(theorem F pub bwv_pop64 ((S class)) "sx_isWStack S -> bwv_popOk sx_wI64 u40 S" '(!! bwv_popAll h r bwv_popCons64))

		# -- `bw-push`

		(theorem F bwv_pushNo ((T N S class)) "bw_push T S = sx_wNo -> bwv_pushOk T N S"
			'(iand (mpbird congr_bwv_low (La1i bwv_lowNo)) (exp (sylc absurd (La1i bwv_offNo) (mpbid (Lsyl congr_bwv_on anl) anr)))))
		(theorem F bwv_pushOkEq ((T N X Y class)) "X = Y -> (bwv_pushOk T N X <-> bwv_pushOk T N Y)"
			(let ((p `(sylc bw_pushEq ,same Lid)))
				`(aneqd (Lsyl congr_bwv_low ,p) (imeqd (Lsyl congr_bwv_on ,p) (aneqd congr_bwv_on (Teqeqd (Lsyl congr_bwv_vs ,p) (Lsyl bwv_consEq congr_bwv_vs)))))))
		(theorem F bwv_lowNext ((N class)) #"pNat N /\ paLT N u1000 -> ~ paLT u1000 (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_pushYes ((T N L class) (t "sx_isWTy T") (n "bwv_ty T = N"))
			#"(sx_isList sxt_WTy L /\ paLT (natv (list_len L)) u1000) /\ bw_push T (sx_wIs L) = sx_wIs (sx_Cons T L) -> bwv_pushOk T N (sx_wIs L)"
			(let ((ty `(iand (La1i t) ,(pth 'anl 'anl))))
				`(iand (mpbird (Lsyl (bitrd congr_bwv_low (La1i bwv_lowIs)) anr)
						(mpbird (noteqd (Lsyl ordLtCongR (Lsyl bwv_lenCons ,ty))) (Lsyl bwv_lowNext (iand (Lsyl natvNat (Lsyl bwv_lenTy ,(pth 'anl 'anl))) ,(pth 'anl 'anr)))))
					(a1d (iand (La1i bwv_onIs) ,(tr '(Lsyl congr_bwv_vs anr) (tr '(La1i bwv_vsIs) (tr `(Lsyl bwv_stCons ,ty)
						(tr '(La1i (ax_mp n seq_consCongX)) '(La1i (ax_mp (ax_mp bwv_vsIs Teqcom) bwv_consEq)))))))))))
		(define c4096 (sxb-isnat 4096))
		(theorem F bwv_pushIs ((T N L class) (t "sx_isWTy T") (n "bwv_ty T = N")) "sx_isList sxt_WTy L -> bwv_pushOk T N (sx_wIs L)"
			`(Lmpd (Lsyl sx_isBoolInv (sylc nat_ltTy bwv_lenTy (La1i ,c4096))) (eord
				(exp (Lsyl (bwv_pushYes t n) (iand (iand anl (mpbid (Lsyl ordLtCongR ,(sxb-natv 4096)) (mpbid (sylc sxa_ltV (Lsyl bwv_lenTy anl) (La1i ,c4096)) anr)))
					,(tr '(La1i bwv_push0) (tr '(Lsyl bwv_ifEq anr) '(La1i bwv_ifT))))))
				(exp (Lsyl bwv_pushNo ,(tr '(La1i bwv_push0) (tr '(Lsyl bwv_ifEq anr) '(La1i bwv_ifF))))))))
		(theorem F bwv_pushAll ((T N S class) (bound a set) (c "sx_isList sxt_WTy a -> bwv_pushOk T N (sx_wIs a)")) "sx_isWStack S -> bwv_pushOk T N S"
			`(Lsyl (!! sx_abE w v bwv_pushOkEq) (!! sx_isWStackInd a
				(ax_mp (ax_mp bwv_pushNo0 bwv_pushNo) (ax_mp sx_wNo_set ,(in-of 'bwv_pushOkEq)))
				(sylc ,(in-of 'bwv_pushOkEq) (Lsyl sx_wIs_set sx_indSet) c))))
		(theorem F pub bwv_push32 ((S class)) "sx_isWStack S -> bwv_pushOk sx_wI32 u20 S" '(!! bwv_pushAll a (bwv_pushIs sx_isWTy_wI32 bwv_ty32)))
		(theorem F pub bwv_push64 ((S class)) "sx_isWStack S -> bwv_pushOk sx_wI64 u40 S" '(!! bwv_pushAll a (bwv_pushIs sx_isWTy_wI64 bwv_ty64)))

		(theorem F bwv_shortFits ((N class)) #"pNat N /\ ~ paLT u1000 N -> paLT N u10000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_onList ((S class)) #"sx_isWStack S /\ bwv_on S -> sx_isList sxt_WTy (sx_arg1 S)"
			'(Lmpd (Lsyl sx_isWStackInv anl) (eord (exp (sylc absurd (La1i bwv_offNo) (mpbid (Lsyl congr_bwv_on anr) (Lsyl anr anl)))) (exp (Lsyl anr anr)))))
		(theorem F pub bwv_vsStack ((S class)) #"(sx_isWStack S /\ bwv_low S) /\ bwv_on S -> w32_stack (bwv_vs S)"
			(let ((l `(Lsyl bwv_onList (iand ,(pth 'anl 'anl) anr))))
				`(Lsyl bwv_stackOf (iand (Lsyl bwv_stSeq ,l) (Lsyl bwv_shortFits (iand (Lsyl natvNat (Lsyl bwv_lenTy ,l)) (Lmpd anr ,(pth 'anl 'anr))))))))
))
