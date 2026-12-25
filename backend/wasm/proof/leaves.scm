# The tail calls that end a body
(define-library (backend wasm proof leaves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth num)
		(only (backend object proof eval) equation)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(only (backend wasm proof steps) stack-of)
		(prefix (only (backend wasm proof reps) F) backend/wasm/proof/reps:)
		(prefix (only (backend wasm proof lines) F) backend/wasm/proof/lines:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/leaves"))
		(import-unit F backend/wasm/proof/reps:F)
		(import-unit F backend/wasm/proof/lines:F)
		(define (sym-cat . xs) (string->symbol (apply string-append (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs))))
		(define (tr a b) `(mEqTrd ,a ,b))
		(define F (congr-lemmas F '((w32_typeAt 3 #t) (w32_callEffect 5 #t) (sx_isNat 1 #t) (w32_returnCall 1 #f) (w32_returnCallIndirect 1 #f))))
		(theorem F congr_bw_arity ((A B C D class)) #"A = B /\ C = D -> bw_arity A C = bw_arity B D" '(sylc bw_arityEq anl anr))
		(theorem F congr_pAdd ((A B C D class)) #"A = B /\ C = D -> pAdd A C = pAdd B D" (proof (by congr)))
		(theorem F bwv_addTwo ((A B class)) "A = B -> pAdd u2 A = pAdd u2 B" `(Lsyl congr_pAdd (iand ,same Lid)))
		(theorem F congr_nat_pred((A B class)) "A = B -> nat_pred A = nat_pred B" 'nat_predEq)
		(theorem F congr_sx_head ((A B class)) "A = B -> sx_head A = sx_head B" 'sx_headEq)

		# -- Tests that came out true

		(theorem F pub bwv_ifYes ((P wff) (A class)) #"ws_if P A sx_False = sx_True -> P /\ A = sx_True"
			'(casesd (exp (iand anr (mEqTrd (opsSym (Lsyl ws_ifT anr)) anl)))
				(exp (sylc absurd (La1i obq_neFT) (mEqTrd (opsSym (Lsyl ws_ifF anr)) anl)))))
		(theorem F pub bwv_ifNo ((P wff) (A class)) #"ws_if P sx_False A = sx_True -> ~ P /\ A = sx_True"
			'(casesd (exp (sylc absurd (La1i obq_neFT) (mEqTrd (opsSym (Lsyl ws_ifT anr)) anl)))
				(exp (iand anr (mEqTrd (opsSym (Lsyl ws_ifF anr)) anl)))))
		(theorem F bwv_headTrue ((A class)) #"sx_isBool A /\ sx_head A = sym_True -> A = sx_True"
			`(Lmpd (Lsyl sx_isBoolInv anl) (eord (exp anr)
				(exp (sylc absurd (La1i (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne 'False 'True))) (mpbid (Lsyl Teqeq1 (Lsyl sx_headEq anr)) (Lsyl anr anl)))))))
		(theorem F pub bwv_andYes ((A B class)) #"sx_isBool A /\ bool_and A B = sx_True -> A = sx_True /\ B = sx_True"
			'(iand (Lsyl bwv_headTrue (iand anl (Lsyl anl (Lsyl bwv_ifYes anr)))) (Lsyl anr (Lsyl bwv_ifYes anr))))

		# -- A stack of N types that are all 64

		(generate F (λ (env mutation) (list
			(equation env '(bwv_allCons (H L) ((sx_isList (sxt_WTy) (sx_Cons H L))) (bw_all_64 (sx_Cons H L)))))))
		(def F local bwv_allOk ((L class)) wff "bw_all_64 L = sx_True -> bwv_st L = seq_rep u40 (natv (list_len L))")
		(theorem F bwv_repN40 ((N M class)) "N = M -> seq_rep u40 N = seq_rep u40 M" 'bwv_repN)
		(theorem F bwv_consOf ((A B C D class)) "A = B -> C = D -> seq_cons A C = seq_cons B D" '(exp congr_seq_cons))
		(theorem F bwv_ty64Of ((H class)) #"sx_isWTy H /\ sx_head H = sym_wI64 -> bwv_ty H = u40"
			`(Lmpd (Lsyl sx_isWTyInv anl) (eord
				(exp (sylc absurd (La1i (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne 'wI32 'wI64))) (mpbid (Lsyl Teqeq1 (Lsyl sx_headEq anr)) (Lsyl anr anl))))
				(exp (mEqTrd (Lsyl bwv_tyEq anr) (La1i bwv_ty64))))))
		(theorem F bwv_allOkEq ((A B class)) "A = B -> (bwv_allOk A <-> bwv_allOk B)"
			'(imeqd (Lsyl Teqeq1 bw_all_64Eq) (Teqeqd sxb_spEq (Lsyl bwv_repN40 (Lsyl natvEq list_lenEq)))))
		(theorem F bwv_allStep ((H L class)) #"(sx_isWTy H /\ sx_isList sxt_WTy L) /\ bwv_allOk L -> bwv_allOk (sx_Cons H L)"
			(let ((ty (pth 'anl 'anl))
					(test `(Lsyl bwv_ifYes ,(tr `(opsSym (Lsyl bwv_allCons (sylc sx_isList_Cons (Lsyl sx_isWTy_el ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)))) 'anr))))
				`(exp ,(tr `(Lsyl bwv_stCons ,ty)
					(tr `(sylc bwv_consOf (Lsyl bwv_ty64Of (iand ,(pth 'anl 'anl 'anl) (Lsyl anl ,test))) (Lmpd (Lsyl anr ,test) ,(pth 'anl 'anr)))
						(tr `(Lsyl bwv_repCons (Lsyl natvNat (Lsyl bwv_lenTy (Lsyl anr ,ty)))) `(Lsyl bwv_repN40 (opsSym (Lsyl bwv_lenCons ,ty)))))))))
		(theorem F bwv_allRep ((L class)) "sx_isList sxt_WTy L -> bwv_allOk L"
			`(Lsyl (!! sx_abE w v bwv_allOkEq) (!! sx_isListInd x l
				(ax_mp (a1i (mEqTr bwv_stNil (mEqTr (Teqcom bwv_repNil) (ax_mp (Teqcom bwv_lenNil) bwv_repN40)))) (ax_mp sx_Nil_set (!! sx_abI w v bwv_allOkEq)))
				(exp (exp (sylc (!! sx_abI w v bwv_allOkEq) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))
					(Lsyl bwv_allStep (iand (iand (Lsyl sx_isWTy_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE w v bwv_allOkEq) (Lsyl sx_elOf anr))))))))))
		(theorem F bwv_hasOk ((S N class)) #"(sx_isWStack S /\ sx_isNat N) /\ bw_has S N = sx_True -> bwv_on S /\ bwv_vs S = seq_rep u40 (natv N)"
			(let* ((test '(Lsyl bwv_ifNo anr))
					(form `(Lmpd (Lsyl sx_isWStackInv ,(pth 'anl 'anl)) (eord (exp (sylc absurd (Lsyl anl (Lsyl bwv_ifNo (Lsyl anr anl))) (mpbird (Lsyl Teqeq1 (Lsyl sx_headEq anr)) (La1i sx_headNode)))) (La1i Lid))))
					(len `(Lsyl bwv_lenTy (Lsyl anr ,form)))
					(both `(Lsyl bwv_andYes (iand (sylc nat_eqTy ,(pth 'anl 'anr) ,len) (Lsyl anr ,test)))))
				`(iand (Lsyl anl ,form) ,(tr `(Lmpd (Lsyl anr ,both) (Lsyl bwv_allRep (Lsyl anr ,form)))
					`(Lsyl bwv_repN40 (Lsyl natvEq (opsSym (mpbid (sylc sxa_eqV ,(pth 'anl 'anr) ,len) (Lsyl anl ,both)))))))))

		# -- Tail calls in the model

		(theorem F bwv_transferIs ((M R I B A class) (bound d j n p k set))
			#"w32_transferOk M R I B A <-> I = w32_unreachable \/ E. n E. k (w32_pop A n k /\ ((I = w32_return /\ n = R) \/ w32_callEffect M I mz n R \/ E. d (I = w32_br d /\ w32_labelAt B d n))) \/ E. j E. d E. p E. k (I = w32_brTable j d /\ w32_tableArgs B j d p /\ w32_pop A (seq_cons u20 p) k)"
			'biid)
		(theorem F bwv_transfer ((M I B A class)) #"w32_stack A /\ w32_callEffect M I mz A mz -> w32_transferOk M mz I B A"
			`(Lsyl (bi2i (!! bwv_transferIs d j n p k)) (orld (orrd ,(puts `((n (Lsyl w32ex_stackSet anl)) (k (La1i (xSetN pZeroNat))))
				(λ (lf eqs)
					`(iand ,(lf '(w32_pop A n k) `(mpbid ,(rw '((c . (Lsyl bwv_catMz anl))) '(w32_pop c A Z) #f) (Lsyl bwv_popCat (iand anl (La1i ,(stack-of '()))))))
						(orld (orrd ,(lf '(w32_callEffect M I Z n Z) 'anr))))))))))
		(define rep-set '(Lsyl w32ex_stackSet (Lsyl bwv_repStack anl)))
		(define rep-rev '(opsSym (Lsyl bwv_repRev (Lsyl anl anl))))
		(define mz-set '(La1i (xSetN pZeroNat)))
		(theorem F bwv_ret ((M I K class) (bound g set))
			#"(pNat K /\ paLT K u10000) /\ (E. g w32_funcAt M I g (w32_sig (seq_rep u40 K) mz) /\ yb_bits u20 I) -> w32_callEffect M (w32_returnCall I) mz (seq_rep u40 K) mz"
			`(Lsyl (bi2i (!! bwv_callIs j p r g n)) ,(puts `((j (Lsyl ws_natSet (Lsyl anl (Lsyl anr (Lsyl anr anr))))) (p ,rep-set) (r ,mz-set))
				(λ (lf eqs)
					`(iand ,(lf '(and (and (yb_bits W j) (w32_sigOk (w32_sig p r))) (= U (w32_rev r))) `(iand (iand (Lsyl anr anr) (Lsyl bwv_repSig anl)) (La1i (Teqcom bwv_revNil))))
						(orld (iand (iand (orrd ,(lf '(and (= I (w32_returnCall j)) V) `(iand ,same ,same)))
								(mpbird (Lsyl (!! bwv_funcEx g) (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl (Lsyl anl anr) ,(up 3))))
							,(lf '(= N (w32_rev p)) rep-rev))))))))
		(theorem F bwv_retInd ((M I K class) (bound n set))
			#"(pNat K /\ paLT K u10000) /\ (E. n (w32_tableSize M n /\ yb_bits u20 n) /\ (w32_typeAt M I (w32_sig (seq_rep u40 K) mz) /\ yb_bits u20 I)) -> w32_callEffect M (w32_returnCallIndirect I) mz (seq_cons u20 (seq_rep u40 K)) mz"
			`(Lsyl (bi2i (!! bwv_callIs j p r f n)) ,(puts `((j (Lsyl ws_natSet (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anr anr)))))) (p ,rep-set) (r ,mz-set))
				(λ (lf eqs)
					`(iand ,(lf '(and (and (yb_bits W j) (w32_sigOk (w32_sig p r))) (= U (w32_rev r))) `(iand (iand (Lsyl anr (Lsyl anr anr)) (Lsyl bwv_repSig anl)) (La1i (Teqcom bwv_revNil))))
						(orrd (iand (iand (iand (orrd ,(lf '(and (= I (w32_returnCallIndirect j)) V) `(iand ,same ,same))) (Lsyl (Lsyl anl anr) ,(up 3)))
								,(lf '(w32_typeAt M j (w32_sig p r)) '(Lsyl anl (Lsyl anr anr))))
							,(lf '(= N (seq_cons V (w32_rev p))) `(Lsyl bwv_consEq ,rep-rev)))))))))

		# -- What tail calls need of the module

		(define (table s) (string-append #"(E. n (w32_tableSize M n /\ yb_bits u20 n) /\ " s ")"))
		(define tails
			(string-append (table #"A. j ((pNat j /\ ~ paLT (natv N) j) -> w32_typeAt M (pAdd u2 j) (w32_sig (seq_rep u40 j) mz))")
				#" /\ (paLT (natv N) u1000 /\ A. f ((sx_isNat f /\ ~ sx_head (bw_arity As f) = sym_Z) -> (~ paLT (natv N) (natv (nat_pred (bw_arity As f))) /\ yb_bits u20 (natv f)) /\ E. g w32_funcAt M (natv f) g (w32_sig (seq_rep u40 (natv (nat_pred (bw_arity As f)))) mz)))"))
		(def F bwv_tails ((M As N class) (dummy n j f g set)) wff tails)
		(theorem F bwv_tailsIs ((M As N class) (bound n j f g set)) (string-append "bwv_tails M As N <-> " tails) 'biid)
		(define is-tails '(bi1i (!! bwv_tailsIs n j f g)))
		(theorem F bwv_tailType ((M As N K class) (bound n set)) (string-append #"bwv_tails M As N /\ (pNat K /\ ~ paLT (natv N) K) -> " (table "w32_typeAt M (pAdd u2 K) (w32_sig (seq_rep u40 K) mz)"))
			`(iand (Lsyl ,(pth 'anl 'anl) (Lsyl ,is-tails anl))
				(Lmpd anr (sylc (!! bwv_spec j ,(rw '((j . Lid)) '(imp (and (pNat j) (not (paLT V j))) (w32_typeAt M (pAdd V j) (w32_sig (seq_rep V j) Z))) #f))
					(Lsyl ws_natSet (Lsyl anl anr)) (Lsyl ,(pth 'anl 'anr) (Lsyl ,is-tails anl))))))
		(theorem F bwv_tailFunc ((M As N A class) (bound g set))
			#"bwv_tails M As N /\ (sx_isNat A /\ ~ sx_head (bw_arity As A) = sym_Z) -> (~ paLT (natv N) (natv (nat_pred (bw_arity As A))) /\ yb_bits u20 (natv A)) /\ E. g w32_funcAt M (natv A) g (w32_sig (seq_rep u40 (natv (nat_pred (bw_arity As A)))) mz)"
			`(Lmpd anr (sylc (!! bwv_spec f ,(rw '((f . Lid)) '(imp (and (sx_isNat f) (not (= (sx_head (bw_arity V f)) V)))
						(and (and (not (paLT V (natv (nat_pred (bw_arity V f))))) (yb_bits V (natv f))) (ex g (w32_funcAt M (natv f) g (w32_sig (seq_rep V (natv (nat_pred (bw_arity V f)))) Z))))) #f))
				(Lsyl sx_indSet (Lsyl anl anr)) (Lsyl ,(pth 'anr 'anr) (Lsyl ,is-tails anl)))))
		(theorem F bwv_tailMost ((M As N class)) "bwv_tails M As N -> paLT (natv N) u1000" `(Lsyl ,(pth 'anr 'anl) ,is-tails))

		# -- The instructions

		(define nullary '(wAdd wSub wShl wShr wMul wDivu wRemu wEq wLtu wEqz32 wWrap wExtend wLoad wLoad8 wStore wStore8 wGrow))
		(define unary '(wGet wSet wConst wConst32 wLoad32 wStore32 wCall wTail wTailInd))
		(generate F (λ (env mutation)
			(let ((eqn (λ (n vars args) (equation env (list (sym-cat "bwv_l" n) vars '() (list 'bw_leaves (cons (sym-cat "sx_" n) args) 'S 'As 'N)) 'bw_arity 'bw_has 'bw_pop 'nat_pred 'nat_le 'bool_and))))
				(append (map (λ (n) (eqn n '(S As N) '())) nullary) (map (λ (n) (eqn n '(A S As N) '(A))) unary)))))
		(def F local bwv_leafOk ((M S As N X class)) wff
			#"(bwv_tails M As N /\ (sx_isNat N /\ sx_isArities As)) /\ sx_isWStack S -> bw_leaves X S As N = sx_True -> bwv_on S /\ w32_callEffect M (bwd_ins X) mz (bwv_vs S) mz")
		(theorem F congr_bwd_ins ((A B class)) "A = B -> bwd_ins A = bwd_ins B" 'bwd_insEq)
		(theorem F bwv_leafOkEq ((M S As N X Y class)) "X = Y -> (bwv_leafOk M S As N X <-> bwv_leafOk M S As N Y)"
			`(imeq2d (imeqd (Lsyl Teqeq1 (Lmpd ,same (sxn_syl3 bw_leavesEq Lid ,same ,same))) (aneq2d ,(rw '((x . Lid)) '(w32_callEffect M (bwd_ins x) Z V Z) #f)))))
		(theorem F bwv_leafNo ((M S As N X class)) "bw_leaves X S As N = sx_False -> bwv_leafOk M S As N X" '(a1d bwv_notF))
		(theorem F bwv_fewFits ((N K class)) #"(pNat N /\ pNat K) /\ (~ paLT N K /\ paLT N u1000) -> paLT K u10000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwv_typeFits ((N K class)) #"(pNat N /\ pNat K) /\ (~ paLT N K /\ paLT N u1000) -> paLT (pAdd u2 K) u100000000" (proof (by lia :cert ((0 1) (1 1)))))
		(define e-tails (pth 'anl 'anr 'anl 'anl))
		(define e-n (pth 'anl 'anr 'anl 'anr 'anl))
		(define e-as (pth 'anl 'anr 'anl 'anr 'anr))
		(define e-stack (pth 'anl 'anr 'anr))
		(define e-a (pth 'anl 'anl))
		(define (small k most) `(iand (iand (Lsyl natvNat ,e-n) (Lsyl natvNat ,k)) (iand ,most (Lsyl bwv_tailMost ,e-tails))))
		(theorem F bwv_leafTail ((M S As N A class)) "sx_isNat A -> bwv_leafOk M S As N (sx_wTail A)"
			(let* ((test `(Lsyl bwv_ifNo ,(tr '(opsSym (La1i bwv_lwTail)) 'anr)))
					(k `(Lsyl nat_predTy (sylc bw_arityTy ,e-as ,e-a)))
					(has `(Lsyl bwv_hasOk (iand (iand ,e-stack ,k) (Lsyl anr ,test))))
					(func `(Lsyl (!! bwv_tailFunc g) (iand ,e-tails (iand ,e-a (Lsyl anl ,test))))))
				`(exp (exp (iand (Lsyl anl ,has) (mpbird ,(rw `((i . (La1i (mEqTr bwv_iwTail (ax_mp (ax_mp sx_arg1Node natvEq) congr_w32_returnCall))))(s . (Lsyl anr ,has))) '(w32_callEffect M i Z s Z) #f)
					(Lsyl (!! bwv_ret g) (iand (iand (Lsyl natvNat ,k) (Lsyl bwv_fewFits ,(small k `(Lsyl ,(pth 'anl 'anl) ,func)))) (iand (Lsyl anr ,func) (Lsyl ,(pth 'anl 'anr) ,func))))))))))
		(theorem F bwv_leafInd ((M S As N A class)) "sx_isNat A -> bwv_leafOk M S As N (sx_wTailInd A)"
			(let* ((test `(Lsyl bwv_andYes (iand (sylc nat_leTy ,e-a ,e-n) ,(tr '(opsSym (La1i bwv_lwTailInd)) 'anr))))
					(most `(mpbid (sylc sxa_leV ,e-a ,e-n) (Lsyl anl ,test)))
					(has `(Lsyl bwv_hasOk (iand (iand (sylc bw_popTy (La1i sx_isWTy_wI32) ,e-stack) ,e-a) (Lsyl anr ,test))))
					(pop `(Lmpd (Lsyl anl ,has) (Lsyl anr (Lsyl bwv_pop32 ,e-stack))))
					(type `(Lsyl (!! bwv_tailType n) (iand ,e-tails (iand (Lsyl natvNat ,e-a) ,most))))
					(fits (small e-a most)))
				`(exp (exp (iand (Lsyl anl ,pop) (mpbird ,(rw `((i . (La1i (mEqTr bwv_iwTailInd (ax_mp (ax_mp (ax_mp sx_arg1Node natvEq) bwv_addTwo) congr_w32_returnCallIndirect))))(s . ,(tr `(Lsyl anr ,pop) `(Lsyl bwv_consEq (Lsyl anr ,has))))) '(w32_callEffect M i Z s Z) #f)
					(Lsyl (!! bwv_retInd n) (iand (iand (Lsyl natvNat ,e-a) (Lsyl bwv_fewFits ,fits)) (iand (Lsyl anl ,type) (iand (Lsyl anr ,type)
						(sylc w32ex_bits32 (sylc pAddNat (La1i tu2) (Lsyl natvNat ,e-a)) (Lsyl bwv_typeFits ,fits))))))))))))
		(define in-of '(!! sx_abI w v bwv_leafOkEq))
		(define (none n) (list 'ax_mp (sym-cat "bwv_l" n) 'bwv_leafNo))
		(define (nul n) `(ax_mp ,(none n) (ax_mp ,(sym-cat "sx_" n "_set") ,in-of)))
		(define (una n p) `(sylc ,in-of (Lsyl ,(sym-cat "sx_" n "_set") sx_indSet) ,p))
		(theorem F bwv_leafAll ((M S As N X class)) "sx_isWIns X -> bwv_leafOk M S As N X"
			`(Lsyl (!! sx_abE w v bwv_leafOkEq) (!! sx_isWInsInd a ,@(map nul nullary)
				,@(map (λ (n) (una n (case n ((wTail) 'bwv_leafTail) ((wTailInd) 'bwv_leafInd) (else `(La1i ,(none n)))))) unary))))
		(theorem F pub bwv_leaves ((M S As N X B class))
			#"((bwv_tails M As N /\ (sx_isNat N /\ sx_isArities As)) /\ (sx_isWStack S /\ bwv_low S)) /\ (sx_isWIns X /\ bw_leaves X S As N = sx_True) -> bwv_on S /\ w32_transferOk M mz (bwd_ins X) B (bwv_vs S)"
			(let ((leaf `(Lmpd (Lsyl anr anr) (Lmpd (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl)) (Lsyl bwv_leafAll (Lsyl anl anr))))))
				`(iand (Lsyl anl ,leaf) (Lsyl bwv_transfer (iand (Lsyl bwv_vsStack (iand ,(pth 'anl 'anr) (Lsyl anl ,leaf))) (Lsyl anr ,leaf))))))
))
