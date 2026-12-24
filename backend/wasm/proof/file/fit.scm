# The code that the checker of code.scm takes has only instructions whose numbers fit the format
(define-library (backend wasm proof file fit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) up at same get-names)
		(only (backend amd64-baseline proof tac) by-list ih)
		(only (backend amd64-bootstrap proof sx lits) nat suc add)
		(prefix (only (bootstrap sx-compiler decode nat pow) F) bootstrap/sx-compiler/decode/nat/pow:)
		(prefix (only (bootstrap sx rec lind) F) bootstrap/sx/rec/lind:)
		(prefix (only (backend object proof bools) F) backend/object/proof/bools:)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend wasm proof file ins) F) backend/wasm/proof/file/ins:))
	(export F str sym-of add-theorem plain with-arg by-cases mps set sized list-sized)
	(begin
		(define F (unit "backend/wasm/proof/file/fit"))
		(import-unit F backend/wasm/proof/file/ins:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/pow:F)
		(import-unit F bootstrap/sx/rec/lind:F)
		(import-unit F backend/object/proof/bools:F)
		(import-unit F logic/word/lia:F)
		(define (str . xs) (apply string-append (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs)))
		(define (sym-of . xs) (string->symbol (apply str xs)))
		(define (add-theorem u name binders stmt proof)
			(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define head '(La1i sx_headNode))
		(define (ne a b) `(La1i ,(sx-sym-ne a b)))
		(define (mp4 th a b c d) `(Lmpd ,d (sxn_syl3 ,th ,a ,b ,c)))
		(def F bwk_env ((A M class) (dummy f set)) wff #"(ws_isSet A /\ sx_isNat M) /\ (A. f (sx_isNat f /\ ~ sx_head (bw_arity A f) = sym_Z -> paLT (natv f) u100000000) /\ paLT (natv M) u1000)")
		(def F bwk_on ((C A M class) (dummy s set)) wff #"E. s bw_ok C s A M = sx_True")
		(def F bwk_fit ((dummy x set)) class #"{x | sx_isWIns x /\ bwi_fits x}")
		(theorem F bwk_spec ((A class) (bound y set) (P (wff y)) (q wff) (h #"y = A -> (P <-> q)")) #"ws_isSet A -> A. y P -> q"
			'(exp (Lsyl (!! eex y (mpbid (Lsyl h anl) anr)) (Lsyl exanal (iand anl anr)))))
		(theorem F bwk_arC ((T X Y class)) #"X = Y -> ((sx_isNat X /\ ~ sx_head (bw_arity T X) = sym_Z -> paLT (natv X) u100000000) <-> (sx_isNat Y /\ ~ sx_head (bw_arity T Y) = sym_Z -> paLT (natv Y) u100000000))"
			`(imeqd (aneqd sx_indCong (noteqd (Lsyl Teqeq1 (Lsyl sx_headEq (sylc bw_arityEq ,same Lid))))) (Lsyl word_ltCongL natvEq)))
		(theorem F bwk_envIs ((T M class)) #"bwk_env T M -> (ws_isSet T /\ sx_isNat M) /\ paLT (natv M) u1000" (with-dummies (f1 f2) '(iand anl (Lsyl anr anr))))
		(theorem F bwk_neFT ()#"~ sx_False = sx_True" '(mt Teqcom sxa_neTF))

		# -- Tests
		(theorem F bwk_ifSame ((P wff) (A B C class)) #"A = C /\ B = C -> ws_if P A B = C"
			'(casesd (exp (mEqTrd (Lsyl ws_ifT anr) (Lsyl anl anl))) (exp (mEqTrd (Lsyl ws_ifF anr) (Lsyl anr anl)))))
		(theorem F bwk_ifTrue ((P wff) (X class)) #"ws_if P X sx_False = sx_True -> P /\ X = sx_True"
			'(casesd (exp (iand anr (mEqTrd (opsSym (Lsyl ws_ifT anr)) anl))) (exp (sylc absurd (La1i sxa_neTF) (mEqTrd (opsSym anl) (Lsyl ws_ifF anr))))))
		(theorem F bwk_ifFalse ((P wff) (X class)) #"ws_if P sx_False X = sx_True -> ~ P /\ X = sx_True"
			'(casesd (exp (sylc absurd (La1i sxa_neTF) (mEqTrd (opsSym anl) (Lsyl ws_ifT anr)))) (exp (iand anr (mEqTrd (opsSym (Lsyl ws_ifF anr)) anl)))))
		(theorem F bwk_ifNo ((C class)) #"bw_if C sx_wNo = sx_wNo" '(ax_mp (iani mEqId mEqId) bwk_ifSame))
		(theorem F bwk_ifOn ((C X class)) #"~ bw_if C X = sx_wNo -> sx_head C = sym_True" '(casesd (exp anr) (exp (sylc absurd anl (Lsyl ws_ifF anr)))))
		(theorem F bwk_isTrue ((C class)) #"sx_isBool C /\ sx_head C = sym_True -> C = sx_True"
			`(Lmpd (Lsyl sx_isBoolInv anl) (eord (exp anr)
				(exp (sylc absurd (mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq anr) ,head)) ,(ne 'False 'True)) (Lsyl anr anl))))))
		(theorem F bwk_lt ((X Y class)) #"(sx_isNat X /\ sx_isNat Y) /\ sx_head (nat_lt X Y) = sym_True -> paLT (natv X) (natv Y)"
			'(mpbid (Lsyl (imp sxa_ltV) anl) (Lsyl bwk_isTrue (iand (Lsyl (imp nat_ltTy) anl) anr))))

		# -- bwi_fits at a constructor, from the bound of its number
		(define (arg b) `(mpbird (Lsyl word_ltCongL ,b) Lid))
		(define plain-arg (arg '(La1i (ax_mp sx_arg1Node natvEq))))
		# (NAME BOUND LITERAL), LITERAL what bw_effect compares with; those without a number after them
		(define with-arg
			`((wGet "paLT (natv A) u1000" 4096) (wSet "paLT (natv A) u1000" 4096) (wConst "paLT (natv A) word_mod64" pow) (wConst32 "paLT (natv A) u80000000" #x80000000)
				(wLoad32 "paLT (natv A) u100000000" #x100000000) (wStore32 "paLT (natv A) u100000000" #x100000000) (wCall "paLT (natv A) u100000000" call)
				(wTail "paLT (natv A) u100000000" #f) (wTailInd "paLT (pAdd u2 (natv A)) u100000000" #f)))
		(define plain '(wAdd wSub wShl wShr wEq wLtu wEqz32 wWrap wExtend wLoad wLoad8 wStore wStore8 wGrow))
		(define tests '(((wGet wSet) (wConst) (wConst32)) ((wLoad32 wStore32 wCall wTail) (wTailInd))))
		(define (fits-at c bound)
			(lets ((leaf (λ (t) (if (eq? c t) `(exp (Lsyl ,bound (Lsyl anl anl))) `(exp (sylc absurd (mtbird (Lsyl Teqeq1 ,head) ,(ne c t)) anr)))))
					(e2 (λ (a b) `(eord ,(leaf a) ,(leaf b)))) (part (λ (p) `(exp (Lmpd anr ,p)))))
				`(iand (iand ,(part (e2 'wGet 'wSet)) (iand ,(part (leaf 'wConst)) ,(part (leaf 'wConst32))))
					(iand ,(part `(eord ,(e2 'wLoad32 'wStore32) ,(e2 'wCall 'wTail))) ,(part (leaf 'wTailInd))))))
		(define F (fold (λ (u c) (add-theorem u (sym-of "bwk_f_" c) '() (str "T. -> bwi_fits sx_" c) (fits-at c 'Lid))) F plain))
		(define F (fold (λ (u r) (add-theorem u (sym-of "bwk_f_" (car r)) '((A class)) (str (cadr r) " -> bwi_fits (sx_" (car r) " A)")
				(fits-at (car r) (if (eq? (car r) 'wTailInd) (arg `(sylc pAddEq ,same (La1i (ax_mp sx_arg1Node natvEq)))) plain-arg))))
			F with-arg))
		(define (power k)
			(if (= k 0) 'xs_pwZ
				(let ((v (expt 2 (- k 1))))
					`(mpbi (bitr (xs_pwFC0 ,(suc (- k 1))) (xs_pwFC1 ,(add v v))) (ax_mp ,(power (- k 1)) (ax_mp ,(nat v) sxa_pwS))))))
		(theorem F bwk_pow () (str "natv (nat_pow2 (" (sxb-lit 64) ")) = word_mod64")
			`(mEqTr (ax_mp ,(sxb-isnat 64) sxa_pow2V) (mEqTr (ax_mp (ax_mp tru ,(sxb-natv 64)) sxa_pow2Cong) (ax_mp ,(power 64) (ax_mp ,(nat (expt 2 64)) sxa_pwV)))))
		(theorem F bwk_small ((A class)) #"pNat A /\ paLT A u2 -> paLT A u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwk_two () #"paLT u2 u100000000" (proof (by lia)))
		(theorem F bwk_params ((A M class)) #"(pNat A /\ pNat M) /\ (~ paLT M A /\ paLT M u1000) -> paLT (pAdd u2 A) u100000000" (proof (by lia :cert ((0 1) (1 1)))))

		# -- An instruction takes no stack from none, and its number fits if it leaves one
		(define opaque '(nat_lt nat_cmp nat_pow2 natv))
		(define (ctor c a) (if (assq c with-arg) (list (sym-of "sx_" c) a) (list (sym-of "sx_" c))))
		(define ctors (append plain (map car with-arg)))
		(define (row name c rest hd . tail) (list (sym-of name c) (append (if (assq c with-arg) '(A) '()) rest) '() (cons hd (cons (ctor c 'A) tail))))
		(generate F (λ (env mutation)
			(append
				(map (λ (c) (apply equation (append (list env (row "bwk_e_" c '(S) 'bw_effect 'S)) '(bw_if bw_push bw_pop) opaque))) ctors)
				(map (λ (c) (apply equation (append (list env (row "bwk_n_" c '() 'bw_effect '(sx_wNo))) '(bw_if) opaque))) ctors)
				(map (λ (c) (apply equation (append (list env (row "bwk_l_" c '(S T M) 'bw_leaves 'S 'T 'M)) '(bw_has bw_arity bw_pop nat_pred nat_le bool_and) opaque))) ctors)
				(list (equation env '(bwk_emptyNo () () (bw_empty (sx_wNo)))) (equation env '(bwk_emptyNil () () (bw_empty (sx_wIs (sx_Nil)))))))))
		# X e. {x | ..} for the constructors, from their theorems, by the congruence CG
		(define (cases cg name)
			`(!! sx_isWInsInd a ,@(map (λ (c)
				(let ((set (sym-of "sx_" c "_set")) (th (sym-of name c)))
					(if (assq c with-arg) `(sylc (!! sx_abI w u ,cg) (Lsyl ,set sx_indSet) ,th) `(ax_mp ,th (ax_mp ,set (!! sx_abI w u ,cg))))))
				'(wAdd wSub wShl wShr wEq wLtu wEqz32 wWrap wExtend wLoad wLoad8 wStore wStore8 wGrow wGet wSet wConst wConst32 wLoad32 wStore32 wCall wTail wTailInd))))
		(define (by-cases cg name) `(Lsyl (!! sx_abE w u ,cg) ,(cases cg name)))
		(define ctx2 "sx_isNat A -> ")
		(theorem F bwk_effCall ((A S class)) #"sx_isNat A -> ~ bw_effect (sx_wCall A) S = sx_wNo -> paLT (natv A) u100000000"
			(lets ((two (sxb-isnat 2)) (cmp `(sylc sxa_cmpT (Lsyl anl anl) (La1i ,two))) (hd (λ (c) `(mEqTrd (Lsyl sx_headEq anr) ,head)))
					(no (λ (c) `(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,(hd 'Gt)) ,(ne 'Gt c))))))
				`(exp (sxa_ord3 (sylc nat_cmpTy anl (La1i ,two))
					(exp (Lsyl bwk_small (iand (Lsyl natvNat (Lsyl anl anl)) (mpbid (Lsyl congr_paLT (iand ,same ,(sxb-natv 2))) (Lmpd anr (Lsyl anl (Lsyl anl ,cmp)))))))
					(exp (mpbird (Lsyl word_ltCongL (mEqTrd (Lmpd anr (Lsyl anr (Lsyl anl ,cmp))) ,(sxb-natv 2))) (La1i bwk_two)))
					(exp (sylc absurd (Lsyl anr anl) (mEqTrd (La1i bwk_e_wCall) (mEqTrd ,(no 'Lt) ,(no 'Eq)))))))))
		(define F
			(fold
				(λ (u r)
					(lets ((c (car r)) (e (sym-of "bwk_e_" c)) (f (sym-of "bwk_f_" c)) (lim (caddr r)) (ty (λ (p) `(iand anl (La1i ,p))))
							(below (λ (ty val) `(mpbid (Lsyl congr_paLT (iand ,same ,val)) (Lsyl bwk_lt (iand (iand anl (La1i ,ty)) (Lsyl bwk_ifOn (mtbid (Lsyl Teqeq1 (La1i ,e)) anr))))))))
						(add-theorem u (sym-of "bwk_g_" c) '((A S class)) (str "sx_isNat A -> ~ bw_effect (sx_" c " A) S = sx_wNo -> bwi_fits (sx_" c " A)")
							(cond
								((not lim) `(exp (sylc absurd anr (La1i ,e))))
								((eq? lim 'call) `(exp (Lsyl ,f (imp bwk_effCall))))
								((eq? lim 'pow) `(exp (Lsyl ,f ,(below `(ax_mp ,(sxb-isnat 64) nat_pow2Ty) '(La1i bwk_pow)))))
								(else `(exp (Lsyl ,f ,(below (sxb-isnat lim) (sxb-natv lim)))))))))
				(fold (λ (u c) (add-theorem u (sym-of "bwk_g_" c) '((S class)) (str "~ bw_effect sx_" c " S = sx_wNo -> bwi_fits sx_" c) `(La1i (ax_mp tru ,(sym-of "bwk_f_" c))))) F plain)
				with-arg))
		(define same-if '(iani mEqId mEqId))
		(define F
			(fold
				(λ (u r)
					(let ((n (sym-of "bwk_n_" (car r))))
						(add-theorem u (sym-of "bwk_m_" (car r)) '((A class)) (str "sx_isNat A -> bw_effect (sx_" (car r) " A) sx_wNo = sx_wNo")
							`(La1i ,(cond ((not (caddr r)) n) ((eq? (caddr r) 'call) `(mEqTr ,n (ax_mp (iani mEqId (ax_mp ,same-if bwk_ifSame)) bwk_ifSame))) (else `(mEqTr ,n bwk_ifNo)))))))
				(fold (λ (u c) (add-theorem u (sym-of "bwk_m_" c) '() (str "bw_effect sx_" c " sx_wNo = sx_wNo") (sym-of "bwk_n_" c))) F plain)
				with-arg))
		(theorem F bwk_effC ((X Y S class)) #"X = Y -> ((~ bw_effect X S = sx_wNo -> bwi_fits X) <-> (~ bw_effect Y S = sx_wNo -> bwi_fits Y))"
			`(imeqd (noteqd (Lsyl Teqeq1 (sylc bw_effectEq Lid ,same))) bwi_fitsC))
		(theorem F bwk_eff ((I S class)) #"sx_isWIns I -> ~ bw_effect I S = sx_wNo -> bwi_fits I" (by-cases 'bwk_effC "bwk_g_"))
		(theorem F bwk_noC ((X Y class)) #"X = Y -> (bw_effect X sx_wNo = sx_wNo <-> bw_effect Y sx_wNo = sx_wNo)" `(Lsyl Teqeq1 (sylc bw_effectEq Lid ,same)))
		(theorem F bwk_effNo ((I class)) #"sx_isWIns I -> bw_effect I sx_wNo = sx_wNo" (by-cases 'bwk_noC "bwk_m_"))

		# -- The end of a body by a call
		(define env-of '(Lsyl anr anl))
		(theorem F bwk_leafTail ((A S T M class)) #"(sx_isNat A /\ bwk_env T M) /\ bw_leaves (sx_wTail A) S T M = sx_True -> paLT (natv A) u100000000"
			`(Lmpd (iand (Lsyl anl anl) (Lsyl anl (Lsyl bwk_ifFalse (mEqTrd (opsSym (La1i bwk_l_wTail)) anr))))
				(sylc (!! bwk_spec f bwk_arC) (Lsyl sx_indSet (Lsyl anl anl)) (Lsyl anl (Lsyl anr ,env-of)))))
		(theorem F bwk_leafInd ((A S T M class)) #"(sx_isNat A /\ bwk_env T M) /\ bw_leaves (sx_wTailInd A) S T M = sx_True -> paLT (pAdd u2 (natv A)) u100000000"
			(lets ((a '(Lsyl anl anl)) (env `(Lsyl bwk_envIs ,env-of)) (m `(Lsyl anr (Lsyl anl ,env))))
				`(Lsyl bwk_params (iand (iand (Lsyl natvNat ,a) (Lsyl natvNat ,m)) (iand
					(mpbid (sylc sxa_leV ,a ,m) (Lsyl bwk_isTrue (iand (sylc nat_leTy ,a ,m) (Lsyl anl (Lsyl bwk_ifTrue (mEqTrd (opsSym (La1i bwk_l_wTailInd)) anr))))))
					(Lsyl anr ,env))))))
		(define F
			(fold
				(λ (u c)
					(let ((tail (assq c '((wTail . bwk_leafTail) (wTailInd . bwk_leafInd)))) (t (if (assq c with-arg) (str "(sx_" c " A)") (str "sx_" c))) (e `(La1i ,(sym-of "bwk_l_" c))))
						(lets ((goal (str "bwk_env T M /\\ bw_leaves " t " S T M = sx_True -> bwi_fits " t)) (no `(sylc absurd (La1i sxa_neTF) (mEqTrd (opsSym anr) ,e))))
							(add-theorem u (sym-of "bwk_t_" c) (if (assq c with-arg) '((A S T M class)) '((S T M class))) (if (assq c with-arg) (str "sx_isNat A -> " goal) goal)
								(cond
									(tail `(exp (Lsyl ,(sym-of "bwk_f_" c) (Lsyl ,(cdr tail) (iand (iand anl (Lsyl anl anr)) (Lsyl anr anr))))))
									((assq c with-arg) `(La1i ,no)) (else no))))))
				F ctors))
		(theorem F bwk_leafC ((X Y S T M class))
			#"X = Y -> ((bwk_env T M /\ bw_leaves X S T M = sx_True -> bwi_fits X) <-> (bwk_env T M /\ bw_leaves Y S T M = sx_True -> bwi_fits Y))"
			`(imeqd (aneqd (La1i Lbiid) (Lsyl Teqeq1 ,(mp4 'bw_leavesEq 'Lid same same same))) bwi_fitsC))
		(theorem F bwk_leaf ((I S T M class)) #"sx_isWIns I -> bwk_env T M /\ bw_leaves I S T M = sx_True -> bwi_fits I" (by-cases 'bwk_leafC "bwk_t_"))
		(theorem F bwk_popNo ((X class)) #"bw_pop X sx_wNo = sx_wNo" '(ax_mp sx_headNode ws_ifT))
		(theorem F bwk_hasNo ((N class)) #"bw_has sx_wNo N = sx_False" '(ax_mp sx_headNode ws_ifT))
		(theorem F bwk_andNo ((X Y class)) #"Y = sx_False -> bool_and X Y = sx_False" `(Lsyl bwk_ifSame (iand Lid ,same)))
		(theorem F bwk_leafNo ((I T M class)) #"bw_leaves I sx_wNo T M = sx_False"
			`(ax_mp (iani (ax_mp (iani mEqId bwk_hasNo) bwk_ifSame)
				(ax_mp (iani (ax_mp (mEqTr (ax_mp mEqId (ax_mp bwk_popNo bw_hasEq)) bwk_hasNo) bwk_andNo) mEqId) bwk_ifSame)) bwk_ifSame))

		# -- Lines
		(generate F (λ (env mutation) (list
			(equation env '(bwk_lnNil (S) ((ws_isSet S) (sx_sized (sx_Nil))) (bw_line (sx_Nil) S)) 'bw_empty)
			(equation env '(bwk_lnCons (I L S) ((ws_isSet I) (ws_isSet L) (ws_isSet S) (sx_sized (sx_Cons I L))) (bw_line (sx_Cons I L) S)) 'bw_empty 'bw_effect))))
		(define list-sized '(ax_mp sxt_WInsSized sx_isListSized))
		# bw_line at x and l, the head and the tail in the context of `by-list`, K layers in; at the stack whose set proof is S
		(define (head-of k) `(Lsyl sx_isWIns_elE (Lsyl sx_elOf ,(at k 1))))
		(define (cons-at k s)
			(mp4 'bwk_lnCons `(Lsyl sx_indSet ,(head-of k)) `(Lsyl sx_indSet ,(at k 2)) s `(Lsyl ,list-sized (sylc sx_isList_Cons (Lsyl sx_elOf ,(at k 1)) ,(at k 2)))))
		(theorem F bwk_lineNoC ((X Y class)) #"X = Y -> (bw_line X sx_wNo = sx_False <-> bw_line Y sx_wNo = sx_False)" `(Lsyl Teqeq1 (sylc bw_lineEq Lid ,same)))
		(theorem F bwk_lineNo ((L class)) #"sx_isList sxt_WIns L -> bw_line L sx_wNo = sx_False"
			`(ax_mp tru ,(by-list 'bwk_lineNoC `(La1i (mEqTr (ax_mp (ax_mp sx_isList_Nil ,list-sized) (ax_mp sx_wNo_set bwk_lnNil)) bwk_emptyNo))
				`(mEqTrd ,(cons-at 3 '(La1i sx_wNo_set)) (mEqTrd (sylc bw_lineEq ,same (Lsyl bwk_effNo ,(head-of 3))) ,(ih 'bwk_lineNoC 3))))))
		(theorem F bwk_lineOn ((L E class)) #"sx_isList sxt_WIns L /\ bw_line L E = sx_True -> ~ E = sx_wNo"
			`(mtd (La1i sxa_neTF) (exp (mEqTrd (opsSym (Lsyl anr anl)) (mEqTrd (sylc bw_lineEq ,same anr) (Lsyl bwk_lineNo (Lsyl anl anl)))))))
		(theorem F bwk_fitC ((X Y class)) #"X = Y -> (sx_isWIns X /\ bwi_fits X <-> sx_isWIns Y /\ bwi_fits Y)" '(aneqd sx_indCong bwi_fitsC))
		(theorem F bwk_fitI ((X class)) #"sx_isWIns X /\ bwi_fits X -> X e. bwk_fit" '(sylc (!! sx_abI w u bwk_fitC) (Lsyl sx_indSet anl) Lid))
		(theorem F bwk_fitE ((X class)) #"X e. bwk_fit -> sx_isWIns X /\ bwi_fits X" '(!! sx_abE w u bwk_fitC))
		(def F local bwk_lineOk ((L class) (dummy s set)) wff #"A. s (bw_line L s = sx_True -> sx_isList bwk_fit L)")
		(theorem F bwk_lineIs ((L class) (bound s set)) #"bwk_lineOk L <-> A. s (bw_line L s = sx_True -> sx_isList bwk_fit L)" 'biid)
		(theorem F bwk_lineC ((X Y class)) #"X = Y -> (bwk_lineOk X <-> bwk_lineOk Y)"
			`(bitr4g (!! bwk_lineIs s) (!! bwk_lineIs s) (!! aleqd s (imeqd (Lsyl Teqeq1 (sylc bw_lineEq Lid ,same)) sx_indCong))))
		(theorem F bwk_lineS ((L X Y class) (Q wff)) #"X = Y -> ((bw_line L X = sx_True -> Q) <-> (bw_line L Y = sx_True -> Q))"
			`(imeqd (Lsyl Teqeq1 (sylc bw_lineEq ,same Lid)) (La1i Lbiid)))
		(theorem F bwk_lineAll ((L class)) #"sx_isList sxt_WIns L -> bwk_lineOk L"
			(lets ((go `(mEqTrd (opsSym ,(cons-at 4 '(La1i ws_setSet))) anr)) (x (head-of 4)) (all (λ (p) `(Lsyl (bi2i (!! bwk_lineIs s)) (!! iald s (exp ,p))))))
				`(ax_mp tru ,(by-list 'bwk_lineC (all '(La1i sx_isList_Nil))
					(all `(sylc sx_isList_Cons
						(Lsyl bwk_fitI (iand ,x (Lmpd (Lsyl bwk_lineOn (iand ,(at 4 2) ,go)) (Lsyl bwk_eff ,x))))
						(Lmpd ,go (sylc (!! bwk_spec t bwk_lineS) (sylc bw_effectSet (Lsyl sx_indSet ,x) (La1i ws_setSet)) (Lsyl (bi1i (!! bwk_lineIs t)) (Lsyl ,(ih 'bwk_lineC 3) anl))))))))))
		(theorem F bwk_lineFits ((L S class)) #"sx_isList sxt_WIns L /\ (ws_isSet S /\ bw_line L S = sx_True) -> sx_isList bwk_fit L"
			'(Lmpd (Lsyl anr anr) (sylc (!! bwk_spec s bwk_lineS) (Lsyl anl anr) (Lsyl (bi1i (!! bwk_lineIs s)) (Lsyl bwk_lineAll anl)))))

		# -- Codes
		(generate F (λ (env mutation)
			(let ((eq (λ (name vars ctor extra) (equation env (list name vars `(,@(map (λ (x) (list 'ws_isSet x)) (append (cdr ctor) '(S T M))) (sx_sized ,ctor) ,@extra) (list 'bw_ok ctor 'S 'T 'M))
					'bw_empty 'bw_tail 'bw_leaves 'bw_effect 'bw_line 'bool_and 'bw_pop)))
					(call (λ (x r) `(wceq (bw_ok ,x (sx_wIs (sx_Nil)) T M) ,r))))
				(list (eq 'bwk_okEnd '(S T M) '(sx_wEnd) '()) (eq 'bwk_okThen '(I K S T M) '(sx_wThen I K) '()) (eq 'bwk_okIf '(U V K S T M) '(sx_wIf U V K) '())
					(eq 'bwk_okFork '(U V S T M OU OV) '(sx_wFork U V) (list (call 'U 'OU) (call 'V 'OV)))))))
		(theorem F bwk_okC ((X Y S T M class)) #"X = Y -> bw_ok X S T M = bw_ok Y S T M" (mp4 'bw_okEq 'Lid same same same))
		(theorem F bwk_okS ((X Y C T M class)) #"X = Y -> bw_ok C X T M = bw_ok C Y T M" (mp4 'bw_okEq same 'Lid same same))
		(define (mps th . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,th) ps))
		(define (set p) `(Lsyl sx_indSet ,p))
		(define (sized p) `(Lsyl sx_isWCodeSized ,p))
		(theorem F bwk_thenIs ((I K S T M class)) #"(sx_isWIns I /\ sx_isWCode K) /\ (ws_isSet S /\ (ws_isSet T /\ ws_isSet M)) -> bw_ok (sx_wThen I K) S T M = ws_if (bw_tail I = sx_True) (ws_if (sx_head K = sym_wEnd) (bw_leaves I S T M) sx_False) (bw_ok K (bw_effect I S) T M)"
			(mps 'bwk_okThen (set '(Lsyl anl anl)) (set '(Lsyl anr anl)) '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr)) (sized '(Lsyl (imp sx_isWCode_wThen) anl))))
		(theorem F bwk_ifIs ((U V K S T M class)) #"((sx_isList sxt_WIns U /\ sx_isList sxt_WIns V) /\ sx_isWCode K) /\ (ws_isSet S /\ (ws_isSet T /\ ws_isSet M)) -> bw_ok (sx_wIf U V K) S T M = ws_if (bool_and (bw_line U (sx_wIs sx_Nil)) (bw_line V (sx_wIs sx_Nil)) = sx_True) (bw_ok K (bw_pop sx_wI32 S) T M) sx_False"
			(lets ((u '(Lsyl anl (Lsyl anl anl))) (v '(Lsyl anr (Lsyl anl anl))) (k '(Lsyl anr anl)))
				(mps 'bwk_okIf (set u) (set v) (set k) '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr)) (sized `(sxn_syl3 sx_isWCode_wIf ,u ,v ,k)))))
		(theorem F bwk_forkIs ((U V S T M class)) #"(sx_isWCode U /\ sx_isWCode V) /\ (ws_isSet S /\ (ws_isSet T /\ ws_isSet M)) -> bw_ok (sx_wFork U V) S T M = ws_if (bw_empty (bw_pop sx_wI32 S) = sx_True) (bw_ok__1 (bw_ok U (sx_wIs sx_Nil) T M) (bw_ok V (sx_wIs sx_Nil) T M)) sx_False"
			(mps 'bwk_okFork (set '(Lsyl anl anl)) (set '(Lsyl anr anl)) '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))
				(sized '(Lsyl (imp sx_isWCode_wFork) anl)) same same))

		# no code is taken at no stack
		(define no-sets '(iand (La1i sx_wNo_set) (Lsyl anr anr)))
		(define ih-false '(Lmpd (Lsyl anr anr) (Lsyl anl anr)))
		(theorem F bwk_noThen ((I K T M class)) #"(sx_isWIns I /\ sx_isWCode K) /\ ((ws_isSet T /\ ws_isSet M -> bw_ok K sx_wNo T M = sx_False) /\ (ws_isSet T /\ ws_isSet M)) -> bw_ok (sx_wThen I K) sx_wNo T M = sx_False"
			`(mEqTrd (Lsyl bwk_thenIs (iand anl ,no-sets)) (Lsyl bwk_ifSame (iand (La1i (ax_mp (iani bwk_leafNo mEqId) bwk_ifSame))
				(mEqTrd (Lsyl bwk_okS (Lsyl bwk_effNo (Lsyl anl anl))) ,ih-false)))))
		(theorem F bwk_noIf ((U V K T M class)) #"((sx_isList sxt_WIns U /\ sx_isList sxt_WIns V) /\ sx_isWCode K) /\ ((ws_isSet T /\ ws_isSet M -> bw_ok K sx_wNo T M = sx_False) /\ (ws_isSet T /\ ws_isSet M)) -> bw_ok (sx_wIf U V K) sx_wNo T M = sx_False"
			`(mEqTrd (Lsyl bwk_ifIs (iand anl ,no-sets)) (Lsyl bwk_ifSame (iand (mEqTrd (La1i (ax_mp bwk_popNo bwk_okS)) ,ih-false) ,same))))
		(theorem F bwk_noFork ((U V T M class)) #"(sx_isWCode U /\ sx_isWCode V) /\ (ws_isSet T /\ ws_isSet M) -> bw_ok (sx_wFork U V) sx_wNo T M = sx_False"
			'(mEqTrd (Lsyl bwk_forkIs (iand anl (iand (La1i sx_wNo_set) anr)))
				(La1i (ax_mp (mtbir (ax_mp (mEqTr (ax_mp bwk_popNo bw_emptyEq) bwk_emptyNo) Teqeq1) bwk_neFT) ws_ifF))))
		(theorem F bwk_noEnd ((T M class)) #"ws_isSet T /\ ws_isSet M -> bw_ok sx_wEnd sx_wNo T M = sx_False"
			`(mEqTrd ,(mps 'bwk_okEnd '(La1i sx_wNo_set) 'anl 'anr '(La1i (ax_mp sx_isWCode_wEnd sx_isWCodeSized))) (La1i bwk_emptyNo)))
		(theorem F bwk_noC2 ((X Y T M class)) #"X = Y -> ((ws_isSet T /\ ws_isSet M -> bw_ok X sx_wNo T M = sx_False) <-> (ws_isSet T /\ ws_isSet M -> bw_ok Y sx_wNo T M = sx_False))"
			'(imeqd (La1i Lbiid) (Lsyl Teqeq1 bwk_okC)))
		(theorem F bwk_okNo ((C T M class)) #"sx_isWCode C -> ws_isSet T /\ ws_isSet M -> bw_ok C sx_wNo T M = sx_False"
			(lets ((abI '(!! sx_abI w u bwk_noC2)) (hyp (λ (p) `(Lsyl (!! sx_abE w u bwk_noC2) (Lsyl sx_elOf ,p)))))
				`(Lsyl (!! sx_abE w u bwk_noC2) (!! sx_isWCodeInd a b c
					(ax_mp bwk_noEnd (ax_mp sx_wEnd_set ,abI))
					(exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_wThen_set)))
						(exp (Lsyl bwk_noThen (iand (Lsyl anl anl) (iand ,(hyp '(Lsyl anr anl)) anr)))))))
					(exp (exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet (ax_mp ws_setSet sx_wIf_set))))
						(exp (Lsyl bwk_noIf (iand (Lsyl anl anl) (iand ,(hyp '(Lsyl anr anl)) anr))))))))
					(exp (exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_wFork_set)))
						(exp (Lsyl bwk_noFork (iand (iand ,(up 4) ,(at 4 2)) anr)))))))))))
		(theorem F bwk_okOn ((K E T M class)) #"(ws_isSet T /\ ws_isSet M) /\ (sx_isWCode K /\ bw_ok K E T M = sx_True) -> ~ E = sx_wNo"
			`(mtd (La1i sxa_neTF) (exp (mEqTrd (opsSym (Lsyl (Lsyl anr anr) anl)) (mEqTrd (Lsyl bwk_okS anr) (Lmpd (Lsyl anl anl) (Lsyl bwk_okNo (Lsyl (Lsyl anl anr) anl))))))))
		(theorem F congr_bw_ok ((A1 A2 A3 A4 B1 B2 B3 B4 class)) #"A1 = B1 /\ (A2 = B2 /\ (A3 = B3 /\ A4 = B4)) -> bw_ok A1 A2 A3 A4 = bw_ok B1 B2 B3 B4"
			(mp4 'bw_okEq 'anl '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))))
		(theorem F bwk_onI ((K E T M class)) #"ws_isSet E /\ bw_ok K E T M = sx_True -> bwk_on K T M"
			(get-names '((s anl)) (λ (lf eq) (lf '(= (bw_ok K s T M) sx_True) 'anr))))
		(theorem F bwk_envSets ((T M class)) #"bwk_env T M -> ws_isSet T /\ ws_isSet M" '(Lsyl (iand anl (Lsyl sx_indSet anr)) (Lsyl anl bwk_envIs)))
		(define nil-stack '(ax_mp sx_isList_Nil sx_isWStack_wIs))
		(define nil-set `(ax_mp ,nil-stack sx_indSet))
		(theorem F bwk_endOf ((K class)) #"sx_isWCode K /\ sx_head K = sym_wEnd -> K = sx_wEnd"
			(let ((no (λ (c) `(exp (sylc absurd (mtbird (Lsyl Teqeq1 (Lsyl anl anr)) ,(ne c 'wEnd)) (Lsyl anr anl))))))
				`(Lmpd (Lsyl sx_isWCodeInv anl) (eord (eord (eord (exp anr) ,(no 'wThen)) ,(no 'wIf)) ,(no 'wFork)))))
		(theorem F bwk_onEnd ((K T M class)) #"(sx_isWCode K /\ sx_head K = sym_wEnd) /\ bwk_env T M -> bwk_on K T M"
			`(Lsyl bwk_onI (iand (La1i ,nil-set) (mEqTrd (Lsyl bwk_okC (Lsyl bwk_endOf anl))
				(mEqTrd ,(mps 'bwk_okEnd `(La1i ,nil-set) '(Lsyl anl (Lsyl bwk_envSets anr)) '(Lsyl anr (Lsyl bwk_envSets anr)) '(La1i (ax_mp sx_isWCode_wEnd sx_isWCodeSized))) (La1i bwk_emptyNil))))))

		# at a stack S, from the value of bw_ok; then at some stack
		(define sets-of '(Lsyl bwk_envSets (Lsyl anr anl)))
		(define (value is) `(mEqTrd (opsSym (Lsyl ,is (iand (Lsyl anl anl) (iand (Lsyl anl anr) ,sets-of)))) (Lsyl anr anr)))
		(theorem F bwk_atThen ((I K S T M class)) #"((sx_isWIns I /\ sx_isWCode K) /\ bwk_env T M) /\ (ws_isSet S /\ bw_ok (sx_wThen I K) S T M = sx_True) -> bwi_fits I /\ bwk_on K T M"
			(lets ((i '(Lsyl anl (Lsyl anl anl))) (k '(Lsyl anr (Lsyl anl anl))) (v (value 'bwk_thenIs)) (in (λ (p) `(Lsyl ,p anl)))
					(end `(Lsyl bwk_ifTrue (mEqTrd (opsSym (Lsyl ws_ifT anr)) ,(in v)))) (go `(mEqTrd (opsSym (Lsyl ws_ifF anr)) ,(in v))))
				`(casesd
					(exp (iand (Lmpd (iand ,(in '(Lsyl anr anl)) (Lsyl anr ,end)) (Lsyl bwk_leaf ,(in i))) (Lsyl bwk_onEnd (iand (iand ,(in k) (Lsyl anl ,end)) ,(in '(Lsyl anr anl))))))
					(exp (iand (Lmpd (Lsyl bwk_okOn (iand ,(in sets-of) (iand ,(in k) ,go))) (Lsyl bwk_eff ,(in i)))
						(Lsyl bwk_onI (iand (sylc bw_effectSet ,(set (in i)) ,(in '(Lsyl anl anr))) ,go)))))))
		(theorem F bwk_atIf ((U V K S T M class)) #"(((sx_isList sxt_WIns U /\ sx_isList sxt_WIns V) /\ sx_isWCode K) /\ bwk_env T M) /\ (ws_isSet S /\ bw_ok (sx_wIf U V K) S T M = sx_True) -> (sx_isList bwk_fit U /\ sx_isList bwk_fit V) /\ bwk_on K T M"
			(lets ((ty '(Lsyl anl (Lsyl anl anl))) (u `(Lsyl anl ,ty)) (v `(Lsyl anr ,ty)) (both `(Lsyl bwk_ifTrue ,(value 'bwk_ifIs))) (lines `(Lsyl bwk_ifTrue (Lsyl anl ,both)))
					(fits (λ (l e) `(Lsyl bwk_lineFits (iand ,l (iand (La1i ,nil-set) ,e))))))
				`(iand (iand ,(fits u `(Lsyl bwk_isTrue (iand (sylc bw_lineTy ,u (La1i ,nil-stack)) (Lsyl anl ,lines)))) ,(fits v `(Lsyl anr ,lines)))
					(Lsyl bwk_onI (iand (sylc bw_popSet (La1i sx_wI32_set) (Lsyl anl anr)) (Lsyl anr ,both))))))
		(theorem F bwk_atFork ((U V S T M class)) #"((sx_isWCode U /\ sx_isWCode V) /\ bwk_env T M) /\ (ws_isSet S /\ bw_ok (sx_wFork U V) S T M = sx_True) -> bwk_on U T M /\ bwk_on V T M"
			(lets ((both `(Lsyl bwk_ifTrue (Lsyl anr (Lsyl bwk_ifTrue ,(value 'bwk_forkIs))))) (on (λ (side) `(Lsyl bwk_onI (iand (La1i ,nil-set) (Lsyl ,side ,both))))))
				`(iand ,(on 'anl) ,(on 'anr))))
		(define (from-on th) `(Lmpd anr (!! opsElim s (exp (Lsyl ,th (iand (Lsyl anl anl) (iand (La1i ws_setSet) anr)))))))
		(theorem F pub bwk_onThen ((I K A M class)) #"((sx_isWIns I /\ sx_isWCode K) /\ bwk_env A M) /\ bwk_on (sx_wThen I K) A M -> bwi_fits I /\ bwk_on K A M" (from-on 'bwk_atThen))
		(theorem F pub bwk_onIf ((U V K A M class)) #"(((sx_isList sxt_WIns U /\ sx_isList sxt_WIns V) /\ sx_isWCode K) /\ bwk_env A M) /\ bwk_on (sx_wIf U V K) A M -> (sx_isList bwk_fit U /\ sx_isList bwk_fit V) /\ bwk_on K A M" (from-on 'bwk_atIf))
		(theorem F pub bwk_onFork ((U V A M class)) #"((sx_isWCode U /\ sx_isWCode V) /\ bwk_env A M) /\ bwk_on (sx_wFork U V) A M -> bwk_on U A M /\ bwk_on V A M" (from-on 'bwk_atFork))))
