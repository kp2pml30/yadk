# The words of a block's record are the types of its parameters, and give the widths that the names have where it starts
(define-library (backend baseline proof typed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx text terms) el-ex eqs)
		(backend object proof tac)
		(only (backend baseline proof made) with)
		(prefix (only (backend baseline proof closed) F) backend/baseline/proof/closed:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/typed"))
		(import-unit F backend/baseline/proof/closed:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))

		# --A class of pairs of numbers is a set
		(def F local ble_nats ((C class) (dummy t i e set)) wff #"A. t (t ec. C -> E. i E. e ((pNat i /\ pNat e) /\ zOp i e t))")
		(theorem F ble_natsSet ((C class) (bound s set)) #"ble_nats C -> E. s s = C"
			(named `(!! opsUse o1 (La1i (!! omegaExists o1)) (!! opsUse p1 (La1i (! powerBound o1 p1)) (!! opsUse q1 (La1i (! powerBound p1 q1)) (Lsyl (!! bsSep s t) (!! ialda t
				,(let ((is-nat (λ (x p) `(mpbird (Lsyl (!! omegaFinite ,x) ,(from 5 'anr)) (Lsyl lit_fin ,p)))))
					(with 'i1 `(Lmpd anr (Lsyl (!! eal t) ,(from 3 'anl))) (with 'e1 'anr
						`(Lmpd ,(from 0 'anr 'anr) (bsOp ,(from 4 'anr) ,(from 3 'anr) ,(is-nat 'i1 (from 0 'anr 'anl 'anl)) ,(is-nat 'e1 (from 0 'anr 'anl 'anr))))))))))))))

		# --The kind of a type: its word is the width, and 0 for code
		(define (kind-is t x) (str "(pNat " x #" /\ (~ paLT u40 " x #" /\ ((" t " = yb_bv " x #" /\ blv_width " x #") \/ (E. s " t #" = yb_code s /\ " x " = mz))))"))
		(theorem F ble_typeIsC ((T X Y class) (bound s set)) (str "X = Y -> (" (kind-is "T" "X") " <-> " (kind-is "T" "Y") ")") (proof (by congr)))
		(theorem F ble_typeIs ((T X class) (bound s set)) (str "blv_kind mz T X -> " (kind-is "T" "X"))
			(named `(eori
				,(el-ex '(n) '(mpbird (Lsyl (!! ble_typeIsC s) (Lsyl anl anr)) (iand (Lsyl anl (Lsyl anr anr)) (iand (Lsyl anr (Lsyl anr (Lsyl anr anr))) (orld (iand anl (Lsyl anr anr)))))))
				(eori (mpbird (Lsyl (!! ble_typeIsC s) anr) (iand (La1i pZeroNat) (iand (La1i (ax_mp ,(bkM-nat 64) ordZeroLeast)) (orrd (iand anl ,same)))))
					(sylc absurd (La1i ,(ne 0 37)) (Lsyl anl anl))))))
		(theorem F ble_bvNot ((n m set)) "yb_bv n = yb_bv m -> n = m" `(Lsyl anr (xInjD ,(num 0) xSetS ,(num 0) xSetS Lid)))
		(theorem F ble_codeNot ((n s set) (P wff)) "yb_bv n = yb_code s -> P" `(sylc absurd (La1i ,(ne 0 1)) (Lsyl anl (xInjD ,(num 0) xSetS ,(num 1) xSetS Lid))))

		# --The rows of the types: the name of the word `k` is `ms k`
		(define few #"(blv_isFew E /\ blv_row S u1 E)")
		(define (kind-at t) (str #"(paLT j E /\ pr (ms j) " t #" e. S -> E. y (blv_item O (blv_at p q) j y /\ blv_kind mz " t " y))"))
		(def F ble_kinds ((O S E class) (p q set) (dummy j u y set)) wff (str "A. j A. u " (kind-at "u")))
		(define given (str "((" few #" /\ ble_kinds O S E p q) /\ pNat p)"))
		(theorem F ble_afterOne ((K class)) "pNat K -> pAdd u1 K = ms K" (proof (by lia)))
		(theorem F ble_rowInv ((S E class) (bound x t k set)) #"(blv_row S u1 E /\ pNat E) /\ pr x t e. S -> E. k ((pNat k /\ paLT k E) /\ x = ms k)"
			(let ((nat '(Lsyl lzUnderNat (iand anl (Lsyl lzUnderNext (Lsyl anl anr))))))
				(named `(Lmpd (Lmpd anr (Lsyl (!! eal t) (Lsyl (!! eal x) ,(from 0 'anl 'anl 'anl))))
					(!! eximd k (Lsyl (exp (iand (iand ,nat (Lsyl anl anr)) ,(tr '(Lsyl anr anr) `(Lsyl ble_afterOne ,nat)))) (Lsyl anr anl)))))))
		(theorem F ble_elClass ((X Y T S class)) "X = Y -> (pr X T e. S <-> pr Y T e. S)" (proof (by congr)))
		(theorem F ble_typeKindC ((O E S T class) (p q j t set) (bound y set)) (str "t = T -> (" (kind-at "t") " <-> " (kind-at "T") ")") (proof (by congr)))
		(theorem F ble_typeAt ((O E S T class) (p q set) (bound k z s set) (hT "xSet T"))
			(str given #" /\ ((pNat k /\ paLT k E) /\ pr (ms k) T e. S) -> E. z (blv_word O p (pAdd u8 k) z /\ " (kind-is "T" "z") ")")
			(named `(!! opsUse u (La1i hT) (Lmpd (Lmpd (iand ,(from 1 'anr 'anl 'anr) ,(from 1 'anr 'anr)) (mpbid (Lsyl (!! ble_typeKindC z) anr) (Lsyl (!! eal u) (Lsyl (!! eal k) ,(from 1 'anl 'anl 'anr)))))
				(La1i (!! eximi z (iand (Lsyl ble_itemAt anl) (Lsyl (!! ble_typeIs s) anr))))))))
		(theorem F pub ble_typedFull ((O S E class) (p q set)) (str given " -> ble_full O p E")
			(named `(!! ialda k ,(with 't `(Lsyl (!! ble_rowHas k t w) (iand ,(from 0 'anl 'anl 'anl 'anr) ,(from 0 'anr 'anr)))
				`(Lmpd (Lsyl (!! ble_typeAt k z s xSetS) (iand ,(from 1 'anl) (iand ,(from 1 'anr) (mpbid (Lsyl ble_elClass (Lsyl ble_afterOne ,(from 1 'anr 'anl))) ,(from 0 'anr)))))
					(La1i (!! eximi z anl)))))))
		(theorem F ble_fewNat ((S E class)) (str few " -> pNat E") '(Lsyl anl anl))
		(theorem F ble_fewLia ((J E class)) #"(pNat E /\ ~ paLT (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))))) E) /\ (pNat J /\ paLT J E) -> pNat (ms J) /\ ~ paLT (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) (ms J)" (proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F ble_nameSame ((X Y class)) "X = Y -> (blv_isName X <-> blv_isName Y)" (proof (by congr)))

		# --The widths: of the names that have a type, and 0 for the others
		(define (has-width n t w) (str "(pr " n " " t #" e. S /\ (" t " = yb_bv " w #" \/ (E. s " t #" = yb_code s /\ " w " = mz)))"))
		(define (row-of n w) (str "((pNat " n #" /\ pNat " w #") /\ (E. t " (has-width n "t" w) #" \/ ((" n #" = mz \/ paLT E " n #") /\ " w " = mz)))"))
		(def F local ble_widths ((S E class) (dummy n w t s set)) class (str "relationClass n w " (row-of "n" "w")))
		(theorem F ble_widthsRowC ((S E A B class) (n w set) (bound t s set)) (str #"n = A /\ w = B -> (" (row-of "n" "w") " <-> " (row-of "A" "B") ")") (proof (by congr)))
		(theorem F ble_widthsAt ((S E class) (n w set) (bound t s set)) (str "iterEdge n w (ble_widths S E) <-> " (row-of "n" "w"))
			(named `(!! relationAt i1 y1 @ exp @ Lsyl (!! ble_widthsRowC t s) (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F ble_widthsIs ((S E class) (l n w set) (bound t s set)) (str "l = ble_widths S E -> (pr n w e. l <-> " (row-of "n" "w") ")")
			'(bitrd ble_memC (La1i (ax_mp (!! ble_widthsAt t s) (ax_mp xEdge bitr3)))))
		(theorem F ble_widthsIn ((S E A B class) (l set) (bound t s set) (hA "xSet A") (hB "xSet B")) (str #"l = ble_widths S E /\ " (row-of "A" "B") " -> pr A B e. l")
			(named `(!! opsUse n (La1i hA) (!! opsUse w (La1i hB) (mpbid (Lsyl ble_elC (iand ,(at 2 1) anr))
				(mpbird (Lsyl (!! ble_widthsIs t s) ,(from 2 'anl)) (mpbird (Lsyl (!! ble_widthsRowC t s) (iand ,(at 2 1) anr)) ,(from 2 'anr))))))))
		(theorem F ble_hasWidthC ((S N W T class) (t set) (bound s set)) (str "t = T -> (" (has-width "N" "t" "W") " <-> " (has-width "N" "T" "W") ")") (proof (by congr)))
		(theorem F ble_widthsHas ((S E N W T class) (l set) (bound s set) (hN "xSet N") (hW "xSet W") (hT "xSet T"))
			(str #"l = ble_widths S E /\ ((pNat N /\ pNat W) /\ " (has-width "N" "T" "W") ") -> pr N W e. l")
			(named `(Lsyl (!! ble_widthsIn t s hN hW) (iand anl (iand (Lsyl anl anr) (orld (!! xPut t hT (mpbird (Lsyl (!! ble_hasWidthC s) anr) ,(from 1 'anr 'anr)))))))))
		(theorem F ble_widthsSet ((S E class) (bound l set)) "T. -> E. l l = ble_widths S E"
			(named '(Lsyl (!! ble_natsSet l) (La1i (!! ax_gen t1 (Lsyl (!! eximi i1 (!! eximi e1 (iand (Lsyl anl anr) anl))) (bi1i (!! relationBit i1 e1))))))))

		# --They agree with the types; the context is (it /\ a member of S), then the word 1 k and 2 its width z
		(define at-widths (str given #" /\ l = ble_widths S E"))
		(theorem F ble_typedName ((O S E class) (p q l set) (bound x t k set)) (str "(" at-widths #") /\ pr x t e. S -> E. k ((pNat k /\ paLT k E) /\ x = ms k)")
			(named `(Lsyl (!! ble_rowInv x t k) (iand (iand ,(from 0 'anl 'anl 'anl 'anl 'anr) (Lsyl ble_fewNat ,(from 0 'anl 'anl 'anl 'anl))) anr))))
		(theorem F ble_typedAs ((O S E T class) (p q l set) (bound x k set) (hT "xSet T")) (str "(" at-widths #") /\ pr x T e. S -> E. k ((pNat k /\ paLT k E) /\ x = ms k)")
			(named `(!! opsUse t (La1i hT) (Lsyl (!! ble_typedName x t k) (iand ,(from 1 'anl) (mpbird (Lsyl ble_elC (iand ,same anr)) ,(from 1 'anr)))))))
		(theorem F ble_widthsName ((O S E class) (p q n l set) (bound x set)) (str "(" at-widths #") /\ pr x (yb_bv n) e. S -> pr x n e. l /\ blv_width n")
			(let ((bv `(xSetP ,(num 0) xSetS)))
				(named (with 'k `(Lsyl (!! ble_typedAs x k ,bv) Lid)
					(with 'z `(Lsyl (!! ble_typeAt k z s ,bv) (iand ,(from 1 'anl 'anl) (iand ,(from 0 'anr 'anl) (mpbid (Lsyl ble_elClass ,(from 0 'anr 'anr)) ,(from 1 'anr)))))
						`(Lmpd ,(from 0 'anr 'anr 'anr 'anr) (eord
							(exp ,(let ((wide `(mpbird (Lsyl ble_widthC (Lsyl ble_bvNot ,(from 0 'anr 'anl))) ,(from 0 'anr 'anr))))
								`(iand (Lsyl (!! ble_widthsHas s xSetS xSetS ,bv) (iand ,(from 3 'anl 'anr)
										(iand (iand (mpbird (Lsyl blq_natC ,(from 2 'anr 'anr)) (Lsyl pSuccNat ,(from 2 'anr 'anl 'anl))) (Lsyl ble_widthNat ,wide)) (iand ,(from 3 'anr) (orld ,same)))))
									,wide)))
							(exp (Lsyl (!! eex s ble_codeNot) ,(from 0 'anr 'anl))))))))))
		(theorem F ble_typedAgrees ((O S E class) (p q l set)) (str at-widths " -> ble_agrees S l")
			(named `(iand (!! iald x (!! iald n (exp (!! ble_widthsName x))))
				(!! iald x (!! iald t (exp ,(with 'k '(!! ble_typedName x t k)
					`(mpbird (Lsyl ble_nameSame ,(from 0 'anr 'anr)) (Lsyl ble_fewLia (iand ,(from 1 'anl 'anl 'anl 'anl 'anl) ,(from 0 'anr 'anl)))))))))))

		# --Each word is the kind of a type of the parameters
		(theorem F ble_btyC ((Y class) (y set)) "y = Y -> (sx_isBTy y <-> sx_isBTy Y)" (proof (by congr)))
		(theorem F ble_btyIn ((m set)) "sx_isNat m -> sx_bBv m e. sxt_BTy"
			(named '(sylc (!! sx_abI y1 v1 ble_btyC) (La1i (ax_mp ws_setSet sx_bBv_set)) sx_isBTy_bBv)))
		(theorem F ble_codeSet () "ws_isSet (sx_bCodeOf sx_Nil)" '(ax_mp sx_Nil_set sx_bCodeOf_set))
		(theorem F ble_codeIn () "T. -> sx_bCodeOf sx_Nil e. sxt_BTy"
			'(sylc (!! sx_abI y1 v1 ble_btyC) (La1i ble_codeSet) (La1i (ax_mp sx_isList__BTy_Nil sx_isBTy_bCodeOf))))
		(theorem F ble_kindHas ((y z set) (bound m set)) #"y = sx_bBv m /\ (blt_isWidth z /\ natv m = z) -> blt_kind y z" (named '(orld (Lsyl (!! iex m) (iand anl (orld anr))))))
		(theorem F ble_codeAtC ((y z s set) (S class)) #"s = S -> (y = sx_bCodeOf s /\ z = mz <-> y = sx_bCodeOf S /\ z = mz)" (proof (by congr)))
		(theorem F ble_kindCode ((y z set)) #"y = sx_bCodeOf sx_Nil /\ z = mz -> blt_kind y z"
			(named '(orrd (!! xPut s1 sx_Nil_set (mpbird (Lsyl ble_codeAtC anr) anl)))))
		# the word 0 is an address in the code, whatever blocks it may lead to
		(theorem F ble_btyOf ((z set) (bound y set)) #"pNat z /\ ~ paLT u40 z -> E. y (y e. sxt_BTy /\ (blt_kind y z /\ blt_widthOf z z))"
			(named `(casesd
				(exp (!! xPut y ble_codeSet (iand (Lsyl sx_elOf (sylc sx_elEq anr (La1i (ax_mp tru ble_codeIn))))
					(iand (Lsyl ble_kindCode (iand anr ,(from 1 'anr))) (orld (iand ,(from 2 'anr) ,same))))))
				(exp ,(with 'm `(Lsyl ble_natvOf ,(from 0 'anl 'anl))
					`(!! xPut y (ax_mp ws_setSet sx_bBv_set) (iand (Lsyl sx_elOf (sylc sx_elEq anr (Lsyl ble_btyIn ,(from 1 'anr 'anl))))
						(iand (Lsyl (!! ble_kindHas m) (iand anr (iand (iand (iand ,(from 2 'anl 'anl) ,(from 2 'anr)) ,(from 2 'anl 'anr)) ,(from 1 'anr 'anr))))
							(orld (iand ,(from 2 'anl 'anr) ,same))))))))))
		(define (shown-row j y x w) (str "((pr " j " " x #" e. X /\ (blt_kind " y " " x #" /\ blt_widthOf " x " " w #")) /\ pr (ms " j ") " w " e. L)"))
		(def F local ble_shown ((X L class) (dummy j y z set)) class (str "relationClass j y (E. z " (shown-row "j" "y" "z" "z") ")"))
		(theorem F ble_shownC ((X L class) (j y a b set) (bound z set)) (str #"j = a /\ y = b -> (E. z " (shown-row "j" "y" "z" "z") " <-> E. z " (shown-row "a" "b" "z" "z") ")") (proof (by congr)))
		(theorem F ble_shownAt ((X L class) (j y set) (bound z set)) (str "iterEdge j y (ble_shown X L) <-> E. z " (shown-row "j" "y" "z" "z"))
			(named `(!! relationAt i1 y1 @ exp @ Lsyl (!! ble_shownC z) (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F ble_shownIs ((X L class) (j y set) (bound z set)) (str "pr j y e. ble_shown X L <-> E. z " (shown-row "j" "y" "z" "z"))
			'(ax_mp (!! ble_shownAt z) (ax_mp xEdge bitr3)))
		(theorem F ble_shownAs ((X L J class) (j y x w z set)) (str #"j = J /\ (x = z /\ w = z) -> (" (shown-row "J" "y" "x" "w") " <-> " (shown-row "j" "y" "z" "z") ")") (proof (by congr)))
		(theorem F ble_shownOut ((X L J class) (y set) (bound x w set) (hJ "xSet J")) (str "pr J y e. ble_shown X L -> E. x E. w " (shown-row "J" "y" "x" "w"))
			(named `(!! opsUse j (La1i hJ) ,(with 'z '(Lsyl (bi1i (!! ble_shownIs z)) (mpbird (Lsyl ble_elClass anr) anl))
				`(!! xPut x xSetS (!! xPut w xSetS (mpbird (Lsyl ble_shownAs (iand ,(from 3 'anr) (iand ,(from 1 'anr) anr))) ,(from 2 'anr))))))))
		(define listed #"x = ble_list O p E")
		(theorem F ble_typedEach ((O S E class) (p q x l set) (bound k m set))
			(str "((" at-widths #") /\ " listed #") /\ (pNat k /\ paLT k E) -> E. m (m e. sxt_BTy /\ pr k m e. ble_shown x l)")
			(named (with 't `(Lsyl (!! ble_rowHas k t w) (iand ,(from 0 'anl 'anl 'anl 'anl 'anl 'anr) ,(from 0 'anr 'anr)))
				(let ((typed (λ (d) `(mpbid (Lsyl ble_elClass (Lsyl ble_afterOne ,(from (+ d 1) 'anr 'anl))) ,(from d 'anr)))))
					(with 'z `(Lsyl (!! ble_typeAt k z s xSetS) (iand ,(from 1 'anl 'anl 'anl) (iand ,(from 1 'anr) ,(typed 0))))
						`(Lmpd (Lsyl (!! ble_btyOf m) (iand ,(from 0 'anr 'anr 'anl) ,(from 0 'anr 'anr 'anr 'anl)))
							(!! eximd m (exp (iand ,(from 0 'anr 'anl) (Lsyl (bi2i (!! ble_shownIs z)) (Lsyl (!! iex z)
								(iand (iand (mpbird (Lsyl ble_listIs ,(from 3 'anl 'anr)) (iand ,(from 3 'anr) ,(from 1 'anr 'anl))) ,(from 0 'anr 'anr))
									(Lsyl (!! ble_widthsHas s obl_msSet xSetS xSetS) (iand ,(from 3 'anl 'anl 'anr)
										(iand (iand (Lsyl pSuccNat ,(from 3 'anr 'anl)) ,(from 1 'anr 'anr 'anl))
											(iand ,(typed 2) (Lsyl (eori (Lsyl orl anl) orr) ,(from 1 'anr 'anr 'anr 'anr))))))))))))))))))
		(theorem F ble_widthsRest ((S E class) (l n set)) #"l = ble_widths S E -> pr mz mz e. l /\ (pNat n /\ paLT E n -> pr n mz e. l)"
			(named `(iand (Lsyl (!! ble_widthsIn t s ,(num 0) ,(num 0)) (iand Lid (La1i (iani (iani pZeroNat pZeroNat) (ax_mp (iani (ax_mp mEqId orl) mEqId) orr)))))
				(exp (Lsyl (!! ble_widthsIn t s xSetS ,(num 0)) (iand anl (iand (iand (Lsyl anl anr) (La1i pZeroNat)) (orrd (iand (orrd (Lsyl anr anr)) ,same)))))))))
		# a name has 1 type, and so 1 width
		(theorem F ble_pairAtC ((S X class) (t u set)) "t = u -> (pr X t e. S <-> pr X u e. S)" (proof (by congr)))
		(theorem F ble_oneType ((S X class) (a t set) (bound w set)) #"A. w (pr X w e. S <-> w = t) /\ pr X a e. S -> a = t"
			`(!! opsUse w (La1i xSetS) ,(tr (sym 'anr) `(mpbid (Lsyl (!! eal w) ,(from 1 'anl)) (mpbird (Lsyl ble_pairAtC anr) ,(from 1 'anr))))))
		(theorem F ble_rowOne ((S E class) (n a b set) (bound x t k w set)) #"(blv_row S u1 E /\ pNat E) /\ (pr n a e. S /\ pr n b e. S) -> a = b"
			(let ((member (λ (st) `(mpbid (Lsyl ble_elClass ,(tr (from 1 'anr 'anr) (sym `(Lsyl ble_afterOne ,(from 1 'anr 'anl 'anl))))) ,(from 2 'anr st)))))
				(named (with 'k `(Lsyl (!! ble_rowInv x t k) (iand ,(from 0 'anl) ,(from 0 'anr 'anl)))
					(with 't `(Lmpd ,(from 0 'anr 'anl 'anr) (Lsyl (!! eal k) ,(from 1 'anl 'anl 'anr)))
						(tr `(Lsyl (!! ble_oneType w) (iand anr ,(member 'anl))) (sym `(Lsyl (!! ble_oneType w) (iand anr ,(member 'anr))))))))))
		(theorem F ble_nameLow ((E K X class)) #"(pNat E /\ (pNat K /\ paLT K E)) /\ X = ms K -> ~ X = mz" (proof (by lia)))
		(theorem F ble_nameHigh ((E K X class)) #"(pNat E /\ (pNat K /\ paLT K E)) /\ X = ms K -> ~ paLT E X" (proof (by lia)))
		(theorem F ble_rowOut ((S E class) (P wff) (n a set) (bound x t k set)) #"((blv_row S u1 E /\ pNat E) /\ pr n a e. S) /\ (n = mz \/ paLT E n) -> P"
			(let ((not (λ (lemma) `(sylc absurd (Lsyl ,lemma (iand (iand ,(from 2 'anl 'anl 'anr) ,(from 1 'anr 'anl)) ,(from 1 'anr 'anr))) anr))))
				(named (with 'k '(Lsyl (!! ble_rowInv x t k) anl) `(Lmpd ,(from 1 'anr) (eord (exp ,(not 'ble_nameLow)) (exp ,(not 'ble_nameHigh))))))))
		(define (kind-of a w) (str "(" a " = yb_bv " w #" \/ (E. s " a #" = yb_code s /\ " w " = mz))"))
		(theorem F ble_kindOne ((a b z w set) (bound s set)) (str #"a = b /\ (" (kind-of "a" "z") #" /\ " (kind-of "b" "w") ") -> z = w")
			`(Lmpd ,(from 0 'anr 'anl) (eord
				(exp (Lmpd ,(from 1 'anr 'anr) (eord
					(exp (Lsyl ble_bvNot ,(tr (sym (from 1 'anr)) (tr (from 2 'anl) 'anr))))
					(exp ,(with 's (from 0 'anr 'anl) `(Lsyl ble_codeNot ,(tr (sym (from 2 'anr)) (tr (from 3 'anl) 'anr))))))))
				(exp (Lmpd ,(from 1 'anr 'anr) (eord
					(exp ,(with 's (from 1 'anr 'anl) `(Lsyl ble_codeNot ,(tr (sym (from 1 'anr)) (tr (sym (from 3 'anl)) 'anr)))))
					(exp ,(tr (from 1 'anr 'anr) (sym (from 0 'anr 'anr))))))))))
		(theorem F ble_widthOne ((S E class) (n z w set) (bound t s set)) (str #"(blv_row S u1 E /\ pNat E) /\ (" (row-of "n" "z") #" /\ " (row-of "n" "w") ") -> z = w")
			(named `(Lmpd ,(from 0 'anr 'anl 'anr) (eord
				(exp ,(with 't 'anr `(Lmpd ,(from 2 'anr 'anr 'anr) (eord
					(exp ,(with 'u1 'anr `(Lsyl (!! ble_kindOne s) (iand (Lsyl (!! ble_rowOne x2 t2 k2 w2) (iand ,(from 4 'anl) (iand ,(from 2 'anr 'anl) ,(from 0 'anr 'anl)))) (iand ,(from 2 'anr 'anr) ,(from 0 'anr 'anr))))))
					(exp (Lsyl (!! ble_rowOut x3 t3 k3) (iand (iand ,(from 3 'anl) ,(from 1 'anr 'anl)) ,(from 0 'anr 'anl))))))))
				(exp (Lmpd ,(from 1 'anr 'anr 'anr) (eord
					(exp ,(with 'u2 'anr `(Lsyl (!! ble_rowOut x4 t4 k4) (iand (iand ,(from 3 'anl) ,(from 0 'anr 'anl)) ,(from 2 'anr 'anl)))))
					(exp ,(tr (from 1 'anr 'anr) (sym (from 0 'anr 'anr)))))))))))
		(theorem F ble_widthsSingle ((S E class) (l set)) #"l = ble_widths S E /\ (blv_row S u1 E /\ pNat E) -> blr_single l"
			(let ((row (λ (st) `(mpbid (Lsyl (!! ble_widthsIs t s) ,(from 1 'anl)) ,(from 0 'anr st)))))
				(named `(!! iald x (!! iald z (!! iald w (exp (Lsyl (!! ble_widthOne t5 s5) (iand ,(from 1 'anr) (iand ,(row 'anl) ,(row 'anr)))))))))))
		(theorem F ble_typedParams ((O S E class) (p q x l set) (bound k set)) (str "(" at-widths #") /\ " listed " -> E. k blt_params k E x l")
			(named `(Lmpd (Lsyl (!! ble_listOf j1 m k b t c) (iand (iand (La1i sxt_BTySized) (Lsyl ble_fewNat ,(from 0 'anl 'anl 'anl 'anl))) (!! ialda j1 (!! ble_typedEach j1 m))))
				(!! eximd k (exp (iand (iand ,(from 0 'anr 'anl) (Lsyl (!! alimi b (!! alimi t (!! alimi c (exp (Lsyl (!! ble_shownOut x1 w1 sxd_natvSet) (Lmpd anr anl)))))) ,(from 0 'anr 'anr)))
					(iand (Lsyl anl (Lsyl ble_widthsRest ,(from 0 'anl 'anl 'anr))) (iand (!! iald n (Lsyl anr (Lsyl ble_widthsRest ,(from 0 'anl 'anl 'anr))))
						(Lsyl ble_widthsSingle (iand ,(from 0 'anl 'anl 'anr) (iand ,(from 0 'anl 'anl 'anl 'anl 'anl 'anr) (Lsyl ble_fewNat ,(from 0 'anl 'anl 'anl 'anl 'anl)))))))))))))
		(define (params k l) (str "(blt_params " k " E x " l #" /\ ble_agrees S " l ")"))
		(theorem F ble_paramsC ((S E class) (x k l a b set)) (str #"k = a /\ l = b -> (" (params "k" "l") " <-> " (params "a" "b") ")") (proof (by congr)))
		(theorem F ble_paramsIs ((S E class) (x a b set) (bound k l set)) (str (params "a" "b") " -> E. k E. l " (params "k" "l"))
			`(!! xPut k xSetS (!! xPut l xSetS (mpbird (Lsyl ble_paramsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F pub ble_typed ((O S E class) (p q x set) (bound k l set)) (str given #" /\ " listed #" -> E. k E. l (blt_params k E x l /\ ble_agrees S l)")
			(named (with 'l1 '(La1i (ax_mp tru (!! ble_widthsSet l1)))
				(with 'k1 `(Lsyl (!! ble_typedParams k1) (iand (iand ,(from 0 'anl 'anl) anr) ,(from 0 'anl 'anr)))
					`(Lsyl (!! ble_paramsIs k l) (iand anr (Lsyl ble_typedAgrees (iand ,(from 1 'anl 'anl) ,(from 1 'anr)))))))))
	))
