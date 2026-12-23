# The queue that `sk_compile` starts with: an item for each function, at its position
(define-library (frontend sx baseline proof queue-start)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (logic word lia) lia-add)
		(frontend sx text terms)
		(only (frontend sx baseline proof queue-loop) by facts set-of clash-nodes)
		(prefix (only (frontend sx baseline proof queue-run) F) frontend/sx/baseline/proof/queue-run:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/queue-start"))
		(import-unit F frontend/sx/baseline/proof/queue-run:F)
		(define any '(La1i xSetS))
		(define (arg1 p) `(Lsyl ws_fstEq (Lsyl ws_sndEq ,p)))

		(theorem F skqIf ((C wff) (V Q class)) #"ws_if C V sx_None = sx_Some Q -> C /\ V = sx_Some Q"
			`(Lmpd (La1i em) (eord (exp (iand anr ,(tr2 '(Lsyl ws_ifT anr) 'anl))) (exp ,(clash-nodes 'Some 'None (tr2 'anl '(Lsyl ws_ifF anr)))))))
		(theorem F skqSomeNone ((A class)) #"~sx_Some A = sx_None"
			`(mt ,(tr2 '(La1i sx_headNode) '(mEqTrd (Lsyl sx_headEq Lid) (La1i sx_headNode))) ,(sx-sym-ne 'Some 'None)))
		(define (option-cases x) (str x " = sx_None \\/ E. a (a e. T /\\ " x " = sx_Some a)"))
		(theorem F skqOptionsC ((bound a set) (T X Y class)) (str "X = Y -> ((" (option-cases "X") ") <-> (" (option-cases "Y") "))") (proof (by congr)))
		(theorem F skqOptions ((bound a c set) (T X class)) (str "sx_isOption T X -> (" (option-cases "X") ")")
			(let* ((k '(!! skqOptionsC a)) (in (λ (set p) `(sylc (!! sx_abI q v ,k) ,set ,p))))
				`(Lsyl (!! sx_abE q v ,k) (!! sx_isOptionInd c (ax_mp tru ,(in '(La1i sx_None_set) `(orld ,refl)))
					,(in '(La1i (ax_mp xSetS sx_Some_set))
						`(orrd (Lsyl (!! skqWith a (aneqd skqOfC (Teqeqd ,refl (Lsyl sx_Some_eq Lid)))) (iand ,any (iand (Lsyl sx_elOf Lid) ,refl)))))))))
		(theorem F skqSomeArg ((X A class)) #"X = sx_Some A -> sx_arg1 X = A" (tr (arg1 'Lid) '(La1i sx_arg1Node)))
		(theorem F skqSomeIs ((X A class)) #"X = sx_Some A -> X = sx_Some (sx_arg1 X)" (to 'Lid '(Lsyl sx_Some_eq skqSomeArg)))

		# -- An item for each function

		(define (env f) (str "sk_params (sx_arg1 " f ") (sx_vAnon sx_vNone)"))
		(define (item f g) (str "sx_dEval (sx_arg2 " f ") (" g ") (sx_kRet (sx_B1 sx_Z))"))
		(define rest "sx_arg1 (sk_funs L)")
		# G is the environment of the function X before those of L
		(def F local skqFun ((X L G class)) wff
			(str "((" (item "X" "G") ") e. sxt_SDo /\\ sx_isList sxt_SDo (" rest ")) /\\ (" (env "X") " = sx_Some G /\\ sk_funs (sx_Cons X L) = sx_Some (sx_Cons (" (item "X" "G") ") (" rest ")))"))
		(theorem F skqFunC ((X L G H class)) #"G = H -> (skqFun X L G <-> skqFun X L H)" (proof (by congr)))
		(theorem F skqFirstFun ((X L class))
			(str "(X e. sxt_SFun /\\ sx_isList sxt_SFun L) /\\ ~sk_funs (sx_Cons X L) = sx_None -> ~sk_funs L = sx_None /\\ skqFun X L (sx_arg1 (" (env "X") "))")
			(let* ((x (λ (d) (downs d '(Lsyl anl anl)))) (l (λ (d) (downs d '(Lsyl anr anl)))) (parts (λ (d) `(Lsyl sx_isSFunInv (Lsyl sx_isSFun_elE ,(x d)))))
					(sets (λ (d) (list `(Lsyl (ax_mp sxt_SFunSized sx_isListSized) (sylc sx_isList_Cons ,(x d) ,(l d))) `(Lsyl sxx_elSet ,(x d)) (set-of (l d)))))
					(no (λ (d p) `(sylc absurd ,(downs d 'anr) ,p)))
					(l-is '(Lsyl anr (Lsyl anr anl))) (l-ty '(Lsyl sx_isList_elE (Lsyl anl (Lsyl anr anl)))) (g-ty '(Lsyl anl anr)) (g-is '(Lsyl anr anr)))
				(open `(Lsyl (!! skqOptions a c) (Lsyl sk_funsTy ,(l 0)))
					(list '() (no 1 `(Lsyl skqFunsCN ,(apply facts (append (sets 1) (list 'anr))))))
					(list '(a) (open `(Lsyl (!! skqOptions b c) (sylc sk_paramsTy ,(fst (snd (parts 1))) (La1i (ax_mp sx_isSEnv_vNone sx_isSEnv_vAnon))))
						(list '() (no 2 `(Lsyl skqFunsCP ,(apply facts (append (sets 2) (list l-is 'anr))))))
						(list '(b) `(iand (mtbird (Lsyl Teqeq1 ,l-is) (La1i skqSomeNone))
							(mpbird (Lsyl skqFunC (Lsyl skqSomeArg ,g-is)) (iand
								(iand (Lsyl sx_isSDo_el ,(by 'sx_isSDo_dEval (snd (snd (parts 2))) `(Lsyl sx_isSEnv_elE ,g-ty)
										'(La1i (ax_mp (ax_mp sx_isNat_Z sx_isNat_B1) sx_isSKont_kRet))))
									(mpbird (Lsyl skqListC (Lsyl skqSomeArg ,l-is)) ,l-ty))
								(iand ,g-is ,(tr `(Lsyl skqFunsC ,(apply facts (append (sets 2) (list l-is g-is))))
									`(Lsyl sx_Some_eq (sylc sx_Cons_eq ,refl (opsSym (Lsyl skqSomeArg ,l-is)))))))))))))))

		# the function F at Y of X has its item there
		(define (p-item x)
			(str "A. y (~sk_funs " x " = sx_None /\\ pr y f e. sxd_elems " x " -> " (env "f") " = sx_Some (sx_arg1 (" (env "f") ")) /\\ pr y ("
				(item "f" (str "sx_arg1 (" (env "f") ")")) ") e. sxd_elems (sx_arg1 (sk_funs " x ")))"))
		(theorem F skqItemsC ((bound y set) (f set) (X Y class)) (str "X = Y -> ((" (p-item "X") ") <-> (" (p-item "Y") "))") (proof (by congr)))
		(theorem F skqItemsZ ((bound y set) (f set)) (p-item "sx_Nil") '(!! ax_gen y (Lsyl xNone (iand (La1i sxd_elemsNil) anr))))
		(define y-cong '(imeqd (aneq2d skqPosC) (aneq2d skqPosC)))
		(theorem F skqEnvC ((A B class)) (str "A = B -> (" (env "A") ") = (" (env "B") ")") (proof (by congr)))
		(theorem F skqItemSet ((f set)) (str "xSet (" (item "f" (str "sx_arg1 (" (env "f") ")")) ")")
			(let* ((arg (λ (k p) (let loop ((k k) (p p)) (if (= k 0) `(ax_mp ,p sxx_fstSet) (loop (- k 1) `(ax_mp ,p sxx_sndSet))))))
					(call (λ (thm . ps) (fold (λ (t p) `(ax_mp ,p ,t)) thm ps))))
				(call 'sx_dEval_set (arg 2 'xSetS) (arg 1 (call 'sk_paramsSet (arg 1 'xSetS) (call 'sx_vAnon_set 'sx_vNone_set)))
					(call 'sx_kRet_set (call 'sx_B1_set 'sx_Z_set)))))
		(theorem F skqItemsS ((bound y u set) (f set) (X L class)) (str "((X e. sxt_SFun /\\ sx_isList sxt_SFun L) /\\ (" (p-item "L") ")) -> (" (p-item "(sx_Cons X L)") ")")
			`(Lsyl (!! skqRename u y ,y-cong) (!! iald u (exp
				,(note '(Lsyl skqFirstFun (iand (Lsyl anl anl) (Lsyl anl anr)))
					(let* ((fun (λ (d) (downs d '(Lsyl Lid (Lsyl anr anr))))) (env-is (λ (d) (fst (snd (fun d)))))
							(there (λ (d p) `(mpbird (Lsyl skqIn ,(tr `(Lsyl sxb_spEq (Lsyl skqSomeArg ,(snd (snd (fun d))))) `(Lsyl skqElemsCons ,(fst (fun d))))) ,p)))
							(xl (λ (d) (downs d '(Lsyl anl anl)))))
						(open `(Lsyl (bi1i (!! sxd_consAt j)) (mpbid (Lsyl skqIn (Lsyl skqElemsCons ,(xl 1))) ,(downs 1 '(Lsyl anr anr))))
							(list '() (let ((of-x `(Lsyl skqEnvC (Lsyl anr anr))))
								`(iand ,(tr of-x (to `(Lsyl skqSomeIs ,(env-is 1)) `(Lsyl sx_Some_eq ,(arg1 of-x))))
									,(there 1 `(sylc xElL (sylc xPairEq (opsSym (Lsyl anl anr)) ,(by 'sx_dEval_eq '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (opsSym (Lsyl anr anr)))))
												(sym (arg1 of-x)) refl))
										(Lsyl skqFirst (Lsyl sxx_elSet ,(fst (fst (fun 1))))))))))
							(list '(j) (note `(Lmpd (iand ,(downs 1 '(Lsyl anl anr)) (Lsyl anr anr)) (sylc (!! skqSpec y ,y-cong) ,any ,(downs 3 'anr)))
								`(iand (Lsyl anl anr) ,(there 2 `(sylc xElL (sylc xPairEq (opsSym (Lsyl anl (Lsyl anr anl))) ,refl)
									(Lsyl skqNext (iand (iand (Lsyl anl (Lsyl skqPlace (iand (Lsyl anr ,(xl 3)) (Lsyl anr (Lsyl anr anl))))) (La1i skqItemSet)) (Lsyl anr anr)))))))))))))))
		(theorem F skqItems ((bound y u set) (f set) (X class)) (str "sx_isList sxt_SFun X -> (" (p-item "X") ")")
			(let* ((c '(!! skqItemsC y)) (in (λ (set p) `(sylc (!! sx_abI q v ,c) ,set ,p))))
				`(Lsyl (!! sx_abE q v ,c) (!! sx_isListInd x l (ax_mp tru ,(in '(La1i sx_Nil_set) '(La1i (!! skqItemsZ y))))
					(exp (exp ,(in '(La1i (ax_mp xSetS (ax_mp xSetS sx_Cons_set)))
						`(Lsyl (!! skqItemsS y u) (iand (iand (Lsyl sx_elOf (Lsyl anl anl)) (Lsyl anr anl)) (Lsyl (!! sx_abE q v ,c) (Lsyl sx_elOf anr)))))))))))
		(define (p-many x) (str "~sk_funs " x " = sx_None -> natv (list_len (sx_arg1 (sk_funs " x "))) = natv (list_len " x ")"))
		(theorem F skqManyC ((X Y class)) (str "X = Y -> ((" (p-many "X") ") <-> (" (p-many "Y") "))") (proof (by congr)))
		(define (len p) `(Lsyl natvEq (Lsyl list_lenEq ,p)))
		(define sized-nil '(La1i (ax_mp sx_isList_Nil (ax_mp sxt_SFunSized sx_isListSized))))
		(theorem F skqMany ((bound x l set) (X class)) (str "sx_isList sxt_SFun X -> (" (p-many "X") ")")
			(let* ((c 'skqManyC) (in (λ (set p) `(sylc (!! sx_abI q v ,c) ,set ,p))) (fun '(Lsyl Lid (Lsyl anr (Lsyl skqFirstFun (iand (Lsyl anl anl) anr))))))
				`(Lsyl (!! sx_abE q v ,c) (!! sx_isListInd x l (ax_mp tru ,(in '(La1i sx_Nil_set) `(La1i ,(len `(Lsyl skqSomeArg (Lsyl skqFunsN ,sized-nil))))))
					(exp (exp ,(in '(La1i (ax_mp xSetS (ax_mp xSetS sx_Cons_set)))
						`(Lsyl (exp ,(tr (len `(Lsyl skqSomeArg ,(snd (snd fun)))) (tr `(Lsyl (skqLenCons sxt_SDoSized) ,(fst fun))
								(to `(Lsyl Tsuceq (Lmpd (Lsyl anl (Lsyl skqFirstFun (iand (Lsyl anl anl) anr))) (Lsyl anr anl))) '(Lsyl (skqLenCons sxt_SFunSized) (Lsyl anl anl))))))
							(iand (iand (Lsyl sx_elOf (Lsyl anl anl)) (Lsyl anr anl)) (Lsyl (!! sx_abE q v ,c) (Lsyl sx_elOf anr)))))))))))

		# -- Values by their heads

		(define (head-is p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		(define (not-head s t p q) `(sylc absurd (La1i ,(sx-sym-ne s t)) ,(tr2 p q)))
		(theorem F skqNatC ((X Y class)) #"X = Y -> (sx_isNat X <-> sx_isNat Y)" (proof (by congr)))

		(theorem F skqSome ((T X class)) #"sx_isOption T X /\ sx_head X = sym_Some -> X = sx_Some (sx_arg1 X) /\ sx_arg1 X e. T"
			(open '(Lsyl (!! skqOptions a c) anl)
				(list '() (not-head 'Some 'None '(Lsyl anr anl) (head-is 'anr)))
				(list '(a) '(iand (Lsyl skqSomeIs (Lsyl anr anr)) (mpbird (Lsyl skqOfC (Lsyl skqSomeArg (Lsyl anr anr))) (Lsyl anl anr))))))
		(theorem F skqConsArgs ((X A L class)) #"X = sx_Cons A L -> sx_arg1 X = A /\ sx_arg2 X = L"
			`(iand ,(tr (arg1 'Lid) '(La1i sx_arg1Node)) ,(tr '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq Lid))) '(La1i sx_arg2Node))))
		(theorem F skqCons ((T X class)) #"sx_isList T X /\ sx_head X = sym_Cons -> X = sx_Cons (sx_arg1 X) (sx_arg2 X) /\ (sx_arg1 X e. T /\ sx_isList T (sx_arg2 X))"
			(open '(Lsyl (!! skqLists a l c d) anl)
				(list '() (not-head 'Cons 'Nil '(Lsyl anr anl) (head-is 'anr)))
				(list '(a l) (note '(Lsyl skqConsArgs (Lsyl anr anr))
					`(iand ,(to '(Lsyl anr (Lsyl anr anl)) '(sylc sx_Cons_eq (Lsyl anl anr) (Lsyl anr anr)))
						(iand (mpbird (Lsyl skqOfC (Lsyl anl anr)) (Lsyl anl (Lsyl anl (Lsyl anr anl)))) (mpbird (Lsyl skqListC (Lsyl anr anr)) (Lsyl anr (Lsyl anl (Lsyl anr anl))))))))))
		(theorem F skqDigitC ((X Y class)) #"X = Y -> ((sx_head X = sym_B1 -> X = sx_B1 (sx_arg1 X)) <-> (sx_head Y = sym_B1 -> Y = sx_B1 (sx_arg1 Y)))" (proof (by congr)))
		(theorem F skqDigit ((X class)) #"sx_isNat X -> (sx_head X = sym_B1 -> X = sx_B1 (sx_arg1 X))"
			(let ((in (λ (set p) `(sylc (!! sx_abI q v skqDigitC) (La1i ,set) (La1i ,p)))) (other (λ (s) (not-head 'B1 s 'Lid '(La1i sx_headNode)))))
				`(Lsyl (!! sx_abE q v skqDigitC) (!! sx_isNatInd x (ax_mp tru ,(in 'sx_Z_set (other 'Z)))
					(exp (exp ,(in '(ax_mp xSetS sx_B0_set) (other 'B0))))
					(exp ,(in '(ax_mp xSetS sx_B1_set) '(La1i (ax_mp (ax_mp sx_arg1Node Teqcom) sx_B1_eq))))))))
		(theorem F skqOne ((X class)) #"sx_isNat X /\ (sx_head X = sym_B1 /\ sx_head (sx_arg1 X) = sym_Z) -> X = sx_B1 sx_Z"
			(let ((other (λ (s p) (not-head s 'Z p (downs 3 '(Lsyl anr anr))))))
				(note '(Lmpd (Lsyl anl anr) (Lsyl skqDigit anl))
					(tr 'anr `(Lsyl sx_B1_eq ,(note '(Lsyl sx_isNat_B1inv (mpbid (Lsyl skqNatC anr) (Lsyl anl anl)))
						`(Lmpd (Lsyl sx_isNatInv anr) (eord (eord (exp anr) (exp ,(other 'B0 '(Lsyl anl anr)))) (exp ,(other 'B1 '(Lsyl anl anr)))))))))))

		(theorem F skqDigitNe ((X class)) #"~sx_B0 X = sx_Z /\ ~sx_B1 X = sx_Z"
			(let ((ne (λ (s) `(La1i (mt ,(tr2 '(La1i sx_headNode) (head-is 'Lid)) ,(sx-sym-ne s 'Z)))))) `(ax_mp tru (iand ,(ne 'B0) ,(ne 'B1)))))

		# -- The blocks of `sk_io` have the numbers below `sk_first`

		(theorem F skqTail ((T A X class)) #"sx_isList T (sx_Cons A X) -> A e. T /\ sx_isList T X"
			`(Lmpd sx_isListInv (eord (exp ,(not-head 'Cons 'Nil '(La1i sx_headNode) (head-is 'anr)))
				(exp (iand (mpbid (La1i (ax_mp sx_arg1Node skqOfC)) (Lsyl anl (Lsyl anr anr))) (mpbid (La1i (ax_mp sx_arg2Node skqListC)) (Lsyl anr (Lsyl anr anr))))))))
		(theorem F skqLonger ((A X N M class) (h #"natv (list_len X) = N") (k #"ms N = M")) #"sx_isList sxt_OBlock (sx_Cons A X) -> natv (list_len (sx_Cons A X)) = M"
			`(mEqTrd (Lsyl (skqLenCons sxt_OBlockSized) skqTail) (La1i (mEqTr (ax_mp h Tsuceq) k))))
		(define (literal n) (cond ((= n 0) "mz") (else (str (if (odd? n) "(Tb1 " "(Tb0 ") (literal (quotient n 2)) ")"))))
		(define (length-of x) (str "natv (list_len " x ") = "))
		# the length N of a constant list, with the proof TY of its type
		(define (count n ty)
			(let loop ((n n) (ty ty))
				(if (= n 0) 'skqLenNil `(ax_mp ,ty (skqLonger ,(loop (- n 1) `(ax_mp ,ty (Lsyl anr skqTail))) ,(suc (- n 1)))))))
		(theorem F skqReadLen () (str (length-of "k_io_read") (literal 9)) (count 9 'k_io_readTy))
		(theorem F skqMainLen () (str (length-of "sk_main") (literal 2)) (count 2 'sk_mainTy))
		(theorem F skqWriteLen () (str (length-of "k_io_write") (literal 3)) (count 3 'k_io_writeTy))
		(theorem F skqRoutinesLen () (str (length-of "sk_routines") (literal 15)) (count 15 'sk_routinesTy))
		(theorem F skqFirstIs () (str "natv sk_first = " (literal 29))
			(let ((b1 (λ (ty p) `(mEqTr (ax_mp ,ty natv_B1) (ax_mp ,p Tb1eq)))) (one '(ax_mp sx_isNat_Z sx_isNat_B1)) (one-more (λ (ty) `(ax_mp ,ty sx_isNat_B1))))
				(let* ((three (one-more one)) (seven (one-more three)) (ne '(ax_mp skqDigitNe anr)))
					(b1 `(ax_mp ,ne (ax_mp ,seven sx_isNat_B0))
						`(mEqTr (ax_mp ,ne (ax_mp ,seven natv_B0)) (ax_mp ,(b1 three (b1 one (b1 'sx_isNat_Z 'natv_Z))) Tb0eq))))))
		(theorem F skqIoLen () #"natv (list_len sk_io) = natv sk_first"
			(let* ((ob 'sxt_OBlockSized) (joined (λ (a b) `(ax_mp ,ob (ax_mp ,b (ax_mp ,a list_appendTy)))))
					(join (λ (ta tb pa pb sum) `(mEqTr (ax_mp ,tb (ax_mp ,ta (skqLenApp ,ob))) (mEqTr (ax_mp ,pb (ax_mp ,pa pAddEq)) ,sum))))
					(t3 (joined 'k_io_writeTy 'sk_routinesTy)) (t2 (joined 'sk_mainTy t3)))
				`(mEqTr ,(join 'k_io_readTy t2 'skqReadLen
						(join 'sk_mainTy t3 'skqMainLen (join 'k_io_writeTy 'sk_routinesTy 'skqWriteLen 'skqRoutinesLen (lia-add 3 15)) (lia-add 2 18)) (lia-add 9 20))
					(ax_mp skqFirstIs Teqcom))))

		# -- What `sk_compile` starts

		(define call "nat_pow2 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))")
		(define queue "sx_arg1 (sk_funs P)")
		(theorem F skqFuel64 () (str "sx_isNat (" call ")")
			(let loop ((k 6) (p '(ax_mp sx_isNat_Z sx_isNat_B1)) (ne '(ax_mp skqDigitNe anr)))
				(if (= k 0) `(ax_mp ,p nat_pow2Ty) (loop (- k 1) `(ax_mp ,ne (ax_mp ,p sx_isNat_B0)) '(ax_mp skqDigitNe anl)))))
		(theorem F skqSumStart ((F X P class)) #"pNat F -> pNat X -> P = ms X -> pAdd F P = pAdd (ms F) (pAdd X mz)" (proof (by lia :cert ((0 1)))))
		(theorem F skqCompile ((P Q class))
			(str "sx_isList sxt_SFun P /\\ sk_compile P = sx_Some Q -> (sk_funs P = sx_Some (sx_Cons (sx_arg1 (" queue ")) (sx_arg2 (" queue "))) /\\ skqAt (" call
				") Q (sk_arities P) (natv sk_first) (sx_arg1 (" queue ")) (nat_add sk_first (list_len P)) (sx_arg2 (" queue
				")) sx_Nil sx_Nil (sx_arg1 (sk_compile__2 P))) /\\ (sx_head (sk_arities P) = sym_Cons /\\ (sx_head (sx_arg1 (sk_arities P)) = sym_B1 /\\ sx_head (sx_arg1 (sx_arg1 (sk_arities P))) = sym_Z))")
			(let* ((ifs '(Lsyl skqIf (Lsyl Lid anr))) (in1 '(Lsyl anr anr)) (nil '(La1i sx_isList_Nil)) (first '(La1i (ax_mp sk_firstTy natvNat))))
				(note ifs (note `(Lsyl skqIf ,in1) (note `(Lsyl skqIf ,in1)
					(note `(Lsyl skqSome (iand (Lsyl sk_funsTy ,(downs 3 'anl)) ,(downs 2 '(Lsyl anl (Lsyl anl anr)))))
						(note `(Lsyl skqCons (iand (Lsyl sx_isList_elE (Lsyl anr anr)) ,(downs 3 '(Lsyl anr (Lsyl anl anr)))))
							(let* ((p-ty (downs 5 'anl)) (d-ty '(Lsyl sx_isSDo_elE (Lsyl anl (Lsyl anr anr)))) (x-ty '(Lsyl anr (Lsyl anr anr)))
									(funs (tr '(Lsyl anl (Lsyl anr anl)) '(Lsyl sx_Some_eq (Lsyl anl anr))))
									(l-ty `(sylc nat_addTy (La1i sk_firstTy) (sylc list_lenTy ,p-ty (La1i sxt_SFunSized)))) (a-ty `(Lsyl sk_aritiesTy ,p-ty))
									(result `(Lsyl skqSome (iand ,(by 'sk_loopTy '(La1i skqFuel64) d-ty l-ty a-ty x-ty nil nil) ,(downs 2 '(Lsyl anl anr))))))
								`(iand (iand ,funs (iand
									(iand (iand ,d-ty (iand ,l-ty ,a-ty)) (iand (La1i skqFuel64) (iand (iand ,x-ty ,nil) ,nil)))
									(iand (iand ,(fst result) ,(downs 2'(Lsyl sx_Some_inj1 (opsSym (Lsyl anr anr)))))
										(iand ,(sym (tr `(sylc pAddEq ,refl (La1i skqLenNil)) '(La1i (ax_mp (ax_mp sk_firstTy natvNat) pAdd0))))
											,(tr `(sylc sxa_addV (La1i sk_firstTy) (sylc list_lenTy ,p-ty (La1i sxt_SFunSized)))
												(to (by 'skqSumStart first `(Lsyl natvNat (sylc list_lenTy ,x-ty (La1i sxt_SDoSized)))
														(tr2 `(Lmpd (mtbird (Lsyl Teqeq1 ,funs) (La1i skqSomeNone)) (Lsyl (!! skqMany x l) ,p-ty))
															(tr (len `(Lsyl skqSomeArg ,funs)) `(Lsyl (skqLenCons sxt_SDoSized) (Lsyl anr anr)))))
													`(sylc pAddEq ,refl (sylc pAddEq ,refl (La1i skqLenNil)))))))))
									,(downs 3 '(Lsyl anl anr)))))))))))))
