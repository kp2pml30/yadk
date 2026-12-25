# The function of each block of a program that the backend takes
(define-library (backend wasm proof blocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth named)
		(only (backend object proof eval) equation)
		(only (backend amd64-baseline proof tac) by-list ih)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(prefix (only (bootstrap sx rec lind) F) bootstrap/sx/rec/lind:)
		(prefix (only (backend wasm proof valid) F) backend/wasm/proof/valid:)
		(prefix (only (backend wasm proof goals) F) backend/wasm/proof/goals:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/blocks"))
		(import-unit F backend/wasm/proof/valid:F)
		(import-unit F backend/wasm/proof/goals:F)
		(import-unit F bootstrap/sx/rec/lind:F)
		(define (tr a b) `(mEqTrd ,a ,b))
		(define (ap f . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,f) ps))
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define one "(sx_B1 sx_Z)")
		(generate F (λ (env mutation)
			(list
				(equation env '(bwd_blocksNil () () (bw_blocks (sx_Nil))))
				(equation env '(bwd_blocksCons (H R) ((sx_isList (sxt_BBlock) (sx_Cons H R))) (bw_blocks (sx_Cons H R))) 'nat_inc 'list_len 'bw_body)
				(equation env '(bwd_fitsAllCons (H R N) ((sx_isList (sxt_BBlock) (sx_Cons H R)) (ws_isSet N)) (bw_fits_all (sx_Cons H R) N)) 'bw_fits 'ab_params)
				(equation env '(bwd_startCons (H R) ((sx_isList (sxt_BBlock) (sx_Cons H R))) (ab_start (sx_Cons H R)))))))

		# -- What is known of the block H, whose function is number I of S

		(def F bwd_blockFn ((H class)) class "sx_wFunc (nat_inc (list_len (sx_arg1 H))) (bw_body (sx_arg2 H))")
		(def F bwd_here ((S N M I H class)) wff
			(string-append #"(sx_isBBlock H /\ w32_hasAt S I (bwd_func (bwd_blockFn H))) /\ (bw_fits (sx_arg2 H) N (ab_params (sx_arg1 H) " one
				#") = sx_True /\ nat_le (nat_inc (list_len (sx_arg1 H))) M = sx_True)"))
		(theorem F bwd_hereEq ((S N M I J H K class)) #"I = J /\ H = K -> (bwd_here S N M I H <-> bwd_here S N M J K)" (proof (by congr)))
		(theorem F bwd_inPair ((A B C D L class)) #"A = C /\ B = D -> (pr A B e. L <-> pr C D e. L)" (proof (by congr)))
		(def F local bwd_inAll ((N M X class) (dummy i h set)) wff "A. i A. h (pr i h e. sxd_elems X -> bwd_here (bwd_funcs (bw_blocks X)) N M i h)")
		(theorem F bwd_inAllIs ((N M X class) (bound i h set)) "bwd_inAll N M X <-> A. i A. h (pr i h e. sxd_elems X -> bwd_here (bwd_funcs (bw_blocks X)) N M i h)" 'biid)
		(define F (congr-lemmas F '((bwd_inAll 3 #t))))
		(theorem F bwd_inAt ((N M X class) (i h set) (bound j k set)) "bwd_inAll N M X -> pr i h e. sxd_elems X -> bwd_here (bwd_funcs (bw_blocks X)) N M i h"
			`(!! opsUse j (La1i xSetS) (!! opsUse k (La1i xSetS)
				(mpbid (imeqd (Lsyl bwd_inPair (iand ,(at 2 1) ,(at 2 2))) (Lsyl bwd_hereEq (iand ,(at 2 1) ,(at 2 2))))
					(Lsyl (!! eal k) (Lsyl (!! eal j) (Lsyl (bi1i (!! bwd_inAllIs j k)) ,(up 2))))))))

		# of the blocks of a list with 1 more in front
		(define at-cons #"(sx_isBBlock H /\ sx_isList sxt_BBlock R)")
		(define list-c '(sylc sx_isList_Cons (Lsyl sx_isBBlock_el anl) anr))
		(theorem F bwd_fnTy ((H class)) "sx_isBBlock H -> sx_isWFunc (bwd_blockFn H)"
			(let ((parts '(Lsyl anr sx_isBBlockInv)))
				`(sylc sx_isWFunc_wFunc (Lsyl nat_incTy (sylc list_lenTy (Lsyl anl ,parts) (La1i sxt_BTySized))) (Lsyl bw_bodyTy (Lsyl anr ,parts)))))
		(theorem F bwd_funcsX ((X Y class)) "X = Y -> bwd_funcs X = bwd_funcs Y" (proof (by congr)))
		(theorem F bwd_funcsStep((H R class)) (string-append at-cons " -> bwd_funcs (bw_blocks (sx_Cons H R)) = seq_cons (bwd_func (bwd_blockFn H)) (bwd_funcs (bw_blocks R))")
			(tr `(Lsyl bwd_funcsX ,(ap 'bwd_blocksCons list-c)) '(sylc bwd_funcsCons (Lsyl bwd_fnTy anl) (Lsyl bw_blocksTy anr))))
		(theorem F bwd_hereS ((S T N M I H class)) "S = T -> (bwd_here S N M I H <-> bwd_here T N M I H)" (proof (by congr)))
		(theorem F bwd_hereNext ((X S N M I H class)) #"(xSet X /\ w32_vec S) /\ bwd_here S N M I H -> bwd_here (seq_cons X S) N M (ms I) H"
			`(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl bwv_hasNext (iand anl ,(pth 'anr 'anl 'anr)))) (Lsyl anr anr)))
		(theorem F bwd_funcSetH ((H class)) "sx_isBBlock H -> xSet (bwd_func (bwd_blockFn H))" '(Lsyl bwd_funcSet bwd_fnTy))
		(theorem F bwd_elemsX ((X Y class) (i h set)) "X = Y -> (pr i h e. X <-> pr i h e. Y)" (proof (by congr)))
		(define new (string-append #"(bw_fits (sx_arg2 H) N (ab_params (sx_arg1 H) " one #") = sx_True /\ nat_le (nat_inc (list_len (sx_arg1 H))) M = sx_True)"))
		(theorem F bwd_inCons ((N M H R class) (bound i h j k l set)) (string-append "(" at-cons #" /\ " new #") /\ bwd_inAll N M R -> bwd_inAll N M (sx_Cons H R)")
			(lets ((both (pth 'anl 'anl)) (old (λ (p) `(Lsyl ,p anl))) (vec '(Lsyl w32ex_vecOf (Lsyl bwd_funcsVec (Lsyl bw_blocksTy anr)))))
				`(Lsyl (bi2i (!! bwd_inAllIs i h)) (!! iald i (!! iald h (exp (mpbird (Lsyl bwd_hereS (Lsyl bwd_funcsStep ,(old both)))
					(Lmpd (Lsyl (bi1i (!! sxd_consAt j)) (mpbid (Lsyl bwd_elemsX (sylc sxd_elemsCons (Lsyl anl ,(old both)) (Lsyl anr ,(old both)))) anr)) (eord
						(exp (mpbird (Lsyl bwd_hereEq anr) (Lsyl (iand (iand ,(pth 'anl 'anl) (Lsyl bwv_hasHead (iand (Lsyl bwd_funcSetH ,(pth 'anl 'anl))(Lsyl ,vec anl)))) anr) (Lsyl ,(old 'anl) anl))))
						(!! opsElim j (exp (mpbird (Lsyl bwd_hereEq (iand ,(pth 'anr 'anl) ,same))
							(Lsyl bwd_hereNext (iand (iand (Lsyl bwd_funcSetH (Lsyl anl (Lsyl ,(old both) anl))) (Lsyl ,vec (Lsyl ,(old both) anl)))
								(Lmpd ,(pth 'anr 'anr) (Lsyl (!! bwd_inAt k l) (Lsyl ,(old 'anr) anl)))))))))))))))))

		# -- What the backend's answer says

		(theorem F bwd_mostTy ((P class)) "sx_isList sxt_BBlock P -> sx_isNat (nat_inc (bw_most P))" '(Lsyl nat_incTy bw_mostTy))
		(theorem F bwd_natC ((X Y class)) "X = Y -> (sx_isNat X <-> sx_isNat Y)" 'sx_indCong)
		(define typed #"((sx_isNat M /\ sx_isList sxt_WFunc F) /\ (sx_isList sxt_BBlock P /\ F = bw_compile P))")
		(theorem F bwd_imageTyped ((M P F class)) (string-append "bwd_ofImage M P F -> " typed)
			(let ((p (pth 'anl 'anl)) (m (pth 'anl 'anr 'anl)) (f (pth 'anl 'anr 'anr)))
				(named `(iand (iand (mpbird (Lsyl bwd_natC ,m) (Lsyl bwd_mostTy ,p)) (mpbird (Lsyl sx_indCong ,f) (Lsyl bw_compileTy ,p))) (iand ,p ,f)))))
		(theorem F bwd_imageTests ((P O class))
			#"sx_isList sxt_BBlock P /\ bw_image P = sx_Some O -> (ab_start P = sx_True /\ bw_fits_all P (list_len P) = sx_True) /\ bw_file (nat_inc (bw_most P)) (bw_compile P) = sx_Some O"
			(lets ((none `(sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) ,(tr '(opsSym (La1i sx_headNode)) (tr `(Lsyl sx_headEq ,(tr '(opsSym (Lsyl ws_ifT anr)) '(Lsyl anr anl))) '(La1i sx_headNode)))))
					(len '(sylc list_lenTy anl (La1i sxt_BBlockSized)))
					(bool `(sylc bool_andTy (Lsyl ab_startTy anl) (sylc bw_fits_allTy anl ,len))))
				`(casesd (exp ,none) (exp (iand
					(Lsyl bwv_andYes (iand (Lsyl ab_startTy ,(pth 'anl 'anl)) (Lmpd (Lsyl (Lsyl sx_isBoolInv ,bool) anl) (eord (exp anr)
						(exp (sylc absurd anlr ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))))))))
					,(tr '(opsSym (Lsyl ws_ifF anr)) (pth 'anl 'anr)))))))
		(theorem F bwd_fileC ((A B C D O class)) #"A = B /\ C = D -> (bw_file A C = O <-> bw_file B D = O)" '(Lsyl Teqeq1 (sylc bw_fileEq anl anr)))
		(theorem F bwd_imageOk ((M P F class) (bound o set))
			#"bwd_ofImage M P F -> (ab_start P = sx_True /\ bw_fits_all P (list_len P) = sx_True) /\ bw_valid M F = sx_True"
			(let ((is `(Lsyl bwd_imageTests (iand ,(pth 'anl 'anl 'anl) anr))))
				(named `(Lmpd anr (!! opsElim o (exp (iand (Lsyl anl ,is) (Lsyl bwv_validFile (iand (Lsyl (Lsyl anl bwd_imageTyped) anl)
					(mpbird (Lsyl bwd_fileC ,(pth 'anl 'anl 'anr)) (Lsyl anr ,is)))))))))))
		(theorem F pub bwd_imageSmall ((M P F class)) "bwd_ofImage M P F -> bwv_small M F"
			(named '(Lsyl bwv_checkedSmall (iand (Lsyl anl bwd_imageTyped) (Lsyl anr bwd_imageOk)))))

		# -- All blocks

		(theorem F bwd_inNil ((N M class) (bound i h set)) "bwd_inAll N M sx_Nil"
			`(mpbir (!! bwd_inAllIs i h) (!! ax_gen i (!! ax_gen h (Lsyl xNone (iand (La1i sxd_elemsNil) Lid))))))
		(define (tests x) (string-append "(bw_fits_all " x #" N = sx_True /\ bw_all_ok (bw_blocks " x ") T M = sx_True)"))
		(theorem F congr_bw_blocks ((X Y class)) "X = Y -> bw_blocks X = bw_blocks Y" 'bw_blocksEq)
		(theorem F bwd_testsC ((X Y N T M class)) (string-append "X = Y -> ((" (tests "X") " -> bwd_inAll N M X) <-> (" (tests "Y") " -> bwd_inAll N M Y))")
			`(imeqd (aneqd (Lsyl Teqeq1 (sylc bw_fits_allEq Lid ,same)) (Lsyl Teqeq1 (sxn_syl3 bw_all_okEq bw_blocksEq ,same ,same))) ,(rw '((x . Lid)) '(bwd_inAll V V x) #f)))
		(theorem F bwd_testCons ((H R N T M class))
			(string-append "((" at-cons #" /\ sx_isNat N) /\ (sx_isArities T /\ sx_isNat M)) /\ " (tests "(sx_Cons H R)") " -> " new #" /\ " (tests "R"))
			(lets ((both (pth 'anl 'anl 'anl)) (list-c '(sylc sx_isList_Cons (Lsyl sx_isBBlock_el (Lsyl anl anl)) (Lsyl anr anl)))
					(fits `(Lsyl bwv_ifYes ,(tr `(opsSym (Lsyl (sylc bwd_fitsAllCons ,list-c (Lsyl sx_indSet anr)) ,(pth 'anl 'anl))) '(Lsyl anl anr))))
					(ok `(Lsyl bwv_allOkCons (iand (iand (iand (Lsyl bwd_fnTy (Lsyl anl ,both)) (Lsyl bw_blocksTy (Lsyl anr ,both))) ,(pth 'anl 'anr))
						,(tr `(sxn_syl3 bw_all_okEq (opsSym (Lsyl bwd_blocksCons (Lsyl ,list-c ,(pth 'anl 'anl)))) ,same ,same) '(Lsyl anr anr))))))
				`(iand (iand (Lsyl anl ,fits) (mpbid (Lsyl Teqeq1 (sylc nat_leEq (La1i sx_arg1Node) ,same)) (Lsyl anl ,ok))) (iand (Lsyl anr ,fits) (Lsyl anr (Lsyl anr ,ok))))))
		(theorem F bwd_inEvery ((P N T M class)) (string-append #"sx_isNat N /\ (sx_isArities T /\ sx_isNat M) -> sx_isList sxt_BBlock P -> " (tests "P") " -> bwd_inAll N M P")
			(named (by-list 'bwd_testsC '(La1i (La1i bwd_inNil))
				(lets ((both `(iand (Lsyl sx_isBBlock_elE (Lsyl sx_elOf ,(at 4 1))) ,(at 4 2))) (g (up 4))
						(is `(Lsyl bwd_testCons (iand (iand (iand ,both (Lsyl anl ,g)) (Lsyl anr ,g)) anr))))
					`(exp (Lsyl bwd_inCons (iand (iand ,both (Lsyl anl ,is)) (Lmpd (Lsyl anr ,is) (Lsyl ,(ih 'bwd_testsC 3) anl)))))))))

		# -- The list of functions, `_start` and `hang` first

		(define (nn k) (sxb-isnat k))
		(define start-fn "(sx_wFunc sx_Z (bw_const sx_Z (sx_wThen (sx_wTail (sx_B1 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd)))")
		(define hang-fn "(sx_wFunc sx_Z (sx_wThen (sx_wTail (sx_B0 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd))")
		(define (tail k) `(ax_mp sx_isWCode_wEnd (ax_mp (ax_mp ,(nn k) sx_isWIns_wTail) sx_isWCode_wThen)))
		(theorem F bwd_startTy () (string-append "sx_isWFunc " start-fn) `(ax_mp (ax_mp ,(tail 5) (ax_mp ,(nn 0) bw_constTy)) (ax_mp ,(nn 0) sx_isWFunc_wFunc)))
		(theorem F bwd_hangTy () (string-append "sx_isWFunc " hang-fn) `(ax_mp ,(tail 4) (ax_mp ,(nn 0) sx_isWFunc_wFunc)))
		(define hang-list `(sylc sx_isList_Cons (La1i (ax_mp bwd_hangTy sx_isWFunc_el)) bw_blocksTy))
		(theorem F bwd_compileFuncs ((P class))
			(string-append "sx_isList sxt_BBlock P -> bwd_funcs (bw_compile P) = seq_cons (bwd_func " start-fn ") (seq_cons (bwd_func " hang-fn ") (bwd_funcs (bw_blocks P)))")
			(tr `(sylc bwd_funcsCons (La1i bwd_startTy) ,hang-list) '(Lsyl seq_consCong (sylc bwd_funcsCons (La1i bwd_hangTy) bw_blocksTy))))
		(theorem F bwd_compileOk ((P T M class))
			#"(sx_isList sxt_BBlock P /\ (sx_isArities T /\ sx_isNat M)) /\ bw_all_ok (bw_compile P) T M = sx_True -> bw_all_ok (bw_blocks P) T M = sx_True"
			(lets ((next (λ (ty more ok) `(Lsyl anr (Lsyl anr (Lsyl bwv_allOkCons (iand (iand (iand (La1i ,ty) (Lsyl ,more ,(pth 'anl 'anl))) ,(pth 'anl 'anr)) ,ok)))))))
				(next 'bwd_hangTy 'bw_blocksTy (next 'bwd_startTy hang-list 'anr))))

		# -- The blocks of a program that the backend takes

		(theorem F bwd_hereMt ((S N M I H class)) #"bwd_here S N M I H -> w32_hasAt S I (bwd_func (bwd_blockFn H))" (pth 'anl 'anr))
		(define tree "(bw_arities F (sx_B1 (sx_B1 sx_Z)) sx_noArity)")
		(theorem F bwd_validAll ((M F class)) (string-append #"(sx_isNat M /\ sx_isList sxt_WFunc F) /\ bw_valid M F = sx_True -> bw_all_ok F " tree " M = sx_True")
			`(Lsyl ,(pth 'anr 'anr 'anr 'anr) bwv_checked))
		(theorem F pub bwd_blockAt ((M P F class) (i h set)) #"bwd_ofImage M P F /\ pr i h e. sxd_elems P -> bwd_here (bwd_funcs F) (list_len P) M (ms (ms i)) h"
			(lets ((typed '(Lsyl bwd_imageTyped anl)) (p (pth typed 'anr 'anl)) (f (pth typed 'anr 'anr)) (m (pth typed 'anl 'anl)) (ok '(Lsyl bwd_imageOk anl))
					(tree `(sxn_syl3 bw_aritiesTy ,(pth typed 'anl 'anr) (La1i ,(nn 3)) (La1i sx_isArities_noArity)))
					(all `(Lsyl bwd_compileOk (iand (iand ,p (iand ,tree ,m)) ,(tr `(sxn_syl3 bw_all_okEq (opsSym ,f) ,same ,same) `(Lsyl bwd_validAll (iand (Lsyl anl ,typed) (Lsyl anr ,ok)))))))
					(blocks `(Lsyl w32ex_vecOf (Lsyl bwd_funcsVec (Lsyl bw_blocksTy ,p)))) (hang-set '(La1i (ax_mp bwd_hangTy bwd_funcSet))) (start-set '(La1i (ax_mp bwd_startTy bwd_funcSet))))
				(named `(mpbird (Lsyl bwd_hereS ,(tr `(Lsyl bwd_funcsX ,f) `(Lsyl bwd_compileFuncs ,p)))
					(Lsyl bwd_hereNext (iand (iand ,start-set (Lsyl bwv_consVec (iand ,hang-set ,blocks)))
						(Lsyl bwd_hereNext (iand (iand ,hang-set ,blocks)
							(Lmpd anr (Lsyl bwd_inAt (Lmpd (iand ,(pth ok 'anl 'anr) ,all)
								(Lmpd ,p (Lsyl bwd_inEvery (iand (sylc list_lenTy ,p (La1i sxt_BBlockSized)) (iand ,tree ,m)))))))))))))))
	))
