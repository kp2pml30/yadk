# A name that gets its value: the locals, the widths and the backend's test behind a let
(define-library (backend wasm proof names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth named same)
		(only (backend object proof eval) equation)
		(only (backend amd64-baseline proof tac) by-list ih)
		(only (backend amd64-baseline proof every) at-form)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend wasm proof blocks) F) backend/wasm/proof/blocks:)
		(prefix (only (backend wasm proof octets) F) backend/wasm/proof/octets:)
		(prefix (only (backend wasm proof locals) F) backend/wasm/proof/locals:)
		(prefix (only (backend amd64-baseline proof after) F) backend/amd64-baseline/proof/after:)
		(prefix (only (backend amd64-baseline proof letbody) F) backend/amd64-baseline/proof/letbody:)
		(prefix (only (backend amd64-baseline proof silent) F) backend/amd64-baseline/proof/silent:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/names"))
		(import-unit F backend/wasm/proof/blocks:F)
		(import-unit F backend/wasm/proof/octets:F)
		(import-unit F backend/wasm/proof/locals:F)
		(import-unit F backend/amd64-baseline/proof/after:F)
		(import-unit F backend/amd64-baseline/proof/letbody:F)
		(import-unit F backend/amd64-baseline/proof/silent:F)

		(define (s . xs) (string-concatenate xs))
		(define (old p) `(Lsyl ,p anl))
		(define head '(La1i sx_headNode))
		(define zero-set '(xSetN pZeroNat))
		(define let-body "(sx_bLet X O J)")
		(define do-body "(sx_bDo O J)")
		(generate F (λ (env mutation)
			(let ((body (λ (name vars t) (equation env (list name vars `((sx_sized ,t) (ws_isSet ,t)) `(bw_body ,t)) 'bw_op)))
					(fits (λ (name vars t) (equation env (list name `(,@vars N D) `((sx_sized ,t) (ws_isSet ,t) (ws_isSet N) (ws_isSet D)) `(bw_fits ,t N D)) 'ab_name 'bw_fits_op 'bool_and 'ab_ty))))
				(list
					(equation env '(bwd_lenConsB (H R) ((sx_isList (sxt_BBlock) (sx_Cons H R))) (list_len (sx_Cons H R))) 'nat_inc)
					(body 'bwd_bodyLet '(X O J) '(sx_bLet X O J)) (body 'bwd_bodyDo '(O J) '(sx_bDo O J))
					(fits 'bwd_fitsLetIs '(X O J) '(sx_bLet X O J)) (fits 'bwd_fitsDoIs '(O J) '(sx_bDo O J))))))

		# -- The number of blocks

		(theorem F bwd_lenC ((X Y class)) "X = Y -> (list_len (bw_blocks X) = list_len X <-> list_len (bw_blocks Y) = list_len Y)"
			'(Teqeqd (Lsyl list_lenEq bw_blocksEq) list_lenEq))
		(theorem F bwd_lenConsF ((H L class)) #"sx_isWFunc H /\ sx_isList sxt_WFunc L -> list_len (sx_Cons H L) = nat_inc (list_len L)"
			(tr '(Lsyl bwd_lenAt (sylc sx_isList_Cons (Lsyl sx_isWFunc_el anl) anr))
				`(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,head) (La1i ,(sx-sym-ne 'Cons 'Nil)))) '(Lsyl nat_incEq (Lsyl list_lenEq (La1i sx_arg2Node)))))
		(theorem F bwd_blocksLen ((P class)) "sx_isList sxt_BBlock P -> list_len (bw_blocks P) = list_len P"
			(let ((h `(Lsyl sx_isBBlock_elE (Lsyl sx_elOf ,(at 3 1)))) (list-c `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at 3 1)) ,(at 3 2))))
				`(Lmpd Lid (La1i (ax_mp tru ,(by-list 'bwd_lenC '(La1i (ax_mp (mEqTr bwd_blocksNil (ax_mp (ax_mp sx_isList_Nil (ax_mp sxt_BBlockSized sx_isListSized)) ws_ifT)) list_lenEq))
					(tr `(Lsyl list_lenEq (Lsyl bwd_blocksCons ,list-c)) `(Lsyl bwd_lenConsF (iand (Lsyl bwd_fnTy ,h) (Lsyl bw_blocksTy ,(at 3 2))))
						`(Lsyl nat_incEq ,(ih 'bwd_lenC 3)) (sym `(Lsyl bwd_lenConsB ,list-c)))))))))
		(theorem F bwd_twoLess ((X Y class)) #"(pNat X /\ Y = ms (ms X)) /\ paLT Y u1000000 -> paLT X u1000000" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F bwd_numUp ((X Y class)) #"(sx_isNat X /\ Y = nat_inc (nat_inc X)) /\ paLT (natv Y) u1000000 -> paLT (natv X) u1000000"
			(let ((nX (pth 'anl 'anl)))
				`(Lsyl bwd_twoLess (iand (iand (Lsyl natvNat ,nX) ,(tr `(Lsyl natvEq ,(pth 'anl 'anr)) `(Lsyl sxa_incV (Lsyl nat_incTy ,nX)) `(Lsyl Tsuceq (Lsyl sxa_incV ,nX)))) anr))))
		(theorem F bwd_funcsLen ((M P F class)) #"bwd_ofImage M P F -> sx_isNat (list_len P) /\ list_len F = nat_inc (nat_inc (list_len P))"
			(let ((p (pth 'bwd_imageTyped 'anr 'anl)))
				`(iand (sylc list_lenTy ,p (La1i sxt_BBlockSized))
					,(tr `(Lsyl list_lenEq ,(pth 'bwd_imageTyped 'anr 'anr))
						`(Lsyl bwd_lenConsF (iand (La1i bwd_startTy) (Lsyl (sylc sx_isList_Cons (La1i (ax_mp bwd_hangTy sx_isWFunc_el)) bw_blocksTy) ,p)))
						`(Lsyl nat_incEq ,(tr `(Lsyl bwd_lenConsF (iand (La1i bwd_hangTy) (Lsyl bw_blocksTy ,p))) `(Lsyl nat_incEq (Lsyl bwd_blocksLen ,p))))))))
		(theorem F pub bwd_imageLen ((M P F class)) #"bwd_ofImage M P F -> sx_isList sxt_BBlock P /\ (sx_isNat (list_len P) /\ paLT (natv (list_len P)) u1000000)"
			(let ((n '(Lsyl anl bwd_funcsLen))) `(iand ,(pth 'bwd_imageTyped 'anr 'anl) (iand ,n (Lsyl bwd_numUp (iand bwd_funcsLen ,(pth 'bwd_imageSmall 'anr 'anr)))))))

		# -- The locals

		(theorem F bwd_firstOnly ((J class)) #"pNat J /\ paLT J u1 -> J = mz" '(Lmpd anr (Lsyl bkL_lt1 anl)))
		(theorem F bwd_zeroLt () "paLT mz u1" (proof (by lia)))
		(theorem F bwd_first ((j set)) "word_below u1 j -> j = mz" '(Lsyl bwd_firstOnly (iand (word_belowNat Lid) anr)))
		(theorem F bwd_firstIs ((j set)) "j = mz -> word_below u1 j"
			'(iand (Lsyl lit_fin (mpbird bNatCong (La1i pZeroNat))) (mpbird (Lsyl word_ltCongL Lid) (La1i bwd_zeroLt))))
		(define (at-zero n p) (tr `(sylc pAddEq ,same ,p) `(Lsyl pAdd0 ,n)))
		(theorem F bwd_winOf ((J class) (i set) (bound j set)) #"pNat J /\ seq_win J u1 i -> i = J"
			`(Lmpd anr (!! opsElim j (exp ,(tr (sym '(Lsyl anr anr)) (at-zero '(Lsyl anl anl) '(Lsyl bwd_first (Lsyl anl anr))))))))
		(theorem F bwd_winAt ((J class) (i set) (bound j set)) #"pNat J /\ i = J -> seq_win J u1 i"
			`(!! xPut j ,zero-set (iand (Lsyl bwd_firstIs anr) ,(tr (at-zero '(Lsyl anl anl) 'anr) (sym '(Lsyl anr anl))))))
		(theorem F bwd_putOf ((L J X class) (i v set) (bound j set))
			#"(pNat J /\ ws_isSet X) /\ bytes_at (w32_put L J X) i v -> (i = J /\ v = X) \/ bytes_at L i v"
			`(Lmpd (mpbid (La1i (!! seq_writeAt j)) anr) (eord
				(!! opsElim j (exp (orld (iand ,(tr (sym (pth 'anr 'anl 'anr)) (at-zero (pth 'anl 'anl 'anl) `(Lsyl bwd_first ,(pth 'anr 'anl 'anl)))) (Lsyl anr (Lsyl (bi1i bytes_oneAt) (Lsyl anr anr)))))))
				(exp (orrd (Lsyl anr anr))))))
		(theorem F bwd_putNew ((L J X class) (bound i x j set)) #"pNat J /\ ws_isSet X -> w32_hasAt (w32_put L J X) J X"
			`(!! bwd_putD i (Lsyl ws_natSet anl) (!! bwd_putD x (Lsyl anr anl) (iand (iand anlr anr) (mpbird (La1i (!! seq_writeAt j)) (orld (!! xPut j ,zero-set
				(iand (iand (Lsyl bwd_firstIs anr) ,(tr (at-zero (pth 'anl 'anl 'anl 'anl) 'anr) (sym (pth 'anl 'anl 'anr)))) (Lsyl (bi2i bytes_oneAt) (iand anr anlr))))))))))
		(theorem F bwd_putKeeps ((L J X Y Z class) (bound i x j set)) #"(pNat J /\ ~ Y = J) /\ w32_hasAt L Y Z -> w32_hasAt (w32_put L J X) Y Z"
			`(Lmpd anr (!! eximd i (!! eximd x (exp (iand (Lsyl anl anr) (mpbird (La1i (!! seq_writeAt j)) (orrd (iand
				(mtd ,(pth 'anl 'anl 'anr) (exp ,(tr (sym `(Lsyl ,(pth 'anr 'anl 'anl) anl)) `(Lsyl (!! bwd_winOf j) (iand (Lsyl ,(pth 'anl 'anl 'anl) anl) anr))))) (Lsyl anr anr))))))))))
		(theorem F bwd_valC ((N X Y class)) "X = Y -> w32_val N X = w32_val N Y" (proof (by congr)))
		(theorem F bwd_hasAtC ((L A B C D class)) #"A = B /\ C = D -> (w32_hasAt L A (w32_val u40 C) <-> w32_hasAt L B (w32_val u40 D))" (proof (by congr)))
		(define (put-stmt t s) (string-append #"(bwd_locals L H /\ (sx_isNat A /\ paLT (natv A) u1000)) /\ (ws_isSet " t #" /\ yb_bits u40 " s ") -> "
			"bwd_locals (w32_put L (natv A) (w32_val u40 " s ")) (yb_set H (natv A) (pr " t " " s "))"))
		(theorem F bwd_localsPutS ((L H A class) (t s set)) (put-stmt "t" "s")
			(lets ((was (pth 'anl 'anl)) (nat `(Lsyl natvNat ,(pth 'anl 'anr 'anl))) (bits (pth 'anr 'anr)) (val `(Lsyl bwd_valSet ,bits)))
				(named `(iand
					(iand (Lsyl bwd_putSeq (iand (iand ,(pth was 'anl 'anl) ,val) (iand ,nat ,(pth 'anl 'anr 'anr))))
						(!! iald i (!! iald v (exp (Lmpd (Lsyl (!! bwd_putOf j) (iand ,(old `(iand ,nat ,val)) anr)) (eord
							(exp (!! xPut x xSetS (iand (iand (La1i (orr mEqId)) (mpbird (Lsyl xBits (iand ,same anr)) ,(old (old (old bits))))) ,(tr (pth 'anl 'anr 'anr) (sym '(Lsyl bwd_valC anr))))))
							(exp (Lmpd anr ,(old (old `(Lsyl (!! bwd_slotNum i v x) ,was)))))))))))
					(!! iald y (!! iald t2 (!! iald v (exp (Lmpd (Lsyl abj_setNew anr) (eord
						(exp (mpbird (Lsyl bwd_hasAtC (iand (Lsyl anl anr) ,(pth 'anr 'anr 'anr))) ,(old (old `(Lsyl bwd_putNew (iand ,nat ,val))))))
						(exp (Lsyl (!! bwd_putKeeps i x j) (iand (iand ,(old (old nat)) (Lsyl anl anr)) (Lmpd (Lsyl anr anr) ,(old (old `(Lsyl (!! bwd_nameHas y t2 v) ,was)))))))))))))))))
		(theorem F bwd_localsPutC ((L H A B C D E class)) #"B = C /\ D = E -> (bwd_locals (w32_put L A (w32_val u40 D)) (yb_set H A (pr B D)) <-> bwd_locals (w32_put L A (w32_val u40 E)) (yb_set H A (pr C E)))" (proof (by congr)))
		(theorem F pub bwd_localsPut ((L H A T S class)) (put-stmt "T" "S")
			(named `(!! opsUse t ,(pth 'anr 'anl) (!! opsUse s (Lsyl ws_natSet (Lsyl ,(pth 'anr 'anr 'anr 'anl) anl)) (mpbid (Lsyl bwd_localsPutC (iand anlr anr))
				(Lsyl bwd_localsPutS (iand ,(pth (up 2) 'anl) (iand (La1i xSetS) (mpbird (Lsyl xBits (iand ,same anr)) ,(pth (up 2) 'anr 'anr))))))))))

		# -- What the backend's test says

		(theorem F pub bwd_widthsAre ((E G class)) "bwd_widths E G <-> abl_widths E G" (named '(ibii (iand anr anl) (iand anr anl))))
		(define (typed-as c args)
			(let ((forms (at-form c 'Lid head)) (arg (λ (n p) `(mpbid (Lsyl sx_indCong (La1i ,(string->symbol (string-append "sx_arg" (number->string n) "Node")))) ,p))))
				(if (= args 2) `(iand ,(arg 1 `(Lsyl anl ,forms)) ,(arg 2 `(Lsyl anr ,forms)))
					`(iand ,(arg 1 `(Lsyl anl ,forms)) (iand ,(arg 2 (pth forms 'anr 'anl)) ,(arg 3 (pth forms 'anr 'anr)))))))
		(theorem F bwd_letTyped ((X O J class)) (s "sx_isBTerm " let-body #" -> sx_isNat X /\ (sx_isBOp O /\ sx_isBTerm J)") (typed-as 'bLet 3))
		(theorem F bwd_doTyped ((O J class)) (s "sx_isBTerm " do-body #" -> sx_isBOp O /\ sx_isBTerm J") (typed-as 'bDo 2))
		(theorem F bwd_nameLt ((X class)) #"sx_isNat X /\ ab_name X = sx_True -> paLT (natv X) u1000"
			`(mpbid (Lsyl ordLtCongR ,(sxb-natv 4096)) (mpbid (sylc sxa_ltV anl (La1i ,(sxb-isnat 4096))) anr)))
		(define (tested is) `(Lsyl bwv_ifYes ,(tr (sym (mp* is `(Lsyl sx_isBTermSized ,(pth 'anl 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anr 'anl)) `(Lsyl sx_indSet ,(pth 'anl 'anr 'anr)))) 'anr)))
		(define (test-of body) (s "(sx_isBTerm " body #" /\ (sx_isNat N /\ sx_isList sxt_Bind D)) /\ bw_fits " body " N D = sx_True -> "))
		(theorem F pub bwd_fitsLet ((X O J N D class))
			(s (test-of let-body) #"((sx_isNat X /\ paLT (natv X) u1000) /\ (sx_isBOp O /\ bw_fits_op O N D = sx_True)) /\ (sx_isBTerm J /\ bw_fits J N (sx_Cons (sx_bind X (ab_ty O D)) D) = sx_True)")
			(lets ((types `(Lsyl bwd_letTyped ,(pth 'anl 'anl))) (nX (pth types 'anl)) (yes (tested 'bwd_fitsLetIs)) (both `(Lsyl bwv_andYes (iand (Lsyl ab_nameTy ,nX) (Lsyl anl ,yes)))))
				`(iand (iand (iand ,nX (Lsyl bwd_nameLt (iand ,nX (Lsyl anl ,both)))) (iand ,(pth types 'anr 'anl) (Lsyl anr ,both))) (iand ,(pth types 'anr 'anr) (Lsyl anr ,yes)))))
		(theorem F pub bwd_fitsDo ((O J N D class)) (s (test-of do-body) #"(sx_isBOp O /\ bw_fits_op O N D = sx_True) /\ (sx_isBTerm J /\ bw_fits J N D = sx_True)")
			(lets ((types `(Lsyl bwd_doTyped ,(pth 'anl 'anl))) (yes (tested 'bwd_fitsDoIs)))
				`(iand (iand (Lsyl anl ,types) (Lsyl anl ,yes)) (iand (Lsyl anr ,types) (Lsyl anr ,yes)))))
		(theorem F bwd_opTest ((O N D class))
			(s #"bw_fits_op O N D = ws_if (sx_head O = sym_bFdRead \/ sx_head O = sym_bFdWrite) (bool_and (ab_name (sx_arg1 O)) (bool_and (ab_name (sx_arg2 O)) (ab_name (sx_arg3 O)))) "
				#"(ws_if (sx_head O = sym_bRead \/ sx_head O = sym_bWrite \/ sx_head O = sym_bAsk \/ sx_head O = sym_bList) sx_False (ab_fits_op O N D))") 'mEqId)
		(define no-false `(ax_mp (Lmpd ,(tr (sym head) '(Lsyl sx_headEq Lid) head) (La1i (ax_mp ,(sx-sym-ne 'False 'True) absurd))) inot))
		(theorem F bwd_falseNot () "~ sx_False = sx_True" no-false)
		(theorem F pub bwd_opFits ((O N D class)) #"~ bwd_calls O /\ bw_fits_op O N D = sx_True -> ab_fits_op O N D = sx_True /\ ~ abl_isCall O"
			(lets ((but (λ (p) `(mtd anl (exp ,p))))(now (tr `(La1i bwd_opTest) `(Lsyl ws_ifF ,(but '(orld anr)))))
					(no-io `(mtd (La1i bwd_falseNot) (exp ,(tr (sym (tr (old now) '(Lsyl ws_ifT anr))) (old 'anr))))))
				`(iand ,(tr (sym (tr now `(Lsyl ws_ifF ,no-io))) 'anr)
					(mtd (La1i bwd_falseNot) (exp (Lmpd anr ,(let ((refused (λ (h) `(exp (sylc absurd ,(old (old no-io)) ,h)))))
						`(eord (eord ,(refused '(orld (orld anr))) (exp (sylc absurd ,(old (old (but '(orrd anr)))) anr))) (eord ,(refused '(orld (orrd anr))) ,(refused '(orrd anr)))))))))))

		# -- The module at a body

		(define (at-with b l r) (s "(A = bwd_run F " b " (bwd_code (bw_body J)) mz " l " " r #" /\ bwd_fits P J G) /\ ((bwd_mem " b #" M /\ bwd_locals " l #" G) /\ bwd_labels " r ")"))
		(theorem F bwd_atBodyC ((P F A M G J B L R C N T class)) (s #"B = C /\ (L = N /\ R = T) -> (" (at-with "B" "L" "R") " <-> " (at-with "C" "N" "T") ")") (proof (by congr)))
		(define (fits-with e) (s "sx_isList sxt_Bind " e #" /\ (bw_fits J (list_len P) " e #" = sx_True /\ bwd_widths " e " G)"))
		(theorem F bwd_fitsC ((P J G D E class)) (s "D = E -> (" (fits-with "D") " <-> " (fits-with "E") ")") (proof (by congr)))
		(theorem F bwd_fitsI ((P J G D class)) (s #"sx_isBTerm J /\ (" (fits-with "D") ") -> bwd_fits P J G")
			(named `(iand anl (!! bwd_putD e (Lsyl sx_indSet ,(pth 'anr 'anl)) (mpbird (Lsyl bwd_fitsC anr) (Lsyl anr anl))))))
		(theorem F bwd_localsSet ((L G class)) "bwd_locals L G -> ws_isSet L" (named '(Lsyl ws_seqSet (Lsyl anl anl))))
		(theorem F pub bwd_atBodyI ((P F A M G J B L R D class))
			(s #"(A = bwd_run F B (bwd_code (bw_body J)) mz L R /\ (sx_isBTerm J /\ (" (fits-with "D") #"))) /\ ((bwd_mem B M /\ bwd_locals L G) /\ (bwd_labels R /\ ws_isSet R)) -> bwd_atBody P F A M G J")
			(named `(!! bwd_putD b (Lsyl ws_seqSet (Lsyl bwd_octetsVec (Lsyl bwd_memOctets ,(pth 'anr 'anl 'anl)))) (!! bwd_putD l (Lsyl bwd_localsSet ,(old (pth 'anr 'anl 'anr)))
				(!! bwd_putD r (Lsyl ,(pth 'anr 'anr 'anr) ,(up 2)) (mpbird (Lsyl bwd_atBodyC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
					(Lsyl (iand (iand ,(pth 'anl 'anl) (Lsyl bwd_fitsI ,(pth 'anl 'anr))) (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anl))) ,(up 3))))))))
		(theorem F bwd_bodySetC ((P F A M G J N V W class)) "V = W -> (bwd_atBody P F A M (yb_set G N V) J <-> bwd_atBody P F A M (yb_set G N W) J)" (proof (by congr)))
		(theorem F pub bwd_letNext ((P F X O J G M B L R D V T S class))
			(s #"(((sx_isNat X /\ paLT (natv X) u1000) /\ sx_isBOp O) /\ (sx_isBTerm J /\ bw_fits J (list_len P) (sx_Cons (sx_bind X (ab_ty O D)) D) = sx_True)) /\ "
				#"(((sx_isList sxt_Bind D /\ bwd_widths D G) /\ (bwd_mem B M /\ bwd_locals L G)) /\ (bwd_labels R /\ ws_isSet R)) /\ "
				#"(((V = pr T S /\ (ws_isSet T /\ yb_bits u40 S)) /\ abp_narrow V) /\ (paLT mz (natv (ab_ty O D)) -> T = yb_bv (natv (ab_ty O D)))) -> "
				"bwd_atBody P F (bwd_run F B (bwd_code (bw_body J)) mz (w32_put L (natv X) (w32_val u40 S)) R) M (yb_set G (natv X) V) J")
			(lets ((name (pth 'anl 'anl 'anl 'anl)) (nX (pth name 'anl)) (tO (pth 'anl 'anl 'anl 'anr)) (world (pth 'anl 'anr)) (tD (pth world 'anl 'anl 'anl)) (value (pth 'anr 'anl 'anl 'anr)) (is (pth 'anr 'anl 'anl 'anl))
					(ty `(sylc ab_tyTy ,tO ,tD)) (bind `(Lsyl sx_isBind_el (sylc sx_isBind_bind ,nX ,ty))))
				`(mpbird (Lsyl bwd_bodySetC ,is) (Lsyl bwd_atBodyI (iand
					(iand ,same (iand ,(pth 'anl 'anl 'anr 'anl) (iand (sylc sx_isList_Cons ,bind ,tD) (iand ,(pth 'anl 'anl 'anr 'anr)
						(Lsyl (bi2i bwd_widthsAre) (Lsyl abl_widthsLet (iand (iand (iand ,tD (Lsyl (bi1i bwd_widthsAre) ,(pth world 'anl 'anl 'anr))) (iand ,nX ,ty))
							(iand (iand (iand (Lsyl anl ,value) (Lsyl ws_natSet ,(pth value 'anr 'anr 'anl))) (mpbid (Lsyl abp_narrowCg ,is) ,(pth 'anr 'anl 'anr))) (Lsyl anr anr)))))))))
					(iand (iand ,(pth world 'anl 'anr 'anl) (Lsyl bwd_localsPut (iand (iand ,(pth world 'anl 'anr 'anr) ,name) ,value))) ,(pth world 'anr)))))))
	))
