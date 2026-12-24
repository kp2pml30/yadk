# The code of a body is as long as its computed size, whatever the labels and the address of its end
(define-library (backend amd64-baseline proof sizes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(only (backend amd64-bootstrap proof sx lits) suc add nat lt)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend amd64-baseline proof tac)
		(backend amd64-baseline proof every)
		(prefix (only (backend amd64-baseline proof rel) F) backend/amd64-baseline/proof/rel:)
		(prefix (only (backend amd64-bootstrap proof sx ocode) F) backend/amd64-bootstrap/proof/sx/ocode:)
		(prefix (only (backend amd64-baseline proof typed) F) backend/amd64-baseline/proof/typed:)
		(prefix (only (backend amd64-baseline proof like) F) backend/amd64-baseline/proof/like:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/sizes"))
		(import-unit F backend/amd64-baseline/proof/rel:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/ocode:F)
		(import-unit F backend/amd64-baseline/proof/typed:F)
		(import-unit F backend/amd64-baseline/proof/like:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define lab '(La1i sx_isLabels_noLabel))
		(define nat-sized '(La1i sxt_NatSized))

		# -- `bl_sizes` and `bl_code` at each form of body

		(define (is a b) (list 'wceq a b))
		(define (known t . sets) (append `((sx_sized ,t) (ws_isSet ,t)) (map (λ (x) (list 'ws_isSet x)) sets)))
		(define fork (is '(sx_head Z) '(sym_fork)))
		(define let-t '(sx_bLet X F K))
		(define fuse (is '(sx_head (bl_fuse X F K)) '(sym_Z)))
		(define fused `((wn ,fuse) ,(is '(sx_head K) '(sym_bBranch))))
		(define ends '((Jump (sx_bJump C U) C U) (JumpInd (sx_bJumpInd C U) C U) (Exit (sx_bExit C) C)))
		(define (cat . xs) (string->symbol (string-concatenate (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs))))
		(define goals
			(append
				`((abg_sizesLet (X F K S) (,@(known let-t 'S) ,fuse) (bl_sizes ,let-t S))
					(abg_sizesFuse (X F K S) (,@(known let-t 'S) ,@fused) (bl_sizes ,let-t S))
					(abg_sizesDo (F K S) ,(known '(sx_bDo F K) 'S) (bl_sizes (sx_bDo F K) S))
					(abg_sizesBranch (C U V S) ,(known '(sx_bBranch C U V) 'S) (bl_sizes (sx_bBranch C U V) S))
					(abg_codeLet (X F K S Z L P) (,@(known let-t 'S 'Z 'L 'P) ,fuse) (bl_code ,let-t S Z L P))
					(abg_codeFuse (X F K S Z L P) (,@(known let-t 'S 'Z 'L 'P) ,@fused ,fork) (bl_code ,let-t S Z L P))
					(abg_codeDo (F K S Z L P) ,(known '(sx_bDo F K) 'S 'Z 'L 'P) (bl_code (sx_bDo F K) S Z L P))
					(abg_codeBranch (C U V S Z L P) (,@(known '(sx_bBranch C U V) 'S 'Z 'L 'P) ,fork) (bl_code (sx_bBranch C U V) S Z L P)))
				(map (λ (e) `(,(cat "abg_sizes" (car e)) (,@(cddr e) S) ,(known (cadr e) 'S) (bl_sizes ,(cadr e) S))) ends)
				(map (λ (e) `(,(cat "abg_code" (car e)) (,@(cddr e) S Z L P) ,(known (cadr e) 'S 'Z 'L 'P) (bl_code ,(cadr e) S Z L P))) ends)))
		(define shut '(bl_more bl_both bl_fuse bl_op bl_test bl_after bl_set bl_end bl_total bl_fork bl_len bl_sizes bl_code ab_puts nat_sub))
		(generate F (λ (env mutation)
			(map (λ (r) (apply equation (append (list env r) (remove (λ (f) (eq? f (car (cadddr r)))) shut)))) goals)))

		# -- Lengths

		(define (len ty) `(sylc list_lenTy ,ty ,nat-sized))
		(define (num n) `(Lsyl natvNat ,n))
		(theorem F abg_lenPuts ((I L R class))
			#"(sx_isList sxt_Ins I /\ sx_isLabels L) /\ sx_isList sxt_Nat R -> natv (list_len (ab_puts I L R)) = pAdd (natv (bl_len I)) (natv (list_len R))"
			(let* ((i (pth 'anl 'anl)) (l (pth 'anl 'anr)) (own `(sxn_syl3 ab_putsTy ,i ,l ,nil-t)))
				(tr `(Lsyl natvEq (Lsyl list_lenEq (sxn_syl3 abs_putsApp ,i ,l (Lsyl sx_indSet anr)))) `(sylc abs_lenAppV ,own anr)
					`(sylc pAddEq (Lsyl natvEq ,(mp* 'abs_putsLen i l lab nil-t nil-t same)) ,same))))
		(def F local abg_jcc ((J N class)) class #"sx_Cons (sx_iRaw (sx_Cons (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))) (sx_Cons J sx_Nil))) (sx_Cons (sx_iQuad N) sx_Nil)")
		(theorem F abg_jccLen ((J N class)) #"sx_isNat J /\ sx_isNat N -> sx_isList sxt_Ins (abg_jcc J N) /\ natv (bl_len (abg_jcc J N)) = Tb0 (Tb1 u1)"
			(let* ((set (λ (p) `(Lsyl sx_indSet ,p))) (last `(sylc sx_isList_Cons (Lsyl sx_isIns_el (Lsyl sx_isIns_iQuad anr)) ,nil-t))
					(raw1 `(Lsyl abg_lenCons (iand anl ,nil-t))) (raw2 `(Lsyl abg_lenCons (iand (La1i ,(sxb-isnat 15)) ,(fst raw1))))
					(all `(sylc sx_isList_Cons (Lsyl sx_isIns_el (Lsyl sx_isIns_iRaw ,(fst raw2))) ,last)) (nl '(La1i sx_noLabel_set)) (nil '(La1i sx_Nil_set))
					(quad '(Lsyl abg_quadLen (Lsyl ab_quadTy anr)))
					(tail (tr (mp* 'abg_putsCons last nl nil) `(sxn_syl3 ab_encEq ,same ,same ,(mp* 'abg_putsNil nil-t nl nil)) '(La1i abg_encQuad))))
				`(iand ,all ,(tr `(Lsyl natvEq (Lsyl list_lenEq ,(tr (mp* 'abg_putsCons all nl nil) `(sxn_syl3 ab_encEq ,same ,same ,tail) '(La1i abg_encRaw))))
					`(sylc abs_lenAppV ,(fst raw2) ,(fst quad))
					`(sylc pAddEq ,(tr (snd raw2) `(Lsyl Tsuceq ,(tr (snd raw1) '(Lsyl Tsuceq (La1i abg_lenNil)) `(La1i ,(suc 0)))) `(La1i ,(suc 1))) ,(snd quad)) `(La1i ,(add 2 4))))))
		(theorem F abg_forkLen ((I L J N A B class))
			#"((sx_isList sxt_Ins I /\ sx_isLabels L) /\ (sx_isNat J /\ sx_isNat N)) /\ (sx_isList sxt_Nat A /\ sx_isList sxt_Nat B) -> natv (list_len (bl_fork I L J N A B)) = pAdd (natv (bl_len I)) (pAdd (Tb0 (Tb1 u1)) (pAdd (natv (list_len A)) (natv (list_len B))))"
			(let* ((l (pth 'anl 'anl 'anr)) (jcc `(Lsyl abg_jccLen ,(pth 'anl 'anr))) (arms `(sxn_syl3 list_appendTy ,(pth 'anr 'anl) ,(pth 'anr 'anr) ,nat-sized)) (rest `(sxn_syl3 ab_putsTy ,(fst jcc) ,l ,arms)))
				(tr `(Lsyl abg_lenPuts (iand ,(pth 'anl 'anl) ,rest))
					`(sylc pAddEq ,same ,(tr `(Lsyl abg_lenPuts (iand (iand ,(fst jcc) ,l) ,arms)) `(sylc pAddEq ,(snd jcc) (sylc abs_lenAppV ,(pth 'anr 'anl) ,(pth 'anr 'anr))))))))

		# -- Sizes and their arms

		(theorem F abg_armsEq ((Z Y W X class)) #"Z = Y /\ W = X -> (abl_arms Z W <-> abl_arms Y X)" '(:steps (by congr)))
		(theorem F pub abg_armsSame ((Z class)) #"abl_arms Z Z" `(iand Lid (iand ,same ,same)))
		(theorem F abg_moreSize ((I W class)) #"sx_isList sxt_Ins I /\ sx_isSizes W -> natv (bl_total (bl_more I W)) = pAdd (natv (bl_len I)) (natv (bl_total W))"
			(let* ((sum `(sylc sxa_addV (Lsyl bl_lenTy anl) (Lsyl bl_totalTy anr))) (at (λ (l) (tr `(Lsyl natvEq (Lsyl sxx_arg1Eq (Lsyl ,l anr))) '(Lsyl natvEq (La1i sx_arg1Node)) `(Lsyl ,sum anl)))))
				`(casesd (exp ,(at 'ws_ifT)) (exp ,(at 'ws_ifF)))))
		(theorem F pub abg_armsMore ((Z I W class)) #"abl_arms Z (bl_more I W) -> abl_arms Z W"
			(let* ((not-whole `(mtbird (Lsyl Teqeq1 anr) (La1i (ax_mp sym_whole_ne_fork (ax_mp Teqcom con3))))) (is `(Lsyl ws_ifF ,not-whole))
					(arg (λ (eq node) (tr `(Lsyl ,eq ,is) `(La1i ,node)))) (got `(Lmpd ,(tr `(Lsyl sx_headEq ,is) '(La1i sx_headNode)) anl)))
				`(exp (iand ,(fst got) (iand ,(tr (fst (snd got)) (arg 'sxx_arg2Eq 'sx_arg2Node)) ,(tr (snd (snd got)) (arg 'sxx_arg3Eq 'sx_arg3Node)))))))
		(theorem F pub abg_armsBoth ((Z I A B class)) #"abl_arms Z (bl_both I A B) -> sx_head Z = sym_fork /\ (sx_arg2 Z = A /\ sx_arg3 Z = B)"
			(let ((got '(Lmpd (La1i sx_headNode) Lid)))
				`(iand ,(fst got) (iand ,(tr (fst (snd got)) '(La1i sx_arg2Node)) ,(tr (snd (snd got)) '(La1i sx_arg3Node))))))
		(theorem F abg_bothSize ((I A B class)) #"sx_isList sxt_Ins I /\ (sx_isSizes A /\ sx_isSizes B) -> natv (bl_total (bl_both I A B)) = pAdd (natv (bl_len I)) (pAdd (Tb0 (Tb1 u1)) (pAdd (natv (bl_total A)) (natv (bl_total B))))"
			(let* ((i '(Lsyl bl_lenTy anl)) (a `(Lsyl bl_totalTy ,(pth 'anr 'anl))) (b `(Lsyl bl_totalTy ,(pth 'anr 'anr))) (six `(La1i ,(sxb-isnat 6))) (ab `(sylc nat_addTy ,a ,b)))
				(tr '(Lsyl natvEq (La1i sx_arg1Node)) `(sylc sxa_addV ,i (sylc nat_addTy ,six ,ab))
					`(sylc pAddEq ,same ,(tr `(sylc sxa_addV ,six ,ab) `(sylc pAddEq ,(sxb-natv 6) (sylc sxa_addV ,a ,b)))))))

		# -- Octets

		(theorem F abg_insTy ((I class)) #"sx_isList abs_ins I -> sx_isList sxt_Ins I"
			`(ax_mp tru ,(by-list 'sx_indCong nil-t `(sylc sx_isList_Cons (Lsyl sx_isIns_el (Lsyl anl (Lsyl abs_insE (Lsyl sx_elOf ,(at 3 1))))) ,(ih 'sx_indCong 3)))))
		(define (octet k) `(sylc abs_byteI (La1i ,(sxb-isnat k)) (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (La1i ,(lt k 256)))))
		(theorem F abg_jccB ((J N class)) #"J e. abs_byte /\ sx_isNat N -> sx_isList abs_ins (abg_jcc J N)"
			`(sylc sx_isList_Cons (Lsyl abs_insRaw (sylc sx_isList_Cons ,(octet 15) (sylc sx_isList_Cons anl ,nil-t))) (sylc sx_isList_Cons (Lsyl abs_insQuad anr) ,nil-t)))
		(theorem F abg_ifB ((G p wff) (A B class) (a #"G /\ p -> A e. abs_byte") (b #"G /\ ~ p -> B e. abs_byte")) #"G -> ws_if p A B e. abs_byte"
			'(casesd (exp (mpbird (Lsyl sxx_elEq (Lsyl ws_ifT anr)) a)) (exp (mpbird (Lsyl sxx_elEq (Lsyl ws_ifF anr)) b))))
		(theorem F abg_fuseB ((X O K class)) #"T. -> bl_fuse X O K e. abs_byte"
			`(abg_ifB (abg_ifB (abg_ifB ,(octet #x85) (abg_ifB ,(octet #x83) ,(octet 0))) ,(octet 0)) ,(octet 0)))

		# -- The code of a body and its sizes

		(def F local abg_ready ((S Z L P class)) wff #"(sx_isRegs S /\ sx_isSizes Z) /\ (sx_isLabels L /\ sx_isNat P)")
		# the code C is as long as the sizes W say, not empty, and of octets if the labels hold octets
		(def F local abg_says ((C W L class)) wff #"(natv (list_len C) = natv (bl_total W) /\ ~ natv (bl_total W) = mz) /\ (abs_lb L -> sx_isList abs_byte C)")
		(theorem F abg_saysEq ((C D W L class)) #"C = D -> (abg_says C W L <-> abg_says D W L)" '(:steps (by congr)))
		(def F local abg_long ((T S Z L P class)) wff #"abg_ready S Z L P /\ abl_arms Z (bl_sizes T S) -> abg_says (bl_code T S Z L P) (bl_sizes T S) L")
		(def F local abg_long1 ((L T S Z class) (dummy p set)) wff #"A. p abg_long T S Z L p")
		(def F local abg_long2 ((L T S class) (dummy z set)) wff #"A. z abg_long1 L T S z")
		(def F local abg_longAll ((L T class) (dummy s set)) wff #"A. s abg_long2 L T s")
		(theorem F abg_longCgP ((L T S Z P Q class)) #"P = Q -> (abg_long T S Z L P <-> abg_long T S Z L Q)" '(:steps (by congr)))
		(theorem F abg_longCgZ ((L T S Z Y class)) #"Z = Y -> (abg_long1 L T S Z <-> abg_long1 L T S Y)" '(:steps (by congr)))
		(theorem F abg_longCgS ((L T S R class)) #"S = R -> (abg_long2 L T S <-> abg_long2 L T R)" '(:steps (by congr)))
		(theorem F abg_longCg ((L T U class)) #"T = U -> (abg_longAll L T <-> abg_longAll L U)" '(:steps (by congr)))
		(theorem F abg_longAtS ((L T S class)) #"abg_longAll L T /\ ws_isSet S -> abg_long2 L T S" (inst 'abg_longCgS))
		(theorem F abg_longAtZ ((L T S Z class)) #"abg_long2 L T S /\ ws_isSet Z -> abg_long1 L T S Z" (inst 'abg_longCgZ))
		(theorem F abg_longAtP ((L T S Z P class)) #"abg_long1 L T S Z /\ ws_isSet P -> abg_long T S Z L P" (inst 'abg_longCgP))
		(theorem F abg_longAt ((L T S Z P class))
			#"abg_longAll L T /\ (abg_ready S Z L P /\ abl_arms Z (bl_sizes T S)) -> abg_says (bl_code T S Z L P) (bl_sizes T S) L"
			(let ((set (λ steps `(Lsyl sx_indSet ,(apply pth (append '(anr anl) steps))))))
				`(Lmpd anr (Lsyl abg_longAtP (iand (Lsyl abg_longAtZ (iand (Lsyl abg_longAtS (iand anl ,(set 'anl 'anl))) ,(set 'anl 'anr))) ,(set 'anr 'anr))))))

		# after instructions, a body
		(theorem F abg_longMore ((I T S Z L P W class))
			#"((sx_isList abs_ins I /\ sx_isBTerm T) /\ abg_longAll L T) /\ ((abg_ready S Z L P /\ abl_arms Z W) /\ W = bl_more I (bl_sizes T S)) -> abg_says (ab_puts I L (bl_code T S Z L P)) W L"
			(let* ((octets (pth 'anl 'anl 'anl)) (i `(Lsyl abg_insTy ,octets)) (t (pth 'anl 'anl 'anr)) (ready (pth 'anr 'anl 'anl)) (s `(Lsyl ,(pth 'anl 'anl) ,ready)) (z `(Lsyl ,(pth 'anl 'anr) ,ready)) (l `(Lsyl ,(pth 'anr 'anl) ,ready)) (p `(Lsyl ,(pth 'anr 'anr) ,ready))
					(eq (pth 'anr 'anr)) (arms `(Lsyl abg_armsMore (mpbid (Lsyl abg_armsEq (iand ,same ,eq)) ,(pth 'anr 'anl 'anr))))
					(sizes `(sylc bl_sizesTy ,t ,s)) (total (tr `(Lsyl natvEq (Lsyl sxx_arg1Eq ,eq)) `(Lsyl abg_moreSize (iand ,i ,sizes)))) (rest `(Lsyl abg_longAt (iand ,(pth 'anl 'anr) (iand ,ready ,arms)))))
				`(iand (iand ,(tr `(Lsyl abg_lenPuts (iand (iand ,i ,l) ,(mp* 'bl_codeTy t s z l p))) `(sylc pAddEq ,same ,(fst (fst rest))) (sym total))
						(mtbird (Lsyl Teqeq1 ,total) (Lsyl abg_someR (iand (iand ,(num `(Lsyl bl_lenTy ,i)) ,(num `(Lsyl bl_totalTy ,sizes))) ,(snd (fst rest))))))
					(exp ,(mp* 'abs_putsB `(Lsyl ,octets anl) `(Lsyl ,l anl) 'anr `(Lmpd anr (Lsyl ,(snd rest) anl)))))))
		# after a test, 2 bodies
		(theorem F abg_longFork ((I J U V R S Z L P W class))
			#"(((sx_isList abs_ins I /\ J e. abs_byte) /\ (sx_isBTerm U /\ sx_isBTerm V)) /\ (abg_longAll L U /\ abg_longAll L V)) /\ (((sx_isRegs R /\ sx_isRegs S) /\ (sx_isSizes Z /\ (sx_isLabels L /\ sx_isNat P))) /\ (abl_arms Z W /\ W = bl_both I (bl_sizes U R) (bl_sizes V S))) -> abg_says (bl_fork I L J (bl_total (sx_arg2 Z)) (bl_code U R (sx_arg2 Z) L (nat_sub P (bl_total (sx_arg3 Z)))) (bl_code V S (sx_arg3 Z) L P)) W L"
			(let* ((octets (pth 'anl 'anl 'anl 'anl)) (i `(Lsyl abg_insTy ,octets)) (byte (pth 'anl 'anl 'anl 'anr)) (j (fst `(Lsyl abs_byteE ,byte))) (u (pth 'anl 'anl 'anr 'anl)) (v (pth 'anl 'anl 'anr 'anr)) (r (pth 'anr 'anl 'anl 'anl)) (s (pth 'anr 'anl 'anl 'anr))
					(l (pth 'anr 'anl 'anr 'anr 'anl)) (p (pth 'anr 'anl 'anr 'anr 'anr)) (eq (pth 'anr 'anr 'anr))
					(arms `(Lsyl anr (Lsyl abg_armsBoth (mpbid (Lsyl abg_armsEq (iand ,same ,eq)) ,(pth 'anr 'anr 'anl))))) (ea (fst arms)) (eb (snd arms))
					(su `(sylc bl_sizesTy ,u ,r)) (sv `(sylc bl_sizesTy ,v ,s)) (typed (λ (e ty) `(mpbird (Lsyl sx_indCong ,e) ,ty))) (za (typed ea su)) (zb (typed eb sv))
					(p2 `(sylc nat_subTy ,p (Lsyl bl_totalTy ,zb))) (own (λ (e) `(mpbird (Lsyl abg_armsEq (iand ,e ,same)) (La1i abg_armsSame))))
					(ready (λ (s z p) `(iand (iand ,s ,z) (iand ,l ,p))))
					(cu `(Lsyl abg_longAt (iand ,(pth 'anl 'anr 'anl) (iand ,(ready r za p2) ,(own ea))))) (cv `(Lsyl abg_longAt (iand ,(pth 'anl 'anr 'anr) (iand ,(ready s zb p) ,(own eb)))))
					(total (tr `(Lsyl natvEq (Lsyl sxx_arg1Eq ,eq)) `(Lsyl abg_bothSize (iand ,i (iand ,su ,sv)))))
					(both `(sylc pAddNat ,(num `(Lsyl bl_totalTy ,su)) ,(num `(Lsyl bl_totalTy ,sv)))) (six `(La1i ,(nat 6)))
					(up (λ (p) `(Lsyl ,p anl))) (bytes (λ (c) `(Lmpd anr ,(up (snd c)))))
					(rest (mp* 'abs_putsB `(Lsyl abg_jccB (iand ,(up byte) ,(up `(Lsyl bl_totalTy ,za)))) (up l) 'anr `(sxn_syl3 list_appendTy ,(bytes cu) ,(bytes cv) (La1i abs_byteSized)))))
				`(iand (iand ,(tr `(Lsyl abg_forkLen (iand (iand (iand ,i ,l) (iand ,j (Lsyl bl_totalTy ,za))) (iand ,(mp* 'bl_codeTy u r za l p2) ,(mp* 'bl_codeTy v s zb l p))))
							`(sylc pAddEq ,same (sylc pAddEq ,same (sylc pAddEq ,(fst (fst cu)) ,(fst (fst cv))))) (sym total))
						(mtbird (Lsyl Teqeq1 ,total) (Lsyl abg_someR (iand (iand ,(num `(Lsyl bl_lenTy ,i)) (sylc pAddNat ,six ,both))
							(Lsyl abg_someL (iand (iand ,six ,both) (mtbird (Lsyl Teqeq1 ,(sym `(La1i ,(suc 5)))) (La1i (ax_mp ,(nat 5) pPeano1)))))))))
					(exp ,(mp* 'abs_putsB (up octets) (up l) 'anr rest)))))

		(theorem F abg_fuseBranch ((X O K class)) #"~ sx_head (bl_fuse X O K) = sym_Z -> sx_head K = sym_bBranch"
			`(ax_mp ,(tr '(Lsyl sx_headEq ws_ifF) '(La1i sx_headNode)) con1))
		# a body, and after a let also the arms of a branch: the compare that the let holds may be fused with it
		(def F local abg_longFull ((L T class)) wff #"abg_longAll L T /\ (sx_head T = sym_bBranch -> abg_longAll L (sx_arg2 T) /\ abg_longAll L (sx_arg3 T))")
		(theorem F abg_fullCg ((L T U class)) #"T = U -> (abg_longFull L T <-> abg_longFull L U)" '(:steps (by congr)))
		(define (no-branch c) `(exp (sylc absurd (La1i ,(sx-sym-ne c 'bBranch)) ,(tr (sym '(La1i sx_headNode)) 'anr))))
		(define (every-state p) `(!! iald s (!! iald z (!! iald p (exp ,p)))))
		(define set '(La1i ws_setSet))
		(define (of-body t) (list `(Lsyl sx_isBTermSized ,t) `(Lsyl sx_indSet ,t)))
		# at the body typed by T, with the labels typed by L: the equation LEMMA of its code, of its sizes
		(define (code-is lemma t l . more) (apply mp* (append (list lemma) (of-body t) (list set set `(Lsyl sx_indSet ,l) set) more)))
		(define (sizes-is lemma t . more) (apply mp* (append (list lemma) (of-body t) (list set) more)))
		(define (then eq p) `(mpbird (Lsyl abg_saysEq ,eq) ,p))
		(define (in p) `(Lsyl ,p anl))
		# from READY and ARMS, the facts of the state, in G /\ (abg_ready s z L p /\ arms)
		(define-values (ready arms) (values (pth 'anr 'anl) (pth 'anr 'anr)))
		(define (of-ready a b) `(Lsyl ,b (Lsyl ,a ,ready)))
		(define-values (rS rZ rL rP) (values (of-ready 'anl 'anl) (of-ready 'anl 'anr) (of-ready 'anr 'anl) (of-ready 'anr 'anr)))

		(theorem F abg_longLet ((L X O K class))
			#"((sx_isNat X /\ sx_isBOp O) /\ sx_isBTerm K) /\ abg_longFull L K -> abg_longFull L (sx_bLet X O K)"
			(let* ((x (pth 'anl 'anl 'anl 'anl)) (f (pth 'anl 'anl 'anl 'anr)) (k (pth 'anl 'anl 'anr)) (full (pth 'anl 'anr)) (t `(sxn_syl3 sx_isBTerm_bLet ,x ,f ,k))
					(op `(sylc abl_opIns ,rS ,f)) (after `(iand (iand (sxn_syl3 bl_afterTy ,rS ,x ,f) ,rZ) ,(snd ready)))
					(head `(Lsyl abg_fuseBranch anr)) (sizes (sizes-is 'abg_sizesFuse (in t) 'anr head)) (branch (at-form 'bBranch (in k) head))
					(put (λ (v) `(sxn_syl3 bl_setTy ,(in rS) ,(in x) (La1i (ax_mp ,(sxb-isnat v) sx_isPlace_pConst)))))
					(z-fork (fst `(Lsyl abg_armsBoth (mpbid (Lsyl abg_armsEq (iand ,same ,sizes)) ,(in arms))))))
				`(iand ,(every-state `(casesda
						,(then (code-is 'abg_codeLet (in t) (in rL) 'anr) `(Lsyl abg_longMore (iand (iand (iand ,(in op) ,(in k)) (Lsyl anl ,(in full))) (iand (iand ,(in after) ,(in arms)) ,(sizes-is 'abg_sizesLet (in t) 'anr)))))
						,(then (code-is 'abg_codeFuse (in t) (in rL) 'anr head z-fork)
							`(Lsyl abg_longFork (iand
								(iand (iand (iand (sylc abl_testIns ,(in rS) ,(in f)) (La1i (ax_mp tru abg_fuseB))) ,(snd branch)) (Lmpd ,head (Lsyl anr ,(in full))))
								(iand (iand (iand ,(put 1) ,(put 0)) (iand ,(in rZ) ,(in (snd ready)))) (iand ,(in arms) ,sizes)))))))
					,(no-branch 'bLet))))
		(theorem F abg_longDo ((L O K class)) #"(sx_isBOp O /\ sx_isBTerm K) /\ abg_longFull L K -> abg_longFull L (sx_bDo O K)"
			(let* ((f (pth 'anl 'anl 'anl)) (k (pth 'anl 'anl 'anr)) (t `(sylc sx_isBTerm_bDo ,f ,k)))
				`(iand ,(every-state (then (code-is 'abg_codeDo t rL) `(Lsyl abg_longMore (iand (iand (iand (sylc abl_opIns ,rS ,f) ,k) ,(pth 'anl 'anr 'anl)) (iand (iand ,ready ,arms) ,(sizes-is 'abg_sizesDo t))))))
					,(no-branch 'bDo))))
		(theorem F abg_longBranch ((L C U V class))
			#"(sx_isNat C /\ (sx_isBTerm U /\ sx_isBTerm V)) /\ (abg_longFull L U /\ abg_longFull L V) -> abg_longFull L (sx_bBranch C U V)"
			(let* ((c (pth 'anl 'anl 'anl)) (u (pth 'anl 'anl 'anr 'anl)) (v (pth 'anl 'anl 'anr 'anr)) (t `(sxn_syl3 sx_isBTerm_bBranch ,c ,u ,v)) (sizes (sizes-is 'abg_sizesBranch t))
					(z-fork (fst `(Lsyl abg_armsBoth (mpbid (Lsyl abg_armsEq (iand ,same ,sizes)) ,arms)))) (all (λ (side) `(Lsyl anl (Lsyl ,side anr)))))
				`(iand ,(every-state (then (code-is 'abg_codeBranch t rL z-fork)
						`(Lsyl abg_longFork (iand
							(iand (iand (iand (sylc abl_testIns ,rS (Lsyl sx_isBOp_bWord ,c)) ,(octet #x84)) (iand ,u ,v)) (Lsyl (iand ,(all 'anl) ,(all 'anr)) anl))
							(iand (iand (iand ,rS ,rS) (iand ,rZ ,(snd ready))) (iand ,arms ,sizes))))))
					(exp (iand (mpbird (Lsyl abg_longCg (La1i sx_arg2Node)) ,(in (all 'anl))) (mpbird (Lsyl abg_longCg (La1i sx_arg3Node)) ,(in (all 'anr))))))))
		# a body's end, by its typing TY, the equations at it, and END: it is one
		(define (end-long c ty codes sizes end)
			(let* ((t `(Lsyl ,ty anl)) (total (tr `(Lsyl natvEq (Lsyl sxx_arg1Eq ,(sizes-is sizes t))) '(Lsyl natvEq (La1i sx_arg1Node))))
					(both `(Lsyl abg_endLen (iand (iand (iand ,rS ,t) ,(end '(La1i sx_headNode))) (iand (iand ,rL ,rP) (iand ,lab (La1i sx_isNat_Z)))))) (own (tr total (sym `(Lsyl natvEq ,(fst both))))))
				`(iand ,(every-state (then (code-is codes t rL) `(iand (iand ,(sym own) (mtbird (Lsyl Teqeq1 ,own) ,(snd both)))
						(exp ,(mp* 'abs_putsB (in (mp* 'abl_endIns rS t rL rP)) (in rL) 'anr nil-t)))))
					,(no-branch c))))
		(theorem F abg_longJump ((L C U class)) #"sx_isNat C /\ sx_isList sxt_Nat U -> abg_longFull L (sx_bJump C U)" (end-long 'bJump '(sylc sx_isBTerm_bJump anl anr) 'abg_codeJump 'abg_sizesJump (λ (p) `(Lsyl orl ,p))))
		(theorem F abg_longJumpInd ((L C U class)) #"sx_isNat C /\ sx_isList sxt_Nat U -> abg_longFull L (sx_bJumpInd C U)" (end-long 'bJumpInd '(sylc sx_isBTerm_bJumpInd anl anr) 'abg_codeJumpInd 'abg_sizesJumpInd (λ (p) `(Lsyl orr (Lsyl orl ,p)))))
		(theorem F abg_longExit ((L C class)) #"sx_isNat C -> abg_longFull L (sx_bExit C)" (end-long 'bExit 'sx_isBTerm_bExit 'abg_codeExit 'abg_sizesExit (λ (p) `(Lsyl orr (Lsyl orr ,p)))))

		(theorem F abg_longTerm ((L T class)) #"sx_isBTerm T -> abg_longFull L T"
			(let* ((held (λ (p) `(Lsyl (!! sx_abE v w abg_fullCg) (Lsyl sx_elOf ,p)))) (ctx (λ (n k) (at (- n 1) (- k 1)))) (first (λ (n) (if (= n 1) 'Lid (up (- n 1)))))
					(h (λ (n k) (if (= k 1) (first n) (ctx n k)))) (exps (λ (n p) (let loop ((n n) (p p)) (if (= n 1) p (loop (- n 1) `(exp ,p))))))
					(case (λ (n sets lemma g) (exps n `(sylc (!! sx_abI v w abg_fullCg) (La1i ,sets) (Lsyl ,lemma ,g))))) (s 'ws_setSet))
				`(Lsyl (!! sx_abE v w abg_fullCg) (!! sx_isBTermInd a b c
					,(case 4 `(ax_mp ,s (ax_mp ,s (ax_mp ,s sx_bLet_set))) 'abg_longLet `(iand (iand (iand ,(h 4 1) ,(h 4 2)) ,(h 4 3)) ,(held (h 4 4))))
					,(case 3 `(ax_mp ,s (ax_mp ,s sx_bDo_set)) 'abg_longDo `(iand (iand ,(h 3 1) ,(h 3 2)) ,(held (h 3 3))))
					,(case 5 `(ax_mp ,s (ax_mp ,s (ax_mp ,s sx_bBranch_set))) 'abg_longBranch `(iand (iand ,(h 5 1) (iand ,(h 5 2) ,(h 5 4))) (iand ,(held (h 5 3)) ,(held (h 5 5)))))
					,(case 2 `(ax_mp ,s (ax_mp ,s sx_bJump_set)) 'abg_longJump `(iand ,(h 2 1) ,(h 2 2)))
					,(case 2 `(ax_mp ,s (ax_mp ,s sx_bJumpInd_set)) 'abg_longJumpInd `(iand ,(h 2 1) ,(h 2 2)))
					,(case 1 `(ax_mp ,s sx_bExit_set) 'abg_longExit 'Lid)))))
		(define code-says `(Lsyl abg_longAt (iand (Lsyl anl (Lsyl abg_longTerm ,(pth 'anl 'anl))) (iand (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl)) ,(pth 'anr 'anr)))))
		(theorem F pub abg_codeLen ((T S Z L P class))
			#"(sx_isBTerm T /\ (sx_isRegs S /\ sx_isSizes Z)) /\ ((sx_isLabels L /\ sx_isNat P) /\ abl_arms Z (bl_sizes T S)) -> natv (list_len (bl_code T S Z L P)) = natv (bl_total (bl_sizes T S))"
			(fst (fst code-says)))
		(theorem F pub abg_codeB ((T S Z L P class))
			#"(sx_isBTerm T /\ (sx_isRegs S /\ sx_isSizes Z)) /\ ((sx_isLabels L /\ sx_isNat P) /\ abl_arms Z (bl_sizes T S)) -> abs_lb L -> sx_isList abs_byte (bl_code T S Z L P)"
			(snd code-says))
		(theorem F pub abg_sizeSome ((T S class)) #"sx_isBTerm T /\ sx_isRegs S -> ~ natv (bl_total (bl_sizes T S)) = mz"
			(snd (fst `(Lsyl abg_longAt (iand (Lsyl anl (Lsyl abg_longTerm anl)) (iand (iand (iand anr (imp bl_sizesTy)) (iand ,lab (La1i sx_isNat_Z))) (La1i abg_armsSame)))))))
))
