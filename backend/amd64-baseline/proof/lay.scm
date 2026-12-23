# The layout of the blocks: the words of the blocks, and the code of each at its word
(define-library (backend amd64-baseline proof lay)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(backend amd64-baseline proof tac)
		(backend amd64-baseline proof every)
		(prefix (only (backend amd64-bootstrap proof sx lof) F) backend/amd64-bootstrap/proof/sx/lof:)
		(prefix (only (backend amd64-baseline proof sizes) F) backend/amd64-baseline/proof/sizes:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/lay"))
		(import-unit F backend/amd64-bootstrap/proof/sx/lof:F)
		(import-unit F backend/amd64-baseline/proof/sizes:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define nat-sized '(La1i sxt_NatSized))
		(define (set-of ty) `(Lsyl sx_indSet ,ty))
		(define (num n) `(Lsyl natvNat ,n))
		(define (len ty) `(sylc list_lenTy ,ty ,nat-sized))

		# -- `bl_all_sizes`, `bl_lay` and `bl_blocks` at no block and at a first block

		(define (blocks l) `(sx_isList (sxt_BBlock) ,l))
		(define (sizes l) `(sx_isList (sxt_Sizes) ,l))
		(define (sets . xs) (map (λ (x) (list 'ws_isSet x)) xs))
		(define goals
			`((abg_blockCons (H R) (,(blocks '(sx_Cons H R))) (list_len (sx_Cons H R)))
				(abg_allNil () (,(blocks '(sx_Nil))) (bl_all_sizes (sx_Nil)))
				(abg_allCons (H R) (,(blocks '(sx_Cons H R))) (bl_all_sizes (sx_Cons H R)))
				(abg_layNil (N P K) (,(sizes '(sx_Nil)) ,@(sets 'N 'P 'K)) (bl_lay (sx_Nil) N P K))
				(abg_layCons (Z R N P K) (,(sizes '(sx_Cons Z R)) ,@(sets 'N 'P 'K)) (bl_lay (sx_Cons Z R) N P K))
				(abg_blocksNil (Z L P) (,(blocks '(sx_Nil)) ,@(sets 'Z 'L 'P)) (bl_blocks (sx_Nil) Z L P))
				(abg_blocksCons (H R Z Y L P) (,(blocks '(sx_Cons H R)) ,(sizes '(sx_Cons Z Y)) ,@(sets 'L 'P)) (bl_blocks (sx_Cons H R) (sx_Cons Z Y) L P))))
		(define shut '(bl_all_sizes bl_lay bl_blocks bl_sizes bl_code bl_enter bl_total ab_label ab_quad list_append list_len nat_add nat_inc))
		(generate F (λ (env mutation)
			(map (λ (r) (apply equation (append (list env r) (remove (λ (f) (eq? f (car (cadddr r)))) shut)))) goals)))

		# -- A block, its sizes and its code

		(def F abg_own ((H class)) class #"bl_sizes (sx_arg2 H) (bl_enter (sx_arg1 H))")
		(def F abg_text ((H L P class)) class #"bl_code (sx_arg2 H) (bl_enter (sx_arg1 H)) (abg_own H) L (nat_add P (bl_total (abg_own H)))")
		(theorem F abg_blockTy ((H class)) #"H e. sxt_BBlock -> sx_isBTerm (sx_arg2 H) /\ sx_isRegs (bl_enter (sx_arg1 H))"
			(let ((inv '(Lsyl anr (Lsyl sx_isBBlockInv sx_isBBlock_elE)))) `(iand ,(snd inv) (Lsyl bl_enterTy ,(fst inv)))))
		(define ownTy '(Lsyl (imp bl_sizesTy) abg_blockTy))
		(theorem F abg_ownTy ((H class)) #"H e. sxt_BBlock -> sx_isSizes (abg_own H)" ownTy)
		(theorem F abg_textIs ((H L P class))
			#"H e. sxt_BBlock /\ (sx_isLabels L /\ sx_isNat P) -> (sx_isList sxt_Nat (abg_text H L P) /\ (abs_lb L -> sx_isList abs_byte (abg_text H L P))) /\ natv (list_len (abg_text H L P)) = natv (bl_total (abg_own H))"
			(let* ((b '(Lsyl abg_blockTy anl)) (own '(Lsyl abg_ownTy anl)) (l (pth 'anr 'anl)) (q `(sylc nat_addTy ,(pth 'anr 'anr) (Lsyl bl_totalTy ,own)))
					(all `(iand (iand ,(fst b) (iand ,(snd b) ,own)) (iand (iand ,l ,q) (La1i abg_armsSame)))))
				`(iand (iand ,(mp* 'bl_codeTy (fst b) (snd b) own l q) (Lsyl abg_codeB ,all)) (Lsyl abg_codeLen ,all))))

		# -- The walk of `bl_lay` and of `bl_blocks` over the blocks X before the blocks D

		(theorem F abg_blocksAppCg ((A X Y D class))
			#"X = Y -> (list_append (list_append X A) D = list_append X (list_append A D) <-> list_append (list_append Y A) D = list_append Y (list_append A D))" '(:steps (by congr)))
		(define blocks-sized '(ax_mp sxt_BBlockSized sx_isListSized))
		(define (app-cons all h r d) `(Lsyl abs_appCons (iand (Lsyl ,blocks-sized ,all) (iand (Lsyl sxx_elSet ,h) (iand ,(set-of r) ,d)))))
		(define (app-ty a b) `(sxn_syl3 list_appendTy ,a ,b (La1i sxt_BBlockSized)))
		(theorem F abg_blocksApp ((A X D class))
			#"sx_isList sxt_BBlock A /\ sx_isList sxt_BBlock D -> sx_isList sxt_BBlock X -> list_append (list_append X A) D = list_append X (list_append A D)"
			(let* ((a (λ (p) `(Lsyl anl ,p))) (d (λ (p) (set-of `(Lsyl anr ,p)))) (g (up 3)) (h `(Lsyl sx_elOf ,(at 3 1))) (r (at 3 2)) (all `(sylc sx_isList_Cons ,h ,r)) (ra (app-ty r (a g))))
				(by-list 'abg_blocksAppCg
					(tr `(sylc list_appendEq (Lsyl abs_appNilT ,(set-of 'anl)) ,same) (sym `(Lsyl abs_appNilT ,(set-of (app-ty 'anl 'anr)))))
					(tr `(sylc list_appendEq ,(app-cons all h r (set-of (a g))) ,same) (app-cons `(sylc sx_isList_Cons ,h ,ra) h ra (d g))
						`(sylc sx_Cons_eq ,same ,(ih 'abg_blocksAppCg 3)) (sym (app-cons all h r (set-of (app-ty (a g) `(Lsyl anr ,g)))))))))

		(def F local abg_keeps ((J K N class) (dummy m set)) wff #"A. m (sx_isNat m /\ paLT (natv m) (natv N) -> ab_quad_at J m = ab_quad_at K m)")
		(theorem F abg_keepsIn ((J K N M Q class)) #"M = Q -> ((sx_isNat M /\ paLT (natv M) (natv N) -> ab_quad_at J M = ab_quad_at K M) <-> (sx_isNat Q /\ paLT (natv Q) (natv N) -> ab_quad_at J Q = ab_quad_at K Q))"
			'(:steps (by congr)))
		(theorem F abg_keepsAt ((J K N M class)) #"abg_keeps J K N /\ ws_isSet M -> sx_isNat M /\ paLT (natv M) (natv N) -> ab_quad_at J M = ab_quad_at K M" (inst 'abg_keepsIn))
		# from the number N, the address P and the labels K they go on with D from M, Q and J, after the octets Y
		(def F local abg_walked ((L D X N P K M Q J Y class)) wff
			(string-append #"((sx_isNat M /\ natv M = pAdd (natv N) (natv (list_len X))) /\ (sx_isNat Q /\ natv Q = pAdd (natv P) (natv (list_len Y)))) /\ "
				#"(((sx_isLabels J /\ (abs_lb K -> abs_lb J)) /\ abg_keeps J K N) /\ ((sx_isList sxt_Nat Y /\ (abs_lb L -> sx_isList abs_byte Y)) /\ "
				#"(bl_lay (bl_all_sizes (list_append X D)) N P K = bl_lay (bl_all_sizes D) M Q J /\ "
				"bl_blocks (list_append X D) (bl_all_sizes (list_append X D)) L P = list_append Y (bl_blocks D (bl_all_sizes D) L Q))))"))
		(define tuple '("(ws_fst s)" "(ws_fst (ws_snd s))" "(ws_fst (ws_snd (ws_snd s)))" "(ws_snd (ws_snd (ws_snd s)))"))
		(define (walked-at . ends) (string-append "abg_walked L D X N P K" (fold string-append "" (map (λ (e) (string-append " " e)) ends))))
		(def F local abg_goes ((L D X N P K class) (dummy s set)) wff (string-append "E. s " (apply walked-at tuple)))
		(theorem F abg_walkedCg ((L D X N P K M Q J Y A B C E class))
			#"(M = A /\ Q = B) /\ (J = C /\ Y = E) -> (abg_walked L D X N P K M Q J Y <-> abg_walked L D X N P K A B C E)" '(:steps (by congr)))
		(theorem F abg_goesI ((L D X N P K M Q J Y class)) #"abg_walked L D X N P K M Q J Y -> abg_goes L D X N P K"
			(let* ((ends (list (pth 'anl 'anl 'anl) (pth 'anl 'anr 'anl) (pth 'anr 'anl 'anl 'anl) (pth 'anr 'anr 'anl 'anl)))
					(tail (λ (n) (let loop ((n n)) (if (= n 0) 'Lid (tr `(Lsyl ws_sndEq ,(loop (- n 1))) '(La1i ws_sndPr)))))) (head (λ (n) (tr `(Lsyl ws_fstEq ,(tail n)) '(La1i ws_fstPr)))))
				`(sylc (!! abs_spExI s (Lsyl abg_walkedCg (iand (iand ,(head 0) ,(head 1)) (iand ,(head 2) ,(tail 3)))))
					(sylc ws_prSet ,(set-of (car ends)) (sylc ws_prSet ,(set-of (cadr ends)) (sylc ws_prSet ,(set-of (caddr ends)) ,(set-of (cadddr ends))))) Lid)))
		(def F local abg_goesTy ((L D X N P K class)) wff #"sx_isNat N /\ (sx_isNat P /\ sx_isLabels K) -> abg_goes L D X N P K")
		(def F local abg_goesAll ((L D X class) (dummy q set)) wff #"A. q abg_goesTy L D X (ws_fst q) (ws_fst (ws_snd q)) (ws_snd (ws_snd q))")
		(theorem F abg_goesCg ((L D X N P K A B C class)) #"N = A /\ (P = B /\ K = C) -> (abg_goesTy L D X N P K <-> abg_goesTy L D X A B C)" '(:steps (by congr)))
		(theorem F abg_goesCgX ((L D X Y class)) #"X = Y -> (abg_goesAll L D X <-> abg_goesAll L D Y)" '(:steps (by congr)))
		(theorem F abg_goesCgQ ((L D X Q R class))
			#"Q = R -> (abg_goesTy L D X (ws_fst Q) (ws_fst (ws_snd Q)) (ws_snd (ws_snd Q)) <-> abg_goesTy L D X (ws_fst R) (ws_fst (ws_snd R)) (ws_snd (ws_snd R)))" '(:steps (by congr)))
		(theorem F abg_goesAtQ ((L D X Q class)) #"abg_goesAll L D X /\ ws_isSet Q -> abg_goesTy L D X (ws_fst Q) (ws_fst (ws_snd Q)) (ws_snd (ws_snd Q))" (inst 'abg_goesCgQ))
		(theorem F abg_goesAt ((L D X N P K class)) #"abg_goesAll L D X /\ (sx_isNat N /\ (sx_isNat P /\ sx_isLabels K)) -> abg_goes L D X N P K"
			(let ((snd-of (λ (f g) `(mEqTr (ax_mp ws_sndPr ,f) ,g))))
				`(Lmpd anr (mpbid (La1i (ax_mp (iani ws_fstPr (iani ,(snd-of 'ws_fstEq 'ws_fstPr) ,(snd-of 'ws_sndEq 'ws_sndPr))) abg_goesCg))
					(Lsyl abg_goesAtQ (iand anl (sylc ws_prSet ,(set-of (pth 'anr 'anl)) (sylc ws_prSet ,(set-of (pth 'anr 'anr 'anl)) ,(set-of (pth 'anr 'anr 'anr))))))))))

		(theorem F abg_walkNil ((L D N P K class))
			#"(sx_isList sxt_BBlock D /\ sx_isLabels L) /\ (sx_isNat N /\ (sx_isNat P /\ sx_isLabels K)) -> abg_walked L D sx_Nil N P K N P K sx_Nil"
			(let* ((d (pth 'anl 'anl)) (n (pth 'anr 'anl)) (p (pth 'anr 'anr 'anl)) (k (pth 'anr 'anr 'anr)) (none `(Lsyl abs_appNilT ,(set-of d))) (sizes `(Lsyl bl_all_sizesEq ,none))
					(plus (λ (x) (sym (tr '(Lsyl Taddeq2 (La1i abg_lenNil)) `(Dadd02 ,(num x)))))))
				`(iand (iand (iand ,n ,(plus n)) (iand ,p ,(plus p)))
					(iand (iand (iand ,k (La1i id)) (!! iald m (exp ,same))) (iand (iand ,nil-t (La1i (a1i sx_isList_Nil)))
						(iand ,(mp* 'bl_layEq sizes same same same)
							,(tr (mp* 'bl_blocksEq none sizes same same) (sym `(Lsyl abs_appNilT ,(set-of (mp* 'bl_blocksTy d `(Lsyl bl_all_sizesTy ,d) (pth 'anl 'anr) p)))))))))))
		(theorem F abg_walkStep ((L D H R N P K M Q J Y class))
			(string-append #"(((sx_isList sxt_BBlock D /\ sx_isLabels L) /\ (H e. sxt_BBlock /\ sx_isList sxt_BBlock R)) /\ (sx_isNat N /\ (sx_isNat P /\ sx_isLabels K))) /\ "
				"abg_walked L D R (nat_inc N) (nat_add P (bl_total (abg_own H))) (ab_label K N (ab_quad P)) M Q J Y -> abg_walked L D (sx_Cons H R) N P K M Q J (list_append (abg_text H L P) Y)")
			(let* ((d (pth 'anl 'anl 'anl 'anl)) (l (pth 'anl 'anl 'anl 'anr)) (h (pth 'anl 'anl 'anr 'anl)) (r (pth 'anl 'anl 'anr 'anr)) (n (pth 'anl 'anr 'anl)) (p (pth 'anl 'anr 'anr 'anl)) (k (pth 'anl 'anr 'anr 'anr))
					(in (λ (p) `(Lsyl ,p anl))) (inc `(Lsyl sxa_incV ,n)) (all `(sylc sx_isList_Cons ,h ,r)) (r-len `(sylc list_lenTy ,r (La1i sxt_BBlockSized)))
					(own `(Lsyl abg_ownTy ,h)) (total `(Lsyl bl_totalTy ,own)) (text `(Lsyl abg_textIs (iand ,h (iand ,l ,p)))) (text-ty (fst (fst text))) (y-ty (pth 'anr 'anr 'anr 'anl 'anl)) (y-len `(Lsyl natvNat ,(len y-ty)))
					(number (tr (pth 'anr 'anl 'anl 'anr) `(Lsyl Taddeq1 ,inc) `(DaddS1 ,(num n) ,(num r-len))
						(sym (tr `(Lsyl Taddeq2 ,(tr `(Lsyl natvEq (Lsyl abg_blockCons ,all)) `(Lsyl sxa_incV ,r-len))) `(DaddS2 ,(num n) ,(num r-len))))))
					(address (tr (pth 'anr 'anl 'anr 'anr) `(Lsyl Taddeq1 (sylc sxa_addV ,p ,total)) `(Daddass ,(num p) ,(num total) ,y-len)
						(sym `(Lsyl Taddeq2 ,(tr `(sylc abs_lenAppV ,text-ty ,y-ty) `(Lsyl Taddeq1 ,(snd text)))))))
					(labels `(exp (Lmpd ,(mp* 'abs_lbLabel (in k) 'anr (in n) (in `(Lsyl abs_quadQb ,p))) ,(in (pth 'anr 'anr 'anl 'anl 'anr)))))
					# in /\ (sx_isNat m /\ paLT (natv m) (natv N))
					(m-nat (pth 'anr 'anl)) (m-num (num m-nat)) (below (pth 'anr 'anr))
					(ne `(mtd (Lsyl ordIrrefl ,m-num) (exp (mpbird (Lsyl ordLtCongR (Lsyl natvEq anr)) (Lsyl ,below anl)))))
					(keeps `(!! iald m (exp ,(tr `(Lmpd (iand ,m-nat (mpbird (Lsyl ordLtCongR ,(in inc)) ,(mp* 'ordTrans m-num below `(Lsyl ordLtSuccSelf ,(in (num n))))))
							(Lsyl abg_keepsAt (iand ,(in (pth 'anr 'anr 'anl 'anr)) (La1i ws_setSet))))
						(mp* 'abs_atLabelNe (in k) (in n) m-nat (in `(Lsyl ab_quadTy ,p)) ne)))))
					(joined (app-cons all h r (set-of d))) (joined-ty (app-ty r d)) (all-ty `(sylc sx_isList_Cons ,h ,joined-ty))
					(sizes (tr `(Lsyl bl_all_sizesEq ,joined) `(Lsyl abg_allCons ,all-ty))) (sizes-ty `(sylc sx_isList_Cons (Lsyl sx_isSizes_el ,own) (Lsyl bl_all_sizesTy ,joined-ty)))
					(go (pth 'anr 'anr 'anr 'anr)) (rest-ty (mp* 'bl_blocksTy d `(Lsyl bl_all_sizesTy ,d) l (pth 'anr 'anl 'anr 'anl))))
				`(iand (iand (iand ,(pth 'anr 'anl 'anl 'anl) ,number) (iand ,(pth 'anr 'anl 'anr 'anl) ,address))
					(iand (iand (iand ,(pth 'anr 'anr 'anl 'anl 'anl) ,labels) ,keeps)
						(iand (iand (sxn_syl3 list_appendTy ,text-ty ,y-ty ,nat-sized)
								(exp (sxn_syl3 list_appendTy (Lmpd anr ,(in (snd (fst text)))) (Lmpd anr ,(in (pth 'anr 'anr 'anr 'anl 'anr))) (La1i abs_byteSized))))
							(iand ,(tr (mp* 'bl_layEq sizes same same same) (mp* 'abg_layCons sizes-ty (set-of n) (set-of p) (set-of k)) (fst go))
								,(tr (mp* 'bl_blocksEq joined sizes same same) (mp* 'abg_blocksCons all-ty sizes-ty (set-of l) (set-of p)) `(sylc list_appendEq ,same ,(snd go))
									(sym (mp* 'abs_appAss text-ty y-ty (set-of rest-ty))))))))))
		(theorem F abg_walkCons ((L D H R N P K class))
			#"((sx_isList sxt_BBlock D /\ sx_isLabels L) /\ (H e. sxt_BBlock /\ sx_isList sxt_BBlock R)) /\ (abg_goesAll L D R /\ (sx_isNat N /\ (sx_isNat P /\ sx_isLabels K))) -> abg_goes L D (sx_Cons H R) N P K"
			(let* ((n (pth 'anr 'anr 'anl)) (p (pth 'anr 'anr 'anr 'anl)) (k (pth 'anr 'anr 'anr 'anr)) (total `(Lsyl bl_totalTy (Lsyl abg_ownTy ,(pth 'anl 'anr 'anl)))))
				`(Lmpd (Lsyl abg_goesAt (iand ,(pth 'anr 'anl) (iand (Lsyl nat_incTy ,n) (iand (sylc nat_addTy ,p ,total) (sxn_syl3 ab_labelTy ,k ,n (Lsyl ab_quadTy ,p))))))
					(!! abs_lfExl s (exp (Lsyl abg_goesI (Lsyl abg_walkStep (iand (Lsyl (iand anl ,(pth 'anr 'anr)) anl) anr))))))))
		(theorem F abg_walkAll ((L D X class)) #"sx_isList sxt_BBlock D /\ sx_isLabels L -> sx_isList sxt_BBlock X -> abg_goesAll L D X"
			(by-list 'abg_goesCgX '(!! iald q (exp (Lsyl abg_goesI abg_walkNil)))
				`(!! iald q (exp (Lsyl abg_walkCons (iand (Lsyl (iand ,(up 3) (iand (Lsyl sx_elOf ,(at 3 1)) ,(at 3 2))) anl) (iand (Lsyl ,(ih 'abg_goesCgX 3) anl) anr)))))))
		(theorem F abg_walk ((L D X N P K class))
			#"((sx_isList sxt_BBlock D /\ sx_isLabels L) /\ sx_isList sxt_BBlock X) /\ (sx_isNat N /\ (sx_isNat P /\ sx_isLabels K)) -> abg_goes L D X N P K"
			'(Lsyl abg_goesAt (iand (Lsyl (imp abg_walkAll) anl) anr)))
))
