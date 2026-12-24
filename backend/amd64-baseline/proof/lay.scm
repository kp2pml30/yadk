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
		# the labels J have at M an address below Q; and so at each number below M, if it is not below N
		(def F local abg_under ((J M Q class) (dummy r set)) wff #"E. r ((sx_isNat r /\ ab_quad_at J M = ab_quad r) /\ paLT (natv r) (natv Q))")
		(theorem F abg_underCg ((J I M N Q class)) #"ab_quad_at J M = ab_quad_at I N -> (abg_under J M Q <-> abg_under I N Q)" '(!! exeqd r (aneq1d (aneq2d Teqeq1))))
		(theorem F abg_underR ((J M Q R S class)) #"R = S -> ((sx_isNat R /\ ab_quad_at J M = ab_quad R) /\ paLT (natv R) (natv Q) <-> (sx_isNat S /\ ab_quad_at J M = ab_quad S) /\ paLT (natv S) (natv Q))"
			'(:steps (by congr)))
		(theorem F abg_underI ((J M Q R class)) #"(sx_isNat R /\ ab_quad_at J M = ab_quad R) /\ paLT (natv R) (natv Q) -> abg_under J M Q"
			`(sylc (!! abs_spExI r abg_underR) ,(set-of (pth 'anl 'anl)) Lid))
		(def F local abg_rises ((J N M Q class) (dummy m set)) wff #"A. m (sx_isNat m /\ paLT (natv m) (natv M) -> paLT (natv m) (natv N) \/ abg_under J m Q)")
		(theorem F abg_risesIn ((J N M Q A B class))
			#"A = B -> ((sx_isNat A /\ paLT (natv A) (natv M) -> paLT (natv A) (natv N) \/ abg_under J A Q) <-> (sx_isNat B /\ paLT (natv B) (natv M) -> paLT (natv B) (natv N) \/ abg_under J B Q))"
			'(:steps (by congr)))
		(theorem F abg_risesAt ((J N M Q A class)) #"abg_rises J N M Q /\ ws_isSet A -> sx_isNat A /\ paLT (natv A) (natv M) -> paLT (natv A) (natv N) \/ abg_under J A Q" (inst 'abg_risesIn))
		(theorem F abg_ltNe ((M N class)) #"sx_isNat M /\ paLT (natv M) (natv N) -> ~ M = N"
			`(mtd (Lsyl ordIrrefl ,(num 'anl)) (exp (mpbird (Lsyl ordLtCongR (Lsyl natvEq anr)) (Lsyl anr anl)))))
		(theorem F abg_ltInc ((M N class)) #"(sx_isNat M /\ sx_isNat N) /\ paLT (natv M) (natv N) -> paLT (natv M) (natv (nat_inc N))"
			`(mpbird (Lsyl ordLtCongR (Lsyl sxa_incV ,(pth 'anl 'anr))) ,(mp* 'ordTrans (num (pth 'anl 'anl)) 'anr `(Lsyl ordLtSuccSelf ,(num (pth 'anl 'anr))))))
		(theorem F abg_ltMs ((A B class)) #"(pNat A /\ pNat B) /\ paLT A (ms B) -> paLT A B \/ A = B"
			`(Lmpd (sylc ordSuccBound ,(pth 'anl 'anl) anr) (eord (exp (Lsyl orr (mpbid (Lsyl (imp pPeano2) (Lsyl anl anl)) anr))) (exp (Lsyl orl (mpbid (Lsyl (imp ordSucc) (Lsyl anl anl)) anr))))))
		(theorem F abg_incLt ((M N class)) #"(sx_isNat M /\ sx_isNat N) /\ paLT (natv M) (natv (nat_inc N)) -> paLT (natv M) (natv N) \/ M = N"
			`(Lmpd (Lsyl abg_ltMs (iand (iand ,(num (pth 'anl 'anl)) ,(num (pth 'anl 'anr))) (mpbid (Lsyl ordLtCongR (Lsyl sxa_incV ,(pth 'anl 'anr))) anr)))
				(eord (a1i orl) (exp (Lsyl orr (sxn_syl3 natvInj ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr) anr))))))
		# from the number N, the address P and the labels K they go on with D from M, Q and J, after the octets Y
		(def F local abg_walked ((L D X N P K M Q J Y class)) wff
			(string-append #"((sx_isNat M /\ natv M = pAdd (natv N) (natv (list_len X))) /\ (sx_isNat Q /\ natv Q = pAdd (natv P) (natv (list_len Y)))) /\ "
				#"(((sx_isLabels J /\ (abs_lb K -> abs_lb J)) /\ (abg_keeps J K N /\ abg_rises J N M Q)) /\ ((sx_isList sxt_Nat Y /\ (abs_lb L -> sx_isList abs_byte Y)) /\ "
				#"(bl_lay (bl_all_sizes (list_append X D)) N P K = bl_lay (bl_all_sizes D) M Q J /\ "
				"bl_blocks (list_append X D) (bl_all_sizes (list_append X D)) L P = list_append Y (bl_blocks D (bl_all_sizes D) L Q))))"))
		(define tuple '("(ws_fst s)" "(ws_fst (ws_snd s))" "(ws_fst (ws_snd (ws_snd s)))" "(ws_snd (ws_snd (ws_snd s)))"))
		# P A B C D -> E. s P at `tuple`, from the congruence CG of P in all 4 and their types
		(define (pack cg . types)
			(let* ((tail (λ (n) (let loop ((n n)) (if (= n 0) 'Lid (tr `(Lsyl ws_sndEq ,(loop (- n 1))) '(La1i ws_sndPr)))))) (head (λ (n) (tr `(Lsyl ws_fstEq ,(tail n)) '(La1i ws_fstPr))))
					(sets (map set-of types)))
				`(sylc (!! abs_spExI s (Lsyl ,cg (iand (iand ,(head 0) ,(head 1)) (iand ,(head 2) ,(tail 3)))))
					(sylc ws_prSet ,(car sets) (sylc ws_prSet ,(cadr sets) (sylc ws_prSet ,(caddr sets) ,(cadddr sets)))) Lid)))
		(define (walked-at . ends) (string-append "abg_walked L D X N P K" (fold string-append "" (map (λ (e) (string-append " " e)) ends))))
		(def F local abg_goes ((L D X N P K class) (dummy s set)) wff (string-append "E. s " (apply walked-at tuple)))
		(theorem F abg_walkedCg ((L D X N P K M Q J Y A B C E class))
			#"(M = A /\ Q = B) /\ (J = C /\ Y = E) -> (abg_walked L D X N P K M Q J Y <-> abg_walked L D X N P K A B C E)" '(:steps (by congr)))
		(theorem F abg_goesI ((L D X N P K M Q J Y class)) #"abg_walked L D X N P K M Q J Y -> abg_goes L D X N P K"
			(pack 'abg_walkedCg (pth 'anl 'anl 'anl) (pth 'anl 'anr 'anl) (pth 'anr 'anl 'anl 'anl) (pth 'anr 'anr 'anl 'anl)))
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
					(iand (iand (iand ,k (La1i id)) (iand (!! iald m (exp ,same)) (!! iald m (exp (Lsyl orl ,(pth 'anr 'anr)))))) (iand (iand ,nil-t (La1i (a1i sx_isList_Nil)))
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
					(sum (tr (pth 'anr 'anl 'anr 'anr) `(Lsyl Taddeq1 (sylc sxa_addV ,p ,total)) `(Daddass ,(num p) ,(num total) ,y-len)))
					(address (tr sum (sym `(Lsyl Taddeq2 ,(tr `(sylc abs_lenAppV ,text-ty ,y-ty) `(Lsyl Taddeq1 ,(snd text)))))))
					(labels `(exp (Lmpd ,(mp* 'abs_lbLabel (in k) 'anr (in n) (in `(Lsyl abs_quadQb ,p))) ,(in (pth 'anr 'anr 'anl 'anl 'anr)))))
					# in /\ (sx_isNat m /\ paLT (natv m) (natv N))
					(m-nat (pth 'anr 'anl)) (keeps-at (λ (m lt) `(Lmpd (iand ,m ,lt) (Lsyl abg_keepsAt (iand ,(in (pth 'anr 'anr 'anl 'anr 'anl)) ,(set-of m)))))) (quad `(Lsyl ab_quadTy ,p))
					(keeps `(!! iald m (exp ,(tr (keeps-at m-nat `(Lsyl abg_ltInc (iand (iand ,m-nat ,(in n)) ,(pth 'anr 'anr)))) (mp* 'abs_atLabelNe (in k) (in n) m-nat (in quad) '(Lsyl abg_ltNe anr))))))
					# the block's own label: at N is P, which is below Q as its code is not empty
					(own-at (tr (keeps-at (in n) `(mpbird (Lsyl ordLtCongR ,(in inc)) (Lsyl ordLtSuccSelf ,(in (num n))))) (in (mp* 'abs_atLabel k n quad))))
					(some `(sylc ordNonzero ,(num total) (Lsyl abg_sizeSome (Lsyl abg_blockTy ,h)))) (climbs `(mpbird (Lsyl ordLtCongR ,sum) ,(mp* 'abs_lfLt1 (num p) (num total) y-len some)))
					(rises `(!! iald m (exp (Lmpd (Lmpd anr (Lsyl abg_risesAt (iand ,(in (pth 'anr 'anr 'anl 'anr 'anr)) (La1i ws_setSet)))) (eord
						(exp (Lmpd (Lsyl abg_incLt (iand (iand (Lsyl ,m-nat anl) ,(in (in n))) anr)) (eord (a1i orl) (exp (Lsyl orr (mpbird (Lsyl abg_underCg (sylc ab_quad_atEq ,same anr))
							,(in (in `(Lsyl abg_underI (iand (iand ,(in p) ,own-at) ,(in climbs)))))))))))
						(a1i orr))))))
					(joined (app-cons all h r (set-of d))) (joined-ty (app-ty r d)) (all-ty `(sylc sx_isList_Cons ,h ,joined-ty))
					(sizes (tr `(Lsyl bl_all_sizesEq ,joined) `(Lsyl abg_allCons ,all-ty))) (sizes-ty `(sylc sx_isList_Cons (Lsyl sx_isSizes_el ,own) (Lsyl bl_all_sizesTy ,joined-ty)))
					(go (pth 'anr 'anr 'anr 'anr)) (rest-ty (mp* 'bl_blocksTy d `(Lsyl bl_all_sizesTy ,d) l (pth 'anr 'anl 'anr 'anl))))
				`(iand (iand (iand ,(pth 'anr 'anl 'anl 'anl) ,number) (iand ,(pth 'anr 'anl 'anr 'anl) ,address))
					(iand (iand (iand ,(pth 'anr 'anr 'anl 'anl 'anl) ,labels) (iand ,keeps ,rises))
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

		# -- What the layout puts for the block H behind the blocks A of B: its label, its address and its code

		(theorem F abg_appNilCg ((X Y class)) #"X = Y -> (list_append X sx_Nil = X <-> list_append Y sx_Nil = Y)" '(:steps (by congr)))
		(theorem F abg_appNil ((T X class)) #"sxx_allSized T -> sx_isList T X -> list_append X sx_Nil = X"
			(let ((h `(Lsyl sx_elOf ,(at 3 1))) (nil '(La1i sx_Nil_set)))
				(by-list 'abg_appNilCg `(Lsyl abs_appNilT ,nil)
					(tr `(Lsyl abs_appCons (iand (Lmpd (sylc sx_isList_Cons ,h ,(at 3 2)) (Lsyl sx_isListSized ,(up 3))) (iand (Lsyl sxx_elSet ,h) (iand ,(set-of (at 3 2)) ,nil))))
						`(sylc sx_Cons_eq ,same ,(ih 'abg_appNilCg 3))))))
		# the number M of H, its address Q, the octets X before its code and Y after it
		(def F local abg_put ((L B I H N P K M Q X Y class)) wff
			(string-append #"((sx_isNat M /\ natv M = pAdd (natv N) I) /\ (sx_isNat Q /\ natv Q = pAdd (natv P) (natv (list_len X)))) /\ "
				#"(((ab_quad_at (sx_arg2 (bl_lay (bl_all_sizes B) N P K)) M = ab_quad Q /\ abg_rises (sx_arg2 (bl_lay (bl_all_sizes B) N P K)) N M Q) /\ "
					#"natv (sx_arg1 (bl_lay (bl_all_sizes B) N P K)) = pAdd (pAdd (natv Q) (natv (bl_total (abg_own H)))) (natv (list_len Y))) /\ "
				#"(((sx_isList sxt_Nat X /\ sx_isList sxt_Nat Y) /\ (abs_lb L -> sx_isList abs_byte X /\ sx_isList abs_byte Y)) /\ "
				"bl_blocks B (bl_all_sizes B) L P = list_append X (list_append (abg_text H L Q) Y)))"))
		(theorem F abg_putCg ((L B I H N P K M Q X Y D E G J class))
			#"(M = D /\ Q = E) /\ (X = G /\ Y = J) -> (abg_put L B I H N P K M Q X Y <-> abg_put L B I H N P K D E G J)" '(:steps (by congr)))
		(def F local abg_puts ((L B I H N P K class) (dummy s set)) wff (string-append "E. s abg_put L B I H N P K" (fold string-append "" (map (λ (e) (string-append " " e)) tuple))))
		(theorem F abg_putsCg ((L B C I J H N P K class)) #"B = C /\ I = J -> (abg_puts L B I H N P K <-> abg_puts L C J H N P K)" '(:steps (by congr)))
		(theorem F abg_putsI ((L B I H N P K M Q X Y class)) #"abg_put L B I H N P K M Q X Y -> abg_puts L B I H N P K"
			(pack 'abg_putCg (pth 'anl 'anl 'anl) (pth 'anl 'anr 'anl) (pth 'anr 'anr 'anl 'anl 'anl) (pth 'anr 'anr 'anl 'anl 'anr)))
		(theorem F abg_putStep ((L A H C N P K M Q J X R S V Y class))
			(string-append #"(((sx_isList sxt_BBlock A /\ sx_isList sxt_BBlock C) /\ (H e. sxt_BBlock /\ sx_isLabels L)) /\ abg_walked L (sx_Cons H C) A N P K M Q J X) /\ "
				#"abg_walked L sx_Nil C (nat_inc M) (nat_add Q (bl_total (abg_own H))) (ab_label J M (ab_quad Q)) R S V Y -> abg_put L (list_append A (sx_Cons H C)) (natv (list_len A)) H N P K M Q X Y")
			(let* ((c (pth 'anl 'anl 'anl 'anr)) (h (pth 'anl 'anl 'anr 'anl)) (l (pth 'anl 'anl 'anr 'anr)) (one (λ steps (apply pth (append '(anl anr) steps)))) (two (λ steps (apply pth (cons 'anr steps))))
					(m (one 'anl 'anl 'anl)) (q (one 'anl 'anr 'anl)) (j (one 'anr 'anl 'anl 'anl)) (all `(sylc sx_isList_Cons ,h ,c)) (total `(Lsyl bl_totalTy (Lsyl abg_ownTy ,h))) (quad `(Lsyl ab_quadTy ,q))
					(next (list `(Lsyl nat_incTy ,m) `(sylc nat_addTy ,q ,total) `(sxn_syl3 ab_labelTy ,j ,m ,quad)))
					(r (two 'anl 'anl 'anl)) (s (two 'anl 'anr 'anl)) (v (two 'anr 'anl 'anl 'anl)) (x-ty (one 'anr 'anr 'anl 'anl)) (y-ty (two 'anr 'anr 'anl 'anl))
					(end (sym `(Lsyl (ax_mp sxt_BBlockSized abg_appNil) ,c))) (none (λ (lemma . sets) (apply mp* (append (list lemma nil-t) sets)))) (no-sizes '(La1i (ax_mp sx_isList_Nil abg_allNil)))
					(sizes `(Lsyl abg_allCons ,all)) (sizes-ty `(sylc sx_isList_Cons (Lsyl sx_isSizes_el (Lsyl abg_ownTy ,h)) (Lsyl bl_all_sizesTy ,c)))
					(laid (tr (one 'anr 'anr 'anr 'anl) (mp* 'bl_layEq sizes same same same) (mp* 'abg_layCons sizes-ty (set-of m) (set-of q) (set-of j)) (mp* 'bl_layEq `(Lsyl bl_all_sizesEq ,end) same same same)
						(two 'anr 'anr 'anr 'anl) (mp* 'bl_layEq no-sizes same same same) (none 'abg_layNil (set-of r) (set-of s) (set-of v))))
					(labels (tr `(Lsyl sxx_arg2Eq ,laid) '(La1i sx_arg2Node)))
					(kept `(Lmpd (iand ,m (mpbird (Lsyl ordLtCongR (Lsyl sxa_incV ,m)) (Lsyl ordLtSuccSelf ,(num m)))) (Lsyl abg_keepsAt (iand ,(two 'anr 'anl 'anr 'anl) ,(set-of m)))))
					(in (λ (p) `(Lsyl ,p anl))) (i (pth 'anr 'anl))
					(as-was (tr `(sylc ab_quad_atEq ,(in labels) ,same) `(Lmpd (iand ,i (Lsyl abg_ltInc (iand (iand ,i ,(in m)) ,(pth 'anr 'anr)))) (Lsyl abg_keepsAt (iand ,(in (two 'anr 'anl 'anr 'anl)) ,(set-of i))))
						(mp* 'abs_atLabelNe (in j) (in m) i (in quad) '(Lsyl abg_ltNe anr))))
					(rises `(!! iald m (exp (Lmpd (Lmpd anr (Lsyl abg_risesAt (iand ,(in (one 'anr 'anl 'anr 'anr)) (La1i ws_setSet)))) (eord (a1i orl) (exp (Lsyl orr (mpbird (Lsyl abg_underCg ,(in as-was)) anr))))))))
					(rest (tr (mp* 'bl_blocksEq end `(Lsyl bl_all_sizesEq ,end) same same) (two 'anr 'anr 'anr 'anr)
						`(sylc list_appendEq ,same ,(none 'abg_blocksNil '(La1i (ax_mp sx_Nil_set bl_all_sizesSet)) (set-of l) (set-of s))) `(Lsyl (ax_mp sxt_NatSized abg_appNil) ,y-ty))))
				`(iand ,(one 'anl)
					(iand (iand (iand ,(tr `(sylc ab_quad_atEq ,labels ,same) kept (mp* 'abs_atLabel j m quad)) ,rises)
							,(tr `(Lsyl natvEq ,(tr `(Lsyl sxx_arg1Eq ,laid) '(La1i sx_arg1Node))) (two 'anl 'anr 'anr) `(Lsyl Taddeq1 (sylc sxa_addV ,q ,total))))
						(iand (iand (iand ,x-ty ,y-ty) (exp (iand (Lmpd anr (Lsyl ,(one 'anr 'anr 'anl 'anr) anl)) (Lmpd anr (Lsyl ,(two 'anr 'anr 'anl 'anr) anl)))))
							,(tr (one 'anr 'anr 'anr 'anr) `(sylc list_appendEq ,same ,(tr (mp* 'bl_blocksEq same sizes same same) (mp* 'abg_blocksCons all sizes-ty (set-of l) (set-of q))
								`(sylc list_appendEq ,same ,rest)))))))))
		(theorem F abg_putAt ((L A H C N P K class))
			#"((sx_isList sxt_BBlock A /\ sx_isList sxt_BBlock C) /\ (H e. sxt_BBlock /\ sx_isLabels L)) /\ (sx_isNat N /\ (sx_isNat P /\ sx_isLabels K)) -> abg_puts L (list_append A (sx_Cons H C)) (natv (list_len A)) H N P K"
			(let* ((a (pth 'anl 'anl 'anl)) (c (pth 'anl 'anl 'anr)) (h (pth 'anl 'anr 'anl)) (l (pth 'anl 'anr 'anr)) (in (λ (p) `(Lsyl ,p anl)))
					(m (pth 'anr 'anl 'anl 'anl)) (q (pth 'anr 'anl 'anr 'anl)) (j (pth 'anr 'anr 'anl 'anl 'anl)) (total `(Lsyl bl_totalTy (Lsyl abg_ownTy ,(in h)))))
				`(Lmpd (Lsyl abg_walk (iand (iand (iand (sylc sx_isList_Cons ,h ,c) ,l) ,a) anr))
					(!! abs_lfExl s (exp (Lmpd
						(Lsyl abg_walk (iand (iand (iand ,nil-t ,(in l)) ,(in c)) (iand (Lsyl nat_incTy ,m) (iand (sylc nat_addTy ,q ,total) (sxn_syl3 ab_labelTy ,j ,m (Lsyl ab_quadTy ,q))))))
						(!! abs_lfExl t (exp (Lsyl abg_putsI (Lsyl abg_putStep (iand (Lsyl (iand (Lsyl anl anl) anr) anl) anr)))))))))))
		(theorem F abg_elemPut ((L B N P K class) (bound i set) (h set))
			#"((sx_isList sxt_BBlock B /\ sx_isLabels L) /\ (sx_isNat N /\ (sx_isNat P /\ sx_isLabels K))) /\ pr i h e. sxd_elems B -> abg_puts L B i h N P K"
			(let ((b (pth 'anl 'anl 'anl)) (in (λ (p) `(Lsyl ,p anl))))
				`(Lmpd (Lsyl (imp (!! abs_splitAt i a c)) (iand ,b anr)) (!! abs_lfExl a (!! abs_lfExl c (exp (mpbird (Lsyl abg_putsCg (iand ,(pth 'anr 'anl 'anl) (Lsyl Teqcom ,(pth 'anr 'anl 'anr))))
					(Lsyl abg_putAt (iand (iand ,(pth 'anr 'anr) (iand ,(in `(Lsyl (imp (!! abs_elTy i)) (iand ,b anr))) ,(pth 'anl 'anl 'anl 'anr))) ,(pth 'anl 'anl 'anr))))))))))

		# -- 1 element at a number

		(theorem F abg_lenAppCg ((A X Y class))
			#"X = Y -> (natv (list_len (list_append X A)) = pAdd (natv (list_len X)) (natv (list_len A)) <-> natv (list_len (list_append Y A)) = pAdd (natv (list_len Y)) (natv (list_len A)))" '(:steps (by congr)))
		(define (blocks-len ty) `(sylc list_lenTy ,ty (La1i sxt_BBlockSized)))
		(define (cons-len all r) (tr `(Lsyl natvEq (Lsyl abg_blockCons ,all)) `(Lsyl sxa_incV ,(blocks-len r))))
		(theorem F abg_lenApp ((A X class)) #"sx_isList sxt_BBlock A -> sx_isList sxt_BBlock X -> natv (list_len (list_append X A)) = pAdd (natv (list_len X)) (natv (list_len A))"
			(let* ((a (up 3)) (h `(Lsyl sx_elOf ,(at 3 1))) (r (at 3 2)) (all `(sylc sx_isList_Cons ,h ,r)) (ra (app-ty r a)) (n (λ (t) (num (blocks-len t)))))
				(by-list 'abg_lenAppCg
					(tr `(Lsyl natvEq (Lsyl list_lenEq (Lsyl abs_appNilT ,(set-of 'Lid)))) (sym (tr '(Lsyl Taddeq1 (La1i abg_lenNil)) `(Dadd01 ,(n 'Lid)))))
					(tr `(Lsyl natvEq (Lsyl list_lenEq ,(app-cons all h r (set-of a)))) (cons-len `(sylc sx_isList_Cons ,h ,ra) ra) `(Lsyl Tsuceq ,(ih 'abg_lenAppCg 3))
						(sym (tr `(Lsyl Taddeq1 ,(cons-len all r)) `(DaddS1 ,(n r) ,(n a))))))))
		(theorem F abg_noMore ((A B class)) #"pNat A /\ pNat B -> ~ A = pAdd A (ms B)" (proof (by lia)))
		(theorem F abg_longer ((A H X class)) #"sx_isList sxt_BBlock A /\ (H e. sxt_BBlock /\ sx_isList sxt_BBlock X) -> ~ natv (list_len A) = natv (list_len (list_append A (sx_Cons H X)))"
			(let ((all `(Lsyl (imp sx_isList_Cons) anr)) (x (pth 'anr 'anr)))
				`(mtbird (Lsyl Teqeq2 ,(tr `(sylc abg_lenApp ,all anl) `(Lsyl Taddeq2 ,(cons-len all x)))) (Lsyl abg_noMore (iand ,(num (blocks-len 'anl)) ,(num (blocks-len x)))))))
		(theorem F abg_elemOne ((B class) (bound i set) (g h set)) #"sx_isList sxt_BBlock B /\ (pr i g e. sxd_elems B /\ pr i h e. sxd_elems B) -> g = h"
			(let* ((split (λ (side . names) `(Lsyl (imp (!! abs_splitAt i ,@names)) (iand anl ,side)))) (el (λ (side) `(Lsyl (imp (!! abs_elTy i)) (iand anl ,side))))
					(in (λ (p n) `(Lsyl ,p ,(up n)))) (one (λ steps (apply pth (append '(anl anr) steps)))) (two (λ steps (apply pth (cons 'anr steps))))
					(both (tr (one 'anl 'anr) (sym (two 'anl 'anr))))
					(beside (λ (short h long eq) `(!! abs_lfExl x (exp (sylc absurd (Lsyl abg_longer (iand ,(in short 1) (iand ,(in h 1) ,(pth 'anr 'anr)))) ,(tr (in eq 1) `(Lsyl natvEq (Lsyl list_lenEq ,(pth 'anr 'anl))))))))))
				`(Lmpd ,(split (pth 'anr 'anl) 'a 'c) (!! abs_lfExl a (!! abs_lfExl c (exp (Lmpd (Lsyl ,(split (pth 'anr 'anr) 'b 'd) anl) (!! abs_lfExl b (!! abs_lfExl d (exp
					(Lmpd ,(mp* '(!! abs_lfTri e x y) (one 'anr 'anl) (one 'anr 'anr) (two 'anr 'anl) (two 'anr 'anr) (in (el (pth 'anr 'anl)) 2) (in (el (pth 'anr 'anr)) 2) (tr (sym (one 'anl 'anl)) (two 'anl 'anl)))
						(eord (eord ,(beside (one 'anr 'anl) (in (el (pth 'anr 'anl)) 2) 'b both) (a1i Lid)) ,(beside (two 'anr 'anl) (in (el (pth 'anr 'anr)) 2) 'a (sym both))))))))))))))
))
