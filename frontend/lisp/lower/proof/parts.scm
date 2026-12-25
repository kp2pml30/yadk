# The parts of each constant have smaller numbers
(define-library (frontend lisp lower proof parts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp push letters) mp* head-ne list-ind is-nat)
		(only (frontend sx baseline proof queue-calls) calls)
		(prefix (only (frontend lisp lower proof listed) F) frontend/lisp/lower/proof/listed:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/parts"))
		(import-unit F frontend/lisp/lower/proof/listed:F)
		(define any '(La1i xSetS))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define (el-set p) `(Lsyl sxx_elSet ,p))
		(define (never p q) `(sylc absurd ,p ,q))
		(define (head-is-not a b) `(mt ,(tr (sym '(La1i sx_headNode)) 'Lid) ,(sx-sym-ne a b)))
		(define (sized-list p) `(Lsyl (ax_mp sxt_LConstSized sx_isListSized) ,p))
		(define (one-of p) `(sylc sx_isList_Cons ,p (La1i sx_isList_Nil)))
		(generate F (λ (env mutation)
			(append
				(map (λ (r) (equation env r))
					'((lzpPairE (A B) ((sx_sized (sx_ldPair A B)) (ws_isSet A) (ws_isSet B)) (s_lz_datum (sx_ldPair A B)))
						(lzpTypedE (A B) ((sx_sized (sx_ldTyped A B)) (ws_isSet A) (ws_isSet B)) (s_lz_datum (sx_ldTyped A B)))))
				(map (λ (r) (equation env r))
					(let ((row (λ (f name vars call sets) (list name vars (cons (list 'sx_sized call) (map (λ (x) (list 'ws_isSet x)) sets)) (list f call)))))
						(list
							(row 's_lz_consts 'lzpLetE '(X O K) '(sx_ltLet X O K) '(X O K))
							(row 's_lz_consts 'lzpBranchE '(X K J) '(sx_ltBranch X K J) '(X K J))
							(row 's_lz_consts 'lzpReturnE '(K X) '(sx_ltReturn K X) '(K X))
							(row 's_lz_consts 'lzpApplyE '(A L K) '(sx_ltApply A L K) '(A L K))
							(row 's_lz_all_consts 'lzpBlocksN '() '(sx_Nil) '()))))
				(calls env '()
					'((lzpBodyE (B L) ((sx_sized (sx_Cons B L)) (ws_isSet B) (ws_isSet L) (wceq (sx_head B) (sym_lbBody))) (s_lz_all_consts (sx_Cons B L)))
						(lzpRestE (B L) ((sx_sized (sx_Cons B L)) (ws_isSet B) (ws_isSet L) (wceq (sx_head B) (sym_lbRest))) (s_lz_all_consts (sx_Cons B L)))
						(lzpOpDatum (O) ((ws_isSet O) (wceq (sx_head O) (sym_loConst)) (wceq (sx_head (sx_arg1 O)) (sym_lvDatum))) (s_lz_of_op O))
						(lzpOpPrim (O) ((ws_isSet O) (wceq (sx_head O) (sym_loConst)) (wceq (sx_head (sx_arg1 O)) (sym_lvPrim))) (s_lz_of_op O))
						(lzpOpNone (O) ((ws_isSet O) (wn (wceq (sx_head O) (sym_loConst)))) (s_lz_of_op O))
(lzpLeafE (D) ((sx_sized D) (ws_isSet D) (wn (wceq (sx_head D) (sym_ldPair))) (wn (wceq (sx_head D) (sym_ldTyped)))) (s_lz_datum D)))))))

		# -- A constant and its index

		(theorem F lzpNoSome ((X class)) #"~ sx_None = sx_Some X" (head-ne 'None 'Some))
		(theorem F lzpHasC ((X S N M class)) #"N = M -> (lzlHas X S N <-> lzlHas X S M)" (proof (by congr)))
		(theorem F lzpPlaceC ((X S K class)) #"S = K -> (lzlPlace X S <-> lzlPlace X K)" (proof (by congr)))
		(theorem F lzpHasOf ((T X S N class) (zT #"sxx_allSized T")) #"(xSet X /\ sx_isList T S) /\ s_lz_index X S sx_Z = sx_Some N -> lzlHas X S N"
			(cases* '(Lsyl (lzlIndex zT) anl)
				(never '(La1i lzpNoSome) (tr (sym (fst 'anr)) '(Lsyl anr anl)))
				(open 'anr (list '(n) `(mpbid (Lsyl lzpHasC (Lsyl sx_Some_inj1 ,(tr (sym (snd (fst 'anr))) (downs 2 'anr)))) anr)))))
		(theorem F lzpPlaceMore ((X S K class))
			#"(xSet X /\ sx_isList sxt_LConst S) /\ (lzlMore sxt_LConst S K /\ lzlPlace X S) -> lzlPlace X K"
			(open (fst 'anr) (list '(x) (open (down (snd 'anr)) (list '(n)
				(let ((set (downs 2 '(Lsyl anl anl))) (s (downs 2 '(Lsyl anr anl))) (more (down (fst 'anr))))
					`(Lsyl (!! iex n) (Lsyl (lzpHasOf sxt_LConstSized) (iand
						(iand ,set (mpbird (Lsyl sx_indCong ,(down (snd 'anr))) (sxn_syl3 list_appendTy ,s ,more (La1i sxt_LConstSized))))
						,(tr `(Lsyl lzlIndexC ,(down (snd 'anr))) `(Lmpd ,(snd (fst 'anr)) (Lsyl (lzlKept sxt_LConstSized) (iand ,set (iand ,s ,more))))))))))))))
		(theorem F lzpInNew ((X S class)) #"X e. sxt_LConst /\ sx_isList sxt_LConst S -> lzlIn X (list_append S (sx_Cons X sx_Nil))"
			`(Lsyl (!! lzlInAt i) (iand
				(Lsyl ws_natSet (sylc pAddNat (Lsyl natvNat (sylc list_lenTy anr (La1i sxt_LConstSized))) (La1i pZeroNat)))
				,(gets 0 `((e ,(el-set 'anl)))
					`(mpbid (Lsyl skqElC anr) (Lmpd
						(iand (iand ,(one-of '(Lsyl anl anl)) (La1i pZeroNat))
							(mpbird (Lsyl skqElC anr) (mpbird (Lsyl skqIn (Lsyl skqElemsCons (iand (Lsyl anl anl) (La1i sx_isList_Nil))))
								(Lsyl skqFirst ,(el-set '(Lsyl anl anl))))))
						(Lsyl (skqRight sxt_LConstSized) (Lsyl anr anl))))))))
		(theorem F lzpAddIn ((X S class)) #"X e. sxt_LConst /\ sx_isList sxt_LConst S -> lzlPlace X (s_lz_add X S)"
			(let ((typed (mp* 's_lz_addTy 'anl 'anr '(La1i sxt_LConstSized))) (g `(iand (iand ,(el-set '(Lsyl anl anl)) (Lsyl anr anl)) anr)))
				(cases* `(Lsyl (lzlIndex sxt_LConstSized) (iand ,(el-set 'anl) ,typed))
					(never (snd 'anr) (cases* '(La1i em)
						`(mpbird (Lsyl lzlInC (iand ,refl (Lsyl (lzlOld sxt_LConstSized) (iand (iand ,(el-set (downs 2 'anl)) ,(downs 2 'anr)) anr)))) anr)
						`(mpbird (Lsyl lzlInC (iand ,refl (Lsyl (lzlNew sxt_LConstSized) (iand (iand ,(el-set (downs 2 'anl)) ,(downs 2 'anr)) anr)))) (Lsyl lzpInNew ,(downs 2 'Lid)))))
					'anr)))

		# -- Parts that come before

		(def F local lzpUnder ((S Y D class) (dummy n set)) wff #"E. n (s_lz_index (sx_lvDatum D) S sx_Z = sx_Some n /\ paLT (natv n) Y)")
		(def F local lzpBefore ((S Y D class)) wff #"ws_isSet D /\ lzpUnder S Y D")
		# the constant X has all its parts in S, under the number Y
		(def F local lzpParts ((S Y X class)) wff
			(str "(sx_head X = sym_lvDatum /\\ sx_head (sx_arg1 X) = sym_ldPair -> lzpBefore S Y (sx_arg1 (sx_arg1 X)) /\\ lzpBefore S Y (sx_arg2 (sx_arg1 X))) /\\ "
				"(sx_head X = sym_lvDatum /\\ sx_head (sx_arg1 X) = sym_ldTyped -> lzpBefore S Y (sx_ldSym (sx_arg1 (sx_arg1 X))) /\\ lzpBefore S Y (sx_arg2 (sx_arg1 X)))"))
		(def F local lzpSound ((S class) (dummy y e set)) wff #"A. y A. e (pr y e e. sxd_elems S -> lzpParts S y e)")
		(def F local lzpGood ((S class)) wff #"sx_isList sxt_LConst S /\ lzpSound S")
		(theorem F lzpPartsC ((S Y Z X W class)) #"Y = Z /\ X = W -> (lzpParts S Y X <-> lzpParts S Z W)" (proof (by congr)))
		(theorem F lzpGoodC ((S K class)) #"S = K -> (lzpGood S <-> lzpGood K)" (proof (by congr)))
		(theorem F lzpBeforeMore ((S B Y D class)) #"(sx_isList sxt_LConst S /\ sx_isList sxt_LConst B) /\ lzpBefore S Y D -> lzpBefore (list_append S B) Y D"
			`(iand (Lsyl anl anr) ,(open '(Lsyl anr anr) (list '(n) `(Lsyl (!! iex n) (iand
				(Lmpd ,(fst 'anr) (Lsyl (lzlKept sxt_LConstSized) (iand (Lsyl sx_lvDatum_set ,(downs 1 '(Lsyl anl anr))) ,(downs 1 'anl))))
				,(snd 'anr)))))))
		(theorem F lzpPartsMore ((S B Y X class)) #"(sx_isList sxt_LConst S /\ sx_isList sxt_LConst B) /\ lzpParts S Y X -> lzpParts (list_append S B) Y X"
			(let ((side (λ (k) `(exp ,(note `(Lmpd anr ,(down (list 'Lsyl k 'anr)))
					`(iand (Lsyl lzpBeforeMore (iand ,(downs 2 'anl) ,(fst 'anr))) (Lsyl lzpBeforeMore (iand ,(downs 2 'anl) ,(snd 'anr)))))))))
				`(iand ,(side 'anl) ,(side 'anr))))
		(define ty '(La1i sxt_LConstSized))
		(define (len-nat l) `(Lsyl natvNat (sylc list_lenTy ,l ,ty)))
		(theorem F lzpSoundNew ((bound y u e set) (S X class))
			#"((sx_isList sxt_LConst S /\ X e. sxt_LConst) /\ lzpSound S) /\ lzpParts S (natv (list_len S)) X -> lzpSound (list_append S (sx_Cons X sx_Nil))"
			(let* ((s (λ (d) (downs d '(Lsyl anl (Lsyl anl anl))))) (x (λ (d) (downs d '(Lsyl anr (Lsyl anl anl))))) (lists (λ (d) `(iand ,(s d) ,(one-of (x d))))))
				`(!! iald y (!! iald e (exp ,(cases* `(Lmpd anr (Lsyl (!! eal y) (Lmpd ,(one-of (x 1)) (Lsyl (!! lzlSplit y u sxt_LConstSized) ,(s 1)))))
					`(Lsyl lzpPartsMore (iand ,(lists 2) (Lmpd anr (Lsyl (!! eal e) (Lsyl (!! eal y) ,(downs 2 '(Lsyl anr anl)))))))
					(open 'anr (list '(k) (open `(Lsyl (bi1i (!! sxd_consAt j)) (mpbid (Lsyl skqIn (Lsyl skqElemsCons (iand ,(x 3) (La1i sx_isList_Nil)))) ,(snd 'anr)))
						(list '() `(mpbird (Lsyl lzpPartsC (iand
								,(tr (down (fst 'anr)) (tr `(sylc pAddEq ,refl ,(fst 'anr)) (sym `(Lsyl lzlAddZ ,(len-nat (s 4))))))
								,(snd 'anr)))
							(Lsyl lzpPartsMore (iand ,(lists 4) ,(downs 4 'anr)))))
						(list '(j) `(Lsyl xNone (iand (La1i sxd_elemsNil) ,(snd 'anr)))))))))))))
		(theorem F lzpOne ((X S class))
			#"(X e. sxt_LConst /\ lzpGood S) /\ lzpParts S (natv (list_len S)) X -> lzpGood (s_lz_add X S) /\ lzlPlace X (s_lz_add X S)"
			(let* ((x (λ (d) (downs d '(Lsyl anl anl)))) (good (λ (d) (downs d '(Lsyl anr anl)))) (s (λ (d) (fst (good d)))) (g `(iand (iand ,(el-set (x 1)) ,(s 1)) anr)))
				`(iand ,(cases* '(La1i em)
						`(mpbird (Lsyl lzpGoodC (Lsyl (lzlOld sxt_LConstSized) ,g)) ,(good 1))
						`(mpbird (Lsyl lzpGoodC (Lsyl (lzlNew sxt_LConstSized) ,g))
							(iand (sxn_syl3 list_appendTy ,(s 1) ,(one-of (x 1)) ,ty)
								(Lsyl (!! lzpSoundNew y u e) (iand (iand (iand ,(s 1) ,(x 1)) ,(snd (good 1))) ,(down 'anr))))))
					(Lsyl lzpAddIn (iand ,(x 0) ,(s 0))))))
		(theorem F lzpBeforeOf ((S D class))
			#"ws_isSet D /\ (sx_isList sxt_LConst S /\ lzlPlace (sx_lvDatum D) S) -> lzpBefore S (natv (list_len S)) D"
			`(iand anl ,(open '(Lsyl anr anr) (list '(n) `(Lsyl (!! iex n) (iand ,(snd (fst 'anr))
				,(gets 0 `((e (Lsyl sx_lvDatum_set (Lsyl anl anl))))
					`(Lmpd (mpbird (Lsyl skqElC anr) ,(down (snd 'anr)))
						(sylc (!! skqSpec y (imeqd skqPosC (Lsyl lzlLessC (iand Lid ,refl)))) (Lsyl ws_natSet (Lsyl natvNat ,(down (fst (fst 'anr)))))
							(Lsyl (!! lzlUnder y u sxt_LConstSized) ,(downs 2 '(Lsyl anl anr))))))))))))
		(theorem F lzpBeforeC ((S Y D E class)) #"D = E -> (lzpBefore S Y D <-> lzpBefore S Y E)" (proof (by congr)))

		# what the parts of a datum are, by its kind
		(define arg '(La1i sx_arg1Node))
		(theorem F lzpArg1C ((X Y class)) #"X = Y -> sx_arg1 X = sx_arg1 Y" (proof (by congr)))
		(theorem F lzpArg2C ((X Y class)) #"X = Y -> sx_arg2 X = sx_arg2 Y" (proof (by congr)))
		(define (is-field k) (tr `(Lsyl ,(if (= k 1) 'lzpArg1C 'lzpArg2C) ,arg) `(La1i ,(if (= k 1) 'sx_arg1Node 'sx_arg2Node))))
		(define (not-kind a b) `(exp ,(never `(La1i ,(sx-sym-ne a b)) (tr (sym (tr `(Lsyl sx_headEq ,arg) '(La1i sx_headNode))) (snd 'anr)))))
		(define (before p k) `(mpbird (Lsyl lzpBeforeC ,(is-field k)) ,(down p)))
		(theorem F lzpPartsPair ((S Y A B class)) #"lzpBefore S Y A /\ lzpBefore S Y B -> lzpParts S Y (sx_lvDatum (sx_ldPair A B))"
			`(iand (exp (iand ,(before 'anl 1) ,(before 'anr 2))) ,(not-kind 'ldPair 'ldTyped)))
		(theorem F lzpPartsTyped ((S Y W B class)) #"lzpBefore S Y (sx_ldSym W) /\ lzpBefore S Y B -> lzpParts S Y (sx_lvDatum (sx_ldTyped W B))"
			`(iand ,(not-kind 'ldTyped 'ldPair) (exp (iand
				(mpbird (Lsyl lzpBeforeC (Lsyl sx_ldSym_eq ,(is-field 1))) (Lsyl anl anl)) ,(before 'anr 2)))))
		(define (not-this p) `(exp ,(never (down p) (tr (sym `(Lsyl sx_headEq ,arg)) (snd 'anr)))))
		(theorem F lzpPartsFlat ((S Y D class)) #"~ sx_head D = sym_ldPair /\ ~ sx_head D = sym_ldTyped -> lzpParts S Y (sx_lvDatum D)"
			`(iand ,(not-this 'anl) ,(not-this 'anr)))
		(theorem F lzpPartsPrim ((S Y X class)) #"sx_head X = sym_lvPrim -> lzpParts S Y X"
			(let ((no `(exp ,(never `(La1i ,(sx-sym-ne 'lvPrim 'lvDatum)) (tr (sym 'anl) (fst 'anr)))))) `(iand ,no ,no)))

		# -- The constants of a datum: added to a list, they leave it sound, and the datum is in it

		(theorem F lzpAtC ((L X S K class))
			#"S = K -> ((lzpGood S -> lzpGood (s_lz_adds L S) /\ lzlPlace X (s_lz_adds L S)) <-> (lzpGood K -> lzpGood (s_lz_adds L K) /\ lzlPlace X (s_lz_adds L K)))"
			(proof (by congr)))
		(def F local lzpAll ((D class) (dummy y set)) wff
			#"A. y (lzpGood y -> lzpGood (s_lz_adds (s_lz_datum D) y) /\ lzlPlace (sx_lvDatum D) (s_lz_adds (s_lz_datum D) y))")
		(theorem F lzpAllC ((D E class)) #"D = E -> (lzpAll D <-> lzpAll E)" (proof (by congr)))
		(theorem F lzpAllAt ((D S class)) #"lzpAll D /\ lzpGood S -> lzpGood (s_lz_adds (s_lz_datum D) S) /\ lzlPlace (sx_lvDatum D) (s_lz_adds (s_lz_datum D) S)"
			`(Lmpd anr (sylc (!! skqSpec y lzpAtC) ,(set-of '(Lsyl anl anr)) anl)))
		(theorem F lzpSingle ((X S class)) #"X e. sxt_LConst /\ sx_isList sxt_LConst S -> s_lz_adds (sx_Cons X sx_Nil) S = s_lz_add X S"
			(let ((next (mp* 's_lz_addTy 'anl 'anr ty)))
				(tr (mp* 'lzlAddsC (sized-list (one-of 'anl)) (el-set 'anl) '(La1i sx_Nil_set) (set-of 'anr))
					(mp* 'lzlAddsN (sized-list '(La1i sx_isList_Nil)) (set-of next)))))
		(theorem F lzpThen ((A B S class))
			#"(sx_isList sxt_LConst A /\ sx_isList sxt_LConst B) /\ sx_isList sxt_LConst S -> s_lz_adds (list_append A B) S = s_lz_adds B (s_lz_adds A S)"
			`(Lmpd anr (sylc (!! skqSpec y (imeqd sx_indCong lzlThenAtC)) ,(set-of 'anr)
				(Lmpd (Lsyl anr anl) (Lsyl (!! lzlThen y u sxt_LConstSized) (Lsyl anl anl))))))
		(theorem F lzpMore ((L S class)) #"sx_isList sxt_LConst L /\ sx_isList sxt_LConst S -> lzlMore sxt_LConst S (s_lz_adds L S)"
			`(Lmpd anr (sylc (!! skqSpec y (imeqd sx_indCong lzlMoreBoth)) ,(set-of 'anr) (Lsyl (!! lzlAddsMore y u sxt_LConstSized) anl))))
		(theorem F lzpAddsC ((A B S class)) #"A = B -> s_lz_adds A S = s_lz_adds B S" (proof (by congr)))
		(theorem F lzpBothC ((X S K class)) #"S = K -> (lzpGood S /\ lzlPlace X S <-> lzpGood K /\ lzlPlace X K)" (proof (by congr)))
		(define (const-of p) `(Lsyl sx_isLConst_el (Lsyl sx_isLConst_lvDatum ,p)))
		(theorem F lzpFlat ((bound y set) (D class)) #"sx_isLDatum D /\ (~ sx_head D = sym_ldPair /\ ~ sx_head D = sym_ldTyped) -> lzpAll D"
			(let ((d (const-of '(Lsyl anl anl))))
				`(!! iald y (exp (mpbird (Lsyl lzpBothC ,(tr
						'(Lsyl lzpAddsC (Lsyl lzpLeafE (iand (iand (iand (Lsyl sx_isLDatumSized (Lsyl anl anl)) (Lsyl sx_indSet (Lsyl anl anl)))
							(Lsyl anl (Lsyl anr anl))) (Lsyl anr (Lsyl anr anl)))))
						`(Lsyl lzpSingle (iand ,d (Lsyl anl anr)))))
					(Lsyl lzpOne (iand (iand ,d anr) (Lsyl lzpPartsFlat (Lsyl anr anl)))))))))

		(define (cat . xs) (string->symbol (fold (λ (s x) (string-append s (if (symbol? x) (symbol->string x) x))) "" xs)))
		(define (consts-of p) `(Lsyl s_lz_datumTy ,p))
		(define (appended a b) `(sxn_syl3 list_appendTy ,a ,b ,ty))
		# the datum MADE of B and of what the 1st step from S to K1 puts into the list, by its lemma for the parts
		(theorem F lzpBehind ((A B K class))
			#"((ws_isSet A /\ (sx_isLDatum B /\ lzpAll B)) /\ (lzpGood K /\ lzlPlace (sx_lvDatum A) K)) -> lzpGood (s_lz_adds (s_lz_datum B) K) /\ (lzpBefore (s_lz_adds (s_lz_datum B) K) (natv (list_len (s_lz_adds (s_lz_datum B) K))) A /\ lzpBefore (s_lz_adds (s_lz_datum B) K) (natv (list_len (s_lz_adds (s_lz_datum B) K))) B)"
			(note '(Lsyl lzpAllAt (iand (Lsyl anr (Lsyl anr anl)) (Lsyl anl anr)))
				(let ((k '(Lsyl anl (Lsyl anl (Lsyl anr anl)))) (a '(Lsyl anl (Lsyl anl anl))) (b '(Lsyl anl (Lsyl anr (Lsyl anl anl)))) (now (fst (fst 'anr))))
					`(iand ,(fst 'anr) (iand
						(Lsyl lzpBeforeOf (iand ,a (iand ,now (Lsyl lzpPlaceMore (iand (iand (Lsyl sx_lvDatum_set ,a) ,k)
							(iand (Lsyl lzpMore (iand ,(consts-of b) ,k)) (Lsyl anr (Lsyl anr anl))))))))
						(Lsyl lzpBeforeOf (iand ,(set-of b) (iand ,now ,(snd 'anr)))))))))
		(theorem F lzpPairAdds ((A B S class))
			#"(sx_isLDatum A /\ sx_isLDatum B) /\ sx_isList sxt_LConst S -> s_lz_adds (s_lz_datum (sx_ldPair A B)) S = s_lz_add (sx_lvDatum (sx_ldPair A B)) (s_lz_adds (s_lz_datum B) (s_lz_adds (s_lz_datum A) S))"
			(let* ((a '(Lsyl anl anl)) (b '(Lsyl anr anl)) (d (mp* 'sx_isLDatum_ldPair a b)) (one (one-of (const-of d)))
					(k1 `(sxn_syl3 s_lz_addsTy ,(consts-of a) anr ,ty)) (k2 `(sxn_syl3 s_lz_addsTy ,(consts-of b) ,k1 ,ty)))
				(tr `(Lsyl lzpAddsC ,(mp* 'lzpPairE `(Lsyl sx_isLDatumSized ,d) (set-of a) (set-of b)))
					(tr `(Lsyl lzpThen (iand (iand ,(consts-of a) ,(appended (consts-of b) one)) anr))
						(tr `(Lsyl lzpThen (iand (iand ,(consts-of b) ,one) ,k1)) `(Lsyl lzpSingle (iand ,(const-of d) ,k2)))))))
		(theorem F lzpTypedAdds ((A B S class))
			#"(sx_isList sxt_Nat A /\ sx_isLDatum B) /\ sx_isList sxt_LConst S -> s_lz_adds (s_lz_datum (sx_ldTyped A B)) S = s_lz_add (sx_lvDatum (sx_ldTyped A B)) (s_lz_adds (s_lz_datum B) (s_lz_adds (s_lz_datum (sx_ldSym A)) S))"
			(let* ((a '(Lsyl anl anl)) (b '(Lsyl anr anl)) (d (mp* 'sx_isLDatum_ldTyped a b)) (one (one-of (const-of d))) (sy `(Lsyl sx_isLDatum_ldSym ,a))
					(symbol (tr `(Lsyl lzpAddsC ,(tr `(Lsyl lzpLeafE (iand (iand (iand (Lsyl sx_isLDatumSized ,sy) ,(set-of sy)) (La1i ,(head-is-not 'ldSym 'ldPair)))
							(La1i ,(head-is-not 'ldSym 'ldTyped)))) refl)) `(Lsyl lzpSingle (iand ,(const-of sy) anr))))
					(k1 `(sxn_syl3 s_lz_addsTy ,(consts-of sy) anr ,ty)) (k2 `(sxn_syl3 s_lz_addsTy ,(consts-of b) ,k1 ,ty)) (more (appended (consts-of b) one)))
				(tr `(Lsyl lzpAddsC ,(mp* 'lzpTypedE `(Lsyl sx_isLDatumSized ,d) (set-of a) (set-of b)))
					(tr (mp* 'lzlAddsC (sized-list `(sylc sx_isList_Cons ,(const-of sy) ,more)) (el-set (const-of sy)) (set-of more) (set-of 'anr))
						(tr `(sylc s_lz_addsEq ,refl ,(sym symbol))
							(tr `(Lsyl lzpThen (iand (iand ,(consts-of b) ,one) ,k1)) `(Lsyl lzpSingle (iand ,(const-of d) ,k2))))))))
		(define (made ctor a adds parts)
			(let* ((g '(Lsyl anl anl)) (b '(Lsyl anr (Lsyl anl anl))) (d (mp* (cat 'sx_isLDatum_ ctor) `(Lsyl anl ,g) b)) (s '(Lsyl anl anr)))
				`(!! iald y (exp (mpbird (Lsyl lzpBothC (Lsyl ,adds (iand ,g ,s)))
					,(note `(Lsyl lzpBehind (iand (iand ,(set-of a) (iand ,b (Lsyl anr (Lsyl anr anl)))) (Lsyl lzpAllAt (iand (Lsyl anl (Lsyl anr anl)) anr))))
						`(Lsyl lzpOne (iand (iand ,(down (const-of d)) ,(fst 'anr)) (Lsyl ,parts ,(snd 'anr))))))))))
		(theorem F lzpPair ((bound y set) (A B class)) #"(sx_isLDatum A /\ sx_isLDatum B) /\ (lzpAll A /\ lzpAll B) -> lzpAll (sx_ldPair A B)"
			(made 'ldPair '(Lsyl anl (Lsyl anl anl)) 'lzpPairAdds 'lzpPartsPair))
		(theorem F lzpTyped ((bound y set) (A B class)) #"(sx_isList sxt_Nat A /\ sx_isLDatum B) /\ (lzpAll (sx_ldSym A) /\ lzpAll B) -> lzpAll (sx_ldTyped A B)"
			(made 'ldTyped '(Lsyl sx_isLDatum_ldSym (Lsyl anl (Lsyl anl anl))) 'lzpTypedAdds 'lzpPartsTyped))
		(define (flat kind d) `(Lsyl (!! lzpFlat y) (iand ,d (La1i (iani ,(head-is-not kind 'ldPair) ,(head-is-not kind 'ldTyped))))))
		(theorem F lzpDatum ((D class)) #"sx_isLDatum D -> lzpAll D"
			(let* ((in (λ (set p) `(sylc (!! sx_abI u v lzpAllC) (La1i ,set) ,p))) (out '(Lsyl (!! sx_abE u v lzpAllC) (Lsyl sx_elOf anr)))
					(name (λ (kind) (cat 'sx_ kind '_set))) (one-set (λ (kind) `(ax_mp ws_setSet ,(name kind)))) (two-sets (λ (kind) `(ax_mp ws_setSet (ax_mp ws_setSet ,(name kind)))))
					(none (λ (kind) `(ax_mp tru ,(in (name kind) (flat kind `(La1i ,(cat 'sx_isLDatum_ kind)))))))
					(leaf (λ (kind) (in (one-set kind) (flat kind (cat 'sx_isLDatum_ kind))))))
				`(Lsyl (!! sx_abE u v lzpAllC)
					(!! sx_isLDatumInd a b ,(none 'ldNil) ,(none 'ldTrue) ,(none 'ldFalse) ,(leaf 'ldInt) ,(leaf 'ldNeg) ,(leaf 'ldSym) ,(leaf 'ldBytes)
						(exp (exp ,(in (two-sets 'ldTyped) `(Lsyl (!! lzpTyped y) (iand anl (iand ,(flat 'ldSym '(Lsyl sx_isLDatum_ldSym (Lsyl anl anl))) ,out))))))
						(exp (exp (exp ,(in (two-sets 'ldPair) `(Lsyl (!! lzpPair y)
							(iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anr anl)) (iand (Lsyl (!! sx_abE u v lzpAllC) (Lsyl sx_elOf (Lsyl anr (Lsyl anl anl)))) ,out)))))))))))

		# -- The constants of a program

		(def F local lzpStays ((L class) (dummy y set)) wff #"A. y (lzpGood y -> lzpGood (s_lz_adds L y))")
		(def F local lzpKeeps ((L class)) wff #"sx_isList sxt_LConst L /\ lzpStays L")
		(theorem F lzpKeepsC ((L M class)) #"L = M -> (lzpKeeps L <-> lzpKeeps M)" (proof (by congr)))
		(theorem F lzpKeepsGoodC ((L S K class)) #"S = K -> ((lzpGood S -> lzpGood (s_lz_adds L S)) <-> (lzpGood K -> lzpGood (s_lz_adds L K)))" (proof (by congr)))
		(theorem F lzpKeepsAt ((L S class)) #"lzpKeeps L /\ lzpGood S -> lzpGood (s_lz_adds L S)"
			`(Lmpd anr (sylc (!! skqSpec y lzpKeepsGoodC) ,(set-of '(Lsyl anl anr)) (Lsyl anr anl))))
		(define (keeps list-ty eq good) `(iand ,list-ty (!! iald y (exp (mpbird (Lsyl lzpGoodC ,eq) ,good)))))
		(theorem F lzpKeepsNil () #"lzpKeeps sx_Nil"
			`(ax_mp tru ,(keeps '(La1i sx_isList_Nil) (mp* 'lzlAddsN (sized-list '(La1i sx_isList_Nil)) any) 'anr)))
		(theorem F lzpKeepsApp ((A B class)) #"lzpKeeps A /\ lzpKeeps B -> lzpKeeps (list_append A B)"
			(keeps (appended '(Lsyl anl anl) '(Lsyl anl anr)) '(Lsyl lzpThen (iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anl (Lsyl anr anl))) (Lsyl anl anr)))
				'(Lsyl lzpKeepsAt (iand (Lsyl anr anl) (Lsyl lzpKeepsAt (iand (Lsyl anl anl) anr))))))
		(theorem F lzpKeepsDatum ((D class)) #"sx_isLDatum D -> lzpKeeps (s_lz_datum D)"
			`(iand s_lz_datumTy (!! iald y (exp (Lsyl anl (Lsyl lzpAllAt (iand (Lsyl lzpDatum anl) anr)))))))
		(theorem F lzpKeepsPrim ((X class)) #"X e. sxt_LConst /\ sx_head X = sym_lvPrim -> lzpKeeps (sx_Cons X sx_Nil)"
			(keeps (one-of 'anl) '(Lsyl lzpSingle (iand (Lsyl anl anl) (Lsyl anl anr)))
				'(Lsyl anl (Lsyl lzpOne (iand (iand (Lsyl anl anl) anr) (Lsyl lzpPartsPrim (Lsyl anr anl)))))))
		(theorem F lzpKeepsOp ((O class)) #"sx_isLOp O -> lzpKeeps (s_lz_of_op O)"
			(let ((at (λ (d eq . facts) `(Lsyl lzpKeepsC (Lsyl ,eq ,(fold (λ (l r) (list 'iand l r)) (set-of (up d)) facts)))))
					(not-head (λ (kind other p) `(mtbird (Lsyl Teqeq1 ,p) (La1i ,(sx-sym-ne kind other))))))
				(split '(((((const . loVar) . loClosure) . loRec) . loFrame) . loIsFalse) 'sx_isLOpInv
					(λ (t p d)
						(if (not (eq? t 'const)) `(mpbird ,(at d 'lzpOpNone (not-head t 'loConst (fst p))) (La1i lzpKeepsNil))
							(let ((h (fst p)))
								(cases* `(Lsyl sx_isLConstInv ,(snd p))
									`(mpbird ,(at (+ d 1) 'lzpOpDatum (down h) (fst 'anr)) (Lsyl lzpKeepsDatum ,(snd 'anr)))
									`(mpbird ,(at (+ d 1) 'lzpOpPrim (down h) (fst 'anr)) (Lsyl lzpKeepsPrim (iand (Lsyl sx_isLConst_el ,(down (snd p))) ,(fst 'anr)))))))))))
		(theorem F lzpTermC ((L M class)) #"L = M -> (lzpKeeps (s_lz_consts L) <-> lzpKeeps (s_lz_consts M))" (proof (by congr)))
		(theorem F lzpKeepsTerm ((K class)) #"sx_isLTerm K -> lzpKeeps (s_lz_consts K)"
			(let* ((in (λ (name n p) `(sylc (!! sx_abI u v lzpTermC) (La1i ,(let loop ((n n)) (if (= n 0) (cat 'sx_ name '_set) `(ax_mp ws_setSet ,(loop (- n 1)))))) ,p)))
					(out (λ (p) `(Lsyl (!! sx_abE u v lzpTermC) (Lsyl sx_elOf ,p))))
					(case (λ (name eq typed p)
						(in name 3 `(mpbird (Lsyl lzpKeepsC ,(mp* eq `(Lsyl sx_isLTermSized ,typed) any any any)) ,p))))
					(case2 (λ (name eq typed p)
						(in name 2 `(mpbird (Lsyl lzpKeepsC ,(mp* eq `(Lsyl sx_isLTermSized ,typed) any any)) ,p)))))
				`(Lsyl (!! sx_abE u v lzpTermC)
					(!! sx_isLTermInd a b c
						(exp (exp (exp ,(case 'ltLet 'lzpLetE (mp* 'sx_isLTerm_ltLet (downs 2 'anl) (downs 1 '(Lsyl anr anl)) (downs 0 '(Lsyl anr anl)))
							`(Lsyl lzpKeepsApp (iand (Lsyl lzpKeepsOp (Lsyl anr (Lsyl anl anl))) ,(out 'anr)))))))
						(exp (exp (exp (exp ,(case 'ltBranch 'lzpBranchE
							(mp* 'sx_isLTerm_ltBranch '(Lsyl anl (Lsyl anl (Lsyl anl anl))) '(Lsyl anr (Lsyl anl (Lsyl anl anl))) '(Lsyl anr anl))
							`(Lsyl lzpKeepsApp (iand ,(out '(Lsyl anr (Lsyl anl anl))) ,(out 'anr))))))))
						(exp ,(case2 'ltReturn 'lzpReturnE (mp* 'sx_isLTerm_ltReturn 'anl 'anr) '(La1i lzpKeepsNil)))
						(exp (exp ,(case 'ltApply 'lzpApplyE (mp* 'sx_isLTerm_ltApply '(Lsyl anl anl) '(Lsyl anr anl) 'anr) '(La1i lzpKeepsNil))))))))
		(theorem F lzpBlocksC ((L M class)) #"L = M -> (lzpKeeps (s_lz_all_consts L) <-> lzpKeeps (s_lz_all_consts M))" (proof (by congr)))
		(theorem F lzpKeepsBlocks ((Q class)) #"sx_isList sxt_LBlock Q -> lzpKeeps (s_lz_all_consts Q)"
			(list-ind 'lzpBlocksC `(mpbir (ax_mp (ax_mp (ax_mp sx_isList_Nil (ax_mp sxt_LBlockSized sx_isListSized)) lzpBlocksN) lzpKeepsC) lzpKeepsNil)
				(let ((b '(Lsyl anl anl)) (l '(Lsyl anr anl)))
					(define (kind eq term)
						`(mpbird (Lsyl lzpKeepsC (Lsyl ,eq (iand (iand (iand
								(Lsyl (ax_mp sxt_LBlockSized sx_isListSized) (sylc sx_isList_Cons ,(down b) ,(down l))) ,(el-set (down b))) ,(set-of (down l))) ,(fst 'anr))))
							(Lsyl lzpKeepsApp (iand (Lsyl lzpKeepsTerm ,term) ,(down 'anr)))))
					(cases* `(Lsyl sx_isLBlockInv (Lsyl sx_isLBlock_elE ,b)) (kind 'lzpBodyE (snd (snd 'anr))) (kind 'lzpRestE (snd (snd (snd 'anr))))))))

		(theorem F lzpGoodNil ((bound y e set)) #"lzpGood sx_Nil"
			'(iani sx_isList_Nil (!! ax_gen y (!! ax_gen e (Lsyl xNone (iand (La1i sxd_elemsNil) Lid))))))
		(theorem F lzpNatCons ((C L class)) #"sx_isNat C /\ sx_isList sxt_Nat L -> sx_isList sxt_Nat (sx_Cons C L)" '(sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr))
		(theorem F lzpKeepsKnown () #"lzpKeeps s_lz_known"
			(letrec ((nats (λ (l) (if (null? l) 'sx_isList_Nil `(ax_mp (iani ,(is-nat (car l)) ,(nats (cdr l))) lzpNatCons)))))
				(let* ((name (λ (l) `(ax_mp ,(nats l) sx_isLDatum_ldSym))) (two (λ (a b) `(ax_mp (ax_mp ,b (ax_mp ,a s_lz_twoTy)) lzpKeepsDatum)))
						(both (λ (p q) `(ax_mp (iani ,p ,q) lzpKeepsApp))))
					(both (two (name '(79 107)) 'sx_isLDatum_ldNil) (both (two (name '(69 114 114)) (name '(105 111)))
						(both '(ax_mp sx_isLDatum_ldTrue lzpKeepsDatum) '(ax_mp sx_isLDatum_ldFalse lzpKeepsDatum)))))))
		(theorem F lzpCsGood ((Q class)) #"sx_isList sxt_LBlock Q -> lzpGood (s_lz_lower_cs Q) /\ lzlMore sxt_LConst (s_lz_adds s_lz_known sx_Nil) (s_lz_lower_cs Q)"
			(let ((known '(La1i lzpKeepsKnown)))
				(note known
					(let ((first `(Lsyl lzpKeepsAt (iand anr (La1i (!! lzpGoodNil y e))))) (rest `(Lsyl lzpKeepsBlocks anl))
							(eq `(Lsyl lzpThen (iand (iand (Lsyl anl anr) (Lsyl anl (Lsyl lzpKeepsBlocks anl))) (La1i sx_isList_Nil)))))
						`(iand (mpbird (Lsyl lzpGoodC ,eq) (Lsyl lzpKeepsAt (iand ,rest ,first)))
							(mpbird (Lsyl lzlMoreC ,eq) (Lsyl lzpMore (iand (Lsyl anl ,rest) (Lsyl anl ,first)))))))))
		))
