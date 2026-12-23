# What the lists and marks that are open (read.scm, `Open`) wait for, and that `rd_give` gives a datum to them
(define-library (frontend sx text waiting)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx text rules) intro tuple cell)
		(only (frontend sx text unique) mono left right)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx text steps) F) frontend/sx/text/steps:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/waiting"))
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/text/steps:F)

		# In `<<s, k>, <e, j>>`, k is open and s is before the text in the innermost list, the last one first: if e is read from
		# the text and j is left, then all of it is the list D
		(def F local sxwRule ((D class) (dummy r y a e f i j k s w x set)) class
			#"relationClass r y (E. s E. e (D = rd_rev s e /\ y = ws_pr (ws_pr s sx_oTop) (ws_pr e bytes_empty)) \/ E. s E. a E. k E. e E. i E. f E. j ((ws_pr (ws_pr a k) (ws_pr (sx_dPair (rd_rev s e) f) j) e. r /\ sxt_datums i f j) /\ y = ws_pr (ws_pr s (sx_oList a k)) (ws_pr e (seq_cons sxt_close i))) \/ E. s E. w E. k E. x E. f E. j (ws_pr (ws_pr s k) (ws_pr (sx_dPair (sx_dPair (sx_dName w) (sx_dPair x sx_dNil)) f) j) e. r /\ y = ws_pr (ws_pr s (sx_oMark w k)) (ws_pr (sx_dPair x f) j)))")
		(def F local sxwDone ((D S K E J class)) wff #"sx_ind (sxwRule D) (ws_pr (ws_pr S K) (ws_pr E J))")
		(define in `(Lsyl sxrElC ,(eqs 'anl)))
		(define eqy `(Lsyl Teqeq1 ,(eqs 'anr)))
		(theorem F sxwAt ((bound a e f i j k s w x set) (r y set) (D class))
			#"iterEdge r y (sxwRule D) <-> (E. s E. e (D = rd_rev s e /\ y = ws_pr (ws_pr s sx_oTop) (ws_pr e bytes_empty)) \/ E. s E. a E. k E. e E. i E. f E. j ((ws_pr (ws_pr a k) (ws_pr (sx_dPair (rd_rev s e) f) j) e. r /\ sxt_datums i f j) /\ y = ws_pr (ws_pr s (sx_oList a k)) (ws_pr e (seq_cons sxt_close i))) \/ E. s E. w E. k E. x E. f E. j (ws_pr (ws_pr s k) (ws_pr (sx_dPair (sx_dPair (sx_dName w) (sx_dPair x sx_dNil)) f) j) e. r /\ y = ws_pr (ws_pr s (sx_oMark w k)) (ws_pr (sx_dPair x f) j)))"
			`(!! relationAt r1 y1 @ exp @ oreqd (oreqd ,(all '(s e) `(aneq2d ,eqy)) ,(all '(s a k e i f j) `(aneqd (aneq1d ,in) ,eqy)))
				,(all '(s w k x f j) `(aneqd ,in ,eqy))))
		(define at-rule '(!! sxwAt a1 e1 f1 i1 j1 k1 s1 w1 x1))
		(theorem F sxwMono ((D class)) #"sx_mono (sxwRule D)"
			(mono at-rule '((s1 e1) 0) '((s1 a1 k1 e1 i1 f1 j1) 1) '((s1 w1 k1 x1 f1 j1) only)))

		(define (list* a d) `(sylc sx_dPair_eq ,a ,d))
		(define (rev a b) `(sylc rd_revEq ,a ,b))
		(theorem F sxwTop ((G wff) (D S E class) (hs #"G -> xSet S") (he #"G -> xSet E") (h #"G -> D = rd_rev S E"))
			#"G -> sxwDone D S sx_oTop E bytes_empty"
			(intro 0 3 at-rule '() (tuple (tuple 'hs '(La1i sx_oTop_set)) 'he '(La1i (ax_mp sxrSeq0 sxrSeqSet))) '((s1 hs) (e1 he))
				(λ (is mem y g) `(iand ,(to (g 'h) (rev (is 's1) (is 'e1))) ,(y (pair (pair (is 's1) refl) (pair (is 'e1) refl)))))))
		(theorem F sxwList
			((G wff) (D S A K E I F J class) (hs #"G -> xSet S") (ha #"G -> xSet A") (hk #"G -> xSet K") (he #"G -> xSet E")
				(hi #"G -> sxrSeq I") (hf #"G -> xSet F") (hj #"G -> xSet J") (t #"G -> sxt_datums I F J")
				(h #"G -> sxwDone D A K (sx_dPair (rd_rev S E) F) J"))
			#"G -> sxwDone D S (sx_oList A K) E (seq_cons sxt_close I)"
			(intro 1 3 at-rule '(h)
				(tuple (tuple 'hs '(sylc sx_oList_set ha hk)) 'he `(sylc sxrSetCons (La1i ,(num-set 41)) hi))
				'((s1 hs) (a1 ha) (k1 hk) (e1 he) (i1 (Lsyl sxrSeqSet hi)) (f1 hf) (j1 hj))
				(λ (is mem y g)
					`(iand
						(iand
							,(mem 1 (pair (pair (sym (is 'a1)) (sym (is 'k1)))
								(pair (list* (sym (rev (is 's1) (is 'e1))) (sym (is 'f1))) (sym (is 'j1)))))
							(mpbird (Lsyl sx_indCong ,(pair* (is 'i1) (is 'f1) (is 'j1))) ,(g 't)))
						,(y (pair (pair (is 's1) `(sylc sx_oList_eq ,(is 'a1) ,(is 'k1))) (pair (is 'e1) `(Lsyl seq_consCong ,(is 'i1)))))))))
		(define (marked w x) (list* `(Lsyl sx_dName_eq ,w) (list* x refl)))
		(theorem F sxwMark
			((G wff) (D S W K X F J class) (hs #"G -> xSet S") (hw #"G -> xSet W") (hk #"G -> xSet K") (hx #"G -> xSet X")
				(hf #"G -> xSet F") (hj #"G -> xSet J") (h #"G -> sxwDone D S K (sx_dPair (sx_dPair (sx_dName W) (sx_dPair X sx_dNil)) F) J"))
			#"G -> sxwDone D S (sx_oMark W K) (sx_dPair X F) J"
			(intro 2 3 at-rule '(h) (tuple (tuple 'hs '(sylc sx_oMark_set hw hk)) (cell 'hx 'hf) 'hj)
				'((s1 hs) (w1 hw) (k1 hk) (x1 hx) (f1 hf) (j1 hj))
				(λ (is mem y g)
					`(iand
						,(mem 1 (pair (pair (sym (is 's1)) (sym (is 'k1)))
							(pair (list* (sym (marked (is 'w1) (is 'x1))) (sym (is 'f1))) (sym (is 'j1)))))
						,(y (pair (pair (is 's1) `(sylc sx_oMark_eq ,(is 'w1) ,(is 'k1))) (pair (list* (is 'x1) (is 'f1)) (is 'j1))))))))

		# the case NAME of a derived <<S, K>, <E, J>> with K = a NAME: BODY of the proofs that s = S, k = K, e = E and j = J there, and
		# of a proof of what its premise says; in the other cases K is no NAME
		(define (hd p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		(define names '((oTop s1 e1) (oList s1 a1 k1 e1 i1 f1 j1) (oMark s1 w1 k1 x1 f1 j1)))
		(define (inverse name body)
			(lets ((inj (λ (p) `(Lsyl ws_prInj ,p))) (all (inj (tr2 (snd 'anr) (snd (up 1))))) (sk (inj (fst all))) (ej (inj (snd all)))
					(derived (λ (p) `(Lsyl sxuOfAt (sylc (!! sxuSub z) ,(fst (fst (up 1))) ,p)))))
				`(!! sxuInv x j z sxwMono ,(apply open (cons `(Lsyl (bi1i ,at-rule) ,(snd 'anl))
					(map
						(λ (c)
							(list (cdr c)
								(if (eq? (car c) name) (body (fst sk) (snd sk) (fst ej) (snd ej) derived)
									`(sylc absurd (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne (car c) name))) ,(hd (snd sk))))))
						names))))))
		(theorem F sxwTopInv ((D S E J class)) #"sxwDone D S sx_oTop E J -> D = rd_rev S E /\ J = bytes_empty"
			(inverse 'oTop (λ (s k e j derived) `(iand ,(tr (fst 'anr) (rev s e)) ,(sym j)))))
		(def F local sxwListOf ((D S A K E J class) (dummy i f j set)) wff
			#"E. i E. f E. j ((sxwDone D A K (sx_dPair (rd_rev S E) f) j /\ sxt_datums i f j) /\ J = seq_cons sxt_close i)")
		(theorem F sxwListOfAt ((bound i f j set) (D S A K E J class))
			#"sxwListOf D S A K E J <-> E. i E. f E. j ((sxwDone D A K (sx_dPair (rd_rev S E) f) j /\ sxt_datums i f j) /\ J = seq_cons sxt_close i)"
			'biid)
		(theorem F sxwListInv ((D S A K E J class)) #"sxwDone D S (sx_oList A K) E J -> sxwListOf D S A K E J"
			(inverse 'oList (λ (s k e j derived)
				`(Lsyl (bi2i (!! sxwListOfAt i1 f1 j1)) ,(ex '(i1 f1 j1) `(iand
					(iand
						(mpbid (Lsyl sx_indCong ,(pair (pair `(Lsyl sx_oList_inj1 ,k) `(Lsyl sx_oList_inj2 ,k)) (pair (list* (rev s e) refl) refl)))
							,(derived (fst (fst 'anr))))
						,(snd (fst 'anr)))
					,(sym j)))))))
		(def F local sxwMarkOf ((D S W K E J class) (dummy x f set)) wff
			#"E. x E. f (sxwDone D S K (sx_dPair (sx_dPair (sx_dName W) (sx_dPair x sx_dNil)) f) J /\ E = sx_dPair x f)")
		(theorem F sxwMarkOfAt ((bound x f set) (D S W K E J class))
			#"sxwMarkOf D S W K E J <-> E. x E. f (sxwDone D S K (sx_dPair (sx_dPair (sx_dName W) (sx_dPair x sx_dNil)) f) J /\ E = sx_dPair x f)"
			'biid)
		(theorem F sxwMarkInv ((D S W K E J class)) #"sxwDone D S (sx_oMark W K) E J -> sxwMarkOf D S W K E J"
			(inverse 'oMark (λ (s k e j derived)
				`(Lsyl (bi2i (!! sxwMarkOfAt x1 f1)) ,(ex '(x1 f1) `(iand
					(mpbid (Lsyl sx_indCong ,(pair (pair s `(Lsyl sx_oMark_inj2 ,k)) (pair (list* (marked `(Lsyl sx_oMark_inj1 ,k) refl) refl) j)))
						,(derived (fst 'anr)))
					,(sym e)))))))

		# -- rd_give

		(def F local sxwGives ((D K class) (dummy x a e j set)) wff
			#"A. x A. a (sx_isDatum x -> sx_isDatum a -> sx_arg1 (rd_give x a K) = sx_tNone /\ A. e A. j (sxwDone D (sx_arg2 (rd_give x a K)) (sx_arg3 (rd_give x a K)) e j -> sxwDone D a K (sx_dPair x e) j))")
		(theorem F sxwGivesAt ((bound x a e j set) (D K class))
			#"sxwGives D K <-> A. x A. a (sx_isDatum x -> sx_isDatum a -> sx_arg1 (rd_give x a K) = sx_tNone /\ A. e A. j (sxwDone D (sx_arg2 (rd_give x a K)) (sx_arg3 (rd_give x a K)) e j -> sxwDone D a K (sx_dPair x e) j))"
			'biid)
		(define (all2 names p) (foldr (λ (x p) `(!! aleqd ,x ,p)) p names))
		(theorem F sxwGivesC ((D K L class)) #"K = L -> (sxwGives D K <-> sxwGives D L)"
			(let ((give (λ (f) `(Lsyl ,f (sxn_syl3 rd_giveEq ,refl ,refl Lid)))))
				(all2 '(x a) `(imeq2d (imeq2d (aneqd (Lsyl Teqeq1 ,(give 'sx_arg1Eq)) ,(all2 '(e j)
					`(imeqd (Lsyl sx_indCong ,(pair (pair (give 'sx_arg2Eq) (give 'sx_arg3Eq)) refl))
						(Lsyl sx_indCong ,(pair (pair refl 'Lid) refl))))))))))
		(define (set p) `(Lsyl sx_indSet ,p))
		(theorem F sxwPlain ((K X A class) (h #"~ sx_head K = sym_oMark"))
			#"(sx_isDatum X /\ sx_isDatum A) /\ sx_isOpen K -> rd_give X A K = sx_rAt sx_tNone (sx_dPair X A) K"
			(tr `(Lsyl sxsGive (iand (Lsyl sx_isOpenSized anr) (iand ,(set (fst 'anl)) (iand ,(set (snd 'anl)) ,(set 'anr))))) '(La1i (ax_mp h ws_ifF))))
		(theorem F sxwRevCons ((X A E class))
			#"(sx_isDatum X /\ sx_isDatum A) /\ xSet E -> rd_rev (sx_dPair X A) E = rd_rev A (sx_dPair X E)"
			(let ((d '(Lsyl (sylc sx_isDatum_dPair anl anr) anl)))
				(tr `(Lsyl sxsRev (iand (Lsyl sx_isDatumSized ,d) (iand ,(set d) anr))) (tr '(Lsyl ws_ifT (La1i sx_headNode))
					`(sylc rd_revEq (La1i sx_arg2Node) (sylc sx_dPair_eq (La1i sx_arg1Node) ,refl))))))
		# K has P and Q of its rd_give: SHIFT : ((x and a are datums, K is open) and what <<x :: a, K>, <e, j>> says) -> <<a, K>, <x :: e, j>>
		(theorem F sxwGivesPlain
			((D K class) (bound x a e j set) (h #"~ sx_head K = sym_oMark")
				(s #"((sx_isDatum x /\ sx_isDatum a) /\ sx_isOpen K) /\ sxwDone D (sx_dPair x a) K e j -> sxwDone D a K (sx_dPair x e) j"))
			#"sx_isOpen K -> sxwGives D K"
			(lets ((g '(iand (iand (Lsyl anr anl) anr) (Lsyl anl anl))) (give `(Lsyl (sxwPlain h) ,g)) (d (λ (p) (downs 1 p)))
					(part (λ (f node) (tr `(Lsyl ,f ,give) `(La1i ,node)))))
				`(Lsyl (bi2i (!! sxwGivesAt x a e j)) (!! iald x (!! iald a (exp (exp (iand ,(part 'sx_arg1Eq 'sx_arg1Node)
					(!! iald e (!! iald j (exp (Lsyl s (iand ,(d g)
						(mpbid (Lsyl sx_indCong ,(pair (pair (d (part 'sx_arg2Eq 'sx_arg2Node)) (d (part 'sx_arg3Eq 'sx_arg3Node))) refl)) anr))))))))))))))
		(define (no-mark k) `(mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne k 'oMark)))
		(theorem F sxwGivesTop ((D class)) #"sxwGives D sx_oTop"
			(lets ((inv '(Lsyl sxwTopInv anr)) (x (fst (fst 'anl))) (a (snd (fst 'anl))))
				`(ax_mp sx_isOpen_oTop (!! sxwGivesPlain x a e j ,(no-mark 'oTop)
					(mpbird (Lsyl sx_indCong ,(pair refl (pair refl (snd inv))))
						(sxwTop ,(set a) (sylc sx_dPair_set ,(set x) (La1i xSetS)) ,(tr (fst inv) `(Lsyl sxwRevCons (iand ,(fst 'anl) (La1i xSetS))))))))))
		(define any '(La1i xSetS))
		(theorem F sxwGivesList ((D class) (b k set)) #"sx_isDatum b -> sx_isOpen k -> sxwGives D (sx_oList b k)"
			(lets ((g (fst (up 1))) (h 'anr) (datums (snd (fst h))) (x (fst (fst g))) (a (snd (fst g))))
				`(exp (Lsyl
					(!! sxwGivesPlain x a e j ,(no-mark 'oList)
						,(open '(Lsyl (bi1i (!! sxwListOfAt i1 f1 j1)) (Lsyl sxwListInv anr))
							(list '(i1 f1 j1) `(mpbird (Lsyl sx_indCong ,(pair refl (pair refl (snd h))))
								(sxwList ,(set a) ,any ,any (sylc sx_dPair_set ,(set x) ,any) ,(fst `(Lsyl sxuDatumsSeq ,datums)) ,any ,any ,datums
									(mpbid (Lsyl sx_indCong ,(pair refl (pair (list* `(Lsyl sxwRevCons (iand ,(fst g) ,any)) refl) refl)))
										,(fst (fst h))))))))
					(sylc sx_isOpen_oList anl anr)))))
		(theorem F sxwGivesMark ((D class) (b k set)) #"sx_isNat b -> sx_isOpen k -> sxwGives D k -> sxwGives D (sx_oMark b k)"
			# the context: b, k, that k has it; the datums x and a; y = the list of the mark's name and x
			(lets ((hyp (up 3)) (b (fst (fst hyp))) (k (snd (fst hyp))) (x (at 3 1)) (a (at 3 2)) (y 'anr) (open-k `(sylc sx_isOpen_oMark ,b ,k))
					(give (tr `(Lsyl sxsGive (iand (Lsyl sx_isOpenSized ,open-k) (iand ,(set x) (iand ,(set a) ,(set open-k)))))
						(tr '(Lsyl ws_ifT (La1i sx_headNode))
							`(sxn_syl3 rd_giveEq ,(tr (list* `(Lsyl sx_dName_eq (La1i sx_arg1Node)) refl) (sym y)) ,refl (La1i sx_arg2Node)))))
					(part (λ (f) `(Lsyl ,f ,give)))
					(is-y `(mpbird (Lsyl sx_indCong ,y) (sylc sx_isDatum_dPair (Lsyl sx_isDatum_dName ,b)
						(sylc sx_isDatum_dPair ,x (La1i sx_isDatum_dNil)))))
					(at-y `(Lmpd ,a (Lmpd ,is-y (Lsyl (!! eal a) (Lsyl (!! eal y) (Lsyl (bi1i (!! sxwGivesAt y a e j)) ,(snd hyp))))))))
				`(exp (exp (Lsyl (bi2i (!! sxwGivesAt x a e j)) (!! iald x (!! iald a (exp (exp
					(!! opsUse y (sylc sx_dPair_set (Lsyl sx_dName_set ,(set (fst (fst (up 2))))) (sylc sx_dPair_set ,any (La1i sx_dNil_set)))
						(iand ,(tr (part 'sx_arg1Eq) (fst at-y))
							(!! iald e (!! iald j (exp (sxwMark ,any ,any ,any ,any ,any ,any
								(mpbid (Lsyl sx_indCong ,(pair refl (pair (list* (down y) refl) refl)))
									(Lmpd (mpbid (Lsyl sx_indCong ,(pair (pair (down (part 'sx_arg2Eq)) (down (part 'sx_arg3Eq))) refl)) anr)
										(Lsyl (!! eal j) (Lsyl (!! eal e) ,(down (snd at-y)))))))))))))))))))))
		(theorem F sxwGivesAll ((D K class)) #"sx_isOpen K -> sxwGives D K"
			(lets ((in (λ (s p) `(sylc (!! sx_abI q v sxwGivesC) ,s ,p))) (of '(Lsyl (!! sx_abE q v sxwGivesC) (Lsyl sx_elOf anr))) (b (fst 'anl)) (k (snd 'anl)))
				`(Lsyl (!! sx_abE q v sxwGivesC) (!! sx_isOpenInd b k
					(ax_mp tru ,(in '(La1i sx_oTop_set) '(La1i sxwGivesTop)))
					(exp (exp ,(in `(sylc sx_oList_set ,any ,any) `(sylc sxwGivesList ,b ,k))))
					(exp (exp ,(in `(sylc sx_oMark_set ,any ,any) `(sxn_syl3 sxwGivesMark ,b ,k ,of))))))))
		(theorem F sxwGiveOf ((D X A K class) (bound e j set))
			#"(sx_isDatum X /\ sx_isDatum A) /\ sxwGives D K -> sx_arg1 (rd_give X A K) = sx_tNone /\ (sxwDone D (sx_arg2 (rd_give X A K)) (sx_arg3 (rd_give X A K)) e j -> sxwDone D A K (sx_dPair X e) j)"
			(lets ((x (at 2 1)) (a 'anr) (g (up 2)) (give `(sxn_syl3 rd_giveEq ,x ,a ,refl)) (part (λ (f) `(Lsyl ,f ,give)))
					(is (λ (e p) `(mpbird (Lsyl sx_indCong ,e) ,p)))
					(at-xa `(Lmpd ,(is a (snd (fst g))) (Lmpd ,(is x (fst (fst g))) (Lsyl (!! eal a) (Lsyl (!! eal x)
						(Lsyl (bi1i (!! sxwGivesAt x a e j)) ,(snd g))))))))
				(gets 0 `((x ,(set (fst 'anl))) (a ,(set (snd 'anl))))
					`(mpbid (aneqd (Lsyl Teqeq1 ,(part 'sx_arg1Eq))
							(imeqd (Lsyl sx_indCong ,(pair (pair (part 'sx_arg2Eq) (part 'sx_arg3Eq)) refl))
								(Lsyl sx_indCong ,(pair (pair a refl) (pair (list* x refl) refl)))))
						(iand ,(fst at-xa) (Lsyl (!! eal j) (Lsyl (!! eal e) ,(snd at-xa))))))))
		(theorem F sxwGive ((D X A K class) (bound e j set))
			#"(sx_isDatum X /\ sx_isDatum A) /\ sx_isOpen K -> sx_arg1 (rd_give X A K) = sx_tNone /\ (sxwDone D (sx_arg2 (rd_give X A K)) (sx_arg3 (rd_give X A K)) e j -> sxwDone D A K (sx_dPair X e) j)"
			'(Lsyl (!! sxwGiveOf e j) (iand anl (Lsyl sxwGivesAll anr))))
		(theorem F sxwGivesZero ((K class)) #"sx_isOpen K -> sxwGives mz K" 'sxwGivesAll)
		(theorem F sxwGiveNone ((X A K class)) #"(sx_isDatum X /\ sx_isDatum A) /\ sx_isOpen K -> sx_arg1 (rd_give X A K) = sx_tNone"
			(fst '(Lsyl (!! sxwGiveOf e j) (iand anl (Lsyl sxwGivesZero anr)))))
		# an open list has its parts
		(def F local sxwPartsOf ((K class)) wff
			#"sx_head K = sym_oList -> K = sx_oList (sx_arg1 K) (sx_arg2 K) /\ (sx_isDatum (sx_arg1 K) /\ sx_isOpen (sx_arg2 K))")
		(theorem F sxwPartsC ((K L class)) #"K = L -> (sxwPartsOf K <-> sxwPartsOf L)"
			'(imeqd (Lsyl Teqeq1 sx_headEq) (aneqd (sylc sxrEqC Lid (sylc sx_oList_eq sx_arg1Eq sx_arg2Eq))
				(aneqd (Lsyl sx_indCong sx_arg1Eq) (Lsyl sx_indCong sx_arg2Eq)))))
		(theorem F sxwParts ((K class)) #"sx_isOpen K -> sx_head K = sym_oList -> K = sx_oList (sx_arg1 K) (sx_arg2 K) /\ (sx_isDatum (sx_arg1 K) /\ sx_isOpen (sx_arg2 K))"
			(lets ((in (λ (s p) `(sylc (!! sx_abI q v sxwPartsC) ,s ,p))) (one '(La1i sx_arg1Node)) (two '(La1i sx_arg2Node))
					(no (λ (k) `(exp (sylc absurd (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne k 'oList))) anr)))))
				`(Lsyl (!! sx_abE q v sxwPartsC) (!! sx_isOpenInd b k
					(ax_mp tru ,(in '(La1i sx_oTop_set) (no 'oTop)))
					(exp (exp ,(in `(sylc sx_oList_set ,any ,any) `(a1d (iand(sylc sx_oList_eq ,(sym one) ,(sym two))
						(iand (mpbird (Lsyl sx_indCong ,one) ,(fst 'anl)) (mpbird (Lsyl sx_indCong ,two) ,(snd 'anl))))))))
					(exp (exp ,(in `(sylc sx_oMark_set ,any ,any) (no 'oMark))))))))
))
