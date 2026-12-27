# The row of a pair of rank 1 from `go` on and from any state, with the number of changes that its op makes
(define-library (backend baseline proof pairgoes)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx text terms) ex open)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof objects) add-public)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof pairs) all-by ones twos threes dos)
		(prefix (only (backend baseline proof every) F) backend/baseline/proof/every:)
		(prefix (only (backend baseline proof rowgoes) F) backend/baseline/proof/rowgoes:)
		(prefix (only (backend baseline proof tolled-objects) F) backend/baseline/proof/tolled-objects:)
		(prefix (only (backend baseline proof pairpays) F row-steps) backend/baseline/proof/pairpays:)
		(prefix (only (backend baseline proof fitted) F) backend/baseline/proof/fitted:))
	(export F objects-ready member-of)
	(begin
		(define F (unit "backend/baseline/proof/pairgoes"))
		(import-unit F backend/baseline/proof/every:F)
		(import-unit F backend/baseline/proof/rowgoes:F)
		(import-unit F backend/baseline/proof/tolled-objects:F)
		(import-unit F backend/baseline/proof/pairpays:F)
		(import-unit F backend/baseline/proof/fitted:F)
		(define (str . parts) (foldr string-append "" parts))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (sym-of . xs) (string->symbol (apply str xs)))
		(define S 'xSetS)
		(define zero (num 0))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		# --What an op changes: only 1 number, which is small, and its item has all its words read
		(define any-block (offset "blc_any-block"))
		(define fill (offset "blc_op-fill"))
		(define (raised ks) (map (λ (k) (+ k any-block)) ks))
		(define still (append (raised dos) '(51 52 57 58 76 78 79 80)))
		(define naming (append '(38 39 48 74 75 77) (append (raised ones) (append (raised twos) (raised threes)))))
		(define (is-in ks) (all-by (λ (x r) (str "(" x #" \/ " r ")")) (map (λ (k) (str "I = " (number-text k))) ks)))
		(theorem F bpr_spendsAll ((I E C class))
			(str "bpr_spends I E C -> (I = " (number-text any-block) #" /\ C = E) \/ ((" (is-in still) #" /\ C = mz) \/ (" (is-in naming) #" /\ C = u1))") 'Lid)
		# from the proof SPENDS, by a CASE for each op, which gets the op, that `I` is it and what `C` is then
		(define (by-op spends case)
			(let ((of (λ (ks) `(exp (Lmpd ,(on 'anr 'anl) ,(all-by (λ (p r) `(eord ,p ,r)) (map (λ (k) `(exp ,(case k 'anr (on 'anl 'anr 'anr)))) ks)))))))
				`(Lmpd (Lsyl bpr_spendsAll ,spends) (eord (exp ,(case any-block (on 'anr 'anl) (on 'anr 'anr))) (eord ,(of still) ,(of naming))))))
		(define (up-from op k) (if (= op any-block) (up (- k 1)) (up k)))
		(theorem F bpr_spendsSame ((I E C D class)) #"bpr_spends I E C /\ bpr_spends I E D -> C = D"
			(by-op 'anl (λ (op i-is c-is) `(mEqTrd ,c-is (opsSym (Lsyl ,(sym-of "bld_spends" (number->string op)) (mpbid (Lsyl bld_makesC ,i-is) ,(pth (up-from op 2) 'anr))))))))
		(define (few c) (str "(pNat " c #" /\ ~ paLT (pAdd E u1) " c ")"))
		(theorem F bpr_fewC ((C D E class)) (str "C = D -> (" (few "C") " <-> " (few "D") ")") (proof (by congr)))
		(theorem F bpr_fewNone ((E class)) (str "pNat E -> " (few "mz")) '(:steps (by lia)))
		(theorem F bpr_fewOne ((E class)) (str "pNat E -> " (few "u1")) '(:steps (by lia)))
		(theorem F bpr_fewAll ((E class)) (str "pNat E -> " (few "E")) '(:steps (by lia)))
		(theorem F bpr_spendsFew ((I E C class)) (str #"pNat E /\ bpr_spends I E C -> " (few "C"))
			(by-op 'anr (λ (op _ c-is) `(mpbird (Lsyl bpr_fewC ,c-is) (Lsyl ,(cond ((= op any-block) 'bpr_fewAll) ((memv op still) 'bpr_fewNone) (else 'bpr_fewOne)) ,(pth (up-from op 2) 'anl))))))
		(theorem F bpr_opFirstC ((I J K class)) "I = J -> (paLT I K <-> paLT J K)" (proof (by congr)))
		(theorem F bpr_spendsFirst ((I E C class)) "bpr_spends I E C -> paLT I blc_op_fill"
			(by-op 'Lid (λ (op i-is _) `(mpbird (Lsyl bpr_opFirstC ,i-is) (La1i ,(bkM-lt op fill))))))

		# --The same of its item
		(theorem F bld_makesAll ((Fi E D class) (bound o q set)) #"bld_makes Fi E D -> E. o E. q (Fi = pr o q /\ bpr_spends o E D)" (named 'Lid))
		(theorem F bld_makesSome ((Fi E class) (bound o q c set)) #"Fi = pr o q /\ bpr_spends o E c -> E. c bld_makes Fi E c" (named (ex '(c o q) 'Lid)))
		(define F (add-public F 'bld_makesFew '((Fi E D class)) (str #"pNat E /\ bld_makes Fi E D -> " (few "D"))
			(named (open '(Lsyl (!! bld_makesAll o q) anr) (list '(o q) `(Lsyl bpr_spendsFew (iand ,(on 'anl 'anl) ,(on 'anr 'anr))))))))
		(define F (add-public F 'bld_makesDrawn '((Fi E D class)) "bld_makes Fi E D -> blt_drawn Fi E = E"
			(named (open '(Lsyl (!! bld_makesAll o q) Lid) (list '(o q) `(Lsyl (!! bcn_drawnAll j w) ,(ex '(o q) `(iand ,(on 'anr 'anl) (Lsyl bpr_spendsFirst ,(on 'anr 'anr))))))))))

		# --A row of any rank with any number of changes from its own on. The variable of `blr_liftAny` is what is left of them
		(define any-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Ts Yn P L R N))
		(define (lift rn kt kc bl)
			(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Ts Yn " rn " " kt " " kc " " bl " P L R N b"))
		(define (any-row kt kc bl) (str "bli_rowAny J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Ts Yn P L R N " kt " " kc " " bl " b"))
		(define F (put F 'decls (cons (list 'def 'bli_rowAny 'pub
			(def-text 'bli_rowAny `((,@any-classes Kt Kc Bl class) (b set) (dummy r set)) 'wff (str "A. r " (lift "r" "Kt" "Kc" "Bl"))) #false) (get F 'decls '()))))
		(define F (add-theorem F 'bli_rowAnyAll `((,@any-classes Kt Kc Bl class) (b set) (bound r set)) (str (any-row "Kt" "Kc" "Bl") " -> A. r " (lift "r" "Kt" "Kc" "Bl")) (named 'Lid)))
		(define F (add-theorem F 'bli_rowAnyC `((,@any-classes Rn Kt Kc Bl class) (b r set)) (str "r = Rn -> (" (lift "r" "Kt" "Kc" "Bl") " <-> " (lift "Rn" "Kt" "Kc" "Bl") ")") '(:steps (by congr))))
		(define F (add-theorem F 'bli_rowAnyAt `((,@any-classes Rn Kt Kc Bl class) (b set) (bound r set) (hRn "xSet Rn")) (str (any-row "Kt" "Kc" "Bl") " -> " (lift "Rn" "Kt" "Kc" "Bl"))
			(wits '((r hRn)) `(mpbid (Lsyl bli_rowAnyC ,(at 1 1)) (Lsyl (!! eal r) (Lsyl (!! bli_rowAnyAll r) ,(up 1)))))))
		(define F (add-public F 'bli_rowGoes `((,@any-classes Rn Kt Kd Kc Oo Qo Bl class) (b set) (hM "xSet M") (hA "xSet A") (hOo "xSet Oo") (hQo "xSet Qo") (hBl "xSet Bl"))
			(str #"(((blr_rowed J A L /\ pNat Kt) /\ (Fi = pr Oo Qo /\ blb_row Oo Bl)) /\ ((pNat Kd /\ pNat Kc) /\ ~ paLT Kd Kc)) /\ " (any-row "Kt" "Kc" "Bl") " -> "
				(lift "Rn" "(pAdd (Tb1 (Tb1 u2)) Kt)" "Kd" "bln_go"))
			(let ((given (λ way (apply on (append '(anl anl) way)))) (nats (on 'anl 'anr 'anl)))
				(named `(Lmpd (Lsyl (!! blt_gap t) (iand (iand ,(snd nats) ,(fst nats)) ,(on 'anl 'anr 'anr))) (!! opsElim t (exp
					(Lsyl (blr_liftGo hM hA hOo hQo hBl) (iand (iand (iand ,(given 'anl 'anl 'anl) ,(given 'anl 'anr)) ,(given 'anl 'anl 'anr))
						(Lsyl blr_liftFewer (iand (iand (iand (Lsyl ,(snd nats) anl) (Lsyl indNatCv ,(on 'anr 'anl))) (opsSym ,(on 'anr 'anr)))
							(Lsyl (!! bli_rowAnyAt r1 blm_addSet) ,(on 'anl 'anr)))))))))))))

		# --A lift of rank 1
		(define word-steps "(pAdd (pMul u80 E) u400)")
		(define (one-lift rest) (str "bpr_lift " rest))
		(define whole (one-lift "J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Ts Yn P L R N b"))
		(define some-row
			(str #"E. o E. q E. g E. k E. c (((Fi = pr o q /\ blb_row o g) /\ (bpr_spends o E c /\ (pNat k /\ ~ paLT c k))) /\ " (any-row word-steps "k" "g") ")"))
		(define F (add-theorem F 'bli_liftSome `((,@any-classes class) (b set) (bound o q g k c set)) (str whole " -> " some-row) (named 'Lid)))
		(theorem F bli_moreC ((C D K class)) "C = D -> (~ paLT C K <-> ~ paLT D K)" (proof (by congr)))
		(define F (add-public F 'bli_objectGoes `((,@any-classes Kd Rn class) (b set) (hM "xSet M") (hA "xSet A"))
			(str #"((blr_rowed J A L /\ pNat E) /\ bld_makes Fi E Kd) /\ " whole " -> " (lift "Rn" (str "(pAdd (Tb1 (Tb1 u2)) " word-steps ")") "Kd" "bln_go"))
			(let* ((given (λ way (apply on (append '(anl anl) way)))) (makes (given 'anr)) (row (λ way (apply on (append '(anr anl) way)))) (few-of `(Lsyl bld_makesFew (iand ,(given 'anl 'anr) ,makes)))
					(kd-is `(Lsyl bpr_spendsSame (iand (Lsyl (!! bld_makesOf o1 q1x ,S ,S) (iand ,(row 'anl 'anl) ,makes)) ,(row 'anr 'anl)))))
				(named (open '(Lsyl (!! bli_liftSome o q g k c) anr) (list '(o q g k c)
					`(Lsyl (bli_rowGoes hM hA ,S ,S ,S) (iand (iand (iand (iand ,(given 'anl 'anl) (Lsyl bpr_mostNat ,(given 'anl 'anr))) ,(row 'anl))
						(iand (iand ,(fst few-of) ,(row 'anr 'anr 'anl)) (mpbird (Lsyl bli_moreC ,kd-is) ,(row 'anr 'anr 'anr)))) ,(on 'anr 'anr)))))))))

		# --What all pairs ask, for any state
		(define ready-args "A B C O S Nb Ev Eh Lo Bs")
		(define objects-ready (str "bli_objectsReady " ready-args))
		(define ready-text
			(str #"((((blr_quiet A B C S Nb Ev Eh Lo /\ blr_learns A B C S Nb Ev Eh Lo) /\ (blr_above Ev A /\ blr_renews A Nb Ev Eh)) /\ blr_calledThere A Lo) /\ blr_tallies A Nb Lo (blr_objectPairs Bs)) /\ "
				#"((blr_knowsOn A Bs Ev Lo /\ blr_atLeast Eh A) /\ bls_order A B C O S)"))
		(def F pub bli_objectsReady ((A B C O S Nb Ev Eh Lo Bs class)) wff ready-text)
		(theorem F bli_readyAll ((A B C O S Nb Ev Eh Lo Bs class)) (str objects-ready " -> " ready-text) 'Lid)
		(define (needs z) (str #"(((((blr_quiet A B C S Nb Ev Eh Lo /\ blr_learns A B C S Nb Ev Eh Lo) /\ ((blr_above Ev A /\ blr_between B C " z #") /\ blr_renews A Nb Ev Eh)) /\ blr_calledThere A Lo) /\ blr_tallies A Nb Lo (blr_objectPairs Bs))"
			#" /\ (blr_knowsOn A Bs Ev Lo /\ blr_atLeast Eh A))"))
		(define needs-is (str "((bpr_fits A B C S Z Nb Ev Eh Lo" #" /\ blr_tallies A Nb Lo (blr_objectPairs Bs)) /\ (blr_knowsOn A Bs Ev Lo /\ blr_atLeast Eh A))"))
		(theorem F bli_needsSet ((A B C S Z Nb Ev Eh Lo Bs class)) (str (needs "Z") " -> " needs-is) 'Lid)
		(theorem F bli_readyNeeds ((A B C O S Z Nb Ev Eh Lo Bs class)) (str objects-ready #" /\ blr_between B C Z -> " needs-is)
			(let ((had (λ way (apply pth (cons '(Lsyl bli_readyAll anl) way)))))
				`(Lsyl bli_needsSet (iand (iand (iand (iand ,(had 'anl 'anl 'anl 'anl) (iand (iand ,(had 'anl 'anl 'anl 'anr 'anl) anr) ,(had 'anl 'anl 'anl 'anr 'anr))) ,(had 'anl 'anl 'anr)) ,(had 'anl 'anr)) ,(had 'anr 'anl)))))
		(theorem F bli_readyFirst ((A B C O S Nb Ev Eh Lo Bs class)) (str objects-ready " -> blr_between B C B")
			(let* ((order '(Lsyl bli_readyAll Lid)) (nat-b (pth order 'anr 'anr 'anl 'anl 'anr)))
				`(iand ,nat-b (iand (Lsyl bli_selfLess ,nat-b) ,(pth order 'anr 'anr 'anr 'anl 'anr)))))
		(define (member-of y) (str "pr (pr " y #" (pr (blt_with Fi E X) Is)) (pr Yn Ts) e. blr_objectPairs Bs"))
		(define item-sets '((hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hIs "xSet Is") (hY "xSet Y") (hE "xSet E") (hX "xSet X") (hDp "blr_pushesLow A Dp")
			(hFi "xSet Fi") (hYn "xSet Yn") (hTs "xSet Ts")))

		# --Each pair has a row, so its op makes some number of changes
		(define empty-lift (one-lift "mz mz mz mz A B C O S mz mz mz mz mz mz mz B mz mz mz mz mz Nb mz mz Dp Ev Eh Lo Fi E X Is Y mz Ts Yn mz mz mz mz b"))
		(define F (add-theorem F 'bli_emptyMakes `((A B C O S Nb Dp Ev Eh Lo Fi E X Is Y Ts Yn class) (bound b o q g k c set)) (str empty-lift " -> E. c bld_makes Fi E c")
			(named (open '(Lsyl (!! bli_liftSome o q g k c) Lid) (list '(o q g k c) `(Lsyl (!! bld_makesSome o q c) (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anr 'anl 'anr 'anl))))))))
		(define F (add-public F 'bli_objectMakes `((A B C O S Nb Dp Ev Eh Lo Fi E X Is Y Ts Yn Bs class) (bound c set) ,@item-sets) (str objects-ready #" /\ " (member-of "Y") " -> E. c bld_makes Fi E c")
			(named `(Lsyl (!! bli_emptyMakes b0 o q g k c) (Lsyl (blr_objectPairsLift ,zero hA hB hC hO ,zero hB hIs hY ,zero hE hX hDp hFi hYn hTs)
				(iand (Lsyl bli_readyNeeds (iand anl (Lsyl bli_readyFirst anl))) anr))))))

		# --What the memory knows with the number `Cn` of names
		(theorem F bli_fittingIs ((C H class)) #"blr_fitting C H -> blr_single H /\ pr blc_names C e. H" 'Lid)
		(theorem F bli_fittingSet ((C H class)) #"blr_single H /\ pr blc_names C e. H -> blr_fitting C H" 'Lid)
		(theorem F bli_sizedFits ((A Ev Cn M Y class) (hM "xSet M") (hY "xSet Y")) #"blr_above Ev A /\ pr M Y e. blr_sized Ev A Cn -> pr M Y e. blr_ranked A /\ blr_fitting Cn Y"
			(let* ((out '(Lsyl (blr_sizedOut hM hY) anr)) (ranked `(Lsyl (blr_aboveAt hM hY) (iand anl ,(fst (fst out))))))
				`(iand ,ranked (Lsyl bli_fittingSet (iand (Lsyl (blr_rankSingle hM hY) ,ranked) ,(snd out))))))

		# --From any state, for an item that opens nothing or is the start, and for another one with whatever is known in front of it
		(define anylift-args '(J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Fi E X Is Y Ts Yn Kd P L R Bs Cn))
		(define (anylift y steps) (str "bli_anylift J Vf A B C O S Ls Ad Nb Zs Dp (blr_sized Ev A Cn) Eh Lo Fi E X Is " y " Ts Yn Kd " steps " P L R b"))
		(define all-steps (str "(pAdd (Tb1 (Tb1 u2)) " word-steps ")"))
		(define F (add-theorem F 'bli_anyliftC `((,@anylift-args Pc Pd class) (b set)) (str "Pc = Pd -> (" (anylift "Y" "Pc") " <-> " (anylift "Y" "Pd") ")") '(:steps (by congr))))
		(theorem F bli_drawnSteps ((D E class)) (str "D = E -> pAdd (Tb1 (Tb1 u2)) (pAdd (pMul u80 D) u400) = " all-steps) (proof (by congr)))
		(define own-state '(m1 v1 k1 g1 h1 w1 z1 f1 p1 s1 d1 i1 q1x r1 u1x n1))
		(define rowed #"((pNat E /\ blr_rowed J A L) /\ bld_makes Fi E Kd)")
		# at 1 state 1 is what is given, 2 that the branches fit it and 3 what the memory knows
		(define (given . way) (apply on (append '(anl anl) way)))
		(define ready (given 'anl 'anl))
		(define (in-ready . way) (apply pth (cons `(Lsyl bli_readyAll ,ready) way)))
		(define known `(Lsyl (bli_sizedFits ,S hY) (iand ,(in-ready 'anl 'anl 'anl 'anr 'anl) anr)))
		# from the lift LIFTED of rank 1 by `Ev` itself, where FITTING is what the names of the pair are in front of it, of which PAIR proves the member with the set FRONT
		(define (from-lift fitting pair front lifted)
			`(mpbird (Lsyl bli_anyliftC (Lsyl bli_drawnSteps (Lsyl bld_makesDrawn ,(on 'anl 'anr 'anr)))) (Lsyl (!! bli_anyliftSet ,@own-state) ,(all-in own-state `(exp (Lsyl blr_liftEver (exp
				(Lsyl (blr_sizedLift ,S hY hYn) (iand
					(iand (exp (Lsyl ,(snd `(Lsyl bli_fittingIs (Lsyl (blr_objectPairsFit hCn ,front (xSetP (xSetP hFi (xSetP hE hX)) hIs) hYn hTs) (iand ,pair ,fitting)))) anl)) ,(in-ready 'anr 'anl 'anr))
					(Lsyl (bli_objectGoes ,S hA) (iand (iand (iand ,(given 'anl 'anr 'anl 'anr) ,(given 'anl 'anr 'anl 'anl)) ,(given 'anl 'anr 'anr)) ,lifted)))))))))))
		(define at-state `(,S hA hB hC hO ,S ,S hIs hY ,S hE hX hDp hFi hYn hTs))
		(define ready-now `(Lsyl bli_readyNeeds (iand ,ready ,(on 'anl 'anr))))
		(define F (add-public F 'bli_objectAnylift `((,@anylift-args class) (b set) ,@item-sets (hCn "xSet Cn"))
			(str "(" objects-ready #" /\ " rowed #") /\ " (member-of "Y") " -> " (anylift "Y" backend/baseline/proof/pairpays:row-steps))
			(named (from-lift (snd known) (given 'anr) 'hY `(Lsyl (blr_objectPairsLift ,@at-state) (iand ,ready-now ,(given 'anr)))))))
		(define F (add-public F 'bli_objectAnyliftOpen `((,@anylift-args Hk class) (b set) (bound t set) ,@item-sets (hCn "xSet Cn") (hHk "xSet Hk"))
			(str "(" objects-ready #" /\ " rowed #") /\ (blr_fitting Cn Hk /\ (" (member-of "Hk") #" /\ (blt_opens (blt_with Fi E X) /\ ~ E. t Fi = pr blc_op_start t))) -> "
				(anylift "Y" backend/baseline/proof/pairpays:row-steps))
			(let* ((fitting (given 'anr 'anl))
					(room `(Lsyl (blr_fitsRoom hCn ,S hY) (iand ,(fst known) (iand ,(snd `(Lsyl bli_fittingIs ,(snd known))) ,fitting)))))
				(named (from-lift fitting (given 'anr 'anr 'anl) 'hHk
					`(Lsyl (!! blr_objectPairsOpen t ,@at-state hHk) (iand (iand ,ready-now (exp (Lsyl (iand ,room ,(fst `(Lsyl bli_fittingIs ,fitting))) anl))) ,(given 'anr 'anr))))))))
	))
