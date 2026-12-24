# All copies are whole: they are a store of objects, with their addresses for names
(define-library (backend collector proof done)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym meet any-set)
		(prefix (only (backend collector proof scan) F) backend/collector/proof/scan:)
		(prefix (only (backend collector proof image) F) backend/collector/proof/image:)
		(prefix (only (backend collector proof pure) F) backend/collector/proof/pure:)
		(prefix (only (backend object proof envs) F) backend/object/proof/envs:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/done"))
		(import-unit F backend/collector/proof/scan:F)
		(import-unit F backend/collector/proof/image:F)
		(import-unit F backend/collector/proof/pure:F)
		(import-unit F backend/object/proof/envs:F)
		(define str string-append)

		# --What a word stands for
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define word (pS (num 0) (num 64)))
		(define (code s b) (pS (num 0) s b))
		(theorem F cgc_anyE ((L F class) (x y set) (bound o s b set))
			#"obl_any L F x y -> E. o (x = yo_ofObj o /\ obl_entry F o y) \/ E. s E. b (x = yo_ofCode s b /\ obl_entry L (pr s b) y)"
			(let* ((content (λ (rest) (snd `(xInjD ,any-set ,V ,any-set ,rest (Lsyl anl anr))))) (y-is (snd `(xInjD ,word ,V ,word ,V (Lsyl anr anr))))
					(entry (λ (k) `(mpbird ,(congr 'congr_obl_entry same same y-is) anl)))
					(not-any (λ (ty v ne p) `(sylc absurd (La1i ,ne) ,(sym (fst `(xInjD ,any-set ,V ,ty ,v ,p)))))))
				(named `(eori (eori (eori
					(!! eex n (!! eex u ,(not-any (pS (num 0) V) V `(cgf_bvNe ,V) 'anl)))
					(!! eex t (!! eex c (!! eex w ,(not-any (pS (num 1) from-set) V `(cgf_codeNe ,from-set) '(Lsyl anl anr))))))
					(!! eex a (!! eex w (orld ,(put-names '() `((o ,V)) (λ (lf eq) (lf '(and (= x (yo_ofObj o)) (obl_entry F o y)) `(iand ,(content (pS (num 1) V)) ,(entry V)))))))))
					(!! eex t (!! eex c (!! eex w (orrd ,(put-names '() `((s ,V) (b ,V)) (λ (lf eq)
						(lf '(and (= x (yo_ofCode s b)) (obl_entry L (pr s b) y)) `(iand ,(content (code V V)) ,(entry (pS V V))))))))))))))
		(theorem F cgc_addrsAt ((I A class) (bound o w e set)) #"cgc_addrs I A -> (pr o w e. A <-> o = w /\ E. e pr o e e. I)" (named `(Lsyl ,(inst '(o w)) anr)))
		(theorem F cgc_addrsSelf ((I A class) (y set) (bound e set)) #"cgc_addrs I A -> E. e pr y e e. I -> pr y y e. A"
			(named `(exp (!! opsUse o (La1i ,V) (!! opsUse w (La1i ,V) (sylc xElL (sylc xPairEq anlr anr)
				(mpbird (Lsyl (!! cgc_addrsAt o w e) ,(up 3)) (iand (mEqTrd anlr (opsSym anr)) ,(mps '(!! cgc_domC e) '(opsSym anlr) (at 3 1))))))))))
		(theorem F cgc_inOf ((F I J class) (o y set) (bound e set)) #"cgf_heap F I J -> pr o y e. F -> E. e pr y e e. J"
			(of-names `((p ,V) (q ,V)) '(imp (cgf_heap F I J) (imp (wcel (pr p q) F) (ex e (wcel (pr q e) J)))) `(exp ,(snd (mps '(!! cgf_heapIn p q e) 'anl 'anr)))))
		(theorem F pub cgc_anyDone ((L I F J B class) (x y set) (bound z set))
			#"cgf_heap F I J /\ cgc_addrs J B -> obl_any L F x y -> E. z (cgf_any F x z /\ obl_any L B z y)"
			(let* ((x-is (fst (at 2 1))) (entry (snd (at 2 1))) (z-is 'anr)
					(value (λ (p) `(mpbird ,(congr 'congr_obl_val same same `(Lsyl xEq2 ,z-is) same) ,p))))
				`(exp (Lmpd (Lsyl (!! cgc_anyE o s b) anr) (eord
					,(elim '(o) `(!! xPut z ,(pS (num 1) V) (iand
						,(with-names `((p ,V) (q ,V)) (λ (lf eq) `(Lsyl (!! cgf_anyObj p q) (iand ,(lf '(wcel (pr p q) F) (snd entry))
							(iand ,(lf '(= x (yo_ofObj p)) x-is) ,(lf '(= z (yo_ofObj q)) z-is))))))
						,(value `(Lsyl (obl_valObjI ,V ,V) (iand ,(fst entry)
							,(mps '(!! cgc_addrsSelf e) (snd (up 3)) (mps '(!! cgc_inOf e) (fst (up 3)) (snd entry)))))))))
					,(elim '(s b) `(!! xPut z ,(code V V) (iand (Lsyl (!! cgf_anyCode s b) (iand ,x-is ,z-is))
						,(value `(Lsyl (obl_valOfCodeI ,V ,V ,V) ,entry))))))))))

		# --The slots of a copy
		(def F local cgc_put ((F S class) (dummy i y x set)) class #"relationClass i y (E. x (pr i x e. S /\ cgf_any F x y))")
		(def F local cgc_known ((F S class) (dummy i x y set)) wff #"A. i A. x (pr i x e. S -> E. y cgf_any F x y)")
		(theorem F cgc_putC ((F S class) (a b i y set) (bound x set))
			#"a = i /\ b = y -> (E. x (pr a x e. S /\ cgf_any F x b) <-> E. x (pr i x e. S /\ cgf_any F x y))" (proof (by congr)))
		(theorem F cgc_putAt ((F S class) (i y set) (bound x set)) #"pr i y e. cgc_put F S <-> E. x (pr i x e. S /\ cgf_any F x y)"
			`(ibii (Lsyl (!! eex a (!! eex b (mpbid (Lsyl cgc_putC anl) anr))) (!! xRelE a b ,V ,V))
				(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V (iand (iand anlr anr) (mpbird (Lsyl cgc_putC (iand anlr anr)) anll)))))))
		(theorem F cgc_knownAt ((F S class) (bound i x y set)) #"cgc_known F S -> pr i x e. S -> E. y cgf_any F x y" (named (inst '(i x))))
		(theorem F cgc_putSlots ((F S class)) #"cgc_known F S -> cgf_slots F S (cgc_put F S)"
			(named `(iand
				,(all '(i x) `(exp (Lmpd ,(mps '(!! cgc_knownAt i x y) 'anl 'anr) (!! eximd y (exp (iand anr
					(Lsyl (bi2i (!! cgc_putAt x)) (Lsyl (!! iex x) (iand anlr anr)))))))))
				,(all '(i y) `(La1i (Lsyl (!! eximi x (iand anr anl)) (bi1i (!! cgc_putAt x))))))))
		(theorem F cgc_putFills ((F S R class)) #"(cgf_names F /\ cgc_fills S R) /\ cgc_known F S -> cgc_fills (cgc_put F S) R"
			(named `(iand
				,(all '(i y z) `(exp (exp (Lmpd (Lsyl (bi1i (!! cgc_putAt x)) anlr) ,(elim '(x) `(Lmpd (Lsyl (bi1i (!! cgc_putAt u)) ,(at 3 2)) ,(elim '(u)
					(mps 'cgf_anyFun (pth (up 4) 'anl 'anl) (snd (at 4 3)) (snd (at 4 4)) (mps '(!! cgc_fillsFun i x u) (pth (up 4) 'anl 'anr) (fst (at 4 3)) (fst (at 4 4)))))))))))
				,(all '(i) `(ibid
					(!! opsElim y (exp (Lmpd (Lsyl (bi1i (!! cgc_putAt x)) anr) ,(elim '(x)
						`(mpbid (Lsyl (!! cgc_fillsDom i x) ,(pth (up 2) 'anl 'anr)) (Lsyl (!! iex x) (Lsyl anl anr)))))))
					(exp (Lmpd (mpbird (Lsyl (!! cgc_fillsDom i x) ,(pth 'anl 'anl 'anr)) anr) ,(elim '(x)
						`(Lmpd ,(mps '(!! cgc_knownAt i x y) (pth (up 2) 'anr) 'anr) (!! eximd y (exp (Lsyl (bi2i (!! cgc_putAt x)) (Lsyl (!! iex x) (iand anlr anr))))))))))))))
		(theorem F cgc_putSet ((F S R class) (bound z set)) #"pNat R /\ cgc_fills (cgc_put F S) R -> E. z z = cgc_put F S"
			(named `(Lsyl (!! seq_materialize z) (Lsyl (!! cgc_fillsSeq t i b) (iand Lid (La1i (!! ax_gen t (Lsyl (!! eximi i (!! eximi b anl)) (bi1i relationBit)))))))))

		# --The store of the copies
		(define (ghost-at a b) (str "E. v E. k E. r E. b E. d E. s ((pr v " a " e. F /\\ yo_has H v k r b s d) /\\ " b " = yo_object k r b (cgc_put F s) d)"))
		(def F local cgc_ghost ((F H class) (dummy w e v k r b d s set)) class (str "relationClass w e (" (ghost-at "w" "e") ")"))
		(theorem F cgc_ghostC ((F H class) (x y w e set) (bound v k r b d s set)) (str "x = w /\\ y = e -> (" (ghost-at "x" "y") " <-> " (ghost-at "w" "e") ")") (proof (by congr)))
		(theorem F cgc_ghostAt ((F H class) (w e set) (bound v k r b d s set)) (str "pr w e e. cgc_ghost F H <-> " (ghost-at "w" "e"))
			`(ibii (Lsyl (!! eex x (!! eex y (mpbid (Lsyl cgc_ghostC anl) anr))) (!! xRelE x y ,V ,V))
				(Lsyl (!! xRelI x y ,V ,V) (!! xPut x ,V (!! xPut y ,V (iand (iand anlr anr) (mpbird (Lsyl cgc_ghostC (iand anlr anr)) anll)))))))
		(theorem F cgc_mapInj ((I F class) (bound v w n set)) #"cgc_map I F -> pr v n e. F -> pr w n e. F -> v = w" (named `(Lsyl ,(inst '(v w n)) ,(pth 'anr 'anr 'anr))))
		(theorem F cgc_putC2 ((F S T class)) #"S = T -> cgc_put F S = cgc_put F T" (proof (by congr)))
		(define obj (pS V V V V V))
		(theorem F cgc_objKind ((k r b s d l f t e u set)) #"yo_object k r b s d = yo_object l f t e u -> k = l" (fst `(xInjD ,V ,(pS V V V V) ,V ,(pS V V V V) Lid)))
		# the object of 1 name, with other slots
		(theorem F cgc_objSame ((I class) (k r b s d l f t e u w set) (bound v set))
			#"cgc_sound I /\ v = w -> yo_has I v k r b s d -> yo_has I w l f t e u -> (k = l /\ ((r = f /\ b = t) /\ (s = e /\ d = u)))"
			`(exp (exp (Lsyl (iand cgc_objKind obl_objInj) ,(mps `(!! cgc_soundEq v ,obj ,obj) (pth (up 2) 'anl) (at 2 1)
				`(sylc xElL (Lsyl xEq1 ,(sym (pth (up 2) 'anr))) anr))))))
		(theorem F cgc_ghostTwo ((F H class) (k r b s m l f t g u d e set) (bound v p w set))
			#"cgc_map H F /\ cgc_sound H -> (pr v w e. F /\ yo_has H v k r b s m) /\ d = yo_object k r b (cgc_put F s) m -> (pr p w e. F /\ yo_has H p l f t g u) /\ e = yo_object l f t (cgc_put F g) u -> d = e"
			(let* ((one (at 2 1)) (two (at 2 2)) (v-is (mps '(!! cgc_mapInj v p w) (pth (up 2) 'anl) (pth one 'anl 'anl) (pth two 'anl 'anl)))
					(eqs (mps '(!! cgc_objSame v) `(iand ,(pth (up 2) 'anr) ,v-is) (pth one 'anl 'anr) (pth two 'anl 'anr))))
				`(exp (exp (mEqTrd ,(snd one) (mEqTrd
					,(congr 'congr_yo_object (pth eqs 'anl) (pth eqs 'anr 'anl 'anl) (pth eqs 'anr 'anl 'anr) `(Lsyl cgc_putC2 ,(pth eqs 'anr 'anr 'anl)) (pth eqs 'anr 'anr 'anr))
					,(sym (snd two))))))))
		(theorem F cgc_ghostOne ((F H class)) #"cgc_map H F /\ cgc_sound H -> cgc_one (cgc_ghost F H)"
			(named (all '(w d e) `(exp (exp (Lmpd (Lsyl (bi1i (!! cgc_ghostAt v k r b m s)) anlr) ,(elim '(v k r b m s)
				`(Lmpd (Lsyl (bi1i (!! cgc_ghostAt p l f t u g)) ,(at 3 2)) ,(elim '(p l f t u g) (mps '(!! cgc_ghostTwo v p w) (up 4) (at 4 3) (at 4 4)))))))))))
		(define is-store #"((cgc_map H F /\ cgc_sound H) /\ J = cgc_image F (cgc_ghost F H)) -> ")
		(theorem F cgc_storeAt ((F H J class) (w e set) (bound v k r b d s set)) (str is-store "(pr w e e. J <-> " (ghost-at "w" "e") ")")
			(let ((back `(Lmpd (bi1i (!! cgc_ghostAt v k r b d s)) ,(elim '(v k r b d s)
					(put-names '() `((p ,V)) (λ (lf eq) (lf '(and (wcel (pr p w) F) (wcel (pr w e) (cgc_ghost F H))) `(iand ,(pth 'anr 'anl 'anl) anl))))))))
				`(bitrd ,(congr 'congr_wcel same 'anr) (La1i (bitr (!! cgc_imageAt p) (bitr (ibii (!! eex p anr) ,back) (!! cgc_ghostAt v k r b d s)))))))

		# --What the invariant says of an object when all copies are whole
		(define inv #"cgc_inv U L C A H F O P T E G mz G G")
		(define (inv-at d . path) (apply pth (cons (up d) path)))
		(define facts '(anl anl))
		(define copies '(anr anr anl))
		(define map-of '(anr anl anl))
		(define sound '(anl anl anl anr anr))
		(define nat-g '(anr anr anr anl anl anl))
		(theorem F cgc_roomLt ((Q M G class)) #"((pNat Q /\ pNat M) /\ paLT mz M) /\ pNat G -> ~ paLT G (pAdd Q M) -> paLT Q G" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgc_doneWhole ((U L C A H F O P T E G class) (bound v n r b s d q m set)) (str inv #" -> cgc_copy H F v n r b s d q m -> cgc_whole U L F n r b s d")
			(let* ((state (mps '(!! cgc_copyAt v n r b s d q m) (apply inv-at (cons 1 copies)) 'anr)) (big '(Lsyl cgc_tileBig (Lsyl anr anlr))))
				(named `(exp (Lmpd ,(snd state) (eord
					(eord (exp (sylc absurd (Lsyl cgc_noPos (Lsyl anr anr)) (Lsyl anr ,big))) (exp (Lsyl anr anr)))
					(exp (sylc absurd (Lsyl anl anr) ,(mps 'cgc_roomLt `(iand ,big ,(apply inv-at (cons 2 nat-g))) (pth `(Lsyl ,state anl) 'anl 'anr))))))))))
		(theorem F cgc_slotSome ((V R C Q M I class) (bound q d set)) #"(obl_region V R C Q M /\ pNat I) /\ paLT I R -> E. q obl_slotAt V I q"
			(let* ((reg (λ (d) (pth (up d) 'anl 'anl))) (ni (λ (d) (pth (up d) 'anl 'anr))) (nr (λ (d) (pth (reg d) 'anl 'anl 'anr))) (nd (λ (d) `(Lsyl indNatCv ,(fst (at d 1))))))
				(named `(Lmpd ,(mps '(!! cgc_left d) `(iand (Lsyl pSuccNat ,(ni 0)) ,(nr 0)) (mps 'cgc_slotBelow `(iand ,(ni 0) ,(nr 0)) 'anr)) ,(elim '(d)
					`(!! opsUseNat p (sylc pAddNat ,(pth (reg 1) 'anl 'anr 'anr 'anl) (sylc pMulNat (La1i ,(bkM-nat 8)) ,(nd 1)))
						,(put-names '() `((q ,V)) (λ (lf eq) (lf '(obl_slotAt V I q)
							(mps 'cgc_wordAt `(iand ,(reg 2) (iand ,(nd 2) ,(ni 2))) (mps 'cgc_slotSwap `(iand ,(ni 2) ,(nd 2)) (snd (at 2 1)))
								'(Lsyl anr anr) '(Lsyl indNatCv (Lsyl anl anr))))))))))))
		(theorem F cgc_anyTo ((L F class) (x y set) (bound z set)) #"obl_any L F x y -> E. z cgf_any F x z"
			`(Lsyl (eori
				(!! eex o (!! xPut z ,(pS (num 1) V) ,(with-names `((p ,V) (q ,V)) (λ (lf eq) `(Lsyl (!! cgf_anyObj p q) (iand ,(lf '(wcel (pr p q) F) (pth 'anl 'anr 'anr))
					(iand ,(lf '(= x (yo_ofObj p)) 'anll) ,(lf '(= z (yo_ofObj q)) 'anr))))))))
				(!! eex s (!! eex b (!! xPut z ,(code V V) (Lsyl (!! cgf_anyCode s b) (iand anll anr)))))) (!! cgc_anyE o s b)))
		(theorem F cgc_objKnown ((U L C A H F O P T E G class) (bound v w r b s d set)) (str inv #" -> pr v w e. F /\ cgc_obj H v r b s d -> cgc_known F s /\ pNat r")
			(let ((slots (λ (d) (pth (mps '(!! cgc_doneWhole v w r b s d q m) (up d) `(iand ,(at d 1) ,(at d 2))) 'anl 'anr 'anl))))
				(named `(exp (Lmpd ,(mps '(!! cgc_tiled v w r b s d q m) (apply inv-at (cons 1 copies)) 'anr) ,(elim '(q m) `(Lmpd anr ,(elim '(c) `(iand
					,(all '(i x) `(exp (Lmpd (mpbid (Lsyl (!! cgc_fillsDom i x) ,(fst (mps '(!! cgc_objFills v) (apply inv-at (cons 4 sound)) (snd (at 4 1))))) (Lsyl (!! iex x) anr)) (exp
						(Lmpd (Lsyl (!! cgc_slotSome p e) (iand (iand ,(snd (at 5 3)) (word_belowNat anr)) (Lsyl anr anr))) ,(elim '(p)
							`(Lmpd ,(mps (inst '(i x p)) (slots 6) (snd (at 6 5)) (at 6 4) (at 6 6)) (!! opsElim y (exp (Lsyl (!! cgc_anyTo z) (Lsyl anl anr)))))))))))
					,(pth 'anr 'anr 'anl 'anl 'anr))))))))))
		(theorem F cgc_kept ((U L C A H F O P T E G class) (bound v w k r b s d set))
			(str inv #" -> pr v w e. F -> yo_has H v k r b s d -> (cgc_known F s /\ cgc_fills s r) /\ pNat r")
			(let* ((of (λ (d) (mps '(!! cgc_soundAt v) (apply inv-at (cons d sound)) (at d 2)))) (empty (λ (d) (fst `(mpbid ,(snd (of d)) ,(at d 3)))))
					(known (mps '(!! cgc_objKnown v w r b s d) (up 3) `(iand ,(at 3 1) (iand ,(at 3 3) (Lsyl (!! iex k) ,(at 3 2)))))))
				(named `(exp (exp (casesd
					(exp (iand (iand ,(all '(i x) `(exp (sylc absurd (La1i bytes_noZeroIndex) (mpbid (Lsyl lit_belowLen ,(empty 4))
							(mpbid (Lsyl (!! cgc_fillsDom i x) ,(fst (of 4))) (Lsyl (!! iex x) anr)))))) ,(fst (of 3)))
						(mpbird (Lsyl obl_natC ,(empty 3)) (La1i pZeroNat))))
					(exp (iand (iand ,(fst known) ,(fst (of 3))) ,(snd known)))))))))

		# --The objects of the copies and those they are copies of
		(define whole (str "(" inv #" /\ J = cgc_image F (cgc_ghost F H)) -> "))
		(define (stored d) `(iand (iand ,(apply inv-at (append (list (+ d 1)) map-of)) ,(apply inv-at (cons (+ d 1) sound))) ,(at d 0)))
		(theorem F cgc_slotsC ((F X S T class)) #"S = T -> (cgf_slots F X S <-> cgf_slots F X T)" (proof (by congr)))
		(theorem F cgc_mapNames ((I F class)) #"cgc_map I F -> cgf_names F" (named '(iand anl (Lsyl anr anr))))
		(theorem F cgc_storeTo ((U L C A H F O P T E G J class) (bound v w k r b s d t set))
			(str whole #"pr v w e. F -> yo_has H v k r b s d -> E. t ((cgf_slots F s t /\ cgc_fills t r) /\ (t = cgc_put F s /\ yo_has J w k r b t d))")
			(let* ((kept (mps '(!! cgc_kept v w k r b s d) (fst (up 2)) (at 2 1) (at 2 2)))
					(fills `(Lsyl cgc_putFills (iand (iand (Lsyl cgc_mapNames ,(apply inv-at (cons 3 map-of))) ,(pth kept 'anl 'anr)) ,(pth kept 'anl 'anl)))))
				(named `(exp (exp (Lmpd (Lsyl (!! cgc_putSet t) (iand ,(snd kept) ,fills)) (!! eximd t (exp (iand
					(iand (mpbird (Lsyl cgc_slotsC anr) (Lsyl cgc_putSlots (Lsyl ,(pth kept 'anl 'anl) anl))) (mpbird ,(congr 'congr_cgc_fills 'anr same) (Lsyl ,fills anl)))
					(iand anr (!! opsUse e (La1i ,obj) (sylc xElL (Lsyl xEq2 anr) (mpbird (Lsyl (!! cgc_storeAt v k r b d s) (Lsyl ,(stored 0) ,(up 4)))
						,(ex '(v k r b d s) `(iand (iand ,(at 4 1) ,(at 4 2)) (mEqTrd anr ,(congr 'congr_yo_object same same same (at 4 3) same)))))))))))))))))
		(theorem F cgc_storeFrom ((U L C A H F O P T E G J class) (bound v w k r b s d t set))
			(str whole #"pr v w e. F -> yo_has J w k r b t d -> E. s ((cgf_slots F s t /\ t = cgc_put F s) /\ yo_has H v k r b s d)")
			(let* ((row (pth (at 5 4) 'anl)) (copy (at 5 5))
					(same-obj `(mEqTrd ,(sym (at 5 3)) (mEqTrd ,(snd (at 5 4)) ,(congr 'congr_yo_object same same same (sym (pth copy 'anr 'anl)) same))))
					(eqs `(Lsyl obl_objInj ,same-obj)) (t=u (pth eqs 'anr 'anl))
					(v-is (mps '(!! cgc_mapInj v p w) (fst (fst (stored 5))) (at 5 1) (fst row))))
				(named `(exp (exp (!! opsUse e (La1i ,obj)
					(Lmpd (mpbid (Lsyl (!! cgc_storeAt p l f g m s) (Lsyl ,(stored 0) ,(up 3))) (sylc xElL (Lsyl xEq2 ,(sym 'anr)) ,(at 3 2)))
						,(foldr (λ (x p) `(!! opsElim ,x ,p)) `(!! eximd s (exp
							(Lmpd ,(mps '(!! cgc_storeTo p w l f g s m u) (up 4) (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr)) ,(elim '(u) `(iand
								(iand (mpbird (Lsyl cgc_slotsC ,t=u) ,(pth copy 'anl 'anl)) (mEqTrd ,t=u ,(pth copy 'anr 'anl)))
								(mpbird ,(congr 'congr_yo_has same v-is `(Lsyl cgc_objKind ,same-obj) (pth eqs 'anl 'anl) (pth eqs 'anl 'anr) same (pth eqs 'anr 'anr)) ,(snd row)))))))
							'(p l f g m)))))))))

		# --The names
		(theorem F cgc_hasSome ((J class) (w k r b t d set) (bound e set)) #"yo_has J w k r b t d -> E. e pr w e e. J"
			`(!! xPut e ,obj (sylc xElL (Lsyl xEq2 ,(sym 'anr)) anl)))
		(theorem F cgc_soundHas ((I class) (bound v e k r b s d set)) #"cgc_sound I -> E. e pr v e e. I -> E. k E. r E. b E. s E. d yo_has I v k r b s d"
			(named `(Lcom12 (!! eex e (Lcom12 (exp (Lmpd ,(mps (inst '(v e)) (pth (up 1) 'anr) 'anr)
				,(foldr (λ (x p) `(!! eximd ,x ,p)) `(exp (sylc xElL (Lsyl xEq2 (Lsyl anl anr)) ,(at 2 1))) '(k r b s d)))))))))
		(theorem F cgc_mapDom ((I F class) (bound v n e set)) #"cgc_map I F -> pr v n e. F -> E. e pr v e e. I" (named `(Lsyl ,(inst '(v n)) (Lsyl anl anr))))
		(theorem F cgc_domTo ((U L C A H F O P T E G J class) (bound v w e set)) (str whole #"pr v w e. F -> E. e pr w e e. J")
			(named `(exp (Lmpd ,(mps '(!! cgc_soundHas v e k r b s d) (snd (fst (stored 1))) (mps '(!! cgc_mapDom v w e) (fst (fst (stored 1))) 'anr)) ,(elim '(k r b s d)
				`(Lmpd ,(mps '(!! cgc_storeTo v w k r b s d t) (up 2) (at 2 1) 'anr) (!! opsElim t (exp (Lsyl (!! cgc_hasSome e) ,(pth 'anr 'anr 'anr))))))))))
		(theorem F cgc_domFrom ((U L C A H F O P T E G J class) (bound v w e set)) (str whole #"E. e pr w e e. J -> E. v pr v w e. F")
			(named `(Lcom12 (!! eex e (Lcom12 (exp (Lmpd (mpbid (Lsyl (!! cgc_storeAt v k r b d s) ,(stored 1)) anr)
				(!! eximd v (La1i (!! eex k (!! eex r (!! eex b (!! eex d (!! eex s anll))))))))))))))
		(theorem F cgc_doneHeap ((U L C A H F O P T E G J class)) (str whole #"cgf_heap F H J")
			(named `(iand (Lsyl cgc_mapNames ,(fst (fst (stored 0)))) (iand
				,(all '(v w) `(exp (iand ,(mps '(!! cgc_mapDom v w e) (fst (fst (stored 1))) 'anr) ,(mps '(!! cgc_domTo v w e) 'anl 'anr)))) (iand
				,(all '(w e) `(exp ,(mps '(!! cgc_domFrom v w e) 'anl '(Lsyl (!! iex e) anr))))
				,(all '(v w k r b d) `(exp (iand
					,(all '(s) `(exp (Lmpd ,(mps '(!! cgc_storeTo v w k r b s d t) (up 2) 'anlr 'anr) (!! eximd t (exp (iand ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anr 'anr)))))))
					,(all '(t) `(exp (Lmpd ,(mps '(!! cgc_storeFrom v w k r b s d t) (up 2) 'anlr 'anr) (!! eximd s (exp (iand ,(pth 'anr 'anl 'anl) (Lsyl anr anr)))))))))))))))

		# --The addresses are the names
		(def F local cgc_eq ((dummy w e set)) class #"relationClass w e (w = e)")
		(theorem F cgc_eqC ((x y w e set)) #"x = w /\ y = e -> (x = y <-> w = e)" (proof (by congr)))
		(theorem F cgc_eqAt ((w e set)) #"pr w e e. cgc_eq <-> w = e"
			(named `(ibii (Lsyl (!! eex x (!! eex y (mpbid (Lsyl cgc_eqC anl) anr))) (!! xRelE x y ,V ,V))
				(Lsyl (!! xRelI x y ,V ,V) (!! xPut x ,V (!! xPut y ,V (iand (iand anlr anr) (mpbird (Lsyl cgc_eqC (iand anlr anr)) anll))))))))
		(theorem F cgc_eqOne ((Q wff)) #"Q -> cgc_one cgc_eq" (named (all '(w d e) '(exp (exp (mEqTrd (opsSym (Lsyl (bi1i cgc_eqAt) anlr)) (Lsyl (bi1i cgc_eqAt) anr)))))))
		(theorem F cgc_mapZero ((H F class) (bound v w p set)) #"cgc_map H F -> pr v w e. F -> (v = mz <-> w = mz)"
			(let ((put (λ (a b) `(sylc xElL (sylc xPairEq (opsSym ,a) (opsSym ,b)) (Lsyl anl ,(up 3))))) (p0 'anlr))
				(named `(exp (!! opsUse p (La1i ,(num 0)) (ibid
					(exp (mEqTrd ,(mps '(!! cgc_mapFun v w p) (up 3) (at 3 1) (put 'anr p0)) ,p0))
					(exp (mEqTrd ,(mps '(!! cgc_mapInj v p w) (up 3) (at 3 1) (put p0 'anr)) ,p0))))))))
		(theorem F cgc_domZero ((U L C A H F O P T E G J class) (bound p q e set)) (str whole #"E. e pr mz e e. J")
			(named `(!! opsUse p (La1i ,(num 0)) (!! opsUse q (La1i ,(num 0))
				(Lmpd ,(mps '(!! cgc_domTo p q e) (up 2) `(sylc xElL (sylc xPairEq (opsSym anlr) (opsSym anr)) (Lsyl anl ,(fst (fst (stored 2))))))
					(!! eximd e (exp (sylc xElL (Lsyl xEq1 anlr) anr))))))))
		(define addressed (str "((" inv #" /\ J = cgc_image F (cgc_ghost F H)) /\ R = cgc_image F cgc_eq) -> "))
		(theorem F cgc_doneAddrs ((U L C A H F O P T E G J R class)) (str addressed #"cgc_addrs J R")
			(named `(iand (Lsyl (!! cgc_domZero p q e) anl) ,(all '(o w) `(bitrd ,(congr 'congr_wcel same 'anr) (bitrd (La1i (!! cgc_imageAt v)) (ibid
				(!! opsElim v (exp (iand (Lsyl (bi1i cgc_eqAt) (Lsyl anr anr)) ,(mps '(!! cgc_domTo v o e) 'anll '(Lsyl anl anr)))))
				(exp (Lmpd ,(mps '(!! cgc_domFrom v o e) 'anll '(Lsyl anr anr)) (!! eximd v (exp (iand anr (Lsyl (bi2i cgc_eqAt) (Lsyl anl (Lsyl anr anl)))))))))))))))

		# --The objects of the copies
		(theorem F cgc_storeFun ((H F J class) (bound o x y v p set)) (str is-store #"pr o x e. J -> pr o y e. J -> x = y")
			(let ((image (λ (n d p) `(mpbid (bitrd ,(congr 'congr_wcel same (snd (up d))) (La1i (!! cgc_imageAt ,n))) ,p))))
				(named `(exp (exp (Lmpd ,(image 'v 2 'anlr) ,(elim '(v) `(Lmpd ,(image 'p 3 (at 3 2)) ,(elim '(p)
					(mps '(!! cgc_oneAt o x y) `(Lsyl cgc_ghostOne (Lsyl anl ,(up 4))) (snd (at 4 3)) (snd (at 4 4))))))))))))
		(theorem F cgc_doneSound ((U L C A H F O P T E G J class)) (str whole #"cgc_sound J")
			(let ((row (pth (at 3 2) 'anl)) (t-is (pth 'anr 'anr 'anl)))
				(named `(iand ,(all '(o x y) `(Lsyl (!! cgc_storeFun o x y v p) ,(stored 0)))
					,(all '(o x) `(exp (Lmpd (mpbid (Lsyl (!! cgc_storeAt v l f c u s) ,(stored 1)) anr) ,(elim '(v l f c u s)
						`(Lmpd ,(mps '(!! cgc_storeTo v o l f c s u t) (up 2) (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr)) ,(elim '(t)
							(put-names '() `((k ,V) (r ,V) (b ,V) (h ,V) (d ,V)) (λ (lf eq)
								(lf '(and (= x (yo_object k r b h d)) (and (cgc_fills h r) (iff (= o mz) (and (= r mz) (= b mz)))))
									`(iand (mEqTrd ,(snd (at 3 2)) ,(congr 'congr_yo_object same same same (sym t-is) same)) (iand ,(pth 'anr 'anl 'anr)
										(bitrd (bicomd ,(mps '(!! cgc_mapZero v o p) (fst (fst (stored 3))) (fst row))) ,(snd (mps '(!! cgc_soundAt v) (snd (fst (stored 3))) (snd row)))))))))))))))))))
		(theorem F cgc_doneObj ((U L C A H F O P T E G J class) (bound v w r b d s t set))
			(str whole #"cgc_obj J w r b t d -> E. v E. s ((pr v w e. F /\ cgc_obj H v r b s d) /\ t = cgc_put F s)")
			(named `(exp (Lmpd (Lsyl anr anr) ,(elim '(k) `(Lmpd ,(mps '(!! cgc_domFrom v w e) (up 2) '(Lsyl (!! cgc_hasSome e) anr)) (!! eximd v (exp
				(Lmpd ,(mps '(!! cgc_storeFrom v w k r b s d t) (up 3) 'anr (at 3 2)) (!! eximd s (exp
					(iand (iand ,(at 4 3) (iand (mtd ,(fst (at 4 1)) (bi1d ,(mps '(!! cgc_mapZero v w p) (fst (fst (stored 4))) (at 4 3)))) (Lsyl (!! iex k) (Lsyl anr anr))))
						,(pth 'anr 'anl 'anr)))))))))))))
		(theorem F cgc_doneBound ((U L C A H F O P T E G J class) (bound w r b d t q m set))
			(str whole #"cgc_obj J w r b t d /\ cgc_tile w r b q m -> ~ paLT q T /\ ~ paLT G (pAdd q m)")
			(named `(exp (Lmpd ,(mps '(!! cgc_doneObj v w r b d s t) (up 1) '(Lsyl anl anr)) ,(elim '(v s)
				(fst (mps '(!! cgc_copyAt v w r b s d q m) (apply inv-at (cons 3 copies)) `(iand (Lsyl anl anr) ,(snd (at 2 1))))))))))
		(theorem F cgc_doneNe ((U L C A H F O P T E G J class) (bound v w r b d q n c f e u m s t set))
			(str whole #"cgc_obj J v r b s d /\ cgc_tile v r b q n -> cgc_obj J w c f t e /\ cgc_tile w c f u m -> ~ v = w -> obl_clear q n u m")
			(let ((one (at 5 4)) (two (at 5 5)))
				(named `(exp (exp (exp (Lmpd ,(mps '(!! cgc_doneObj p v r b d a s) (up 3) (fst (at 3 1))) ,(elim '(p a)
					`(Lmpd ,(mps '(!! cgc_doneObj l w c f e g t) (up 4) (fst (at 4 2))) ,(elim '(l g)
						(mps '(!! cgc_copyNe p v r b a d q n l w c f g e u m) (apply inv-at (cons 6 copies)) `(iand ,(fst one) ,(snd (at 5 1))) `(iand ,(fst two) ,(snd (at 5 2)))
							`(mtd ,(at 5 3) (exp ,(mps '(!! cgc_mapFun l v w) (fst (fst (stored 6))) `(sylc xElL (Lsyl xEq1 anr) ,(pth (at 6 4) 'anl 'anl)) (pth (at 6 5) 'anl 'anl)))))))))))))))

		# --The bodies
		(theorem F cgc_anyC ((L R class) (x y z set)) #"z = x -> (obl_any L R z y <-> obl_any L R x y)" (proof (by congr)))
		(theorem F cgc_doneSlots ((U L F H J R V class) (r s t set))
			#"((cgf_heap F H J /\ cgc_addrs J R) /\ obl_slots U L F V r s) /\ t = cgc_put F s -> obl_slots U L R V r t"
			(named (all '(i x q) `(exp (exp (exp
				(Lmpd (Lsyl (bi1i (!! cgc_putAt c)) (mpbid ,(congr 'congr_wcel same (snd (up 3))) ,(at 3 2))) ,(elim '(c)
					`(Lmpd ,(mps (inst '(i c q)) (pth (up 4) 'anl 'anr) (at 4 1) (fst (at 4 4)) (at 4 3)) (!! eximd y (exp
						(Lmpd ,(mps '(!! cgc_anyDone z) (pth (up 5) 'anl 'anl) (fst (at 5 5))) ,(elim '(z) `(iand
							(mpbid (Lsyl cgc_anyC ,(mps 'cgf_anyFun `(Lsyl cgf_heapNames ,(pth (up 6) 'anl 'anl 'anl)) (fst (at 6 6)) (snd (at 6 4)) '(La1i mEqId)))
								,(snd (at 6 6)))
							,(snd (at 6 5))))))))))))))))
		(theorem F cgc_doneOld ((U L C A H F O P T E G J R class) (bound w r b d t h n set))
			(str addressed #"cgc_obj J w r b t d -> obl_body U L R w r b t d /\ E. h (cgc_headAt U w h /\ (pr w h e. cgc_none \/ ~ E. n pr w n e. cgc_none /\ cgc_head r b h))")
			(let ((whole (mps '(!! cgc_doneWhole v w r b s d q m) (up 5) `(iand ,(fst (at 3 2)) anr))))
				(named `(exp (Lmpd ,(mps '(!! cgc_doneObj v w r b d s t) 'anll 'anr) ,(elim '(v s)
					`(Lmpd ,(mps '(!! cgc_tiled v w r b s d q m) (apply inv-at (cons 4 copies)) '(Lsyl anl anr)) ,(elim '(q m) `(iand
						(iand ,(pth whole 'anl 'anl) (iand
							(Lsyl cgc_doneSlots (iand (iand (iand (Lsyl cgc_doneHeap (Lsyl anl ,(up 3))) (Lsyl cgc_doneAddrs ,(up 3))) ,(pth whole 'anl 'anr 'anl)) ,(snd (at 3 2))))
							,(pth whole 'anl 'anr 'anr)))
						(Lmpd ,(snd whole) (!! eximd h (exp (iand (Lsyl anl anr) (orrd (iand
							(mtd ,(fst (at 4 1)) (!! opsElim n (exp (Lsyl anl (Lsyl cgc_noneIs anr))))) (Lsyl anr anr))))))))))))))))

		# --The state at rest
		(theorem F cgc_halvesAbove ((U C O P T E class)) #"cgc_halves U C O P T E -> ~ paLT T C" (named `(!! eex n (!! eex m ,(pth 'anr 'anr 'anr 'anl)))))
		(theorem F cgc_overNat ((B class) (bound e set)) #"paLT mz B -> pNat B" '(!! eex e (mpbid (Lsyl obl_natC anr) (sylc pAddNat (La1i (ax_mp pZeroNat pSuccNat)) (Lsyl indNatCv anl)))))
		(theorem F cgc_farLow ((V R B Q M T C class)) #"(obl_region V R B Q M /\ pNat T) /\ pNat C -> ~ paLT Q T -> ~ paLT T C -> ~ paLT V C" (proof (by lia :cert ((3 1) (2 1) (0 1)))))
		(theorem F cgc_doneLow ((U L C A H F O P T E G J class)) (str whole #"cgc_low L J C")
			(let* ((low (λ (d) (apply inv-at (append (list (+ d 1)) '(anl anl anl anl))))) (halves (λ (d) (inv-at (+ d 1) 'anl 'anr))) (object (λ (d) `(iand ,(at d 3) (Lsyl (!! iex k) ,(at d 2))))))
				(named `(iand ,(fst (low 0)) (iand ,(pth (low 0) 'anr 'anl) ,(all '(o w) `(exp
					(Lmpd ,(mps '(!! cgc_soundHas o e k r b s d) '(Lsyl cgc_doneSound anl) (put-names '() `((e ,V)) (λ (lf eq) (lf '(wcel (pr o e) J) 'anr)))) ,(elim '(k r b s d) `(casesd (exp (orld anr)) (exp (orrd
						(Lmpd ,(mps '(!! cgc_doneObj v o r b d t s) (up 3) (object 3)) ,(elim '(v t)
							`(Lmpd ,(mps '(!! cgc_tiled v o r b t d q m) (apply inv-at (cons 5 copies)) '(Lsyl anl anr)) ,(elim '(q m) `(Lmpd anr ,(elim '(c)
								(mps 'cgc_farLow `(iand (iand (Lsyl anr anr) (Lsyl cgc_halvesNat ,(halves 6))) (Lsyl (!! cgc_overNat e) ,(fst (low 6))))
									(fst (mps '(!! cgc_doneBound o r b d s q m) (up 6) `(iand ,(object 6) ,(at 6 5)))) `(Lsyl cgc_halvesAbove ,(halves 6)))))))))))))))))))))
		(theorem F cgc_doneApart ((U L C A H F O P T E G J class)) (str whole #"cgc_apart J T G")
			(named (all '(v r b s d q n) `(exp (iand (imp (!! cgc_doneBound v r b d s q n)) ,(all '(w c f t e u m) '(imp (!! cgc_doneNe v w r b d q n c f e u m s t))))))))
		(theorem F cgc_doneRest ((U L C A H F O P T E G J R class)) (str addressed #"cgc_rest U L C R J T G")
			(named `(iand (iand (iand (Lsyl cgc_doneLow anl) (iand cgc_doneAddrs (Lsyl cgc_doneSound anl))) (iand (Lsyl cgc_doneApart anl) ,(inv-at 2 'anl 'anl 'anr 'anr)))
				,(all '(v r b s d) '(!! cgc_doneOld v r b d s h n)))))
		(theorem F pub cgc_done ((U L C A O P T E G class) (h f set) (bound i a set))
			#"cgc_inv U L C A h f O P T E G mz G G -> E. i E. a (cgf_heap f h i /\ cgc_rest U L C a i T G)"
			(named `(Lmpd (Lsyl (!! cgc_imageSet i) (Lsyl cgc_ghostOne (iand ,(apply inv-at (cons 0 map-of)) ,(apply inv-at (cons 0 sound))))) (!! eximd i (exp
				(Lmpd (Lsyl (!! cgc_imageSet a) cgc_eqOne) (!! eximd a (exp (iand (Lsyl cgc_doneHeap anl) cgc_doneRest)))))))))
	))
