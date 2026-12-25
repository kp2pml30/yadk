# The code of a `let` around its op: a register is made free, and the op's result is the value of the new name there
(define-library (backend amd64-baseline proof letop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(prefix (only (backend amd64-bootstrap proof prog) F) backend/amd64-bootstrap/proof/prog:)
		(prefix (only (backend amd64-baseline proof names) F) backend/amd64-baseline/proof/names:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/letop"))
		(import-unit F backend/amd64-bootstrap/proof/prog:F)
		(import-unit F backend/amd64-baseline/proof/names:F)

		(define refl '(La1i mEqId))
		(define (n k) `(La1i ,(nat k)))
		# the proof P with Q for each HOLDS
		(define (fill p q) (cond ((eq? p 'HOLDS) q) ((pair? p) (cons (fill (car p) q) (fill (cdr p) q))) (else p)))
		(def F abl_next ((S class)) class #"sx_arg1 (sx_arg1 (sx_arg2 S))")
		(def F abl_left ((S class)) class #"bl_evict (sx_arg1 S) (abl_next S) (sx_arg2 (sx_arg1 (sx_arg2 S)))")
		(define parts '(Lsyl (bi1i abl_regsParts) Lid))
		(define not-nil `(mpbird (noteqd (Lsyl Teqeq1 ,(pth parts 'anl 'anr))) (La1i ,(sx-sym-ne 'Cons 'Nil))))

		(theorem F abl_firstCg ((S H L class))
			#"sx_arg2 S = sx_Cons H L -> sx_arg1 (sx_arg2 S) = H" (tr 'sxx_arg1Eq '(La1i sx_arg1Node)))
		(theorem F abl_firstOf ((E A H class))
			(string-append #"A = H -> ((abl_vacant (bl_evict E (sx_arg1 A) (sx_arg2 A)) (natv (sx_arg1 A)) /\ abl_home (sx_arg1 A)) /\ (sx_isNat (sx_arg1 A) /\ sx_isNat (sx_arg2 A)) <-> "
				#"(abl_vacant (bl_evict E (sx_arg1 H) (sx_arg2 H)) (natv (sx_arg1 H)) /\ abl_home (sx_arg1 H)) /\ (sx_isNat (sx_arg1 H) /\ sx_isNat (sx_arg2 H)))")
			'(:steps (by congr)))
		(theorem F abl_firstOk ((S class))
			#"abl_regsOk S -> (abl_vacant (abl_left S) (natv (abl_next S)) /\ abl_home (abl_next S)) /\ (sx_isNat (abl_next S) /\ sx_isNat (sx_arg2 (sx_arg1 (sx_arg2 S))))"
			(let ((h '(Lsyl anr anr)) (cell '(Lsyl anl anr)) (s 'anl))
				`(Lmpd (Lsyl (!! abl_listCase a b) (Lsyl anr (Lsyl anr (Lsyl sx_isRegsInv ,(pth parts 'anl 'anl))))) (eord
					(exp (sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) ,(tr '(opsSym (La1i sx_headNode)) '(Lsyl sx_headEq (opsSym anr)) `(Lsyl ,(pth parts 'anl 'anr) anl))))
					(!! opsElim a (!! opsElim b (exp (mpbird (Lsyl abl_firstOf (Lsyl abl_firstCg ,h)) (iand
						(iand (Lsyl abl_vacantFirst (iand ,s (iand ,h ,cell)))
							(Lsyl (Lsyl anl anl) (sylc abl_queueOf ,cell (Lsyl anr (mpbid (Lsyl abl_homesOf ,h) (Lsyl ,(snd parts) ,s))))))
						(Lsyl anr (Lsyl sx_isSlotInv (Lsyl sx_isSlot_elE (Lsyl anl ,cell)))))))))))))
		(define places `(Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(pth parts 'anl 'anl)))))
		(theorem F pub abl_leftOk ((S class)) #"abl_regsOk S -> (sx_isPlaces (abl_left S) /\ abl_home (abl_next S)) /\ abl_vacant (abl_left S) (natv (abl_next S))"
			`(iand (iand ,(mp* 'bl_evictTy places (pth 'abl_firstOk 'anr 'anl) (pth 'abl_firstOk 'anr 'anr)) ,(pth 'abl_firstOk 'anl 'anr)) ,(pth 'abl_firstOk 'anl 'anl)))
		(theorem F pub abl_takeIs ((S X class)) #"abl_regsOk S -> sx_arg1 (bl_take S X) = bl_put (abl_left S) X (sx_pReg (abl_next S))"
			(tr `(Lsyl sxx_arg1Eq (Lsyl ws_ifF ,not-nil)) '(La1i sx_arg1Node)))

		(def F abl_ready ((N V Ls E D G M R K class)) wff
			#"((sx_isPlaces E /\ abl_home D) /\ abl_vacant E (natv D)) /\ ((abl_known Ls E R K G /\ abl_words E R) /\ abl_mem N V M R K)")
		(theorem F abl_doesIs ((N X V E L T J R K class) (bound i set))
			#"abl_does N X V E L T J R K <-> (abl_set N V L T K /\ sx_isList abs_ins J -> A. i (finiteNat i /\ abl_text V E (ab_puts J L T) i mz -> abl_go N X (x_addr i) R K))" 'biid)
		# what is known of the memory from the statement itself
		(theorem F abl_doesAsk ((G wff) (N X V E L T J R K class) (h #"G /\ abl_set N V L T K -> abl_does N X V E L T J R K")) #"G -> abl_does N X V E L T J R K"
			'(Lsyl (bi2i (!! abl_doesIs i)) (exp (Lmpd anr (Lsyl (bi1i (!! abl_doesIs i)) (Lsyl h (iand anl (Lsyl anl anr))))))))
		(theorem F abl_memStore ((N V M R K Y U H class))
			#"(abl_mem N V M R K /\ (pNat N /\ ~ paLT elf_codeEnd (pAdd u400000 N))) /\ ((pNat Y /\ paLT Y u2000) /\ mem_raw_storeRel K (abp_cell Y) u8 U H) -> abl_mem N V M R H"
			(let* ((old (pth 'anl 'anl)) (in `(Lsyl abl_cellIn ,(pth 'anr 'anl))) (cell `(sylc pAddNat ,(n elf-cells) (sylc pMulNat ,(n 8) ,(pth 'anr 'anl 'anl)))))
				`(iand (iand (iand ,(pth old 'anl 'anl 'anl)
							,(tr (mp* 'abp_storeImage (pth 'anl 'anr 'anl) (pth 'anl 'anr 'anr) cell (snd in) (pth 'anr 'anr)) (pth old 'anl 'anl 'anr)))
						,(mp* 'abp_memStore cell in (pth old 'anl 'anr) (pth 'anr 'anr)))
					,(pth old 'anr))))
		(theorem F abl_letIs ((S F class))
			#"abl_regsOk S -> bl_let S F = bl_spill (sx_arg1 S) (abl_next S) (sx_arg2 (sx_arg1 (sx_arg2 S))) (bl_to (abl_left S) (abl_next S) F)"
			`(Lsyl ws_ifF ,not-nil))
		(theorem F abl_stateOf ((Ls E D R K G class)) #"E = D -> (abl_known Ls E R K G /\ abl_words E R <-> abl_known Ls D R K G /\ abl_words D R)" '(:steps (by congr)))
		(theorem F abl_letOf ((N X V E L T J Q R K class)) #"J = Q -> (abl_does N X V E L T J R K <-> abl_does N X V E L T Q R K)" '(:steps (by congr)))
		(theorem F abl_letAt ((N X V E L T J R K H class)) #"K = H -> (abl_does N X V E L T J R K <-> abl_does N X V E L T J R H)" '(:steps (by congr)))
		(theorem F abl_readyAt ((N V Ls E D G M R K H class)) #"K = H -> (abl_ready N V Ls E D G M R K <-> abl_ready N V Ls E D G M R H)" '(:steps (by congr)))
		(theorem F abl_spareIs ((D R S class) (bound i set)) #"abl_spare D R S <-> A. i (~ abl_free i D -> x_reg S i = x_reg R i) /\ (pNat (x_reg R x_rax) -> pNat (x_reg S x_rax))" 'biid)
		(theorem F abl_spareRax ((D R S class)) #"abl_spare D R S -> pNat (x_reg R x_rax) -> pNat (x_reg S x_rax)"
			'(Lsyl anr (bi1i (!! abl_spareIs i))))
		(theorem F abl_nextWords ((S R class)) #"abl_regsOk S /\ abl_words (sx_arg1 S) R -> abl_words (abl_left S) R"
			(let ((next '(Lsyl abl_firstOk anl)))
				`(Lsyl abl_wordsSpill (iand anr (iand (iand (Lsyl ,places anl) ,(pth next 'anr 'anl)) ,(pth next 'anr 'anr))))))
		(theorem F pub abl_doLet ((G wff) (N X V E Ls T S F H M class) (r k set) (bound m set)
				(hr #"G -> abl_regsOk S /\ ((abl_known Ls (sx_arg1 S) r k H /\ abl_words (sx_arg1 S) r) /\ abl_mem N V M r k)")
				(hx #"G /\ abl_ready N V Ls (abl_left S) (abl_next S) H M r m -> abl_does N X V E Ls T (bl_to (abl_left S) (abl_next S) F) r m"))
			#"G -> abl_does N X V E Ls T (bl_let S F) r k"
			(let* ((all (λ (g) `(Lsyl hr ,g))) (s (λ (g) (fst (all g)))) (known (λ (g) (pth (all g) 'anr 'anl 'anl))) (words (λ (g) (pth (all g) 'anr 'anl 'anr))) (mem (λ (g) (pth (all g) 'anr 'anr)))
					(next (λ (g . path) (apply pth (cons `(Lsyl abl_firstOk ,(s g)) path))))
					(g '(Lsyl anl anl)) (types `(iand (iand (Lsyl ,places ,(s g)) ,(next g 'anr 'anl)) ,(next g 'anr 'anr)))
					(at-d `(Lsyl abl_wordsAt (iand ,(words g) (iand (iand ,(next g 'anr 'anr) (Lsyl sx_indSet ,(next g 'anr 'anl))) (mpbid (Lsyl abl_holdsIs ,types) HOLDS)))))
					(at (λ (holds) (fill at-d holds)))
					(far (λ (holds) `(Lsyl abl_ltFar (iand (Lsyl natvNat ,(next g 'anr 'anr)) ,(pth (at holds) 'anl 'anr)))))
					(ready (λ (known mem) `(iand (Lsyl abl_leftOk ,(s g)) (iand (iand ,known (Lsyl abl_nextWords (iand ,(s g) ,(words g)))) ,mem)))))
				`(mpbird (Lsyl abl_letOf (Lsyl abl_letIs ,(s 'Lid))) (abl_doesAsk (!! abl_doSpill m
					(iand (iand (Lsyl anl ,(pth (at 'anr) 'anl 'anl)) ,(snd (at 'anr))) (iand ,(next g 'anr 'anr) ,(far 'anr)))
					(Lsyl hx (iand ,g ,(ready `(Lsyl abl_knownSpill (iand (iand ,(known g) ,types) anr))
						`(Lsyl abl_memStore (iand (iand ,(mem g) ,(pth 'anl 'anr 'anl 'anr 'anr)) (iand (iand (Lsyl natvNat ,(next g 'anr 'anr)) ,(far '(Lsyl anl anr))) (Lsyl anr anr)))))))
					(!! opsUse m (La1i ws_setSet) (mpbid (Lsyl abl_letAt anr) (Lsyl hx (iand (Lsyl ,g anl) (mpbird (Lsyl abl_readyAt anr) (Lsyl
						,(ready `(Lsyl anl (mpbird (Lsyl abl_stateOf (Lsyl ws_ifF anr)) (iand ,(known g) ,(words g)))) (mem g)) anl)))))))))))
		(theorem F pub abl_letEnd ((N V Ls E D H M R Q K A T U class))
			(string-append #"abl_ready N V Ls E D H M R K /\ ((abl_spare (natv D) R Q /\ x_reg Q (natv D) = U) /\ ((sx_isNat A /\ paLT (natv A) u1000) /\ (xSet T /\ x_word U))) -> "
				#"(abl_known Ls (bl_put E A (sx_pReg D)) Q K (yb_set H (natv A) (pr T U)) /\ abl_words (bl_put E A (sx_pReg D)) Q) /\ abl_mem N V M Q K")
			(let* ((ready 'anl) (e (pth ready 'anl 'anl 'anl)) (home (pth ready 'anl 'anl 'anr)) (vacant (pth ready 'anl 'anr)) (spare (pth 'anr 'anl 'anl)) (has (pth 'anr 'anl 'anr))
					(d `(Lsyl anl (Lsyl anl ,home))) (a (pth 'anr 'anr 'anl 'anl)) (types `(iand (iand ,e ,a) (iand (Lsyl sx_isPlace_pReg ,d) ,(pth 'anr 'anr 'anl 'anr)))) (word (pth 'anr 'anr 'anr 'anr)))
				`(iand (iand
						(Lsyl abl_knownPut (iand (iand (Lsyl abl_knownSpare (iand (iand ,(pth ready 'anr 'anl 'anl) ,vacant) ,spare)) ,types)
							(iand ,(pth 'anr 'anr 'anr 'anl) (iand ,word (Lsyl abl_heldInReg (iand ,home ,has))))))
						(Lsyl abl_wordsPut (iand (iand (Lsyl abl_wordsSpare (iand (iand ,(pth ready 'anr 'anl 'anr) ,vacant) ,spare)) ,types)
							(a1d (mpbird (Lsyl abl_homeWord (La1i sx_arg1Node)) (iand ,home (mpbird (Lsyl abl_wordIs ,has) ,word)))))))
					(iand ,(pth ready 'anr 'anr 'anl) (Lmpd ,(pth ready 'anr 'anr 'anr) (Lsyl abl_spareRax ,spare))))))
))
