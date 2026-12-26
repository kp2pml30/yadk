# What the rows that push items with words need: the words of the item at work, that they stay while a row pushes, and that the new list is a set
(define-library (backend baseline proof words)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(backend baseline proof regions)
		(only (backend baseline proof objects) add-public)
		(only (backend baseline proof several) words-text)
		(prefix (only (backend baseline proof several) F) backend/baseline/proof/several:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/words"))
		(import-unit F backend/baseline/proof/several:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		(define item (offset "blc_size_work"))

		# --Small facts
		(theorem F blr_shiftZero ((W class)) "pNat W -> W = pAdd mz W" (proof (by lia)))
		(theorem F blr_noPair ((A class)) "~ A e. mz" '(ax_mp (Lsyl xNone (iand (La1i mEqId) Lid)) inot))
		(theorem F blr_wordsNone ((M T Q class) (bound j w set)) "T. -> blt_words M T Q mz mz mz mz mz"
			(named '(iand (!! iald j (exp (sylc absurd (Lsyl blr_notBelow anrl) anrr))) (!! iald j (!! iald w (exp (sylc absurd (La1i blr_noPair) anr)))))))
		(theorem F blr_setPairC ((A B class) (a b set)) #"a = A /\ b = B -> (xSet (pr a b) <-> xSet (pr A B))" (proof (by congr)))
		(theorem F blr_setPair ((A B class)) #"xSet A /\ xSet B -> xSet (pr A B)"
			(named '(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (mpbid (Lsyl blr_setPairC (iand anlr anr)) (La1i (xSetP xSetS xSetS)))))))
		(define F
			(fold (λ (F f) (add-theorem F (string->symbol (str "blr_current_" f)) '((A class))
					(str "pNat A -> pAdd (pAdd A " (number-text (field "current")) ") " (number-text (offset (str "blf_work_" f))) " = pAdd A "
						(number-text (+ (field "current") (offset (str "blf_work_" f))))) '(:steps (by lia))))
				F '("e" "list" "shift")))

		# --The words of the item at work
		(define some-words (str "E. l E. s " (words-text "l" "s")))
		(theorem F blr_highWords ((M A S Fi E X class) (bound l s set)) (str #"blt_lists Fi /\ blr_high M A S Fi E X -> " some-words)
			`(Lmpd ,(on 'anr 'anr 'anr) (eord (exp (sylc absurd anrr anll)) (exp anr))))
		(define (lists-text f i r)
			(str "(" f " = pr " i " " r #" /\ (" i #" = blc_any_block \/ (" i #" = blc_any_jump \/ (" i #" = pAdd blc_up blc_op_jump_indirect \/ " i " = blc_op_new))) -> blt_lists " f ")"))
		(theorem F blr_listsSet ((f set) (bound i r set)) (lists-text "f" "i" "r") (named (ex '(i r) 'Lid)))
		(theorem F blr_listsC ((F I R class) (f i r set)) (str #"f = F /\ (i = I /\ r = R) -> (" (lists-text "f" "i" "r") " <-> " (lists-text "F" "I" "R") ")") (proof (by congr)))
		(theorem F blr_listsOf ((F I R class) (hF "xSet F") (hI "xSet I") (hR "xSet R")) (lists-text "F" "I" "R")
			(named `(ax_mp tru ,(wits '((f hF) (i hI) (r hR)) `(mpbid (Lsyl blr_listsC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (La1i (!! blr_listsSet i r)))))))
		# they lie below 2^47, so there are few
		(define few (number-text (expt 2 48)))
		(theorem F blr_fewNone ((E class)) (str #"pNat E /\ paLT E u1 -> paLT E " few) (proof (by lia :cert ((0 1)))))
		(theorem F blr_fewLast ((L H I E class))
			(str #"((pNat L /\ pNat H) /\ (pNat I /\ pNat E)) /\ ((pAdd mz H = I /\ pAdd u1 I = E) /\ ~ paLT u800000000000 (pAdd (pAdd L (pMul u8 H)) u8)) -> paLT E " few)
			(proof (by lia :cert ((0 -1) (1 -1) (2 1)))))
		(theorem F blr_firstBelow ((I E class)) #"(pNat I /\ pNat E) /\ pAdd u1 I = E -> paLT I E" (proof (by lia :cert ((0 1)))))
		(theorem F blr_wordsFew ((M T Q L W E X class) (bound i j v h z set)) (str #"blt_words M T Q mz L W E X /\ (pNat E /\ pNat L) -> paLT E " few)
			(let* ((nat-e (on 'anr 'anl)) (deep (λ (k . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 k)) steps))))
					(i-e (λ (k) `(iand (iand ,(deep k 'anr 'anl) ,(deep (+ k 1) 'anl 'anr 'anl)) ,(deep k 'anr 'anr))))
					(is `(Lsyl blr_firstBelow ,(i-e 0))))
				`(Lmpd (sylc word_compare ,nat-e ,(n 1)) (eord
					(exp (Lmpd (Lsyl (!! blr_diff i j) (iand (iand ,(n 1) ,(deep 1 'anr 'anl)) anr)) (!! opsElim i (exp
						(Lmpd (Lmpd (iand anrl ,is) (Lsyl (!! blr_wordHas i v) ,(deep 2 'anl))) (!! opsElim v (exp
							(Lmpd (Lsyl (!! blr_wordOut h z) ,(snd `(Lmpd anr (Lsyl (!! blr_wordOf i v) ,(deep 3 'anl))))) (eord
								(exp (sylc absurd (Lsyl blr_notBelow ,(deep 2 'anr 'anl)) anrl))
								(!! opsElim h (!! opsElim z (exp (Lsyl blr_fewLast (iand
									(iand (iand ,(deep 4 'anr 'anr) ,(on 'anr 'anl 'anl)) (iand ,(deep 2 'anr 'anl) ,(deep 4 'anr 'anl)))
									(iand (iand ,(on 'anr 'anl 'anr) ,(deep 2 'anr 'anr)) ,(on 'anr 'anr 'anl 'anr))))))))))))))))
					(exp (Lsyl blr_fewNone (iand ,(deep 1 'anr 'anl) anr)))))))
		# and stay while a row pushes
		(theorem F blr_freeTop ((A B C O S P class)) #"bls_order A B C O S /\ (pNat P /\ ~ paLT P (pAdd A blf_stack)) -> blm_less (blr_free A P S) (blr_free A (pAdd A blf_stack) S)"
			(let ((field-at (λ (name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) ,(n (field name)))))))
				`(Lsyl blm_lessAnd (iand (Lsyl blm_lessSpan (Lsyl blm_underLeft ,(region-under 'anl '("stop" "stack") '(("stop" "stack")))))
					(Lsyl blm_lessAnd (iand
						(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underLeft (Lsyl blm_underEnds (iand (iand (iand anrl ,(field-at "args")) (iand ,(field-at "stack") ,(field-at "args")))
							(iand anrr (Lsyl ordIrrefl ,(field-at "args"))))))))
						(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight ,(region-under 'anl '("places" End) '(("places" End))))))))))))
		(theorem F blr_wordsPushed ((M N A B C O S P K Q G L W E X class))
			#"((bls_order A B C O S /\ blr_fitsIn A P K) /\ blm_same (blr_pushed A P K) M N) /\ blt_words M (blr_apart A (pAdd A blf_stack) S) Q G L W E X -> blt_words N (blr_apart A (pAdd A blf_stack) S) Q G L W E X"
			`(Lmpd anr (Lsyl blt_words_keep (iand
				(Lsyl blm_sameLess (iand (Lsyl blr_freeTop (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anl))) (Lsyl blm_sameLess (iand (Lsyl blr_pushedFree anll) anlr))))
				(La1i (ax_mp tru blr_farApart))))))

		# --The new list is a set, as all in it are numbers
		(define nums #"(pNat G /\ (pNat X0 /\ (pNat X1 /\ pNat X2))) /\ (pNat U /\ pNat W)")
		(define made (str "(" nums #") /\ blt_words M T Q mz L W E X"))
		(define all "blr_listed G X0 X1 X2 X U")
		(theorem F blr_listNat ((M T Q L W E G X0 X1 X2 X U class) (j w set) (bound k v h z set)) (str "(" made #") /\ pr j w e. " all #" -> pNat j /\ pNat w")
			(let* ((num (λ steps (apply on (append '(anl anl anl) steps))))
					(one (λ (i . steps) `(exp (iand (mpbird (Lsyl bNatCong anrl) ,(n i)) (mpbird (Lsyl bNatCong anrr) ,(apply on (append '(anl anl anl anl anl anr) steps)))))))
					(word (snd `(Lmpd ,(on 'anr 'anl 'anr) (Lsyl (!! blr_wordOf k v) ,(on 'anl 'anl 'anr))))))
				`(Lmpd (Lsyl (!! blr_listOut k v) anr) (eord
					(exp (Lmpd anrr (eord (eord ,(one 0 'anl) ,(one 1 'anr 'anl)) ,(one 2 'anr 'anr))))
					(!! opsElim k (!! opsElim v (exp (iand
						(mpbid (Lsyl bNatCong ,(on 'anr 'anl 'anl 'anr)) (sylc pAddNat ,(num 'anl 'anl) ,(on 'anr 'anl 'anl 'anl)))
						(mpbird (Lsyl bNatCong anrr) (sylc pAddNat (Lsyl (!! blr_wordNat h z) (iand ,word ,(num 'anr 'anr))) ,(num 'anr 'anl)))))))))))
		(theorem F blr_listedSet ((M T Q L W E G X0 X1 X2 X U class)) (str made " -> xSet (" all ")")
			(let ((nats '(Lsyl (!! blr_listNat k w h z) (iand anll (Lsyl (bi2i blr_listAt) anrr)))) (in (λ (k . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 k)) steps)))))
				(named `(Lsyl (!! blr_pairsSet t i v o p q s) (!! iald t (exp (Lmpd (Lsyl (bi1i (!! relationBit a b)) anr) (!! opsElim a (!! opsElim b (exp
					(!! opsUseNat i ,(fst nats) (!! opsUseNat v (Lsyl ,(snd nats) anl) (Lsyl (!! blr_pairOf i v)
						(iand (iand ,(in 1 'anr 'anl) anrl) (mEqTrd (Lsyl (bi1i xOp) ,(in 2 'anr 'anl)) (sylc xPairEq (opsSym ,(in 1 'anr 'anr)) (opsSym anrr)))))))))))))))))
		(theorem F blr_noneFrom ((M T class)) "T. -> blt_words M T mz mz mz mz mz mz" (named 'blr_wordsNone))
		(theorem F blr_noWords () "T. -> blt_words mz mz mz mz mz mz mz mz" 'blr_noneFrom)
		(theorem F blr_listedNone ((G X0 X1 X2 class)) #"pNat G /\ (pNat X0 /\ (pNat X1 /\ pNat X2)) -> xSet (blr_listed G X0 X1 X2 mz mz)"
			`(Lsyl blr_listedSet (iand (iand Lid ,(let ((zero (n 0))) `(iand ,zero ,zero))) (La1i (ax_mp tru blr_noWords)))))

		# --The pushes on items that are known as a set only from what is given
		(define pushed "(blt_put Oi Ni Ax Bx Cx Dx Vx)")
		(define before (λ (js) (str #"((bls_order A B C O S /\ blr_fitsIn A T blc_size_work) /\ (blr_grows M A S Zs Dp P T Is " js #" /\ blr_mayPush A Dp " pushed "))")))
		(define item-sets '((hI "xSet Oi") (hN "xSet Ni") (hX "xSet Ax") (hY "xSet Bx") (hU "xSet Cx") (hW "xSet Dx") (hV "xSet Vx")))
		(define (put-text js) (str "(" (before js) #" /\ blr_puts M T Oi Ni mz Ax Bx Cx Dx Vx -> blr_grows M A S Zs Dp P (pAdd T blc_size_work) Is (pr (blt_with " pushed " mz mz) " js "))"))
		(define put-classes '(M A B C O S Zs Dp P T Is Js Oi Ni Ax Bx Cx Dx Vx))
		(theorem F blr_putC ((M A B C O S Zs Dp P T Is Js Oi Ni Ax Bx Cx Dx Vx class) (x set)) (str "x = Js -> (" (put-text "x") " <-> " (put-text "Js") ")") (proof (by congr)))
		(define F (add-theorem F 'blr_putSome `((,@put-classes class) (hT "xSet T") ,@item-sets) (str "xSet Js -> " (put-text "Js"))
			(named `(!! opsUse x Lid (mpbid (Lsyl blr_putC anr) (La1i (blr_growsPut hT ,@(map car item-sets) xSetS)))))))
		(define (front-at k) (number-text (+ (offset "blf_work_fronts") (* 8 k))))
		(define (list-text js)
			(str "((" (before js) #" /\ (blt_isLow " pushed #" /\ (((pNat G /\ ~ paLT (Tb1 u1) G) /\ (pNat E /\ (pNat U /\ pNat W))) /\ (blt_words M (blr_apart A (pAdd A blf_stack) S) Q0 mz L W E X /\ (Sn = pAdd U W \/ E = mz))))) /\ "
				#"(blr_puts M T Oi Ni (pAdd G E) Ax Bx Cx Dx Vx /\ (((mem_raw_loadRel M (pAdd T blf_work_front) u8 G /\ mem_raw_loadRel M (pAdd T blf_work_list) u8 L) /\ mem_raw_loadRel M (pAdd T blf_work_shift) u8 Sn) /\ "
				"(mem_raw_loadRel M (pAdd T " (front-at 0) #") u8 X0 /\ (mem_raw_loadRel M (pAdd T " (front-at 1) #") u8 X1 /\ mem_raw_loadRel M (pAdd T " (front-at 2) ") u8 X2)))) -> "
				"blr_grows M A S Zs Dp P (pAdd T blc_size_work) Is (pr (blt_with " pushed " (pAdd G E) (" all ")) " js "))"))
		(define list-classes (append put-classes '(G X0 X1 X2 X U E L W Sn Q0)))
		(define F (add-theorem F 'blr_listC `((,@list-classes class) (x set)) (str "x = Js -> (" (list-text "x") " <-> " (list-text "Js") ")") '(:steps (by congr))))
		(define list-sets '((hG "xSet G") (hL "xSet L") (hS "xSet Sn") (h0 "xSet X0") (h1 "xSet X1") (h2 "xSet X2")))
		(define F (add-theorem F 'blr_listSome `((,@list-classes class) (hT "xSet T") ,@item-sets ,@list-sets) (str "xSet Js -> " (list-text "Js"))
			(named `(!! opsUse x Lid (mpbid (Lsyl blr_listC anr) (La1i (blr_growsList hT ,@(map car item-sets) xSetS ,@(map car list-sets))))))))

		# --The same for the lift, and what a row knows of the item at work may be used to show it
		(define at-work "(pr (blt_with Fi E X) Is)")
		(define (lift js yn kc) (str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un " js " " yn " Rn Kt " kc " Bl P L R N b"))
		(define (many-text js)
			(str #"((blr_quiet A B C S Nb Ev Eh Lo /\ ((pNat Oc /\ ~ paLT blr_deepest Oc) /\ blr_recounts Lo Un " at-work " " js #")) /\ (((blm_ready P L M A N /\ blr_high M A S Fi E X) /\ "
				#"(bls_order A B C O S /\ (pr M Y e. Ev /\ pr M (pr Un " at-work ") e. Lo))) -> blr_makes M A S Zs Dp Is " js " Oc Bl Kt P L R N b) -> " (lift js "Y" "mz") ")"))
		(define many-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Js Rn Kt Oc Bl P L R N))
		(define many-sets '((hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hY "xSet Y") (hUn "xSet Un")))
		(define F (add-theorem F 'blr_manyC `((,@many-classes class) (b x set)) (str "x = Js -> (" (many-text "x") " <-> " (many-text "Js") ")") '(:steps (by congr))))
		(define F (add-theorem F 'blr_manySome `((,@many-classes class) (b set) ,@many-sets) (str "xSet Js -> " (many-text "Js"))
			(named `(!! opsUse x Lid (mpbid (Lsyl blr_manyC anr) (La1i (blr_liftMany ,@(map car many-sets) xSetS)))))))
		(define F (add-public F 'blr_liftHigh `((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Js Yn Rn Kt Kc Bl P L R N class) (b set))
			(str "(blr_high M A S Fi E X -> " (lift "Js" "Yn" "Kc") ") -> " (lift "Js" "Yn" "Kc"))
			(named `(exp (Lmpd anr (Lmpd ,(on 'anr 'anl 'anl 'anl 'anr 'anl 'anl) anl))))))
	))
