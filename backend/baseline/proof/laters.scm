# The rows that work through a list push themselves again, with the words behind the first one: what of the item at work such a row reads, and that push
(define-library (backend baseline proof laters)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof objects) add-public)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof highs) F) backend/baseline/proof/highs:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/laters"))
		(import-unit F backend/baseline/proof/highs:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (deep k . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 k)) steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		(define order "bls_order A B C O S")

		# --The words behind the first one
		(define row #"(pNat j /\ pNat w) /\ pr (ms j) w e. X")
		(def F pub blt_later ((X class) (dummy j w set)) class (str "relationClass j w (" row ")"))
		(def F local blr_behindRow ((X class) (j w set)) wff row)
		(theorem F blr_behindRowC ((X class) (j w h z set)) #"j = h /\ w = z -> (blr_behindRow X j w <-> blr_behindRow X h z)" (proof (by congr)))
		(theorem F blr_behindAt ((X class) (j w set)) "pr j w e. blt_later X <-> blr_behindRow X j w"
			(named `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl blr_behindRowC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F blr_behindC ((X J class) (i w set)) "i = J -> (pr i w e. X <-> pr J w e. X)" (proof (by congr)))
		(theorem F blr_behindNat ((J class)) "pNat J -> pNat (ms J)" (proof (by lia)))
		(theorem F blr_behindMore ((J K class)) #"(pNat J /\ pNat K) /\ paLT J K -> paLT (ms J) (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_behindLess ((J K class)) #"(pNat J /\ pNat K) /\ paLT (ms J) (ms K) -> paLT J K" (proof (by lia :cert ((0 1)))))
		(theorem F blr_behindSum ((L J class)) #"pNat L /\ pNat J -> pAdd L (pMul u8 (ms J)) = pAdd (pAdd L u8) (pMul u8 J)" (proof (by lia)))
		(define next-set '(La1i (ax_mp xSetS skvSucSet)))
		(define old "blt_words M T Q mz L S (ms K) X")
		(define given (str "(" old #" /\ (pNat K /\ (pNat L /\ pNat S)))"))
		(theorem F blr_behindHas ((M T Q L S K X class) (j set) (bound i w k z set)) (str given #" /\ (pNat j /\ paLT j K) -> E. w pr j w e. blt_later X")
			(let ((nat-j (on 'anl 'anr 'anl)) (words (on 'anl 'anl 'anl)))
				(named `(!! opsUse i ,next-set (Lmpd
					(Lmpd (iand (mpbird (Lsyl bNatCong anr) (Lsyl blr_behindNat ,nat-j))
							(mpbird ,(congr 'congr_paLT 'anr same) (Lsyl blr_behindMore (iand (iand ,nat-j ,(on 'anl 'anl 'anr 'anl)) ,(on 'anl 'anr 'anr)))))
						(Lsyl (!! blr_wordHas i w) ,words))
					(!! eximd w (exp (Lsyl (bi2i blr_behindAt) (iand
						(iand (Lsyl ,nat-j anl) (Lsyl (!! blr_wordNat k z) (iand (Lsyl anr (Lmpd anr (Lsyl (!! blr_wordOf i w) (Lsyl ,words anl)))) (Lsyl ,(on 'anl 'anl 'anr 'anr 'anr) anl))))
						(mpbid (Lsyl blr_behindC anlr) anr))))))))))
		(theorem F blr_behindWord ((M T Q R L S K X class) (bound j w i k z h y set))
			(str given #" /\ pr j w e. blt_later X -> (pNat j /\ paLT j K) /\ blt_word M T R mz (pAdd L u8) S j w")
			(let* ((up (λ (p) `(Lsyl ,p anl))) (row (up '(Lsyl (bi1i blr_behindAt) anr))) (nat-j (fst (fst row))) (i-is 'anr)
					(was `(Lmpd (mpbird (Lsyl blr_behindC anr) ,(snd row)) (Lsyl (!! blr_wordOf i w) ,(on 'anl 'anl 'anl)))) (i-below (fst was))
					(back (λ steps (apply on (cons 'anr steps)))) (low (λ (p) `(Lsyl ,p anl)))
					(sum `(mEqTrd (Lsyl Taddeq2 (Lsyl Tmuleq2 (mEqTrd (Lsyl blr_zeroIs ,(back 'anl)) ,(low i-is))))
						(Lsyl blr_behindSum (iand ,(low (on 'anl 'anl 'anr 'anr 'anl)) ,(low nat-j))))))
				(named `(!! opsUse i ,next-set (iand
					(iand ,nat-j (Lsyl blr_behindLess (iand (iand ,nat-j ,(on 'anl 'anl 'anr 'anl)) (mpbid ,(congr 'congr_paLT i-is same) ,(snd i-below)))))
					(Lmpd (Lsyl (!! blr_wordOut k z) ,(snd was)) (eord
						(exp (sylc absurd (Lsyl blr_notBelow ,(low (fst i-below))) anrl))
						(!! opsElim k (!! opsElim z (exp (Lmpd
							(iand (iand ,(low nat-j) (Lsyl blr_zeroMore ,(low nat-j)))
								(iand (iand (Lsyl blr_atSum (iand ,sum ,(back 'anr 'anl 'anl))) (mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 ,sum))) ,(back 'anr 'anl 'anr))) ,(back 'anr 'anr)))
							(La1i (ax_mp (iani xSetS xSetS) (!! blr_backAt h y))))))))))))))
		(theorem F pub blr_behindWords ((M T Q R L S K X class) (bound j w i k z h y set)) (str given " -> blt_words M T R mz (pAdd L u8) S K (blt_later X)")
			(named '(iand (!! iald j (exp (!! blr_behindHas i w k z))) (!! iald j (!! iald w (exp (!! blr_behindWord j w i k z h y)))))))
		(theorem F pub blr_behindSet ((X class) (bound t a b i v o p q s set)) "T. -> xSet (blt_later X)"
			(named `(Lsyl (!! blr_pairsSet t i v o p q s) (!! iald t (exp (Lmpd (Lsyl (bi1i (!! relationBit a b)) anr) (!! opsElim a (!! opsElim b (exp
				(!! opsUseNat i ,(on 'anr 'anr 'anl 'anl) (!! opsUseNat v (Lsyl ,(on 'anr 'anr 'anl 'anr) anl) (Lsyl (!! blr_pairOf i v)
					(iand (iand ,(deep 1 'anr 'anl) anrl) (mEqTrd (Lsyl (bi1i xOp) ,(deep 2 'anr 'anl)) (sylc xPairEq (opsSym ,(deep 1 'anr 'anr)) (opsSym anrr))))))))))))))))

		# --What the item at work says of its list where it has a word
		(define (load f v) (str "mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_" f ") u8 " v))
		(define at-stack "(blr_apart A (pAdd A blf_stack) S)")
		(define (listing l s k) (str "((" (load "front" "mz") #" /\ (" (load "list" l) #" /\ " (load "shift" s) #")) /\ (blt_words M " at-stack " (pAdd A blf_current) mz " l " " s " " k #" X /\ paLT " s " blc_names))"))
		(theorem F blr_someWord ((K class)) "pNat K -> ~ ms K = mz" (proof (by lia)))
		(theorem F pub blr_listOfHigh ((M A S Fi K X class) (bound l s set)) (str #"pNat K /\ blr_high M A S Fi (ms K) X -> E. l E. s " (listing "l" "s" "(ms K)"))
			(named `(Lmpd ,(on 'anr 'anr 'anr) (eord (exp (sylc absurd (Lsyl blr_someWord anll) ,(on 'anr 'anl 'anl))) (La1i id)))))
		(define words "blt_words M T Q mz L S E X")
		(define low "~ paLT u800000000000 (pAdd L u8)")
		(define (first w) (str "E. z ((mem_raw_loadRel M L u8 z /\\ (" low #" /\ blm_under L (pAdd L u8) T)) /\ " w " = pAdd z S)"))
		(theorem F blr_firstPlace ((L class)) "pNat L -> pAdd L (pMul u8 mz) = L" (proof (by lia)))
		(theorem F blr_firstC ((X W class) (j w set)) #"j = mz /\ w = W -> (pr j w e. X <-> pr mz W e. X)" (proof (by congr)))
		(theorem F pub blr_firstWord ((M T Q L S E X W class) (bound j w k z set) (hW "xSet W")) (str "(" words #" /\ pNat L) /\ pr mz W e. X -> " (first "W"))
			(let* ((low (λ (p) `(Lsyl ,p anl))) (back (λ steps (apply on (cons 'anr steps))))
					(was `(Lmpd (mpbird (Lsyl blr_firstC (iand anlr anr)) ,(on 'anl 'anl 'anr)) (Lsyl (!! blr_wordOf j w) ,(on 'anl 'anl 'anl 'anl))))
					(place `(mEqTrd (Lsyl Taddeq2 (Lsyl Tmuleq2 (mEqTrd (Lsyl blr_zeroIs ,(back 'anl)) ,(low 'anlr)))) (Lsyl blr_firstPlace ,(low (on 'anl 'anl 'anl 'anr)))))
					(at (back 'anr 'anl 'anl)))
				(named `(!! opsUse j (La1i ,(num 0)) (!! opsUse w (La1i hW) (Lmpd (Lsyl (!! blr_wordOut k z) ,(snd was)) (eord
					(exp (sylc absurd (Lsyl blr_notBelow ,(low (pth was 'anl 'anl))) anrl))
					(!! opsElim k (!! eximd z (exp (iand
						(iand (mpbid ,(congr 'congr_mem_raw_loadRel same place same same) ,(fst at)) (iand (mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 ,place))) ,(back 'anr 'anl 'anr))
							(mpbid ,(congr 'congr_blm_under place `(Lsyl Taddeq1 ,place) same) ,(pth at 'anr 'anr))))
						(mEqTrd (opsSym ,(low 'anr)) ,(back 'anr 'anr)))))))))))))
		(theorem F blr_someBelow ((K class)) "pNat K -> paLT mz (ms K)" (proof (by lia)))
		(theorem F blr_firstHas ((M T Q L S K X class) (bound j w set)) #"blt_words M T Q mz L S (ms K) X /\ pNat K -> E. w pr mz w e. X"
			(named `(!! opsUse j (La1i ,(num 0)) (Lmpd
				(Lmpd (iand (mpbird (Lsyl bNatCong anr) ,(n 0)) (mpbird ,(congr 'congr_paLT 'anr same) (Lsyl blr_someBelow anlr))) (Lsyl (!! blr_wordHas j w) anll))
				(!! eximd w (exp (mpbid (Lsyl blr_behindC anlr) anr)))))))
		# as the last one lies below 2^47, there are fewer
		(theorem F blr_lastBelow ((L K class)) #"(pNat L /\ pNat K) /\ ~ paLT u800000000000 (pAdd (pAdd L (pMul u8 K)) u8) -> paLT K u800000000000" (proof (by lia :cert ((0 1)))))
		(theorem F pub blr_countBelow ((M T Q L S K X class) (bound j w k z set) (hK "xSet K")) #"blt_words M T Q mz L S (ms K) X /\ (pNat K /\ pNat L) -> paLT K u800000000000"
			(let* ((back (λ steps (apply on (cons 'anr steps)))) (nat-j '(mpbird (Lsyl bNatCong anr) (Lsyl anrl anl)))
					(has `(Lmpd (iand ,nat-j (mpbird ,(congr 'congr_paLT 'anr same) (Lsyl blr_belowNext ,(on 'anl 'anr 'anl)))) (Lsyl (!! blr_wordHas j w) anll)))
					(up (λ (p) `(Lsyl ,p ,(on 'anl 'anl)))) (is `(mEqTrd (Lsyl blr_zeroIs ,(back 'anl)) ,(up 'anr))))
				(named `(!! opsUse j (La1i hK) (Lmpd ,has (!! opsElim w (exp
					(Lmpd (Lsyl (!! blr_wordOut k z) (Lsyl anr (Lmpd anr (Lsyl (!! blr_wordOf j w) ,(on 'anl 'anl 'anl))))) (eord
						(exp (sylc absurd (Lsyl blr_notBelow ,(up nat-j)) anrl))
						(!! opsElim k (!! opsElim z (exp
							(Lsyl blr_lastBelow (iand (iand ,(up (on 'anl 'anr 'anr)) ,(up (on 'anl 'anr 'anl)))
								(mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 (Lsyl Taddeq2 (Lsyl Tmuleq2 ,is))))) ,(back 'anr 'anl 'anr))))))))))))))))

		# --No push from such a place on writes there
		(define fits (str order #" /\ blr_fitsIn A P K"))
		(theorem F blr_freeFar ((A P S class)) (str #"pNat P /\ ~ paLT P (pAdd A blf_stack) -> blm_far (blr_free A P S) " at-stack)
			(let* ((all '(La1i (ax_mp tru blr_farApart))) (rest `(Lsyl blr_farSnd ,all)))
				`(Lsyl blm_farAnd (iand (Lsyl blr_farFst ,all)
					(Lsyl blm_farAnd (iand (Lsyl (blr_farLater blm_addSet blm_addSet) (iand (Lsyl blr_farFst ,rest) Lid)) (Lsyl blr_farSnd ,rest)))))))
		(theorem F blr_pushedFar ((A B C O S P K class)) (str fits " -> blm_far (blr_pushed A P K) " at-stack)
			`(Lsyl blm_farLeft (iand (Lsyl blr_freeFar ,(on 'anr 'anl)) blr_pushedFree)))
		(theorem F blr_clearC ((L X Y class) (u v set)) #"u = X /\ v = Y -> ((~ paLT L v \/ ~ paLT u (pAdd L u8)) <-> (~ paLT L Y \/ ~ paLT X (pAdd L u8)))" (proof (by congr)))
		(theorem F blr_clearSpan ((L X Y class) (bound u v set) (hX "xSet X") (hY "xSet Y")) #"blm_clear L (blm_span X Y) -> ~ paLT L Y \/ ~ paLT X (pAdd L u8)"
			(named '(!! opsUse u (La1i hX) (!! opsUse v (La1i hY) (mpbid (Lsyl blr_clearC (iand anlr anr))
				(Lmpd (mpbird (Lsyl blr_pairC (iand anlr anr)) (La1i (blm_spanHas hX hY))) (Lsyl (!! eal v) (Lsyl (!! eal u) anll))))))))
		(theorem F blr_firstApart ((A B C O S P K L class) (bound u v set))
			(str "(" fits #") /\ (pNat L /\ blm_under L (pAdd L u8) " at-stack #") -> blm_apart (pAdd A blf_top) (pAdd A blf_stack) (pAdd L mz) (pAdd L u8) /\ blm_apart (pAdd L mz) (pAdd L u8) (pAdd P mz) (pAdd P K)")
			(let ((clear (λ (part) `(Lsyl (!! blr_clearSpan u v blm_addSet blm_addSet) (Lsyl blm_farClear (iand (Lsyl ,part (Lsyl blr_pushedFar anl)) anr)))))
					(zero (λ (x) `(noteqd ,(congr 'congr_paLT x same)))) (l-is `(opsSym (Lsyl blm_zero anrl))))
				(named `(iand
					(Lmpd ,(clear 'blr_farFst) (eord (exp (orrd (mpbird ,(zero `(Lsyl ,l-is anl)) anr))) (exp (orld anr))))
					(Lmpd ,(clear 'blr_farSnd) (eord (exp (orld (mpbird ,(zero `(Lsyl ,l-is anl)) anr))) (exp (orrd anr))))))))

		# --The push of an item of rank 1 or 2 whose `E` words `X` are a list of the item at work
		(define item-sets '((hI "xSet Oi") (hN "xSet Ni") (hX "xSet Ax") (hY "xSet Bx") (hU "xSet Cx") (hW "xSet Dx") (hV "xSet Vx")))
		(define item-hyps (map car item-sets))
		(define pushed "(blt_put Oi Ni Ax Bx Cx Dx Vx)")
		(define (top-load f v) (str "mem_raw_loadRel M (pAdd T blf_work_" f ") u8 " v))
		(define F (add-public F 'blr_growsWork `((M A B C O S Zs Dp P T Is Js Oi Ni Ax Bx Cx Dx Vx E L W Q0 X class) (bound g l s set) (hT "xSet T") ,@item-sets (hJ "xSet Js") (hE "xSet E") (hL "xSet L") (hS "xSet W"))
			(str "(((" order #" /\ blr_fitsIn A T blc_size_work) /\ (blr_grows M A S Zs Dp P T Is Js /\ pr T " pushed #" e. Dp)) /\ ((blt_words M " at-stack #" Q0 mz L W E X /\ paLT W blc_names) /\ xSet X)) /\ (blr_puts M T Oi Ni E Ax Bx Cx Dx Vx /\ (("
				(top-load "front" "mz") #" /\ " (top-load "list" "L") #") /\ " (top-load "shift" "W") ")) -> blr_grows M A S Zs Dp P (pAdd T blc_size_work) Is (pr (blt_with " pushed " E X) Js)")
			(let* ((g (λ steps (apply on (append '(anl anl) steps)))) (fits (g 'anl)) (t (pth fits 'anr 'anl 'anl)) (words (on 'anl 'anr 'anl))
					(own (λ (f . steps) `(Lsyl (blr_ownAt hT) (iand (iand ,fits (iand ,(n (offset f)) (Lsyl ,(string->symbol (str "blr_endsAt" (number->string (offset f)))) ,t))) ,(apply on (append '(anr anr) steps)))))))
				(named `(Lmpd
					(iand (iand (Lsyl anl ,fits) (iand ,(g 'anr 'anl) ,(pth fits 'anr 'anr 'anr))) (iand ,(g 'anr 'anr) (Lsyl (!! blr_highOf g l s ,(num 0) hL hS) (iand
						(Lsyl (blr_putsHead hT ,@item-hyps) (iand ,fits anrl))
						(iand (iand (iand ,(own "blf_work_front" 'anl 'anl) ,(own "blf_work_list" 'anl 'anr)) ,(own "blf_work_shift" 'anr))
							(iand (Lsyl blr_wordsFrom (iand ,(fst words) (Lsyl blr_apartTop ,fits))) (iand ,same ,(snd words))))))))
					(Lsyl (blr_growsSome hT ,(apply pS item-hyps) hE hJ) ,(on 'anl 'anr 'anr)))))))
	))
