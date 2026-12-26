# The items of rank 1 that a row of a record of rank 2 pushes, whose words are lists of the arena, and the names after such a row
(define-library (backend baseline proof highs)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-ne)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof objects) add-public)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof known) F) backend/baseline/proof/known:)
		(prefix (only (backend baseline proof lisps) F) backend/baseline/proof/lisps:))
	(export F not-listed names-end)
	(begin
		(define F (unit "backend/baseline/proof/highs"))
		(import-unit F backend/baseline/proof/known:F)
		(import-unit F backend/baseline/proof/lisps:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		(define order "bls_order A B C O S")
		(define item (offset "blc_size_work"))
		(define names (offset "blc_names"))
		(define (at-field p name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) ,(n (field name)))))

		# --Which ops have no list
		(define (listed i) (str "(" i #" = blc_any_block \/ (" i #" = blc_any_jump \/ (" i #" = pAdd blc_up blc_op_jump_indirect \/ " i " = blc_op_new)))"))
		(theorem F blr_listedC ((I J class)) (str "I = J -> (" (listed "I") " <-> " (listed "J") ")") (proof (by congr)))
		(define F (add-theorem F 'blr_opBare `((I R class) (bound j k set) (hI "xSet I") (hR "xSet R") (h ,(str (listed "I") " -> ~ I = I"))) "~ blt_lists (pr I R)"
			(named `(ax_mp tru (inotda (Lmpd (Lsyl (!! blr_listsOut j k) anr) (!! opsElim j (!! opsElim k (exp
				(sylc absurd (Lsyl h (mpbird (Lsyl blr_listedC (Lsyl anl (xInjD hI hR xSetS xSetS anrl))) anrr)) ,same))))))))))
		# the proof of H for the op K
		(define (not-listed k)
			(let* ((up (offset "blc_up")) (indirect (offset "blc_op-jump-indirect")) (ne (λ (c is) `(sylc absurd (La1i ,(bkM-ne k c)) ,is))))
				`(eori ,(ne (offset "blc_any-block") 'Lid) (eori ,(ne (offset "blc_any-jump") 'Lid)
					(eori ,(ne (+ up indirect) `(mEqTrd Lid (La1i ,(bkM-add up indirect)))) ,(ne (offset "blc_op-new") 'Lid))))))

		# --Words of another item, also in a larger region. WORDS has those of the 1st item, AT gets the place of each into the region
		(define (words-moved words at)
			(let ((was `(Lmpd anr (Lsyl (!! blr_wordOf j w) (Lsyl ,words anl)))))
				(named `(iand (Lsyl anl (Lsyl (!! blr_wordsAll j w) ,words))
					(!! iald j (!! iald w (exp (iand ,(fst was) (Lmpd ,(snd was) (exp (Lmpd (Lsyl (!! blr_wordOut k z) anr) (eord
						(exp (sylc absurd (Lsyl blr_notBelow (Lsyl ,(pth was 'anl 'anl) anll)) anrl))
						(!! opsElim k (!! opsElim z (exp (Lsyl (!! blr_wordBack k z) (iand ,(on 'anr 'anl)
							(iand (iand ,(at (on 'anr 'anr 'anl 'anl)) ,(on 'anr 'anr 'anl 'anr)) ,(on 'anr 'anr 'anr)))))))))))))))))))
		(theorem F blr_wordsFrom ((M T U Q R L S E X class) (bound j w k z set))
			#"blt_words M T Q mz L S E X /\ blm_less T U -> blt_words M U R mz L S E X"
			(words-moved 'anl (λ (p) `(Lsyl blr_atLess (iand ,p ,(on 'anl 'anl 'anl 'anr))))))
		(theorem F blr_wordsSame ((M T Q R L S E X class) (bound j w k z set))
			"blt_words M T Q mz L S E X -> blt_words M T R mz L S E X" (words-moved 'Lid (λ (p) p)))

		# --The next type is that of any value
		(define (back k z) (str "((pNat " k #" /\ pAdd mz " k #" = J) /\ ((blt_at M T L (pMul u8 " k ") " z #" /\ ~ paLT u800000000000 (pAdd (pAdd L (pMul u8 " k #")) u8)) /\ X = pAdd " z " S))"))
		(define (backs k z) (str (back k z) " -> blt_word M T Q mz L S J X"))
		(theorem F blr_backC ((M T Q L S J X K Z class) (k z set)) (str #"k = K /\ z = Z -> ((" (backs "k" "z") ") <-> (" (backs "K" "Z") "))") (proof (by congr)))
		(theorem F blr_backAt ((M T Q L S J X K Z class) (bound k z set)) (str #"xSet K /\ xSet Z -> (" (backs "K" "Z") ")")
			'(!! opsUse k anl (!! opsUse z (Lsyl anr anl) (mpbid (Lsyl blr_backC (iand anlr anr)) (La1i (!! blr_wordBack k z))))))
		(theorem F blr_lastTypeIs ((J K class)) #"(pNat J /\ pNat K) /\ ms J = ms K -> J = K" (proof (by lia :cert ((0 1)))))
		(theorem F blr_lastOver ((J K class)) #"(pNat J /\ pNat K) /\ word_le K J -> ~ paLT (ms J) (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_isLast ((J K class)) #"(pNat J /\ pNat K) /\ (paLT J (ms K) /\ word_le K J) -> J = K"
			'(Lmpd (sylc ordSuccBound anll anrl) (eord (exp (Lsyl blr_lastTypeIs (iand anll anr))) (exp (sylc absurd (Lsyl blr_lastOver (iand anll (Lsyl anrr anl))) anr)))))
		(theorem F blr_belowMore ((J K class)) #"(pNat J /\ pNat K) /\ paLT J K -> paLT J (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_belowNext ((K class)) "pNat K -> paLT K (ms K)" (proof (by lia)))
		(theorem F blr_zeroMore ((K class)) "pNat K -> pAdd mz K = K" (proof (by lia)))
		(define V '(La1i xSetS))
		(define typed "(blr_lispTyped X K Tn)")
		(theorem F blr_typedWords ((M T U Q R L K X Tn class) (bound j w k z set))
			(str #"(blt_words M T Q mz L mz K X /\ (pNat K /\ blm_less T U)) /\ (blt_at M U L (pMul u8 K) Tn /\ ~ paLT u800000000000 (pAdd (pAdd L (pMul u8 K)) u8)) -> blt_words M U R mz L mz (ms K) " typed)
			(let* ((up (λ (k . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 k)) steps)))) (nat-k (λ (k) (up k 'anl 'anr 'anl))) (words (λ (k) (up k 'anl 'anl))) (less (λ (k) (up k 'anl 'anr 'anr)))
					(comes (λ (p) `(mpbird (Lsyl blr_lispTypedIs (iand ,V ,V)) ,p))) (goes (λ (p) `(mpbid (Lsyl blr_lispTypedIs (iand ,V ,V)) ,p)))
					(old `(Lmpd anr (Lsyl (!! blr_wordOf j w) ,(words 2)))) (moved `(Lmpd anr (Lsyl (!! blr_wordOf j w) (Lsyl blr_wordsFrom (iand ,(words 2) ,(less 2)))))))
				(named `(iand
					(!! iald j (exp (Lmpd (sylc word_compare anrl ,(nat-k 1)) (eord
						(exp (Lmpd (Lsyl (!! blr_someSet w) (Lsyl abl_natSet (Lsyl blr_atNat ,(up 2 'anr 'anl)))) (!! eximd w (exp ,(comes `(orrd (iand (Lsyl blr_isLast (iand (iand ,(on 'anl 'anl 'anr 'anl) ,(nat-k 3)) (iand ,(on 'anl 'anl 'anr 'anr) ,(on 'anl 'anr)))) anr)))))))
						(exp (Lmpd (Lmpd (iand ,(on 'anl 'anr 'anl) anr) (Lsyl (!! blr_wordHas j w) ,(words 2))) (!! eximd w (exp ,(comes '(orld anr))))))))))
					(!! iald j (!! iald w (exp (Lmpd ,(goes 'anr) (eord
						(exp (iand (iand ,(pth old 'anl 'anl) (Lsyl blr_belowMore (iand (iand ,(pth old 'anl 'anl) ,(nat-k 2)) ,(pth old 'anl 'anr)))) ,(snd moved)))
						(exp (iand
							(iand (mpbird (Lsyl bNatCong anrl) ,(nat-k 2)) (mpbird ,(congr 'congr_paLT 'anrl same) (Lsyl blr_belowNext ,(nat-k 2))))
							(Lmpd (iand (iand ,(nat-k 2) (mEqTrd (Lsyl blr_zeroMore ,(nat-k 2)) (opsSym anrl))) (iand ,(up 2 'anr) (mEqTrd anrr (opsSym (Lsyl blr_addNone (Lsyl blr_atNat ,(up 2 'anr 'anl)))))))
								(Lsyl (!! blr_backAt k z) (iand (Lsyl abl_natSet ,(nat-k 2)) (Lsyl abl_natSet (Lsyl blr_atNat ,(up 2 'anr 'anl)))))))))))))))))

		# --The lists of the arena are where no row but one of a record of rank 2 writes
		(define names-end "(pAdd (pAdd A blf_types) (pMul u8 K))")
		(define lists "(blm_span (pAdd A blf_numbers) (pAdd A blf_places))")
		(define free '(("stop" "stack") ("stack" "args") ("places" End)))
		(theorem F blr_listsApart ((A B C O S class)) (str order " -> blm_under (pAdd A blf_numbers) (pAdd A blf_places) (blr_apart A (pAdd A blf_stack) S)")
			(named `(Lsyl (blr_apartHas blm_addSet blm_addSet) (iand (iand ,(at-field 'Lid "numbers") ,(at-field 'Lid "places")) ,(region-far 'Lid free '(("numbers" "places")))))))
		(theorem F blr_numbersIn ((A B C O S class)) (str order " -> blm_less (blm_span (pAdd A blf_numbers) (pAdd A blf_types)) " lists)
			(named (region-less 'Lid '(("numbers" "types")) '(("numbers" "places")))))
		(theorem F blr_endNat ((A K class)) (str #"pNat A /\ pNat K -> pNat " names-end) (proof (by lia)))
		(theorem F blr_endBelow ((A K class)) (str #"(pNat A /\ pNat K) /\ ~ paLT blc_names K -> ~ paLT (pAdd A blf_places) " names-end) (proof (by lia :cert ((0 8)))))
		(theorem F blr_typesIn ((A B C O S K class)) (str order #" /\ (pNat K /\ ~ paLT blc_names K) -> blm_less (blm_span (pAdd A blf_types) " names-end ") " lists)
			(let ((nat-a '(Lsyl bls_natA anl)))
				`(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (iand ,(at-field 'anl "types") (Lsyl blr_endNat (iand ,nat-a anrl))) (iand ,(at-field 'anl "numbers") ,(at-field 'anl "places")))
					(iand (Lsyl blm_addLe (iand (iand (iand ,nat-a ,(n (field "numbers"))) ,(n (field "types"))) (La1i ,(le (field "numbers") (field "types")))))
						(Lsyl blr_endBelow (iand (iand ,nat-a anrl) anrr))))))))

		# --The item of rank 1 at Q: no word in front, and a shift below the number of names
		(define (high-text g l s)
			(str #"blt_head M T Q Fi E /\ (((blt_at M T Q blf_work_front " g #" /\ blt_at M T Q blf_work_list " l #") /\ blt_at M T Q blf_work_shift " s #") /\ (blt_words M U Q " g " " l " " s
				#" E X /\ (" g #" = mz /\ paLT " s " blc_names))) -> blt_held M T U Q Fi E X"))
		(theorem F blr_highSet ((M T U Q Fi E X class) (bound g l s set)) (high-text "g" "l" "s")
			(named `(iand anl (orrd ,(ex '(g l s) `(iand anrl (orrd ,(on 'anr 'anr))))))))
		(theorem F blr_highC ((M T U Q Fi E X G L W class) (g l s set)) (str #"(g = G /\ l = L) /\ s = W -> ((" (high-text "g" "l" "s") ") <-> (" (high-text "G" "L" "W") "))") (proof (by congr)))
		(theorem F blr_highOf ((M T U Q Fi E X G L W class) (bound g l s set) (hG "xSet G") (hL "xSet L") (hW "xSet W")) (high-text "G" "L" "W")
			(named `(ax_mp tru ,(wits '((g hG) (l hL) (s hW)) `(mpbid (Lsyl blr_highC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (La1i (!! blr_highSet g l s)))))))

		# --An item with such words is pushed; and one without, where only this one may be
		(define item-sets '((hI "xSet Oi") (hN "xSet Ni") (hX "xSet Ax") (hY "xSet Bx") (hU "xSet Cx") (hW "xSet Dx") (hV "xSet Vx")))
		(define F-set (apply pS (map car item-sets)))
		(define item-classes '(M A B C O S Zs Dp P T Is Js Oi Ni Ax Bx Cx Dx Vx))
		(define pushed "(blt_put Oi Ni Ax Bx Cx Dx Vx)")
		(define before (λ (may) (str "((" order #" /\ blr_fitsIn A T blc_size_work) /\ (blr_grows M A S Zs Dp P T Is Js /\ " may "))")))
		(define (grown e x) (str "blr_grows M A S Zs Dp P (pAdd T blc_size_work) Is (pr (blt_with " pushed " " e " " x ") Js)"))
		(define (ready deep) (let ((g (λ steps (apply on (append deep steps))))) `(iand ,(g 'anl 'anl) (iand ,(g 'anr 'anl) ,(g 'anl 'anr 'anr 'anr)))))
		(define F (add-public F 'blr_growsBare `((,@item-classes class) (hT "xSet T") ,@item-sets (hJ "xSet Js"))
			(str "(" (before (str "(pr T " pushed #" e. Dp /\ ~ blt_lists " pushed ")")) #") /\ blr_puts M T Oi Ni mz Ax Bx Cx Dx Vx -> " (grown "mz" "mz"))
			`(Lsyl (blr_growsPush hT ,F-set ,(num 0) ,(num 0) hJ) (iand ,(ready '(anl))
				(iand ,(on 'anl 'anr 'anr 'anl) (Lsyl (blr_putsWork hT hI hN hX hY hU hW hV) (iand ,(on 'anl 'anl) (iand anr ,(on 'anl 'anr 'anr 'anr)))))))))
		(define (load f v) (str "mem_raw_loadRel M (pAdd T blf_work_" f ") u8 " v))
		(define F (add-public F 'blr_growsHigh `((,@item-classes E L W X class) (bound g l s set) (hT "xSet T") ,@item-sets (hJ "xSet Js") (hE "xSet E") (hL "xSet L") (hS "xSet W"))
			(str "((" (before (str "pr T " pushed " e. Dp")) #" /\ ((blt_words M " lists #" mz mz L W E X /\ paLT W blc_names) /\ xSet X)) /\ (blr_puts M T Oi Ni E Ax Bx Cx Dx Vx /\ (("
				(load "front" "mz") #" /\ " (load "list" "L") #") /\ " (load "shift" "W") "))) -> " (grown "E" "X"))
			(let* ((fits (on 'anl 'anl 'anl)) (t (pth fits 'anr 'anl 'anl)) (words (on 'anl 'anr 'anl))
					(own (λ (f . steps) `(Lsyl (blr_ownAt hT) (iand (iand ,fits (iand ,(n (offset f)) (Lsyl ,(string->symbol (str "blr_endsAt" (number->string (offset f)))) ,t))) ,(apply on (append '(anr anr) steps)))))))
				(named `(Lmpd
					(iand ,(ready '(anl anl)) (iand ,(on 'anl 'anl 'anr 'anr) (Lsyl (!! blr_highOf g l s ,(num 0) hL hS) (iand
						(Lsyl (blr_putsHead hT hI hN hX hY hU hW hV) (iand ,fits anrl))
						(iand (iand (iand ,(own "blf_work_front" 'anl 'anl) ,(own "blf_work_list" 'anl 'anr)) ,(own "blf_work_shift" 'anr))
							(iand (Lsyl blr_wordsFrom (iand ,(pth words 'anl) (Lsyl blm_lessSpan (Lsyl blr_listsApart (Lsyl anl ,fits)))))
								(iand ,same ,(pth words 'anr))))))))
					(Lsyl (blr_growsSome hT ,F-set hE hJ) ,(on 'anl 'anr 'anr)))))))
	))
