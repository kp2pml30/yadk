# The stack of the items to come: where their words may be while rows write, that no row of rank 0 changes them, and the push of an item
(define-library (backend baseline proof stack)
	(import (owl toplevel)
		(core file)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(backend baseline proof regions)
		(only (backend baseline proof relate) writes)
		(only (backend baseline proof held) held)
		(prefix (only (backend baseline proof held) F) backend/baseline/proof/held:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/stack"))
		(import-unit F backend/baseline/proof/held:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define item (offset "blc_size_work"))
		(define order "bls_order A B C O S")
		# from the order P: the place of a field, and that those of 2 are in their order
		(define (at-field p name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) ,(n (field name)))))
		(define (up-to p a b) `(Lsyl blm_addLe (iand (iand (iand (Lsyl bls_natA ,p) ,(n (field a))) ,(n (field b))) (La1i ,(le (field a) (field b))))))
		# `~ paLT B W` from the numbers B, Y and W and that B isn't below Y, nor Y below W
		(define (over b y w yw by) `(Lsyl blk_less1 (iand (iand (iand (iand ,b ,y) ,w) ,yw) ,by)))
		(define (irrefl p) `(Lsyl ordIrrefl ,p))

		# --What is free, and what is apart from it
		(def F blr_free ((A P S class)) class "blm_and (blm_span (pAdd A blf_stop) (pAdd A blf_stack)) (blm_and (blm_span P (pAdd A blf_args)) (blm_span (pAdd A blf_places) (pAdd A S)))")
		(def F blr_arena ((A S class)) class
			"blm_and (blm_span (pAdd A blf_stop) (pAdd A blf_stack)) (blm_and (blm_span (pAdd A blf_stack) (pAdd A blf_args)) (blm_and (blm_span (pAdd A blf_args) (pAdd A blf_places)) (blm_span (pAdd A blf_places) (pAdd A S))))")
		(define (body region x y) (str "(pNat " x #" /\ pNat " y #") /\ blm_far (" region ") (blm_span " x " " y ")"))
		(define apart-from "blr_free A P S")
		(define outside-of "blr_arena A S")
		(def F blr_apart ((A P S class) (dummy x y set)) class (str "relationClass x y (" (body apart-from "x" "y") ")"))
		(def F blr_outside ((A S class) (dummy x y set)) class (str "relationClass x y (" (body outside-of "x" "y") ")"))
		(define F (congr-lemmas F '((blm_far 2 #t) (blr_free 3 #f) (blr_apart 3 #f) (blr_arena 2 #f) (blr_outside 2 #f))))
		(define (add-public F name binders text proof)
			(put F 'decls (cons (list 'theorem name 'pub (assert-text "theorem" name binders text) (cons proof binders)) (get F 'decls '()))))
		# the spans of the set NAME ARGS are those that are far from REGION
		(define (spans-of F name args region)
			(define (sym s) (string->symbol (str name s)))
			(define all (str name (foldr (λ (a r) (str " " (symbol->string a) r)) "" args)))
			(define of (λ (x y) (str (body region x y) " -> blm_under " x " " y " (" all ")")))
			(let* ((F (add-theorem F (sym "C") `((,@args class) (x y v w set)) (str #"x = v /\ y = w -> ((" (body region "x" "y") ") <-> (" (body region "v" "w") "))") '(:steps (by congr))))
					(F (add-theorem F (sym "At") `((,@args class) (x y set)) (str "pr x y e. " all " <-> (" (body region "x" "y") ")")
						`(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl ,(sym "C") (iand ,(eqs 'anl) ,(eqs 'anr))))))
					(F (add-theorem F (sym "Of") `((,@args class) (x y set)) (of "x" "y")
						`(Lsyl blm_underAt (iand (bi2i ,(sym "At")) (iand (iand anl anl) (iand ,(irrefl 'anll) ,(irrefl 'anlr)))))))
					(F (add-theorem F (sym "OfC") `((,@args X Y class) (x y set)) (str #"x = X /\ y = Y -> ((" (of "x" "y") ") <-> (" (of "X" "Y") "))") '(:steps (by congr)))))
				(add-public F (sym "Has") `((,@args X Y class) (hX "xSet X") (hY "xSet Y")) (of "X" "Y")
					(named `(ax_mp tru ,(wits '((x hX) (y hY)) `(mpbid (Lsyl ,(sym "OfC") (iand ,(at 2 1) ,(at 2 2))) (La1i ,(sym "Of")))))))))
		(define F (spans-of (spans-of F "blr_apart" '(A P S) apart-from) "blr_outside" '(A S) outside-of))
		(define (beside p q) (str "((pNat x /\\ pNat y) /\\ (pNat " p " /\\ pNat " q ")) /\\ (~ paLT " p " y \\/ ~ paLT x " q ")"))
		(theorem F blr_pairC ((X Y T class) (p q set)) #"p = X /\ q = Y -> (pr p q e. T <-> pr X Y e. T)" (proof (by congr)))
		(theorem F blr_besideC ((X Y class) (x y p q set)) (str #"p = X /\ q = Y -> ((" (beside "p" "q") ") <-> (" (beside "X" "Y") "))") (proof (by congr)))
		(theorem F blr_farSpanAt ((S X Y class) (bound x y set) (hX "xSet X") (hY "xSet Y")) (str #"blm_far S (blm_span X Y) /\ pr x y e. S -> " (beside "X" "Y"))
			(named `(!! opsUse p (La1i hX) (!! opsUse q (La1i hY) (mpbid (Lsyl blr_besideC (iand anlr anr)) (Lsyl (!! blm_farAt1 x y p q) (iand ,(on 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anr)
				(mpbird (Lsyl blr_pairC (iand anlr anr)) (La1i (blm_spanHas hX hY)))))))))))
		(define (far-by at) (named `(!! iald x (!! iald y (!! iald v (!! iald w (exp (Lsyl (!! blr_farSpanAt x y xSetS xSetS) (iand (Lsyl anr (Lsyl (bi1i ,at) anrr)) anrl)))))))))
		(theorem F blr_farApart ((A P S class)) "T. -> blm_far (blr_free A P S) (blr_apart A P S)" (far-by 'blr_apartAt))
		(theorem F pub blr_farOutside ((A S class)) "T. -> blm_far (blr_arena A S) (blr_outside A S)" (far-by 'blr_outsideAt))
		(theorem F blm_farSym ((S T class)) "blm_far S T -> blm_far T S"
			(let ((f '(Lsyl (!! blm_farAt1 x y v w) (iand anl (iand anrr anrl)))))
				(named `(!! iald v (!! iald w (!! iald x (!! iald y (exp (iand (iand ,(pth f 'anl 'anr) ,(pth f 'anl 'anl)) (Lmpd ,(snd f) (eord (exp (orrd anr)) (exp (orld anr)))))))))))))
		(theorem F blm_farLeft ((S T R class)) #"blm_far S T /\ blm_less R S -> blm_far R T" '(Lsyl blm_farSym (Lsyl blm_farLess (iand (Lsyl blm_farSym anl) anr))))
		(theorem F blr_apartLess ((A P Q S class)) "blm_less (blr_free A Q S) (blr_free A P S) -> blm_less (blr_apart A P S) (blr_apart A Q S)"
			(let ((has '(Lsyl (bi1i blr_apartAt) anr))) (named `(!! iald x (!! iald y (exp (Lsyl blr_apartOf (iand ,(fst has) (Lsyl blm_farLeft (iand ,(snd has) anl))))))))))

		# --What is free is in the arena: without the order, as the ends of the arena's parts are numbers where a span is far from them
		(define (in-part or) (named `(Lsyl (bi2i (!! df_clel z)) (Lsyl (!! eximi z (iand anl (Lsyl blm_andAt (,or anr)))) (bi1i (!! df_clel z))))))
		(theorem F blr_inLeft ((S T X class)) "X e. S -> X e. blm_and S T" (in-part 'orld))
		(theorem F blr_inRight ((S T X class)) "X e. T -> X e. blm_and S T" (in-part 'orrd))
		(define (far-part in) (named `(!! iald x (!! iald y (!! iald v (!! iald w (exp (Lsyl (!! blm_farAt1 x y v w) (iand anl (iand (Lsyl ,in anrl) anrr))))))))))
		(theorem F blr_farFst ((S R T class)) "blm_far (blm_and S R) T -> blm_far S T" (far-part 'blr_inLeft))
		(theorem F blr_farSnd ((S R T class)) "blm_far (blm_and S R) T -> blm_far R T" (far-part 'blr_inRight))
		(theorem F blr_farLater ((Q P E T class) (hQ "xSet Q") (hE "xSet E")) #"blm_far (blm_span Q E) T /\ (pNat P /\ ~ paLT P Q) -> blm_far (blm_span P E) T"
			(let* ((is '(Lsyl blk_spanIs anrl)) (x-is (fst is)) (y-is (snd is)) (p (on 'anl 'anr 'anl)) (off `(Lsyl (!! blr_farSpanAt v w hQ hE) (iand (Lsyl blm_farSym ,(on 'anl 'anl)) anrr))) (nats (fst off)))
				(named `(!! iald x (!! iald y (!! iald v (!! iald w (exp (mpbird
					(aneqd (aneqd (aneqd (Lsyl bNatCong ,x-is) (Lsyl bNatCong ,y-is)) (La1i biid)) (oreqd (noteqd ,(congr 'congr_paLT '(La1i mEqId) y-is)) (noteqd ,(congr 'congr_paLT x-is '(La1i mEqId)))))
					(iand (iand (iand ,p ,(pth nats 'anr 'anr)) ,(fst nats))
						(Lmpd ,(snd off) (eord
							(exp (orrd ,(over `(Lsyl ,p anl) `(Lsyl ,(pth nats 'anr 'anl) anl) `(Lsyl ,(pth nats 'anl 'anr) anl) 'anr (on 'anl 'anl 'anr 'anr))))
							(exp (orld anr))))))))))))))
		(theorem F blr_freeOutside ((A P S class)) #"pNat P /\ ~ paLT P (pAdd A blf_stack) -> blm_far (blr_free A P S) (blr_outside A S)"
			(let* ((all '(La1i (ax_mp tru blr_farOutside))) (rest `(Lsyl blr_farSnd ,all)))
				`(Lsyl blm_farAnd (iand (Lsyl blr_farFst ,all)
					(Lsyl blm_farAnd (iand (Lsyl (blr_farLater blm_addSet blm_addSet) (iand (Lsyl blr_farFst ,rest) Lid)) (Lsyl blr_farSnd (Lsyl blr_farSnd ,rest))))))))

		(theorem F blr_freeLater ((A P Q S T class) (hQ "xSet Q")) #"blm_far (blr_free A Q S) T /\ (pNat P /\ ~ paLT P Q) -> blm_far (blr_free A P S) T"
			`(Lsyl blm_farAnd (iand (Lsyl blr_farFst anl) (Lsyl blm_farAnd (iand (Lsyl (blr_farLater hQ blm_addSet) (iand (Lsyl blr_farFst (Lsyl blr_farSnd anl)) anr)) (Lsyl blr_farSnd (Lsyl blr_farSnd anl)))))))

		# --The spans of each item at P of the stack: apart from what is free behind it, so that they stay when the ones above are taken off; for `mz` apart from the stack
		(define (spans-at p s) (str "((" p #" = mz /\ " s #" e. blr_apart A (pAdd A blf_stack) S) \/ (~ " p #" = mz /\ " s " e. blr_apart A (pAdd " p " blc_size_work) S))"))
		(def F blr_aparts ((A S class) (dummy p s set)) class (str "relationClass p s (" (spans-at "p" "s") ")"))
		(define (at-place p s) (str "(pr " p " " s " e. blr_aparts A S <-> " (spans-at p s) ")"))
		(theorem F blr_apartsC ((A S class) (p s v w set)) (str #"p = v /\ s = w -> (" (spans-at "p" "s") " <-> " (spans-at "v" "w") ")") (proof (by congr)))
		(theorem F blr_apartsAtS ((A S class) (p s set)) (at-place "p" "s") `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl blr_apartsC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F blr_apartsAtC ((A S P X class) (p s set)) (str #"p = P /\ s = X -> (" (at-place "p" "s") " <-> " (at-place "P" "X") ")") (proof (by congr)))
		(theorem F blr_apartsAt ((A S P X class) (hP "xSet P") (hX "xSet X")) (at-place "P" "X")
			(named `(ax_mp tru ,(wits '((p hP) (s hX)) `(mpbid (Lsyl blr_apartsAtC (iand ,(at 2 1) ,(at 2 2))) (La1i blr_apartsAtS))))))
		(define (spans-out here there) (named `(!! iald x (!! iald y (exp (Lsyl blr_apartOf (Lsyl (bi1i blr_apartAt)
			(Lmpd (Lsyl (bi1i (blr_apartsAt hP (xSetP xSetS xSetS))) (Lsyl blt_fromOut anr)) (eord (exp ,here) (exp ,there))))))))))
		(define (spans-in side)
			(let* ((nats '(Lsyl anl (Lsyl (bi1i blr_apartAt) anr))) (x (fst nats)) (y (snd nats)))
				(named `(!! iald x (!! iald y (exp (Lsyl blm_underAt (iand (Lsyl (blt_fromIn (xSetP xSetS xSetS)) (Lsyl (bi2i (blr_apartsAt hP (xSetP xSetS xSetS))) (,side (iand anl anr))))
					(iand (iand ,nats ,nats) (iand ,(irrefl x) ,(irrefl y)))))))))))
		(define own-spans "(blr_apart A (pAdd P blc_size_work) S)")
		(define far-spans "(blr_apart A (pAdd A blf_stack) S)")
		(define held-spans "(blt_from (blr_aparts A S) P)")
		(theorem F blr_apartsOut ((A S P class) (hP "xSet P")) (str "~ P = mz -> blm_less " held-spans " " own-spans) (spans-out `(sylc absurd ,(on 'anl 'anl) ,(on 'anr 'anl)) (on 'anr 'anr)))
		(theorem F blr_apartsIn ((A S P class) (hP "xSet P")) (str "~ P = mz -> blm_less " own-spans " " held-spans) (spans-in 'orrd))
		(theorem F blr_apartsOff ((A S P class) (hP "xSet P")) (str "P = mz -> blm_less " held-spans " " far-spans) (spans-out (on 'anr 'anr) `(sylc absurd ,(on 'anr 'anl) ,(on 'anl 'anl))))
		(theorem F blr_apartsOn ((A S P class) (hP "xSet P")) (str "P = mz -> blm_less " far-spans " " held-spans) (spans-in 'orld))
		(define off `(La1i (ax_mp mEqId (blr_apartsOff ,(num 0)))))
		(define on-far `(La1i (ax_mp mEqId (blr_apartsOn ,(num 0)))))
		(define (far-free q nat low) `(Lsyl (blr_freeLater ,q) (iand (La1i (ax_mp tru blr_farApart)) (iand ,nat ,low))))
		(theorem F blr_freeMisses ((A P S class)) #"pNat P /\ ~ paLT P (pAdd A blf_stack) -> blt_misses (blr_free A P S) (blr_aparts A S) P"
			(let ((p-far (λ (steps) (far-free 'blm_addSet (apply on (append steps '(anl))) (apply on (append steps '(anr)))))))
				(named `(iand (Lsyl blm_farLess (iand ,(p-far '()) ,off)) (!! iald p (exp (casesd
					(exp (Lsyl blm_farLess (iand ,(p-far '(anl anl)) (Lsyl (blr_apartsOff xSetS) anr))))
					(exp (Lsyl blm_farLess (iand ,(far-free 'blm_addSet (on 'anl 'anl 'anl) (on 'anl 'anr 'anr)) (Lsyl (blr_apartsOut xSetS) anr)))))))))))
		# no place of the stack is `mz`
		(theorem F blr_stackLow ((A P class)) (str #"pNat A /\ P = mz -> paLT P (pAdd A " (number-text (field "stack")) ")") (proof (by lia :cert ((0 1)))))
		(theorem F blr_stackSome ((A P class)) #"pNat A /\ ~ paLT P (pAdd A blf_stack) -> ~ P = mz" '(Lmpd anr (Lsyl (con3d (exp blr_stackLow)) anl)))

		# --What the spans have in common
		(define behind '(("blocks" "args") ("places" End)))
		(define (last-part p) `(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight ,(region-under p '("places" End) '(("places" End)))))))
		(define (middle nats ps) `(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underLeft (Lsyl blm_underEnds (iand ,nats ,ps))))))
		(def F blr_behind ((A S class)) class (region-text behind))
		(theorem F pub blr_writesBehind ((A B C O S class)) (str order " -> blm_less (blt_writes A B C S) (blr_behind A S)")
			`(Lsyl blm_lessAnd (iand ,(region-less 'Lid writes behind) ,(region-less 'Lid '(("arena" B)) behind))))
		(theorem F blr_behindFree ((A B C O S P class)) (str order #" /\ (pNat P /\ ~ paLT (pAdd A blf_blocks) P) -> blm_less (blr_behind A S) (blr_free A P S)")
			(let ((args (at-field 'anl "args")))
				`(Lsyl blm_lessAnd (iand ,(middle `(iand (iand ,(at-field 'anl "blocks") ,args) (iand anrl ,args)) `(iand anrr ,(irrefl args))) ,(last-part 'anl)))))

		# --The items to come
		(def F blr_stack ((M A S Zs Dp Is P Q class)) wff
			#"(pNat P /\ (~ paLT P (pAdd A blf_stack) /\ ~ paLT (pAdd A blf_blocks) P)) /\ blt_comes M (blr_aparts A S) (blr_outside A S) (pAdd A blf_stack) Zs Dp P Q Is")
		(def F blr_coming ((M A S Zs Dp Is class) (dummy p q set)) wff
			(str #"E. p E. q (((mem_raw_loadRel M (pAdd A blf_top) u8 p /\ mem_raw_loadRel M (pAdd A blf_next) u8 q) /\ "
				#"mem_raw_loadRel M (pAdd A blf_stop) u8 Zs) /\ blr_stack M A S Zs Dp Is p q)"))
		(theorem F pub blr_stackKeep ((M N A S Zs Dp Is P Q class)) #"blr_stack M A S Zs Dp Is P Q /\ blm_same (blr_free A P S) M N -> blr_stack N A S Zs Dp Is P Q"
			(let ((p '(Lsyl anl anll)))
				`(iand anll (Lmpd anlr (Lsyl (blt_comesKeep blm_addSet) (iand (iand anr (Lsyl blr_freeOutside (iand ,p (Lsyl anl (Lsyl anr anll))))) (iand ,p (Lsyl blr_freeMisses (iand ,p (Lsyl anl (Lsyl anr anll)))))))))))
		# with an empty stack all of the arena may change
		(theorem F pub blr_stackFirst ((M N A S Zs Dp Is Q class) (hQ "xSet Q") (hI "xSet Is"))
			#"blr_stack M A S Zs Dp Is (pAdd A blf_stack) Q /\ blm_same (blr_arena A S) M N -> blr_stack N A S Zs Dp Is (pAdd A blf_stack) Q"
			`(iand anll (Lmpd anlr (Lsyl (blt_comesFirst blm_addSet hQ hI) (iand anr (La1i (ax_mp tru blr_farOutside)))))))
		(define words '(("stop" "item") ("top" "stack")))
		(theorem F pub blr_comingKeep ((M N A B C O S Zs Dp Is class)) (str order #" /\ blm_same (blr_behind A S) M N -> blr_coming M A S Zs Dp Is -> blr_coming N A S Zs Dp Is")
			(let* ((order (on 'anl 'anl)) (stack (on 'anr 'anr)) (bounds (fst stack))
					(stays (λ (name p) `(Lmpd ,p (Lsyl (!! blt_loadStays x blm_addSet) (iand anlr (iand ,(at-field order name) ,(region-far-word order name (region-far order behind words) words))))))))
				(named `(!! eximd p (!! eximd q (exp (iand
					(iand (iand ,(stays "top" (on 'anr 'anl 'anl 'anl)) ,(stays "next" (on 'anr 'anl 'anl 'anr))) ,(stays "stop" (on 'anr 'anl 'anr)))
					(Lsyl blr_stackKeep (iand ,stack (Lsyl blm_sameLess (iand (Lsyl blr_behindFree (iand ,order (iand ,(fst bounds) ,(pth bounds 'anr 'anr)))) anlr)))))))))))

		# --A push
		(theorem F pub blr_stackPush ((M A B C O S Zs Dp Is P Q F E X class) (hP "xSet P") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hI "xSet Is"))
			(str order #" /\ ((blr_stack M A S Zs Dp Is P Q /\ ~ paLT (pAdd A blf_blocks) (pAdd P blc_size_work)) /\ "
				#"(pr P F e. Dp /\ blt_held M " own-spans " " far-spans " P F E X)) -> blr_stack M A S Zs Dp (pr (blt_with F E X) Is) (pAdd P blc_size_work) Q")
			(let* ((bounds (on 'anr 'anl 'anl 'anl)) (p (fst bounds)) (low (pth bounds 'anr 'anl)) (both `(iand ,p ,(n item))) (pk `(Lsyl blr_fieldNat ,both))
					(behind (over pk p (at-field 'anl "stack") low `(Lsyl bls_afterO ,both))))
				`(iand
					(iand ,pk (iand ,behind ,(on 'anr 'anl 'anr)))
					(Lsyl (blt_comesPush hP hQ hF hE hX hI) (iand
						,(on 'anr 'anl 'anl 'anr)
						(iand (iand (iand ,p ,low) ,(on 'anr 'anr 'anl))
							(Lmpd ,(on 'anr 'anr 'anr) (Lsyl blt_held_move (iand
								(iand (La1i (ax_mp tru blm_same0)) (iand (La1i (ax_mp tru blr_farApart)) ,(far-free 'blm_addSet pk behind)))
								(iand (Lsyl (blr_apartsIn hP) (Lsyl blr_stackSome (iand (Lsyl bls_natA anl) ,low))) ,on-far))))))))))
		# and the one at the top is taken off
		(theorem F blr_stackPop ((M A B C O S Zs Dp Is P Q F E X class) (bound p set)
				(hS "xSet Zs") (hP "xSet P") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hI "xSet Is"))
			(str order #" /\ (blr_stack M A S Zs Dp (pr (blt_with F E X) Is) P Q /\ ~ P = pAdd A blf_stack) -> E. p ((P = pAdd p blc_size_work /\ blr_stack M A S Zs Dp Is p Q) /\ "
				#"(pr p F e. Dp /\ blt_held M (blr_apart A (pAdd p blc_size_work) S) " far-spans " p F E X))")
			(let* ((stack (on 'anl 'anr 'anl)) (new (on 'anr 'anr 'anr)) (bounds (fst (fst new))) (p (fst bounds))
					(some `(Lsyl blr_stackSome (iand (Lsyl bls_natA ,(on 'anl 'anl)) ,(snd bounds)))) (less `(Lsyl (blr_apartsOut xSetS) ,some))
					(both `(iand ,p ,(n item))) (pk `(Lsyl blr_fieldNat ,both)) (behind (over pk p (at-field (on 'anl 'anl) "stack") (snd bounds) `(Lsyl bls_afterO ,both))))
				`(Lmpd (Lsyl (!! blt_comesOff p blm_addSet hS hP hQ hF hE hX hI) (iand ,(on 'anr 'anl 'anr) ,(on 'anr 'anr))) (!! eximd p (exp (iand
					(iand ,(on 'anr 'anl) (iand
						(iand ,p (iand ,(snd bounds) (Lsyl blt_belowLess (iand (iand ,(at-field (on 'anl 'anl) "blocks") ,p)
							(mpbid (noteqd ,(congr 'congr_paLT '(La1i mEqId) (on 'anr 'anl))) ,(pth stack 'anl 'anr 'anr))))))
						(iand ,(on 'anr 'anr 'anl) (La1i (iani xSetS (iani hQ hI))))))
					(iand ,(snd (fst new)) (Lmpd ,(snd new) (Lsyl blt_held_move (iand (iand (La1i (ax_mp tru blm_same0))
						(iand (Lsyl blm_farLess (iand (La1i (ax_mp tru blr_farApart)) ,less)) (Lsyl blm_farLess (iand ,(far-free 'blm_addSet pk behind) ,off))))
						(iand ,less ,off)))))))))))

		# --Where a push writes
		(def F blr_pushed ((A P K class)) class "blm_and (blm_span (pAdd A blf_top) (pAdd A blf_stack)) (blm_span (pAdd P mz) (pAdd P K))")
		(def F blr_pushes ((A class)) class "blm_span (pAdd A blf_top) (pAdd A blf_blocks)")
		(def F blr_fitsIn ((A P K class)) wff #"(pNat P /\ ~ paLT P (pAdd A blf_stack)) /\ (pNat K /\ ~ paLT (pAdd A blf_blocks) (pAdd P K))")
		(define fits (str order #" /\ blr_fitsIn A P K"))
		(define p (on 'anr 'anl 'anl))
		(define low (on 'anr 'anl 'anr))
		(define pk `(Lsyl blr_fieldNat (iand ,p ,(on 'anr 'anr 'anl))))
		(define high (on 'anr 'anr 'anr))
		(define p0 `(Lsyl blr_fieldNat (iand ,p ,(n 0))))
		(define (from-zero by) `(mpbid (noteqd ,(congr 'congr_paLT `(Lsyl blm_zero ,p) same)) ,by))
		(theorem F pub blr_pushedLess ((A B C O S P K class)) (str fits " -> blm_less (blr_pushed A P K) (blr_pushes A)")
			`(Lsyl blm_lessAnd (iand (Lsyl blm_lessSpan ,(region-under 'anl '("top" "stack") '(("top" "blocks"))))
				(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (iand ,p0 ,pk) (iand ,(at-field 'anl "top") ,(at-field 'anl "blocks")))
					(iand ,(over p0 (at-field 'anl "stack") (at-field 'anl "top") (up-to 'anl "top" "stack") (from-zero low)) ,high)))))))
		(define (below name) (over (at-field 'anl name) (at-field 'anl "blocks") pk high (up-to 'anl "blocks" name)))
		(theorem F pub blr_pushedFree ((A B C O S P K class)) (str fits " -> blm_less (blr_pushed A P K) (blr_free A P S)")
			`(Lsyl blm_lessAnd (iand (Lsyl blm_lessSpan (Lsyl blm_underLeft ,(region-under 'anl '("top" "stack") '(("stop" "stack")))))
				,(middle `(iand (iand ,p0 ,pk) (iand ,p ,(at-field 'anl "args"))) `(iand ,(from-zero (irrefl p)) ,(below "args"))))))
		(theorem F pub blr_pushesHeld ((A B C O S class)) (str order " -> blm_far (blr_pushes A) (blr_held A S)") (region-far 'Lid '(("top" "blocks")) held))
		(define low-nat (n (expt 2 47)))
		(theorem F pub blr_pushedLow ((A B C O S P K class)) (str fits " -> ~ paLT u800000000000 (pAdd P K)")
			(over low-nat (at-field 'anl "blocks") pk high (over low-nat '(Lsyl bls_natEnd anl) (at-field 'anl "blocks")
				`(Lsyl bls_upEnd (iand anl (La1i (iani ,(bkM-nat (field "blocks")) ,(le (field "blocks") (offset "blc_size_arena")))))) '(Lsyl bls_upLow anl))))

		# --The words of a pushed item
		(define fields '("n" "e" "a" "b" "c" "d" "v"))
		(define names '("I" "N" "E" "Ax" "Bx" "Cx" "Dx" "V"))
		(define puts
			(let loop ((at (cons "P" (map (λ (f) (str "(pAdd P blf_work_" f ")")) fields))) (vs names))
				(let ((t (str "mem_raw_loadRel M " (car at) " u8 " (car vs)))) (if (null? (cdr vs)) t (str t #" /\ (" (loop (cdr at) (cdr vs)) ")")))))
		(def F blr_puts ((M P I N E Ax Bx Cx Dx V class)) wff puts)
		(define fits (str order #" /\ blr_fitsIn A P blc_size_work"))
		# such an item is apart from what is free behind it
		(theorem F blr_putsApart ((A B C O S P class) (hP "xSet P")) (str fits " -> blm_less (blm_span P (pAdd P blc_size_work)) (blr_apart A (pAdd P blc_size_work) S)")
			(let ((own `(iand ,p ,pk)) (end '(Lsyl bls_natEnd anl)))
				`(Lsyl blm_lessSpan (Lsyl (blr_apartHas hP blm_addSet) (iand ,own
					(Lsyl blm_farAnd (iand (Lsyl blm_farSpan (iand (iand (iand ,(at-field 'anl "stop") ,(at-field 'anl "stack")) ,own) (orld ,low)))
						(Lsyl blm_farAnd (iand (Lsyl blm_farSpan (iand (iand (iand ,pk ,(at-field 'anl "args")) ,own) (orrd ,(irrefl pk))))
							(Lsyl blm_farSpan (iand (iand (iand ,(at-field 'anl "places") ,end) ,own) (orrd ,(below "places")))))))))))))
		(define (offset-of f) (offset (str "blf_work_" f)))
		(define (end-name k) (string->symbol (str "blr_putEnd" (number->string k))))
		(define F (fold (λ (F f) (let ((k (offset-of f))) (add-theorem F (end-name k) '((P class)) (str "pNat P -> ~ paLT (pAdd P " (number-text item) ") (pAdd (pAdd P " (number-text k) ") u8)") '(:steps (by lia)))))
			F (cons "op" fields)))
		(define given (str "(" fits #") /\ blr_puts M P I N E Ax Bx Cx Dx V"))
		# the word F of it as `blt_at`, by LOAD
		(define (put-at f load)
			(let* ((k (offset-of f)) (up (λ (p) `(Lsyl ,p anl))) (p (up p)) (at `(iand ,p ,(n k))) (pk `(Lsyl blr_fieldNat ,at))
					(pk8 `(Lsyl blr_fieldNat (iand ,pk ,(n 8)))) (end `(Lsyl blr_fieldNat (iand ,p ,(n item)))) (in-item `(Lsyl ,(end-name k) ,p)))
				`(iand ,(if (= k 0) `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl blm_zero ,p) same same) ,load) load)
					(iand
						(iand ,pk (Lsyl blm_underLess (iand
							(Lsyl blm_underEnds (iand (iand (iand ,pk ,pk8) (iand ,p ,end)) (iand (Lsyl bls_afterO ,at) ,in-item)))
							(Lsyl (blr_putsApart hP) anl))))
						,(over low-nat end pk8 in-item '(Lsyl blr_pushedLow anl))))))
		(define (load i) (let loop ((i i) (p 'anr) (left 8)) (if (= i 0) (if (= left 1) p (fst p)) (loop (- i 1) (snd p) (- left 1)))))
		(define (put i) (put-at (list-ref (cons "op" fields) i) (load i)))
		(define head "blt_head M (blr_apart A (pAdd P blc_size_work) S) P ")
		(define (heads i n a b c d v)
			(str "Y = blt_put " i " " n " " a " " b " " c " " d " " v " -> (" fits #") /\ blr_puts M P " i " " n " E " a " " b " " c " " d " " v " -> " head "Y E"))
		(theorem F blr_putsHead1 ((M A B C O S P E Y class) (bound j m g h s t w set) (hP "xSet P")) (heads "j" "m" "g" "h" "s" "t" "w")
			(let ((put (λ (i) `(Lsyl ,(put i) anr))))
				`(exp (iand ,(put 2) ,(ex '(j m g h s t w) `(iand anl (iand (iand (iand ,(put 0) ,(put 1)) (iand ,(put 3) ,(put 4))) (iand (iand ,(put 5) ,(put 6)) ,(put 7)))))))))
		(define F (congr-lemmas F '((blt_put 7 #f) (blr_puts 10 #t) (blt_head 5 #t))))
		(theorem F blr_putsHeadC ((M A B C O S P I N E Y Ax Bx Cx Dx V class) (j m g h s t w set))
			(str #"((j = I /\ m = N) /\ (g = Ax /\ h = Bx)) /\ ((s = Cx /\ t = Dx) /\ w = V) -> ((" (heads "j" "m" "g" "h" "s" "t" "w") ") <-> (" (heads "I" "N" "Ax" "Bx" "Cx" "Dx" "V") "))") (proof (by congr)))
		(theorem F pub blr_putsHead ((M A B C O S P I N E Ax Bx Cx Dx V class) (hP "xSet P")
				(hI "xSet I") (hN "xSet N") (hX "xSet Ax") (hY "xSet Bx") (hZ "xSet Cx") (hW "xSet Dx") (hV "xSet V"))
			(str given " -> " head "(blt_put I N Ax Bx Cx Dx V) E")
			(named `(ax_mp mEqId (ax_mp tru ,(wits '((j hI) (m hN) (g hX) (h hY) (s hZ) (t hW) (w hV))
				`(mpbid (Lsyl blr_putsHeadC (iand (iand (iand ,(at 7 1) ,(at 7 2)) (iand ,(at 7 3) ,(at 7 4))) (iand (iand ,(at 7 5) ,(at 7 6)) ,(at 7 7)))) (La1i (!! blr_putsHead1 j m g h s t w hP))))))))
		(theorem F pub blr_putsWork ((M A B C O S P I N Ax Bx Cx Dx V class) (hP "xSet P")
				(hI "xSet I") (hN "xSet N") (hX "xSet Ax") (hY "xSet Bx") (hZ "xSet Cx") (hW "xSet Dx") (hV "xSet V"))
			(str "(" fits #") /\ (blr_puts M P I N mz Ax Bx Cx Dx V /\ ~ blt_lists (blt_put I N Ax Bx Cx Dx V)) -> blt_held M " own-spans " " far-spans " P (blt_put I N Ax Bx Cx Dx V) mz mz")
			(named `(iand (Lsyl (blr_putsHead hP hI hN hX hY hZ hW hV) (iand anl anrl)) (orld (iand (iand ,same ,same) anrr)))))
))
