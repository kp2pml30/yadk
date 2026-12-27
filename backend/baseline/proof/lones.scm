# Within a body the names are always those that are said: `Lo` without the pairs where a block comes next, unless `Ev` takes any names there
(define-library (backend baseline proof lones)
	(import (owl toplevel)
		(core file)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof branches) at-terms)
		(prefix (only (backend baseline proof lowruns) F) backend/baseline/proof/lowruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lones"))
		(import-unit F backend/baseline/proof/lowruns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		# --A block or the start comes next
		(def F bli_heads ((F class) (dummy l t set)) wff #"E. l blt_starts F l \/ E. t F = pr blc_op_start t")
		(define (ahead-text k) (λ (u f e x r) (str "(" k " = pr " u " (pr (blt_with " f " " e " " x ") " r #") /\ bli_heads " f ")")))
		(def F bli_ahead ((K class) (dummy u f e x r set)) wff (str "E. u E. f E. e E. x E. r " ((ahead-text "K") "u" "f" "e" "x" "r")))
		(theorem F bli_aheadOut ((K class) (bound u f e x r set)) (str "bli_ahead K -> E. u E. f E. e E. x E. r " ((ahead-text "K") "u" "f" "e" "x" "r")) 'Lid)
		(theorem F bli_headsC ((F G class)) "F = G -> (bli_heads F <-> bli_heads G)" (proof (by congr)))
		(define opens-has (λ (j s x) (str "(F = pr (pr " j " " s ") " x #" /\ (" j " = blc_op_block \\/ (" j " = blc_any_block \\/ (" j #" = blc_op_start \/ (~ paLT " j #" blc_op_program /\ ~ paLT blc_op_rest " j ")))))")))
		(theorem F bli_opensSet ((F class) (bound j s x set)) (str (opens-has "j" "s" "x") " -> blt_opens F") (named (ex '(j s x) 'Lid)))
		(theorem F bli_opensHasC ((F J T X class) (j s x set)) (str #"(j = J /\ s = T) /\ x = X -> (" (opens-has "j" "s" "x") " <-> " (opens-has "J" "T" "X") ")") (proof (by congr)))
		(theorem F bli_opensPut ((F J T X class) (bound j s x set) (hJ "xSet J") (hT "xSet T") (hX "xSet X")) (str (opens-has "J" "T" "X") " -> blt_opens F")
			(wits '((j hJ) (s hT) (x hX)) `(Lsyl (!! bli_opensSet j s x) (mpbird (Lsyl bli_opensHasC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) ,(up 3)))))
		(theorem F bli_headsOpen ((f e x set) (bound l t n a c d v s j q y set)) "bli_heads f -> blt_opens (blt_with f e x)"
			(named `(eori
				(!! eex l (Lmpd (!! bli_startAs n a c d v s ,S) (!! opsElim s (exp (Lsyl (!! bli_opensPut j q y ,(num 0) ,S (xSetP ,S ,S)) (iand ,(congr 'congr_pr 'anr same) (orld ,same)))))))
				(!! eex t (Lsyl (!! bli_opensPut j q y ,(num (offset "blc_op-start")) ,S (xSetP ,S ,S)) (iand ,(congr 'congr_pr 'Lid same) (orrd (orrd (orld ,same)))))))))
		(theorem F bli_opensLike ((F G class)) "F = G -> (blt_opens F <-> blt_opens G)" (proof (by congr)))
		(theorem F bli_aheadOpens ((U F E X R class) (bound u f e x r l t n a c d v s j q y set) (hU "xSet U") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R"))
			"bli_ahead (pr U (pr (blt_with F E X) R)) -> blt_opens (blt_with F E X)"
			(let ((list-is `(xInjD hU (xSetP (xSetP hF (xSetP hE hX)) hR) ,S (xSetP (xSetP ,S (xSetP ,S ,S)) ,S) ,(on 'anr 'anl))))
				(named `(Lmpd (!! bli_aheadOut u f e x r) ,(elim '(u f e x r) `(exp (mpbird (Lsyl bli_opensLike ,(fst `(xInjD (xSetP hF (xSetP hE hX)) hR (xSetP ,S (xSetP ,S ,S)) ,S ,(snd list-is))))
					(Lsyl (!! bli_headsOpen l t n a c d v s j q y) ,(on 'anr 'anr)))))))))

		# --`Lo` for a body
		(def F blr_lonely ((Ev C Lo class) (dummy m y set)) class #"relationClass m y (pr m y e. Lo /\ (bli_ahead y -> blr_alone Ev C))")
		(define (has m y) (str "(pr " m " " y #" e. Lo /\ (bli_ahead " y " -> blr_alone Ev C))"))
		(define (has-is m y) (str "(pr " m " " y " e. blr_lonely Ev C Lo <-> " (has m y) ")"))
		(theorem F blr_lonelyC ((Ev C Lo class) (m y v w set)) (str #"m = v /\ y = w -> (" (has "m" "y") " <-> " (has "v" "w") ")") (proof (by congr)))
		(theorem F blr_lonelyAt ((Ev C Lo class) (m y set)) (has-is "m" "y")
			(named `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl blr_lonelyC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F blr_lonelyD ((Ev C Lo M Y class) (m y set)) (str #"m = M /\ y = Y -> (" (has-is "m" "y") " <-> " (has-is "M" "Y") ")") (proof (by congr)))
		(theorem F blr_lonelyIs ((Ev C Lo M Y class) (bound m y set) (hM "xSet M") (hY "xSet Y")) (has-is "M" "Y")
			`(ax_mp tru ,(wits '((m hM) (y hY)) `(mpbid (Lsyl blr_lonelyD (iand ,(at 2 1) ,(at 2 2))) (La1i blr_lonelyAt)))))
		(define (out p) `(Lsyl (bi1i blr_lonelyAt) ,p))
		(define (into p) `(Lsyl (bi2i blr_lonelyAt) ,p))

		# --Behind an item it has all that `Lo` has
		(define lone-text (λ (m u i f e x r) (str "(pr " m " (pr " u " (pr " i " (pr (blt_with " f " " e " " x ") " r #"))) e. Lo /\ (E. l blt_starts " f #" l \/ E. t " f " = pr blc_op_start t)) -> blr_alone Ev C")))
		(define F (at-terms F "blr_loneTo" '(C Ev Lo) '() "blr_lone C Ev Lo" '(m u i f e x r) '(l t) lone-text))
		(theorem F bli_loneAhead ((C Ev Lo M U I V R class) (bound u f e x r set) (hM "xSet M") (hU "xSet U") (hI "xSet I") (hV "xSet V") (hR "xSet R"))
			#"(blr_lone C Ev Lo /\ pr M (pr U (pr I R)) e. Lo) /\ bli_ahead (pr V R) -> blr_alone Ev C"
			(let ((is `(xInjD hV hR ,S (xSetP (xSetP ,S (xSetP ,S ,S)) ,S) ,(on 'anr 'anl))))
				(named `(Lmpd (Lsyl (!! bli_aheadOut u f e x r) anr) ,(elim '(u f e x r) `(exp
					(Lmpd (iand (mpbid ,(congr 'congr_wcel (congr 'congr_pr same (congr 'congr_pr same (congr 'congr_pr same (snd is)))) same) ,(on 'anl 'anl 'anr)) ,(on 'anr 'anr))
						(Lsyl (blr_loneTo hM hU hI ,S ,S ,S ,S) ,(on 'anl 'anl 'anl)))))))))
		(theorem F bli_lonelyBehind ((C Ev Lo M N U I V R class) (bound u f e x r m y set) (hM "xSet M") (hN "xSet N") (hU "xSet U") (hI "xSet I") (hV "xSet V") (hR "xSet R"))
			#"(blr_lone C Ev Lo /\ pr M (pr U (pr I R)) e. Lo) /\ pr N (pr V R) e. Lo -> pr N (pr V R) e. blr_lonely Ev C Lo"
			`(Lsyl (bi2i (!! blr_lonelyIs m y hN (xSetP hV hR))) (iand anr (exp (Lsyl (!! bli_loneAhead u f e x r hM hU hI hV hR) (iand ,(on 'anl 'anl) anr))))))
		(theorem F bli_lonelyShut ((C Ev Lo M U F E X R class) (bound u f e x r l t n a c d v s j q y m z set) (hM "xSet M") (hU "xSet U") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R"))
			#"pr M (pr U (pr (blt_with F E X) R)) e. Lo /\ ~ blt_opens (blt_with F E X) -> pr M (pr U (pr (blt_with F E X) R)) e. blr_lonely Ev C Lo"
			`(Lsyl (bi2i (!! blr_lonelyIs m z hM (xSetP hU (xSetP (xSetP hF (xSetP hE hX)) hR)))) (iand anl (exp
				(sylc absurd ,(on 'anl 'anr) (Lsyl (!! bli_aheadOpens u f e x r l t n a c d v s j q y hU hF hE hX hR) anr))))))
		(theorem F bli_lonelyLess ((Ev C Lo M Y class) (bound m y set) (hM "xSet M") (hY "xSet Y")) "pr M Y e. blr_lonely Ev C Lo -> pr M Y e. Lo" `(Lsyl anl (bi1i (!! blr_lonelyIs m y hM hY))))
		(theorem F blr_aloneTo ((Ev C class) (bound n y h set)) #"blr_alone Ev C -> A. n A. y A. h ((pr n y e. Ev /\ blr_fitting C h) -> pr n h e. Ev)" 'Lid)
		(define F (at-terms F "blr_aloneAt" '(Ev C) '() "blr_alone Ev C" '(n y h) '() (λ (n y h) (str "(pr " n " " y #" e. Ev /\ blr_fitting C " h ") -> pr " n " " h " e. Ev"))))
		# there the names may be any others
		(theorem F bli_lonelyNames ((Ev C Lo M K Y H class) (bound m y set) (hM "xSet M") (hK "xSet K") (hY "xSet Y") (hH "xSet H"))
			#"(pr M K e. blr_lonely Ev C Lo /\ bli_ahead K) /\ (pr M Y e. Ev /\ blr_fitting C H) -> pr M H e. Ev"
			`(Lmpd anr (Lsyl (blr_aloneAt hM hY hH) (Lmpd ,(on 'anl 'anr) (Lsyl (Lsyl anr (bi1i (!! blr_lonelyIs m y hM hK))) ,(on 'anl 'anl))))))

		# --What the induction asks of `Lo` holds for it too
		(define fixed "(blr_lonely Ev C Lo)")
		(theorem F blr_lonelyQuiet ((A B K S Nb Ev Eh C Lo class) (bound m n y a b c set)) (str "blr_quiet A B K S Nb Ev Eh Lo -> blr_quiet A B K S Nb Ev Eh " fixed)
			(let ((there '(Lmpd anr (Lsyl (!! blr_quietAt a b c xSetS xSetS xSetS) anl))))
				`(!! iald m (!! iald n (!! iald y (exp (iand ,(fst there)
					(exp ,(into `(iand (Lmpd ,(fst (out 'anr)) (Lsyl ,(snd there) anl)) ,(snd (out 'anr))))))))))))
		(define (old-of p) `(Lsyl (!! bli_lonelyLess m1 y1 ,S (xSetP ,S (xSetP (xSetP ,S (xSetP ,S ,S)) ,S))) ,p))
		(theorem F blr_lonelySays ((A Nb Ev C Lo class) (bound m u f e x r m1 y1 set)) (str "blr_says A Nb Lo -> blr_says A Nb " fixed)
			(named (all-in '(m u f e x r) `(exp (Lmpd ,(old-of 'anr) (Lsyl (blr_saysAt ,S ,S ,S ,S ,S ,S) anl))))))
		(theorem F blr_lonelyLows ((Ev C Lo class) (bound m u f e x r u1 f1 e1 x1 r1 m1 y1 set)) (str #"blr_lowsGo Lo /\ blr_lone C Ev Lo -> blr_lowsGo " fixed)
			(let ((old (old-of (on 'anr 'anl))))
				(named (all-in '(m u f e x r) `(exp (Lsyl (!! bli_lonelyBehind u1 f1 e1 x1 r1 m1 y1 ,S ,S ,S (xSetP ,S (xSetP ,S ,S)) ,S ,S)
					(iand (iand ,(on 'anl 'anr) ,old) (Lmpd (iand ,old ,(on 'anr 'anr)) (Lsyl (blr_lowsGoAt ,S ,S ,S ,S ,S ,S) ,(on 'anl 'anl))))))))))
		(theorem F blr_lonelyUndoes ((A B K S Nb Ev Eh C Lo Cr class) (bound m n o x y set)) (str "blr_undoes A B K S Nb Ev Eh Lo Cr -> blr_undoes A B K S Nb Ev Eh " fixed " Cr")
			(let ((there `(Lmpd anr (Lsyl (blr_undoesAt ,S ,S ,S ,S ,S) anl))))
				(named (all-in '(m n o x y) `(exp (iand ,(fst there)
					(exp (exp ,(into `(iand (Lmpd ,(fst (out 'anr)) (Lmpd (iand ,(on 'anl 'anr 'anl) (iand ,(fst (out (on 'anl 'anr 'anr 'anl))) ,(on 'anl 'anr 'anr 'anr))) (Lsyl ,(snd there) ,(on 'anl 'anl)))) ,(snd (out 'anr))))))))))))
))
