# What the induction over the source asks of the rows, of what is between 2 items and of the pairs of the higher ranks
(define-library (backend baseline proof given)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof simtac) congr)
		(backend object proof tac)
		(only (frontend lisp push over) over-classes)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof branches) at-terms)
		(only (backend baseline proof bodyruns) sp)
		(prefix (only (backend baseline proof liftopens) F) backend/baseline/proof/liftopens:)
		(prefix (only (backend baseline proof liftheld) F) backend/baseline/proof/liftheld:)
		(prefix (only (backend baseline proof liftlonely) F) backend/baseline/proof/liftlonely:)
		(prefix (only (backend baseline proof lonegaps) F) backend/baseline/proof/lonegaps:)
		(prefix (only (backend baseline proof passed) F) backend/baseline/proof/passed:))
	(export F given-params given-of steps-of names pair lonely not-zero)
	(begin
		(define F (unit "backend/baseline/proof/given"))
		(import-unit F backend/baseline/proof/liftopens:F)
		(import-unit F backend/baseline/proof/liftheld:F)
		(import-unit F backend/baseline/proof/liftlonely:F)
		(import-unit F backend/baseline/proof/lonegaps:F)
		(import-unit F backend/baseline/proof/passed:F)
		(define str string-append)
		(define (names xs) (apply sp (map symbol->string xs)))
		(define (forall vars text) (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) (str "(" (apply text (map symbol->string vars)) ")") vars))
		(define b-set '((b set)))
		(define J "J Vf A B C O S Ls Ad Nb")
		(define E "E. q E. p ")
		(define item "(blt_with f e x)")

		# the jump behind a test of a name: it's taken where that isn't 0
		(define not-zero "(sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")

		(define (add-public-def F name binders text) (put F 'decls (cons (list 'def name 'pub (def-text name binders 'wff text) #false) (get F 'decls '()))))
		# --Each clause as `(NAME PARAMS VARS INNER TEXT)`: the unit gets it as a def, and as NAMEAt with any classes that are sets for VARS
		(define (with f e x) (sp "(blt_with" f e (str x ")")))
		(define (costs f e x then) (str "A. t (pr " (with f e x) " t e. Ct -> " then ")"))
		(define (entering f e) (sp "(blt_entering Kp Kq" f (str e ")")))
		(define (pays f e more) (str "(pAdd " (entering f e) " " more ")"))
		(define arm-steps (λ (k) (str "(pAdd Ke (pAdd " k " Ku))")))
		(define jump "(bl_fuse n o (sx_bBranch n u v))")
		(define (regular s) (str #") /\ abl_regsOk " s ")"))
		(define clauses
			(list
				(list "bli_allLets" '(J Vf A B C O S Ls Ad Nb Kw Ku Kp Kq Co Cc Ct P L R) '(f e x d n o w s a c) '(t)
					(λ (f e x d n o w s a c) (str "(((" (sp "blt_let" d f n o w) #" /\ blt_text Vf Ls (bl_op " s " " o ") " a " " c (regular s) #" /\ blr_single " d ") -> ("(costs f e x (sp "bli_rows" J "Kw Ku" (entering f e) "Co Cc P L R" s d a f e x "(bl_after" s n (str o ")") "(yb_set" d (str "(natv " n ")") (str w ")") c "t b"))
						#" \/ ((" w #" = u1 /\ blr_compares " n " " o #") /\ " (costs f e x (sp "bli_waits" J "Kw Ku" (entering f e) "Co Cc P L R" s d a f e x n o c "t b")) "))")))
				(list "bli_allTests" '(J Vf A B C O S Ls Ad Nb Kp Kq Co Cc Ct P L R) '(f e x d n o w s a u v) '(t)
					(λ (f e x d n o w s a u v) (str "((" (sp "blt_let" d f n o w) #" /\ ~ bl_fuse " n " " o " (sx_bBranch " n " " u " " v ") = sx_Z" (regular s) " -> (blr_compares " n " " o #" /\ "
						(costs f e x (sp "bli_notes" J (entering f e) "Co Cc P L R" s d a f e x n o "t b")) ")")))
				(list "bli_allDos" '(J Vf A B C O S Ls Ad Nb Kw Ku Kp Kq Co Cc Ct P L R) '(f e x o s d a c) '(t)
					(λ (f e x o s d a c) (str "((blt_do " f " " o #" /\ blt_text Vf Ls (bl_op " s " " o ") " a " " c (regular s) " -> "(costs f e x (sp "bli_rows" J "Kw Ku" (entering f e) "Co Cc P L R" s d a f e x s d c "t b")))))
				(list "bli_allEnds" '(J Vf A B C O S Ls Ad Nb Ku Kp Kq Co Cc Ct P L R) '(f e x o s d a c p) '(t)
					(λ (f e x o s d a c p) (str "((" (sp "blt_end" f e x o) #" /\ ((sx_isNat " p #" /\ natv " p " = pAdd Ad " c #") /\ blt_text Vf Ls (bl_end " s " " o " Ls " p ") " a " " c ")" (regular s) " -> (paLT " c #" u100000000 /\ "
						(costs f e x (sp "bli_lasts" J "Ku" (entering f e) "Co Cc P L R" s d a f e x c "t b")) ")")))
				(list "bli_allForks" '(J Vf A B C O S Ls Ad Nb Ku Ka Ke Kp Kq Co Cc Cb Ct P L R) '(f e x n s d a c m) '(t)
					(λ (f e x n s d a c m)
						(let ((test (sp "(bl_test" s "(sx_bWord" (str n "))"))))
							(str "(((blt_branch " f " " n #" /\ " (sp "blt_fork Vf Ls" test not-zero a c m) #") /\ paLT " m " u100000000" (regular s) " -> "
								(costs f e x (sp "bli_branches" J "Ka Ku" (pays f e (arm-steps "Ka")) "Co Cc Cb P L R" s d a f e x "mz" test not-zero s d s d c m "mz mz t b"))))))
				(list "bli_allJoins" '(J Vf A B C O S Ls Ad Nb Ku Kf Ke Kp Kq Co Cc Cb Ct P L R) '(f n o s d a c m u v) '(t)
					(λ (f n o s d a c m u v)
						(let* ((test (sp "(bl_test" s (str o ")"))) (jump (sp "(bl_fuse" n o "(sx_bBranch" n u (str v "))"))) (note (sp "(pr" n (str o ")"))) (wide (sp "(yb_set" d "(natv" (str n ")") "u1)")) (put (λ (k) (sp "(bl_set" s n (str "(sx_pConst " k "))")))))
							(str "((((blt_branch " f " " n #" /\ blr_compares " n " " o #") /\ " (sp "blt_fork Vf Ls" test jump a c m) #") /\ paLT " m " u100000000" (regular s) " -> "
								(costs f "mz" "mz" (sp "bli_branches" J "Kf Ku" (pays f "mz" (arm-steps "Kf")) "Co Cc Cb P L R" s d a f "mz mz" note test jump (put "(sx_B1 sx_Z)") wide (put "sx_Z") wide c m "(pAdd u1 (natv" (str n "))") "bli_saved t b"))))))
				(list "bli_allHeads" '(J Vf A B C O S Ls Ad Nb Ku Ke Kp Kq Co Cc Cw Ct P L R) '(f e x o a k l u) '(t)
					(λ (f e x o a k l u) (str "(((blt_starts " f " " o #" /\ blt_address Ls " o " (pAdd Ad " a #")) /\ pNat " a #") /\ "(sp "blt_params" k e x l) ") -> "
						(costs f e x (sp "bli_headed" J "Ku" (pays f e "Ke") "Co Cc Cw P L R" a f e x o k u l "t b")))))
				(list "bli_allLifts" '(J Vf A B C O S Ls Ad Nb Ku Kp Kq Zs Dp Ev E Lo Co Cc Cb Ct Rr P L R) '(h i e x r k c) '(q p)
					(λ (h i e x r k c) (str "(pr (pr " h " (pr " (with i e x) " " r ")) (pr " k " " c #") e. Rr /\ ~ blt_opens " (with i e x) ") -> "
						E (sp "bli_lifts" J "Ku" (entering i e) "Zs Dp Ev E Lo Co Cc Cb Ct" i e x r h c k "q p P L R b"))))
				(list "bli_allOpenings" '(J Vf A B C O S Ls Ad Nb Ku Kp Kq Zs Dp Ev E Lo Co Cc Cb Ct Rr Tp Wt P L R N Cn) '(h i e x r k c) '(q p)
					(λ (h i e x r k c) (str "(((pr (pr " h " (pr " (with i e x) " " r ")) (pr " k " " c #") e. Rr /\ blt_opens " (with i e x) #") /\ blr_fitting Cn " h #") /\ (pr " (with i e x) " " r #" e. Tp /\ blt_awaits Wt (pr " (with i e x) " " r ") N)) -> "
						E (sp "bli_opening" J "Ku" (entering i e) "Zs Dp Ev E Lo Co Cc Cb Ct" i e x r h c k "q p P L R b"))))))
		# without them a clause of the branches has more variables than mm0-c takes
		(define F (congr-lemmas F '((blr_all 24 #t) (blt_fork 7 #t) (blr_forked 23 #f) (blr_stays 5 #t) (bli_most 3 #t) (abl_regsOk 1 #t))))
		(define F
			(fold (λ (F clause)
				(lets ((name (list-ref clause 0)) (params (list-ref clause 1)) (vars (list-ref clause 2)) (inner (list-ref clause 3)) (text (list-ref clause 4)))
					(at-terms (add-public-def F (string->symbol name) `((,@params class) (b set) (dummy ,@vars ,@inner set)) (forall vars text))
						(str name "At") params b-set (str name " " (names params) " b") vars inner text)))
				F clauses))

		# --All of them, and what is asked besides
		(define (clause-of name) (let ((c (car (filter (λ (c) (string=? (car c) name)) clauses)))) (str name " " (names (cadr c)) " b")))
		(define (both a b) (str "(" a #" /\ " b ")"))
		(define table-text
			(str (both (both (clause-of "bli_allLets") (clause-of "bli_allTests")) (both (clause-of "bli_allDos") (clause-of "bli_allEnds"))) #" /\ "
				(both (both (clause-of "bli_allForks") (clause-of "bli_allJoins")) (clause-of "bli_allHeads"))))
		(define table-params '(J Vf A B C O S Ls Ad Nb Kw Ku Ka Kf Ke Kp Kq Co Cc Cb Ct Cw P L R))
		(def F bli_table ((J Vf A B C O S Ls Ad Nb Kw Ku Ka Kf Ke Kp Kq Co Cc Cb Ct Cw P L R class) (b set)) wff table-text)
		(define lonely "(blr_lonely Ev Cn Lo)")
		(define steps-params '(J Vf A B C O S Ls Ad Nb Kw Ku Ke Kp Kq Zs Dp Ev Eg E Lo Cn Co Cc Cb Ct Rr En Tp Wt P L R N))
		(define (steps-of e n) (sp "bli_steps" J "Kw Ku Ke Kp Kq Zs Dp Ev Eg" e "Lo Cn Co Cc Cb Ct Rr En Tp Wt P L R" n "b"))
		(define steps-text
			(str (both (both #"(blr_links E /\ blr_quiet A B C S Nb Ev E Lo)" #"(blr_namesGo A B C S Nb Ev E En /\ blr_finer Eg E)")
					(both (both (sp "bli_turns" J "Kw Kp Kq Zs Dp Ev E" lonely "Co Cc Cb P L R b") (sp "bli_passes" J "Kp Kq Zs Dp Ev E" lonely "Co Cc Cb P L R b"))
						(both (sp "bli_closes" J "Zs Dp Ev E" lonely "Co Cc Cb Ke P L R b") (sp "bli_begins" J "Zs Dp Ev E Lo Co Cc Cb Kp Kq P L R b")))) #" /\ "
				(both (clause-of "bli_allLifts") (clause-of "bli_allOpenings"))))
		(def F bli_steps ((J Vf A B C O S Ls Ad Nb Kw Ku Ke Kp Kq Zs Dp Ev Eg E Lo Cn Co Cc Cb Ct Rr En Tp Wt P L R N class) (b set)) wff steps-text)
		(define pair"pr (pr h (pr f r)) (pr k c) e. Rr")
		(def F bli_pairs ((A S Dp Rr class) (dummy h f r k c i e x m l set)) wff
			(str "A. h A. f A. r A. k A. c (" pair #" -> E. i E. e E. x (f = blt_with i e x /\ (~ blt_isLow i /\ A. m (blr_allowed m A S Dp i e x -> blr_roomy m A))))"))
		(def F bli_fits ((Cn Rr En class) (dummy h f r k c set)) wff
			(str "A. h A. f A. r A. k A. c ((" pair #" /\ blr_fitting Cn h) -> blr_fitting Cn k) /\ A. h A. f A. k ((pr (pr h f) k e. En /\ blr_fitting Cn h) -> blr_fitting Cn k)"))
		(def F bli_ways ((Rr Wt Tp Cr class) (dummy u v r f s n set)) wff
			#"A. u A. v A. r A. f A. s A. n (((blt_passed Rr Wt Tp n r (pr f s) /\ blt_awaits Wt (pr f s) n) /\ ((r e. Tp /\ ~ n = mz) /\ ~ blt_opens f)) -> pr (pr u r) (pr v (pr f s)) e. Cr)")
		(define ground-text
			(str#"((((pNat B /\ pNat Kw) /\ (pNat Ku /\ (pNat Ka /\ pNat Kf))) /\ (pNat Ke /\ blt_paysEnter Ct Kp Kq)) /\ ((bli_once Ct /\ bli_once Cw) /\ bli_total Cw)) /\ "
				#"((((blr_says A Nb Lo /\ blr_lowsGo Lo) /\ (blr_lone Cn Ev Lo /\ blr_dates A Ev)) /\ ((blr_begunOnly A Lo /\ blr_blocksGo A B C S Nb Lo) /\ (blr_topmost A S Zs Dp Lo Wt /\ blr_undoes A B C S Nb Ev Eg Lo Cr))) /\ "
				#"(((blt_weighsLow Wt /\ blt_weighsHigh Rr Wt) /\ blt_kept Rr Tp) /\ ((bli_pairs A S Dp Rr /\ bli_fits Cn Rr En) /\ bli_ways Rr Wt Tp Cr)))"))
		(def F bli_ground ((A B C S Nb Kw Ku Ka Kf Ke Kp Kq Zs Dp Ev Eg Lo Cr Cn Ct Cw Rr En Tp Wt class)) wff ground-text)
		(define given-params '(J Vf A B C O S Ls Ad Nb Kw Ku Ka Kf Ke Kp Kq Zs Dp Ev Eg Eh Lo Cr Cn Co Cc Cb Ct Cw Rr En Tp Wt P L R))
		(define given-of (str "bli_given " (names given-params)))
		(define ground-of "bli_ground A B C S Nb Kw Ku Ka Kf Ke Kp Kq Zs Dp Ev Eg Lo Cr Cn Ct Cw Rr En Tp Wt")
		(define (loops n) (str (both (str "bli_table " (names table-params) " b") (sp "bli_meets" J "Zs Dp Ev Eg" lonely "Co Cc Cb Kp Kq P L R b")) #" /\ (" (steps-of "Eh" "mz") #" /\ A. " n #" ((pNat " n #" /\ ~ " n " = mz) -> " (steps-of "Eg" n) "))"))
		(def F bli_given ((J Vf A B C O S Ls Ad Nb Kw Ku Ka Kf Ke Kp Kq Zs Dp Ev Eg Eh Lo Cr Cn Co Cc Cb Ct Cw Rr En Tp Wt P L R class) (dummy b n set)) wff (str ground-of #" /\ A. b (" (loops "n") ")"))

		# --Taken apart
		(define (add-given F name binders text proof) (add-theorem F name `((,@given-params class) ,@binders) (str given-of " -> " text) proof))
		(define F (add-given F 'bli_givenGround '() ground-text (named 'anl)))
		(define F (add-given F 'bli_givenLoops '((bound b n set)) (loops "n") (named '(Lsyl (!! eal b) anr))))
		(define F (add-given F 'bli_givenTable '((bound b n set)) table-text '(Lsyl anl (Lsyl anl (!! bli_givenLoops b n)))))
		(define F (add-given F 'bli_givenMeets '((bound b n set)) (sp "bli_meets" J "Zs Dp Ev Eg" lonely "Co Cc Cb Kp Kq P L R b") '(Lsyl anr (Lsyl anl (!! bli_givenLoops b n)))))
		(define F (add-given F 'bli_givenOuter '((bound b n set)) (steps-of "Eh" "mz") '(Lsyl anl (Lsyl anr (!! bli_givenLoops b n)))))
		(define F (add-theorem F 'bli_stepsIs `((,@steps-params class) (b set)) (str (steps-of "E" "N") " -> " steps-text) 'Lid))
		(theorem F bli_stepsAs ((J Vf A B C O S Ls Ad Nb Kw Ku Ke Kp Kq Zs Dp Ev Eg E Lo Cn Co Cc Cb Ct Rr En Tp Wt P L R N M U class) (b set)) (str #"E = U /\ N = M -> (" (steps-of "E" "N") " <-> " (steps-of "U" "M") ")") (proof (by congr)))
		(theorem F bli_stepsC ((J Vf A B C O S Ls Ad Nb Kw Ku Ke Kp Kq Zs Dp Ev Eg E Lo Cn Co Cc Cb Ct Rr En Tp Wt P L R N class) (b n set)) (str #"n = N -> (((pNat n /\ ~ n = mz) -> " (steps-of "E" "n") #") <-> ((pNat N /\ ~ N = mz) -> " (steps-of "E" "N") "))")
			(proof (by congr)))
		(define F (add-theorem F 'bli_givenInner `((,@given-params N class) (bound b n set) (hN "xSet N")) (str "(" given-of #" /\ pNat N) /\ ~ N = mz -> " (steps-of "Eg" "N"))
			`(Lmpd (iand (Lsyl anr anl) anr) (!! opsUse n (La1i hN) (mpbid (Lsyl bli_stepsC anr) (Lsyl (!! eal n) (Lsyl anr (Lsyl anr (Lsyl (!! bli_givenLoops b n) ,(up 3))))))))))
		(define F (at-terms F "bli_pairsAt" '(A S Dp Rr) '() "bli_pairs A S Dp Rr" '(h f r k c) '(i e x m)
			(λ (h f r k c) (str "pr (pr " h " (pr " f " " r ")) (pr " k " " c ") e. Rr -> E. i E. e E. x (" f #" = blt_with i e x /\ (~ blt_isLow i /\ A. m (blr_allowed m A S Dp i e x -> blr_roomy m A)))"))))
		(define lift-fits (str "(bli_fits Cn Rr En /\\ " pair #") /\ blr_fitting Cn h -> blr_fitting Cn k"))
		(define block-fits #"(bli_fits Cn Rr En /\ pr (pr h f) k e. En) /\ blr_fitting Cn h -> blr_fitting Cn k")
		(theorem F bli_fitsLift ((Cn Rr En class) (bound h f r k c set)) lift-fits
			(named `(Lmpd (iand (Lsyl anr anl) anr) ,(fold (λ (p v) `(Lsyl (!! eal ,v) ,p)) '(Lsyl anl (Lsyl anl anl)) '(h f r k c)))))
		(theorem F bli_fitsBlock ((Cn Rr En class) (bound h f k set)) block-fits
			(named `(Lmpd (iand (Lsyl anr anl) anr) ,(fold (λ (p v) `(Lsyl (!! eal ,v) ,p)) '(Lsyl anr (Lsyl anl anl)) '(h f k)))))
		(define F (fold (over-classes '(Cn Rr En)) F (list (list 'bli_fitsLift '(h f r k c) lift-fits) (list 'bli_fitsBlock '(h f k) block-fits))))
		(define F (at-terms F "bli_waysAt" '(Rr Wt Tp Cr) '() "bli_ways Rr Wt Tp Cr" '(u v r f s n) '()
			(λ (u v r f s n) (str "((blt_passed Rr Wt Tp " n " " r " (pr " f " " s #") /\ blt_awaits Wt (pr " f " " s ") " n #") /\ ((" r #" e. Tp /\ ~ " n #" = mz) /\ ~ blt_opens " f ")) -> pr (pr " u " " r ") (pr " v " (pr " f " " s ")) e. Cr"))))
))
