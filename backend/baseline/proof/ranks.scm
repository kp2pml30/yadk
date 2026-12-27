# The names of rank 2 beside those of rank 1: the sets `Ev` and `Eh` of the whole loop, and how a row that is about its own names alone is one for these
(define-library (backend baseline proof ranks)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof objects) add-public)
		(only (backend baseline proof lisps) related)
		(prefix (only (backend baseline proof told) F) backend/baseline/proof/told:)
		(prefix (only (backend baseline proof splits) F) backend/baseline/proof/splits:))
	(export F row-classes lift-text before-text after-text goes without)
	(begin
		(define F (unit "backend/baseline/proof/ranks"))
		(import-unit F backend/baseline/proof/told:F)
		(import-unit F backend/baseline/proof/splits:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define names (offset "blc_names"))
		(define names-nat (bkM-nat names))

		# --What is known has, behind the names of rank 1, also those of rank 2: their number and their types. There is room for them and the 2 behind, and the first 2
		# are always `any`
		(def F pub blr_lispKey () class "ms blc_names")
		(define key-set `(xSetN (ax_mp ,names-nat blp_natUp)))
		(define (lows x) (str "(pr mz blc_any_type e. " x #" /\ pr u1 blc_any_type e. " x ")"))
		(define (own-text y n x) (str "(pr blr_lispKey (pr " n " " x ") e. " y #" /\ (blr_lispBook M A " n " " x #" /\ (~ paLT blc_names (ms (ms " n #")) /\ " (lows x) ")))"))
		(theorem F blr_lowsTyped ((X K T class)) (str (lows "X") " -> " (lows "(blr_lispTyped X K T)"))
			(let ((stays (λ (i p) `(mpbird (Lsyl blr_lispTypedIs (La1i (iani ,(num i) ,(num (offset "blc_any-type"))))) (orld ,p))))) `(iand ,(stays 0 'anl) ,(stays 1 'anr))))
		(def F pub blr_lispRankedAt ((A M Y class) (dummy n x set)) wff (str #"pr M Y e. blr_ranked A /\ E. n E. x " (own-text "Y" "n" "x")))
		(define F (related F 'blr_lispRanked '(A) 'blr_lispRankedAt))
		(theorem F blr_rankAll ((A M Y class) (bound n x set)) (str #"blr_lispRankedAt A M Y -> pr M Y e. blr_ranked A /\ E. n E. x " (own-text "Y" "n" "x")) 'Lid)
		(define (rank-at n x) (str #"(pr M Y e. blr_ranked A /\ " (own-text "Y" n x) " -> blr_lispRankedAt A M Y)"))
		(theorem F blr_rankSet ((A M Y class) (bound n x set)) (rank-at "n" "x") (named `(iand anl (Lsyl ,(ex '(n x) 'Lid) anr))))
		(theorem F blr_rankC ((A M Y N X class) (n x set)) (str #"n = N /\ x = X -> (" (rank-at "n" "x") " <-> " (rank-at "N" "X") ")") (proof (by congr)))
		(theorem F blr_rankIn ((A M Y N X class) (bound n x set) (hM "xSet M") (hY "xSet Y") (hN "xSet N") (hX "xSet X"))
			(str #"pr M Y e. blr_ranked A /\ " (own-text "Y" "N" "X") " -> pr M Y e. (blr_lispRanked A)")
			(named `(mpbird (Lsyl blr_lispRankedIs (La1i (iani hM hY)))
				(ax_mp tru ,(wits '((n hN) (x hX)) `(mpbid (Lsyl blr_rankC (iand ,(at 2 1) ,(at 2 2))) (La1i (!! blr_rankSet n x))))))))
		(theorem F blr_rankOut ((A M Y class) (bound n x set) (hM "xSet M") (hY "xSet Y")) (str #"pr M Y e. (blr_lispRanked A) -> pr M Y e. blr_ranked A /\ E. n E. x " (own-text "Y" "n" "x"))
			'(Lsyl (!! blr_rankAll n x) (mpbid (Lsyl blr_lispRankedIs (La1i (iani hM hY))) Lid)))
		(define F (add-public F 'blr_lispAbove '((A class)) "T. -> blr_above (blr_lispRanked A) A"
			(named '(!! iald m (!! iald y (La1i (Lsyl anl (!! blr_rankOut n x xSetS xSetS))))))))

		# --Rank 1 doesn't see them
		(theorem F blr_keyOver ((K class)) "pNat K -> ~ paLT (ms K) K" (proof (by lia)))
		(theorem F blr_keyFar ((X class)) "blr_isKnown X -> ~ X = blr_lispKey"
			`(mtd (La1i (ax_mp ,names-nat blr_keyOver)) (exp (mpbid ,(congr 'congr_paLT 'anr same) (Lsyl anr anl)))))
		(theorem F blr_keyMore ((K class)) "pNat K -> ~ K = ms K"
			`(mtd ordIrrefl (exp (mpbird ,(congr 'congr_paLT same 'anr) (Lsyl blr_belowNext anl)))))
		(theorem F blr_countNatKey ((Y V class)) "blr_countNat Y -> blr_countNat (yb_set Y blr_lispKey V)"
			(named `(!! iald c (exp (Lmpd (Lsyl (blr_putOutOf ,(num names)) anr) (eord
				(exp (sylc absurd (La1i (ax_mp ,names-nat blr_keyMore)) (Lsyl anl anr)))
				(exp (Lmpd (Lsyl anr anr) (Lsyl (!! eal c) (Lsyl (!! blr_countNatAll c) ,(on 'anl 'anl)))))))))))
		(theorem F blr_roomKey ((M A Y V class)) "blr_room M A Y -> blr_room M A (yb_set Y blr_lispKey V)"
			(named `(Lmpd (!! blr_roomOut t) (!! opsElim t (exp (Lsyl (!! blr_roomOf t) (iand anrl (Lsyl blr_countNatKey anrr))))))))
		(theorem F blr_knowsKey ((M A S L Y V class)) "blr_knows M A S L Y -> blr_knows M A S L (yb_set Y blr_lispKey V)"
			(named `(!! iald x (exp (Lmpd (Lmpd anr (Lsyl (!! eal x) (Lsyl (!! blr_knowsAll x z) anl))) (!! eximd z (exp (iand anrl
				(Lsyl (!! blr_putIn i j xSetS xSetS) (orrd (iand (Lsyl blr_keyFar anlr) anrr)))))))))))
		(define put "(yb_set Y blr_lispKey V)")
		(theorem F blr_bookKey ((M A Y V class) (s l set) (hM "xSet M") (hY "xSet Y") (hV "xSet V")) (str #"blr_room M A Y /\ blr_book M A Y s l -> pr M " put " e. blr_ranked A")
			`(Lsyl (blr_bookIn hM (abp_setSet hY (xSetP ,key-set hV))) (iand
				(iand ,(on 'anr 'anl) (iand (Lsyl blr_putSingle ,(on 'anr 'anr 'anl)) (Lsyl blr_knowsKey ,(on 'anr 'anr 'anr)))) (Lsyl blr_roomKey anl))))
		(define ranks '(bi1i (!! blr_rankedIs s l x y hM hY)))
		(theorem F blr_rankedKey ((M A Y V class) (hM "xSet M") (hY "xSet Y") (hV "xSet V")) (str "pr M Y e. blr_ranked A -> pr M " put " e. blr_ranked A")
			(named `(Lmpd ,(fst ranks) (Lsyl (!! opsElim s (!! opsElim l (exp (blr_bookKey hM hY hV)))) ,(snd ranks)))))

		# --There is 1 such entry
		(define (one x z w) (str "(pr " x " " z #" e. Y /\ pr " x " " w " e. Y -> " z " = " w ")"))
		(theorem F blr_singleC ((Y X Z W class) (x z w set)) (str #"x = X /\ (z = Z /\ w = W) -> (" (one "x" "z" "w") " <-> " (one "X" "Z" "W") ")") (proof (by congr)))
		(theorem F blr_singleThen ((Y X Z W class) (hX "xSet X") (hZ "xSet Z") (hW "xSet W")) #"blr_single Y /\ (pr X Z e. Y /\ pr X W e. Y) -> Z = W"
			(named `(Lmpd anr ,(wits '((x hX) (z hZ) (w hW)) `(mpbid (Lsyl blr_singleC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (!! eal w) (Lsyl (!! eal z) (Lsyl (!! eal x) (Lsyl (!! blr_singleAll x z w) (Lsyl anl ,(up 3)))))))))))
		(theorem F blr_rankSingle ((M A Y class) (hM "xSet M") (hY "xSet Y")) "pr M Y e. blr_ranked A -> blr_single Y"
			(named `(Lmpd ,(fst ranks) (!! opsElim s (!! opsElim l (exp ,(on 'anr 'anr 'anl)))))))
		(define (book n x) (str "(blr_lispBook M A " n " " x #" /\ (~ paLT blc_names (ms (ms " n #")) /\ " (lows x) "))"))
		(theorem F blr_roomC ((N X M A N1 X1 class)) (str #"N = N1 /\ X = X1 -> (" (book "N" "X") " <-> " (book "N1" "X1") ")") (proof (by congr)))
		(theorem F blr_ownBook ((A M Y N X class) (hM "xSet M") (hY "xSet Y") (hN "xSet N") (hX "xSet X"))
			(str #"pr M Y e. (blr_lispRanked A) /\ pr blr_lispKey (pr N X) e. Y -> " (book "N" "X"))
			(let ((out '(Lsyl (!! blr_rankOut n x hM hY) anl)))
				(named `(Lmpd ,(snd out) (!! opsElim n (!! opsElim x (exp (mpbid
					(Lsyl blr_roomC (xInjD xSetS xSetS hN hX (Lsyl (blr_singleThen ,key-set (xSetP xSetS xSetS) (xSetP hN hX)) (iand (Lsyl (blr_rankSingle hM hY) (Lsyl ,(fst out) anl)) (iand anrl anlr)))))
					anrr))))))))

		# --The sets of pairs of memories: NAME has those for which STAYS, as its own `At` says
		(define (sym . ts) (string->symbol (foldr str "" ts)))
		(define (pairs F name stays)
			(define (in m n) (str "(xSet Y -> " (stays m n) " -> pr Y (pr " m " " n ") e. (" name " A))"))
			(let* ((F (add-theorem F (sym name "All") '((A Y Z class) (bound m n set)) (str name #"At A Y Z -> E. m E. n (Z = pr m n /\ " (stays "m" "n") ")") 'Lid))
					(F (add-theorem F (sym name "Set") '((A Y Z class) (bound m n set)) (str #"Z = pr m n /\ " (stays "m" "n") " -> " name "At A Y Z") (named (ex '(m n) 'Lid))))
					(F (add-theorem F (sym name "Both") '((A M N J K class)) (str #"J = M /\ K = N -> (" (stays "J" "K") " <-> " (stays "M" "N") ")") '(:steps (by congr))))
					(F (add-theorem F (sym name "Made") '((A Y class) (m n set) (bound u v set)) (in "m" "n")
						(named `(exp (mpbird (Lsyl ,(sym name "Is") (iand anl (La1i (xSetP xSetS xSetS))))
							(!! opsUse u (La1i xSetS) (!! opsUse v (La1i xSetS) (Lsyl (!! ,(sym name "Set") u v) (iand (sylc xPairEq (opsSym anlr) (opsSym anr))
								(mpbird (Lsyl ,(sym name "Both") (iand anlr anr)) ,(on 'anl 'anl 'anr)))))))))))
					(F (add-theorem F (sym name "MadeC") '((A Y M N class) (m n set)) (str #"m = M /\ n = N -> (" (in "m" "n") " <-> " (in "M" "N") ")") '(:steps (by congr))))
					(F (add-theorem F (sym name "In") '((A Y M N class) (hM "xSet M") (hN "xSet N") (hY "xSet Y")) (str (stays "M" "N") " -> pr Y (pr M N) e. (" name " A)")
						(named `(ax_mp hY (ax_mp tru ,(wits '((m hM) (n hN)) `(mpbid (Lsyl ,(sym name "MadeC") (iand ,(at 2 1) ,(at 2 2))) (La1i (!! ,(sym name "Made") u v))))))))))
				(add-theorem F (sym name "Out") '((A Y M N class) (hM "xSet M") (hN "xSet N") (hY "xSet Y")) (str "pr Y (pr M N) e. (" name " A) -> " (stays "M" "N"))
					(named `(Lmpd (Lsyl (!! ,(sym name "All") m n) (mpbid (Lsyl ,(sym name "Is") (La1i (iani hY (xSetP hM hN)))) Lid)) (!! opsElim m (!! opsElim n (exp
						(mpbird (Lsyl ,(sym name "Both") (xInjD hM hN xSetS xSetS anrl)) anrr)))))))))
		(define (strong m n) (str "(blr_grown " m " " n #" A /\ (blr_widens " m " " n #" A /\ blr_typesStay " m " " n " A))"))
		(def F pub blr_lispGrowsAt ((A Y Z class) (dummy m n set)) wff (str #"E. m E. n (Z = pr m n /\ " (strong "m" "n") ")"))
		(define F (related F 'blr_lispGrows '(A) 'blr_lispGrowsAt))
		(define F (pairs F "blr_lispGrows" strong))
		(define F (pairs F "blr_lispLater" (λ (m n) (str "(blr_firm " m " " n #" A /\ (blr_widens " m " " n #" A /\ blr_typesStay " m " " n " A))"))))
		(define F (pairs F "blr_lispFresh" (λ (m n) (str "blr_firm " m " " n " A"))))

		# --What a row leaves of rank 1
		(theorem F blr_firmNumbered ((M N A Y class) (bound s l set)) #"blr_firm M N A /\ blr_book M A Y s l -> blr_numbered M N A"
			(let ((last (on 'anr 'anl 'anl 'anr)) (block (on 'anr 'anl 'anr 'anr)))
				(named `(Lsyl blr_numberedIn (iand (iand ,last (Lmpd ,last (Lsyl (!! eal l) (Lsyl (Lsyl anl (Lsyl anr (!! blr_firmOut l i))) anl))))
					(iand (iand ,(fst block) (Lsyl ordIrrefl ,(fst block))) ,block))))))
		(theorem F blr_firmWider ((M N A Y class)) #"blr_firm M N A /\ blr_room M A Y -> blr_wider M N A"
			(named `(Lmpd (Lsyl (!! blr_roomOut t) anr) (!! opsElim t (exp (Lmpd (Lmpd anrl (Lsyl (!! eal t) (Lsyl (Lsyl anr (Lsyl anr (!! blr_firmOut t i))) anll))) (!! opsElim i (exp
				(Lsyl blr_widerIn (iand (iand ,(on 'anl 'anr 'anl) anrl) (iand (Lsyl anl (Lsyl anr (Lsyl blm_loadBits ,(on 'anl 'anr 'anl)))) anrr)))))))))))
		(theorem F blr_firmGrown ((M N A Y class) (hM "xSet M") (hY "xSet Y")) #"pr M Y e. blr_ranked A /\ blr_firm M N A -> blr_grown M N A"
			(let ((was (λ (p) `(Lsyl ,p (Lsyl ,ranks anl)))))
				(named `(iand (Lmpd ,(was 'anl) (!! opsElim s (!! opsElim l (exp (Lsyl (!! blr_firmNumbered s l) (iand anlr anr)))))) (Lsyl blr_firmWider (iand anr ,(was 'anr)))))))
		(theorem F blr_firmRanked ((M N A Y class) (hM "xSet M") (hN "xSet N") (hY "xSet Y")) #"pr M Y e. blr_ranked A /\ blr_firm M N A -> pr N Y e. blr_ranked A"
			(named '(Lsyl (blr_rankedAgain hM hN hY) (iand (iand anl (Lsyl (Lsyl anl (!! blr_firmOut s i)) anr)) (blr_firmGrown hM hY)))))
		(define later-y "(yb_set Y blr_lispKey (pr Nx Tx))")
		(theorem F blr_nextRanked ((M N A Y Nx Tx class) (hM "xSet M") (hN "xSet N") (hY "xSet Y") (hNx "xSet Nx") (hTx "xSet Tx"))
			(str #"(pr M Y e. blr_ranked A /\ (~ paLT blc_names (ms (ms Nx)) /\ " (lows "Tx") #")) /\ (blr_firm M N A /\ pr N (pr Nx Tx) e. (blr_lispNames A)) -> pr N " later-y " e. (blr_lispRanked A)")
			(named `(Lsyl (blr_rankIn hN (abp_setSet hY (xSetP ,key-set (xSetP hNx hTx))) hNx hTx) (iand
				(Lsyl (blr_rankedKey hN hY (xSetP hNx hTx)) (Lsyl (blr_firmRanked hM hN hY) (iand anll anrl)))
				(iand (Lsyl (!! blr_putIn i j ,key-set (xSetP hNx hTx)) (orld (iand ,same ,same))) (iand (Lsyl (!! blr_lispKnows n x hN hNx hTx) anrr) anlr))))))

		# --A row that knows only these names is one for all that is known
		(define run "(sxd_from1 (cgr_w A mz))")
		(define row-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Js Yn Rn Kt Kc Bl P L R N))
		(define (lift-text ev eh y yn) (str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp " ev " " eh " Lo Fi E X Is " y " Un Js " yn " Rn Kt Kc Bl P L R N b"))
		(define (before-text ev y)
			(str #"(((blm_ready P L M A N /\ ((blr_high M A S Fi E X /\ blr_allowed M A S Dp Fi E X) /\ blr_roomy M A)) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K) /\ "
				#"((blr_coming M A S Zs Dp Is /\ (pr M " y " e. " ev #" /\ pr M (pr Un (pr (blt_with Fi E X) Is)) e. Lo)) /\ (Rg = pAdd Kc Rn /\ pNat Rn)))"))
		(define (after-text ev eh y yn m)
			(str "(((blr_all J V Vf " m #" A B C O S G I Q H Sr D W Z F Rn Hw Ls Ad Nb K /\ blr_remains A B S Z " eh " " y " M " m #") /\ (blr_coming " m #" A S Zs Dp Js /\ (pr " m " " yn " e. " ev
				#" /\ pr " m " (pr Un Js) e. Lo))) -> blp_ok P L R bln_next " m " " run " b N)"))
		(define goal (str "blp_ok P L R Bl M " run " b (pAdd Kt N)"))
		(define (without xs ys) (filter (λ (y) (not (memq y xs))) ys))
		(define goes-classes (without '(Fi E X Is Rg Kt Kc Bl) row-classes))
		(def F local blr_goesOn ((J V Vf M A B C O S G I Q H Sr D W Z F Hw Ls Ad Nb K Zs Dp Ev Eh Lo Y Un Js Yn Rn P L R N class) (b set) (dummy m set)) wff (str "A. m " (after-text "Ev" "Eh" "Y" "Yn" "m")))
		(define (goes ev eh y yn) (str "blr_goesOn J V Vf M A B C O S G I Q H Sr D W Z F Hw Ls Ad Nb K Zs Dp " ev " " eh " Lo " y " Un Js " yn " Rn P L R N b"))
		(define F (add-theorem F 'blr_liftGoesAll `((,@goes-classes class) (b set) (bound m set)) (str (goes "Ev" "Eh" "Y" "Yn") " -> A. m " (after-text "Ev" "Eh" "Y" "Yn" "m")) (named 'Lid)))
		(define F (add-theorem F 'blr_liftGoesOf `((,@goes-classes class) (b set) (bound m set)) (str "A. m " (after-text "Ev" "Eh" "Y" "Yn" "m") " -> " (goes "Ev" "Eh" "Y" "Yn")) (named 'Lid)))
		(define F (add-theorem F 'blr_liftAll `((,@row-classes class) (b set) (bound m set))
			(str (lift-text "Ev" "Eh" "Y" "Yn") " -> " (before-text "Ev" "Y") #" /\ A. m " (after-text "Ev" "Eh" "Y" "Yn" "m") " -> " goal) (named 'Lid)))
		(define F (add-theorem F 'blr_liftSome `((,@row-classes class) (b set) (bound m set))
			(str "(" (before-text "Ev" "Y") #" /\ A. m " (after-text "Ev" "Eh" "Y" "Yn" "m") " -> " goal ") -> " (lift-text "Ev" "Eh" "Y" "Yn")) (named 'Lid)))
		(define F (add-theorem F 'blr_liftOut `((,@row-classes class) (b set)) (str (lift-text "Ev" "Eh" "Y" "Yn") #" /\ (" (before-text "Ev" "Y") #" /\ " (goes "Ev" "Eh" "Y" "Yn") ") -> " goal)
			(named `(Lmpd (iand anrl (Lsyl (!! blr_liftGoesAll m) anrr)) (Lsyl (!! blr_liftAll m) anl)))))
		(define F (add-theorem F 'blr_liftIn `((,@row-classes class) (b set)) (str "(" (before-text "Ev" "Y") #" /\ " (goes "Ev" "Eh" "Y" "Yn") " -> " goal ") -> " (lift-text "Ev" "Eh" "Y" "Yn"))
			(named `(Lsyl (!! blr_liftSome m) (exp (Lmpd (iand anrl (Lsyl (!! blr_liftGoesOf m) anrr)) anl))))))

		# what is more in a body, where the names only grow in number, is not known from body to body
		(theorem F blr_goesLater ((J V Vf M A B C O S G I Q H Sr D W Z F Hw Ls Ad Nb K Zs Dp Ev Lo Y Un Js Yn Rn P L R N class) (b set) (bound m set) (hM "xSet M") (hY "xSet Y"))
			(str (goes "Ev" "(blr_later A)" "Y" "Yn") " -> " (after-text "Ev" "(blr_lispGrows A)" "Y" "Yn" "m"))
			(let ((kept (on 'anr 'anl 'anr 'anl)))
				(named `(exp (Lmpd (iand (iand ,(on 'anr 'anl 'anl) (iand (iand ,(fst kept) (Lsyl (bi2i (blr_laterIs hM xSetS hY)) (Lsyl anl (Lsyl (blr_lispGrowsOut hM xSetS hY) ,(snd kept))))) ,(on 'anr 'anl 'anr 'anr))) ,(on 'anr 'anr))
					(Lsyl (!! eal m) (Lsyl (!! blr_liftGoesAll m) anl)))))))
		(define F (add-public F 'blr_liftLater `((,@(without '(Eh) row-classes) class) (b set) (hM "xSet M") (hY "xSet Y"))
			(str (lift-text "Ev" "(blr_lispGrows A)" "Y" "Yn") " -> " (lift-text "Ev" "(blr_later A)" "Y" "Yn"))
			(named '(Lsyl blr_liftIn (exp (Lsyl blr_liftOut (iand anl (iand anrl (Lsyl (!! blr_liftGoesOf m) (!! iald m (Lsyl (!! blr_goesLater m hM hY) anrr)))))))))))

		(define lifted-sets '((hM "xSet M") (hY "xSet Y") (hNn "xSet Nn") (hXn "xSet Xn") (hNx "xSet Nx") (hTx "xSet Tx")))
		(define given (str #"(pr blr_lispKey (pr Nn Xn) e. Y /\ ((blr_lispBook M A Nn Xn -> ~ paLT blc_names (ms (ms Nx))) /\ (" (lows "Xn") " -> " (lows "Tx") ")))"))
		(define before (before-text "(blr_lispRanked A)" "Y"))
		# OLD is the `Eh` of the row, NEW that of the loop, HOLDS what is new of 2 memories from what the row left and what grows
		(define (lifted F name old new holds)
			(let* ((classes (append (without '(Ev Eh Yn) row-classes) '(Nn Xn Nx Tx))) (left (str "(" old " A)"))
					(old-post (λ (m) (after-text "(blr_lispNames A)" left "(pr Nn Xn)" "(pr Nx Tx)" m)))
					# below: in the context ((GIVEN /\ BEFORE) /\ the loop goes on)
					(rank (on 'anl 'anr 'anr 'anl 'anr 'anl)) (own `(Lsyl (blr_ownBook hM hY hNn hXn) (iand ,rank ,(on 'anl 'anl 'anl)))) (bound-x `(iand (Lmpd ,(fst own) ,(on 'anl 'anl 'anr 'anl)) (Lmpd ,(snd (snd own)) ,(on 'anl 'anl 'anr 'anr))))
					(F (add-theorem F (sym name "Goes") `((,@(without '(Kt Bl) classes) class) (b set) (bound m set) ,@lifted-sets)
						(str "((" given #" /\ " before #") /\ " (goes "(blr_lispRanked A)" new "Y" later-y) ") -> " (old-post "m"))
						(let* ((kept (on 'anr 'anl 'anr 'anl)) (row `(Lsyl (,(sym old "Out") hM xSetS (xSetP hNn hXn)) ,(snd kept))) (firm (if (equal? old "blr_lispFresh") row (fst row)))
								(was `(Lsyl (Lsyl anl (!! blr_rankOut n x hM hY)) (Lsyl ,rank anl))))
							(named `(exp (Lmpd
								(iand (iand ,(on 'anr 'anl 'anl) (iand (iand ,(fst kept) ,(holds row `(Lsyl (blr_firmGrown hM hY) (iand ,was ,firm)))) ,(on 'anr 'anl 'anr 'anr)))
									(iand ,(on 'anr 'anr 'anl) (iand (Lsyl (blr_nextRanked hM xSetS hY hNx hTx) (iand (iand ,was (Lsyl ,bound-x anl)) (iand ,firm ,(on 'anr 'anr 'anr 'anl)))) ,(on 'anr 'anr 'anr 'anr))))
								(Lsyl (!! eal m) (Lsyl (!! blr_liftGoesAll m) anlr))))))))
					(F (add-public F (sym name) `((,@classes class) (b set) ,@lifted-sets)
						(str given " -> " (lift-text "(blr_lispNames A)" left "(pr Nn Xn)" "(pr Nx Tx)") " -> " (lift-text "(blr_lispRanked A)" new "Y" later-y))
						(let* ((in (λ steps (apply on (append '(anr anl) steps)))) (ctx `(iand (iand ,(on 'anl 'anl) ,(on 'anr 'anl)) ,(on 'anr 'anr))))
							(named `(exp (Lsyl blr_liftIn (exp (Lsyl blr_liftOut (iand anlr (iand
								(iand ,(in 'anl) (iand (iand ,(in 'anr 'anl 'anl) (iand
									(Lmpd (Lsyl ,(fst own) ,ctx) (Lsyl (!! blr_lispSays n x) (La1i (iani hM (iani (iani hNn hXn) (xSetP hNn hXn)))))) ,(in 'anr 'anl 'anr 'anr))) ,(in 'anr 'anr)))
								(Lsyl (!! blr_liftGoesOf m) (!! iald m (Lsyl (!! ,(sym name "Goes") m ,@(map car lifted-sets)) ,ctx))))))))))))))
				F))
		(define F (lifted F "blr_liftNames" "blr_lispLater" "(blr_lispGrows A)" (λ (row grown) `(Lsyl (blr_lispGrowsIn hM xSetS hY) (iand ,grown ,(snd row))))))
		(define F (lifted F "blr_liftFresh" "blr_lispFresh" "(blr_later A)" (λ (row grown) `(Lsyl (bi2i (blr_laterIs hM xSetS hY)) ,grown))))
	))
