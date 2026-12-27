# 2 stretches of items that are blocks, 1 behind the other, are the blocks of both: if no record in the 1st starts a block, what is known is the same at its end
(define-library (backend baseline proof stretches)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) el-ex leaf)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str)
		(prefix (only (backend baseline proof means) F) backend/baseline/proof/means:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/stretches"))
		(import-unit F backend/baseline/proof/means:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define S 'xSetS)
		(define zero (num 0))
		(define one (num 1))
		(define item-set (pS (pS S S S) S))
		(define bare-set (pS (pS S (num 0) (num 0)) S))
		(define (inj a b c d eq) `(xInjD ,a ,b ,c ,d ,eq))

		# --The lifted items without those that start a block
		(define (inside-at z) (str z #" e. Rr /\ E. h E. f E. r E. y (" z #" = pr (pr h (pr f r)) y /\ ~ blt_opens f)"))
		(def F pub blz_inside ((Rr class) (dummy z h f r y set)) class (str "{z | " (inside-at "z") "}"))
		(theorem F blz_insideC ((Rr Z class) (z set) (bound h f r y set)) (str "z = Z -> (" (inside-at "z") " <-> " (inside-at "Z") ")") (proof (by congr)))
		(theorem F blz_insideOut ((Rr Z class) (bound h f r y set)) (str "Z e. blz_inside Rr -> " (inside-at "Z")) (named '(!! sx_abE z v (!! blz_insideC h f r y))))
		(theorem F pub blz_insideFew ((Rr Z class)) "Z e. blz_inside Rr -> Z e. Rr" (named '(Lsyl anl (!! blz_insideOut h f r y))))
		(theorem F blz_opensEq ((A B class)) "A = B -> (blt_opens A <-> blt_opens B)" (proof (by congr)))
		(theorem F blz_insideNot ((Rr H F R Y class) (hH "xSet H") (hF "xSet F") (hR "xSet R") (hY "xSet Y")) "pr (pr H (pr F R)) Y e. blz_inside Rr -> ~ blt_opens F"
			(let* ((front (fst (inj '(xSetP hH (xSetP hF hR)) 'hY (pS S S S) S 'anl))) (item (snd (inj 'hH '(xSetP hF hR) S (pS S S) front))))
				(named `(Lsyl ,(el-ex '(h f r y) `(mpbird (noteqd (Lsyl blz_opensEq ,(fst (inj 'hF 'hR S S item)))) anr)) (Lsyl anr (!! blz_insideOut h f r y))))))
		(theorem F blz_insideRow ((H F R Y class) (bound h f r y set) (hH "xSet H") (hF "xSet F") (hR "xSet R") (hY "xSet Y"))
			#"~ blt_opens F -> E. h E. f E. r E. y (pr (pr H (pr F R)) Y = pr (pr h (pr f r)) y /\ ~ blt_opens f)"
			(let ((eq (λ (i) `(opsSym ,(at 4 i)))))
				`(!! xPut h hH (!! xPut f hF (!! xPut r hR (!! xPut y hY
					(iand (sylc xPairEq (sylc xPairEq ,(eq 1) (sylc xPairEq ,(eq 2) ,(eq 3))) ,(eq 4)) (mpbid (noteqd (Lsyl blz_opensEq ,(eq 2))) ,(up 4)))))))))
		(theorem F pub blz_insideIn ((Rr H F R Y class) (hH "xSet H") (hF "xSet F") (hR "xSet R") (hY "xSet Y"))
			#"pr (pr H (pr F R)) Y e. Rr /\ ~ blt_opens F -> pr (pr H (pr F R)) Y e. blz_inside Rr"
			(named '(Lsyl (ax_mp (xSetP (xSetP hH (xSetP hF hR)) hY) (!! sx_abI z v (!! blz_insideC h f r y))) (iand anl (Lsyl (!! blz_insideRow h f r y hH hF hR hY) anr)))))

		# --What a member says, before the blocks W, which end at C
		(define (blocks h r x j) (str "blz_shows Rr En (blz_is u1 " h " " r " " x " " j ")"))
		(define (step h r x j) (str "(" (blocks h j "W" "C") " -> " (blocks h r (str "(blm_and " x " W)") "C") ")"))
		(define (join-at z) (str "blz_shows Rr En " z #" /\ A. h A. r A. x A. j (" z " = blz_is u1 h r x j -> " (step "h" "r" "x" "j") ")"))
		(def F local blz_joins ((Rr En W C class) (dummy z h r x j set)) class (str "{z | " (join-at "z") "}"))
		(theorem F blz_joinsC ((Rr En W C Z class) (z set) (bound h r x j set)) (str "z = Z -> (" (join-at "z") " <-> " (join-at "Z") ")") (proof (by congr)))
		(theorem F blz_joinsOut ((Rr En W C Z class) (bound h r x j set)) (str "Z e. blz_joins Rr En W C -> " (join-at "Z")) (named '(!! sx_abE z v (!! blz_joinsC h r x j))))
		(theorem F blz_joinsIn ((Rr En W C Z class) (bound h r x j set)) (str (join-at "Z") " -> Z e. blz_joins Rr En W C")
			(named '(sylc (!! sx_abI z v (!! blz_joinsC h r x j)) (Lsyl sx_indSet anl) Lid)))
		(theorem F blz_joinsShown ((Rr En W C Z class)) "Z e. blz_joins Rr En W C -> blz_shows Rr En Z" (named '(Lsyl anl (!! blz_joinsOut h r x j))))
		(theorem F blz_stepC ((Rr En W C H R X J D T Y K class)) (str #"(H = D /\ R = T) /\ (X = Y /\ J = K) -> (" (step "H" "R" "X" "J") " <-> " (step "D" "T" "Y" "K") ")") (proof (by congr)))
		(theorem F blz_isC ((Q H R X J D T Y K class)) #"(H = D /\ R = T) /\ (X = Y /\ J = K) -> blz_is Q H R X J = blz_is Q D T Y K" (proof (by congr)))
		(define four-sets '((hH "xSet H") (hR "xSet R") (hX "xSet X") (hJ "xSet J")))
		# the parts of the equality of 2 members, with the mode Q
		(define (halves q eq) (inj `(xSetP ,q (xSetP hH hR)) '(xSetP hX hJ) (pS one S S) (pS S S) eq))
		(define (front q eq) (inj q '(xSetP hH hR) one (pS S S) (fst (halves q eq))))
		(define F (add-theorem F 'blz_joinsOther `((Rr En W C Q H R X J class) (hQ "xSet Q") ,@four-sets)
			#"~ Q = u1 /\ blz_shows Rr En (blz_is Q H R X J) -> blz_is Q H R X J e. blz_joins Rr En W C"
			(named `(Lsyl (!! blz_joinsIn h r x j) (iand anr (!! iald h (!! iald r (!! iald x (!! ialda j (sylc absurd ,(on 'anl 'anl) ,(fst (front 'hQ 'anr))))))))))))
		(define F (add-theorem F 'blz_joinsOne `((Rr En W C H R X J class) ,@four-sets) (str (blocks "H" "R" "X" "J") #" /\ " (step "H" "R" "X" "J") " -> blz_is u1 H R X J e. blz_joins Rr En W C")
			(named `(Lsyl (!! blz_joinsIn h r x j) (iand anl (!! iald h (!! iald r (!! iald x (!! ialda j
				(mpbid (Lsyl blz_stepC (iand ,(inj 'hH 'hR S S (snd (front one 'anr))) ,(inj 'hX 'hJ S S (snd (halves one 'anr))))) ,(on 'anl 'anr)))))))))))
		(define F (add-theorem F 'blz_joinsStep `((Rr En W C H R X J class) ,@four-sets) (str "blz_is u1 H R X J e. blz_joins Rr En W C -> " (step "H" "R" "X" "J"))
			(let ((eqs (λ (f) `(iand (iand ,(f 1) ,(f 2)) (iand ,(f 3) ,(f 4))))))
				(named `(!! opsUse h (La1i hH) (!! opsUse r (La1i hR) (!! opsUse x (La1i hX) (!! opsUse j (La1i hJ)
					(mpbid (Lsyl blz_stepC ,(eqs (λ (i) (at 4 i)))) (Lmpd (Lsyl blz_isC ,(eqs (λ (i) `(opsSym ,(at 4 i)))))
						(Lsyl (!! eal j) (Lsyl (!! eal x) (Lsyl (!! eal r) (Lsyl (!! eal h) (Lsyl anr (Lsyl (!! blz_joinsOut h r x j) ,(up 4)))))))))))))))))
		(theorem F blz_joinsMem ((Rr En W C T class) (i set) (bound z set)) #"A. z (z es. i -> z ec. blz_joins Rr En W C) /\ T e. i -> T e. blz_joins Rr En W C"
			(named `(!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr)
				(sylc xElL ,(on 'anr 'anl) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(on 'anl 'anl) (Lsyl (bi1i mMember) ,(on 'anr 'anr))))))))

		# --What 2 parts have
		(theorem F blz_andIs ((S T class) (t set)) #"t ec. blm_and S T <-> (t ec. S \/ t ec. T)" (named '(!! mBeta x (oreqd xClel xClel))))
		(theorem F blz_andAssoc ((S T R class) (bound x set)) "blm_and (blm_and S T) R = blm_and S (blm_and T R)"
			'(bi2i (!! df_cleq x) (ax_gen (bitr blz_andIs (bitr4 (bitr (oreq1i blz_andIs) orass) (bitr blz_andIs (oreq2i blz_andIs)))))))
		(theorem F blz_andNone ((T class) (bound x set)) "blm_and mz T = T"
			`(bi2i (!! df_cleq x) (ax_gen (bitr blz_andIs (ibii (eori (Lsyl xNone (iand ,same sx_elOf)) Lid) orr)))))
		(theorem F blz_andInC ((B G H class)) "G = H -> blm_and B G = blm_and B H" (proof (by congr)))
		(theorem F blz_andFour ((B G M T class)) "T. -> blm_and (blm_and B (blm_and G M)) T = blm_and B (blm_and G (blm_and M T))"
			(named '(mEqTrd (La1i (!! blz_andAssoc x)) (Lsyl blz_andInC (La1i (!! blz_andAssoc x))))))
		(theorem F blz_blocksC ((Rr En H R X Y J class)) (str "X = Y -> (" (blocks "H" "R" "X" "J") " <-> " (blocks "H" "R" "Y" "J") ")") (proof (by congr)))

		# --Each rule: what holds of the members in i is `anl`, the row is `anr`
		(define (member p) `(Lsyl (!! blz_joinsMem o1) (iand anl ,p)))
		(define (shown p) `(Lsyl blz_joinsShown ,(member p)))
		(define eq (on 'anr 'anr))
		(define (node thm k) (fold (λ (p _) `(ax_mp xSetS ,p)) thm (iota 0 1 k)))
		(define both '(blz_andSet xSetS xSetS))
		(define (with lemma k) (cons lemma (map (λ (_) S) (iota 0 1 k))))
		(define (other q not-one r x shows) `(sylc sx_elEq ,eq (Lsyl (blz_joinsOther ,q xSetS ,r ,x xSetS) (iand ,not-one ,shows))))
		(define (body x shows) (other zero `(La1i ,(ne 0 1)) item-set x shows))
		(define end-row (el-ex '(h f e x r t) (leaf (body `(xSetP xSetS ,zero) `(Lsyl ,(with 'blz_showsEnd 6) ,(on 'anr 'anl))))))
		(define let-row
			(el-ex '(h f e x r t g n o j) (leaf (body `(xSetP ,(node 'sx_oLet_set 3) xSetS) `(Lsyl ,(with 'blz_showsLet 10) (iand ,(shown (on 'anr 'anl 'anl)) ,(on 'anr 'anl 'anr)))))))
		(define do-row
			(el-ex '(h f e x r t g o j) (leaf (body `(xSetP ,(node 'sx_oDo_set 2) xSetS) `(Lsyl ,(with 'blz_showsDo 9) (iand ,(shown (on 'anr 'anl 'anl)) ,(on 'anr 'anl 'anr)))))))
		(define branch-row
			(el-ex '(h f r t g n j u q m) (leaf (other zero `(La1i ,(ne 0 1)) bare-set `(xSetP ,(node 'sx_oBranch_set 3) ,both)
				`(Lsyl ,(with 'blz_showsBranch 10) (iand ,(shown (on 'anr 'anl 'anl)) (iand ,(shown (on 'anr 'anl 'anr 'anl)) ,(on 'anr 'anl 'anr 'anr))))))))
		(define arm-row
			(el-ex '(h r j u q m v) (leaf (other (num 2) `(La1i ,(ne 2 1)) S `(xSetP xSetS ,both)
				`(Lsyl ,(with 'blz_showsArm 7) (iand ,(shown (on 'anr 'anl 'anl)) (iand ,(shown (on 'anr 'anl 'anr 'anl)) ,(on 'anr 'anl 'anr 'anr))))))))
		(define lifted (on 'anr 'anl 'anr 'anl))
		(define opening (on 'anr 'anl 'anr 'anr))
		(define lift-row
			(el-ex '(h f x r j q k c) (leaf (other S `(mpbird (noteqd (Lsyl blz_liftOpens ,opening)) (Lsyl (blz_insideNot xSetS xSetS xSetS ,(pS S S)) ,lifted)) (pS S S) S
				`(Lsyl ,(with 'blz_showsLift 8) (iand ,(shown (on 'anr 'anl 'anl)) (iand (Lsyl blz_insideFew ,lifted) ,opening)))))))
		(define none-row
			(el-ex '(h r) (leaf `(sylc sx_elEq ,eq (Lsyl (blz_joinsOne xSetS xSetS ,zero xSetS)
				(iand (La1i (ax_mp tru (blz_showsNone xSetS xSetS))) (La1i (bi2i (ax_mp (!! blz_andNone x1) blz_blocksC)))))))))
		(define block-names '(h f e x r t g n o j m v k))
		(define a-block '(blz_oneSet xSetS xSetS xSetS))
		(define starts (on 'anr 'anl 'anr 'anr))
		(define F (add-theorem F 'blz_blockRow `((Rr En W C class) (i y set) (bound ,@block-names o1 set) (hW "xSet W") (hC "xSet C"))
			(str #"A. o1 (o1 es. i -> o1 ec. blz_joins Rr En W C) /\ ((blz_is mz v r (pr t g) j e. i /\ (blz_is u1 h j m n e. i /\ ((blz_starts f o /\ blz_kinds k e x) /\ pr (pr h (blt_with f e x)) v e. En))) /\ "
				"y = blz_is u1 h (pr (blt_with f e x) r) (blm_and (blz_block o k t) (blm_and g m)) n) -> y ec. blz_joins Rr En W C")
			(let ((one-shown (shown (on 'anr 'anl 'anl))) (behind (member (on 'anr 'anl 'anr 'anl))) (under (λ (p) `(Lsyl ,p anl))))
				(named `(sylc sx_elEq ,eq (Lsyl (blz_joinsOne xSetS ,item-set (blz_andSet ,a-block ,both) xSetS)
					(iand (Lsyl ,(with 'blz_showsBlock 13) (iand ,one-shown (iand (Lsyl blz_joinsShown ,behind) ,starts)))
						(exp (mpbird (La1i (ax_mp (ax_mp tru blz_andFour) blz_blocksC))
							(Lsyl (blz_showsBlock xSetS xSetS xSetS xSetS xSetS xSetS xSetS hC xSetS xSetS (blz_andSet xSetS hW) xSetS xSetS)
								(iand ,(under one-shown) (iand (Lmpd anr ,(under `(Lsyl (blz_joinsStep xSetS xSetS xSetS xSetS) ,behind))) ,(under starts)))))))))))))
		(define block-row (el-ex block-names (leaf `(!! blz_blockRow ,@block-names o1 hW hC))))
		(theorem F blz_joinsRow ((Rr En W C class) (i y set) (bound o1 set) (hW "xSet W") (hC "xSet C"))
			"blz_showsRow (blz_inside Rr) En i y -> A. o1 (o1 es. i -> o1 ec. blz_joins Rr En W C) -> y ec. blz_joins Rr En W C"
			(named (foldr (λ (r rest) (if rest `(eori ,r ,rest) r)) #false (list end-row let-row do-row branch-row arm-row lift-row none-row block-row))))
		(theorem F blz_joinsAll ((Rr En W C X class) (hW "xSet W") (hC "xSet C")) "blz_shows (blz_inside Rr) En X -> X e. blz_joins Rr En W C"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blz_joinsRow o1 hW hC) (bi1i blz_showsAt))))))
		(theorem F pub blz_showsThen ((Rr En H R G Re W Rz class) (hH "xSet H") (hR "xSet R") (hG "xSet G") (hRe "xSet Re") (hW "xSet W") (hRz "xSet Rz"))
			#"blz_shows (blz_inside Rr) En (blz_is u1 H R G Re) /\ blz_shows Rr En (blz_is u1 H Re W Rz) -> blz_shows Rr En (blz_is u1 H R (blm_and G W) Rz)"
			'(Lmpd anr (Lsyl (blz_joinsStep hH hR hG hRe) (Lsyl (blz_joinsAll hW hRz) anl))))

		# --What is in 2 classes
		(def F pub blz_both ((V Z class) (dummy p set)) class #"{p | p e. V /\ p e. Z}")
		(theorem F blz_bothC ((V Z X class) (p set)) #"p = X -> ((p e. V /\ p e. Z) <-> (X e. V /\ X e. Z))" (proof (by congr)))
		(theorem F pub blz_bothOut ((V Z X class)) #"X e. blz_both V Z -> X e. V /\ X e. Z" (named '(!! sx_abE p v blz_bothC)))
		(theorem F pub blz_bothIn ((V Z X class) (hX "xSet X")) #"X e. V /\ X e. Z -> X e. blz_both V Z" (named '(ax_mp hX (!! sx_abI p v blz_bothC))))

		# --The items from R to Re are blocks; a program that has them is in V, and in Z if it is of the world of the Lisp's step
		(define world "blz_world U I T A O W Y C L p")
		(define (plain g v) (str "A. p (blz_has p " g " -> p e. " v ")"))
		(define (whole g z) (str "A. p ((" world #" /\ blz_has p " g ") -> p e. " z ")"))
		(define (tells-row r re g v z) (str "blz_shows Rr En (blz_is u1 H " r " " g " " re #") /\ (" (plain g v) #" /\ " (whole g z) ")"))
		(define (tells rr r re v z) (str "blz_tells " rr " En U I T A O W Y C L H " r " " re " " v " " z))
		(define row (tells-row "R" "Re" "g" "V" "Z"))
		(def F pub blz_tells ((Rr En U I T A O W Y C L H R Re V Z class) (dummy g p set)) wff (str "E. g (" row ")"))
		(theorem F blz_tellsOut ((Rr En U I T A O W Y C L H R Re V Z class) (bound g p set)) (str (tells "Rr" "R" "Re" "V" "Z") " -> E. g (" row ")") 'Lid)
		(theorem F blz_tellsC ((Rr En U I T A O W Y C L H R Re V Z G class) (g set) (bound p set))
			(str "g = G -> ((" row ") <-> (" (tells-row "R" "Re" "G" "V" "Z") "))") (proof (by congr)))
		(theorem F blz_tellsOf ((Rr En U I T A O W Y C L H R Re V Z G class) (bound p set) (hG "xSet G")) (str (tells-row "R" "Re" "G" "V" "Z") " -> " (tells "Rr" "R" "Re" "V" "Z"))
			(named `(!! opsUse g (La1i hG) ,(ex '(g) `(mpbird (Lsyl (!! blz_tellsC p) ,(at 1 1)) ,(up 1))))))
		(theorem F pub blz_tellsLift ((Rr En U I T A O W Y C L H F R K J Re V Z class) (hH "xSet H") (hF "xSet F") (hR "xSet R") (hK "xSet K") (hJ "xSet J") (hRe "xSet Re"))
			#"blz_tells Rr En U I T A O W Y C L K J Re V Z /\ (pr (pr H (pr F R)) (pr K J) e. Rr /\ blt_opens F) -> blz_tells Rr En U I T A O W Y C L H (pr F R) Re V Z"
			(named `(Lmpd (Lsyl (!! blz_tellsOut g p) anl) (!! opsElim g (exp (Lsyl (!! blz_tellsOf p xSetS) (iand
				(Lsyl (blz_showsLift hH hF xSetS hR hRe ,one hK hJ) (iand ,(on 'anr 'anl) (iand ,(on 'anl 'anr 'anl) (Lsyl blz_doesOpen ,(on 'anl 'anr 'anr)))))
				,(on 'anr 'anr))))))))
		# each program is in both classes: LEFT and RIGHT have the facts on the 2 parts, HAS that it has the blocks, and WITH adds the world to that
		(define (in-both left right has with) `(sylc (!! al2imi p (exp (exp (Lsyl (blz_bothIn xSetS) (iand
			(Lmpd ,(with `(Lsyl blz_hasLeft ,has)) ,(on 'anl 'anl)) (Lmpd ,(with `(Lsyl blz_hasRight ,has)) ,(on 'anl 'anr))))))) ,left ,right))
		(theorem F pub blz_tellsThen ((Rr En U I T A O W Y C L H R Re Rz V Z Va Za class) (hH "xSet H") (hR "xSet R") (hRe "xSet Re") (hRz "xSet Rz"))
			(str (tells "(blz_inside Rr)" "R" "Re" "V" "Z") #" /\ " (tells "Rr" "Re" "Rz" "Va" "Za") " -> " (tells "Rr" "R" "Rz" "(blz_both V Va)" "(blz_both Z Za)"))
			(named `(Lmpd (Lsyl (!! blz_tellsOut g p) anr) (Lmpd (Lsyl (!! blz_tellsOut u p) anl) (!! opsElim u (exp (!! opsElim g (exp
				(Lsyl (!! blz_tellsOf p (blz_andSet xSetS xSetS)) (iand (Lsyl (blz_showsThen hH hR xSetS hRe xSetS hRz) (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl)))
					(iand ,(in-both (on 'anl 'anr 'anr 'anl) (on 'anr 'anr 'anl) 'anr (λ (x) x))
						,(in-both (on 'anl 'anr 'anr 'anr) (on 'anr 'anr 'anr) (on 'anr 'anr) (λ (x) `(iand ,(on 'anr 'anl) ,x))))))))))))))
	))
