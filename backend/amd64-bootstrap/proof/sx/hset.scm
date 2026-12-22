# The maps of an image are sets
(define-library (backend amd64-bootstrap proof sx hset)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (backend amd64-bootstrap proof sx tyof) F) backend/amd64-bootstrap/proof/sx/tyof:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (backend amd64-bootstrap proof bottom) F) backend/amd64-bootstrap/proof/bottom:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/hset"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/tyof:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F backend/amd64-bootstrap/proof/bottom:F)
		(define (s . l) (string-concatenate l))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(theorem F local abs_hsCg ((A B class)) #"A = B -> (xSet A <-> xSet B)" '(:steps (by congr)))
		(theorem F local abs_hsTy ((T class)) #"xSet (sxd_ty T)" '(ax_mp sxd_trSet Lid))
		# abp_setSet, under its sets as premises
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define tp '(Lsyl (bi1i xOp) (Lsyl anl (Lsyl anr anl))))
		(theorem F local abs_hsSet ((G A V class) (bound g k q a b s t x set)) #"xSet G -> xSet (pr A V) -> xSet (yb_set G A V)"
			`(exp @ !! opsUse g anl @ !! opsUse k (Lsyl anr anl) @ !! opsUse q (La1i (!! insertExists q)) @
				Lsyl (!! bsSep s t) @ !! iald t @ exp @ mpbird (Lsyl (! insertAt g k q t) ,(at 4 3)) @
				Lmpd (Lsyl (bi1i (!! relationBit a b)) ,(at 4 4)) @ Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd (Lsyl anr anr) @ eord
				(exp @ orrd @ Lsyl (bi1i mSetEq) @ mEqTrd ,tp @ mEqTrd (sylc xPairEq (Lsyl anl anr) (Lsyl anr anr))
					(opsSym ,(at 6 2)))
				(exp @ orld @ Lsyl (bi1i mMember) @ Lsyl (!! eex x @ mpbid (Lsyl xClel @ Lsyl (bi1i mSetEq) anl) anr) @
					Lsyl (bi1i (!! df_clel x)) @ sylc xElL (opsSym ,tp) @ sylc xElR (opsSym ,(at 6 1)) (Lsyl anr anr))))
		(theorem F local abs_tbEtaCg ((X Y class)) #"X = Y -> (X = sx_tbind (sx_arg1 X) (sx_arg2 X) <-> Y = sx_tbind (sx_arg1 Y) (sx_arg2 Y))"
			'(Teqeqd Lid (sylc sx_tbind_eq (Lsyl sxx_arg1Eq Lid) (Lsyl sxx_arg2Eq Lid))))
		(define refl '(La1i mEqId))
		(theorem F local abs_tbEta ((I class)) #"I e. sxt_TBind -> I = sx_tbind (sx_arg1 I) (sx_arg2 I)"
			(lets ((abI '(!! sx_abI w u abs_tbEtaCg)) (abE '(!! sx_abE w u abs_tbEtaCg))
					(hb `(exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_tbind_set))) ,(sym '(sylc sx_tbind_eq (La1i sx_arg1Node) (La1i sx_arg2Node)))))))
				`(Lsyl ,abE (Lsyl (!! sx_isTBindInd a b ,hb) sx_isTBind_elE))))
		(theorem F local abs_hsOfEq ((A B class)) #"A = B -> abs_tyOf A = abs_tyOf B" '(:steps (by congr)))
		(theorem F local abs_hsC ((H T class))
			#"H e. sxt_TBind -> sx_isList sxt_TBind T -> xSet (abs_tyOf T) -> xSet (abs_tyOf (sx_Cons H T))"
			(lets ((inv `(Lsyl sx_isTBindInv (Lsyl sx_isTBind_elE ,(h 1 3))))
					(nX `(Lsyl anl (Lsyl anr ,inv))) (tT `(Lsyl anr (Lsyl anr ,inv)))
					(e1 (tr `(Lsyl abs_hsOfEq (sylc sx_Cons_eq (Lsyl abs_tbEta ,(h 1 3)) ,refl)) (mp* 'abs_tyCons nX tT (h 2 3))))
					(st `(Lmpd (La1i (xSetP sxd_natvSet abs_hsTy)) (Lmpd ,(h 3 3) (La1i (!! abs_hsSet g k q a b s t x))))))
				`(exp (exp (mpbird (Lsyl abs_hsCg ,e1) ,st)))))
		(theorem F local abs_hsN () #"xSet (abs_tyOf sx_Nil)" (quote (ax_mp tru (mpbird (Lsyl abs_hsCg (La1i abs_tyNil)) (La1i (xSetN pZeroNat))))))
		(theorem F local abs_hsPsiCg ((X Y class)) #"X = Y -> (xSet (abs_tyOf X) <-> xSet (abs_tyOf Y))" '(:steps (by congr)))
		(theorem F pub abs_tySet ((E class)) #"sx_isList sxt_TBind E -> xSet (abs_tyOf E)"
			(lets ((abI '(!! sx_abI p1 q1 abs_hsPsiCg)) (ihE '(!! sx_abE p1 q1 abs_hsPsiCg))
					(hn `(ax_mp abs_hsN (ax_mp sx_Nil_set ,abI)))
					(hc `(exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) (Lmpd (Lsyl ,ihE (Lsyl sx_elOf anr)) (Lmpd (Lsyl anr anl) (Lmpd (Lsyl sx_elOf (Lsyl anl anl)) (La1i abs_hsC)))))))))
				`(Lsyl ,ihE (!! sx_isListInd x l ,hn ,hc))))
		# a class below a set is a set
		(theorem F local abs_hsSub ((A class) (x set) (bound s z set)) #"A. z (z ec. A -> z es. x) -> ws_isSet A"
			'(Lmpd (La1i (! separate x s z #"z ec. A")) @ !! eximd s @ Lcom12 @ syl6 (bi2i (!! df_cleq z)) @ !! al2imi z
				@ exp @ syl5bb mMember @ bitrd anl (ibid (La1i anr) (exp @ iand (Lmpd anr (Lsyl anr anl)) anr))))
		(theorem F local abs_hsAl ((bound z set) (a (wff z)) (b (wff z)) (q (wff z))) #"A. z (a -> q) -> A. z (b <-> q) -> A. z (a -> b)"
			'(!! al2imi z (exp (exp (mpbird anlr (Lmpd anr anll))))))
		# the image of a set under a function is a set: a class all of whose members come from it
		(theorem F local abs_hsExl ((bound x set) (G Q wff) (P (wff x)) (h #"G -> P -> Q")) #"G -> E. x P -> Q"
			(quote (exp (Lsyl (!! eex x Lid) (Lmpd anr (Lsyl (!! eximd x h) anl))))))
		(theorem F local abs_hsRep1 ((A class) (bound u z t set) (Q (wff z))) #"A. z (z ec. A -> Q) -> E. u A. z (z es. u <-> Q) -> ws_isSet A"
			'(exp (Lmpd anr (Lsyl (!! abs_hsExl u (syl6 (!! abs_hsSub t z) (Lmpd Lid (La1i (!! abs_hsAl z))))) anl))))
		(theorem F local abs_hsRep ((A class) (m set) (bound x y z t set) (P (wff y z)))
			#"A. y E. x A. z (P -> z =s x) -> A. z (z ec. A -> E. y (y es. m /\ P)) -> ws_isSet A"
			'(exp (Lmpd (Lsyl (! ax_rep x y z m _) anl) (Lsyl (!! abs_hsRep1 x z t) anr))))
		(theorem F local abs_hsEl ((X class)) #"ws_isSet (sxd_elems X)" 'sxd_spSet)
		(define (eqv h) `(Lsyl (bi2i mSetEq) ,h))
		(define refl '(La1i mEqId))
		# the block of a number: its word, from the blocks before it
		(define (wd k) (s "x_addr (pAdd (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))) (natv (list_len (ab_blocks (list_take B " k ") sx_noLabel))))"))
		(define (pb y z c h k) (s "(" y " = pr " c " " h " /\\ ((sx_isNat " k " /\\ natv " k " = " c ") /\\ " z " = pr " c " (" (wd k) ")))"))
		(define (pf y z c h k) (s "E. " c " E. " h " E. " k " " (pb y z c h k)))
		(theorem F local abs_hsWdCg ((B K1 K2 class)) (s "K1 = K2 -> " (wd "K1") " = " (wd "K2")) '(:steps (by congr)))
		(define (eY p) `(Lsyl anl ,p))
		(define (isN p) `(Lsyl anl (Lsyl anl (Lsyl anr ,p))))
		(define (nv p) `(Lsyl anr (Lsyl anl (Lsyl anr ,p))))
		(define (zz p) `(Lsyl anr (Lsyl anr ,p)))
		(theorem F local abs_hsU0 ((B class) (y z w c1 h1 k1 c2 h2 k2 set))
			(s (pb "y" "z" "c1" "h1" "k1") " -> " (pb "y" "w" "c2" "h2" "k2") " -> z = w")
			(lets ((p1 (h 1 2)) (p2 (h 2 2))
					(e (tr (sym (eY p1)) (eY p2)))
					(c12 (eqv `(Lsyl anl (Lsyl xInj ,e))))
					(nn (tr (nv p1) c12 (sym (nv p2))))
					(k12 (mp* 'natvInj (isN p1) (isN p2) nn)))
				`(exp ,(tr (zz p1) `(sylc xPairEq ,c12 (Lsyl abs_hsWdCg ,k12)) (sym (zz p2))))))
		(theorem F local abs_hsU1 ((B class) (y z w set) (bound c h k c2 h2 k2 set))
			(s (pf "y" "z" "c" "h" "k") " -> " (pf "y" "w" "c2" "h2" "k2") " -> z = w")
			(lets ((s1 `(!! abs_hsExl c2 (!! abs_hsExl h2 (!! abs_hsExl k2 abs_hsU0)))))
				`(Lcom12 (!! abs_hsExl c (!! abs_hsExl h (!! abs_hsExl k (Lcom12 ,s1)))))))
		(theorem F local abs_hsNCg ((A B class)) #"A = B -> (sx_isNat A <-> sx_isNat B)" (quote (:steps (by congr))))
		(theorem F local abs_hsPbCg ((B class) (y z c h k c2 h2 k2 set))
			(s "c2 = c /\\ (h2 = h /\\ k2 = k) -> (" (pb "y" "z" "c2" "h2" "k2") " <-> " (pb "y" "z" "c" "h" "k") ")") '(:steps (by congr)))
		(theorem F local abs_hsAlp ((B class) (y z set) (bound c h k c2 h2 k2 set))
			(s (pf "y" "z" "c" "h" "k") " -> " (pf "y" "z" "c2" "h2" "k2"))
			(lets ((e (λ (p) (eqv p)))
					(z3 `(mpbird (Lmpd (iand ,(e '(Lsyl anl (Lsyl anr anr))) (iand ,(e '(Lsyl anl anr)) ,(e 'anl))) (La1i abs_hsPbCg)) (Lsyl anr (Lsyl anr anr)))))
				`(!! eex c @ !! eex h @ !! eex k @ !! put c2 @ exp @ !! put h2 @ exp @ !! put k2 @ exp ,z3)))
		(theorem F local abs_hsU2 ((B class) (y z w set) (bound c h k c2 h2 k2 set))
			(s (pf "y" "z" "c" "h" "k") " -> " (pf "y" "w" "c" "h" "k") " -> z = w")
			'(exp (Lmpd (Lsyl (!! abs_hsAlp c h k c2 h2 k2) anr) (Lsyl (!! abs_hsU1 c h k c2 h2 k2) anl))))
		(theorem F local abs_hsPfCg ((B class) (y v w set) (bound c h k set)) (s "v = w -> (" (pf "y" "v" "c" "h" "k") " <-> " (pf "y" "w" "c" "h" "k") ")") '(:steps (by congr)))
		(define (pn y z) (pf y z "n1" "n2" "n3"))
		# each name has at most 1 word, so the images of the blocks are functional
		(theorem F local abs_hsFn ((B class) (y set) (bound x w v n1 n2 n3 m1 m2 m3 set)) (s "E. x A. w (" (pn "y" "w") " -> w =s x)")
			(lets ((wv `(Lmpd anll (Lsyl (!! abs_hsU2 n1 n2 n3 m1 m2 m3) anr)))
					(f1 `(Lsyl (bi1i mSetEq) ,(tr wv (sym (eqv 'anlr)))))
					(hc1 `(!! eex v (Lmpd (La1i (! ax_6 x v)) (!! eximd x (exp (!! iald w (exp ,f1)))))))
					(aI `(Lsyl (!! put v (exp (mpbird (Lsyl (!! abs_hsPfCg n1 n2 n3) ,(eqv 'anl)) anr))) anr))
					(hc2 `(Lmpd (La1i (! ax_6 x y)) (!! eximd x (exp (!! iald w (exp (sylc absurd anll ,aI))))))))
				`(cases ,hc1 ,hc2)))
		(theorem F local abs_hsAn ((G p E Q wff) (h #"G /\ p -> E -> Q")) #"G -> p /\ E -> Q"
			'(exp (Lmpd (Lsyl anr anr) (Lsyl h (iand anl (Lsyl anl anr))))))
		(define (up1 p) `(Lsyl ,p anl))
		(define (up3 p) `(Lsyl ,(up1 p) (Lsyl anr (Lsyl anr anr))))
		# a block's number and its elements entry are in the layout: the entry is in the image of the elements
		(theorem F local abs_hsCov ((B class) (m set) (bound w y a b k h n1 n2 n3 set))
			(s "m = sxd_elems B -> A. w (w ec. abs_Lof B -> E. y (y es. m /\\ " (pn "y" "w") "))")
			(lets ((g1 '(Lsyl anl (Lsyl anl anl))) (zp '(Lsyl anr anl))
					(nN '(Lsyl anl (Lsyl anl anr))) (nV '(Lsyl anr (Lsyl anl anr))) (mem '(Lsyl anl (Lsyl anr anr))) (bw '(Lsyl anr (Lsyl anr anr)))
					(ym `(mpbird (syl5bb (bicom mMember) (Lsyl bCEval ,(up1 g1))) (Lsyl anr anr)))
					(wp (tr `(Lsyl (bi1i xOp) ,zp) `(sylc xPairEq ,refl ,bw)))
					(pa `(iand (Lsyl (Lsyl anl anr) (Lsyl anr (Lsyl anr anr))) (iand (iand ,(up3 nN) ,(up3 nV)) ,(up3 wp))))
					(z `(mpbird (Lmpd (iand ,(eqv '(Lsyl anl (Lsyl anr anr))) (iand ,(eqv '(Lsyl anl anr)) ,(eqv 'anl))) (La1i abs_hsPbCg)) ,pa))
					(pf `(!! put n1 @ exp @ !! put n2 @ exp @ !! put n3 @ exp ,z))
					(inn `(Lmpd (Lsyl (bi1i (!! df_clel y)) ,mem) (!! eximd y (exp (iand ,ym ,pf)))))
					(xp `(!! abs_hsAn (!! abs_hsExl k (!! abs_hsExl h (exp ,inn)))))
					(hh `(Lmpd (Lsyl (bi1i (!! relationBit a b)) anr) (!! abs_hsExl a (!! abs_hsExl b ,xp)))))
				`(!! ialda w ,hh)))
		(theorem F pub abs_lofSet ((B class)) #"sx_isList sxt_BBlock B -> xSet (abs_Lof B)"
			(lets ((cov `(Lsyl (!! abs_hsCov w y a b k h n1 n2 n3) anr))
					(fun `(La1i (!! ax_gen y (!! abs_hsFn x w v n1 n2 n3 m1 m2 m3)))))
				`(!! opsUse m (La1i abs_hsEl) (Lmpd ,cov (Lmpd ,fun (La1i (!! abs_hsRep x y w t)))))))
		# the elements of a list of sites, as for the blocks
		(theorem F local abs_hsKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxd_consK (ws_pr A D) = sxd_cons A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc sxd_consEq anl anr)) anl anr (sylc sxd_consSet anl anr))))
		(theorem F local abs_hsKs ((bound a d set)) #"ws_isSet (sxb_ap sxd_consK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc abs_hsKAt Lid (La1i ws_setSet))) (sylc sxd_consSet Lid (La1i ws_setSet))))
		(theorem F local abs_hsIdAt ((X class)) #"ws_isSet X -> sxb_ap sxd_idE X = X" (with-dummies (x) '(sylc (sxb_apFn Lid) Lid Lid)))
		(theorem F local abs_hsIdS ((bound a set)) #"ws_isSet (sxb_ap sxd_idE a)" '(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom abs_hsIdAt) Lid)))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (trd . l) (trl l))
		(theorem F local abs_hsElCons ((H L class)) #"sx_isSite H -> sx_isList sxt_Site L -> sxd_elems (sx_Cons H L) = sxd_cons H (sxd_elems L)"
			`(exp ,(trd `(Lmpd anr (Lmpd (Lsyl sx_isSite_el anl) (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet))
							(La1i (!! sxb_lstCons i y z b a c d (La1i abs_hsIdS) abs_hsKs sx_nilSet))))))
					`(sylc abs_hsKAt (sylc sxb_setEq (Lsyl Teqcom (Lsyl abs_hsIdAt (Lsyl sx_indSet anl))) (Lsyl sx_indSet anl)) (La1i sxd_spSet))
					`(sylc sxd_consEq (Lsyl abs_hsIdAt (Lsyl sx_indSet anl)) ,refl))))
		# an append at any 1st list: a sized one whose head is not Nil is a Cons of its 1st argument, else the 2nd list
		(define (stp x) (s "ws_if (sx_sized (ws_fst " x ")) (ws_if (sx_head (ws_fst " x ") = sym_Nil) (ws_snd " x ") (sx_Cons (sx_arg1 (ws_fst " x ")) (rec_app list_append__rc_G (ws_pr (sx_arg2 (ws_fst " x ")) (ws_snd " x "))))) mz"))
		(theorem F local abs_hsStFst ((A R class))
			(s "ws_fst (ws_pr A R) = A /\\ ws_snd (ws_pr A R) = R -> " (stp "(ws_pr A R)") " = ws_if (sx_sized A) (ws_if (sx_head A = sym_Nil) R (sx_Cons (sx_arg1 A) (rec_app list_append__rc_G (ws_pr (sx_arg2 A) R)))) mz")
			'(:steps (by congr)))
		(theorem F local abs_hsApp ((A R class))
			#"ws_isSet A -> ws_isSet R -> list_append A R = ws_if (sx_sized A) (ws_if (sx_head A = sym_Nil) R (sx_Cons (sx_arg1 A) (list_append (sx_arg2 A) R))) mz"
			`(exp ,(tr '(sylc list_append_eq anl anr) '(Lsyl abs_hsStFst (iand (La1i ws_fstPr) (La1i ws_sndPr))))))
		(define (ap a r) (s "list_append " a " " r))
		(define (kst a r) (s "ws_if (sx_sized " a ") (ws_if (sx_head " a " = sym_Nil) " r " (sx_Cons (sx_arg1 " a ") (list_append (sx_arg2 " a ") " r "))) mz"))
		(theorem F local abs_hsK1 ((A R class)) #"ws_isSet A -> ws_isSet R -> ~ sx_sized A -> list_append A R = mz"
			`(exp (exp ,(tr (mp* 'abs_hsApp (h 1 3) (h 2 3)) `(Lsyl ws_ifF ,(h 3 3))))))
		(theorem F local abs_hsK2 ((A R class)) #"ws_isSet A -> ws_isSet R -> sx_sized A -> sx_head A = sym_Nil -> list_append A R = R"
			`(exp (exp (exp ,(tr (mp* 'abs_hsApp (h 1 4) (h 2 4)) `(Lsyl ws_ifT ,(h 3 4)) `(Lsyl ws_ifT ,(h 4 4)))))))
		(theorem F local abs_hsK3 ((A R class)) #"ws_isSet A -> ws_isSet R -> sx_sized A -> ~ sx_head A = sym_Nil -> list_append A R = sx_Cons (sx_arg1 A) (list_append (sx_arg2 A) R)"
			`(exp (exp (exp ,(tr (mp* 'abs_hsApp (h 1 4) (h 2 4)) `(Lsyl ws_ifT ,(h 3 4)) `(Lsyl ws_ifF ,(h 4 4)))))))
		(theorem F local abs_hsInCg ((A B C class)) #"A = B -> (C e. A <-> C e. B)" '(:steps (by congr)))
		(theorem F local abs_hsEiCg ((M class) (s i j set)) #"i = j -> (pr i s e. M <-> pr j s e. M)" '(:steps (by congr)))
		# a bound variable renamed
		(theorem F local abs_hsAlI ((M class) (s set) (bound i j set)) #"E. j pr j s e. M -> E. i pr i s e. M"
			`(!! eex j @ !! put i @ exp @ mpbird (Lsyl abs_hsEiCg ,(eqv 'anl)) anr))
		# the head of a list of sites is at 0
		(theorem F local abs_hsCL1 ((H T class) (s set) (bound i i0 j set))
			#"sx_isSite H -> sx_isList sxt_Site T -> H = s -> E. i pr i s e. sxd_elems (sx_Cons H T)"
			(lets ((c3 (λ (p) `(Lsyl ,p (Lsyl anl anr))))
					(e (c3 (mp* 'abs_hsElCons '(Lsyl anl anl) '(Lsyl anr anl))))
					(iz (tr (eqv 'anl) '(Lsyl anr anr)))
					(sH (sym (c3 'anr)))
					(w `(mpbird (Lsyl abs_hsInCg ,e) (mpbird (La1i (!! sxd_consAt j)) (orld (iand ,iz ,sH))))))
				`(exp (exp (!! opsUse i0 (La1i (xSetN pZeroNat)) (!! put i (exp ,w)))))))
		# a later one is at the successor of its place in the tail
		(theorem F local abs_hsCL2pt ((H T class) (s i set) (bound j j2 j3 set))
			#"sx_isSite H -> sx_isList sxt_Site T -> pr i s e. sxd_elems T -> E. j pr j s e. sxd_elems (sx_Cons H T)"
			(lets ((c3 (λ (p) `(Lsyl ,p (Lsyl anl anr))))
					(e (c3 (mp* 'abs_hsElCons '(Lsyl anl anl) '(Lsyl anr anl))))
					(jj (tr (eqv 'anl) `(Lsyl mSuccBridge (Lsyl anr anr))))
					(jm (tr `(Lsyl ,jj anr) (sym `(Lsyl Tsuceq ,(eqv 'anl)))))
					(mi `(mpbird (Lsyl abs_hsEiCg ,(eqv 'anl)) (Lsyl ,(c3 'anr) anr)))
					(w `(mpbird (Lsyl abs_hsInCg ,e) (mpbird (La1i (!! sxd_consAt j3)) (orrd (!! put j3 (exp (iand ,jm ,mi))))))))
				`(exp (exp (!! opsUseSucc j2 (!! put j (exp ,w)))))))
		(theorem F local abs_hsCL2 ((H T class) (s set) (bound i j j2 j3 set))
			#"sx_isSite H -> sx_isList sxt_Site T -> E. i pr i s e. sxd_elems T -> E. j pr j s e. sxd_elems (sx_Cons H T)"
			`(exp (!! abs_hsExl i ,(mp* '(!! abs_hsCL2pt j j2 j3) 'anl 'anr))))
		(theorem F local abs_hsA2Set ((X class)) #"ws_isSet X -> ws_isSet (sx_arg2 X)" '(Lsyl sxx_fstSet (Lsyl sxx_sndSet sxx_sndSet)))
	))
