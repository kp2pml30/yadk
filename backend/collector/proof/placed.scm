# The environment of the jump to the block of `cg_save`: the names of `cg_full` with their values, and the types
(define-library (backend collector proof placed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof text) numeral)
		(only (backend object proof simtac) V nat mps congr)
		(only (backend collector proof kept) all)
		(only (backend collector proof output) tr sym)
		(only (backend collector proof walktac) bv64)
		(only (backend collector proof fullrun) show tb)
		(prefix (only (backend collector proof lowered) F) backend/collector/proof/lowered:)
		(prefix (only (backend collector proof fullrun) F) backend/collector/proof/fullrun:)
		(prefix (only (backend collector proof opening) F) backend/collector/proof/opening:))
	(export F given count aimed types1 types2 is-nat lit)
	(begin
		(define F (unit "backend/collector/proof/placed"))
		(import-unit F backend/collector/proof/lowered:F)
		(import-unit F backend/collector/proof/fullrun:F)
		(import-unit F backend/collector/proof/opening:F)
		(define str string-append)
		(define VV (pS V V))
		(define word-set `(pS ,bv64 ,V))
		(define (n k) (show (tb k)))
		(define (sx k) (show (numeral k)))
		(define (join-in s p) `(Lsyl (bi2i (!! cgx_joinAt j ,V ,s)) ,p))
		(define (join-of s p) `(Lsyl (bi1i (!! cgx_joinAt j ,V ,s)) ,p))

		(def F cgx_calls ((G E F0 VS S class)) wff (str
			#"((sx_isList sxt_Nat E /\ sx_isList sxt_Nat F0) /\ (cgop_users (sxd_nats E) /\ cgop_users (sxd_nats F0))) /\ "
			#"((yb_argsOk G (sxd_from1 (sxd_from1 (sxd_nats E))) /\ (sx_isList sxt_OTy VS /\ "
				"yb_types (yo_newArgs G (sxd_from1 (sxd_from1 (sxd_nats E))) mz) = sxd_from1 (yod_ty (sx_Cons sx_oAny VS)))) /\\ "
			#"(yb_argsOk G (sxd_from1 (sxd_nats F0)) /\ (sx_isList sxt_OTy S /\ yb_types (yb_args G (sxd_from1 (sxd_nats F0))) = sxd_from1 (yod_ty S))))"))
		(def F cgx_counted ((T X W class)) wff
			(str #"(sx_isNat X /\ (~ natv X = mz /\ paLT (natv X) " (n 4082) #")) /\ (yb_at T (natv X) (yb_bv u40) W /\ yb_bits u40 W)"))
		(define (code s) (str "(yb_code (sxd_from1 (sxd_ty (cg_code " s "))))"))
		(def F cgx_aimed ((U S1 C1 S2 C2 class)) wff
			(str "(yb_at U " (n 4082) " " (code "S1") #" C1 /\ yb_bits u40 C1) /\ (yb_at U " (n 4083) " " (code "S2") #" C2 /\ yb_bits u40 C2)"))
		(define (front a b c m) (str "sxd_from1 (sxd_cons " a " (sxd_cons " b " (sxd_cons " c " " m ")))"))
		(define tail "(sxd_cons (pr (yb_bv u40) K) (sxd_cons (pr (yb_code S1) C1) (sxd_cons (pr (yb_code S2) C2) mz)))")
		(def F cgx_env ((P Q R N V M W K S1 C1 S2 C2 class)) class
			(front "(pr (yb_bv u40) P)" "(pr (yb_bv u40) Q)" "(pr (yb_bv u40) R)" (str "(cgx_join N V (cgx_join M W " tail "))")))

		# -- The names from 1 to 4081 are in both environments

		(def F cgx_fine ((K class)) wff (str #"~ K = mz /\ paLT K " (n 4082)))
		(def F cgx_fines ((M class) (dummy i k set)) wff "A. i A. k (pr i k e. M -> cgx_fine k)")
		(def F cgx_moves ((T U class) (dummy k w set)) wff "A. k A. w (cgx_fine k -> pr k w e. T -> pr k w e. U)")
		(define F (congr-lemmas F '((cgx_fine 1 #t) (cgx_counted 3 #t))))
		(theorem F cgx_finesAt1 ((M class) (bound i k set)) "cgx_fines M -> pr i k e. M -> cgx_fine k" '(Lsyl (!! eal k) (!! eal i)))
		(theorem F cgx_finesAt ((M class) (i k set)) "cgx_fines M -> pr i k e. M -> cgx_fine k"
			(named (of-names `((i1 ,V) (k1 ,V)) '(imp (cgx_fines M) (imp (wcel (pr i1 k1) M) (cgx_fine k1))) '(!! cgx_finesAt1 i1 k1))))
		(theorem F cgx_movesAt1 ((T U class) (bound k w set)) "cgx_moves T U -> cgx_fine k -> pr k w e. T -> pr k w e. U" '(Lsyl (!! eal w) (!! eal k)))
		(theorem F cgx_movesAt ((T U class) (k w set)) "cgx_moves T U -> cgx_fine k -> pr k w e. T -> pr k w e. U"
			(named (of-names `((k1 ,V) (w1 ,V)) '(imp (cgx_moves T U) (imp (cgx_fine k1) (imp (wcel (pr k1 w1) T) (wcel (pr k1 w1) U)))) '(!! cgx_movesAt1 k1 w1))))
		(theorem F cgx_movesC ((T U K W class) (hK #"xSet K") (hW #"xSet W")) "cgx_moves T U -> cgx_fine K -> pr K W e. T -> pr K W e. U"
			(of-names '((k hK) (w hW)) '(imp (cgx_moves T U) (imp (cgx_fine k) (imp (wcel (pr k w) T) (wcel (pr k w) U)))) 'cgx_movesAt))
		(theorem F cgx_no83 () (str "T. -> ~ paLT " (n 4083) " " (n 4082)) (proof (by lia)))
		(define (not-at k no) `(mtd ,no (exp (mpbid (Lsyl congr_paLT (iand anr ,same)) anl))))
		(theorem F cgx_not82 ((K class)) (str "paLT K " (n 4082) " -> ~ K = " (n 4082)) (not-at 4082 `(La1i (ax_mp ,(bkM-nat 4082) ordIrrefl))))
		(theorem F cgx_not83 ((K class)) (str "paLT K " (n 4082) " -> ~ K = " (n 4083)) (not-at 4083 '(La1i (ax_mp tru cgx_no83))))
		(theorem F cgx_fineName ((x k set)) #"cgop_user x /\ k = ms (ms x) -> cgx_fine k"
			`(iand (mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i (obl_msNeC obl_msSet))) (mpbird ,(congr 'congr_paLT 'anr same) (Lsyl cgop_up2 anl))))
		(theorem F cgx_fineOther ((K class)) (str "cgx_fine K -> ~ K = " (n 4082) #" /\ ~ K = " (n 4083)) '(iand (Lsyl cgx_not82 anr) (Lsyl cgx_not83 anr)))
		(theorem F cgx_keptAt ((T U class) (bound k w set)) #"cgx_kept T U /\ cgx_fine k -> (pr k w e. T <-> pr k w e. U)"
			'(Lmpd (iand (Lsyl anl anr) (Lsyl cgx_fineOther anr)) (Lsyl (Lsyl (!! eal w) (!! eal k)) anl)))
		(theorem F cgx_keptMoves ((T U class)) "cgx_kept T U -> cgx_moves T U" (named (all '(k w) '(exp (Lsyl bi1 (!! cgx_keptAt k w))))))
		(theorem F cgx_keptBack ((T U class)) "cgx_kept T U -> cgx_moves U T" (named (all '(k w) '(exp (Lsyl bi2 (!! cgx_keptAt k w))))))
		(theorem F cgx_argsMove ((T U M class) (i v set) (bound x set)) #"cgx_fines M /\ cgx_moves T U -> pr i v e. yb_args T M -> pr i v e. yb_args U M"
			`(exp (Lmpd (Lsyl (bi1i (!! obl_argsAt x ,V ,V)) anr) (!! opsElim x (exp (Lsyl (bi2i (!! obl_argsAt x ,V ,V)) (Lsyl (!! iex x) (iand anrl
				,(mps 'cgx_movesAt (pth (up 2) 'anr) `(sylc cgx_finesAt ,(pth (up 2) 'anl) anrl) 'anrr)))))))))
		(theorem F cgx_okMove ((T U M class) (bound v set)) #"(cgx_fines M /\ cgx_moves T U) /\ yb_argsOk T M -> yb_argsOk U M"
			(named `(iand
				,(all '(i x) `(exp (Lmpd (sylc (!! obl_okHas i x v) anlr anr) (!! eximd v (exp
					,(mps 'cgx_movesAt (pth (up 2) 'anl 'anr) `(sylc cgx_finesAt ,(pth (up 2) 'anl 'anl) anlr) 'anr))))))
				(Lsyl obl_okMap anr))))
		(theorem F cgx_carried ((T U M class)) #"cgx_kept T U /\ cgx_fines M -> yb_argsOk T M -> cgr_args U M (yb_args T M)"
			(named `(exp (iand (Lsyl (!! cgx_okMove v) (iand (Lsyl (iand anr (Lsyl cgx_keptMoves anl)) anl) anr))
				(Lsyl (Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(ibid
					(Lsyl (!! cgx_argsMove x) (iand anr (Lsyl cgx_keptBack anl))) (Lsyl (!! cgx_argsMove x) (iand anr (Lsyl cgx_keptMoves anl)))))) anl)))))
		(theorem F cgx_lowFine ((X class) (bound x set)) #"sx_isList sxt_Nat X /\ cgop_users (sxd_nats X) -> cgx_fines (sxd_nats (ol_xs X))"
			(named (all '(i k) `(exp (Lmpd (mpbid (Lsyl (!! eal k) (Lsyl (!! eal i) (Lsyl obl_xsUp (Lsyl anl anl)))) anr)
				(!! opsElim x (exp (Lsyl cgx_fineName (iand (sylc (!! cgop_usersAt i x) ,(pth (up 2) 'anr) anrl) anrr)))))))))

		# -- The arguments part by part

		(theorem F cgx_joinTo ((N A B C D class) (i v set) (bound j set)) #"obl_same A C /\ obl_same B D -> pr i v e. cgx_join N A B -> pr i v e. cgx_join N C D"
			`(exp (Lmpd ,(join-of V 'anr) (eord
				(exp ,(join-in V `(orld (mpbid (Lsyl (obl_sameAt ,V ,V) ,(pth (up 2) 'anl)) anr))))
				(!! opsElim j (exp ,(join-in V `(orrd (Lsyl (!! iex j) (iand anrl (mpbid (Lsyl (obl_sameAt ,V ,V) ,(pth (up 2) 'anr)) anrr)))))))))))
		(theorem F cgx_joinEq ((N A B C D class)) #"obl_same A C /\ obl_same B D -> cgx_join N A B = cgx_join N C D"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) '(ibid (!! cgx_joinTo j) (Lsyl (!! cgx_joinTo j) (iand (Lsyl obl_sameSym anl) (Lsyl obl_sameSym anr))))))))
		(define (side n0 d v) (str "((pNat " n0 #" /\ cgx_below " n0 " " d #") /\ cgr_args U " d " " v ")"))
		(theorem F cgx_envArgs ((U A B D H P Q R N V M W K S1 C1 S2 C2 class) (hA #"xSet A") (hB #"xSet B") (hP #"xSet P") (hQ #"xSet Q") (hR #"xSet R")
				(hK #"xSet K") (s1 #"xSet S1") (s2 #"xSet S2") (h1 #"xSet C1") (h2 #"xSet C2"))
			(str #"(abp_ybEnv U /\ ((pr u1 (pr (yb_bv u40) P) e. U /\ pr u2 (pr (yb_bv u40) Q) e. U) /\ (pr A (pr (yb_bv u40) R) e. U /\ pr B (pr (yb_bv u40) K) e. U))) /\ "
				"((pr " (n 4082) " (pr (yb_code S1) C1) e. U /\\ pr " (n 4083) #" (pr (yb_code S2) C2) e. U) /\ (" (side "N" "D" "V") #" /\ " (side "M" "H" "W") ")) -> "
				"cgr_args U (" (front "u1" "u2" "A" (str "(cgx_join N D (cgx_join M H (sxd_cons B (sxd_cons " (n 4082) " (sxd_cons " (n 4083) " mz)))))"))
				") (cgx_env P Q R N V M W K S1 C1 S2 C2)")
			(let* ((one (λ (name val has rest) (mps `(cgr_argsCons ,name ,val) `(iand ,(pth 'anl 'anl) ,has) rest)))
					(word (λ (h) (pS bv64 h))) (code-val (λ (s c) (pS (pS (num 1) s) c)))
					(joined (λ (which rest) (let ((it (pth 'anr 'anr which))) `(Lsyl cgx_argsJoin (iand ,(fst it) (iand ,(snd it) ,rest)))))))
				`(Lsyl cgr_argsFrom
					,(one (num 1) (word 'hP) (pth 'anl 'anr 'anl 'anl) (one (num 2) (word 'hQ) (pth 'anl 'anr 'anl 'anr) (one 'hA (word 'hR) (pth 'anl 'anr 'anr 'anl)
						(joined 'anl (joined 'anr (one 'hB (word 'hK) (pth 'anl 'anr 'anr 'anr) (one (num 4082) (code-val 's1 'h1) (pth 'anr 'anl 'anl)
							(one (num 4083) (code-val 's2 'h2) (pth 'anr 'anl 'anr) '(La1i cgr_argsNil))))))))))))

		# -- The lists of names

		(define (is-nat k) `(La1i ,(sxb-isnat k)))
		(define (cons-nat el rest) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,el) ,rest))
		(define nil-nat '(La1i sx_isList_Nil))
		(define (num-list ks) (foldr (λ (k rest) (cons-nat (is-nat k) rest)) nil-nat ks))
		(define (nats-cons el rest val eq) `(mEqTrd (sylc sxd_natsCons ,el ,rest) (sylc sxd_consEq ,val ,eq)))
		(define (lit k) `(La1i ,(sxb-natv k)))
		(define len (λ (x) (str "(natv (list_len (ol_xs " x ")))")))
		(theorem F cgx_lastNames ((B class)) (str "sx_isNat B -> sxd_nats (sx_Cons B (sx_Cons " (sx 4082) " (sx_Cons " (sx 4083) " sx_Nil))) = sxd_cons (natv B) (sxd_cons " (n 4082) " (sxd_cons " (n 4083) " mz))")
			(nats-cons 'Lid (num-list '(4082 4083)) same (nats-cons (is-nat 4082) (num-list '(4083)) (lit 4082) (nats-cons (is-nat 4083) nil-nat (lit 4083) '(La1i sxd_natsNil)))))
		# LIST behind another one, by the lemma JOIN and what the lists after it are
		(define (joined-as join tys eq) `(mpbid (Lsyl cgx_sameCg (iand ,same (Lsyl cgx_joinEq (iand (Lsyl obl_sameEq ,same) ,eq)))) (Lsyl ,join ,tys)))
		(theorem F cgx_namesAre ((A B E F0 class)) (str #"(sx_isNat A /\ sx_isNat B) /\ (sx_isList sxt_Nat E /\ sx_isList sxt_Nat F0) -> sxd_nats (cgx_names A B E F0) = "
				"sxd_cons u1 (sxd_cons u2 (sxd_cons (natv A) (cgx_join " (len "E") " (sxd_nats (ol_xs E)) (cgx_join " (len "F0") " (sxd_nats (ol_xs F0)) "
				"(sxd_cons (natv B) (sxd_cons " (n 4082) " (sxd_cons " (n 4083) " mz)))))))")
			(let* ((e `(Lsyl ol_xsTy ,(pth 'anr 'anl))) (f `(Lsyl ol_xsTy ,(pth 'anr 'anr))) (a (pth 'anl 'anl)) (b (pth 'anl 'anr))
					(last (cons-nat b (num-list '(4082 4083)))) (app (λ (x y) (mps 'list_appendTy x y '(La1i sxt_NatSized)))) (rest2 (app f last)) (rest1 (app e rest2)))
				(nats-cons (is-nat 1) (cons-nat (is-nat 2) (cons-nat a rest1)) (lit 1) (nats-cons (is-nat 2) (cons-nat a rest1) (lit 2)
					(tr `(sylc sxd_natsCons ,a ,rest1) `(Lsyl cgx_sameCons ,(joined-as 'cgx_natsJoin `(iand ,e ,rest2)
						(joined-as 'cgx_natsJoin `(iand ,f ,last) `(Lsyl obl_sameEq (Lsyl cgx_lastNames ,b))))))))))

		# -- The environment of the jump

		(define given #"(((obl_env L V G t p q /\ cgx_calls G E F0 VS S) /\ (cgx_counted t A R /\ cgx_counted t C K)) /\ ((abp_ybEnv u /\ cgx_kept t u) /\ cgx_aimed u (sx_Cons sx_oAny VS) C1 S C2))")
		(define env (pth 'anl 'anl 'anl))
		(define (calls . path) (apply pth (append (list 'anl 'anl 'anr) path)))
		(define (count which . path) (apply pth (append (list 'anl 'anr which) path)))
		(define kept (pth 'anr 'anl 'anr))
		(define (aimed . path) (apply pth (append (list 'anr 'anr) path)))
		(define (lows xs ok ty types) `(Lsyl cgx_lowered (iand (iand ,env ,xs) (iand ,ok (iand ,ty ,types)))))
		(define-values (types1 types2) (values (calls 'anr 'anl 'anr 'anl) (calls 'anr 'anr 'anr 'anl)))
		(define low1 (lows (calls 'anl 'anl 'anl) `(Lsyl cgx_okFrom ,(calls 'anr 'anl 'anl)) types1 `(Lsyl cgx_firstTypes ,(calls 'anr 'anl 'anr))))
		(define low2 (lows (calls 'anl 'anl 'anr) (calls 'anr 'anr 'anl) types2 (calls 'anr 'anr 'anr 'anr)))
		(define (lowered x s) (str "((yb_argsOk t (sxd_nats (ol_xs " x #"))) /\ obl_same (yb_types (yb_args t (sxd_nats (ol_xs " x ")))) (sxd_ty (ol_types " s #"))) /\ natv (list_len (ol_xs " x ")) = natv (list_len " s ")"))
		(theorem F cgx_low1 ((L V G A C E F0 VS S R K C1 C2 class) (t u p q set)) (str given " -> " (lowered "E" "VS")) low1)
		(theorem F cgx_low2 ((L V G A C E F0 VS S R K C1 C2 class) (t u p q set)) (str given " -> " (lowered "F0" "S")) low2)
		(define (values-of xs sized low which) `(iand (iand (Lsyl natvNat (sylc list_lenTy ,sized (La1i sxt_OTySized)))
				(mpbid ,(congr 'congr_cgx_below (snd low) same) (Lsyl anl (Lsyl cgx_natsLong (Lsyl ol_xsTy ,xs)))))
			,(mps 'cgx_carried `(iand ,kept (Lsyl cgx_lowFine (iand ,xs ,(calls 'anl 'anr which)))) (pth low 'anl 'anl))))
		(theorem F cgx_side1 ((L V G A C E F0 VS S R K C1 C2 class) (t u p q set)) (str given " -> (pNat (natv (list_len VS)) /\\ cgx_below (natv (list_len VS)) (sxd_nats (ol_xs E))) /\\ cgr_args u (sxd_nats (ol_xs E)) (yb_args t (sxd_nats (ol_xs E)))")
			(values-of (calls 'anl 'anl 'anl) types1 'cgx_low1 'anl))
		(theorem F cgx_side2 ((L V G A C E F0 VS S R K C1 C2 class) (t u p q set)) (str given " -> (pNat (natv (list_len S)) /\\ cgx_below (natv (list_len S)) (sxd_nats (ol_xs F0))) /\\ cgr_args u (sxd_nats (ol_xs F0)) (yb_args t (sxd_nats (ol_xs F0)))")
			(values-of (calls 'anl 'anl 'anr) types2 'cgx_low2 'anr))
		(theorem F pub cgx_placed ((L V G A C E F0 VS S R K C1 C2 class) (t u p q set) (hR #"xSet R") (hK #"xSet K") (h1 #"xSet C1") (h2 #"xSet C2"))
			(str given " -> cgr_args u (sxd_from1 (sxd_nats (cgx_names A C E F0))) (cgx_env p q R (natv (list_len VS)) (yb_args t (sxd_nats (ol_xs E))) "
				"(natv (list_len S)) (yb_args t (sxd_nats (ol_xs F0))) K (sxd_from1 (sxd_ty (cg_code (sx_Cons sx_oAny VS)))) C1 (sxd_from1 (sxd_ty (cg_code S))) C2)")
			(let* ((from-ty '(ax_mp sxd_trSet sxd_from1Set))
					(move (λ (k w fine has) (mps `(cgx_movesC ,k ,w) `(Lsyl cgx_keptMoves ,kept) fine has)))
					(own (λ (k side) (move (num k) word-set `(La1i (iani ,(ne k 0) (ax_mp tru ,(if (= k 1) 'cgop_own1 'cgop_own2)))) (pth env 'anr side))))
					(counted (λ (h which) (move nat (pS bv64 h) (count which 'anl 'anr) (count which 'anr 'anl)))))
				`(mpbird ,(congr 'congr_cgr_args same `(Lsyl sxd_from1Eq (mEqTrd
						(Lsyl cgx_namesAre (iand (iand ,(count 'anl 'anl 'anl) ,(count 'anr 'anl 'anl)) ,(calls 'anl 'anl)))
						(sylc sxd_consEq ,same (sylc sxd_consEq ,same (sylc sxd_consEq ,same ,(congr 'congr_cgx_join '(Lsyl anr cgx_low1) same
							(congr 'congr_cgx_join '(Lsyl anr cgx_low2) same same))))))) same)
					(Lsyl (cgx_envArgs ,nat ,nat ,V ,V hR hK ,from-ty ,from-ty h1 h2) (iand
						(iand ,(pth 'anr 'anl 'anl) (iand (iand ,(own 1 'anl) ,(own 2 'anr)) (iand ,(counted 'hR 'anl) ,(counted 'hK 'anr))))
						(iand (iand ,(aimed 'anl 'anl) ,(aimed 'anr 'anl)) (iand cgx_side1 cgx_side2)))))))

		# -- The types

		(define (types-of z y) (front "(yb_bv u40)" "(yb_bv u40)" "(yb_bv u40)"
			(str "(cgx_join N " z " (cgx_join M " y " (sxd_cons (yb_bv u40) (sxd_cons (yb_code S1) (sxd_cons (yb_code S2) mz)))))")))
		(theorem F cgx_envTypes ((P Q R N V M W K S1 C1 S2 C2 Z Y class) (hP #"xSet P") (hQ #"xSet Q") (hR #"xSet R") (hK #"xSet K")
				(s1 #"xSet S1") (s2 #"xSet S2") (h1 #"xSet C1") (h2 #"xSet C2"))
			(str #"obl_same (yb_types V) Z /\ obl_same (yb_types W) Y -> yb_types (cgx_env P Q R N V M W K S1 C1 S2 C2) = " (types-of "Z" "Y"))
			(let ((one (λ (ty h rest) `(Lsyl (cgr_typesCons ,ty ,h) ,rest)))
					(joined (λ (side rest) `(mEqTrd (La1i cgx_typesJoin) (Lsyl cgx_joinEq (iand ,side (Lsyl obl_sameEq ,rest)))))))
				`(Lsyl cgr_typesFrom ,(one bv64 'hP (one bv64 'hQ (one bv64 'hR (joined 'anl (joined 'anr
					(one bv64 'hK (one (pS (num 1) 's1) 'h1 (one (pS (num 1) 's2) 'h2 '(La1i cgr_typesNil))))))))))))
		(generate F (λ (env mutation) (list
			(equation env '(cgx_restCons (T) ((sx_isList (sxt_OTy) (sx_Cons (sx_oAny) T))) (cg_rest (sx_Cons (sx_oAny) T)))))))
		(define b64 (str "(sx_bBv " (sx 64) ")"))
		(define (of-code s) (str "(sx_bCodeOf (cg_code " s "))"))
		(define last-types (str "(sx_Cons " b64 " (sx_Cons " (of-code "T1") " (sx_Cons " (of-code "T2") " sx_Nil)))"))
		(define b64-ty `(La1i (ax_mp ,(sxb-isnat 64) sx_isBTy_bBv)))
		(define b64-is `(La1i (mEqTr (ax_mp ,(sxb-isnat 64) sxd_tyBv) (ax_mp ,(sxb-natv 64) cgx_bvEq))))
		(define (cons-ty el rest) `(sylc sx_isList_Cons (Lsyl sx_isBTy_el ,el) ,rest))
		(define (ty-cons el rest is eq) `(mEqTrd (Lsyl cgx_tyDec (iand ,el ,rest)) (sylc sxd_consEq ,is ,eq)))
		(define nil-ty '(La1i sx_isList_Nil))
		(define (code-ty side) `(Lsyl sx_isBTy_bCodeOf (Lsyl sx_isList__BTyMem (Lsyl cg_codeTy ,side))))
		(define (code-is side) `(Lsyl sxd_tyCodeOf (Lsyl sx_isList__BTyMem (Lsyl cg_codeTy ,side))))
		(theorem F cgx_bvEq ((A B class)) "A = B -> yb_bv A = yb_bv B" '(:steps (by congr)))
		(define last-given #"sx_isList sxt_OTy T1 /\ sx_isList sxt_OTy T2 -> ")
		(theorem F cgx_lastTy ((T1 T2 class)) (str last-given "sx_isList sxt_BTy " last-types) (cons-ty b64-ty (cons-ty (code-ty 'anl) (cons-ty (code-ty 'anr) nil-ty))))
		(theorem F cgx_lastTypes ((T1 T2 class)) (str last-given "sxd_ty " last-types " = sxd_cons (yb_bv u40) (sxd_cons " (code "T1") " (sxd_cons " (code "T2") " mz))")
			(ty-cons b64-ty (cons-ty (code-ty 'anl) (cons-ty (code-ty 'anr) nil-ty)) b64-is
				(ty-cons (code-ty 'anl) (cons-ty (code-ty 'anr) nil-ty) (code-is 'anl) (ty-cons (code-ty 'anr) nil-ty (code-is 'anr) '(La1i sxd_tyNil)))))
		(define (types-len x) (str "(natv (list_len (ol_types " x ")))"))
		(theorem F cgx_saveTypes ((X S T1 T2 class)) (str #"(sx_isList sxt_OTy X /\ sx_isList sxt_OTy S) /\ (sx_isList sxt_OTy T1 /\ sx_isList sxt_OTy T2) -> "
				"sxd_ty (sx_Cons " b64 " (sx_Cons " b64 " (sx_Cons " b64 " (list_append (ol_types X) (list_append (ol_types S) " last-types "))))) = "
				"sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (cgx_join " (types-len "X") " (sxd_ty (ol_types X)) (cgx_join " (types-len "S") " (sxd_ty (ol_types S)) "
				"(sxd_cons (yb_bv u40) (sxd_cons " (code "T1") " (sxd_cons " (code "T2") " mz)))))))")
			(let* ((x '(Lsyl ol_typesTy (Lsyl anl anl))) (s '(Lsyl ol_typesTy (Lsyl anr anl))) (last '(Lsyl cgx_lastTy anr))
					(app (λ (a b) (mps 'list_appendTy a b '(La1i sxt_BTySized)))) (rest2 (app s last)) (rest1 (app x rest2)) (once (cons-ty b64-ty rest1)))
				(ty-cons b64-ty (cons-ty b64-ty once) b64-is (ty-cons b64-ty once b64-is
					(tr `(Lsyl cgx_tyDec (iand ,b64-ty ,rest1)) `(sylc sxd_consEq ,b64-is ,same) `(Lsyl cgx_sameCons ,(joined-as 'cgx_tyJoin `(iand ,x ,rest2)
						(joined-as 'cgx_tyJoin `(iand ,s ,last) '(Lsyl obl_sameEq (Lsyl cgx_lastTypes anr))))))))))
		(theorem F cgx_frontEq ((A B H1 H2 H3 Y class)) "A = B -> sx_Cons H1 (sx_Cons H2 (sx_Cons H3 (list_append A Y))) = sx_Cons H1 (sx_Cons H2 (sx_Cons H3 (list_append B Y)))" '(:steps (by congr)))
		(theorem F pub cgx_blockOf((X Y VS S N V M W P Q R K C1 C2 class) (bound k set)
				(hP #"xSet P") (hQ #"xSet Q") (hR #"xSet R") (hK #"xSet K") (h1 #"xSet C1") (h2 #"xSet C2"))
			(str #"(sx_isList sxt_OTy VS /\ sx_isList sxt_OTy S) /\ ((N = natv (list_len VS) /\ M = natv (list_len S)) /\ "
				#"(obl_same (yb_types V) (sxd_ty (ol_types VS)) /\ obl_same (yb_types W) (sxd_ty (ol_types S)))) -> "
				"E. k sxd_block (cg_save X Y (sx_Cons sx_oAny VS) S) = pr (yb_types (cgx_env P Q R N V M W K (sxd_from1 (sxd_ty (cg_code (sx_Cons sx_oAny VS)))) C1 (sxd_from1 (sxd_ty (cg_code S))) C2)) k")
			(let* ((from-ty '(ax_mp sxd_trSet sxd_from1Set)) (first-ty '(sylc sx_isList_Cons (La1i (ax_mp sx_isOTy_oAny sx_isOTy_el)) (Lsyl anl anl)))
					(count (λ (side n0) (tr n0 (sym `(Lsyl cgx_lowLong ,side)))))
					(list-is `(Lsyl sxd_from1Eq (mEqTrd (Lsyl cgx_tyEq (Lsyl cgx_frontEq (Lsyl ol_typesEq (Lsyl cgx_restCons ,first-ty))))
						(mEqTrd (Lsyl cgx_saveTypes (iand anl (iand ,first-ty (Lsyl anr anl))))
							(sylc sxd_consEq ,same (sylc sxd_consEq ,same (sylc sxd_consEq ,same ,(sym (congr 'congr_cgx_join (count '(Lsyl anl anl) (pth 'anr 'anl 'anl)) same
								(congr 'congr_cgx_join (count '(Lsyl anr anl) (pth 'anr 'anl 'anr)) same same)))))))))))
				`(!! xPut k sxd_trSet (mEqTrd (La1i sxd_blockBlock) (sylc xPairEq
					(Lsyl (mEqTrd ,list-is (opsSym (Lsyl (cgx_envTypes hP hQ hR hK ,from-ty ,from-ty h1 h2) (Lsyl anr anr)))) anl) (opsSym anr))))))

		# -- The positions in it

		(define whole "cgx_env P Q R N V M W K S1 C1 S2 C2")
		(theorem F cgx_fourOn ((I J A B D class)) #"(pNat J /\ I = pAdd u4 J) -> (A = ms J /\ B = ms A) /\ D = ms B -> I = ms D" (proof (by lia :cert ((3 -1) (0 1) (2 -1) (1 -1)))))
		(theorem F cgx_fourUp ((A1 B1 D1 M class) (i j v set) (bound a b c set))
			(str #"(pNat j /\ i = pAdd u4 j) /\ pr j v e. M -> pr i v e. " (front "A1" "B1" "D1" "M"))
			`(!! opsUse a (La1i obl_msSet) (!! opsUse b (La1i obl_msSet) (!! opsUse c (La1i obl_msSet)
				(mpbird (Lsyl obl_fromUp ,(mps 'cgx_fourOn (pth (up 3) 'anl) `(iand (iand ,(at 3 1) ,(at 3 2)) anr)))
					(mpbird (Lsyl obl_consUp anr) (mpbird (Lsyl obl_consUp ,(at 3 2)) (mpbird (Lsyl obl_consUp ,(at 3 1)) ,(pth (up 3) 'anr)))))))))
		(theorem F cgx_inOne ((P Q R N V M W K S1 C1 S2 C2 class) (i l v set) (bound a b c j set))
			(str #"(pNat l /\ i = pAdd u4 l) /\ pr l v e. V -> pr i v e. " whole)
			`(Lsyl (!! cgx_fourUp a b c) (iand anl ,(join-in V '(orld anr)))))
		(define (ms-is k) `(ax_mp tru ,(string->symbol (str "cgr_ms" (number->string k)))))
		(theorem F cgx_addEq ((A B C class)) "A = B -> pAdd C A = pAdd C B" '(:steps (by congr)))
		(theorem F cgx_plusNat((N L class)) #"pNat N /\ pNat L -> pNat (pAdd N L)" '(sylc pAddNat anl anr))
		(theorem F cgx_offTwo ((I N J class)) #"pNat N /\ pNat J -> I = pAdd (pAdd u4 N) J -> I = pAdd u4 (pAdd N J)" (proof (by lia :cert ((0 1)))))
		(theorem F cgx_offLast ((I N M J class)) #"(pNat N /\ pNat M) /\ pNat J -> I = pAdd (pAdd (pAdd u4 N) M) J -> I = pAdd (pAdd u4 N) (pAdd M J)" (proof (by lia :cert ((0 1)))))
		(theorem F cgx_joinOn ((N A B class) (i l v set) (bound j set)) #"(pNat l /\ i = pAdd N l) /\ pr l v e. B -> pr i v e. cgx_join N A B"
			(join-in V `(orrd (!! xPut j ,V (iand
				(iand (mpbird (Lsyl obl_natC anr) ,(pth 'anl 'anl 'anl)) (mEqTrd ,(pth 'anl 'anl 'anr) ,(congr 'cgx_addEq '(opsSym anr))))
				(sylc xElL (Lsyl xEq1 (opsSym anr)) ,(pth 'anl 'anr)))))))
		# behind the values of the 1st target
		(theorem F cgx_behind ((A1 B1 D1 N V M class) (i l v set) (bound a b c e j set))
			(str #"((pNat N /\ pNat l) /\ i = pAdd (pAdd u4 N) l) /\ pr l v e. M -> pr i v e. " (front "A1" "B1" "D1" "(cgx_join N V M)"))
			`(!! opsUseNat e (Lsyl cgx_plusNat ,(pth 'anl 'anl)) (Lsyl (!! cgx_fourUp a b c) (iand
				(iand (mpbird (Lsyl obl_natC anr) (Lsyl cgx_plusNat ,(pth 'anl 'anl 'anl)))
					(mEqTrd (Lsyl (sylc cgx_offTwo ,(pth 'anl 'anl) ,(pth 'anl 'anr)) anl) ,(congr 'cgx_addEq '(opsSym anr))))
				(Lsyl (!! cgx_joinOn j) (iand (iand ,(pth 'anl 'anl 'anl 'anr) anr) ,(pth 'anl 'anr)))))))
		(theorem F cgx_inTwo ((P Q R N V M W K S1 C1 S2 C2 class) (i l v set) (bound a b c e j set))
			(str #"((pNat N /\ pNat l) /\ i = pAdd (pAdd u4 N) l) /\ pr l v e. W -> pr i v e. " whole)
			`(Lsyl (!! cgx_behind a b c e j) (iand anl ,(join-in V '(orld anr)))))
		(theorem F cgx_inLast ((P Q R N V M W K S1 C1 S2 C2 class) (i l v set) (bound a b c e f j set))
			(str #"(((pNat N /\ pNat M) /\ pNat l) /\ i = pAdd (pAdd (pAdd u4 N) M) l) /\ pr l v e. " tail " -> pr i v e. " whole)
			`(!! opsUseNat f (Lsyl cgx_plusNat (iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anl 'anl 'anr))) (Lsyl (!! cgx_behind a b c e j) (iand
				(iand (iand ,(pth 'anl 'anl 'anl 'anl 'anl) (mpbird (Lsyl obl_natC anr) (Lsyl cgx_plusNat (iand ,(pth 'anl 'anl 'anl 'anl 'anr) ,(pth 'anl 'anl 'anl 'anr)))))
					(mEqTrd (Lsyl (sylc cgx_offLast ,(pth 'anl 'anl) ,(pth 'anl 'anr)) anl) ,(congr 'cgx_addEq '(opsSym anr))))
				(Lsyl (!! cgx_joinOn j) (iand (iand ,(pth 'anl 'anl 'anl 'anr) anr) ,(pth 'anl 'anr)))))))
		(define room (str #"paLT (pAdd N M) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))"))
		(theorem F cgx_lowOne ((N M L J I class)) (str #"((pNat N /\ pNat M) /\ pNat L) -> I = pAdd (Tb1 u1) J /\ J = ms L -> paLT L N -> " room " -> paLT I " (n 4082)) (proof (by lia :cert ((0 1) (1 1) (2 1) (3 1)))))
		(theorem F cgx_lowTwo ((N M L I class)) (str #"((pNat N /\ pNat M) /\ pNat L) -> I = pAdd (pAdd u4 N) L -> paLT L M -> " room " -> paLT I " (n 4082)) (proof (by lia :cert ((0 1) (2 1) (1 1)))))
		(theorem F cgx_oneOn ((L J I class)) #"pNat L -> I = pAdd (Tb1 u1) J /\ J = ms L -> I = pAdd u4 L" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgx_atThree ((I J class)) #"T. -> I = pAdd (Tb1 u1) J /\ J = mz -> ~ paLT (Tb1 u1) I" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgx_belowVals ((U N D class) (bound x set)) "cgx_below N D -> cgx_below N (yb_args U D)"
			(named (all '(i v) `(exp (Lmpd (Lsyl (bi1i (!! obl_argsAt x ,V ,V)) anr) (!! opsElim x (exp (sylc cgx_belowAt ,(pth (up 2) 'anl) anrl))))))))
		(define sizes (λ (n0 v) (str #"((pNat N /\ pNat M) /\ cgx_below " n0 " " v #") /\ " room)))
		(theorem F pub cgx_placesOne ((P Q R N V M W K S1 C1 S2 C2 O class) (i j v set) (bound a b c l d set))
			(str (sizes "N" "V") #" -> (pNat j /\ i = pAdd (Tb1 u1) j) /\ (pr j v e. sxd_cons O V /\ paLT (Tb1 u1) i) -> paLT i " (n 4082) #" /\ pr i v e. " whole)
			(let ((is `(iand ,(pth (up 1) 'anr 'anl 'anr) anrl)) (in `(sylc cgx_belowAt ,(pth (up 2) 'anl 'anr) anrr)))
				`(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt l)) anrl) (eord
					(exp (sylc absurd (sylc cgx_atThree (La1i tru) ,is) ,(pth (up 1) 'anr 'anr)))
					(!! opsElim l (exp (iand
						,(mps 'cgx_lowOne `(iand ,(pth (up 2) 'anl 'anl) ,(fst in)) is (snd in) (pth (up 2) 'anr))
						(Lsyl (!! cgx_inOne a b c d) (iand (iand ,(fst in) (sylc cgx_oneOn ,(fst in) ,is)) anrr))))))))))
		(theorem F pub cgx_placesTwo ((P Q R N V M W K S1 C1 S2 C2 class) (i j v set) (bound a b c e d set))
			(str (sizes "M" "W") #" -> (pNat j /\ i = pAdd (pAdd u4 N) j) /\ pr j v e. W -> paLT i " (n 4082) #" /\ pr i v e. " whole)
			(let ((nats (pth 'anl 'anl 'anl)))
				`(exp (iand
					,(mps 'cgx_lowTwo `(iand ,nats ,(pth 'anr 'anl 'anl)) (pth 'anr 'anl 'anr) (snd `(sylc cgx_belowAt ,(pth 'anl 'anl 'anr) anrr)) (pth 'anl 'anr))
					(Lsyl (!! cgx_inTwo a b c e d) (iand (iand (iand ,(fst nats) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)) anrr))))))
		# the names of the arena and of the 1st count, and those behind both targets
		(theorem F pub cgx_placesFirst ((P Q R N V M W K S1 C1 S2 C2 class) (hP #"xSet P") (hQ #"xSet Q") (hR #"xSet R"))
			(str "(pr u1 (pr (yb_bv u40) P) e. " whole #" /\ pr u2 (pr (yb_bv u40) Q) e. " whole #") /\ pr (Tb1 u1) (pr (yb_bv u40) R) e. " whole)
			(let* ((word (λ (h) (pS bv64 h))) (first (λ (h) `(cgr_first ,(word h)))) (next (λ (k h p) `(cgr_next ,(num k) ,(word h) ,(ms-is k) ,p)))
					(from (λ (k h p) `(cgr_from ,(num k) ,(word h) ,(ms-is k) ,p))))
				`(iani (iani ,(from 0 'hP (first 'hP)) ,(from 1 'hQ (next 0 'hQ (first 'hQ)))) ,(from 2 'hR (next 1 'hR (next 0 'hR (first 'hR)))))))
		(define behind "(pAdd (pAdd u4 N) M)")
		(theorem F cgx_behindNat ((N M class)) (str #"pNat N /\ pNat M -> pNat " behind) `(Lsyl cgx_plusNat (iand (Lsyl cgx_plusNat (iand (La1i ,(bkM-nat 4)) anl)) anr)))
		(theorem F cgx_plus0 ((A I L class)) "pNat A -> I = A -> L = mz -> I = pAdd A L" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F cgx_plus1 ((A I L class)) "pNat A -> I = ms A -> L = u1 -> I = pAdd A L" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F cgx_plus2 ((A I L class)) "pNat A -> I = ms (ms A) -> L = u2 -> I = pAdd A L" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F pub cgx_placesLast ((P Q R N V M W K S1 C1 S2 C2 Z class) (bound a b c e f d i l v set)
				(hK #"xSet K") (s1 #"xSet S1") (s2 #"xSet S2") (h1 #"xSet C1") (h2 #"xSet C2"))
			(str #"(pNat N /\ pNat M) /\ Z = " behind " -> (pr Z (pr (yb_bv u40) K) e. " whole #" /\ pr (ms Z) (pr (yb_code S1) C1) e. " whole #") /\ pr (ms (ms Z)) (pr (yb_code S2) C2) e. " whole)
			(let* ((nat-z '(Lsyl cgx_behindNat anl)) (code-val (λ (s c) (pS (pS (num 1) s) c)))
					(next (λ (k val p) `(cgr_next ,(num k) ,val ,(ms-is k) ,p)))
					(put (λ (k plus val pos-nat is has)
						`(!! opsUse l (La1i ,(num k)) (!! opsUseNat i (Lsyl ,pos-nat anl) (!! opsUse v (La1i ,val)
							(sylc xElL (sylc xPairEq ,(at 3 2) anr) (Lsyl (!! cgx_inLast a b c e f d) (iand
								(iand (iand ,(pth (up 3) 'anl) (mpbird (Lsyl obl_natC ,(at 3 1)) (La1i ,(bkM-nat k))))
									,(mps plus `(Lsyl ,nat-z ,(up 3)) (tr (at 3 2) `(Lsyl ,is ,(up 3))) (at 3 1)))
								(sylc xElL (sylc xPairEq ,(sym (at 3 1)) (opsSym anr)) (La1i ,has))))))))))
					(suc (λ (p) `(Lsyl pSuccNat ,p))) (z-nat `(mpbird (Lsyl obl_natC anr) ,nat-z)))
				`(iand (iand
					,(put 0 'cgx_plus0 (pS bv64 'hK) z-nat 'anr `(cgr_first ,(pS bv64 'hK)))
					,(let ((val (code-val 's1 'h1))) (put 1 'cgx_plus1 val (suc z-nat) '(Lsyl Tsuceq anr) (next 0 val `(cgr_first ,val)))))
					,(let ((val (code-val 's2 'h2))) (put 2 'cgx_plus2 val (suc (suc z-nat)) '(Lsyl Tsuceq (Lsyl Tsuceq anr)) (next 1 val (next 0 val `(cgr_first ,val))))))))
		))
