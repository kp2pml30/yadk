# The continuations of the 2 machines: those that a frame makes, and what 1 says of the other
(define-library (frontend lisp push conts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source once) grows)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push intro) close-0 close-1)
		(prefix (only (frontend lisp push frame) F) frontend/lisp/push/frame:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/conts"))
		(import-unit F frontend/lisp/push/frame:F)
		# -- The block behind a frame may go on
		(theorem F lpcPast ((N class)) #"pNat N /\ paLT u2 N -> paLT mz N" (proof (by lia :cert ((0 1)))))
		(theorem F lpcTypes ((E N class) (v set)) #"lpfTyped E N -> yb_types (ll_resume E v) = lpg_rest N"
			(tr `(La1i (lpoTypesSet ,(tset '(3 . 0)) xSetS)) 'Lid))
		(theorem F lpcGoes ((P M B S U H K C N R J class) (e set))
			#"pr B (pr (lpg_rest N) J) e. P /\ lpfHolds M S U H K C e N R -> lpm_goesOn P B e N J"
			(let ((past (fst (snd (fst 'anr)))) (fresh `(Lsyl lpfNamesFresh ,(fst (fst 'anr)))))
				`(iand (iand anl (iand ,(snd (snd (fst 'anr))) (Lsyl lpcPast (iand (Lsyl lpnFreshNat ,fresh) ,past))))
					(!! iald v (iand (Lsyl lpcTypes ,(fst (snd 'anr))) (La1i (smSetSet xSetS ,(tset '(0 (3 . 0) . v)))))))))

		# -- The steps of `lpm_cont`
		(def F local lpcArgOf ((P M U K B D F J E S H L C class)) wff
			#"lpm_goesOn P B D F J /\ ((lpm_names M D S u1 u2 F U H /\ lpm_waits M D L K C) /\ lpg_spine P M E S u1 u2 F (pr L mz) J)")
		(def F local lpcIfOf ((P M U B D J I A E S H class)) wff
			#"lpm_goesOn P B D (Tb1 u1) (lpg_choose mz (Tb1 u1) J I) /\ (lpm_names M D S u1 u2 (Tb1 u1) U H /\ (lpg_expr P M A S u1 u2 u4 J /\ lpg_expr P M E S u1 u2 u4 I))")
		(def F local lpcStep ((P M class) (i y set) (dummy a b c d e f h j k l m s u set)) wff
			(string-append "y = pr mz mz \\/ "
				"E. b E. d E. f E. j E. u E. k E. e E. s E. h E. l E. c (((pr u k e. i /\\ lpm_goesOn P b d f j) /\\ "
				"((lpm_names M d s u1 u2 f u h /\\ lpm_waits M d l k c) /\\ lpg_spine P M e s u1 u2 f (pr l mz) j)) /\\ y = pr (pr b d) (pr (lm_kArg e h) c)) \\/ "
				"E. b E. d E. j E. m E. u E. k E. a E. e E. s E. h (((pr u k e. i /\\ lpm_goesOn P b d (Tb1 u1) (lpg_choose mz (Tb1 u1) j m)) /\\ "
				"(lpm_names M d s u1 u2 (Tb1 u1) u h /\\ (lpg_expr P M a s u1 u2 u4 j /\\ lpg_expr P M e s u1 u2 u4 m))) /\\ y = pr (pr b d) (pr (lm_kIf a e h) k))"))
		(theorem F lpcStepC ((P M class) (i y j x set)) #"i = j /\ y = x -> (lpcStep P M i y <-> lpcStep P M j x)" (proof (by congr)))
		(theorem F lpcAt ((P M class) (i y set)) #"iterEdge i y (lpm_contRule P M) <-> lpcStep P M i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 e1 e2 e3 e4)
				`(!! relationAt i1 y1 @ exp @ Lsyl lpcStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lpcGoesC ((P A B D E F G J K class)) #"A = B /\ (D = E /\ (F = G /\ J = K)) -> (lpm_goesOn P A D F J <-> lpm_goesOn P B E G K)" (proof (by congr)))
		(theorem F lpcNamesC ((M D E S T G H K L F N U V I J class))
			#"D = E /\ (S = T /\ (G = H /\ (K = L /\ (F = N /\ (U = V /\ I = J))))) -> (lpm_names M D S G K F U I <-> lpm_names M E T H L N V J)" (proof (by congr)))
		(theorem F lpcWaitsC ((M D E L N K H C G class)) #"D = E /\ (L = N /\ (K = H /\ C = G)) -> (lpm_waits M D L K C <-> lpm_waits M E N H G)" (proof (by congr)))
		(theorem F lpcSpineC ((P M A B S T G H K L E F V W I J class))
			#"A = B /\ (S = T /\ (G = H /\ (K = L /\ (E = F /\ (V = W /\ I = J))))) -> (lpg_spine P M A S G K E V I <-> lpg_spine P M B T H L F W J)" (proof (by congr)))
		(define contents '(lpm_goesOn lpm_names lpm_waits lpg_spine lpg_expr (same lpcGoesC lpcNamesC lpcWaitsC lpcSpineC lpoExprC)))
		(theorem F lpcMore ((P M class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lpcStep P M r y -> lpcStep P M s y"
			`(:steps (by decide ,@contents)))
		(theorem F lpcMono ((P M class)) #"sx_mono (lpm_contRule P M)" (grows 'lpcAt 'lpcMore))
		(theorem F lpcNoneStep ((P M class) (y i set)) #"mz = mz /\ y = pr mz mz -> lpcStep P M i y" '(:steps (by decide)))
		(theorem F lpcNone ((P M class)) #"lpm_cont P M mz mz" `(ax_mp mEqId ,(close-0 'lpcAt 'lpcNoneStep '(0 . 0))))
		(theorem F lpcArgStep ((P M class) (u k b d f j e s h l c x z y i set))
			#"((((lpcArgOf P M u k b d f j e s h l c /\ x = pr u k) /\ z = pr u k) /\ y = pr (pr b d) (pr (lm_kArg e h) c)) /\ x es. i) /\ z es. i -> lpcStep P M i y"
			`(:steps (by decide ,@contents)))
		(theorem F lpcArgIn ((P M class) (u k b d f j e s h l c set))
			#"lpcArgOf P M u k b d f j e s h l c /\ lpm_cont P M u k -> lpm_cont P M (pr b d) (pr (lm_kArg e h) c)"
			(close-1 'lpcAt 'lpcArgStep '((b . d) (2 e . h) . c) 'anl 'anr))
		(theorem F lpcIfStep ((P M class) (u k b d j m a e s h x z y i set))
			#"((((lpcIfOf P M u b d j m a e s h /\ x = pr u k) /\ z = pr u k) /\ y = pr (pr b d) (pr (lm_kIf a e h) k)) /\ x es. i) /\ z es. i -> lpcStep P M i y"
			`(:steps (by decide ,@contents)))
		(theorem F lpcIfIn ((P M class) (u k b d j m a e s h set))
			#"lpcIfOf P M u b d j m a e s h /\ lpm_cont P M u k -> lpm_cont P M (pr b d) (pr (lm_kIf a e h) k)"
			(close-1 'lpcAt 'lpcIfStep '((b . d) (1 a e . h) . k) 'anl 'anr))

		# -- What the machine of the meaning does then. `decide` finds names only in what is written out
		(define (arg-of b d)
			(str "(lpm_goesOn P " b " " d " f j /\\ ((lpm_names M " d " s u1 u2 f u h /\\ lpm_waits M " d " l k c) /\\ lpg_spine P M e s u1 u2 f (pr l mz) j))"))
		(define (if-of b d)
			(str "(lpm_goesOn P " b " " d " (Tb1 u1) (lpg_choose mz (Tb1 u1) j m) /\\ "
				"(lpm_names M " d " s u1 u2 (Tb1 u1) u h /\\ (lpg_expr P M a s u1 u2 u4 j /\\ lpg_expr P M e s u1 u2 u4 m)))"))
		(def F local lpcOutArg ((P M B D K class) (dummy u k f j e s h l c set)) wff
			(string-append "E. u E. k E. f E. j E. e E. s E. h E. l E. c ((" (arg-of "B" "D") " /\\ lpm_cont P M u k) /\\ K = pr (lm_kArg e h) c)"))
		(def F local lpcOutIf ((P M B D K class) (dummy u k j m a e s h set)) wff
			(string-append "E. u E. k E. j E. m E. a E. e E. s E. h ((" (if-of "B" "D") " /\\ lpm_cont P M u k) /\\ K = pr (lm_kIf a e h) k)"))
		(theorem F lpcInv ((P M X class) (Q wff) (bound i u y set)
				(h #"(A. u (u es. i -> u ec. sxuOf (lpm_contRule P M)) /\ lpcStep P M i y) /\ y = X -> Q"))
			#"sx_ind (lpm_contRule P M) X -> Q"
			'(!! sxuInv y i u lpcMono (Lsyl h (anim1 (anim2 (bi1i lpcAt))))))
		(theorem F lpcContC ((P M U V K L class)) #"U = V /\ K = L -> (lpm_cont P M U K <-> lpm_cont P M V L)" (proof (by congr)))
		(define (last-step of out)
			(string-append "(A. u (u es. i -> u ec. sxuOf (lpm_contRule P M)) /\\ lpcStep P M i z) /\\ z = pr " of " k -> " out))
		(theorem F lpcOutStep ((P M class) (b d k i z set) (bound u set)) (last-step "(pr b d)" "lpcOutArg P M b d k \\/ lpcOutIf P M b d k")
			`(:steps (by decide ,@contents)))
		(theorem F lpcOut ((P M class) (b d k set)) #"lpm_cont P M (pr b d) k -> lpcOutArg P M b d k \/ lpcOutIf P M b d k"
			'(!! lpcInv i u z lpcOutStep))
		(theorem F lpcOutNoneStep ((P M class) (k i z set) (bound u set)) (last-step "mz" "k = mz")
			`(:steps (by decide ,@contents)))
		(theorem F lpcOutNone ((P M class) (k set)) #"lpm_cont P M mz k -> k = mz" '(!! lpcInv i u z lpcOutNoneStep))))
