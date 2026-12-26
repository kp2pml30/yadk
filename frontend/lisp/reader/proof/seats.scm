# The places of names, the first name first: what is bound of a list of parameters, and that this and the names before are all of them
(define-library (frontend lisp reader proof seats)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (backend object proof tac) named)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp reader proof counted) F) frontend/lisp/reader/proof/counted:)
		(prefix (only (frontend lisp reader proof kinds) F) frontend/lisp/reader/proof/kinds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/seats"))
		(import-unit F frontend/lisp/reader/proof/counted:F)
		(import-unit F frontend/lisp/reader/proof/kinds:F)

		# -- The parameters D have the places W from J on
		(def F local lrlSeats ((D J W class) (dummy q c r t set)) wff "E. q E. c E. r E. t lrl_binds D J q c r t W")
		(theorem F lrlSeatsC ((D J W C K V class)) #"D = C /\ (J = K /\ W = V) -> (lrlSeats D J W <-> lrlSeats C K V)" (proof (by congr)))
		(theorem F lrlSeatsPutC ((D J W Q C R T H I S U class)) #"Q = H /\ (C = I /\ (R = S /\ T = U)) -> (lrl_binds D J Q C R T W <-> lrl_binds D J H I S U W)" (proof (by congr)))
		(theorem F lrlSeatsPut ((D J W Q C R T class) (hQ "xSet Q") (hC "xSet C") (hR "xSet R") (hT "xSet T")) "lrl_binds D J Q C R T W -> lrlSeats D J W"
			(named `(!! xPut q1 hQ (!! xPut c1 hC (!! xPut r1 hR (!! xPut t1 hT
				(mpbird (Lsyl lrlSeatsPutC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) ,(up 4))))))))

		# -- Of a list the first name has the first place, and the rest those from the next on
		(def F local lrlFrontAt ((D J W X C Y class)) wff #"(D = lm_pair X C /\ W = yb_set Y X J) /\ (~ X e. lt_names Y /\ lrlSeats C (ms J) Y)")
		(theorem F lrlFrontAtC ((D J W X C Y H I K class)) #"X = H /\ (C = I /\ Y = K) -> (lrlFrontAt D J W X C Y <-> lrlFrontAt D J W H I K)" (proof (by congr)))
		(def F local lrlFrontMore ((D J W class) (dummy x c y set)) wff "E. x E. c E. y lrlFrontAt D J W x c y")
		(def F local lrlFront ((D J W class)) wff #"(D = lm_nil /\ W = mz) \/ (lrlFrontMore D J W \/ (lt_free D /\ W = yb_set mz D J))")
		(def F local lrlFrontIs ((D J Q C R T W class)) wff #"lrl_binds D J Q C R T W /\ lrlFront D J W")
		(theorem F lrlFrontIsC ((D J Q C R T W D2 J2 Q2 C2 R2 T2 W2 class))
			#"D = D2 /\ (J = J2 /\ (Q = Q2 /\ (C = C2 /\ (R = R2 /\ (T = T2 /\ W = W2))))) -> (lrlFrontIs D J Q C R T W <-> lrlFrontIs D2 J2 Q2 C2 R2 T2 W2)" (proof (by congr)))
		(theorem F lrlFrontNone ((j set)) "pNat j -> lrlFrontIs lm_nil j lm_qEnd (ll_count mz mz) lm_qEnd mz mz" `(iand lrl_bindsNone (orld (iand ,refl ,refl))))
		(theorem F lrlFrontRest ((j x set)) #"pNat j /\ lt_free x -> lrlFrontIs x j (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd) (lt_add mz x) (yb_set mz x j)"
			`(iand lrl_bindsLast (orrd (orrd (iand anr ,refl)))))
		(theorem F lrlNotPlaced ((x d j q o n r t w set)) #"lrl_binds d (ms j) q (ll_count o n) r t w /\ ~ x e. t -> ~ x e. lt_names w"
			(named `(mtand anr ,(open '(Lsyl (bi1i (!! lnNamesAt k1 xSetS)) anr) (list '(k1)
				`(Lsyl anl (Lmpd anr (Lsyl anr (Lsyl lrlPlacedOf (Lsyl anr (Lsyl lrlBoundNext (Lsyl lrlBoundsAny ,(downs 2 'anl)))))))))))))
		(define more-side #"((pNat j /\ pNat n) /\ (lt_free x /\ ~ x e. t))")
		(theorem F lrlFrontPair ((j x d q o n r t w set)) (str "lrlFrontIs d (ms j) q (ll_count o n) r t w /\\ " more-side
				" -> lrlFrontIs (lm_pair x d) j (lm_qArg x q) (ll_count o (ms n)) (lm_qArg x r) (lt_add t x) (yb_set w x j)")
			(named `(iand (Lsyl lrl_bindsMore (iand ,(fst 'anl) anr)) (orrd (orld (!! xPut x1 xSetS (!! xPut c1 xSetS (!! xPut y1 xSetS
				(mpbird (Lsyl lrlFrontAtC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(downs 3 `(iand (iand ,refl ,refl)
					(iand (Lsyl lrlNotPlaced (iand ,(fst 'anl) ,(snd (snd 'anr)))) (Lsyl (lrlSeatsPut xSetS ,(tset '(o . n)) xSetS xSetS) ,(fst 'anl))))))))))))))
		(define (spread f vs) (str f (foldr (λ (v s) (str " " v s)) "" vs)))
		(define tuple (λ (vs) (spread "lrl_bound" vs))) (define claim (λ (vs) (spread "lrlFrontIs" vs)))
		(define F (with-class F "lrlFronts" '() '(d j q c r t w) tuple '((d . j) (q c . r) t . w) claim))
		(theorem F lrlFrontNext ((d j q o n r t w set)) #"lrl_bound d (ms j) q (ll_count o n) r t w e. lrlFrontsAll -> lrlFrontIs d (ms j) q (ll_count o n) r t w"
			`(!! opsUse k (La1i smMsSet) (!! opsUse c (La1i ,(tset '(o . n)))
				(mpbid (Lsyl lrlFrontIsC (iand ,refl (iand ,(at 2 1) (iand ,refl (iand ,(at 2 2) (iand ,refl (iand ,refl ,refl)))))))
					(Lsyl lrlFrontsUse (mpbird (Lsyl lnInC (iand (sylc xPairEq (sylc xPairEq ,refl ,(at 2 1)) (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(at 2 2) ,refl)) ,refl)) ,refl)) ,(up 2)))))))
		(theorem F lrlFrontsStep ((i y d j q c r t w set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlFrontsAll) /\ lrlBoundEdge i y) /\ y = lrl_bound d j q c r t w -> lrlFrontIs d j q c r t w"
			'(:steps (by decide lrlFrontIs lrlFrontsAll lt_free (through lrlFrontNext lrlFrontPair lrlFrontRest) (back lrlFrontNone) (sets lpqMsSet) (same lrlFrontIsC))))
		(define F (in-class F "lrlFronts" '() '(d j q c r t w) tuple claim "lrl_boundRule" 'lrlBoundAt))
		(theorem F lrlFrontOf ((d j w set)) "lrlSeats d j w -> lrlFront d j w" (named (open 'Lid (list '(q1 c1 r1 t1) '(Lsyl anr (Lsyl lrlFrontsEach anr))))))

		# by what the parameters are
		(theorem F lrlNilFree ((A C class) (d set)) #"d = lm_nil /\ lt_free d -> A = C" '(:steps (by decide)))
		(theorem F lrlPairFree ((A C class) (d a c set)) #"d = lm_pair a c /\ lt_free d -> A = C" '(:steps (by decide)))
		(theorem F lrlNilOrPair ((A C class) (d a c set)) #"d = lm_nil /\ d = lm_pair a c -> A = C" '(:steps (by decide)))
		(theorem F lrlPairParts ((d h g a c set)) #"d = lm_pair h g /\ d = lm_pair a c -> a = h /\ c = g" '(:steps (by decide)))
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))
		(theorem F lrl_seatsNone ((d j w set)) #"lrlSeats d j w /\ d = lm_nil -> w = mz"
			(named (cases* '(Lsyl lrlFrontOf anl) (snd 'anr)
				(cases* 'anr
					(open 'anr (list '(x1 c1 y1) (never `(Lsyl lrlNilOrPair (iand ,(downs 3 'anr) ,(fst (fst 'anr)))))))
					(never `(Lsyl lrlNilFree (iand ,(downs 2 'anr) ,(fst 'anr))))))))
		(def F local lrlRest ((H J C W Y class)) wff #"(W = yb_set Y H J /\ ~ H e. lt_names Y) /\ lrlSeats C (ms J) Y")
		(theorem F lrlRestC ((H J C W Y I K Z class)) #"(H = I /\ C = K) /\ Y = Z -> (lrlRest H J C W Y <-> lrlRest I J K W Z)" (proof (by congr)))
		(theorem F lrl_seatsMore ((d j w h c set) (bound y set)) #"lrlSeats d j w /\ d = lm_pair h c -> E. y lrlRest h j c w y"
			(named (cases* '(Lsyl lrlFrontOf anl) (never `(Lsyl lrlNilOrPair (iand ,(fst 'anr) ,(down 'anr))))
				(cases* 'anr
					(open 'anr (list '(x1 c1 y1) `(!! xPut y xSetS (mpbid (Lsyl lrlRestC (iand ,(down `(Lsyl lrlPairParts (iand ,(downs 3 'anr) ,(fst (fst 'anr))))) ,(sym 'anr)))
						,(down `(iand (iand ,(snd (fst 'anr)) ,(fst (snd 'anr))) ,(snd (snd 'anr))))))))
					(never `(Lsyl lrlPairFree (iand ,(downs 2 'anr) ,(fst 'anr))))))))
		(theorem F lrl_seatsName ((Y class) (d j w v set)) #"lrlSeats d j w /\ lrn_symbol Y v d -> w = yb_set mz d j"
			(named (cases* '(Lsyl lrlFrontOf anl) (never `(Lsyl lrlSymbolNil (iand ,(down 'anr) ,(fst 'anr))))
				(cases* 'anr
					(open 'anr (list '(x1 c1 y1) (never `(Lsyl lrlSymbolPair (iand ,(downs 3 'anr) ,(fst (fst 'anr)))))))
					(snd 'anr)))))

		# -- W has the names of X, bound before, and those of Y
		(def F local lrlJoinAt ((X Y W N J class)) wff #"pr N J e. W <-> (pr N J e. X \/ pr N J e. Y)")
		(def F local lrlJoin ((X Y W class) (dummy n j set)) wff "A. n A. j lrlJoinAt X Y W n j")
		(theorem F lrlJoinAtC ((X Y W N J K I class)) #"N = K /\ J = I -> (lrlJoinAt X Y W N J <-> lrlJoinAt X Y W K I)" (proof (by congr)))
		(theorem F lrlJoinC ((X Y W V class)) "Y = V -> (lrlJoin X Y W <-> lrlJoin X V W)" (proof (by congr)))
		(theorem F lrlJoinUse ((X Y W class) (n j set)) "lrlJoin X Y W -> lrlJoinAt X Y W n j" (use-all '(n1 j1) '(n j) 'lrlJoinAtC))
		(define none '(sylc absurd (La1i lnNot0) anr))
		(theorem F lrl_joinNone ((W class)) "lrlJoin mz W W" (named `(ax_mp tru (!! iald n1 (!! iald j1 (ibid (exp (orrd anr)) (exp ,(cases* 'anr none 'anr))))))))
		(theorem F lrl_joinAll ((X W class) (n j set)) #"lrlJoin X mz W -> (pr n j e. W <-> pr n j e. X)"
			`(ibid (exp ,(cases* '(Lmpd anr (Lsyl bi1 (Lsyl lrlJoinUse anl))) 'anr none)) (exp (Lmpd (orld anr) (Lsyl bi2 (Lsyl lrlJoinUse anl))))))
		(theorem F lrlNameTaken ((X class) (n j h set)) #"pr n j e. X /\ n = h -> h e. lt_names X"
			(named `(Lsyl (bi2i (!! lnNamesAt v2 xSetS)) (!! xPut v2 (! xSetS j) (mpbird (Lsyl lnInC (iand (sylc xPairEq ,(sym (down 'anr)) anr) ,refl)) ,(down 'anl))))))
		(define set-at '(smSetAt xSetS xSetS))
		(define next #"(((lrlJoin X V W /\ V = yb_set Y h i) /\ ~ h e. lt_names Y) /\ ~ h e. lt_names X)")
		(define (joined k) `(Lsyl lrlJoinUse ,(downs k (fst (fst 'anl)))))
		(theorem F lrlJoinNextAt ((X Y V W class) (n j h i set)) (str next " -> lrlJoinAt (yb_set X h i) Y W n j")
			(let ((put (λ (k p) `(mpbird (Lsyl lnInC (iand ,refl ,(downs k (snd (fst 'anl))))) (Lsyl (bi2i ,set-at) ,p)))))
				(named `(ibid
					(exp ,(cases* `(Lmpd anr (Lsyl bi1 ,(joined 1)))
						`(orld (Lsyl (bi2i ,set-at) (orrd (iand (mtand ,(downs 2 'anr) (Lsyl lrlNameTaken (iand ,(down 'anr) anr))) anr))))
						(cases* `(Lsyl (bi1i ,set-at) (mpbid (Lsyl lnInC (iand ,refl ,(downs 2 (snd (fst 'anl))))) anr))
							`(orld (Lsyl (bi2i ,set-at) (orld anr))) `(orrd ,(snd 'anr)))))
					(exp ,(cases* 'anr
						(cases* `(Lsyl (bi1i ,set-at) anr)
							`(Lmpd (orrd ,(put 3 '(orld anr))) (Lsyl bi2 ,(joined 3)))
							`(Lmpd (orld ,(snd 'anr)) (Lsyl bi2 ,(joined 3))))
						`(Lmpd (orrd ,(put 2 `(orrd (iand (mtand ,(downs 2 (snd 'anl)) (Lsyl lrlNameTaken (iand ,(down 'anr) anr))) anr)))) (Lsyl bi2 ,(joined 2)))))))))
		(theorem F lrl_joinNext ((X Y V W class) (h i set)) (str next " -> lrlJoin (yb_set X h i) Y W") (named '(!! iald n1 (!! iald j1 lrlJoinNextAt))))

		# what is said of the names of X is said of those of W
		(theorem F lrlJoinNames ((X W class) (a set)) "lrlJoin X mz W -> (a e. lt_names W <-> a e. lt_names X)"
			(named `(bitrd (La1i (!! lnNamesAt v1 xSetS)) (bitrd (!! exeqd v1 lrl_joinAll) (La1i (ibii (bi2i (!! lnNamesAt v1 xSetS)) (bi1i (!! lnNamesAt v1 xSetS))))))))
		(theorem F lrl_joinAfter ((J K E X W class)) #"lrlJoin X mz W /\ lrl_after J K E X -> lrl_after J K E W"
			(named `(!! iald x1 (!! iald k1 (!! iald j1 (exp ,(cases* '(Lmpd anr (Lsyl lrlAfterOf (Lsyl anr anl)))
				`(orld (iand ,(fst 'anr) (mpbird (Lsyl lrl_joinAll ,(downs 2 'anl)) ,(snd 'anr))))
				`(orrd (iand ,(fst 'anr) (mpbird (noteqd (Lsyl lrlJoinNames ,(downs 2 'anl))) ,(snd 'anr)))))))))))
))
