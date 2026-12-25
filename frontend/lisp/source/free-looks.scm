# States related to 1 eager state can't look at suspensions without an end
(define-library (frontend lisp source free-looks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp source fine) add-theorem add-lifted fine show takes makes)
		(only (frontend lisp source free-relation) same add-related)
		(prefix (only (frontend lisp source free-places) F) frontend/lisp/source/free-places:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-looks"))
		(import-unit F frontend/lisp/source/free-places:F)
		(define (same-on a b) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,a ,b))))
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))

		# -- L and M are the same but for 1 suspension at any depth of L, where M has a head form
		(def F local lfkRow ((i y set) (dummy a b d l m set)) wff
			(flat #"E. l E. m (y = pr l m /\ (lfwSus l /\ lfcHead m)) \/ E. a E. b E. d (pr a b e. i /\ y = pr (lm_pair a d) (lm_pair b d)) \/
				E. a E. b E. d (pr a b e. i /\ y = pr (lm_pair d a) (lm_pair d b)) \/ E. a E. b E. d (pr a b e. i /\ y = pr (lp_typed d a) (lp_typed d b))"))
		(def F local lfkRule ((dummy i y set)) class #"relationClass i y (lfkRow i y)")
		(def F local lfkRep ((L M class)) wff #"sx_ind lfkRule (pr L M)")
		(theorem F lfkRowC ((i y j x set)) #"i = j /\ y = x -> (lfkRow i y <-> lfkRow j x)" (proof (by congr)))
		(theorem F lfkRowAt ((i y set)) #"iterEdge i y lfkRule <-> lfkRow i y" `(!! relationAt i1 y1 (exp (Lsyl lfkRowC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F lfkMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lfkRow r y -> lfkRow s y" (proof (by decide lfwSus lfcHead)))
		(theorem F lfkMono () #"sx_mono lfkRule" (grows 'lfkRowAt 'lfkMore))
		(theorem F lfkRepC ((L M A B class)) #"L = A /\ M = B -> (lfkRep L M <-> lfkRep A B)" (proof (by congr)))
		(theorem F lfkSusC ((A B class)) #"A = B -> (lfwSus A <-> lfwSus B)" (proof (by congr)))
		(theorem F lfkHereAt ((l m y i set)) #"(lfwSus l /\ lfcHead m) /\ y = pr l m -> lfkRow i y"
			(with-dummies (d1 d2 d3) `(orld (orld (orld (!! xPut l1 (! xSetS l) (!! xPut m1 (! xSetS m)
				(iand ,(tr (snd (up 2)) `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))
					(iand (mpbird (Lsyl lfkSusC ,(at 2 1)) ,(fst (fst (up 2)))) (mpbird (Lsyl lfcHeadC ,(at 2 2)) ,(snd (fst (up 2)))))))))))))
		(theorem F lfkHere ((l m set)) #"lfwSus l /\ lfcHead m -> lfkRep l m"
			`(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfkRowAt) lfkHereAt)))) Lid (La1i (xSetP xSetS xSetS))))
		(define parts '((First (lm_pair _ d) 2 #true) (Rest (lm_pair d _) 2 #false) (Typed (lp_typed d _) 11 #false)))
		(define F
			(fold
				(λ (u p)
					(lets ((n (λ (s) (string->symbol (str s (car p)))))
							(on (λ (x) (map (λ (y) (if (eq? y '_) x y)) (cadr p))))
							(tag (caddr p)) (t (λ (x) (cons tag (if (cadddr p) (cons x 'd) (cons 'd x)))))
							(u (add-theorem u (n "lfkAt") '((a b d x z w y i set))
									(str "((((((lfkRep a b /\\ x = pr a b) /\\ z = pr a b) /\\ w = pr a b) /\\ y = pr " (show (on 'a)) " " (show (on 'b)) ") /\\ x es. i) /\\ z es. i) /\\ w es. i -> lfkRow i y")
									'(:steps (by decide lfkRep lfwSus lfcHead))))
							(u (add-theorem u (n "lfkIn") '((a b d set)) (str "lfkRep a b -> lfkRep " (show (on 'a)) " " (show (on 'b)))
									`(!! lfrCloseAny x z w y i ,(tset (cons (t 'a) (t 'b))) (iand Lid (iand Lid Lid)) (Lsyl (bi2i lfkRowAt) ,(n "lfkAt"))))))
						(add-lifted u (n "lfkMk") (n "lfkIn") '(a b d) (λ (o) (str "lfkRep " (o 'a) " " (o 'b))) (λ (o) (str "lfkRep " (show (o (on 'a))) " " (show (o (on 'b))))))))
				F parts))
		# and there is no other way
		(def F local lfkFirst ((L M class) (dummy a b d set)) wff #"E. a E. b E. d ((L = lm_pair a d /\ M = lm_pair b d) /\ lfkRep a b)")
		(def F local lfkRest ((L M class) (dummy a b d set)) wff #"E. a E. b E. d ((L = lm_pair d a /\ M = lm_pair d b) /\ lfkRep a b)")
		(def F local lfkTyped ((L M class) (dummy a b d set)) wff #"E. a E. b E. d ((L = lp_typed d a /\ M = lp_typed d b) /\ lfkRep a b)")
		(def F local lfkShape ((L M class)) wff #"((lfwSus L /\ lfcHead M) \/ lfkFirst L M) \/ (lfkRest L M \/ lfkTyped L M)")
		(theorem F lfkOutFrom ((l m x1 j1 set) (bound z1 set)) #"(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfkRule) /\ lfkRow j1 x1) /\ x1 = pr l m -> lfkShape l m"
			(proof (by decide lfwSus lfcHead (same lfkSusC lfcHeadC))))
		(theorem F lfkOut ((l m set)) #"lfkRep l m -> lfkShape l m"
			`(!! sxuInv x1 j1 z1 lfkMono (Lsyl (!! lfkOutFrom z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfkRowAt) ,(snd 'anl))) anr))))

		# -- Steps of this kind between what is related to 1 value Z, and that they end
		(def F local lfkStep ((Z class) (dummy s t set)) class (str "relationClass s t ((" (same 0 's 'Z) " /\\ " (same 0 't 'Z) ") /\\ lfkRep s t)"))
		(theorem F lfkStepAt ((z s t set)) (str "iterEdge s t (lfkStep z) <-> (" (same 0 's 'z) " /\\ " (same 0 't 'z) ") /\\ lfkRep s t")
			`(!! relationAt a b (exp (aneqd (aneqd ,(same-on (eqs 'anl) refl) ,(same-on (eqs 'anr) refl)) (Lsyl lfkRepC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(def F local lfkQuiet ((Z class) (dummy s set)) wff #"A. s ~ run_endless (lfkStep Z) s")
		(theorem F lfkQuietUse ((z s set)) #"lfkQuiet z /\ run_endless (lfkStep z) s -> mz = u1"
			(inst '(s1) '(s) 'anl (λ (p) `(sylc absurd ,p (mpbird (Lsyl lfpOnC (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1)))))))
		# from an endless run from X, and that each of C has a step to another of C
		(define far1 '(La1i (ax_mp mEqId ioR0)))
		(define rules '(same lfkRepC lfkSusC lfcHeadC))

		# a pair: its 2 parts take their steps in any order
		(def F local lfkPart ((Y A D class) (dummy l set)) wff #"E. l (l = lm_pair A D /\ run_endless (lfkStep Y) l)")
		(def F local lfkFirstGoes ((W A Y D class) (dummy b set)) wff (str "E. b (W = lm_pair b D /\\ ((" (same 0 'A 'Y) " /\\ " (same 0 'b 'Y) ") /\\ lfkRep A b))"))
		(def F local lfkRestGoes ((W D Y A class) (dummy b set)) wff (str "E. b (W = lm_pair A b /\\ ((" (same 0 'D 'Y) " /\\ " (same 0 'b 'Y) ") /\\ lfkRep D b))"))
		(define F
			(add-related F 'lfkPairStep '((l w y y1 y2 a d set))
				(str "(((" (same 0 'l 'y) " /\\ " (same 0 'w 'y) ") /\\ lfkShape l w) /\\ (y = lm_pair y1 y2 /\\ l = lm_pair a d)) -> lfkFirstGoes w a y1 d \\/ lfkRestGoes w d y2 a")
				'lfkRep 'lfcHead rules))
		(theorem F lfkPartC ((Y A B D E class)) #"A = B /\ D = E -> (lfkPart Y A D <-> lfkPart Y B E)" (proof (by congr)))
		(theorem F lfkPartIn ((y w a d set)) #"w = lm_pair a d /\ run_endless (lfkStep y) w -> lfkPart y a d"
			`(!! xPut l (! xSetS w) (iand ,(tr 'anr (fst (up 1))) (mpbird (Lsyl lfpOnC (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1))))))
		(def F local lfkAlong ((Y A class) (dummy d set)) wff #"E. d lfkPart Y A d")
		(theorem F lfkAlongC ((Y A B class)) #"A = B -> (lfkAlong Y A <-> lfkAlong Y B)" (proof (by congr)))
		(theorem F lfkAlongIn ((y a d set)) #"lfkPart y a d -> lfkAlong y a" `(!! xPut d1 (! xSetS d) (mpbird (Lsyl lfkPartC (iand ,refl anr)) ,(up 1))))
		(def F local lfkTurn ((y z a set) (dummy b set)) wff #"E. b (iterEdge a b (lfkStep z) /\ lfkAlong y b)")
		(def F local lfkMoves ((y z a d set) (dummy b set)) wff #"E. b (iterEdge d b (lfkStep z) /\ lfkPart y a b)")
		(theorem F lfkPartNext ((y y1 y2 a d set)) #"y = lm_pair y1 y2 /\ lfkPart y a d -> lfkTurn y y1 a \/ lfkMoves y y2 a d"
			(open 'anr
				(list '(l)
					(open `(Lsyl lfmRunNext ,(snd 'anr))
						(list '(w)
							(note `(Lsyl (bi1i lfkStepAt) ,(fst 'anr))
								(let ((edge `(Lsyl (bi2i lfkStepAt) ,(snd 'anr))) (part `(Lsyl lfkPartIn (iand ,(fst 'anr) ,(snd (at 5 2))))))
									(cases* `(Lsyl lfkPairStep (iand (iand ,(fst (at 3 3)) (Lsyl lfkOut ,(snd (at 3 3)))) (iand ,(fst (up 3)) ,(fst (at 3 1)))))
										(open 'anr (list '(b) `(orld ,(ex '(b) `(iand ,edge (Lsyl lfkAlongIn ,part))))))
										(open 'anr (list '(b) `(orrd ,(ex '(b) `(iand ,edge ,part)))))))))))))
		(def F local lfkRests ((y a set) (dummy d set)) class #"{d | lfkPart y a d}")
		(theorem F lfkRestsAt ((y a d set) (bound u v set)) #"d ec. lfkRests y a <-> lfkPart y a d" `(!! lvBeta u v (Lsyl lfkPartC (iand ,refl (bi2i mSetEq)))))
		(theorem F lfkRestFar ((y y1 y2 a set)) #"y = lm_pair y1 y2 /\ ~ lfkTurn y y1 a -> lfmAllFar (lfkStep y2) (lfkRests y a)"
			`(!! iald c (exp ,(cases* `(Lsyl lfkPartNext (iand ,(fst 'anl) (Lsyl (bi1i (!! lfkRestsAt u v)) anr)))
						`(sylc absurd ,(snd (fst (up 1))) anr)
						(open 'anr (list '(b) (ex '(b) `(iand (Lsyl (bi2i (!! lfkRestsAt u v)) ,(snd 'anr)) (Lsyl lfpFarOf (iand ,(fst 'anr) ,far1))))))))))
		(theorem F lfkTurns ((y y1 y2 a d set)) #"(y = lm_pair y1 y2 /\ lfkQuiet y2) /\ lfkPart y a d -> lfkTurn y y1 a"
			(cases* '(La1i (! em (lfkTurn y y1 a)))
				'anr
				(never `(Lsyl lfkQuietUse (iand ,(snd (fst (up 1)))
							(Lsyl lfmEndless (iand (Lsyl (bi2i (!! lfkRestsAt u v)) ,(snd (up 1))) (Lsyl lfkRestFar (iand ,(fst (fst (up 1))) anr)))))))))
		(def F local lfkFirsts ((y set) (dummy a set)) class #"{a | lfkAlong y a}")
		(theorem F lfkFirstsAt ((y a set) (bound u v set)) #"a ec. lfkFirsts y <-> lfkAlong y a" '(!! lvBeta u v (Lsyl lfkAlongC (bi2i mSetEq))))
		(theorem F lfkFirstFar ((y y1 y2 set)) #"y = lm_pair y1 y2 /\ lfkQuiet y2 -> lfmAllFar (lfkStep y1) (lfkFirsts y)"
			`(!! iald c (exp ,(open '(Lsyl (bi1i (!! lfkFirstsAt u v)) anr)
						(list '(d)
							(open `(Lsyl lfkTurns (iand ,(fst (up 1)) anr))
								(list '(b) (ex '(b) `(iand (Lsyl (bi2i (!! lfkFirstsAt u v)) ,(snd 'anr)) (Lsyl lfpFarOf (iand ,(fst 'anr) ,far1)))))))))))
		(theorem F lfkPairNo ((y y1 y2 a d set)) #"(y = lm_pair y1 y2 /\ (lfkQuiet y1 /\ lfkQuiet y2)) /\ lfkPart y a d -> mz = u1"
			`(Lsyl lfkQuietUse (iand ,(fst (snd 'anl))
				(Lsyl lfmEndless (iand (Lsyl (bi2i (!! lfkFirstsAt u v)) (Lsyl lfkAlongIn anr)) (Lsyl lfkFirstFar (iand ,(fst 'anl) ,(snd (snd 'anl)))))))))

		# a typed value: only what is in it takes steps
		(def F local lfkInner ((Y N X class) (dummy l set)) wff #"E. l (l = lp_typed N X /\ run_endless (lfkStep Y) l)")
		(def F local lfkIn ((Y X class) (dummy n set)) wff #"E. n lfkInner Y n X")
		(theorem F lfkInnerC ((Y N M X Z class)) #"N = M /\ X = Z -> (lfkInner Y N X <-> lfkInner Y M Z)" (proof (by congr)))
		(theorem F lfkInC ((Y X Z class)) #"X = Z -> (lfkIn Y X <-> lfkIn Y Z)" (proof (by congr)))
		(theorem F lfkInIn ((y w n x set)) #"w = lp_typed n x /\ run_endless (lfkStep y) w -> lfkIn y x"
			`(!! xPut n1 (! xSetS n) (!! xPut l (! xSetS w)
				(iand ,(tr 'anr (tr (fst (up 2)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,refl)))) (mpbird (Lsyl lfpOnC (Lsyl (bi1i mSetEq) anr)) ,(snd (up 2)))))))
		(def F local lfkInnerGoes ((W N X Y class) (dummy b set)) wff (str "E. b (W = lp_typed N b /\\ ((" (same 0 'X 'Y) " /\\ " (same 0 'b 'Y) ") /\\ lfkRep X b))"))
		(define F
			(add-related F 'lfkTypedStep '((l w y y1 y2 n x set))
				(str "(((" (same 0 'l 'y) " /\\ " (same 0 'w 'y) ") /\\ lfkShape l w) /\\ (y = lp_typed y1 y2 /\\ l = lp_typed n x)) -> lfkInnerGoes w n x y2")
				'lfkRep 'lfcHead rules))
		(def F local lfkInners ((y set) (dummy x set)) class #"{x | lfkIn y x}")
		(theorem F lfkInnersAt ((y x set) (bound u v set)) #"x ec. lfkInners y <-> lfkIn y x" '(!! lvBeta u v (Lsyl lfkInC (bi2i mSetEq))))
		(theorem F lfkInnerFar ((y y1 y2 set)) #"y = lp_typed y1 y2 -> lfmAllFar (lfkStep y2) (lfkInners y)"
			`(!! iald c (exp ,(open '(Lsyl (bi1i (!! lfkInnersAt u v)) anr)
						(list '(n l)
							(open `(Lsyl lfmRunNext ,(snd 'anr))
								(list '(w)
									(note `(Lsyl (bi1i lfkStepAt) ,(fst 'anr))
										(open `(Lsyl lfkTypedStep (iand (iand ,(fst (at 3 3)) (Lsyl lfkOut ,(snd (at 3 3)))) (iand ,(fst (up 3)) ,(fst (at 3 1)))))
											(list '(b)
												(ex '(b) `(iand (Lsyl (bi2i (!! lfkInnersAt u v)) (Lsyl lfkInIn (iand ,(fst 'anr) ,(snd (at 4 2)))))
														(Lsyl lfpFarOf (iand (Lsyl (bi2i lfkStepAt) ,(snd 'anr)) ,far1))))))))))))))
		(theorem F lfkTypedNo ((y y1 y2 x set)) #"(y = lp_typed y1 y2 /\ lfkQuiet y2) /\ lfkIn y x -> mz = u1"
			`(Lsyl lfkQuietUse (iand ,(snd 'anl) (Lsyl lfmEndless (iand (Lsyl (bi2i (!! lfkInnersAt u v)) anr) (Lsyl lfkInnerFar ,(fst 'anl)))))))

		# any value, if it is so for its parts
		(def F local lfkGood ((Y class) (dummy a b set)) wff
			#"A. a A. b ((Y = lm_pair a b -> lfkQuiet a /\ lfkQuiet b) /\ (Y = lp_typed a b -> lfkQuiet b))")
		(def F local lfkPairs ((Y L class) (dummy a b c d set)) wff #"E. a E. b E. c E. d (Y = lm_pair a b /\ L = lm_pair c d)")
		(def F local lfkTypeds ((Y L class) (dummy a b c d set)) wff #"E. a E. b E. c E. d (Y = lp_typed a b /\ L = lp_typed c d)")
		(define F
			(add-related F 'lfkKinds '((l w y set)) (str "((" (same 0 'l 'y) " /\\ " (same 0 'w 'y) ") /\\ lfkShape l w) /\\ ~ lfwSus l -> lfkPairs y l \\/ lfkTypeds y l") 'lfkRep 'lfwSus rules))
		(theorem F lfkNotSus ((l set)) #"lfcHead l -> ~ lfwSus l" 'Lid)
		(define F (add-theorem F 'lfkFromSus '((l w set)) #"lfwSus l /\ lfkShape l w -> lfcHead w" `(:steps (by decide lfcHead lfkRep ,rules))))
		(theorem F lfkHeadOf ((l set)) #"~ lfwSus l -> lfcHead l" 'Lid)
		(theorem F lfkHeadNo ((y l set)) #"(lfkGood y /\ run_endless (lfkStep y) l) /\ lfcHead l -> mz = u1"
			(open `(Lsyl lfmRunNext ,(snd 'anl))
				(list '(w)
					(note `(Lsyl (bi1i lfkStepAt) ,(fst 'anr))
						(let ((by (λ (no side in)
										(open 'anr
											(list '(a b c d)
												`(Lsyl ,no (iand (iand ,(fst 'anr) (Lmpd ,(fst 'anr) (Lsyl ,side (Lsyl (!! eal b) (Lsyl (!! eal a) ,(fst (fst (up 4))))))))
														(Lsyl ,in (iand ,(snd 'anr) ,(snd (fst (up 4))))))))))))
							(cases* `(Lsyl lfkKinds (iand (iand ,(fst (at 2 2)) (Lsyl lfkOut ,(snd (at 2 2)))) (Lsyl lfkNotSus ,(snd (up 2)))))
								(by 'lfkPairNo 'anl 'lfkPartIn)
								(by 'lfkTypedNo 'anr 'lfkInIn)))))))
		(theorem F lfkAnyNo ((y l set)) #"lfkGood y /\ run_endless (lfkStep y) l -> mz = u1"
			(cases* '(La1i (! em (lfwSus l)))
				(open `(Lsyl lfmRunNext ,(snd (up 1)))
					(list '(w)
						`(Lsyl lfkHeadNo (iand (iand ,(fst (up 2)) ,(snd 'anr))
								(Lsyl lfkFromSus (iand ,(at 2 1) (Lsyl lfkOut ,(snd (list 'Lsyl '(bi1i lfkStepAt) (fst 'anr))))))))))
				`(Lsyl lfkHeadNo (iand ,(up 1) (Lsyl lfkHeadOf anr)))))
		(theorem F lfkQuietIn ((y set)) #"lfkGood y -> lfkQuiet y" `(!! iald s (Lsyl inot (exp ,(never 'lfkAnyNo)))))

		# so for all fine values
		(def F local lfkCalm ((T class) (dummy y set)) wff #"A. y (T = pr mz y -> lfkQuiet y)")
		(def F local lfkCalms ((dummy t set)) class #"{t | lfkCalm t}")
		(theorem F lfkQuietC ((A B class)) #"A = B -> (lfkQuiet A <-> lfkQuiet B)" (proof (by congr)))
		(theorem F lfkCalmC ((T S class)) #"T = S -> (lfkCalm T <-> lfkCalm S)" (proof (by congr)))
		(theorem F lfkCalmAt ((T class)) #"T e. lfkCalms -> lfkCalm T" '(!! sx_abE t v lfkCalmC))
		(theorem F lfkCalmIn ((y set)) #"lfkCalm y -> y ec. lfkCalms" '(bi2i (ax_mp mEqId (!! indBeta t lfkCalmC))))
		(theorem F lfkCalmUse ((y set)) #"pr mz y e. lfkCalms -> lfkQuiet y"
			(inst '(y1) '(y) 'lfkCalmAt (λ (p) `(mpbid (Lsyl lfkQuietC anr) (Lmpd (sylc xPairEq ,refl ,(sym 'anr)) ,p)))))
		(define (add-calm u name form says)
			(add-theorem u name '((i t y a b set) (bound z set)) (str "((A. z (z es. i -> z ec. lfkCalms) /\\ lfStep i t) /\\ t = pr mz y) /\\ y = " form " -> " says)
				'(:steps (by decide lfkQuiet (through lfkCalmUse) (same lfkQuietC)))))
		(define F (add-calm (add-calm F 'lfkCalmPair "lm_pair a b" "lfkQuiet a /\\ lfkQuiet b") 'lfkCalmTyped "lp_typed a b" "lfkQuiet b"))
		(theorem F lfkCalmAll ((X class)) #"sx_ind lfRule X -> X e. lfkCalms"
			`(!! sx_indInd2 i t z (exp (Lsyl lfkCalmIn (!! iald y (exp (Lsyl lfkQuietIn (!! iald a (!! iald b
				,(let ((by (λ (lemma) `(exp (Lsyl (!! ,lemma z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lfStepAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))
					`(iand ,(by 'lfkCalmPair) ,(by 'lfkCalmTyped))))))))))))
		(theorem F lfkCalmFine ((y set)) (str (fine 0 'y) " -> lfkQuiet y") '(Lsyl lfkCalmUse lfkCalmAll))

		# -- A look is such a step in what is called and its arguments, or in the action
		(def F local lfkGives ((T class) (dummy l m r v set)) wff #"A. r A. v A. l A. m (T = lf_put r v l m -> lfwSus r /\ lfcHead v -> lfkRep l m)")
		(def F local lfkGiven ((dummy t set)) class #"{t | lfkGives t}")
		(theorem F lfkGivesC ((T S class)) #"T = S -> (lfkGives T <-> lfkGives S)" (proof (by congr)))
		(theorem F lfkGivesAt ((T class)) #"T e. lfkGiven -> lfkGives T" '(!! sx_abE t v lfkGivesC))
		(theorem F lfkGivesIn ((y set)) #"lfkGives y -> y ec. lfkGiven" '(bi2i (ax_mp mEqId (!! indBeta t lfkGivesC))))
		(theorem F lfkGivesUse ((r v l m set)) #"lf_put r v l m e. lfkGiven /\ (lfwSus r /\ lfcHead v) -> lfkRep l m"
			(inst '(r1 v1 l1 m1) '(r v l m) '(Lsyl lfkGivesAt anl)
				(λ (p)
					`(mpbid (Lsyl lfkRepC (iand ,(at 4 3) ,(at 4 4)))
						(Lmpd (iand (mpbird (Lsyl lfkSusC ,(at 4 1)) ,(fst (snd (up 4)))) (mpbird (Lsyl lfcHeadC ,(at 4 2)) ,(snd (snd (up 4)))))
							(Lmpd (sylc xPairEq (sylc xPairEq ,(sym (at 4 1)) ,(sym (at 4 2))) (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))) ,p))))))
		(define (add-rep u name binders stmt . more)
			(add-theorem u name binders stmt
				`(:steps (by decide lfkRep lfwSus lfcHead ,@more (back lfkHere lfkMkFirst lfkMkRest lfkMkTyped) ,rules))))
		(define given " /\\ (lfwSus r /\\ lfcHead v) -> ")
		(define F
			(add-rep F 'lfkListStep '((i y r v l m set) (bound z set)) (str "((A. z (z es. i -> z ec. lfkGiven) /\\ lfePut i y) /\\ y = lf_put r v l m)" given "lfkRep l m")
				'(through lfkGivesUse)))
		(theorem F lfkListAll ((X class)) #"sx_ind lf_putRule X -> X e. lfkGiven"
			`(!! sx_indInd2 i y z (exp (Lsyl lfkGivesIn (!! iald r (!! iald v (!! iald l (!! iald m (exp (exp
				(Lsyl (!! lfkListStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lfePutAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))))))))
		(theorem F lfkList ((r v l m set)) (str "lf_inList r v l m" given "lfkRep l m") '(Lsyl lfkGivesUse (anim1 lfkListAll)))
		(define F (add-rep F 'lfkArgs '((r v a b set)) (str "lf_inArgs r v a b" given "lfkRep a b") 'lf_inList '(through lfkList)))
		(define F (add-rep F 'lfkCall '((f r v a b set)) (str "lf_inCall f r v a b" given "lfkRep a b") 'lf_inList 'lf_inArgs '(through lfkList lfkArgs)))
		(define F (add-rep F 'lfkAction '((r v a b set)) (str "lf_inAction r v a b" given "lfkRep a b") 'lf_inArgs '(through lfkArgs)))
		(def F local lfkFuns ((S T class) (dummy f g a k set)) wff #"E. f E. g E. a E. k ((S = lm_ap f a k /\ T = lm_ap g a k) /\ lfkRep f g)")
		(def F local lfkTakes ((S T class) (dummy f a b k set)) wff #"E. f E. a E. b E. k ((S = lm_ap f a k /\ T = lm_ap f b k) /\ lfkRep a b)")
		(def F local lfkRuns ((S T class) (dummy a b k set)) wff
			#"E. a E. b E. k ((S = lm_rt (lm_one a) (pr lm_kRun k) /\ T = lm_rt (lm_one b) (pr lm_kRun k)) /\ lfkRep a b)")
		(define F
			(add-rep F 'lfkLooks '((r v s t set)) (str "lf_looks r v s t" given "(lfkFuns s t \\/ lfkTakes s t) \\/ lfkRuns s t") 'lf_inCall 'lf_inAction '(through lfkCall lfkAction)))

		# -- What of a state is looked at: what is called with its arguments as a pair, or the action
		(def F local lfkCore ((S P class) (dummy f a k set)) wff #"E. f E. a E. k (S = lm_ap f a k /\ P = lm_pair f a)")
		(def F local lfkDeed ((S P class) (dummy a k set)) wff #"E. a E. k (S = lm_rt (lm_one a) (pr lm_kRun k) /\ P = a)")
		(def F local lfkNext ((T P C class) (dummy q set)) wff (str "E. q ((lfkCore T q \\/ lfkDeed T q) /\\ ((" (same 0 'P 'C) " /\\ " (same 0 'q 'C) ") /\\ lfkRep P q))"))
		(def F local lfkOfs ((S P class)) wff #"lfkCore S P \/ lfkDeed S P")
		(define near (str "(" (same 6 's 'z) " /\\ " (same 6 't 'z) ")"))
		# the same with the parts of T by their names
		(def F local lfkNextAp ((T P C class) (dummy f a k set)) wff
			(str "E. f E. a E. k (T = lm_ap f a k /\\ ((" (same 0 'P 'C) " /\\ " (same 0 '(lm_pair f a) 'C) ") /\\ lfkRep P (lm_pair f a)))"))
		(def F local lfkNextRt ((T P C class) (dummy a k set)) wff
			(str "E. a E. k (T = lm_rt (lm_one a) (pr lm_kRun k) /\\ ((" (same 0 'P 'C) " /\\ " (same 0 'a 'C) ") /\\ lfkRep P a))"))
		(define (add-next u name how of like)
			(add-related u name '((s t z p c set)) (str "((" near " /\\ " how " s t) /\\ " of " s p) /\\ " of " z c -> " like " t p c")
				'lfkRep '(back lfkMkFirst lfkMkRest) '(same lfkRepC)))
		(define F
			(add-next (add-next (add-next F 'lfkNextFun "lfkFuns" "lfkCore" "lfkNextAp") 'lfkNextTakes "lfkTakes" "lfkCore" "lfkNextAp") 'lfkNextRun "lfkRuns" "lfkDeed" "lfkNextRt"))
		# the other combinations are none
		(define (add-none u name how what)
			(add-related u name '((s t z p set)) (str "(" near " /\\ " how " s t) /\\ " what " p -> mz = u1") 'lfkRep))
		(define nones
			'((lfkNoFunL "lfkFuns" "lfkDeed s") (lfkNoFunR "lfkFuns" "lfkDeed z") (lfkNoTakesL "lfkTakes" "lfkDeed s") (lfkNoTakesR "lfkTakes" "lfkDeed z")
				(lfkNoRunL "lfkRuns" "lfkCore s") (lfkNoRunR "lfkRuns" "lfkCore z")))
		(define F (fold (λ (u n) (add-none u (car n) (cadr n) (caddr n))) F nones))
		(def F local lfkHow ((S T class)) wff #"(lfkFuns S T \/ lfkTakes S T) \/ lfkRuns S T")
		(theorem F lfkLookedAs ((s t set)) #"lfqLooked s t -> lfkHow s t"
			(open 'Lid
				(list '(e g v)
					`(!! opsUse r (La1i ,(tset '(12 e . g)))
						(Lsyl lfkLooks (iand (mpbird (Lsyl lfcLooksC (iand anr (iand ,refl (iand ,refl ,refl)))) ,(snd (at 2 1)))
							(iand ,(ex '(e g) 'anr) ,(fst (at 2 1)))))))))
		(define F (add-theorem F 'lfkCoreIn '((t q f a k set)) #"t = lm_ap f a k /\ q = lm_pair f a -> lfkCore t q" '(:steps (by decide))))
		(define F (add-theorem F 'lfkDeedIn '((t q a k set)) #"t = lm_rt (lm_one a) (pr lm_kRun k) /\ q = a -> lfkDeed t q" '(:steps (by decide))))
		(define (as-pair i) `(sylc xPairEq ,refl ,(sym i)))
		(theorem F lfkFromAp ((t p c set)) #"lfkNextAp t p c -> lfkNext t p c"
			(open 'Lid
				(list '(f a k)
					`(!! xPut q ,(tset '(2 f . a))
						(iand (orld (Lsyl lfkCoreIn (iand ,(fst (at 2 1)) anr)))
							(iand (iand ,(fst (fst (snd (at 2 1)))) (mpbird ,(same-on 'anr refl) ,(snd (fst (snd (at 2 1))))))
								(mpbird (Lsyl lfkRepC (iand ,refl anr)) ,(snd (snd (at 2 1))))))))))
		(theorem F lfkFromRt ((t p c set)) #"lfkNextRt t p c -> lfkNext t p c"
			(open 'Lid (list '(a k) (ex '(a) `(iand (orrd (Lsyl lfkDeedIn (iand ,(fst 'anr) ,refl))) ,(snd 'anr))))))
		(theorem F lfkGoes ((s t z p c set)) (str "((" near " /\\ lfkHow s t) /\\ lfkOfs s p) /\\ lfkOfs z c -> lfkNext t p c")
			(let ((by
						(λ (d from step wrong-l wrong-r run?)
							# D facts are behind the premise, the last is the kind
							(lets ((here (λ (k) (let ((m (+ d k))) `(iand ,(fst (fst (fst (up m)))) ,(at m d)))))
									(choose (λ (p good wrong k) (let ((bad (never `(Lsyl ,wrong (iand ,(here k) anr))))) (if run? (cases* p bad good) (cases* p good bad))))))
								(choose (snd (fst (up d)))
									(choose (snd (up (+ d 1))) `(Lsyl ,from (Lsyl ,step (iand (iand ,(here 2) ,(at 2 1)) anr))) wrong-r 2)
									wrong-l 1)))))
				(cases* (snd (fst (fst 'Lid)))
					(cases* 'anr (by 2 'lfkFromAp 'lfkNextFun 'lfkNoFunL 'lfkNoFunR #false) (by 2 'lfkFromAp 'lfkNextTakes 'lfkNoTakesL 'lfkNoTakesR #false))
					(by 1 'lfkFromRt 'lfkNextRun 'lfkNoRunL 'lfkNoRunR #true))))

		# so an endless run of looks is 1 of such steps in that part
		(def F local lfkHas ((Z P class) (dummy s set)) wff #"E. s (lfkOfs s P /\ run_endless (lfqLook Z) s)")
		(theorem F lfkHasC ((Z P Q class)) #"P = Q -> (lfkHas Z P <-> lfkHas Z Q)" (proof (by congr)))
		(def F local lfkCores ((z set) (dummy p set)) class #"{p | lfkHas z p}")
		(theorem F lfkCoresAt ((z p set) (bound u v set)) #"p ec. lfkCores z <-> lfkHas z p" '(!! lvBeta u v (Lsyl lfkHasC (bi2i mSetEq))))
		(theorem F lfkCoreFar ((z c set)) #"lfkOfs z c -> lfmAllFar (lfkStep c) (lfkCores z)"
			`(!! iald x (exp ,(open '(Lsyl (bi1i (!! lfkCoresAt u v)) anr)
						(list '(s)
							(open `(Lsyl lfmRunNext ,(snd 'anr))
								(list '(w)
									(note `(Lsyl (bi1i lfqLookAt) ,(fst 'anr))
										(open `(Lsyl lfkGoes (iand (iand (iand ,(fst (at 3 3)) (Lsyl lfkLookedAs ,(snd (at 3 3)))) ,(fst (at 3 1))) ,(fst (up 3))))
											(list '(q)
												(ex '(q) `(iand (Lsyl (bi2i (!! lfkCoresAt u v)) ,(ex '(w) `(iand ,(fst 'anr) ,(snd (at 4 2)))))
														(Lsyl lfpFarOf (iand (Lsyl (bi2i lfkStepAt) ,(snd 'anr)) ,far1))))))))))))))
		(theorem F lfkOfsC ((S T P class)) #"S = T -> (lfkOfs S P <-> lfkOfs T P)" (proof (by congr)))
		(theorem F lfkEnds ((s z p c set)) (str "((lfkOfs s p /\\ lfkOfs z c) /\\ " (fine 0 'c) ") /\\ run_endless (lfqLook z) s -> mz = u1")
			`(Lsyl lfkQuietUse (iand (Lsyl lfkCalmFine ,(snd 'anl))
				(Lsyl lfmEndless (iand (Lsyl (bi2i (!! lfkCoresAt u v)) (!! xPut s1 (! xSetS s)
							(iand (mpbird (Lsyl lfkOfsC anr),(fst (fst (fst (up 1))))) (mpbird (Lsyl lfpOnC (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1))))))
						(Lsyl lfkCoreFar ,(snd (fst 'anl))))))))
		(def F local lfkTwoAp ((S Z class) (dummy f a k g b l set)) wff
			(str "E. f E. a E. k E. g E. b E. l ((S = lm_ap f a k /\\ Z = lm_ap g b l) /\\ " (fine 0 '(lm_pair g b)) ")"))
		(def F local lfkTwoRt ((S Z class) (dummy a k b l set)) wff
			(str "E. a E. k E. b E. l ((S = lm_rt (lm_one a) (pr lm_kRun k) /\\ Z = lm_rt (lm_one b) (pr lm_kRun l)) /\\ " (fine 0 'b) ")"))
		(define F
			(fold
				(λ (u n)
					(add-related u (car n) '((s t z set)) (str "(" near " /\\ " (cadr n) " s t) /\\ " (fine 6 'z) " -> " (caddr n) " s z") 'lfkRep (cons 'through takes) (cons 'back makes)))
				F '((lfkTwoFun "lfkFuns" "lfkTwoAp") (lfkTwoTakes "lfkTakes" "lfkTwoAp") (lfkTwoRun "lfkRuns" "lfkTwoRt"))))
		(theorem F lfkEndAp ((s z set)) #"lfkTwoAp s z /\ run_endless (lfqLook z) s -> mz = u1"
			(open 'anl
				(list '(f a k g b l)
					`(!! opsUse p (La1i ,(tset '(2 f . a))) (!! opsUse c (La1i ,(tset '(2 g . b)))
						(Lsyl lfkEnds (iand (iand
							(iand (orld (Lsyl lfkCoreIn (iand ,(fst (fst (at 3 1))) ,(at 3 2)))) (orld (Lsyl lfkCoreIn (iand ,(snd (fst (at 3 1))) ,(at 3 3)))))
							(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(at 3 3))) ,(snd (at 3 1)))) ,(snd (up 3)))))))))
		(theorem F lfkEndRt ((s z set)) #"lfkTwoRt s z /\ run_endless (lfqLook z) s -> mz = u1"
			(open 'anl
				(list '(a k b l)
					`(Lsyl lfkEnds (iand (iand
						(iand (orrd (Lsyl lfkDeedIn (iand ,(fst (fst 'anr)) ,refl))) (orrd (Lsyl lfkDeedIn (iand ,(snd (fst 'anr)) ,refl))))
						,(snd 'anr)) ,(snd (up 1)))))))
		(theorem F lfkLookNo ((s z set)) #"mz = mz /\ run_endless (lfqLook z) s -> mz = u1"
			(open '(Lsyl lfmRunNext anr)
				(list '(w)
					(note `(Lsyl (bi1i lfqLookAt) ,(fst 'anr))
						(let ((by (λ (d end two) `(Lsyl ,end (iand (Lsyl ,two (iand (iand ,(fst (at (+ d 2) 2)) anr) (Lsyl lfrRight6 (Lsyl lfrRightAll ,(fst (fst (at (+ d 2) 2))))))) ,(snd (up (+ d 2))))))))
							(cases* `(Lsyl lfkLookedAs ,(snd 'anr))
								(cases* 'anr (by 2 'lfkEndAp 'lfkTwoFun) (by 2 'lfkEndAp 'lfkTwoTakes))
								(by 1 'lfkEndRt 'lfkTwoRun)))))))
		(theorem F lfkLooksEnd () #"lfqLooks" `(ax_mp tru (!! iald s (!! iald z (Lsyl inot (exp ,(never '(Lsyl lfkLookNo (iand (La1i mEqId) anr)))))))))

		# -- So with free-match.scm and free-places.scm: no allowed run from what is related to an eager state goes on forever, if the eager one ends well
		(theorem F lfkGivenAll () #"lfqGiven" '(ax_mp tru (iand (iand (La1i lfwMatches) (La1i lfvPlaces)) (iand (La1i lfwWaits) (La1i lfkLooksEnd)))))
		(theorem F lfkStops ((s z set)) (str "(lfmOk z /\\ ~ run_endless lfmEager z) /\\ " (same 6 's 'z) " -> ~ run_endless lfmFree s")
			'(Lsyl lfqEnds (anim1 (iand (La1i lfkGivenAll) Lid))))
	))
