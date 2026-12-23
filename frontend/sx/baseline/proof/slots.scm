# The slots of the stack: the last one, and those under a number of others
(define-library (frontend sx baseline proof slots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx source tac) the meet at-of clashed ialds exps all* inst)
		(only (frontend sx source good) rule-at rule-mono rule-inv)
		(only (frontend sx source match) ind-by hyp-in)
		(only (frontend sx text terms) open)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx source det) F) frontend/sx/source/det:)
		(prefix (only (frontend sx baseline proof routines) F) frontend/sx/baseline/proof/routines:))
	(export F get get2 step ih names-by drops drop-at pushes push-at push-inv derived val-set)
	(begin
		(define F (unit "frontend/sx/baseline/proof/slots"))
		(import-unit F frontend/sx/baseline/proof/routines:F)
		(import-unit F frontend/sx/source/det:F)
		(define V 'xSetS)
		(define F (congr-lemmas F '((skd_slot 3 #t) (skd_slotsRule 2 #f) (sx_ind 2 #t) (skd_drop 3 #t) (skd_push 4 #t))))
		(define (next x) (the x 'smMsSet))
		(define (cong p) `(Lsyl sx_indCong ,p))

		(define slots `((() #false (0 . 0)) ((p1 x1 e1 z1) ((0 . 0) . m) (,(next 'mp) e1 . z1))))
		(theorem F skdSlotsAt ((H S class) (bound p1 x1 e1 z1 set) (i y set))
			#"iterEdge i y (skd_slotsRule H S) <-> y = pr mz mz \/ E. p1 E. x1 E. e1 E. z1 (((skv_is S p1 x1 /\ skd_slot H x1 e1) /\ pr p1 z1 e. i) /\ y = pr (ms p1) (pr e1 z1))"
			(rule-at slots))
		(define slots-at '(!! skdSlotsAt p1 x1 e1 z1))
		(theorem F skdSlotsMono ((H S class)) #"sx_mono (skd_slotsRule H S)" (rule-mono slots-at slots))
		(theorem F skdPop1 ((H S class) (w e r set) (bound p x set))
			#"sx_ind (skd_slotsRule H S) (pr w (pr e r)) -> E. p E. x ((skv_is S p x /\ skd_slot H x e) /\ (w = ms p /\ sx_ind (skd_slotsRule H S) (pr p r)))"
			(rule-inv slots-at 'skdSlotsMono slots '(w e . r)
				(λ (f derived q)
					`(!! xPut p (! xSetS p1) @ !! xPut x (! xSetS x1)
						,(renamed `((p . ,(at 2 1)) (x . ,(at 2 2)) (e . (Lsyl ,(f 'e) ,(up 2))) (r . (Lsyl ,(f 'r) ,(up 2)))) (λ (lf rl eq)
							`(iand ,(rl '(and (skv_is S p x) (skd_slot H x e)) `(Lsyl ,(fst q) ,(up 2)))
								(iand (mEqTrd (Lsyl ,(f 'w) ,(up 2)) ,(eq '(ms p)))
									,(rl '(sx_ind (skd_slotsRule H S) (pr p r)) `(Lsyl (!! smAllIn z) (iand (Lsyl ,(fst (fst (up 1))) ,(up 2)) (Lsyl ,(snd q) ,(up 2)))))))))))))
		(define ind-names '(q1 q2 q3 q4 q5))
		# the property OK of a tuple of the sets TS, at them: P of the names q1 .. for them, from OK -> P with the tuple's equation
		(define (get ts tuple p)
			(let ((names (take ind-names (length ts))))
				(named (inst names ts 'Lid (λ (h) (renamed (zip (λ (n i) (cons n (at (length ts) i))) names (iota 1 1 (+ 1 (length ts))))
					(λ (lf rl eq) (lf p `(Lmpd ,(eq tuple) ,h)))))))))
		(define (step names at . cases) (ialds names `(exp ,(apply open (cons `(Lsyl (bi1i ,at) (Lsyl anr anl)) cases)))))
		# in a case with the premise PREM: the property of the tuple of the premise, by GET
		(define (ih c get prem) `(Lsyl ,get (Lsyl ,(hyp-in c) (iand (Lsyl anl (Lsyl anl anl)) ,prem))))

		# The number of slots
		(def F local skdNatOk ((Y class) (dummy w r set)) wff #"A. w A. r (Y = pr w r -> pNat w)")
		(theorem F skdNatOkC ((X Y class)) #"X = Y -> (skdNatOk X <-> skdNatOk Y)" (all* '(w r) '(imeq1d Teqeq1)))
		(theorem F skdNatGet ((p r set)) #"skdNatOk (pr p r) -> pNat p" (get '(p r) '(pr q1 q2) '(pNat q1)))
		(theorem F skdNatStep ((H S class) (bound x z set) (i y set))
			#"A. z (z es. i -> z ec. {x | skdNatOk x}) /\ iterEdge i y (skd_slotsRule H S) -> skdNatOk y"
			(let ((w-is (λ (t e) (cdr (assq 'w (meet '(w . r) t (tr2 (at 2 1) e)))))))
				(step '(w r) slots-at
					(list '() `(mpbird (Lsyl bNatCong ,(w-is '(0 . 0) 'anr)) (La1i pZeroNat)))
					(list '(p1 x1 e1 z1) `(mpbird (Lsyl bNatCong ,(w-is `(,(next 'mp) e1 . z1) (snd 'anr))) (Lsyl pSuccNat ,(ih 'skdNatOkC '(! skdNatGet p1 z1) (snd (fst 'anr)))))))))
		(theorem F skdSlotsNat ((H S class) (w r set)) #"sx_ind (skd_slotsRule H S) (pr w r) -> pNat w"
			`(Lsyl (! skdNatGet w r) ,(ind-by 'skdNatOkC '(!! skdNatStep x z))))

		# The last slot, for an E that is no variable
		(define pop-names '(p x))
		(theorem F skdPop ((H S E class) (w r set) (bound p x set) (hE #"xSet E"))
			#"sx_ind (skd_slotsRule H S) (pr w (pr E r)) -> E. p E. x ((skv_is S p x /\ skd_slot H x E) /\ (w = ms p /\ sx_ind (skd_slotsRule H S) (pr p r)))"
			(named `(!! opsUse q1 (La1i hE) ,(renamed '((q1 . anr)) (λ (lf rl eq)
				(map-ex pop-names `(Lsyl (!! skdPop1 p x) ,(rl '(sx_ind (skd_slotsRule H S) (pr w (pr q1 r))) 'anl))
					(renamed '((q1 . anlr)) (λ (lf rl eq) `(iand ,(lf '(and (skv_is S p x) (skd_slot H x q1)) (fst 'anr)) ,(snd 'anr))))))))))

		# W slots without the last N have Z
		(def F skd_under ((H S W N Z class) (dummy u set)) wff #"E. u ((pNat u /\ pAdd u N = W) /\ sx_ind (skd_slotsRule H S) (pr u Z))")
		(define F (congr-lemmas F '((skd_under 5 #t) (skd_val 1 #f))))
		(theorem F skdUnderAt ((H S W N Z class) (bound u set)) #"skd_under H S W N Z <-> E. u ((pNat u /\ pAdd u N = W) /\ sx_ind (skd_slotsRule H S) (pr u Z))"
			(named '(ibii Lid Lid)))
		(theorem F skdUnderI ((H S N class) (w u r set)) #"sx_ind (skd_slotsRule H S) (pr u r) /\ (pNat u /\ pAdd u N = w) -> skd_under H S w N r"
			(named `(Lsyl (bi2i (!! skdUnderAt q1)) (!! xPut q1 (! xSetS u) ,(renamed '((q1 . anr)) (λ (lf rl eq)
				(rl '(and (and (pNat q1) (= (pAdd q1 N) w)) (sx_ind (skd_slotsRule H S) (pr q1 r))) '(iand anlr anll))))))))
		(theorem F skdUnder0 ((H S class) (w r set) (bound u set)) #"sx_ind (skd_slotsRule H S) (pr w r) -> skd_under H S w mz r"
			`(Lsyl (bi2i (!! skdUnderAt u)) (!! xPut u (! xSetS w) ,(renamed '((u . anr)) (λ (lf rl eq)
				(rl '(and (and (pNat u) (= (pAdd u mz) w)) (sx_ind (skd_slotsRule H S) (pr u r)))
					'(iand (iand (Lsyl skdSlotsNat anl) (Dadd02 (Lsyl skdSlotsNat anl))) anl)))))))
		(theorem F skdSumS ((U N P W class)) #"((pNat U /\ pNat N) /\ pAdd U N = P) /\ W = ms P -> pAdd U (ms N) = W" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F skd_under0 ((H S class) (w r set)) #"sx_ind (skd_slotsRule H S) (pr w r) -> skd_under H S w mz r" (named 'skdUnder0))
		(theorem F skdUnderS1 ((H S class) (w p n r set) (bound u set)) #"(skd_under H S p n r /\ pNat n) /\ w = ms p -> skd_under H S w (ms n) r"
			`(Lsyl (bi2i (!! skdUnderAt u)) ,(map-ex '(u) '(Lsyl (bi1i (!! skdUnderAt u)) anll)
				`(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl skdSumS (iand (iand (iand ,(pth 'anr 'anl 'anl) ,(snd (fst 'anl))) ,(pth 'anr 'anl 'anr)) ,(snd 'anl)))) ,(snd 'anr)))))
		(theorem F skdUnderS ((H S class) (w p n r set)) #"(skd_under H S p n r /\ pNat n) /\ w = ms p -> skd_under H S w (ms n) r" (named 'skdUnderS1))
		(theorem F skdSumPop ((U P N W class)) #"((pNat P /\ pNat N) /\ U = ms P) /\ pAdd U N = W -> pAdd P (ms N) = W" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F skd_underPop ((H S E class) (w n r set) (bound p x u set) (hE #"xSet E"))
			#"skd_under H S w n (pr E r) /\ pNat n -> E. p E. x ((skv_is S p x /\ skd_slot H x E) /\ ((pNat p /\ pAdd p (ms n) = w) /\ sx_ind (skd_slotsRule H S) (pr p r)))"
			(uses '(u) '(Lsyl (bi1i (!! skdUnderAt u)) anl)
				(map-ex pop-names `(Lsyl (!! skdPop p x hE) ,(snd 'anr))
					(let ((np `(Lsyl skdSlotsNat ,(snd (snd 'anr)))))
						`(iand ,(fst 'anr) (iand (iand ,np (Lsyl skdSumPop (iand (iand (iand ,np ,(snd (up 2))) ,(fst (snd 'anr))) ,(pth (at 2 1) 'anl 'anr)))) ,(snd (snd 'anr))))))))

		# as GET, with the premise PREM
		(define (get2 ts tuple prem p)
			(let ((n (length ts)) (names (take ind-names (length ts))))
				(named (inst names ts 'anl (λ (h) (renamed (zip (λ (m i) (cons m (at n i))) names (iota 1 1 (+ 1 n)))
					(λ (lf rl eq) (lf p `(Lmpd (iand ,(eq tuple) ,(rl prem `(Lsyl anr ,(up n)))) ,h)))))))))

		# The slots under a drop
		(define drops `(((z1) #false (0 z1 . z1)) ((n1 e1 z1 r1) m (,(next 'mn) (e1 . z1) . r1))))
		(theorem F skdDropAt ((bound n1 e1 z1 r1 set) (i y set))
			#"iterEdge i y skd_dropRule <-> E. z1 y = pr mz (pr z1 z1) \/ E. n1 E. e1 E. z1 E. r1 (pr n1 (pr z1 r1) e. i /\ y = pr (ms n1) (pr (pr e1 z1) r1))"
			(rule-at drops))
		(define drop-at '(!! skdDropAt n1 e1 z1 r1))
		(def F local skdDropOk ((H S Y class) (dummy n q r w set)) wff
			#"A. n A. q A. r A. w (Y = pr n (pr q r) /\ sx_ind (skd_slotsRule H S) (pr w q) -> pNat n /\ skd_under H S w n r)")
		(theorem F skdDropOkC ((H S X Y class)) #"X = Y -> (skdDropOk H S X <-> skdDropOk H S Y)" (all* '(n q r w) '(imeq1d (aneq1d Teqeq1))))
		(theorem F skdDropGet ((H S class) (n q r w set))
			#"skdDropOk H S (pr n (pr q r)) /\ sx_ind (skd_slotsRule H S) (pr w q) -> pNat n /\ skd_under H S w n r"
			(get2 '(n q r w) '(pr q1 (pr q2 q3)) '(sx_ind (skd_slotsRule H S) (pr q4 q2)) '(and (pNat q1) (skd_under H S q4 q1 q3))))
		# the equations of the case C with the tuple T, that of the property, as `renamed` takes them, for the names NAMES
		(define (names-by eq t c names)
			(let ((l (meet t (caddr c) (tr2 eq (if (cadr c) (snd 'anr) 'anr))))) (map (λ (n) (cons n (cdr (assq n l)))) names)))
		(define (case-names t c names) (names-by (fst (at 2 1)) t c names))
		(theorem F skdDropStep ((H S class) (bound x z p x2 set) (i y set))
			#"A. z (z es. i -> z ec. {x | skdDropOk H S x}) /\ iterEdge i y skd_dropRule -> skdDropOk H S y"
			(let ((slots '(sx_ind (skd_slotsRule H S) (pr w q))) (goal '(and (pNat n) (skd_under H S w n r))) (given (snd (at 2 1))))
				(step '(n q r w) drop-at
					(list '(z1) (renamed (case-names '(n q . r) (lref drops 0) '(n q r)) (λ (lf rl eq)
						(rl goal `(iand (La1i pZeroNat) (Lsyl skd_under0 ,(lf slots given)))))))
					(list '(n1 e1 z1 r1) (renamed (case-names '(n q . r) (lref drops 1) '(n q r)) (λ (lf rl eq)
						(rl goal (uses '(p x2) `(Lsyl (!! skdPop p x2 xSetS) ,(lf slots given))
							(note `(Lsyl skdDropGet (iand (Lsyl ,(hyp-in 'skdDropOkC) (iand (Lsyl anl (Lsyl anl anll)) (Lsyl ,(fst 'anr) anl))) ,(snd (snd 'anr))))
								`(iand (Lsyl pSuccNat ,(fst 'anr)) (Lsyl skdUnderS (iand (iand ,(snd 'anr) ,(fst 'anr)) ,(pth (at 2 1) 'anr 'anl)))))))))))))
		(theorem F skd_dropUnder ((H S class) (n q r w set)) #"skd_drop n q r /\ sx_ind (skd_slotsRule H S) (pr w q) -> pNat n /\ skd_under H S w n r"
			`(Lsyl skdDropGet (iand (Lsyl ,(ind-by 'skdDropOkC '(!! skdDropStep x z p x2)) anl) anr)))

		# The slots under a push
		(define pushes `(((z1) #false (0 0 z1 . z1)) ((k1 l1 v1 w1 z1) m (,(next 'mk) (v1 . l1) z1 . w1))))
		(theorem F skdPushAt ((bound k1 l1 v1 w1 z1 set) (i y set))
			#"iterEdge i y skd_pushRule <-> E. z1 y = pr mz (pr mz (pr z1 z1)) \/ E. k1 E. l1 E. v1 E. w1 E. z1 (pr k1 (pr l1 (pr (pr (skd_val v1) z1) w1)) e. i /\ y = pr (ms k1) (pr (pr v1 l1) (pr z1 w1)))"
			(rule-at pushes))
		(define push-at '(!! skdPushAt k1 l1 v1 w1 z1))
		(def F local skdPushOk ((H S Y class) (dummy k l q r w set)) wff
			#"A. k A. l A. q A. r A. w (Y = pr k (pr l (pr q r)) /\ sx_ind (skd_slotsRule H S) (pr w r) -> pNat k /\ skd_under H S w k q)")
		(theorem F skdPushOkC ((H S X Y class)) #"X = Y -> (skdPushOk H S X <-> skdPushOk H S Y)" (all* '(k l q r w) '(imeq1d (aneq1d Teqeq1))))
		(define push-goal '(and (pNat q1) (skd_under H S q5 q1 q3)))
		(define val-set `(xSetP ,(num 1) ,V))
		(theorem F skdPushGetC ((H S C class) (k l r w set) (hC #"xSet C"))
			#"skdPushOk H S (pr k (pr l (pr C r))) /\ sx_ind (skd_slotsRule H S) (pr w r) -> pNat k /\ skd_under H S w k C"
			(get2 `(k l ,(the 'c 'hC) r w) '(pr q1 (pr q2 (pr q3 q4))) '(sx_ind (skd_slotsRule H S) (pr q5 q4)) push-goal))
		(theorem F skdPushStep ((H S class) (bound x z p x2 u set) (i y set))
			#"A. z (z es. i -> z ec. {x | skdPushOk H S x}) /\ iterEdge i y skd_pushRule -> skdPushOk H S y"
			(let ((slots '(sx_ind (skd_slotsRule H S) (pr w r))) (goal '(and (pNat k) (skd_under H S w k q))) (given (snd (at 2 1))))
				(step '(k l q r w) push-at
					(list '(z1) (renamed (case-names '(k l q . r) (lref pushes 0) '(k q r)) (λ (lf rl eq)
						(rl goal `(iand (La1i pZeroNat) (Lsyl skd_under0 ,(lf slots given)))))))
					(list '(k1 l1 v1 w1 z1) (renamed (case-names '(k l q . r) (lref pushes 1) '(k q r)) (λ (lf rl eq)
						(rl goal (note `(Lsyl (skdPushGetC (xSetP ,val-set ,V)) (iand ,`(Lsyl ,(hyp-in 'skdPushOkC) (iand (Lsyl anl (Lsyl anl anl)) ,(fst 'anr))) ,(lf slots given)))
							(uses '(p x2) `(Lsyl (!! skd_underPop p x2 u ,val-set) (iand ,(snd 'anr) ,(fst 'anr)))
								`(iand (Lsyl pSuccNat ,(fst (at 2 1))) (Lsyl skdUnderI (iand ,(snd (snd 'anr)) ,(fst (snd 'anr))))))))))))))
		(theorem F skd_pushUnder ((H S class) (k l q r w set)) #"skd_push k l q r /\ sx_ind (skd_slotsRule H S) (pr w r) -> pNat k /\ skd_under H S w k q"
			`(Lsyl (skdPushGetC xSetS) (iand (Lsyl ,(ind-by 'skdPushOkC '(!! skdPushStep x z p x2 u)) anl) anr)))
		(theorem F skdPushUnderC ((H S C class) (k l r w set) (bound x z p x2 u set) (hC #"xSet C"))
			#"skd_push k l C r /\ sx_ind (skd_slotsRule H S) (pr w r) -> pNat k /\ skd_under H S w k C"
			`(Lsyl (skdPushGetC hC) (iand (Lsyl ,(ind-by 'skdPushOkC '(!! skdPushStep x z p x2 u)) anl) anr)))
		(theorem F skd_pushUnderC ((H S C class) (k l r w set) (hC #"xSet C"))
			#"skd_push k l C r /\ sx_ind (skd_slotsRule H S) (pr w r) -> pNat k /\ skd_under H S w k C" (named '(skdPushUnderC hC)))
		# from a push of no value, and of 1 more
		(define (inv-of t) (λ (e) (at-of (meet t e (tr2 (snd (up 1)) (if (eq? e (caddr (lref pushes 0))) 'anr (snd 'anr)))))))
		(define (push-inv t none more) # each from the equations of the case
			(let ((eqs (λ (n) ((inv-of t) (caddr (lref pushes n))))))
				`(!! srdInv y j z skdPushMono
					,(open `(Lsyl (bi1i ,push-at) (Lsyl anr anl)) (list '(z1) (none (eqs 0))) (list '(k1 l1 v1 w1 z1) (more (eqs 1)))))))
		(define derived `(Lsyl (!! smAllIn z) (iand ,(fst (fst (up 1))) ,(fst 'anr))))
		(theorem F skdPushMono () #"sx_mono skd_pushRule" (rule-mono push-at pushes))
		(theorem F skd_pushEnd ((l q r set)) #"skd_push mz l q r -> q = r"
			(named (push-inv `(,(the 'n (num 0)) l q . r) (λ (f) (to (f 'q) (f 'r))) (λ (f) `(sylc absurd (La1i smMsNe) ,(f 'n))))))
		(theorem F skd_pushMore ((n l q r set) (bound v m set)) #"skd_push (ms n) l q r -> E. v E. m (l = pr v m /\ skd_push n m (pr (skd_val v) q) r)"
			(named (push-inv `(,(the 'n 'smMsSet) l q . r) (λ (f) `(sylc absurd (La1i smMsNe) (opsSym ,(f 'n))))
				(λ (f) `(!! xPut v (! xSetS v1) @ !! xPut m (! xSetS l1)
					,(renamed `((v . ,(at 2 1)) (m . ,(at 2 2)) (n . (Lsyl srdMsInj (Lsyl ,(f 'n) ,(up 2)))) (q . (Lsyl ,(f 'q) ,(up 2))) (r . (Lsyl ,(f 'r) ,(up 2))))
						(λ (lf rl eq) `(iand (mEqTrd (Lsyl ,(f 'l) ,(up 2)) ,(eq '(pr v m)))
							,(rl '(skd_push n m (pr (skd_val v) q) r) `(Lsyl ,derived ,(up 2)))))))))))

		# -- A write at the position W

		(theorem F skdNil1 ((H S class) (bound p1 x1 e1 z1 i y set)) #"sx_ind (skd_slotsRule H S) (pr mz mz)"
			`(ax_mp ,(pS (num 0) (num 0)) (ax_mp tru (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i ,slots-at) (orld anr))))))))
		(theorem F skdNil ((H S class)) #"sx_ind (skd_slotsRule H S) (pr mz mz)" (named 'skdNil1))
		(theorem F skdSlotIn1 ((H S class) (p x e z set) (bound p1 x1 e1 z1 i a y set))
			#"(skv_is S p x /\ skd_slot H x e) /\ sx_ind (skd_slotsRule H S) (pr p z) -> sx_ind (skd_slotsRule H S) (pr (ms p) (pr e z))"
			`(Lmpd (La1i (xSetP smMsSet (xSetP xSetS xSetS))) (Lmpd anr (!! sx_indI1c a y (exp (exp (!! iald i (exp (Lsyl (bi2i ,slots-at) (orrd
				(!! xPut p1 (! xSetS p) @ !! xPut x1 (! xSetS x) @ !! xPut e1 (! xSetS e) @ !! xPut z1 (! xSetS z)
					,(renamed `((p1 . ,(at 7 4)) (x1 . ,(at 7 5)) (e1 . ,(at 7 6)) (z1 . ,(at 7 7))) (λ (lf rl eq)
						(rl '(and (and (and (skv_is S p1 x1) (skd_slot H x1 e1)) (wcel (pr p1 z1) i)) (= y (pr (ms p1) (pr e1 z1))))
							`(iand (iand ,(fst (up 7)) (mpbid (Lsyl skrElL ,(at 7 1)) (Lsyl sx_elOf (Lsyl (bi2i mMember) ,(at 7 3))))) ,(at 7 2))))))))))))))))
		(theorem F skdSlotIn0 ((H S class) (p x e z set))
			#"(skv_is S p x /\ skd_slot H x e) /\ sx_ind (skd_slotsRule H S) (pr p z) -> sx_ind (skd_slotsRule H S) (pr (ms p) (pr e z))" (named 'skdSlotIn1))
		(theorem F skdSlotAt ((H X E class) (bound v o n set))
			#"skd_slot H X E <-> E. v E. o (E = skd_val v /\ (X = yo_ofObj o /\ skt_is H o v)) \/ E. n (E = skd_ret n /\ X = yo_ofCode skl_ends n)" (named '(ibii Lid Lid)))
		(theorem F skdSlotSet1 ((H X E class) (bound v o n set)) #"skd_slot H X E -> xSet E"
			(let ((is (λ (set) `(mpbird (Lsyl congr_xSet ,(fst 'anr)) (La1i ,set)))))
				`(Lmpd (bi1i (!! skdSlotAt v o n)) (eord ,(case-ex '(v o) (is val-set)) ,(case-ex '(n) (is (pS (num 0) V)))))))
		(theorem F skd_slotSet ((H X E class)) #"skd_slot H X E -> xSet E" (named 'skdSlotSet1))
		(theorem F skd_slotIn ((H S W X E class) (z set))
			#"(skv_is S W X /\ skd_slot H X E) /\ sx_ind (skd_slotsRule H S) (pr W z) -> sx_ind (skd_slotsRule H S) (pr (ms W) (pr E z))"
			(let ((is (fst 'anl)))
				(named (with-sets `((q1 (Lsyl skv_name ,is)) (q2 (Lsyl skv_set ,is)) (q3 (Lsyl skd_slotSet ,(snd 'anl))))
					(λ (d lf rl eq)
						(lf '(sx_ind (skd_slotsRule H S) (pr (ms q1) (pr q3 z)))
							`(Lsyl skdSlotIn0 ,(rl '(and (and (skv_is S q1 q2) (skd_slot H q2 q3)) (sx_ind (skd_slotsRule H S) (pr q1 z))) (up d)))))))))

		(theorem F skdSlotKeep1 ((H G X E class) (bound v o n set)) #"skt_keeps H G /\ skd_slot H X E -> skd_slot G X E"
			`(Lsyl (bi2i (!! skdSlotAt v o n)) (Lmpd (Lsyl (bi1i (!! skdSlotAt v o n)) anr) (orimd
				,(im-ex '(v o) `(iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (Lsyl skt_isKeep (iand ,(fst (up 1)) ,(pth 'anr 'anr 'anr))))))
				,(im-ex '(n) 'anr)))))
		(theorem F skd_slotKeep ((H G X E class)) #"skt_keeps H G /\ skd_slot H X E -> skd_slot G X E" (named 'skdSlotKeep1))
		(def F local skd_same ((S U W class) (dummy p x set)) wff #"A. p A. x (paLT p W /\ skv_is S p x -> skv_is U p x)")
		(theorem F skdSameI ((S U W class) (bound p x set)) #"A. p A. x (paLT p W /\ skv_is S p x -> skv_is U p x) -> skd_same S U W" (named 'Lid))
		(theorem F skdSameE1 ((S U W class) (bound p x set) (p0 x0 set)) #"skd_same S U W /\ (paLT p0 W /\ skv_is S p0 x0) -> skv_is U p0 x0"
			(inst '(p x) '(p0 x0) 'anl (λ (h) (renamed `((p . ,(at 2 1)) (x . ,(at 2 2))) (λ (lf rl eq)
				(lf '(skv_is U p x) `(Lmpd ,(rl '(and (paLT p W) (skv_is S p x)) (snd (up 2))) ,h)))))))
		(theorem F skdSameE ((S U W class) (p x set)) #"skd_same S U W /\ (paLT p W /\ skv_is S p x) -> skv_is U p x" (named 'skdSameE1))

		# the first W slots are still there where S and U are the same under N >= W and all values are kept
		(def F local skd_kept ((H G S U N class)) wff #"(skt_keeps H G /\ skd_same S U N) /\ pNat N")
		(def F local skd_moved ((H G S U N W R class)) wff #"skd_kept H G S U N /\ ~ paLT N W -> sx_ind (skd_slotsRule G U) (pr W R)")
		(define F (congr-lemmas F '((skd_moved 7 #t))))
		(def F local skdKeepOk ((H G S U N Y class) (dummy w r set)) wff #"A. w A. r (Y = pr w r -> pNat w /\ skd_moved H G S U N w r)")
		(theorem F skdKeepOkC ((H G S U N X Y class)) #"X = Y -> (skdKeepOk H G S U N X <-> skdKeepOk H G S U N Y)" (all* '(w r) '(imeq1d Teqeq1)))
		(theorem F skdKeepGet ((H G S U N class) (w r set)) #"skdKeepOk H G S U N (pr w r) -> pNat w /\ skd_moved H G S U N w r"
			(get '(w r) '(pr q1 q2) '(and (pNat q1) (skd_moved H G S U N q1 q2))))
		(theorem F skdUnderNext ((N P class)) #"(pNat N /\ pNat P) /\ ~ paLT N (ms P) -> paLT P N /\ ~ paLT N P" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F skdKeepStep ((H G S U N class) (bound x z set) (i y set))
			#"A. z (z es. i -> z ec. {x | skdKeepOk H G S U N x}) /\ iterEdge i y (skd_slotsRule H S) -> skdKeepOk H G S U N y"
			(let ((goal '(and (pNat w) (skd_moved H G S U N w r))))
				(step '(w r) slots-at
					(list '() (renamed (names-by (at 2 1) '(w . r) (lref slots 0) '(w r)) (λ (lf rl eq) (rl goal '(La1i (iani pZeroNat (La1i skdNil)))))))
					(list '(p1 x1 e1 z1) (renamed (names-by (at 2 1) '(w . r) (lref slots 1) '(w r)) (λ (lf rl eq)
						(rl goal
							(note (ih 'skdKeepOkC 'skdKeepGet (snd (fst 'anr)))
								`(iand (Lsyl pSuccNat ,(fst 'anr))
									(exp ,(note `(Lsyl skdUnderNext (iand (iand ,(snd (fst 'anr)) ,(fst (at 2 1))) ,(snd 'anr)))
										(let ((kept (fst (at 2 1))) (slot (fst (fst '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))))
											`(Lsyl skd_slotIn (iand
												(iand (Lsyl skdSameE (iand ,(snd (fst kept)) (iand ,(fst 'anr) ,(fst slot))))
													(Lsyl skd_slotKeep (iand ,(fst (fst kept)) ,(snd slot))))
												(Lmpd (iand ,kept ,(snd 'anr)) ,(snd (at 3 1)))))))))))))))))
		(theorem F skd_slotsKeep ((H G S U N class) (w r set)) #"sx_ind (skd_slotsRule H S) (pr w r) -> pNat w /\ skd_moved H G S U N w r"
			`(Lsyl skdKeepGet ,(ind-by 'skdKeepOkC '(!! skdKeepStep x z))))

		# The object of the stack is no node, as it has no octets
		(define SLOTS (expt 2 28))
		(define rep-set `(ax_mp (iani pZeroNat ,(num 0)) skv_repSet))
		(define (stack-set s) (pS (num 1) (num SLOTS) (num 0) s rep-set))
		(theorem F skdFree1 ((H O class) (s set) (bound t q u d w set)) #"skv_obj H O u10000000 mz s (seq_rep mz mz) -> skt_free H O"
			`(Lsyl (bi2i (!! sktFreeAt t q u)) (mtd (La1i ,(ne 0 8)) ,(case-ex '(t q u) (uses '(d) `(Lsyl (!! sktNodeIs d) anr)
				(let ((obj (snd (up 3))))
					(wits `((w ,(stack-set V)))
						(note `(Lsyl skv_only (iand ,(at 2 1) (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl skv_val ,obj))))
							(let* ((e (tr2 (at 2 1) 'anr)) (tail (λ (x r) `(xSetP ,x ,r))) (d1 (pS V rep-set)) (d2 (pS V V))
									(e2 (snd `(xInjD ,(num 1) ,(tail (num SLOTS) (tail (num 0) d1)) ,(num 1) ,(tail V (tail (num 8) d2)) ,e)))
									(e3 (snd `(xInjD ,(num SLOTS) ,(tail (num 0) d1) ,V ,(tail (num 8) d2) ,e2))))
								(fst `(xInjD ,(num 0) ,d1 ,(num 8) ,d2 ,e3)))))))))))
		(theorem F skd_free ((H O class) (s set)) #"skv_obj H O u10000000 mz s (seq_rep mz mz) -> skt_free H O" (named 'skdFree1))

		# E, from the value X, goes to the slot w of the stack with the slots s, whose first w have z
		(theorem F skdRoom ((W class)) #"pNat W /\ paLT W u10000000 -> ~ paLT u10000000 (ms W)" (proof (by lia :cert ((0 1)))))
		(theorem F skdStackAt ((H O W Z class) (bound s set))
			#"skd_stack H O W Z <-> ~ paLT u10000000 W /\ E. s (skv_obj H O u10000000 mz s (seq_rep mz mz) /\ sx_ind (skd_slotsRule H s) (pr W Z))" (named '(ibii Lid Lid)))
		(theorem F skdLtSelf ((W class)) #"pNat W -> ~ paLT W W" (proof (by lia)))
		(theorem F skd_ltNe ((P W class)) #"paLT P W /\ pNat W -> ~ P = W" `(mtd (Lsyl skdLtSelf anr) (exp (mpbid (Lsyl word_ltCongL anr) ,(fst (up 1))))))
		(theorem F skdSameSet ((S X class) (w set) (bound p x set)) #"pNat w /\ xSet X -> skd_same S (yb_set S w X) w"
			`(Lsyl (!! skdSameI p x) (!! iald p (!! iald x (exp (Lsyl skv_there (iand (Lsyl skd_ltNe (iand ,(fst 'anr) ,(fst (up 1)))) ,(snd 'anr))))))))
		(theorem F skdSameSet0 ((S X class) (w set)) #"pNat w /\ xSet X -> skd_same S (yb_set S w X) w" (named 'skdSameSet))
		(define (writes w)
			(let ((g (str "(yb_set H O (yo_object yo_refKind u10000000 mz (yb_set s " w " X) (seq_rep mz mz)))")))
				(str "(skv_obj H O u10000000 mz s (seq_rep mz mz) /\\ sx_ind (skd_slotsRule H s) (pr " w " z)) /\\ ((pNat " w " /\\ paLT " w " u10000000) /\\ (xSet X /\\ skd_slot H X E)) -> skd_stack "
					g " O (ms " w ") (pr E z) /\\ skt_keeps H " g)))
		(define wrote '(yb_set H O (yo_object (yo_refKind) (u10000000) (mz) (yb_set s w X) (seq_rep (mz) (mz)))))
		(theorem F skdStackI1 ((H O W Z class) (u set) (bound s set))
			#"~ paLT u10000000 W /\ (skv_obj H O u10000000 mz u (seq_rep mz mz) /\ sx_ind (skd_slotsRule H u) (pr W Z)) -> skd_stack H O W Z"
			`(Lsyl (bi2i (!! skdStackAt s)) (iand anl ,(put-as 's V (renamed '((s . anr)) (λ (lf rl eq)
				(rl '(and (skv_obj H O (u10000000) (mz) s (seq_rep (mz) (mz))) (sx_ind (skd_slotsRule H s) (pr W Z))) (snd 'anl))))))))
		(theorem F skd_stackI ((H O W Z class) (u set))
			#"~ paLT u10000000 W /\ (skv_obj H O u10000000 mz u (seq_rep mz mz) /\ sx_ind (skd_slotsRule H u) (pr W Z)) -> skd_stack H O W Z" (named 'skdStackI1))
		(theorem F skd_writeAt ((H O X E class) (s w z set))
			#"(skv_obj H O u10000000 mz s (seq_rep mz mz) /\ sx_ind (skd_slotsRule H s) (pr w z)) /\ ((pNat w /\ paLT w u10000000) /\ (xSet X /\ skd_slot H X E)) -> (skv_obj (yb_set H O (yo_object yo_refKind u10000000 mz (yb_set s w X) (seq_rep mz mz))) O u10000000 mz (yb_set s w X) (seq_rep mz mz) /\ sx_ind (skd_slotsRule (yb_set H O (yo_object yo_refKind u10000000 mz (yb_set s w X) (seq_rep mz mz))) (yb_set s w X)) (pr (ms w) (pr E z))) /\ skt_keeps H (yb_set H O (yo_object yo_refKind u10000000 mz (yb_set s w X) (seq_rep mz mz)))"
			(let ((nat (pth 'anr 'anl 'anl)) (set (pth 'anr 'anr 'anl)))
				(note `(Lsyl skt_keepsSet (iand (La1i skt_keepsRef) (Lsyl skd_free ,(fst 'anl))))
					`(iand (iand
							(Lsyl sklPutObj (iand ,(pth 'anl 'anl 'anl 'anl 'anl) (iand (La1i (iani ,(num SLOTS) ,(num 0)))
								(iand (Lsyl skvSetSet (iand (La1i xSetS) (iand (La1i xSetS) (Lsyl ,set anl)))) (La1i ,rep-set)))))
							(Lsyl skd_slotIn (iand
								(iand (Lsyl skv_here (iand (La1i xSetS) (Lsyl ,set anl))) (Lsyl skd_slotKeep (iand anr (Lsyl ,(pth 'anr 'anr 'anr) anl))))
								(Lmpd (iand (iand (iand anr (Lsyl skdSameSet0 (iand (Lsyl ,nat anl) (Lsyl ,set anl)))) (Lsyl ,nat anl)) (Lsyl skdLtSelf (Lsyl ,nat anl)))
									,(snd `(Lsyl skd_slotsKeep ,(pth 'anl 'anl 'anr)))))))
						anr))))
		(theorem F skdWrite1 ((H O X E class) (s w z set) (bound u set)) (writes "w")
			(note 'skd_writeAt
				`(iand
					(!! opsUse u (Lsyl skvSetSet (iand (La1i xSetS) (iand (La1i xSetS) ,(pth 'anl 'anr 'anr 'anl))))
						(Lsyl skd_stackI ,(renamed '((u . anr)) (λ (lf rl eq)
							`(iand (Lsyl skdRoom (Lsyl ,(pth 'anr 'anl) ,(up 2)))
								,(rl `(and (skv_obj ,wrote O (u10000000) (mz) u (seq_rep (mz) (mz))) (sx_ind (skd_slotsRule ,wrote u) (pr (ms w) (pr E z)))) (fst (snd 'anl))))))))
					,(snd 'anr))))
		(theorem F skdWrite0 ((H O X E class) (s w z set)) (writes "w") (named 'skdWrite1))
))


