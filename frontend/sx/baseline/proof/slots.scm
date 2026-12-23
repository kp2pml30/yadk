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
	(export F)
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
		(define (case-names t c names)
			(let ((l (meet t (caddr c) (tr2 (fst (at 2 1)) (if (cadr c) (snd 'anr) 'anr))))) (map (λ (n) (cons n (cdr (assq n l)))) names)))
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
			`(Lsyl (skdPushGetC xSetS) (iand (Lsyl ,(ind-by 'skdPushOkC '(!! skdPushStep x z p x2 u)) anl) anr)))))


