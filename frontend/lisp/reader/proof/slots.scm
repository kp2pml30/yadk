# The constants so far: they are the same where their octets are moved to, and 1 more goes behind them
(define-library (frontend lisp reader proof slots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp reader proof rounds) ruled with-class in-class)
		(prefix (only (frontend lisp reader proof moved) F goes) frontend/lisp/reader/proof/moved:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/slots"))
		(import-unit F frontend/lisp/reader/proof/moved:F)
		(define goes frontend/lisp/reader/proof/moved:goes)

		# -- The run of records from the slot S at the cursor U to V
		(def F local lrcRunEdge ((O Y L N class) (i y set) (dummy u v w s x set)) wff
			(flat #"E. u y = pr (pr u N) u \/
				E. u E. s E. v E. w E. x (((~ s = N /\ (pr s x e. L /\ blv_slot O Y L u s x w)) /\ pr (pr w (ms s)) v e. i) /\ y = pr (pr u s) v)"))
		(def F lrc_run ((O Y L N U S V class)) wff "sx_ind (blv_slotsRule O Y L N) (pr (pr U S) V)")
		(theorem F lrcSlotC ((O Y L U S X V A T Z B class)) #"U = A /\ (S = T /\ (X = Z /\ V = B)) -> (blv_slot O Y L U S X V <-> blv_slot O Y L A T Z B)" (proof (by congr)))
		(define F (ruled F "lrcRun" '((O Y L N class)) "lrcRunEdge" "blv_slotsRule" '(blv_slot) '(lrcSlotC) 'd1 'd2 'd3 'd4 'd5))
		(define (decided . more) `(:steps (by decide blv_slot ,@more)))
		(theorem F lrcRunNoneStep ((O Y L N class) (u n y i set)) #"n = N /\ y = pr (pr u n) u -> lrcRunEdge O Y L N i y" (decided '(same lrcSlotC)))
		(theorem F pub lrc_runNone ((O Y L N class) (u n set)) "n = N -> lrc_run O Y L N u n u" (close-0 'lrcRunAt 'lrcRunNoneStep '((u . n) . u)))
		(theorem F lrcRunMoreStep ((O Y L N class) (u s x w k v a z y i set))
			(flat #"((((((~ s = N /\ (pr s x e. L /\ blv_slot O Y L u s x w)) /\ k = ms s) /\ a = pr (pr w k) v) /\ z = pr (pr w k) v) /\ y = pr (pr u s) v) /\ a es. i) /\ z es. i ->
				lrcRunEdge O Y L N i y") (decided '(same lrcSlotC)))
		(theorem F lrcRunMoreAt ((O Y L N class) (u s x w k v set))
			#"((~ s = N /\ (pr s x e. L /\ blv_slot O Y L u s x w)) /\ k = ms s) /\ lrc_run O Y L N w k v -> lrc_run O Y L N u s v"
			(close-1 'lrcRunAt 'lrcRunMoreStep '((u . s) . v) 'anl 'anr))
		(theorem F lrcRunC ((O Y L N U S V A T B class)) #"U = A /\ (S = T /\ V = B) -> (lrc_run O Y L N U S V <-> lrc_run O Y L N A T B)" (proof (by congr)))
		(theorem F pub lrc_runMore ((O Y L N class) (u s x w v set))
			#"(~ s = N /\ (pr s x e. L /\ blv_slot O Y L u s x w)) /\ lrc_run O Y L N w (ms s) v -> lrc_run O Y L N u s v"
			`(!! opsUse k (La1i smMsSet) (Lsyl lrcRunMoreAt (iand (iand ,(fst 'anl) anr) (mpbird (Lsyl lrcRunC (iand ,refl (iand anr ,refl))) ,(snd 'anl))))))

		# -- Where the octets are moved to
		(def F lrc_runGoes ((Q P D E Y L N I B T S V class) (dummy j a b s set)) wff (goes "~ paLT j I" "lrc_run Q Y L N (blv_at B T) S (blv_at b s)"))
		(def F local lrcRunIf ((Q P D E Y L N U S V I A B T class)) wff #"U = blv_at A T /\ lrc_both P D I A B -> lrc_runGoes Q P D E Y L N I B T S V")
		(def F local lrcRunAll ((Q P D E Y L N U S V class) (dummy i p q t set)) wff "A. i A. p A. q A. t lrcRunIf Q P D E Y L N U S V i p q t")
		(def F local lrcRunKeep ((O Q P D E Y L N U S V class)) wff "lrc_moved O Q P D E -> lrcRunAll Q P D E Y L N U S V")
		(theorem F lrcRunIfC ((Q P D E Y L N U S V I A B T J C G W class)) #"I = J /\ (A = C /\ (B = G /\ T = W)) -> (lrcRunIf Q P D E Y L N U S V I A B T <-> lrcRunIf Q P D E Y L N U S V J C G W)"
			(proof (by congr)))
		(theorem F lrcRunAllUse ((Q P D E Y L N U S V class) (i p q t set)) "lrcRunAll Q P D E Y L N U S V -> lrcRunIf Q P D E Y L N U S V i p q t"
			(use-all '(i1 p1 q1 t1) '(i p q t) 'lrcRunIfC))
		(theorem F lrcRunKeepC ((O Q P D E Y L N U S V A T B class)) #"U = A /\ (S = T /\ V = B) -> (lrcRunKeep O Q P D E Y L N U S V <-> lrcRunKeep O Q P D E Y L N A T B)" (proof (by congr)))
		(theorem F lrcNotLess ((I class)) "pNat I -> ~ paLT I I" 'ordIrrefl)
		(theorem F lrcFromC ((P D I A B T V J C G W class)) #"J = I /\ (C = A /\ (G = B /\ W = T)) -> ((lrc_both P D J C G /\ (V = blv_at C W /\ ~ paLT J I)) <-> (lrc_both P D I A B /\ (V = blv_at A T /\ ~ paLT I I)))"
			(proof (by congr)))
		(theorem F lrcRunNoneGoes ((Q P D E Y L N class) (u n v i p q t set))
			#"(n = N /\ v = u) /\ (u = blv_at p t /\ lrc_both P D i p q) -> lrc_runGoes Q P D E Y L N i q t n v"
			`(!! xPut j xSetS (!! xPut a xSetS (!! xPut b xSetS (!! xPut s xSetS (iand
				(mpbird (Lsyl lrcFromC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4)))))
					(Lsyl (iand ,(snd 'anr) (iand ,(tr (snd 'anl) (fst 'anr)) (Lsyl lrcNotLess ,(fst (snd 'anr))))) ,(up 4)))
				(exp (!! opsUse a1 (La1i ,(tset '(q . t))) (mpbid (Lsyl lrcRunC (iand anr (iand ,refl ,(tr 'anr (sym `(sylc xPairEq ,(at 6 3) ,(at 6 4)))))))
					(Lsyl lrc_runNone ,(fst (fst (up 6)))))))))))))
		(theorem F lrcUpTo ((E J K class)) #"((pNat E /\ pNat J) /\ pNat K) /\ (~ paLT E K /\ ~ paLT K J) -> ~ paLT E J" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lrcUpFrom ((I J K class)) #"((pNat I /\ pNat J) /\ pNat K) /\ (~ paLT J I /\ ~ paLT K J) -> ~ paLT K I" (proof (by lia :cert ((0 1) (1 1)))))
		(define more #"~ s = N /\ (pr s x e. L /\ blv_slot O Y L u s x w)")
		(theorem F lrcSlotAt ((O Y L U S X V class) (p t set)) #"blv_slot O Y L U S X V /\ U = blv_at p t -> blv_slot O Y L (blv_at p t) S X V"
			`(mpbid (Lsyl lrcSlotC (iand anr (iand ,refl (iand ,refl ,refl)))) anl))
		(theorem F lrcRunMoreFrom ((O Y L N class) (p t q r a b s x set))
			(flat #"(~ s = N /\ (pr s x e. L /\ blv_slot O Y L (blv_at p t) s x (blv_at q r))) /\ lrc_run O Y L N (blv_at q r) (ms s) (blv_at a b) ->
				lrc_run O Y L N (blv_at p t) s (blv_at a b)")
			(let ((set (λ (x y) `(La1i ,(tset (cons x y))))))
				`(!! opsUse u1 ,(set 'p 't) (!! opsUse w1 ,(set 'q 'r) (!! opsUse v1 ,(set 'a 'b)
					(mpbid (Lsyl lrcRunC (iand ,(at 3 1) (iand ,refl ,(at 3 3)))) (Lsyl lrc_runMore (iand
						(iand ,(fst (fst (up 3))) (iand ,(fst (snd (fst (up 3))))
							(mpbird (Lsyl lrcSlotC (iand ,(at 3 1) (iand ,refl (iand ,refl ,(at 3 2))))) ,(snd (snd (fst (up 3)))))))
						(mpbird (Lsyl lrcRunC (iand ,(at 3 2) (iand ,refl ,(at 3 3)))) ,(snd (up 3)))))))))))
		(theorem F lrcRunMoreGoes ((O Q P D E Y L N class) (u s x w v i p q t set) (bound j a b r j2 a2 b2 r2 set))
			(str "((lrc_moved O Q P D E /\\ (" more #")) /\ lrcRunAll Q P D E Y L N w (ms s) v) /\ (u = blv_at p t /\ lrc_both P D i p q) -> lrc_runGoes Q P D E Y L N i q t s v")
			(let* ((moved (fst (fst 'anl))) (more (snd (fst 'anl))) (slot `(Lsyl lrcSlotAt (iand ,(snd (snd more)) ,(fst 'anr)))))
				(open `(Lsyl lrc_slot (iand (iand ,moved ,(snd 'anr)) ,slot)) (list '(j a b r)
					(let ((next `(Lmpd (iand ,(fst (snd (fst 'anr))) ,(fst (fst 'anr))) (Lsyl lrcRunAllUse ,(snd (fst (up 1)))))))
						(open next (list '(j2 a2 b2 r2)
							(let* ((h (up 2)) (one (snd (up 1))) (two 'anr) (both (λ (p) (fst (fst p)))) (nat (λ (p) (fst (both p)))) (up-from (λ (p) (snd (snd (fst p)))))
									(end (λ (p) (list 'Lsyl p h))) (e-nat (snd (snd (fst (end moved))))))
								(ex '(j2 a2 b2 r2) `(iand
									(iand ,(both two) (iand ,(fst (snd (fst two)))
										(Lsyl lrcUpFrom (iand (iand (iand ,(fst (snd (end 'anr))) ,(nat one)) ,(nat two)) (iand ,(up-from one) ,(up-from two))))))
									(exp (Lsyl lrcRunMoreFrom (iand
										(iand ,(down (fst (end more))) (iand ,(down (fst (snd (end more)))) (Lmpd
											(Lsyl lrcUpTo (iand (iand (iand ,(down e-nat) ,(down (nat one))) ,(down (nat two))) (iand anr ,(down (up-from two)))))
											,(down (snd one)))))
										(Lmpd anr ,(down (snd two))))))))))))))))
		(define (all-of p) `(!! iald i (!! iald p (!! iald q (!! iald t (exp ,p))))))
		(theorem F lrcRunNoneKeep ((O Q P D E Y L class) (n u set)) #"lrcRunKeep O Q P D E Y L n u n u"
			`(ax_mp tru (exp ,(all-of '(Lsyl lrcRunNoneGoes (iand (La1i (iani mEqId mEqId)) anr))))))
		(theorem F lrcRunMoreKeep ((O Q P D E Y L N class) (u s x w v set)) (str "(" more #") /\ lrcRunKeep O Q P D E Y L N w (ms s) v -> lrcRunKeep O Q P D E Y L N u s v")
			`(exp ,(all-of '(Lsyl (!! lrcRunMoreGoes j a b r j2 a2 b2 r2) (anim1 (iand (iand anr anll) (Lmpd anr (Lsyl anr anl))))))))
		(define run-tuple (λ (vs) (str "pr (pr " (car vs) " " (cadr vs) ") " (caddr vs))))
		(define keeps (λ (vs) (str "lrcRunKeep O Q P D E G L n " (car vs) " " (cadr vs) " " (caddr vs))))
		(define keep-args '((O Q P D E G L class) (n set)))
		(define F (with-class F "lrcKeeps" keep-args '(u s v) run-tuple '((u . s) . v) keeps))
		(theorem F lrcKeepsNext ((O Q P D E Y L class) (n w s v set)) "pr (pr w (ms s)) v e. lrcKeepsAll O Q P D E Y L n -> lrcRunKeep O Q P D E Y L n w (ms s) v"
			`(!! opsUse k (La1i smMsSet) (mpbid (Lsyl lrcRunKeepC (iand ,refl (iand anr ,refl)))
				(Lsyl lrcKeepsUse (mpbird (Lsyl lnInC (iand (sylc xPairEq (sylc xPairEq ,refl anr) ,refl) ,refl)) anl)))))
		(theorem F lrcKeepsStep ((O Q P D E Y L class) (n i y u s v set) (bound z set))
			#"(A. z (z es. i -> z ec. lrcKeepsAll O Q P D E Y L n) /\ lrcRunEdge O Y L n i y) /\ y = pr (pr u s) v -> lrcRunKeep O Q P D E Y L n u s v"
			(decided 'lrcRunKeep 'lrcKeepsAll '(through lrcKeepsNext lrcRunMoreKeep) '(back lrcRunNoneKeep) '(same lrcSlotC lrcRunKeepC)))
		(define F (in-class F "lrcKeeps" keep-args '(u s v) run-tuple keeps "blv_slotsRule O G L n" 'lrcRunAt))
		(theorem F pub lrc_runMoved ((O Q P D E Y L class) (n i p q t s v set))
			#"(lrc_moved O Q P D E /\ lrc_both P D i p q) /\ lrc_run O Y L n (blv_at p t) s v -> lrc_runGoes Q P D E Y L n i q t s v"
			`(!! opsUse u1 (La1i ,(tset '(p . t))) (Lmpd (iand anr ,(snd (fst (up 1)))) (Lsyl lrcRunAllUse (Lmpd ,(fst (fst (up 1))) (Lsyl lrcKeepsEach
				(mpbird (Lsyl lrcRunC (iand anr (iand ,refl ,refl))) ,(snd (up 1)))))))))
		(theorem F lrcOnePlace ((P J K A C class)) #"(pNat P /\ (pNat J /\ pNat K)) /\ ((A = pAdd P J /\ C = pAdd P K) /\ A = C) -> J = K" (proof (by lia :cert ((1 1) (0 -1) (2 1)))))
		(theorem F lrcAddC ((D J K class)) "J = K -> pAdd D J = pAdd D K" (proof (by congr)))
		(theorem F lrcBehindC ((D J K B C class)) #"(B = pAdd D J /\ C = pAdd D K) /\ J = K -> B = C" (tr (fst 'anl) (tr '(Lsyl lrcAddC anr) (sym (snd 'anl)))))
		(theorem F lrcEndIs ((E J K class)) #"J = K -> (~ paLT E J <-> ~ paLT E K)" (proof (by congr)))
		(theorem F lrcAtSame ((p t q s set)) #"blv_at p t = blv_at q s -> p = q /\ t = s" '(xInjD xSetS xSetS xSetS xSetS Lid))
		(theorem F pub lrc_runTo ((O Q P D E Y L class) (n i p q t s j a b r set))
			(flat #"((lrc_moved O Q P D E /\ lrc_both P D i p q) /\ (lrc_both P D j a b /\ ~ paLT E j)) /\ lrc_run O Y L n (blv_at p t) s (blv_at a r) ->
				lrc_run Q Y L n (blv_at q t) s (blv_at b r)")
			`(!! opsUse v1 (La1i ,(tset '(a . r)))
				,(open `(Lsyl lrc_runMoved (iand ,(fst (fst 'anl)) (mpbird (Lsyl lrcRunC (iand ,refl (iand ,refl anr))) ,(snd 'anl)))) (list '(k c d l)
					(let* ((there (fst (fst 'anr))) (here (fst (snd (fst (up 2))))) (same `(Lsyl lrcAtSame ,(tr (sym (snd (up 1))) (fst (snd (fst 'anr))))))
							(place `(Lsyl lrcOnePlace (iand (iand ,(fst (fst (fst (fst (fst (up 2)))))) (iand ,(fst here) ,(fst there))) (iand (iand ,(fst (snd here)) ,(fst (snd there))) ,(fst same))))))
						`(mpbird (Lsyl lrcRunC (iand ,refl (iand ,refl (sylc xPairEq (Lsyl lrcBehindC (iand (iand ,(snd (snd here)) ,(snd (snd there))) ,place)) ,(snd same)))))
							(Lmpd (mpbid (Lsyl lrcEndIs ,place) ,(snd (snd (fst (up 2))))) ,(snd 'anr))))))))

		# -- 1 more
		(def F local lrcLessAt ((L K S X class)) wff "pr S X e. L -> pr S X e. K")
		(def F lrc_less ((L K class) (dummy s x set)) wff "A. s A. x (pr s x e. L -> pr s x e. K)")
		(theorem F lrcLessC ((L K S X T Y class)) #"S = T /\ X = Y -> (lrcLessAt L K S X <-> lrcLessAt L K T Y)" (proof (by congr)))
		(theorem F lrcLessUse ((L K class) (s x set)) "lrc_less L K -> lrcLessAt L K s x" (use-all '(s1 x1) '(s x) 'lrcLessC))
		(theorem F pub lrc_slotLess ((O Y L K U N X V class)) #"lrc_less L K /\ blv_slot O Y L U N X V -> blv_slot O Y K U N X V"
			(let ((has (λ (p) `(iand ,(fst p) (Lmpd ,(snd p) (Lsyl lrcLessUse ,(fst (up 2))))))))
				(open 'anr
					(list '(k) '(Lsyl lrcSmallPut anr))
					(list '(c d y z)
						(let ((parts `(iand ,(has (fst (fst (down 'anr)))) ,(has (snd (fst (down 'anr)))))))
							(cases* (snd 'anr) `(Lsyl lrcPairPut (iand ,parts anr)) `(Lsyl lrcTypedPut (iand ,parts anr)))))
					(list '(o m e r p1 t1) '(Lsyl lrcOctetsPut anr)))))
		(def F local lrcPlus ((O Y L K N X W U S V class)) wff
			(flat #"(lrc_less L K /\ (pNat N /\ (pr N X e. K /\ blv_slot O Y K V N X W))) /\ pNat S -> ~ paLT N S /\ lrc_run O Y K (ms N) U S W"))
		(theorem F lrcPlusC ((O Y L K N X W U S V A T B class)) #"U = A /\ (S = T /\ V = B) -> (lrcPlus O Y L K N X W U S V <-> lrcPlus O Y L K N X W A T B)" (proof (by congr)))
		(theorem F lrcNotNext ((N class)) "pNat N -> ~ N = ms N" (proof (by lia)))
		(theorem F lrcUpFirst ((S N class)) #"(pNat S /\ pNat N) /\ ~ paLT N (ms S) -> ~ paLT N S" (proof (by lia :cert ((0 1)))))
		(theorem F lrcUpOther ((S N class)) #"(pNat S /\ pNat N) /\ ~ paLT N (ms S) -> ~ S = ms N" (proof (by lia :cert (lt ((0 1))))))
		(theorem F lrcRunNext ((O Y L class) (n w set)) "lrc_run O Y L (ms n) w (ms n) w"
			`(ax_mp tru (!! opsUse k (La1i smMsSet) (mpbid (Lsyl lrcRunC (iand ,refl (iand anr ,refl))) (Lsyl lrc_runNone anr)))))
		(theorem F lrcPlusNone ((O Y L K class) (n x w u set)) "lrcPlus O Y L K n x w u n u"
			`(ax_mp tru (exp (Lsyl
				(iand (Lsyl lrcNotLess anr) (Lsyl lrc_runMore (iand (iand (Lsyl lrcNotNext anr) (Lsyl anr (Lsyl anr anl))) (La1i lrcRunNext)))) anr))))
		(theorem F lrcPlusMore ((O Y L K class) (n x w u s c d v set))
			#"(~ s = n /\ (pr s c e. L /\ blv_slot O Y L u s c d)) /\ lrcPlus O Y L K n x w d (ms s) v -> lrcPlus O Y L K n x w u s v"
			(let* ((facts (fst 'anr)) (n (fst (snd facts))) (s (snd 'anr)) (rest `(Lmpd (iand ,facts (Lsyl pSuccNat ,s)) ,(snd 'anl))) (low `(iand (iand ,s ,n) ,(fst rest))) (more (snd (fst 'anl))))
				`(exp (iand (Lsyl lrcUpFirst ,low) (Lsyl lrc_runMore (iand (iand (Lsyl lrcUpOther ,low)
					(iand (Lmpd ,(fst more) (Lsyl lrcLessUse ,(fst facts))) (Lsyl lrc_slotLess (iand ,(fst facts) ,(snd more))))) ,(snd rest)))))))
		(define plus-args '((O G L K class) (n x w set)))
		(define plus (λ (vs) (str "lrcPlus O G L K n x w " (car vs) " " (cadr vs) " " (caddr vs))))
		(define F (with-class F "lrcPluses" plus-args '(u s v) run-tuple '((u . s) . v) plus))
		(theorem F lrcPlusesNext ((O Y L K class) (n x w d s v set)) "pr (pr d (ms s)) v e. lrcPlusesAll O Y L K n x w -> lrcPlus O Y L K n x w d (ms s) v"
			`(!! opsUse k (La1i smMsSet) (mpbid (Lsyl lrcPlusC (iand ,refl (iand anr ,refl)))
				(Lsyl lrcPlusesUse (mpbird (Lsyl lnInC (iand (sylc xPairEq (sylc xPairEq ,refl anr) ,refl) ,refl)) anl)))))
		(theorem F lrcPlusesStep ((O Y L K class) (n x w i y u s v set) (bound z set))
			#"(A. z (z es. i -> z ec. lrcPlusesAll O Y L K n x w) /\ lrcRunEdge O Y L n i y) /\ y = pr (pr u s) v -> lrcPlus O Y L K n x w u s v"
			(decided 'lrcPlus 'lrcPlusesAll '(through lrcPlusesNext lrcPlusMore) '(back lrcPlusNone) '(same lrcSlotC lrcPlusC)))
		(define F (in-class F "lrcPluses" plus-args '(u s v) run-tuple plus "blv_slotsRule O G L n" 'lrcRunAt))
		(theorem F pub lrc_runPlus ((O Y L K class) (n x w u s v set))
			(flat #"(lrc_less L K /\ (pNat n /\ (pr n x e. K /\ blv_slot O Y K v n x w))) /\ (pNat s /\ lrc_run O Y L n u s v) -> lrc_run O Y K (ms n) u s w")
			`(Lsyl anr (Lmpd (iand anl ,(fst 'anr)) (Lsyl lrcPlusesEach ,(snd 'anr)))))
))
