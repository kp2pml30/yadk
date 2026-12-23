# Blocks 17 and 24: a value under others in the stack, and a field of one, go to the top
(define-library (frontend sx baseline proof reach)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx source tac) the all*)
		(only (frontend sx source match) ind-by hyp-in)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of)
		(only (frontend sx baseline proof check) put-object)
		(only (frontend sx baseline proof slots) get2 step names-by drops drop-at val-set)
		(only (frontend sx baseline proof starts) CODE code-of)
		(only (frontend sx baseline proof push) code-at body-set)
		(only (frontend sx baseline proof test) sub-op rule routine)
		(prefix (only (frontend sx baseline proof construct) F) frontend/sx/baseline/proof/construct:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/reach"))
		(import-unit F frontend/sx/baseline/proof/construct:F)
		(define V 'xSetS)
		(define ov (object-of `(La1i ,V)))
		(define lv (code-of `(La1i ,V)))
		(define TYPES16 (set-of-types (list ANY BV64 ANY CODE)))

		# The fields without the first ones are in the slots after theirs
		(theorem F skdRestOf1 ((H S P R L class) (k set) (bound j set)) #"skt_slots H k S P R L -> skt_rest H S P R L"
			`(Lsyl (bi2i (!! sktRestAt j)) (!! xPut j (! xSetS k) ,(renamed '((j . anr)) (λ (lf rl eq) (rl '(skt_slots H j S P R L) 'anl))))))
		(theorem F skd_restOf ((H S P R L class) (k set)) #"skt_slots H k S P R L -> skt_rest H S P R L" (named 'skdRestOf1))
		(theorem F skdRestInv1 ((H class) (s p r u b set) (bound k n m f t q x a c o l set))
			#"skt_rest H s p r (pr u b) -> E. o ((paLT p r /\ skv_is s p (yo_ofObj o)) /\ (skt_is H o u /\ skt_rest H s (ms p) r b))"
			(uses '(k) '(bi1i (!! sktRestAt k)) (with-sets `((l (La1i ,(pS V V)))) (λ (d ll rll eql) (el2 (snd `(Lsyl (!! skt_slotsE n m f t q x a c) ,(rll '(skt_slots H k s p r l) (snd (up 1)))))
				`(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,(at 2 1)) ,(snd 'anr))))
				(case-ex '(n m f t q x a c)
					(let* ((is `(xInjD ,V ,V ,(pS V V) ,V (mEqTrd (opsSym ,(at 2 1)) ,(snd (snd 'anr))))) (up1 (λ (p) `(Lsyl ,p anl))))
						`(!! xPut o (! xSetS f) ,(renamed `((o . anr) (u . ,(up1 (fst is))) (b . ,(up1 (snd is)))) (λ (lf rl eq)
							(rl '(and (and (paLT p r) (skv_is s p (yo_ofObj o))) (and (skt_is H o u) (skt_rest H s (ms p) r b)))
								(up1 `(iand (iand ,(pth 'anr 'anl 'anl 'anl) ,(pth 'anr 'anl 'anr 'anl))
									(iand (Lsyl skt_isNode (iand ,(pth 'anr 'anl 'anr 'anr) (Lsyl skd_restOf ,(pth 'anr 'anr 'anl 'anl)))) (Lsyl skd_restOf ,(pth 'anr 'anr 'anl 'anr))))))))))))))))
		(theorem F skd_restInv ((H class) (s p r u b set) (bound o set))
			#"skt_rest H s p r (pr u b) -> E. o ((paLT p r /\ skv_is s p (yo_ofObj o)) /\ (skt_is H o u /\ skt_rest H s (ms p) r b))" (named '(!! skdRestInv1 q1 q2 q3 q4 q5 q6 q7 q8 q9 o q10)))
		(theorem F skdPlaceS ((P N class)) #"pNat P /\ pNat N -> pAdd (ms P) N = pAdd P (ms N)" (proof (by lia)))
		(theorem F skdRestPlaceC ((H S P Q R L class)) #"P = Q -> (skt_rest H S P R L <-> skt_rest H S Q R L)" (proof (by congr)))
		(def F local skdLessOk ((H S R Y class) (dummy n q z p set)) wff
			#"A. n A. q A. z A. p (Y = pr n (pr q z) /\ (pNat p /\ skt_rest H S p R q) -> pNat n /\ skt_rest H S (pAdd p n) R z)")
		(theorem F skdLessOkC ((H S R X Y class)) #"X = Y -> (skdLessOk H S R X <-> skdLessOk H S R Y)" (all* '(n q z p) '(imeq1d (aneq1d Teqeq1))))
		(theorem F skdLessGet ((H S R P C class) (n q set) (hP #"xSet P") (hC #"xSet C"))
			#"skdLessOk H S R (pr n (pr q C)) /\ (pNat P /\ skt_rest H S P R q) -> pNat n /\ skt_rest H S (pAdd P n) R C"
			(get2 `(n q ,(the 'c 'hC) ,(the 'p 'hP)) '(pr q1 (pr q2 q3)) '(and (pNat q4) (skt_rest H S q4 R q2)) '(and (pNat q1) (skt_rest H S (pAdd q4 q1) R q3))))
		(theorem F skdLessStep ((H class) (s r set) (bound x z o set) (i y set))
			#"A. z (z es. i -> z ec. {x | skdLessOk H s r x}) /\ iterEdge i y skd_dropRule -> skdLessOk H s r y"
			(let ((goal '(and (pNat n) (skt_rest H s (pAdd p n) r b))) (given (snd (at 2 1))) (names (λ (n) (names-by (fst (at 2 1)) '(n q . b) (lref drops n) '(n q b)))))
				(step '(n q b p) drop-at
					(list '(z1) (renamed (names 0) (λ (lf rl eq)
						(rl goal `(iand (La1i pZeroNat) (mpbird (Lsyl skdRestPlaceC (Dadd02 ,(fst given))) ,(snd (lf '(and (pNat p) (skt_rest H s p r q)) given))))))))
					(list '(n1 e1 z1 r1) (renamed (names 1) (λ (lf rl eq)
						(rl goal (uses '(o) `(Lsyl (!! skd_restInv o) ,(snd (lf '(and (pNat p) (skt_rest H s p r q)) given)))
							(note `(Lsyl (skdLessGet smMsSet ,V) (iand (Lsyl ,(hyp-in 'skdLessOkC) (iand ,(pth (up 3) 'anl) (Lsyl ,(fst 'anr) anl))) (iand (Lsyl pSuccNat (Lsyl ,(fst given) anl)) ,(snd (snd 'anr)))))
								`(iand (Lsyl pSuccNat ,(fst 'anr)) (mpbid (Lsyl skdRestPlaceC (Lsyl skdPlaceS (iand (Lsyl ,(fst given) ,(up 2)) ,(fst 'anr)))) ,(snd 'anr))))))))))))
		(theorem F skd_restLess ((H P C class) (s r n q set) (bound x z o set) (hP #"xSet P") (hC #"xSet C")) #"skd_drop n q C /\ (pNat P /\ skt_rest H s P r q) -> pNat n /\ skt_rest H s (pAdd P n) r C"
			`(Lsyl (skdLessGet hP hC) (iand (Lsyl ,(ind-by 'skdLessOkC '(!! skdLessStep x z o)) anl) anr)))

		# The field i of a value that an object is
		(theorem F skdFieldLow ((I R class)) #"pNat I /\ (paLT I R /\ (pNat R /\ paLT R u100)) -> paLT I word_mod64" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F skdFieldAt1 ((H class) (o v i t a u b set) (bound r s d c k t1 r1 s1 l1 d1 c1 x z e set))
			#"skt_is H o v /\ (v = pr t a /\ skd_drop i a (pr u b)) -> E. r E. s E. d E. c ((skv_obj H o r u8 s d /\ ((pNat i /\ paLT i word_mod64) /\ paLT i r)) /\ (skv_is s i (yo_ofObj c) /\ skt_is H c u))"
			(uses '(k) '(Lsyl (bi1i (!! sktIsHas k)) anl)
				(uses '(t1 r1 s1 l1 d1) '(Lsyl (!! skt_open t1 r1 s1 l1 d1) anr)
					(let* ((given (pth (up 2) 'anr)) (is (snd `(xInjD ,V ,V ,V ,V (mEqTrd (opsSym ,(fst given)) ,(pth 'anr 'anl 'anl))))) (names '(r s d c)) (node (λ path (apply pth (cons (at 7 1) path)))))
						(note `(Lsyl (!! skd_restLess x z e ,(num 0) ,(pS V V)) (iand ,(renamed `((a . ,is)) (λ (lf rl eq) (lf '(skd_drop i a (pr u b)) (snd given)))) (iand (La1i pZeroNat) (Lsyl skd_restOf ,(pth 'anr 'anr 'anr)))))
							(uses '(c1) `(Lsyl (!! skd_restInv c1) (mpbid (Lsyl skdRestPlaceC (Lsyl skdPlus0 ,(fst 'anr))) ,(snd 'anr)))
								(foldr (λ (n p) `(!! xPut ,(car n) (! xSetS ,(cdr n)) ,p))
									(renamed (zip (λ (n i) (cons n (at 4 i))) names '(1 2 3 4)) (λ (lf rl eq)
										(let ((ni (fst (at 6 1))) (lt (pth (at 5 1) 'anl 'anl)))
											(rl '(and (and (skv_obj H o r (u8) s d) (and (and (pNat i) (paLT i (word_mod64))) (paLT i r))) (and (skv_is s i (yo_ofObj c)) (skt_is H c u)))
												`(iand (iand ,(node 'anr 'anl 'anl) (iand (iand ,ni (Lsyl skdFieldLow (iand ,ni (iand ,lt ,(node 'anl 'anr 'anr))))) ,lt))
													(iand ,(pth (at 5 1) 'anl 'anr) ,(pth (at 5 1) 'anr 'anl)))))))
									(zip cons names '(r1 s1 d1 c1)))))))))
		(theorem F skd_fieldAt ((H class) (o v i t a u b set) (bound r s d c set))
			#"skt_is H o v /\ (v = pr t a /\ skd_drop i a (pr u b)) -> E. r E. s E. d E. c ((skv_obj H o r u8 s d /\ ((pNat i /\ paLT i word_mod64) /\ paLT i r)) /\ (skv_is s i (yo_ofObj c) /\ skt_is H c u))"
			(named '(!! skdFieldAt1 r s d c q1 q2 q3 q4 q5 q6 q7 q8 q9 q10)))

		# The slot under d others
		(theorem F skdUnderNums ((P D W class)) #"((pNat P /\ pNat D) /\ pAdd P (ms D) = W) /\ ~ paLT u10000000 W -> ((pNat P /\ paLT P word_mod64) /\ paLT P u10000000) /\ ((pNat (ms D) /\ paLT (ms D) word_mod64) /\ (pNat W /\ paLT W word_mod64))"
			(proof (by lia :cert (((#false ((0 1) (1 1))) ((0 1) (1 1))) ((#false ((0 1) (1 1))) (#false ((1 1))))))))
		(theorem F skdDropUnderC ((H S C class) (n q w set) (bound r set) (hC #"xSet C")) #"skd_drop n q C /\ sx_ind (skd_slotsRule H S) (pr w q) -> pNat n /\ skd_under H S w n C"
			(with-sets '((r (La1i hC))) (λ (d lf rl eq) (lf '(and (pNat n) (skd_under H S w n r))
				`(Lsyl skd_dropUnder ,(rl '(and (skd_drop n q r) (sx_ind (skd_slotsRule H S) (pr w q))) (up d)))))))
		(theorem F skd_dropUnderC ((H S C class) (n q w set) (hC #"xSet C")) #"skd_drop n q C /\ sx_ind (skd_slotsRule H S) (pr w q) -> pNat n /\ skd_under H S w n C" (named '(skdDropUnderC hC)))
		(theorem F skdUnderSlot1 ((H O E class) (w d z y set) (bound s p x u set) (hE #"xSet E"))
			#"skd_stack H O w z /\ skd_drop d z (pr E y) -> E. s E. p E. x ((skv_obj H O u10000000 mz s (seq_rep mz mz) /\ (((pNat p /\ paLT p word_mod64) /\ paLT p u10000000) /\ ((pNat (ms d) /\ paLT (ms d) word_mod64) /\ (pNat w /\ paLT w word_mod64)))) /\ (pAdd p (ms d) = w /\ (skv_is s p x /\ skd_slot H x E)))"
			(map-ex '(s) '(Lsyl anr (Lsyl (bi1i (!! skdStackIs s)) anl))
				(note `(Lsyl (skd_dropUnderC (xSetP hE ,V)) (iand ,(snd (up 1)) ,(snd 'anr)))
					(map-ex '(p x) `(Lsyl (!! skd_underPop p x u hE) (iand ,(snd 'anr) ,(fst 'anr)))
						`(iand (iand ,(fst (at 3 1)) (Lsyl skdUnderNums (iand (iand (iand ,(pth 'anr 'anr 'anl 'anl) ,(fst (at 2 1))) ,(pth 'anr 'anr 'anl 'anr)) (Lsyl anl (Lsyl (bi1i (!! skdStackIs s)) ,(fst (up 3)))))))
							(iand ,(pth 'anr 'anr 'anl 'anr) ,(fst 'anr)))))))
		(theorem F skd_underSlot ((H O E class) (w d z y set) (bound s p x set) (hE #"xSet E"))
			#"skd_stack H O w z /\ skd_drop d z (pr E y) -> E. s E. p E. x ((skv_obj H O u10000000 mz s (seq_rep mz mz) /\ (((pNat p /\ paLT p word_mod64) /\ paLT p u10000000) /\ ((pNat (ms d) /\ paLT (ms d) word_mod64) /\ (pNat w /\ paLT w word_mod64)))) /\ (pAdd p (ms d) = w /\ (skv_is s p x /\ skd_slot H x E)))"
			(named '(!! skdUnderSlot1 s p x q1 hE)))
		(theorem F skdBelowTop1 ((H O E class) (w d z y m set) (bound s p x set) (hE #"xSet E")) #"skd_stack H O w z /\ (skd_drop d z (pr E y) /\ m = ms d) -> pNat m /\ paLT m word_mod64"
			(uses '(s p x) `(Lsyl (!! skd_underSlot s p x hE) (iand anl ,(fst 'anr)))
				(renamed `((m . ,(snd (snd 'anl)))) (λ (lf rl eq) (rl '(and (pNat m) (paLT m (word_mod64))) (pth 'anr 'anl 'anr 'anr 'anl))))))
		(theorem F skd_belowTop ((H O E class) (w d z y m set) (hE #"xSet E")) #"skd_stack H O w z /\ (skd_drop d z (pr E y) /\ m = ms d) -> pNat m /\ paLT m word_mod64" (named '(skdBelowTop1 hE)))

		# -- Block 17

		(define k17 (cadr (block-of 17)))
		(define (at-any k env) (cons (list k `(La1i (xSetP ,ANY ,V)) #t) env))
		(define (slot-op stores env a i obj low index is) `(Lsyl (skv_opReadSlot ,(num a) ,(num i)) (iand ,stores (iand (iand ,(look env a) ,obj) (iand (iand ,(look env i) ,low) (iand ,index ,is))))))
		(theorem F skdVar1 ((Q wff) (I T P R B class) (h m o w i l d z y e set) (bound s p x set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z")
				(is #"Q -> i = ms d") (dr #"Q -> skd_drop d z (pr e y)") (go #"Q -> skd_goes I T P R B l (pr e z)"))
			#"Q -> skr_run I T P R h m (skd_env11 o w i l) skb_17 B"
			(uses '(s p x) `(Lsyl (!! skd_underSlot s p x ,V) (iand st dr))
				(let* ((stores `(La1i (iani ,V ,V))) (q (λ (p) `(Lsyl ,p anl))) (np (pth 'anr 'anl 'anr 'anl)) (nd (pth 'anr 'anl 'anr 'anr 'anl)) (nw (pth 'anr 'anl 'anr 'anr 'anr)) (ni `(mpbird (Lsyl bNatCong ,(q 'is)) ,(fst nd)))
							(e0 (enter (list ov (word-of (fst nw)) (word-of ni) lv))) (e1 (put-word 5 (pth np 'anl 'anl) e0)) (e2 (at-any 3 e1)) (k1 (cadddr k17)))
					(run-let k17 BV64 (sub-op stores (look e0 2) (look e0 3) (fst nw) ni (fst np) `(mEqTrd (Lsyl skdPlusC ,(q 'is)) ,(pth 'anr 'anr 'anl)) (snd nw))
						(run-let k1 ANY (slot-op stores e1 1 5 (pth 'anr 'anl 'anl) (snd np) `(La1i ,V) (pth 'anr 'anr 'anr 'anl))
							(run-jump 16 e2 '(1 2 3 4) (list ov (word-of (fst nw)) (cons ANY `(La1i ,V)) lv) TYPES16 (body-set 16) (code-at (q 'code) 16)
								`(skd_run16 ,(q 'code) ,(q 'st) (iand (La1i ,V) ,(pth 'anr 'anr 'anr 'anr)) ,(q 'go))))))))
		(theorem F skd_run17 ((Q wff) (I T P R B class) (h m o w i l d z y e set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z")
				(is #"Q -> i = ms d") (dr #"Q -> skd_drop d z (pr e y)") (go #"Q -> skd_goes I T P R B l (pr e z)"))
			#"Q -> skr_run I T P R h m (skd_env11 o w i l) skb_17 B" (named '(skdVar1 code st is dr go)))
		(theorem F skdVarRule ((I T P R B class) (bound i l d e y z h m o w g1 g2 b set)) #"skd_code P B T -> skd_ruleVar I T P R B"
			(rule '(i l d e y z)
				(let* ((of (λ path (apply pth (cons 'anr path)))) (deep (λ (p) `(Lsyl ,p ,(up 3)))) (is `(mEqTrd ,(at 3 1) ,(deep (of 'anl 'anr 'anl)))) (dr (deep (of 'anl 'anr 'anr))))
					`(!! skd_into11 h m o w g1 g2 b ,@(routine 17) ,(of 'anl 'anl 'anl) ,(of 'anl 'anl 'anr) anl
						(Lsyl anr (Lsyl (skd_belowTop ,V) (iand anr (iand ,dr ,is)))) (Lsyl (!! skd_goesBlock b) ,(of 'anr)) ,(code-at 'anl 17)
						(skd_run17 ,(deep 'anl) anr ,is ,dr ,(renamed `((g2 . ,(at 3 2))) (λ (lf rl eq) (rl '(skd_goes I T P R B g2 (pr e z)) (deep (of 'anr))))))))))
		(theorem F pub skd_varRule ((I T P R B class)) #"skd_code P B T -> skd_ruleVar I T P R B" (with-dummies ,(names-of 13) 'skdVarRule))

		# -- Block 24

		(define k24 (cadr (block-of 24)))
		(theorem F skdField1 ((Q wff) (I T P R B class) (h f o w m i l d z y v t a u b set) (bound s p x c r s1 d1 e set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z")
				(is #"Q -> m = ms d") (dr #"Q -> skd_drop d z (pr (skd_val v) y)") (vs #"Q -> v = pr t a /\ skd_drop i a (pr u b)") (go #"Q -> skd_goes I T P R B l (pr (skd_val u) z)"))
			#"Q -> skr_run I T P R h f (skd_env21 o w m i l) skb_24 B"
			(uses '(s p x) `(Lsyl (!! skd_underSlot s p x ,val-set) (iand st dr))
				(uses '(c) `(Lsyl (!! skd_slotVal c) ,(pth 'anr 'anr 'anr 'anr))
					(uses '(r s1 d1 e) `(Lsyl (!! skd_fieldAt r s1 d1 e) (iand ,(snd 'anr) (Lsyl vs ,(up 2))))
						(let* ((stores `(La1i (iani ,V ,V))) (q (λ (p) `(Lsyl ,p ,(up 3)))) (slot (at 3 1)) (np (pth slot 'anl 'anr 'anl)) (nd (pth slot 'anl 'anr 'anr 'anl)) (nw (pth slot 'anl 'anr 'anr 'anr)) (nm `(mpbird (Lsyl bNatCong ,(q 'is)) ,(fst nd)))
									(ni (pth 'anr 'anl 'anr 'anl 'anl)) (e0 (enter (list ov (word-of (fst nw)) (word-of nm) (word-of ni) lv))) (e1 (put-word 6 (pth np 'anl 'anl) e0)) (e2 (put-object 6 e1)) (e3 (put-object 6 e2))
									(k1 (cadddr k24)) (k2 (cadddr k1)))
							(run-let k24 BV64 (sub-op stores (look e0 2) (look e0 3) (fst nw) nm (fst np) `(mEqTrd (Lsyl skdPlusC ,(q 'is)) ,(pth slot 'anr 'anl)) (snd nw))
								(run-let k1 ANY (slot-op stores e1 1 6 (pth slot 'anl 'anl) (snd np) `(La1i ,V) `(mpbid (Lsyl skdIsC ,(fst (at 2 1))) ,(pth slot 'anr 'anr 'anl)))
									(run-let k2 ANY (slot-op stores e2 6 4 (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr 'anr) `(La1i ,V) (pth 'anr 'anr 'anl))
										(run-jump 16 e3 '(1 2 6 5) (list ov (word-of (fst nw)) ov lv) TYPES16 (body-set 16) (code-at (q 'code) 16)
											`(skd_run16 ,(q 'code) ,(q 'st) (iand (La1i (! sklRefSet e)) (Lsyl skd_slotI ,(pth 'anr 'anr 'anr))) ,(q 'go)))))))))))
		(theorem F skd_run24 ((Q wff) (I T P R B class) (h f o w m i l d z y v t a u b set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z")
				(is #"Q -> m = ms d") (dr #"Q -> skd_drop d z (pr (skd_val v) y)") (vs #"Q -> v = pr t a /\ skd_drop i a (pr u b)") (go #"Q -> skd_goes I T P R B l (pr (skd_val u) z)"))
			#"Q -> skr_run I T P R h f (skd_env21 o w m i l) skb_24 B" (named '(skdField1 code st is dr vs go)))
		(theorem F skdFieldLow1 ((H O class) (w d z i t a u b y set) (bound s p x c r s1 d1 e v set))
			#"skd_stack H O w z /\ (skd_drop d z (pr (skd_val (pr t a)) y) /\ skd_drop i a (pr u b)) -> pNat i /\ paLT i word_mod64"
			(with-sets `((v (La1i ,(pS V V)))) (λ (n lf rl eq)
				(uses '(s p x) `(Lsyl (!! skd_underSlot s p x ,val-set) (iand ,(pth (up 1) 'anl) ,(rl '(skd_drop d z (pr (skd_val v) y)) (pth (up 1) 'anr 'anl))))
					(uses '(c) `(Lsyl (!! skd_slotVal c) ,(pth 'anr 'anr 'anr 'anr))
						(uses '(r s1 d1 e) `(Lsyl (!! skd_fieldAt r s1 d1 e) (iand ,(snd 'anr) (iand ,(at 3 1) ,(pth (up 3) 'anr 'anr)))) (pth 'anr 'anl 'anr 'anl)))))))
		(theorem F skd_fieldLow ((H O class) (w d z i t a u b y set))
			#"skd_stack H O w z /\ (skd_drop d z (pr (skd_val (pr t a)) y) /\ skd_drop i a (pr u b)) -> pNat i /\ paLT i word_mod64" (named 'skdFieldLow1))
		(theorem F skd_run24C ((Q wff) (I T P R B V class) (h f o w m i l d z y t a u b set) (hV #"xSet V") (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z")
				(is #"Q -> m = ms d") (dr #"Q -> skd_drop d z (pr (skd_val V) y)") (vs #"Q -> V = pr t a /\ skd_drop i a (pr u b)") (go #"Q -> skd_goes I T P R B l (pr (skd_val u) z)"))
			#"Q -> skr_run I T P R h f (skd_env21 o w m i l) skb_24 B"
			(named (with-sets '((q1 (La1i hV))) (λ (n lf rl eq)
				(let ((q (λ (p) `(Lsyl ,p ,(up n)))))
					`(skd_run24 ,(q 'code) ,(q 'st) ,(q 'is) ,(rl '(skd_drop d z (pr (skd_val q1) y)) (q 'dr)) ,(rl '(and (= q1 (pr t a)) (skd_drop i a (pr u b))) (q 'vs)) ,(q 'go)))))))
		(theorem F skdFieldRule ((I T P R B class) (bound m i l d t a b u y z h f o w g1 g2 g3 k set)) #"skd_code P B T -> skd_ruleField I T P R B"
			(rule '(m i l d t a b u y z)
				(let* ((of (λ path (apply pth (cons 'anr path)))) (deep (λ (p) `(Lsyl ,p ,(up 4)))) (is `(mEqTrd ,(at 4 1) ,(deep (of 'anl 'anl 'anr)))) (dr (deep (of 'anl 'anr 'anl))) (val-is `(xSetP ,(num 1) ,(pS V V)))
							(names (renamed `((g2 . ,(at 4 2)) (g3 . ,(at 4 3))) (λ (lf rl eq) (cons (rl '(skd_drop g2 a (pr u b)) (deep (of 'anl 'anr 'anr))) (rl '(skd_goes I T P R B g3 (pr (skd_val u) z)) (deep (of 'anr))))))))
					`(!! skd_into21 h f o w g1 g2 g3 k ,@(routine 24) ,(of 'anl 'anl 'anl 'anl 'anl) ,(of 'anl 'anl 'anl 'anl 'anr) ,(of 'anl 'anl 'anl 'anr) anl
						(Lsyl anr (Lsyl (skd_belowTop ,val-is) (iand anr (iand ,dr ,is)))) (Lsyl anr (Lsyl skd_fieldLow (iand anr (iand ,dr ,(car names)))))
						(Lsyl (!! skd_goesBlock k) ,(of 'anr)) ,(code-at 'anl 24)
						(skd_run24C ,(pS V V) ,(deep 'anl) anr ,is ,dr (iand ,refl ,(car names)) ,(cdr names))))))
		(theorem F pub skd_fieldRule ((I T P R B class)) #"skd_code P B T -> skd_ruleField I T P R B" (with-dummies ,(names-of 18) 'skdFieldRule))
))
