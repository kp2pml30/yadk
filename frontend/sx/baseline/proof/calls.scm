# Blocks to return to: pushed, jumped to and returned to. With them all rules of the routines
(define-library (frontend sx baseline proof calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx text terms) tr)
		(only (frontend sx source tac) all*)
		(only (frontend sx source match) ind-by)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of)
		(only (frontend sx baseline proof bodies) nat-type natv-of args-type args-of let-cong)
		(only (frontend sx baseline proof check) lit put-object)
		(only (frontend sx baseline proof slots) get step names-by val-set)
		(only (frontend sx baseline proof starts) ENDS CODE code-of)
		(only (frontend sx baseline proof push) code-at body-set jump-to put-slot rep-is)
		(only (frontend sx baseline proof test) sub-op rule routine)
		(prefix (only (frontend sx baseline proof reach) F) frontend/sx/baseline/proof/reach:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/calls"))
		(import-unit F frontend/sx/baseline/proof/reach:F)
		(define V 'xSetS)
		(define (any p) (list 'La1i p))

		# A block of the compiler goes well by its run
		(theorem F skdGoesI1 ((Q wff) (I T P R B N K class) (z set) (bound k h m o w set) (hK #"xSet K") (hB #"Q -> xSet B") (at #"Q -> skv_is P N (pr skl_ends K)")
				(go #"Q /\ skd_stack h o w z -> skr_run I T P R h m (skd_env o w) K B"))
			#"Q -> skd_goes I T P R B N z"
			`(Lsyl (bi2i (!! skdGoesIs k h m o w)) (!! xPut k hK (iand
				,(renamed '((k . anr)) (λ (lf rl eq) (rl '(skv_is P N (pr (skl_ends) k)) '(Lsyl at anl))))
				,(foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (Lmpd (iand (La1i (iani ,V ,V)) (iand (Lsyl skdEnvSet (Lsyl skd_stackSets anr)) (Lsyl hB ,(up 2))))
						,(renamed `((k . ,(at 2 1))) (λ (lf rl eq) (rl '(skr_run I T P R h m (skd_env o w) k B) `(Lsyl go (iand ,(up 2) anr)))))))
					'(h m o w))))))

		# -- No row is left

		(define k15 (cadr (block-of 15)))
		(theorem F skd_exit15 ((Q wff) (I T P R H M G B class) (ev #"Q -> pr B (pr (linux_amd64_exitEvent u2) mz) e. T")) #"Q -> skr_run I T P R H M G skb_15 B"
			`(skr_sets ,(run-let k15 BV64 (const-op 'anr 2) `(skr_exit ,(num 1) ,(num 2) ,(look (put-word 1 (lit 2) '()) 1) (Lsyl ev anl)))))
		(define (jump-is g g-is ns) (tr `(sylc yod_termJump ,g ,(args-type ns)) `(Lsyl congr_yb_jump (iand ,g-is (Lsyl sxd_from1Eq ,(cdr (args-of ns)))))))
		(theorem F skdNoneRule ((I T P R B class) (bound z h m o w k set)) #"skd_code P B T -> skd_ruleNone I T P R B"
			`(!! iald z (iand
				(!! skd_doesI h m o w skd_codeSets ,(jump-is (any (nat-type 1)) (any (natv-of 1)) '())
					(skr_jumpFirst ,(num 1) ,(set-of-args '()) ,(set-of-args '()) ,(body-set 1) (La1i (ax_mp skv_okNil skv_okFrom)) (La1i skxNoArgs)
						(La1i skxNoTypes) ,(code-at 'anl 1) (skx_exit2 ,(code-at 'anl 'exit))))
				(!! skdGoesI1 k h m o w ,(body-set 15) skd_codeSets ,(code-at 'Lid 15) (skd_exit15 ,(code-at 'anl 'exit))))))

		# -- A call whose arguments are the frame

		(define (stack-args rule n o-set w-nat at to go) # to the block with the name N, a set, and the body TO
			(let ((env (enter (list (object-of o-set) (word-of w-nat)))))
				`(,rule ,n ,(set-of-args '(1 2)) ,ENDS ,to (Lsyl skv_okFrom ,(args-ok env '(1 2))) ,(from1 'skv_argsFrom (args-are env '(1 2)))
					,(from1 'skv_typesFrom (types-are (list (object-of o-set) (word-of w-nat)))) ,at ,go)))
		(theorem F skdCallJump ((Q wff) (I T P R B class) (h m o w g z set) (bound k set) (st #"Q -> skd_stack h o w z") (go #"Q -> skd_goes I T P R B g z"))
			#"Q -> skr_first I T P R h m (skd_env o w) (yb_jump g (sxd_from1 (sxd_cons u1 (sxd_cons u2 mz)))) B"
			(let ((nw (snd '(Lsyl skd_stackSets (Lsyl st anl)))))
				(uses '(k) '(Lsyl (!! skdGoesFrom k) go)
					(stack-args 'skr_jumpFirst V `(La1i ,V) nw (fst 'anr) V `(Lsyl skd_run (iand ,(snd 'anr) (iand (Lsyl st anl) (iand (La1i ,V) ,nw))))))))
		(theorem F skd_callJump ((Q wff) (I T P R B class) (h m o w g z set) (st #"Q -> skd_stack h o w z") (go #"Q -> skd_goes I T P R B g z"))
			#"Q -> skr_first I T P R h m (skd_env o w) (yb_jump g (sxd_from1 (sxd_cons u1 (sxd_cons u2 mz)))) B" (named '(!! skdCallJump q1 st go)))
		(theorem F skdCallRule ((I T P R B class) (bound g z h m o w n set)) #"skd_code P B T -> skd_ruleCall I T P R B"
			(rule '(g z) `(!! opsUse n (Lsyl abpD_natSet (Lsyl natvNat ,(pth 'anr 'anl)))
				(!! skd_doesI h m o w (Lsyl skd_codeSets ,(pth 'anl 'anl)) ,(jump-is (pth 'anl 'anr 'anl) '(opsSym anr) '(1 2))
					(skd_callJump anr ,(renamed `((n . ,(at 2 1))) (λ (lf rl eq) (rl '(skd_goes I T P R B n z) (pth (up 2) 'anr 'anr)))))))))

		# -- A block to return to is pushed

		(define F (congr-lemmas F '((skd_ret 1 #f))))
		(theorem F skdRetSlot1 ((H N class) (bound v o n set) (hN #"xSet N")) #"skd_slot H (yo_ofCode skl_ends N) (skd_ret N)"
			`(ax_mp (ax_mp tru (orrd (!! xPut n hN ,(renamed '((n . anr)) (λ (lf rl eq) `(iand ,(eq '(skd_ret n)) ,(eq '(yo_ofCode (skl_ends) n)))))))) (bi2i (!! skdSlotAt v o n))))
		(theorem F skd_retSlot ((H N class) (hN #"xSet N")) #"skd_slot H (yo_ofCode skl_ends N) (skd_ret N)" (named '(skdRetSlot1 hN)))
		(theorem F skdSlotRet1 ((H X class) (n set) (bound v o a set)) #"skd_slot H X (skd_ret n) -> X = yo_ofCode skl_ends n"
			`(Lmpd (bi1i (!! skdSlotAt v o a)) (eord
				,(case-ex '(v o) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl anl (xInjD ,(num 0) ,V ,(num 1) ,V ,(fst 'anr)))))
				,(case-ex '(a) (renamed `((n . (Lsyl anr (xInjD ,(num 0) ,V ,(num 0) ,V ,(fst 'anr))))) (λ (lf rl eq) (rl '(= X (yo_ofCode (skl_ends) n)) (snd 'anr))))))))
		(theorem F skd_slotRet ((H X class) (n set)) #"skd_slot H X (skd_ret n) -> X = yo_ofCode skl_ends n" (named 'skdSlotRet1))
		(define NEXT `(ax_mp ,V skvSucSet))
		(define (address n) (pS (num 0) (num 1) n))
		(define jump16 '(oJump 16 (1 2 3 4)))
		(define rest4 (pS (num 5) (num 4) (address V) (set-of-body jump16)))
		(define rest3 (pS (num 5) (num 3) (set-of-op '(oToAny 3)) rest4))
		(define ret-set (pS (num 0) ENDS NEXT))
		(theorem F skdFrame1 ((Q wff) (I T P R B class) (h m o w l b z set) (bound k set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z") (to #"Q -> skv_is P (ms l) (pr skl_ends b)")
				(go #"Q -> skd_goes I T P R B l (pr (skd_ret (ms l)) z)"))
			#"Q -> skr_first I T P R h m (skd_env o w) (yb_let (Tb1 u1) (yb_addr (ms l)) (yb_let (Tb1 u1) (yo_toAny (Tb1 u1)) (yb_let u4 (yb_addr l) (yb_jump u10 (sxd_from1 (sxd_cons u1 (sxd_cons u2 (sxd_cons (Tb1 u1) (sxd_cons u4 mz))))))))) B"
			(uses '(k) '(Lsyl (!! skd_goesBlock k) go)
				(let* ((stores `(La1i (iani ,V ,V))) (nw (snd '(Lsyl skd_stackSets (Lsyl st anl)))) (vals (list (object-of `(La1i ,V)) (word-of nw))) (e0 (enter vals)) (ne-of (λ (t) `(La1i (xPairNe ,t))))
							(e1 (cons (list 3 `(La1i (xSetP ,CODE ,NEXT)) #t) e0)) (e2 (cons (list 3 `(La1i (xSetP ,ANY ,ret-set)) #t) e1)) (e3 (cons (list 4 `(La1i (xSetP ,CODE ,V)) #t) e2)))
					`(skr_letFirst ,(num 3) ,(address NEXT) ,rest3 (iand (Lsyl (skv_opAddr ,NEXT ,ENDS ,V) (iand ,stores (Lsyl to anl))) ,(ne-of CODE))
						(skr_let ,(num 3) ,(set-of-op '(oToAny 3)) ,rest4 (iand (Lsyl (skv_opOfCode ,(num 3) ,ENDS) (iand ,stores (iand (La1i ,NEXT) ,(look e1 3)))) ,(ne-of ANY))
							(skr_let ,(num 4) ,(address V) ,(set-of-body jump16) (iand (Lsyl (skv_opAddr ,V ,ENDS ,V) (iand ,stores anr)) ,(ne-of CODE))
								,(run-jump 16 e3 '(1 2 3 4) (append vals (list (cons ANY `(La1i ,ret-set)) (code-of `(La1i ,V)))) (set-of-types (list ANY BV64 ANY CODE)) (body-set 16) (code-at '(Lsyl code anl) 16)
									`(skd_run16 (Lsyl code anl) (Lsyl st anl) (La1i (iani ,ret-set (skd_retSlot ,NEXT))) (Lsyl go anl)))))))))
		(theorem F skd_frame ((Q wff) (I T P R B class) (h m o w l b z set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z") (to #"Q -> skv_is P (ms l) (pr skl_ends b)")
				(go #"Q -> skd_goes I T P R B l (pr (skd_ret (ms l)) z)"))
			#"Q -> skr_first I T P R h m (skd_env o w) (yb_let (Tb1 u1) (yb_addr (ms l)) (yb_let (Tb1 u1) (yo_toAny (Tb1 u1)) (yb_let u4 (yb_addr l) (yb_jump u10 (sxd_from1 (sxd_cons u1 (sxd_cons u2 (sxd_cons (Tb1 u1) (sxd_cons u4 mz))))))))) B"
			(named '(!! skdFrame1 q1 code st to go)))
		(theorem F skdToAnyC ((A B class)) #"A = B -> yo_toAny A = yo_toAny B" (proof (by congr)))
		(define (let-of n op more) # each a pair of the proofs of the type and of what it is
			(cons `(sxn_syl3 sx_isOTerm_oLet ,(any (nat-type n)) ,(car op) ,(car more))
				(tr `(sxn_syl3 yod_termLet ,(any (nat-type n)) ,(car op) ,(car more)) (let-cong (any (natv-of n)) (cdr op) (cdr more)))))
		(define (addr-of type is) (cons `(Lsyl sx_isOOp_oAddr ,type) (tr (any 'yod_opAddr) `(Lsyl skdAddrC ,is))))
		(theorem F skdFrameRule ((I T P R B class) (bound l z k h m o w g b set)) #"skd_code P B T -> skd_ruleFrame I T P R B"
			(rule '(l z)
				(let* ((of (λ (n . path) (apply pth (cons (up n) (cons 'anr path))))) (rl (renamed `((g . ,(at 3 1))) (λ (lf rl eq) rl))))
					`(!! opsUse g (Lsyl abpD_natSet (Lsyl natvNat ,(of 0 'anl 'anl)))
						,(uses '(b) `(Lsyl (!! skd_blockIs k b) ,(of 1 'anl 'anr))
							`(!! skd_doesI h m o w (Lsyl skd_codeSets ,(pth (up 2) 'anl))
								,(let ((ln (of 2 'anl 'anl)) (g-is `(opsSym ,(at 2 1))))
									(cdr (let-of 3 (addr-of `(Lsyl nat_incTy ,ln) (tr `(Lsyl sxa_incV ,ln) `(Lsyl skdSucEq ,g-is)))
										(let-of 3 (cons (any `(ax_mp ,(nat-type 3) sx_isOOp_oToAny)) (any `(mEqTr yod_opToAny (ax_mp ,(natv-of 3) skdToAnyC))))
											(let-of 4 (addr-of ln g-is)
												(cons `(sylc sx_isOTerm_oJump ,(any (nat-type 16)) ,(args-type '(1 2 3 4))) (jump-is (any (nat-type 16)) (any (natv-of 16)) '(1 2 3 4))))))))
								(skd_frame ,(pth (up 3) 'anl) anr ,(rl '(skv_is P (ms g) (pr (skl_ends) b)) (at 3 2)) ,(rl '(skd_goes I T P R B g (pr (skd_ret (ms g)) z)) (of 3 'anr)))))))))

		# -- Block 26: the last value goes to the place of the block, which is jumped to

		(theorem F skdRetNums ((P Q D W class)) #"(((pNat P /\ W = ms P) /\ (pNat Q /\ pNat D)) /\ pAdd Q (ms D) = W) /\ ~ paLT u10000000 W -> (((pNat P /\ paLT P word_mod64) /\ paLT P u10000000) /\ (pAdd P u1 = W /\ (pNat W /\ paLT W word_mod64))) /\ (((pNat Q /\ paLT Q word_mod64) /\ paLT Q u10000000) /\ (pNat (ms D) /\ paLT (ms D) word_mod64))"
			(proof (by lia :cert ((((#false ((0 -1) (2 1))) ((0 -1) (2 1))) (((0 -1)) (#false ((2 1))))) (((#false ((1 1) (2 1))) ((1 1) (2 1))) (#false ((1 1) (2 1))))))))
		(define k26 (cadr (block-of 26)))
		(theorem F skdRet1 ((Q wff) (I T P R B class) (h m o w i d n v y x z set) (bound s p c q a u k set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z")
				(is #"Q -> i = ms d") (zs #"Q -> z = pr (skd_val v) y") (dr #"Q -> skd_drop d z (pr (skd_ret n) x)") (go #"Q -> skd_goes I T P R B n (pr (skd_val v) x)"))
			#"Q -> skr_run I T P R h m (skd_env1 o w i) skb_26 B"
			(uses '(s) '(Lsyl anr (Lsyl (bi1i (!! skdStackIs s)) st))
				(uses '(p c) `(Lsyl (!! skd_lastVal p c) ,(renamed '((z . (Lsyl zs anl))) (λ (lf rl eq) (lf '(sx_ind (skd_slotsRule h s) (pr w z)) (snd 'anr)))))
					(note `(Lsyl (skd_dropUnderC (xSetP ,(pS (num 0) V) ,V))(iand (Lsyl dr ,(up 2)) ,(snd (at 2 1))))
						(uses '(q a) `(Lsyl (!! skd_underPop q a u ,(pS (num 0) V)) (iand ,(snd 'anr) ,(fst 'anr)))
							(uses '(k) `(Lsyl (!! skdGoesFrom k) (Lsyl go ,(up 4)))
								(let* ((D 5) (q0 (λ (p) `(Lsyl ,p ,(up D)))) (stores `(La1i (iani ,V ,V))) (obj (fst (at D 1))) (last (at D 2)) (place (at D 4)) (room (q0 '(Lsyl anl (Lsyl (bi1i (!! skdStackIs s)) st))))
											(nums `(Lsyl skdRetNums (iand (iand (iand (iand (Lsyl skdSlotsNat ,(snd (snd last))) ,(fst (snd last))) (iand ,(pth place 'anr 'anl 'anl) ,(fst (at D 3)))) ,(pth place 'anr 'anl 'anr)) ,room)))
											(np (pth nums 'anl 'anl)) (nw (pth nums 'anl 'anr 'anr)) (nq (pth nums 'anr 'anl)) (nd (pth nums 'anr 'anr)) (ni `(mpbird (Lsyl bNatCong ,(q0 'is)) ,(fst nd)))
											(code-is `(Lsyl skd_slotRet ,(pth place 'anl 'anr))) (wrote `(Lsyl skdWrite0 (iand (iand ,obj ,(snd (snd place))) (iand (iand ,(fst (fst nq)) ,(snd nq)) (iand (La1i (! sklRefSet c)) (Lsyl skd_slotI ,(snd (fst last))))))))
											(next `(Lsyl skdNext (iand ,(fst (fst nq)) ,(snd nq))))
											(slot-op (λ (env a i low is) `(Lsyl (skv_opReadSlot ,(num a) ,(num i)) (iand ,stores (iand (iand ,(look env a) ,obj) (iand (iand ,(look env i) ,low) (iand (La1i ,V) ,is)))))))
											(k1 (cadddr k26)) (k2 (cadddr k1)) (k3 (cadddr k2)) (k4 (cadddr k3)) (k5 (cadddr k4)) (k6 (cadddr k5)) (k7 (caddr k6)) (code-set (pS (num 0) ENDS V))
											(e0 (enter (list (object-of `(La1i ,V)) (word-of (fst nw)) (word-of ni)))) (e1 (put-word 4 (lit 1) e0)) (e2 (put-word 5 (fst (fst np)) e1)) (e3 (put-object 5 e2)) (e4 (put-word 2 (fst (fst nq)) e3))
											(e5 (cons (list 6 `(La1i (xSetP ,ANY ,code-set)) #t) e4)) (e6 (cons (list 6 `(La1i (xSetP ,CODE ,V)) #t) e5)) (e7 (put-word 2 (fst (fst next)) e6))
											(stores2 `(iand (Lsyl sklPutSet (iand (La1i ,V) (iand (La1i ,V) ,rep-is))) (La1i ,V))))
									(run-let k26 BV64 (const-op stores 1)
										(run-let k1 BV64 (sub-op stores (look e1 2) (look e1 4) (fst nw) (lit 1) (fst np) (pth nums 'anl 'anr 'anl) (snd nw))
											(run-let k2 ANY (slot-op e2 1 5 (snd np) (fst (fst last)))
												(run-let k3 BV64 (sub-op stores (look e3 2) (look e3 3) (fst nw) ni (fst nq) `(mEqTrd (Lsyl skdPlusC ,(q0 'is)) ,(pth place 'anr 'anl 'anr)) (snd nw))
													(run-let k4 ANY (slot-op e4 1 2 (snd nq) `(mpbid (Lsyl skdIsC ,code-is) ,(pth place 'anl 'anl)))
														(run-let k5 CODE `(Lsyl (skv_opCast ,(num 6) ,ENDS) (iand ,stores (iand (La1i ,V) ,(look e5 6))))
															(run-do k6 (put-slot stores e6 1 2 5 obj (snd nq) `(La1i ,V) `(La1i (! sklRefSet c)))
																(run-let k7 BV64 (word-op 'skv_opAdd stores2 (look e6 2) (look e6 4) (fst (fst nq)) (lit 1) (fst (fst next)) (snd (fst next)) `(mpbird (Lsyl skxRemC ,(snd next)) (Lsyl skxRemSelf ,(fst next))))
																	(jump-to 6 e7 `(La1i ,V) (fst (fst next)) (look e7 6) (fst 'anr) `(iand ,(snd 'anr) (iand ,(fst wrote) (iand (La1i ,V) ,(fst (fst next)))))))))))))))))))))
		(theorem F skd_run26 ((Q wff) (I T P R B class) (h m o w i d n v y x z set) (code #"Q -> skd_code P B T") (st #"Q -> skd_stack h o w z")
				(is #"Q -> i = ms d") (zs #"Q -> z = pr (skd_val v) y") (dr #"Q -> skd_drop d z (pr (skd_ret n) x)") (go #"Q -> skd_goes I T P R B n (pr (skd_val v) x)"))
			#"Q -> skr_run I T P R h m (skd_env1 o w i) skb_26 B" (named '(skdRet1 code st is zs dr go)))
		(theorem F skdRetRule ((I T P R B class) (bound i d n v y x z h m o w g set)) #"skd_code P B T -> skd_ruleRet I T P R B"
			(rule '(i d n v y x z)
				(let* ((of (λ path (apply pth (cons 'anr path)))) (deep (λ (p) `(Lsyl ,p ,(up 2)))) (is `(mEqTrd ,(at 2 1) ,(deep (of 'anl 'anl 'anr)))) (dr (deep (of 'anl 'anr 'anr))))
					`(!! skd_into1 h m o w g ,@(routine 26) ,(of 'anl 'anl 'anl) anl (Lsyl anr (Lsyl (skd_belowTop ,(pS (num 0) V)) (iand anr (iand ,dr ,is)))) ,(code-at 'anl 26)
						(skd_run26 ,(deep 'anl) anr ,is ,(deep (of 'anl 'anr 'anl)) ,dr ,(deep (of 'anr)))))))

		# -- All rules

		(theorem F skd_noneRule ((I T P R B class)) #"skd_code P B T -> skd_ruleNone I T P R B" (with-dummies ,(names-of 6) 'skdNoneRule))
		(theorem F skd_callRule ((I T P R B class)) #"skd_code P B T -> skd_ruleCall I T P R B" (with-dummies ,(names-of 7) 'skdCallRule))
		(theorem F skd_frameRule ((I T P R B class)) #"skd_code P B T -> skd_ruleFrame I T P R B" (with-dummies ,(names-of 9) 'skdFrameRule))
		(theorem F skd_retRule ((I T P R B class)) #"skd_code P B T -> skd_ruleRet I T P R B" (with-dummies ,(names-of 12) 'skdRetRule))
		(theorem F pub skd_allRules ((I T P R B class)) #"skd_code P B T -> skd_rules I T P R B"
			'(iand (iand (iand skd_frameRule skd_varRule) (iand skd_constructRule skd_numberRule))
				(iand (iand (iand skd_fieldRule skd_testRule) (iand skd_retRule skd_tailRule)) (iand skd_callRule skd_noneRule))))

		# -- Only 1 value is left: the run leaves with it

		(def F local skdBottomOk ((Y class) (dummy w r set)) wff #"A. w A. r (Y = pr w r -> (r = mz -> w = mz))")
		(theorem F skdBottomOkC ((X Y class)) #"X = Y -> (skdBottomOk X <-> skdBottomOk Y)" (all* '(w r) '(imeq1d Teqeq1)))
))
