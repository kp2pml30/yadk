# Safe runs through a body, a rule per form
(define-library (frontend sx baseline proof run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof maps) F) frontend/sx/baseline/proof/maps:)
		(prefix (only (backend amd64-bootstrap proof sitejump) F) backend/amd64-bootstrap/proof/sitejump:))
	(export F state-specs run-sets lifted in-q step-at)
	(begin
		(define F (unit "frontend/sx/baseline/proof/run"))
		(import-unit F frontend/sx/baseline/proof/maps:F)
		(import-unit F backend/amd64-bootstrap/proof/sitejump:F)
		(define V 'xSetS)
		(define ES '(xSetP xSetS xSetS))

		(def F skr_run ((I T P R H M G K B class)) wff
			#"(xSet H /\ xSet M) /\ (xSet G /\ xSet B) -> skr_safe I T (yo_step P) R (yo_state H M G K) B")
		(theorem F pub skr_sets ((Q wff) (I T P R H M G K B class) (h #"Q /\ (xSet H /\ xSet M) -> skr_run I T P R H M G K B"))
			#"Q -> skr_run I T P R H M G K B"
			'(exp (Lmpd anr (Lsyl h (iand anl (Lsyl anl anr))))))
		(def F skv_op ((P F H M G V I N class) (dummy v i n e set)) wff
			#"(xSet V /\ (xSet I /\ xSet N)) /\ (yo_op P F H M G V I N mz /\ A. v A. i A. n A. e (yo_op P F H M G v i n e -> (v = V /\ i = I) /\ (n = N /\ e = mz)))")
		(def F skr_first ((I T P R H M G K B class)) wff
			#"(xSet H /\ xSet M) /\ (xSet G /\ xSet B) -> skr_next I T (yo_step P) R (yo_state H M G K) B")
		(define F (congr-lemmas F '((xSet 1 #t) (skr_safe 6 #t) (skr_next 6 #t) (skr_run 9 #t) (skv_is 3 #t) (skv_op 8 #t))))
		# the sets of a run, by the context of its definition at depth D
		(define (run-sets d) (let ((s (snd (up d)))) (list (pth s 'anl 'anl) (pth s 'anl 'anr) (pth s 'anr 'anl) (pth s 'anr 'anr))))
		(define state-specs (zip (λ (n p) (list n p)) '(h m g b) (run-sets 0)))
		(theorem F skrFirstRun ((I T P R H M G K B class) (hK #"xSet K")) #"skr_first I T P R H M G K B -> skr_run I T P R H M G K B"
			`(exp ,(with-sets state-specs
				(λ (d lf rl eq)
					(lf '(skr_safe I T (yo_step P) R (yo_state h m g K) b)
						`(Lsyl (skr_step ,(pS V V V 'hK) ,V)
							,(rl '(skr_next I T (yo_step P) R (yo_state h m g K) b) `(Lmpd ,(snd (up d)) ,(fst (up d))))))))))
		(theorem F skvSetSet ((G N V class)) #"xSet G /\ (xSet N /\ xSet V) -> xSet (yb_set G N V)"
			(with-sets `((g ,(up 1)) (n ,(pth 'anr 'anl)) (v ,(pth 'anr 'anr)))
				(λ (d lf rl eq) (lf '(xSet (yb_set g n v)) `(La1i (abp_setSet ,V ,ES))))))

		# the state after a let of the op's outcome
		(define next-set (pS V V `(abp_setSet ,V ,ES) V))
		(theorem F skrLetNext ((Q wff) (I T P R class) (h m g x f j b set) (bound v i n e d p e2 c2 t set)
				(some #"Q -> E. v E. i E. n E. e yo_op P f h m g v i n e")
				(all #"Q /\ yo_op P f h m g v i n e -> ~ v = mz /\ (e = mz /\ skr_safe I T (yo_step P) R (yo_state i n (yb_set g x v) j) b \/ E. d (pr b (pr e d) e. T /\ skr_safe I T (yo_step P) R (yo_state i n (yb_set g x v) j) d))"))
			#"Q -> skr_next I T (yo_step P) R (yo_state h m g (yb_let x f j)) b"
			`(Lsyl (bi2i (!! skrNextAt p e2 c2 d)) (iand
				,(uses '(v i n e) 'some
					(put-as 'p `(xSetP ,V ,next-set)
						`(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl (obp_let ,V ,V ,V ,V ,V ,V ,V ,V ,V ,V) (iand anlr ,(fst `(Lsyl all ,(up 1))))))))
				(!! iald e2 @ !! iald c2 @ exp ,(wits `((k ,(pS (num 5) V V V)) (t ,ES))
					(uses '(v n i e) `(sylc (!! obp_letE v n i e) anlr
							,(renamed '((k . anlr) (t . anr)) (λ (lf rl eq) (rl '(wcel (pr (yo_state h m g k) t) (yo_step P)) (at 3 1)))))
						(note `(xInjD ,V ,V ,V ,next-set (mEqTrd (opsSym ,(at 4 3)) ,(snd (snd 'anr))))
							(let ((next `(Lmpd ,(snd 'anr) (Lsyl skr_safeEq (iand (opsSym ,(snd (at 2 1))) ,refl)))))
								`(Lmpd ,(snd `(Lsyl all (iand ,(up 5) ,(fst (at 5 4))))) (orimd
									(exp (iand (mEqTrd ,(fst (at 2 1)) ,(fst 'anr)) ,next))
									,(im-ex '(d) `(iand (mpbird (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq1 ,(fst (at 2 1))))) ,(fst 'anr)) ,next))))))))))))

		(theorem F skrLetAnyFirst ((Q wff) (I T P R H M G B X F J class) (bound v i n e d set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J")
				(some #"Q -> E. v E. i E. n E. e yo_op P F H M G v i n e")
				(all #"Q /\ yo_op P F H M G v i n e -> ~ v = mz /\ (e = mz /\ skr_run I T P R i n (yb_set G X v) J B \/ E. d (pr B (pr e d) e. T /\ skr_run I T P R i n (yb_set G X v) J d))"))
			#"Q -> skr_first I T P R H M G (yb_let X F J) B"
			(let* ((specs (append state-specs '((x (La1i hX)) (f (La1i hF)) (j (La1i hJ))))))
				`(exp ,(with-sets specs
					(λ (d lf rl eq)
						(lf '(skr_next I T (yo_step P) R (yo_state h m g (yb_let x f j)) b)
							`(!! skrLetNext v i n e d p e2 c2 t
								,(map-ex '(v i n e) `(Lsyl some ,(fst (up d)))
									(renamed (sets-given specs 1) (λ (lf rl eq) (rl '(yo_op P f h m g v i n e) 'anr))))
								,(let* ((out (renamed (sets-given specs 1) (λ (lf rl eq) `(Lsyl all (iand ,(fst (up (+ d 1))) ,(lf '(yo_op P f h m g v i n e) 'anr))))))
										(safe
											(λ (rl b set-b)
												(rl `(skr_safe I T (yo_step P) R (yo_state i n (yb_set g x v) j) ,b)
													`(Lmpd (iand (iand (La1i xSetS) (La1i xSetS))
															(iand (Lsyl skvSetSet (iand ,(list-ref (run-sets (+ d 2)) 2) (iand (La1i hX) (La1i xSetS)))) ,set-b))
														,(snd 'anr))))))
									`(iand ,(fst out)
										,(renamed (sets-given specs 2)
											(λ (lf rl eq)
												`(Lmpd ,(snd out) (orimd
													(exp (iand ,(fst 'anr) ,(safe rl 'b (list-ref (run-sets (+ d 2)) 3))))
													,(im-ex '(d) `(iand ,(rl '(wcel (pr b (pr e d)) T) (fst 'anr)) ,(safe rl 'd '(La1i xSetS)))))))))))))))))
		(define let-run `(skrFirstRun ,(pS (num 5) 'hX 'hF 'hJ)))
		(theorem F pub skr_letAny ((Q wff) (I T P R H M G B X F J class) (bound v i n e d set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J")
				(some #"Q -> E. v E. i E. n E. e yo_op P F H M G v i n e")
				(all #"Q /\ yo_op P F H M G v i n e -> ~ v = mz /\ (e = mz /\ skr_run I T P R i n (yb_set G X v) J B \/ E. d (pr B (pr e d) e. T /\ skr_run I T P R i n (yb_set G X v) J d))"))
			#"Q -> skr_run I T P R H M G (yb_let X F J) B"
			`(Lsyl ,let-run (!! skrLetAnyFirst v i n e d hX hF hJ some all)))

		# An op with 1 outcome
		(define (op-part . path) (with-dummies (v2 i2 n2 e2) (apply pth (cons 'Lid path))))
		(theorem F skvOpV ((P F H M G V O N class)) #"skv_op P F H M G V O N -> xSet V" (op-part 'anl 'anl))
		(theorem F skvOpO ((P F H M G V O N class)) #"skv_op P F H M G V O N -> xSet O" (op-part 'anl 'anr 'anl))
		(theorem F skvOpN ((P F H M G V O N class)) #"skv_op P F H M G V O N -> xSet N" (op-part 'anl 'anr 'anr))
		(theorem F skvOpDo ((P F H M G V O N class)) #"skv_op P F H M G V O N -> yo_op P F H M G V O N mz" (op-part 'anr 'anl))
		(theorem F skvOpSome ((P F H M G V O N class) (bound v i n e set)) #"skv_op P F H M G V O N -> E. v E. i E. n E. e yo_op P F H M G v i n e"
			(with-sets '((v1 skvOpV) (i1 skvOpO) (n1 skvOpN))
				(λ (d lf rl eq)
					`(!! xPut v ,V @ !! xPut i ,V @ !! xPut n ,V @ !! xPut e ,(num 0)
						,(renamed `((v . (mEqTrd ,(at 7 4) ,(at 7 1))) (i . (mEqTrd ,(at 7 5) ,(at 7 2))) (n . (mEqTrd ,(at 7 6) ,(at 7 3))) (e . anr))
							(λ (lf rl eq) (rl '(yo_op P F H M G v i n e) `(Lsyl skvOpDo ,(up 7)))))))))
		(theorem F skvOpOnly ((P F H M G V O N class) (bound v i n e set))
			#"skv_op P F H M G V O N /\ yo_op P F H M G v i n e -> (v = V /\ i = O) /\ (n = N /\ e = mz)"
			`(Lmpd anr ,(all-of '(v i n e) (pth 'anl 'anr 'anr))))
		(define out-given `((v . ,(fst (fst 'anr))) (i . ,(snd (fst 'anr))) (n . ,(fst (snd 'anr)))))
		(theorem F pub skr_letFirst ((Q wff) (I T P R H M G B X F J V O N class) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J")
				(op #"Q -> skv_op P F H M G V O N /\ ~ V = mz") (go #"Q -> skr_run I T P R O N (yb_set G X V) J B"))
			#"Q -> skr_first I T P R H M G (yb_let X F J) B"
			`(!! skrLetAnyFirst v i n e d hX hF hJ (Lsyl skvOpSome ,(fst 'op))
				,(note `(Lsyl skvOpOnly (iand ,(fst '(Lsyl op anl)) anr))
					(renamed out-given
						(λ (lf rl eq)
							`(iand ,(rl '(not (= v mz)) (snd `(Lsyl op ,(up 2))))
								(orld (iand ,(snd (snd 'anr)) ,(rl '(skr_run I T P R i n (yb_set G X v) J B) `(Lsyl go ,(up 2)))))))))))
		(theorem F pub skr_let ((Q wff) (I T P R H M G B X F J V O N class) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J")
				(op #"Q -> skv_op P F H M G V O N /\ ~ V = mz") (go #"Q -> skr_run I T P R O N (yb_set G X V) J B"))
			#"Q -> skr_run I T P R H M G (yb_let X F J) B"
			`(Lsyl ,let-run (skr_letFirst hX hF hJ op go)))

		# A step with 1 outcome, a silent one
		(theorem F skrOneNext ((Q wff) (I T S R A C B class) (bound p e c d t set) (hA #"xSet A") (hC #"xSet C") (hB #"xSet B")
				(st #"Q -> pr A (pr mz C) e. S") (un #"Q -> pr A t e. S -> t = pr mz C") (go #"Q -> skr_safe I T S R C B"))
			#"Q -> skr_next I T S R A B"
			`(Lsyl (bi2i (!! skrNextAt p e c d)) (iand
				,(put-as 'p `(xSetP ,(num 0) hC) '(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl st anl)))
				(!! iald e @ !! iald c @ exp ,(wits `((t ,ES))
					(note `(xInjD ,V ,V ,(num 0) hC (mEqTrd (opsSym anr) (sylc un ,(up 2) (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) ,(at 2 1)))))
						`(orld (iand ,(fst 'anr) (Lmpd (Lsyl go ,(up 3)) (Lsyl skr_safeEq (iand (opsSym ,(snd 'anr)) ,refl)))))))))))
		(theorem F skrOne ((Q wff) (I T S R A C B class) (bound p e c d t set) (hA #"xSet A") (hC #"xSet C") (hB #"xSet B")
				(st #"Q -> pr A (pr mz C) e. S") (un #"Q -> pr A t e. S -> t = pr mz C") (go #"Q -> skr_safe I T S R C B"))
			#"Q -> skr_safe I T S R A B"
			'(Lsyl (skr_step hA hB) (!! skrOneNext p e c d t hA hC hB st un go)))

		# A run of BODY by a rule on sets, for the names of SPECS too: (RULE D LF RL SAFE) at depth D, where (SAFE STATE SETS GO) is
		# the run GO in Q from the state with the names, whose store, memory, environment and state of `T` are SETS
		(define (lifted-as good specs body rule)
			`(exp ,(with-sets (append state-specs specs)
				(λ (d lf rl eq)
					(lf `(,good I T (yo_step P) R (yo_state h m g ,body) b)
						(rule d lf rl
							(λ (state sets go)
								(rl `(skr_safe I T (yo_step P) R ,state b)
									`(Lmpd (iand (iand ,(car sets) ,(cadr sets)) (iand ,(caddr sets) ,(cadddr sets))) (Lsyl ,go ,(fst (up d))))))))))))
		(define (lifted specs body rule) (lifted-as 'skr_safe specs body rule))
		(define (in-q d p) `(Lsyl ,p ,(fst (up d))))
		# the names given at the end of a context for the step from the body, a set by S, to T
		(define (step-of k-set body)
			(λ (inv use)
				`(!! opsUse k (La1i ,k-set)
					,(uses (car inv) `(sylc ,(cadr inv) anr ,(renamed '((k . anr)) (λ (lf rl eq) (rl '(wcel (pr (yo_state h m g k) t) (yo_step P)) (at 2 1)))))
						use))))
		(theorem F skrDoSet ((Q wff) (I T P R class) (h m g f j b i2 n2 set) (bound v n i e p c d t k set)
				(op #"Q -> skv_op P f h m g mz i2 n2") (go #"Q -> skr_safe I T (yo_step P) R (yo_state i2 n2 g j) b"))
			#"Q -> skr_safe I T (yo_step P) R (yo_state h m g (yb_do f j)) b"
			`(!! skrOne p e c d t ,(pS V V V (num 6) V V) ,(pS V V V V) ,V
				(Lsyl (obp_do ,V ,V ,V ,V ,V ,V ,(num 0) ,V) (Lsyl skvOpDo op))
				(exp ,((step-of (pS (num 6) V V) '(yb_do f j)) '((v n i e) (!! obp_doE v n i e))
					(note `(Lsyl skvOpOnly (iand (Lsyl op ,(up 3)) ,(fst 'anr)))
						(renamed `((i . ,(snd (fst 'anr))) (n . ,(fst (snd 'anr))) (e . ,(snd (snd 'anr))))
							(λ (lf rl eq) `(mEqTrd ,(snd (snd 'anlr)) (opsSym ,(eq '(pr e (yo_state i n g j)))))))))) go))
		(theorem F pub skr_do ((Q wff) (I T P R H M G B F J O N class) (hF #"xSet F") (hJ #"xSet J")
				(op #"Q -> skv_op P F H M G mz O N") (go #"Q -> skr_run I T P R O N G J B"))
			#"Q -> skr_run I T P R H M G (yb_do F J) B"
			(lifted '((f (La1i hF)) (j (La1i hJ)) (i2 (Lsyl skvOpO (Lsyl op anl))) (n2 (Lsyl skvOpN (Lsyl op anl)))) '(yb_do f j)
				(λ (d lf rl safe)
					`(!! skrDoSet v n i e p c dd t k ,(rl '(skv_op P f h m g mz i2 n2) (in-q d 'op))
						,(safe '(yo_state i2 n2 g j)
							(list (in-q d '(Lsyl skvOpO op)) (in-q d '(Lsyl skvOpN op)) (list-ref (run-sets d) 2) (list-ref (run-sets d) 3)) 'go)))))

		(theorem F skvTyped ((G N T X U Y class) (hT #"xSet T") (hX #"xSet X") (hU #"xSet U") (hY #"xSet Y"))
			#"skv_is G N (pr T X) /\ pr N (pr U Y) e. G -> U = T /\ Y = X"
			`(!! opsUse w (La1i (xSetP hU hY)) (xInjD hU hY hT hX
				(mEqTrd (opsSym anr) (Lsyl skv_only (iand anll (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) anlr)))))))
		(define (step-at body) (renamed '((k . anr)) (λ (lf rl eq) (rl '(wcel (pr (yo_state h m g k) t) (yo_step P)) (at 2 1)))))
		(define (branch-set arm)
			(let ((bad `(exp (sylc absurd (La1i ,(ne 0 1))
						,((if (= arm 1) (λ (p) p) (λ (p) `(opsSym ,p)))
							(snd `(Lsyl (skvTyped (xSetP ,(num 0) ,(num 1)) ,(num arm) (xSetP ,(num 0) ,(num 1)) ,(num (- 1 arm))) (iand (Lsyl at ,(up 3)) ,(fst 'anr))))))))
					(good '(La1i anr)))
				`(!! skrOne p e c d t ,(pS V V V (num 7) V V V) ,(pS V V V V) ,V
					(Lsyl (,(if (= arm 1) 'obp_branch1 'obp_branch0) ,V ,V ,V ,V ,V ,V) (Lsyl skv_val at))
					(exp (!! opsUse k (La1i ,(pS (num 7) V V V))
						(Lmpd (sylc obp_branchE anr ,(step-at #f)) ,(if (= arm 1) `(eord (exp ,(snd 'anr)) ,bad) `(eord ,bad (exp ,(snd 'anr))))))) go)))
		(define (branch-lift arm)
			(lifted '((x (La1i hC)) (j (La1i hJ)) (j2 (La1i hK))) '(yb_branch x j j2)
				(λ (d lf rl safe)
					`(!! ,(if (= arm 1) 'skrBranch1Set 'skrBranch0Set) p e c dd t k ,(rl `(skv_is g x (pr (yb_bv u1) ,(if (= arm 1) 'u1 'mz))) (in-q d 'at))
						,(safe `(yo_state h m g ,(if (= arm 1) 'j 'j2)) (run-sets d) 'go)))))
		(theorem F skrBranch1Set ((Q wff) (I T P R class) (h m g x j j2 b set) (bound p e c d t k set)
				(at #"Q -> skv_is g x (pr (yb_bv u1) u1)") (go #"Q -> skr_safe I T (yo_step P) R (yo_state h m g j) b"))
			#"Q -> skr_safe I T (yo_step P) R (yo_state h m g (yb_branch x j j2)) b" (branch-set 1))
		(theorem F skrBranch0Set ((Q wff) (I T P R class) (h m g x j j2 b set) (bound p e c d t k set)
				(at #"Q -> skv_is g x (pr (yb_bv u1) mz)") (go #"Q -> skr_safe I T (yo_step P) R (yo_state h m g j2) b"))
			#"Q -> skr_safe I T (yo_step P) R (yo_state h m g (yb_branch x j j2)) b" (branch-set 0))
		(theorem F pub skr_branch1 ((Q wff) (I T P R H M G B C J K class) (hC #"xSet C") (hJ #"xSet J") (hK #"xSet K")
				(at #"Q -> skv_is G C (pr (yb_bv u1) u1)") (go #"Q -> skr_run I T P R H M G J B"))
			#"Q -> skr_run I T P R H M G (yb_branch C J K) B" (branch-lift 1))
		(theorem F pub skr_branch0 ((Q wff) (I T P R H M G B C J K class) (hC #"xSet C") (hJ #"xSet J") (hK #"xSet K")
				(at #"Q -> skv_is G C (pr (yb_bv u1) mz)") (go #"Q -> skr_run I T P R H M G K B"))
			#"Q -> skr_run I T P R H M G (yb_branch C J K) B" (branch-lift 0))

		# Jumps, to a body J for the types S
		(theorem F skrTypesC ((G A E S class)) #"yb_args G A = E /\ yb_types E = S -> yb_types (yb_args G A) = S"
			'(mEqTrd (Lsyl abp_sjTyC anl) anr))
		(theorem F skrEnterEq ((P N G A J S class)) #"yb_types (yb_args G A) = S -> (yo_enters P N (yb_args G A) J <-> pr N (pr S J) e. P)"
			'(Lsyl skrElL (Lsyl xEq2 xEq1)))
		(define types-of '(Lsyl skrTypesC (iand ar ty)))
		(define jump-to '(Lsyl xEq2 (Lsyl congr_yo_state (iand (La1i mEqId) (iand (La1i mEqId) (iand ar (La1i mEqId)))))))
		(theorem F skrJumpNext ((Q wff) (I T P R class) (h m g a n g2 s j b set) (bound p e c d t k j2 set)
				(ok #"Q -> yb_argsOk g a") (ar #"Q -> yb_args g a = g2") (ty #"Q -> yb_types g2 = s") (at #"Q -> skv_is P n (pr s j)")
				(go #"Q -> skr_safe I T (yo_step P) R (yo_state h m g2 j) b"))
			#"Q -> skr_next I T (yo_step P) R (yo_state h m g (yb_jump n a)) b"
			`(!! skrOneNext p e c d t ,(pS V V V (num 8) V V) ,(pS V V V V) ,V
				(mpbid (Lsyl skrElL (Lsyl xEq2 ,jump-to))
					(Lsyl (obp_jump ,V ,V ,V ,V ,V ,V abp_sjSetArgs) (iand ok (mpbird (Lsyl skrEnterEq ,types-of) (Lsyl skv_val at)))))
				(exp (!! opsUse k (La1i ,(pS (num 8) V V))
					,(uses '(j2) (snd `(sylc (!! obp_jumpE j2) anr ,(step-at #f)))
						`(mEqTrd ,(snd 'anr)
							(Lsyl xEq2 (Lsyl congr_yo_state (iand (La1i mEqId) (iand (La1i mEqId) (iand (Lsyl ar ,(up 3))
								,(snd `(Lsyl (skvTyped ,V ,V ,V ,V) (iand (Lsyl at ,(up 3)) (mpbid (Lsyl skrEnterEq (Lsyl ,types-of ,(up 3))) ,(fst 'anr)))))))))))))) go))
		(theorem F skrArgsSet ((G A E class) (bound g a set)) #"(xSet G /\ xSet A) /\ yb_args G A = E -> xSet E"
			`(!! opsUse g anll (!! opsUse a (Lsyl anlr anl)
				(sylc abp_sjSetEq (mEqTrd (Lsyl congr_yb_args (iand anlr anr)) ,(at 3 1)) (La1i abp_sjSetArgs)))))
		(theorem F pub skr_jumpFirst ((Q wff) (I T P R H M G B N A E S J class) (hN #"xSet N") (hA #"xSet A") (hS #"xSet S") (hJ #"xSet J")
				(ok #"Q -> yb_argsOk G A") (ar #"Q -> yb_args G A = E") (ty #"Q -> yb_types E = S")
				(at #"Q -> skv_is P N (pr S J)") (go #"Q -> skr_run I T P R H M E J B"))
			#"Q -> skr_first I T P R H M G (yb_jump N A) B"
			(let ((args-set (λ (d) `(Lsyl (!! skrArgsSet g0 a0) (iand (iand ,(list-ref (run-sets d) 2) (La1i hA)) ,(in-q d 'ar))))))
				(lifted-as 'skr_next `((n (La1i hN)) (a (La1i hA)) (g2 ,(args-set 0)) (s (La1i hS)) (j (La1i hJ))) '(yb_jump n a)
					(λ (d lf rl safe)
						`(!! skrJumpNext p e c dd t k j2 ,(rl '(yb_argsOk g a) (in-q d 'ok)) ,(rl '(= (yb_args g a) g2) (in-q d 'ar))
							,(rl '(= (yb_types g2) s) (in-q d 'ty)) ,(rl '(skv_is P n (pr s j)) (in-q d 'at))
							,(safe '(yo_state h m g2 j)
								(list (car (run-sets d)) (cadr (run-sets d)) (args-set d) (list-ref (run-sets d) 3)) 'go))))))
		(theorem F pub skr_jump ((Q wff) (I T P R H M G B N A E S J class) (hN #"xSet N") (hA #"xSet A") (hS #"xSet S") (hJ #"xSet J")
				(ok #"Q -> yb_argsOk G A") (ar #"Q -> yb_args G A = E") (ty #"Q -> yb_types E = S")
				(at #"Q -> skv_is P N (pr S J)") (go #"Q -> skr_run I T P R H M E J B"))
			#"Q -> skr_run I T P R H M G (yb_jump N A) B"
			`(Lsyl (skrFirstRun ,(pS (num 8) 'hN 'hA)) (skr_jumpFirst hN hA hS hJ ok ar ty at go)))

		# A jump to a code value: its type and its block are those of the value
		(theorem F skrCodeEq ((G C A S N class)) #"yb_types (yb_args G A) = S -> (yb_at G C (yb_code (yb_types (yb_args G A))) N <-> yb_at G C (yb_code S) N)"
			'(Lsyl skrElL (Lsyl xEq2 (Lsyl xEq1 xEq2))))
		(theorem F skrEnterB ((P G J B N class)) #"B = N -> (yo_enters P B G J <-> yo_enters P N G J)" '(Lsyl skrElL xEq1))
		(define code-set `(xSetP ,(num 1) ,V))
		(theorem F skrJumpIndSet ((Q wff) (I T P R class) (h m g c a n g2 s j b set) (bound p e c2 d t k b2 j2 set)
				(ok #"Q -> yb_argsOk g a") (ar #"Q -> yb_args g a = g2") (ty #"Q -> yb_types g2 = s")
				(to #"Q -> skv_is g c (pr (yb_code s) n)") (at #"Q -> skv_is P n (pr s j)")
				(go #"Q -> skr_safe I T (yo_step P) R (yo_state h m g2 j) b"))
			#"Q -> skr_safe I T (yo_step P) R (yo_state h m g (yb_jumpInd c a)) b"
			`(!! skrOne p e c2 d t ,(pS V V V (num 9) V V) ,(pS V V V V) ,V
				(mpbid (Lsyl skrElL (Lsyl xEq2 ,jump-to))
					(Lsyl (obp_jumpInd ,V ,V ,V ,V ,V ,V ,V abp_sjSetArgs) (iand ok (iand
						(mpbird (Lsyl skrCodeEq ,types-of) (Lsyl skv_val to)) (mpbird (Lsyl skrEnterEq ,types-of) (Lsyl skv_val at))))))
				(exp (!! opsUse k (La1i ,(pS (num 9) V V))
					,(uses '(b2 j2) (snd `(sylc (!! obp_jumpIndE b2 j2) anr ,(step-at #f)))
						(note (snd `(Lsyl (skvTyped ,code-set ,V ,code-set ,V)
								(iand (Lsyl to ,(up 3)) (mpbid (Lsyl skrCodeEq (Lsyl ,types-of ,(up 3))) ,(fst (fst 'anr))))))
							`(mEqTrd ,(snd (at 2 1))
								(Lsyl xEq2 (Lsyl congr_yo_state (iand (La1i mEqId) (iand (La1i mEqId) (iand (Lsyl ar ,(up 4))
									,(snd `(Lsyl (skvTyped ,V ,V ,V ,V) (iand (Lsyl at ,(up 4))
										(mpbid (Lsyl skrEnterEq (Lsyl ,types-of ,(up 4))) (mpbid (Lsyl skrEnterB anr) ,(snd (fst (at 2 1)))))))))))))))))) go))
		(theorem F pub skr_jumpInd ((Q wff) (I T P R H M G B N C A E S J class) (hN #"xSet N") (hC #"xSet C") (hA #"xSet A") (hS #"xSet S")
				(hJ #"xSet J") (ok #"Q -> yb_argsOk G A") (ar #"Q -> yb_args G A = E") (ty #"Q -> yb_types E = S")
				(to #"Q -> skv_is G C (pr (yb_code S) N)") (at #"Q -> skv_is P N (pr S J)") (go #"Q -> skr_run I T P R H M E J B"))
			#"Q -> skr_run I T P R H M G (yb_jumpInd C A) B"
			(let ((args-set (λ (d) `(Lsyl (!! skrArgsSet g0 a0) (iand (iand ,(list-ref (run-sets d) 2) (La1i hA)) ,(in-q d 'ar))))))
				(lifted `((c (La1i hC)) (n (La1i hN)) (a (La1i hA)) (g2 ,(args-set 0)) (s (La1i hS)) (j (La1i hJ))) '(yb_jumpInd c a)
					(λ (d lf rl safe)
						`(!! skrJumpIndSet p e c2 dd t k b2 j2 ,(rl '(yb_argsOk g a) (in-q d 'ok)) ,(rl '(= (yb_args g a) g2) (in-q d 'ar))
							,(rl '(= (yb_types g2) s) (in-q d 'ty)) ,(rl '(skv_is g c (pr (yb_code s) n)) (in-q d 'to))
							,(rl '(skv_is P n (pr s j)) (in-q d 'at))
							,(safe '(yo_state h m g2 j)
								(list (car (run-sets d)) (cadr (run-sets d)) (args-set d) (list-ref (run-sets d) 3)) 'go))))))
))
