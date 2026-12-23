# `sks_end` after the last argument: a constructor is made, a function is entered on its frame or on that of the caller
(define-library (frontend sx baseline proof sim-end-args)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx source tac) the meet at-of ialds)
		(only (frontend sx source match) ind-by hyp-in)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof sim-kont) above)
		(only (frontend sx baseline proof sim-rel) closed val-set spec)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-go-pats) down)
		(only (frontend sx baseline proof sim-go-eval) other-head by-kont run-from kont-as)
		(only (frontend sx baseline proof sim-end-rows) end never)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-go-give) F) frontend/sx/baseline/proof/sim-go-give:)
		(prefix (only (frontend sx baseline proof sim-end-rows) F) frontend/sx/baseline/proof/sim-end-rows:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-end-args"))
		(import-unit F frontend/sx/baseline/proof/sim-go-give:F)
		(import-unit F frontend/sx/baseline/proof/sim-end-rows:F)
		(define V 'xSetS)
		(define any `(La1i ,V))

		# -- Slots dropped after others

		(define (further x n s r) (string-append "(" x " = pr " n " (pr " s " " r ") /\\ skd_drop K " r " Q -> pNat " n " /\\ skd_drop (pAdd K " n ") " s " Q)"))
		(def F local sksFurther ((K Q X class) (dummy n s r set)) wff (string-append "A. n A. s A. r " (further "X" "n" "s" "r")))
		(theorem F sksFurtherC ((K Q X Y class)) #"X = Y -> (sksFurther K Q X <-> sksFurther K Q Y)" (proof (by congr)))
		(theorem F sksFurtherI ((K Q X class) (bound n s r set)) (string-append "A. n A. s A. r " (further "X" "n" "s" "r") " -> sksFurther K Q X") 'Lid)
		(theorem F sksFurtherAtC ((K Q X N S R M T W class)) (string-append "(N = M /\\ S = T) /\\ R = W -> (" (further "X" "N" "S" "R") " <-> " (further "X" "M" "T" "W") ")") (proof (by congr)))
		(theorem F sksFurtherE ((K Q X N S R class) (bound n2 s2 r2 set) (hn #"xSet N") (hs #"xSet S") (hr #"xSet R")) (string-append "sksFurther K Q X -> " (further "X" "N" "S" "R"))
			(spec '(n2 s2 r2) 'sksFurtherAtC '((La1i hn) (La1i hs) (La1i hr)) 'Lid))
		(theorem F sksFurtherStep ((K Q class) (bound x z n1 e1 z1 r1 set) (i y set) (hk #"xSet K") (hq #"xSet Q"))
			#"A. z (z es. i -> z ec. {x | sksFurther K Q x}) /\ iterEdge i y skd_dropRule -> sksFurther K Q y"
			(let ((drop '(Lsyl anr anr)) (is (λ (t eq) (at-of (meet '(n s . r) t (tr2 '(Lsyl anl anr) eq))))))
				(open '(Lsyl (bi1i (!! sksDropAt n1 e1 z1 r1)) anr)
					(list '(z1) `(Lsyl (!! sksFurtherI n s r) ,(ialds '(n s r) `(exp
						,(let ((is (is '(0 z1 . z1) '(Lsyl anr anl))))
							`(iand (mpbird (Lsyl bNatCong ,(is 'n)) (La1i pZeroNat))
								(mpbird (Lsyl congr_skd_drop (iand (mEqTrd (sylc pAddEq ,refl ,(is 'n)) (Lsyl pAdd0 (Lsyl (sksDropNat hk ,V hq) ,drop))) (iand ,(to (is 's) (is 'r)) ,refl))) ,drop)))))))
					(list '(n1 e1 z1 r1) `(Lsyl (!! sksFurtherI n s r) ,(ialds '(n s r) `(exp
						,(let ((is (is `(,(the 'm 'smMsSet) (e1 . z1) . r1) '(Lsyl (Lsyl anr anr) anl))))
							(note `(Lmpd (iand ,refl (mpbid (Lsyl congr_skd_drop (iand ,refl (iand ,(is 'r) ,refl))) ,drop))
									(Lsyl (!! sksFurtherE n2 s2 r2 ,V ,V ,V) (Lsyl ,(hyp-in 'sksFurtherC) (Lsyl (iand (Lsyl anl anl) (Lsyl anl anr)) anl))))
								(let ((up1 (λ (p) `(Lsyl ,p anl))))
									`(iand (mpbird (Lsyl bNatCong ,(up1 (is 'n))) (Lsyl pSuccNat (Lsyl anl anr)))
										(!! opsUse k0 (Lsyl ws_natSet (sylc pAddNat (Lsyl (sksDropNat hk ,V hq) ,(up1 drop)) (Lsyl anl anr)))
											(mpbird (Lsyl congr_skd_drop (iand
													(mEqTrd (sylc pAddEq ,refl ,(down (is 'n) 2)) (mEqTrd (Lsyl (sksAddS hk) ,(pth 'anl 'anr 'anl)) (Lsyl Tsuceq (opsSym anr))))
													(iand ,(down (is 's) 2) ,refl)))
												(Lsyl (sksDropSI ,V ,V ,V hq) (mpbird (Lsyl congr_skd_drop (iand anr (iand ,refl ,refl))) ,(pth 'anl 'anr 'anr))))))))))))))))
		(theorem F sksDropSum ((K J Q class) (s r set) (hj #"xSet J") (hk #"xSet K") (hq #"xSet Q")) #"skd_drop J s r /\ skd_drop K r Q -> skd_drop (pAdd K J) s Q"
			`(Lsyl anr (Lmpd (iand ,refl anr) (Lsyl (!! sksFurtherE n2 s2 r2 hj ,V ,V) (Lsyl ,(ind-by 'sksFurtherC '(!! sksFurtherStep x z n1 e1 z1 r1 hk hq)) anl)))))

		# -- The spine at its end

		(define done
			"(((pNat j /\\ natv (sk_size v) = pAdd (natv (sk_size O)) j) /\\ (skd_push j q y z /\\ sks_head A H j h)) /\\ sksTo P s (sxm_rt q (pr h d)))")
		(theorem F sksArgsDone ((P A O H class) (e v g z y d c s set) (bound j h q set))
			(string-append "(s = sxm_ev (srd_exp e) g c /\\ e = sx_eNil) /\\ sks_args A v O H g z (natv (sk_count_args e)) y d c -> E. j E. h E. q " done)
			(map-ex '(j h) '(Lsyl (!! sksArgsHas j h) anr)
				(map-ex '(q)
					`(Lsyl (!! sksCollected q ,V ,V (xSetP ,V ,V)) (iand ,(pth 'anr 'anr 'anl)
						(Lsyl (sksEvNil ,V ,V) ,(run-from `(mEqTrd ,(pth 'anl 'anl 'anl)
							(Lsyl congr_sxm_ev (iand (mEqTrd (Lsyl congr_srd_exp ,(pth 'anl 'anl 'anr)) (La1i srd_expNil)) (iand ,refl ,refl))))))))
					(let ((place (λ steps (apply pth (append '(anl anr) steps)))) (nat (pth 'anr 'anl 'anl)))
						`(iand (iand (iand ,nat ,(place 'anl 'anr)) (iand ,(pth 'anr 'anl 'anr)
								(mpbid (Lsyl congr_sks_head (iand ,refl (iand ,refl (iand
										(mEqTrd (sylc pAddEq ,refl (mEqTrd (Lsyl natvEq (Lsyl sk_count_argsEq ,(down (pth 'anl 'anl 'anr) 1))) (La1i sksArgsNil))) (Lsyl pAdd0 ,nat))
										,refl)))) ,(place 'anr 'anr))))
							(Lsyl anr anr))))))

		(define ends "skd_does I T (yod_prog Q) R B ")
		(define given "((skd_rules I T (yod_prog Q) R B /\\ sks_funs X Q A) /\\ sksOn X Q A I T R B s)")
		(define args "(sx_dArgs e v o h k)")
		# in the context of the state and of the arguments collected; E-IS is that none are left
		(define (in-spine e-is body)
			(uses '(g1 y1 d1 c1) `(Lsyl (!! sks_spineE g1 y1 d1 c1) (Lsyl sks_spine_only (Lsyl anr anl)))
				(uses '(j2 h2 q2) `(Lsyl (!! sksArgsDone j2 h2 q2) (iand (iand (Lsyl anl anr) ,(down e-is 1)) ,(pth 'anr 'anr 'anl))) body)))
		(theorem F sksEndCon ((X Q A I T R B N class) (e v o h k w z s l0 set))
			(string-append "(" given " /\\ sks_sim Q A " args " z s) /\\ (((e = sx_eNil /\\ h = sx_hCon w) /\\ (sx_isNat w /\\ sx_isNat l0)) /\\ skq_placed Q A N " args " l0) -> "
				ends "(sk_to (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z))))) (sx_Cons w sx_Nil) (sx_Cons l0 sx_Nil)) z")
			(in-spine (pth 'anr 'anl 'anl 'anl)
				(uses '(t2) `(Lsyl (!! sksHeadCon t2 t3 w3 f3 a3) (mpbid (Lsyl congr_sks_head (iand ,refl (iand ,(down (pth 'anr 'anl 'anl 'anr) 2) (iand ,refl ,refl)))) ,(pth 'anr 'anl 'anr 'anr)))
					(let* ((given (λ steps (down (apply pth (cons 'anr steps)) 3))) (nats (given 'anl 'anr)) (word (pth 'anr 'anl)) (done (λ steps (down (apply pth (cons 'anr steps)) 1)))
							(value `(xSetP ,V ,V)))
						`(Lmpd (iand
								(iand (iand ,nats ,(fst word)) (iand (iand ,(fst (snd word)) (iand ,(done 'anl 'anl 'anl) ,(snd (snd word)))) ,(done 'anl 'anr 'anl)))
								(Lsyl (sksOnLater ,(closed 'sx_dGive_set (closed 'sx_vAnon_set V) V) (xSetP ,(val-set value) ,V)) (iand ,(down (pth 'anl 'anl 'anr) 3)
									(iand (iand ,(given 'anr) (Lsyl sksArgsCon ,(given 'anl 'anl)))
										(Lsyl (sksGoesI ,(pS (num 1) value V)) (iand
											(Lsyl sksOfGive (Lsyl ,(state-of 'sks_give V V value V V) (iand ,refl ,(down (pth 'anr 'anr 'anr) 2))))
											(Lsyl (sksRtCon ,V ,V ,V) (mpbid (Lsyl congr_sksTo (iand ,refl (iand ,refl (Lsyl congr_sxm_rt (iand ,refl (sylc xPairEq (Lsyl anr anr) ,refl)))))) ,(done 'anr)))))))))
							(Lsyl (sksConRule ,V ,V ,V ,V ,V ,V ,V) ,(down (pth 'anl 'anl 'anl 'anl) 3)))))))

		# -- Into a function: its block goes on with its parameters over the block to return to

		(define (fun-at n a)
			(string-append "(sx_isNat " n " /\\ sk_nth A " n " = sx_Some " a " -> E. q E. e E. v E. l (((sx_isSPat q /\\ sx_isSExp e) /\\ (pr (natv " n ") (srd_fun (sx_fun q e)) e. srd_prog X /\\ " a
				" = sk_count q)) /\\ (sk_params q (sx_vAnon sx_vNone) = sx_Some v /\\ skq_placed Q A (pAdd (natv sk_first) (natv " n ")) (sx_dEval e v (sx_kRet (sx_B1 sx_Z))) l)))"))
		(theorem F sksFunsC ((X Q A N K M L class) (bound q e v l set)) (string-append "N = M /\\ K = L -> (" (fun-at "N" "K") " <-> " (fun-at "M" "L") ")") (proof (by congr)))
		(theorem F sksFunsE ((X Q A class) (f a set) (bound n2 a2 q e v l set)) (string-append "sks_funs X Q A -> " (fun-at "f" "a"))
			(spec '(n2 a2) '(!! sksFunsC q e v l) (list any any) 'Lid))
		(define called "sksTo (srd_prog X) s (sxm_rt q (pr (sxm_kCall (natv f)) d))")
		(define (frame-of d) (above d "u" "w" (string-append "sks_kont Q A k2 x2 w " d)))
		(theorem F sksEnter ((X Q A I T R B class) (f a q d u w r s set) (bound x2 k2 l2 set))
			(string-append "((sks_funs X Q A /\\ sksOn X Q A I T R B s) /\\ (sx_isNat f /\\ sk_nth A f = sx_Some a)) /\\ ((" called
				" /\\ skd_push (natv a) q (pr (skd_ret u) w) r) /\\ " (frame-of "d") ") -> skd_goes I T (yod_prog Q) R B (natv (nat_add f sk_first)) r")
			(uses '(q3 e3 v3 l3) `(Lmpd (Lsyl anr anl) (Lsyl (!! sksFunsE n2 a2 q3 e3 v3 l3) ,(pth 'anl 'anl 'anl)))
				(let* ((fun (λ (n) (down '(Lsyl anl anr) n))) (given (λ steps (down (apply pth (cons 'anr steps)) 1))) (f-ty (λ (n) (down (pth 'anl 'anr 'anl) n))) (first '(La1i sk_firstTy)))
					(uses '(k3) `(Lsyl (!! sksCallee k3 x2 k2 l2 ,V ,V ,V ,V) (iand (iand (iand ,(pth (fun 0) 'anl 'anl) (Lsyl anl (Lsyl anr anr)))
								(mpbid (Lsyl congr_skd_push (iand (Lsyl natvEq ,(pth (fun 0) 'anr 'anr)) (iand ,refl (iand ,refl ,refl)))) ,(given 'anl 'anr)))
							,(given 'anr)))
						`(Lsyl (sksOnGoes sxd_natvSet ,(closed 'sx_dEval_set V V (closed 'sx_kRet_set (closed 'sx_B1_set 'sx_Z_set))) ,V ,V) (iand ,(down (pth 'anl 'anl 'anr) 2) (iand
							(mpbird (Lsyl congr_skq_placed (iand ,refl (iand ,refl (iand
									(mEqTrd (sylc sxa_addV ,(f-ty 2) ,first) (Lsyl sksSumTurn (iand (Lsyl natvNat ,first) (Lsyl natvNat ,(f-ty 2))))) (iand ,refl ,refl)))))
								,(down (pth 'anr 'anr 'anr) 1))
							(Lsyl (sksGoesI ,(pS (num 0) 'srd_expSet V V)) (iand
								(Lsyl sksOfEval (Lsyl ,(state-of 'sks_eval V V (closed 'sx_kRet_set (closed 'sx_B1_set 'sx_Z_set)) V V) (iand ,(pth 'anr 'anl 'anr) (Lsyl anr anr))))
								(Lsyl (sksRtCall ,V ,V sxd_natvSet srd_patSet srd_expSet ,V) (iand ,(down (pth 'anr 'anl 'anl) 2)
									(iand (sylc xElL (sylc xPairEq ,refl (La1i srd_funFun)) ,(pth (fun 1) 'anr 'anl)) ,(pth 'anr 'anl 'anl)))))))))))))

		# -- The slots of the caller

		(theorem F sksSubLe2 ((S M D J class)) #"(((pNat S /\ pNat M) /\ pNat D) /\ pNat J) /\ S = pAdd (pAdd M D) J -> ~ paLT S M" (proof (by lia :cert ((0 -1)))))
		(theorem F sksSubSum2 ((S M D J R class)) #"((((pNat S /\ pNat M) /\ pNat D) /\ pNat J) /\ pNat R) /\ (S = pAdd (pAdd M D) J /\ pAdd M R = S) -> R = pAdd D J" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F sksSubIs2 ((S M D J class)) #"(((sx_isNat S /\ sx_isNat M) /\ pNat D) /\ pNat J) /\ natv S = pAdd (pAdd (natv M) D) J -> natv (nat_sub S M) = pAdd D J"
			(let* ((s (pth 'anl 'anl 'anl 'anl)) (m (pth 'anl 'anl 'anl 'anr)) (nats `(iand (iand (iand (Lsyl natvNat ,s) (Lsyl natvNat ,m)) ,(pth 'anl 'anl 'anr)) (Lsyl anr anl))))
				`(Lsyl sksSubSum2 (iand (iand ,nats (Lsyl natvNat (sylc nat_subTy ,s ,m)))
					(iand anr (Lmpd (Lsyl sksSubLe2 (iand ,nats anr)) (sylc sxa_subV ,s ,m)))))))
		(theorem F sksNoneLeft ((D J class)) #"(pNat D /\ pNat J) /\ J = pAdd D J -> D = mz" (proof (by lia :cert ((0 -1)))))
		(theorem F sksSumLe ((D J class)) #"pNat D /\ pNat J -> ~ paLT (pAdd D J) J" (proof (by lia)))

		(define below "(nat_sub (sk_size v) n)")
		(define g-set (closed 'nat_addSet V '(ax_mp sk_firstTy sx_indSet)))
		(define ret-set `(xSetP (xSetP ,(num 0) ,V) ,V))
		(define call "(((e = sx_eNil /\\ h = sx_hCall f a) /\\ k = sx_kRet n) /\\ ((sx_isNat f /\\ sx_isNat a) /\\ (sx_isNat n /\\ sx_isSEnv v)))")
		(define (at-call call u) (string-append "(" given " /\\ sks_sim Q A " args " z s) /\\ " call " -> " ends u " z"))
		# in the context of the state, of the arguments collected, of what they are for, of the frame and of the slots over it, all
		# that are to be dropped. OK of the call is what TYPES has
		(define (st n) (down 'anr (- n 1)))
		(define (collected n . steps) (down (apply pth (cons 'anr steps)) (- n 2)))
		(define (head n . steps) (down (apply pth (cons 'anr steps)) (- n 3)))
		(define (frame n . steps) (down (apply pth (cons 'anr steps)) (- n 4)))
		(define (in-call given types body)
			(in-spine (pth given 'anl 'anl)
				(note `(Lsyl (!! sksHeadCall t3 w3 f3 a3) (mpbid (Lsyl congr_sks_head (iand ,refl (iand ,(down (snd (fst given)) 2) (iand ,refl ,refl)))) ,(pth 'anr 'anl 'anr 'anr)))
					(uses '(d4 u4 w4) `(Lsyl (!! sksRet d4 u4 w4 x2 k2 l2) ,(kont-as (down (snd given) 3) (pth (st 3) 'anr 'anr)))
						(note `(Lsyl sksSubIs2 (iand
								(iand (iand (iand (Lsyl sk_sizeTy ,(down (pth types 'anr 'anr) 4)) ,(down (pth types 'anr 'anl) 4)) (Lsyl (sksDropNat ,V ,V ,ret-set) ,(frame 4 'anl 'anr))) ,(collected 4 'anl 'anl 'anl))
								(mEqTrd ,(collected 4 'anl 'anl 'anr) (sylc pAddEq ,(frame 4 'anl 'anl) ,refl))))
							body)))))
		(define (d-nat n) `(Lsyl (sksDropNat ,V ,V ,ret-set) ,(frame n 'anl 'anr)))
		# the function is entered from the push P at N
		(define (entered n types p)
			`(Lsyl (!! sksEnter x2 k2 l2) (iand
				(iand (iand ,(down (pth 'anl 'anl 'anl 'anr) n) ,(down (pth 'anl 'anl 'anr) n)) (iand ,(down (pth types 'anl 'anl) n) ,(head n 'anl 'anr)))
				(iand (iand (mpbid (Lsyl congr_sksTo (iand ,refl (iand ,refl (Lsyl congr_sxm_rt (iand ,refl (sylc xPairEq ,(head n 'anr) ,refl)))))) ,(collected n 'anr)) ,p)
					,(frame n 'anr)))))
		(define (g-ty types n) `(sylc nat_addTy ,(down (pth types 'anl 'anl) n) (La1i sk_firstTy)))
		(theorem F sksEndCall ((X Q A I T R B class) (e v o h k f a n z s set))
			(at-call (string-append "(" call " /\\ nat_eq a " below " = sx_True)")"(sx_oJump (nat_add f sk_first) (sx_Cons (sx_B1 sx_Z) (sx_Cons (sx_B0 (sx_B1 sx_Z)) sx_Nil)))")
			(let* ((types (pth 'anr 'anl 'anr)) (a-is (λ (n) (head n 'anl 'anl))))
				(in-call (pth 'anr 'anl 'anl) types
					(note `(Lsyl sksNoneLeft (iand (iand ,(d-nat 5) ,(collected 5 'anl 'anl 'anl))
							(mEqTrd (opsSym ,(a-is 5)) (mEqTrd (Lsyl natvEq (mpbid (sylc sxa_eqV ,(down (pth types 'anl 'anr) 5)
								(sylc nat_subTy (Lsyl sk_sizeTy ,(down (pth types 'anr 'anr) 5)) ,(down (pth types 'anr 'anl) 5))) ,(down '(Lsyl anr anr) 5))) anr))))
						`(Lmpd (iand ,(g-ty types 6) ,(entered 6 types
								`(mpbid (Lsyl congr_skd_push (iand (opsSym ,(a-is 6)) (iand ,refl (iand
										(Lsyl (sksDrop0 ,V ,ret-set) (mpbid (Lsyl congr_skd_drop (iand anr (iand ,refl ,refl))) ,(frame 6 'anl 'anr))) ,refl))))
									,(collected 6 'anl 'anr 'anl))))
							(Lsyl (sksCallRule ,g-set ,V) ,(down (pth 'anl 'anl 'anl 'anl) 6)))))))
		(theorem F sksEndTail ((X Q A I T R B class) (e v o h k f a n z s set))
			(at-call call (string-append "(sk_to (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (sx_Cons a (sx_Cons " below " sx_Nil)) (sx_Cons (nat_add f sk_first) sx_Nil))"))
			(let* ((types '(Lsyl anr anr)) (a-is (λ (n) (head n 'anl 'anl))) (j-nat (λ (n) (collected n 'anl 'anl 'anl)))
					(push (λ (n p) `(mpbird (Lsyl congr_skd_push (iand ,(a-is n) (iand ,refl (iand ,refl ,refl)))) ,p))))
				(in-call '(Lsyl anl anr) types
					(uses '(r6) `(Lsyl (!! sksPushAny l5 s5 w5 r5 r6 ,V ,V ,V ,ret-set) (iand ,(j-nat 5) ,(collected 5 'anl 'anr 'anl)))
						`(Lmpd (iand
								(iand (iand (iand (iand ,(down (pth types 'anl 'anr) 6) (sylc nat_subTy (Lsyl sk_sizeTy ,(down (pth types 'anr 'anr) 6)) ,(down (pth types 'anr 'anl) 6))) ,(g-ty types 6))
										(mpbird (noteqd (Lsyl congr_paLT (iand ,(down 'anr 1) ,(a-is 6)))) (Lsyl sksSumLe (iand ,(d-nat 6) ,(j-nat 6)))))
									(iand (iand ,(push 6 (collected 6 'anl 'anr 'anl))
											(mpbird (Lsyl congr_skd_drop (iand ,(down 'anr 1) (iand ,refl ,refl)))
												(Lsyl (sksDropSum ,V ,V ,ret-set) (iand (Lsyl (sksUnpushed ,V ,V ,V) (iand ,(j-nat 6) ,(collected 6 'anl 'anr 'anl))) ,(frame 6 'anl 'anr)))))
										,(push 6 'anr)))
								,(entered 6 types (push 6 'anr)))
							(Lsyl (sksTailRule ,V ,(closed 'nat_subSet (closed 'sk_sizeSet V) V) ,g-set ,V ,V ,ret-set ,V ,V) ,(down (pth 'anl 'anl 'anl 'anl) 6)))))))

		# -- All of it

		(theorem F sksEndArgs ((X Q A I T R B N U J class) (e v o h k l0 z s set))
			(string-append "(" given " /\\ sks_sim Q A " args " z s) /\\ (skq_placed Q A N " args " l0 /\\ sk_step " args " l0 A = sx_mEnd U J) -> " ends "U z")
			(let*
				((step (λ (n) (down '(Lsyl anr anr) n))) (is '(Lsyl anr anr)) (e-is (λ (n) (down 'anr (- n 2)))) (known '(Lsyl anl anr)) (types (λ (n) (down 'anr (- n 1))))
					(bad (λ (kind eq) (never 'mBad `(Lsyl sksArgsBad ,(facts (other-head kind 'eArg eq) (other-head kind 'eNil eq))) (step 2)))))
				(note '(Lsyl (iand (Lsyl sksdArgsTy anl) (Lsyl anl anr)) (Lsyl anl (Lsyl skq_type (Lsyl anl anr))))
					(open `(Lsyl (!! sksSExp a1 b1 c1 m1 m2 m3) ,(pth 'anr 'anl 'anl 'anl 'anl 'anl))
						(list '() (open `(Lsyl (!! sksSHead a3 b3 m1 m2) ,(pth (types 2) 'anl 'anl 'anr))
							(list '(a3) (end `(Lsyl sksArgsCon ,(facts (e-is 3) is)) (step 3)
								`(Lsyl sksEndCon (iand ,(down 'anl 3) (iand (iand (iand ,(e-is 3) ,is) (iand ,known ,(snd (types 3)))) ,(down known 3))))))
							(list '(a3 b3) (by-kont (pth (types 3) 'anl 'anr)
								(let* ((what (λ (n) (facts (e-is n) (down is (- n 3)) (down is (- n 4)))))
										(all (λ (n) (facts (what n) `(iand ,(down known (- n 3)) (iand ,(down known (- n 4)) ,(pth (types n) 'anl 'anl 'anl 'anl 'anr)))))))
									(split '(La1i em)
										(end `(Lsyl sksArgsCall (iand ,(what 5) anr)) (step 5) `(Lsyl sksEndCall (iand ,(down 'anl 5) (iand ,(all 5) anr))))
										(end `(Lsyl sksArgsTail (iand ,(what 5) anr)) (step 5) `(Lsyl sksEndTail (iand ,(down 'anl 5) ,(all 5))))))
								(λ (kind) (never 'mBad `(Lsyl sksArgsNoRet ,(facts (e-is 4) (down is 1) (other-head kind 'kRet is))) (step 4)))))))
						(list '(a1) (bad 'eVar is))
						(list '(a1 b1 c1) (bad 'eLet is))
						(list '(a1 b1) (bad 'eCon is))
						(list '(a1 b1) (bad 'eCall is))
						(list '(a1 b1 c1) (bad 'eMatch is))
						(list '(a1 b1) (never 'mGo `(Lsyl sksArgsNext ,is) (step 2)))))))))
