# `sks_end` at an expression: a variable has its value on the stack, and a form that is not last gets a frame. NUMBER is the case
# of a number
(define-library (frontend sx baseline proof sim-end-eval)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) closed val-set)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-go-pats) down)
		(only (frontend sx baseline proof sim-go-eval) head-of other-head by-kont run-from kont-as)
		(only (frontend sx baseline proof sim-end-rows) end never)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-find) F) frontend/sx/baseline/proof/sim-find:)
		(prefix (only (frontend sx baseline proof sim-end-give) F) frontend/sx/baseline/proof/sim-end-give:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-end-eval"))
		(import-unit F frontend/sx/baseline/proof/sim-find:F)
		(import-unit F frontend/sx/baseline/proof/sim-end-give:F)
		(define V 'xSetS)
		(define any `(La1i ,V))
		(define give-set (closed 'sx_dGive_set (closed 'sx_vAnon_set V) V))
		(define ends "skd_does I T (yod_prog Q) R B ")
		(define given "((skd_rules I T (yod_prog Q) R B /\\ sksOn X Q A I T R B s) /\\ sks_sim Q A (sx_dEval e v k) z s)")
		(define placed "skq_placed Q A N (sx_dEval e v k) l")

		# -- A variable

		(theorem F sksEndVar ((X Q A I T R B N class) (e v k x r l z s set))
			(string-append "(" given " /\\ (((sx_isNat x /\\ e = sx_eVar x) /\\ (sx_isNat r /\\ sk_find v x (sx_B1 sx_Z) = sx_Some r)) /\\ (sx_isSEnv v /\\ sx_isNat l))) /\\ " placed " -> "
				ends "(sk_to (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))) (sx_Cons r sx_Nil) (sx_Cons l sx_Nil)) z")
			(let ((known (λ (n . steps) (down (apply pth (append '(anl anr) steps)) n))) (state (λ steps (down (apply pth (cons 'anr steps)) 1))) (slot (λ steps (apply pth (cons 'anr steps)))))
				(uses '(g0 c0) `(Lsyl (!! sks_evalE g0 c0) (Lsyl sks_eval_only ,(pth 'anl 'anl 'anr)))
					(uses '(d4 u4 y4) `(Lsyl (!! sksSlotOf d4 u4 y4) (iand (iand (iand ,(known 1 'anl 'anl 'anl) ,(known 1 'anr 'anl)) ,(known 1 'anl 'anr 'anr)) ,(pth 'anr 'anr 'anl)))
						`(Lmpd (iand
								(iand (iand ,(known 2 'anl 'anr 'anl) ,(known 2 'anr 'anr)) ,(slot 'anl))
								(Lsyl (sksOnLater ,give-set (xSetP ,(val-set V) ,V)) (iand ,(down (pth 'anl 'anl 'anl 'anr) 2) (iand
									(iand ,(down 'anr 2) (Lsyl sksEvalVar (iand ,(known 2 'anl 'anl 'anr) ,(known 2 'anl 'anr 'anr))))
									(Lsyl (sksGoesI ,(pS (num 1) V V)) (iand
										(Lsyl sksOfGive (Lsyl ,(state-of 'sks_give V V V V V) (iand ,refl ,(state 'anr 'anr))))
										(Lsyl (sksEvVar sxd_natvSet ,V ,V ,V) (iand
											,(run-from `(mEqTrd ,(state 'anl) (Lsyl congr_sxm_ev (iand (mEqTrd (Lsyl congr_srd_exp ,(known 2 'anl 'anl 'anr)) (Lsyl srd_expVar ,(known 2 'anl 'anl 'anl)))
												(iand ,refl ,refl)))))
											,(slot 'anr)))))))))
							(Lsyl (sksVarRule ,V ,V ,V ,(val-set V) ,V ,V) ,(down (pth 'anl 'anl 'anl 'anl) 2)))))))

		# -- A frame

		(define (above-at x k l) (string-append "(skq_placed Q A U (sx_dGive (sx_vAnon " x ") " k ") " l " /\\ sks_kont Q A " k " " x " w c)"))
		(theorem F sksUpC ((Q A U X Y K J L M class) (w c set)) (string-append "(X = Y /\\ K = J) /\\ L = M -> (" (above-at "X" "K" "L") " <-> " (above-at "Y" "J" "M") ")") (proof (by congr)))
		(theorem F sksFrameI ((Q A U class) (v k l z c set) (bound d u w x2 k2 l2 set) (hu #"xSet U"))
			#"(sx_isSEnv v /\ sks_kont Q A k v z c) /\ skq_placed Q A U (sx_dGive (sx_vAnon v) k) l -> sks_kont Q A (sx_kRet (nat_inc (sk_size v))) (sx_vAnon v) (pr (skd_ret U) z) c"
			(let ((size '(Lsyl sk_sizeTy (Lsyl anl anl))) (ret `(xSetP (xSetP ,(num 0) hu) ,V)))
				`(Lsyl (!! sksRetI d u w x2 k2 l2 ,(closed 'nat_incSet (closed 'sk_sizeSet V)) ,(closed 'sx_vAnon_set V) ,ret ,V)
					,(exists '(d u w) '(!! sksFrameWC x2 k2 l2) `((La1i ,(num 0)) (La1i hu) ,any)
						`(iand (iand
								,(to '(Lsyl sksSizeA (Lsyl anl anl)) `(mEqTrd (Lsyl pAdd0 (Lsyl natvNat (Lsyl nat_incTy ,size))) (Lsyl sxa_incV ,size)))
								(La1i (sksDrop0I ,ret)))
							(orrd ,(exists '(x2 k2 l2) 'sksUpC (list any any any) '(iand anr (Lsyl anr anl)))))))))
		(define frame
			"(sx_oLet (sx_B1 (sx_B1 sx_Z)) (sx_oAddr (nat_inc l)) (sx_oLet (sx_B1 (sx_B1 sx_Z)) (sx_oToAny (sx_B1 (sx_B1 sx_Z))) (sx_oLet (sx_B0 (sx_B0 (sx_B1 sx_Z))) (sx_oAddr l) (sx_oJump (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))) (sx_Cons (sx_B1 sx_Z) (sx_Cons (sx_B0 (sx_B1 sx_Z)) (sx_Cons (sx_B1 (sx_B1 sx_Z)) (sx_Cons (sx_B0 (sx_B0 (sx_B1 sx_Z))) sx_Nil))))))))")
		(define (framed e) (string-append "sx_mEnd " frame " (sx_Cons (sx_dEval " e " (sx_vAnon v) (sx_kRet (nat_inc (sk_size v)))) (sx_Cons (sx_dGive (sx_vAnon v) k) sx_Nil))"))
		(theorem F sksFramedC ((E class) (e v k l set)) (string-append "e = E -> " (framed "E") " = " (framed "e")) (proof (by congr)))
		(theorem F sksEndFrame ((X Q A I T R B N class) (e v k l z s set))
			(string-append "(" given " /\\ (sx_isSEnv v /\\ sx_isNat l)) /\\ (" placed " /\\ sk_step (sx_dEval e v k) l A = " (framed "e") ") -> " ends frame " z")
			(let ((state (λ steps (down (apply pth (cons 'anr steps)) 1))) (up-set '(ax_mp sxd_natvSet sksMsSet)) (kret-set (closed 'sx_kRet_set (closed 'nat_incSet (closed 'sk_sizeSet V)))))
				(uses '(g0 c0) `(Lsyl (!! sks_evalE g0 c0) (Lsyl sks_eval_only ,(pth 'anl 'anl 'anr)))
					(uses '(l5) `(Lsyl (!! sksLater1 l5) ,(down 'anr 1))
						`(Lmpd (iand
								(iand ,(down (pth 'anl 'anr 'anr) 2) (Lsyl (!! skq_there b1) anr))
								(Lsyl (sksOnLater ,(closed 'sx_dEval_set V (closed 'sx_vAnon_set V) kret-set) (xSetP (xSetP ,(num 0) ,up-set) ,V)) (iand ,(down (pth 'anl 'anl 'anl 'anr) 2) (iand ,(down 'anr 2)
									(Lsyl sksGoesHere (mpbird (Lsyl congr_sks_sim (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(state 'anl))))))
										(Lsyl sksOfEval (Lsyl ,(state-of 'sks_eval V (closed 'sx_vAnon_set V) kret-set V V) (iand
											(Lsyl (sksEnvAnonI (xSetP ,(num 0) ,up-set)) ,(state 'anr 'anl))
											(Lsyl (!! sksFrameI d6 u6 w6 x6 k6 l6 ,up-set) (iand (iand ,(down (pth 'anl 'anr 'anl) 2) ,(state 'anr 'anr)) anr)))))))))))
							(Lsyl (!! sksFrameRule b1 ,V ,V) ,(down (pth 'anl 'anl 'anl 'anl) 2)))))))

		# -- All of it

		(define at-end (string-append "((" given " /\\ C) /\\ (" placed " /\\ sk_step (sx_dEval e v k) l A = sx_mEnd U J))"))
		(theorem F sksEndEval ((X Q A I T R B N U J class) (C wff) (e v k l z s set) (bound w set)
				(number #"((((skd_rules I T (yod_prog Q) R B /\ sksOn X Q A I T R B s) /\ sks_sim Q A (sx_dEval e v k) z s) /\ C) /\ (skq_placed Q A N (sx_dEval e v k) l /\ sk_step (sx_dEval e v k) l A = sx_mEnd U J)) /\ (sx_head e = sym_eCon /\ sk_word e = sx_Some w) -> skd_does I T (yod_prog Q) R B U z"))
			(string-append at-end " -> " ends "U z")
			(let*
				((step (λ (n) (down '(Lsyl anr anr) n))) (place (λ (n) (down '(Lsyl anl anr) n))) (types (λ (n) (down 'anr (- n 1)))) (v-ty (λ (n) (pth (types n) 'anl 'anl 'anr)))
					(is '(Lsyl anr anr)) (e-is (λ (n) (down is (- n 2)))) (parts (λ (n) (down '(Lsyl anl anr) (- n 2))))
					(no (λ (kind n lemma given) (never kind `(Lsyl ,lemma ,given) (step n))))
					(known (λ (n) `(iand ,(v-ty n) ,(pth (types n) 'anr 'anl))))
					(frame (λ (lemma) (λ (kind) (let ((val `(mEqTrd (Lsyl ,lemma ,(facts (e-is 3) (other-head kind 'kRet is))) (Lsyl sksFramedC ,(e-is 3)))))
						(end val (step 3) `(Lsyl sksEndFrame (iand (iand ,(down '(Lsyl anl anl) 3) ,(known 3)) (iand ,(place 3) ,val)))))))))
				(note '(Lsyl (iand (Lsyl sksdEvalTy anl) anr) (Lsyl anl (Lsyl skq_type (Lsyl anl anr))))
					(open `(Lsyl (!! sksSExp a1 b1 c1 m1 m2 m3) ,(pth (types 1) 'anl 'anl 'anl))
						(list '() (no 'mBad 2 'sksEvalNil 'anr))
						(list '(a1) (open `(Lsyl (!! skqOptions a3 m1) (sxn_syl3 sk_findTy ,(v-ty 2) (Lsyl anl anr) (La1i (ax_mp sx_isNat_Z sx_isNat_B1))))
							(list '() (no 'mBad 3 'sksEvalNoVar (facts (e-is 3) 'anr)))
							(list '(a3) (end `(Lsyl sksEvalVar ,(facts (e-is 3) is)) (step 3)
								`(Lsyl sksEndVar (iand (iand ,(down '(Lsyl anl anl) 3) (iand (iand ,(down 'anr 1) (iand (Lsyl sx_isNat_elE (Lsyl anl anr)) ,is)) ,(known 3))) ,(place 3)))))))
						(list '(a1 b1 c1) (by-kont (pth (types 2) 'anl 'anr) (no 'mGo 3 'sksEvalLet (facts (e-is 3) is)) (frame 'sksEvalLetFrame)))
						(list '(a1 b1) (open `(Lsyl (!! skqOptions w m1) (Lsyl sk_wordTy ,(pth (types 2) 'anl 'anl 'anl)))
							(list '() (let ((word (λ (n) (tr2 `(Lsyl sk_wordEq ,(e-is n)) (down 'anr (- n 3))))))
								(open `(Lsyl (!! skqOptions a4 m1) (sylc sk_tagTy (Lsyl anl ,(parts 3)) (Lsyl sk_count_argsTy (Lsyl anr ,(parts 3)))))
									(list '() (no 'mBad 4 'sksEvalNoCon (facts (e-is 4) (word 4) 'anr)))
									(list '(a4) (no 'mGo 4 'sksEvalCon (facts (e-is 4) (word 4) is))))))
							(list '(w) `(Lsyl number (iand ,(up 3) (iand ,(head-of (e-is 3)) ,is))))))
						(list '(a1 b1) (by-kont (pth (types 2) 'anl 'anr)
							(open `(Lsyl (!! skqOptions a3 m1) (sylc sk_nthTy ,(pth (types 3) 'anr 'anr) (Lsyl anl ,(parts 3))))
								(list '() (no 'mBad 4 'sksEvalNoCall (facts (e-is 4) (down is 1) 'anr)))
								(list '(a3) (split '(La1i em)
									(no 'mGo 5 'sksEvalCall (facts (e-is 5) (down is 2) (down is 1) 'anr))
									(no 'mBad 5 'sksEvalArity (facts (e-is 5) (down is 2) (down is 1) 'anr)))))
							(frame 'sksEvalCallFrame)))
						(list '(a1 b1 c1) (by-kont (pth (types 2) 'anl 'anr) (no 'mGo 3 'sksEvalMatch (facts (e-is 3) is)) (frame 'sksEvalMatchFrame)))
						(list '(a1 b1) (no 'mBad 2 'sksEvalArg is))))))))
