# `sks_end` within a row: a field is pushed, a constructor is tested
(define-library (frontend sx baseline proof sim-end-pats)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof sim-rel) closed val-set)
		(only (frontend sx baseline proof sim-go-pats) down)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-spine) F) frontend/sx/baseline/proof/sim-spine:)
		(prefix (only (frontend sx baseline proof sim-rows) F) frontend/sx/baseline/proof/sim-rows:)
		(prefix (only (frontend sx baseline proof sim-rules) F) frontend/sx/baseline/proof/sim-rules:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-end-pats"))
		(import-unit F frontend/sx/baseline/proof/sim-spine:F)
		(import-unit F frontend/sx/baseline/proof/sim-rows:F)
		(import-unit F frontend/sx/baseline/proof/sim-rules:F)
		(define V 'xSetS)

		# -- The slots over the value whose field is next

		(theorem F sksSubLe ((S M D class)) #"((pNat S /\ pNat M) /\ pNat D) /\ S = pAdd (ms M) D -> ~ paLT S M" (proof (by lia :cert ((0 -1)))))
		(theorem F sksSubSum ((S M D R class)) #"(((pNat S /\ pNat M) /\ pNat D) /\ pNat R) /\ (S = pAdd (ms M) D /\ pAdd M R = S) -> R = ms D" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F sksSubIs ((S M D class)) #"((sx_isNat S /\ sx_isNat M) /\ pNat D) /\ natv S = pAdd (ms (natv M)) D -> natv (nat_sub S M) = ms D"
			(let* ((s '(Lsyl anl (Lsyl anl anl))) (m '(Lsyl anr (Lsyl anl anl))) (nats `(iand (iand (Lsyl natvNat ,s) (Lsyl natvNat ,m)) (Lsyl anr anl))))
				`(Lsyl sksSubSum (iand (iand ,nats (Lsyl natvNat (sylc nat_subTy ,s ,m)))
					(iand anr (Lmpd (Lsyl sksSubLe (iand ,nats anr)) (sylc sxa_subV ,s ,m)))))))

		(define ends "skd_does I T (yod_prog Q) R B ")
		(define given "(skd_rules I T (yod_prog Q) R B /\\ sksOn X Q A I T R B s)")
		(theorem F sksEndField ((X Q A I T R B N class) (k v n a f e l z s l0 x h w i r set))
			(string-append "((" given " /\\ ((sx_isNat i /\\ sx_isNat r) /\\ ((sx_isSEnv v /\\ sx_isNat a) /\\ (sx_isSPat h /\\ sx_isSPat w)))) /\\ sks_sim Q A (sx_dPats k v n a f e) z s) /\\ "
				"((k = sx_Cons (sx_fields x i r) l /\\ (x = sx_pArg h w /\\ ~ sx_head h = sym_pAny)) /\\ skq_placed Q A N (sx_dPats k v n a f e) l0) -> "
				ends "(sk_to (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (sx_Cons (nat_sub (sk_size v) i) (sx_Cons r sx_Nil)) (sx_Cons l0 sx_Nil)) z")
			(uses '(m1 p1 b1 u1 g1 c1 q1 j1 o1) '(Lsyl (!! sksPatsOut m1 p1 b1 u1 g1 c1 q1 j1 o1) (Lsyl anr anl))
				(let*
					((mid 'anr) (types (λ (n) (down (pth 'anl 'anl 'anr) n))) (i-ty (λ (n) (pth (types n) 'anl 'anl))) (r-ty (λ (n) (pth (types n) 'anl 'anr)))
						(v-ty (λ (n) (pth (types n) 'anr 'anl 'anl))) (a-ty (λ (n) (pth (types n) 'anr 'anl 'anr))) (pats (λ (n) (pth (types n) 'anr 'anr)))
						(is (λ (n) (down (pth 'anl 'anr 'anl) n))))
					(uses '(t1 d1 y1 x1 e1 a1) `(Lsyl (!! sksLeftPush t1 d1 y1 x1 e1 a1) (iand
							(iand (iand ,(fst (snd (is 0))) (iand ,(pats 1) (iand ,(i-ty 1) ,(r-ty 1)))) ,(v-ty 1))
							(mpbid (Lsyl congr_sksLeft ,(foldr (λ (p q) (if q `(iand ,p ,q) p)) #false (append (map (λ (i) refl) (iota 0 1 9)) (list (fst (is 0)))))) ,(pth mid 'anr 'anr 'anl))))
						(let* ((got 'anr) (size (pth got 'anl 'anl 'anl)) (drop (pth got 'anl 'anl 'anr)) (field (pth got 'anl 'anr)) (new (pth got 'anr))
								(mid (λ (p) (down p 1))) (con `(xSetP ,(val-set `(xSetP ,V ,V)) ,V)) (d-nat `(Lsyl (sksDropNat ,V ,V ,con) ,drop)) (value (val-set V)))
							`(Lmpd (iand
									(iand (iand (iand (iand (sylc nat_subTy (Lsyl sk_sizeTy ,(v-ty 2)) ,(i-ty 2)) ,(r-ty 2)) (Lsyl (Lsyl anl anr) (Lsyl anl (Lsyl skq_type ,(down '(Lsyl anr anr) 2)))))
											(Lsyl sksSubIs (iand (iand (iand (Lsyl sk_sizeTy ,(v-ty 2)) ,(i-ty 2)) ,d-nat) ,size)))
										(iand ,drop ,field))
									(Lsyl (sksOnLater ,(closed 'sx_dPats_set (closed 'sx_Cons_set (closed 'sx_at_set V) (closed 'sx_Cons_set (closed 'sx_fields_set V V (closed 'nat_incSet V)) V))
											(closed 'sx_vAnon_set V) V (closed 'nat_incSet V) V V) (xSetP ,value ,V))
										(iand ,(down (pth 'anl 'anl 'anl 'anr) 2) (iand (iand ,(down '(Lsyl anr anr) 2) (Lsyl sksStepField ,(facts (fst (is 1)) (fst (snd (is 1))) (snd (snd (is 1))))))
											(Lsyl sksGoesHere (Lsyl (sksPatsIn ,(closed 'sx_Cons_set (closed 'sx_at_set V) (closed 'sx_Cons_set (closed 'sx_fields_set V V (closed 'nat_incSet V)) V))
													,(closed 'sx_vAnon_set V) ,V ,(closed 'nat_incSet V) ,V ,V)
												(iand ,(mid '(Lsyl anl anr)) (iand ,(mid (pth 'anr 'anr 'anl)) (iand ,new
													(iand (mpbird (Lsyl congr_skd_drop (iand (Lsyl sxa_incV ,(a-ty 2)) (iand ,refl ,refl))) (Lsyl (sksDropSI sxd_natvSet ,value ,V ,V) ,(mid (pth 'anr 'anr 'anr 'anr 'anl))))
														,(mid (pth 'anr 'anr 'anr 'anr 'anr))))))))))))
								(Lsyl (sksFieldRule ,(closed 'nat_subSet (closed 'sk_sizeSet V) V) ,V ,V ,V ,V ,V ,V ,V ,V ,V) ,(down (pth 'anl 'anl 'anl 'anl) 2))))))))
		))
