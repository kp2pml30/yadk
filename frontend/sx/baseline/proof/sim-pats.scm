# The simulation within a row: the steps of the compiler that end no block
(define-library (frontend sx baseline proof sim-pats)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-calls) calls)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) closed)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-left) left-is with-left asks frame)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-left) F) frontend/sx/baseline/proof/sim-left:))
	(export F mid mid-names by-left)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-pats"))
		(import-unit F frontend/sx/baseline/proof/sim-left:F)
		(define V 'xSetS)
		(define any `(La1i ,V))
		(define (exs names) (foldr (λ (x s) (string-append "E. " (symbol->string x) " " s)) "" names))
		(define (el names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names))
		(define (in-ex names p) (foldr (λ (x p) `(!! eximi ,x ,p)) p names))

		# -- `sks_pats` with `sksLeft`

		(define mid-names '(m p b u g c q j o))
		(define (mid l v n a f e z s)
			(string-append "(" s " = sxm_rt u (pr (sxm_kMatch m b g) c) /\\ (((sks_past m p u g /\\ skv_is m p (pr q j)) /\\ sxm_nth j b (srd_exp " e ")) /\\ "
				"(sksLeft Q A c " n " q u g " v " " z " " l " /\\ (skd_drop (natv " a ") " z " o /\\ sksOnFail Q A " f " o m p b u g c))))"))
		(theorem F sksPatsOut ((Q A class) (l v n a f e z s set) (bound m p b u g c q j o set))
			(string-append "sks_sim Q A (sx_dPats l v n a f e) z s -> " (exs mid-names) (mid "l" "v" "n" "a" "f" "e" "z" "s"))
			`(Lsyl ,(in-ex '(m p b u g c q j) (el '(h r w) (in-ex '(o)
				`(iand anl (iand (Lsyl anl anr) (iand (Lsyl ,(left-is V V V) (Lsyl anl (Lsyl anr anr))) (Lsyl anr (Lsyl anr anr))))))))
				(Lsyl sks_patsE sks_pats_only)))
		(theorem F sksPatsIn ((Q A L W N D F E Z class) (s m p b u g c q j o set)
				(hl #"xSet L") (hv #"xSet W") (hn #"xSet N") (ha #"xSet D") (hf #"xSet F") (he #"xSet E"))
			(string-append (mid "L" "W" "N" "D" "F" "E" "Z" "s") " -> sks_sim Q A (sx_dPats L W N D F E) Z s")
			(uses '(h1 r1 w1) (pth 'anr 'anr 'anl)
				`(mpbird (Lsyl congr_sks_sim (iand ,refl (iand ,refl (iand ,refl (iand ,refl (Lsyl anl anl))))))
					(Lsyl sksOfPats (Lsyl ,(state-of 'sks_pats V V V V V V 'hl 'hv 'hn 'ha 'hf 'he V V V V V V)
						(iand ,(pth 'anl 'anr 'anl) (iand anr ,(pth 'anl 'anr 'anr 'anr))))))))
		# a step that changes only what is left, where the condition C allows it
		(theorem F sksPatsBy ((bound m p b u g c q j o set) (Q A L W class) (k v n a f e z s set) (C wff) (hl #"xSet L") (hv #"xSet W")
				(h #"C /\ sksLeft Q A c n q u g v z k -> sksLeft Q A c n q u g W z L"))
			#"C /\ sks_sim Q A (sx_dPats k v n a f e) z s -> sks_sim Q A (sx_dPats L W n a f e) z s"
			(uses mid-names `(Lsyl (!! sksPatsOut ,@mid-names) anr)
				`(Lsyl (sksPatsIn hl hv ,V ,V ,V ,V)
					(iand (Lsyl anl anr) (iand ,(pth 'anr 'anr 'anl) (iand (Lsyl h (iand (Lsyl anl anl) ,(pth 'anr 'anr 'anr 'anl))) ,(pth 'anr 'anr 'anr 'anr)))))))

		# -- The cases that stay in the row

		(define left-names '(m1 p1 b1 u1 g1 c1 q1 j1 o1))
		# K is the list by the first part of the condition
		(define (left-list k-is) `(mpbid (Lsyl congr_sksLeft ,(let loop ((n 9)) (if (= n 0) `(Lsyl ,k-is anl) `(iand ,refl ,(loop (- n 1)))))) anr))
		(define (by-left thm k-is cond-is l-set v-set) `(!! sksPatsBy ,@left-names ,l-set ,v-set (Lsyl ,thm (iand (Lsyl ,cond-is anl) ,(left-list k-is)))))
		(theorem F sksPatsAny ((Q A class) (k p l v n a f e z s set))
			#"(k = sx_Cons (sx_at p) l /\ p = sx_pAny) /\ sks_sim Q A (sx_dPats k v n a f e) z s -> sks_sim Q A (sx_dPats l v n a f e) z s"
			(by-left 'sksLeftAny 'anl 'anr V V))
		(theorem F sksPatsNoField ((Q A class) (k p i r l v n a f e z s set))
			#"(k = sx_Cons (sx_fields p i r) l /\ p = sx_pNil) /\ sks_sim Q A (sx_dPats k v n a f e) z s -> sks_sim Q A (sx_dPats l v n a f e) z s"
			(by-left 'sksLeftNil 'anl 'anr V V))
		(theorem F sksPatsSkip ((Q A class) (k p a1 q1 i r l v n a f e z s set))
			#"(k = sx_Cons (sx_fields p i r) l /\ ((p = sx_pArg a1 q1 /\ ((sx_isSPat a1 /\ sx_isSPat q1) /\ (sx_isNat i /\ sx_isNat r))) /\ a1 = sx_pAny)) /\ sks_sim Q A (sx_dPats k v n a f e) z s -> sks_sim Q A (sx_dPats (sx_Cons (sx_fields q1 i (nat_inc r)) l) v n a f e) z s"
			(let ((left-names '(m2 p2 b2 u2 g2 c2 q2 j2 o2)))
				`(!! sksPatsBy ,@left-names ,(closed 'sx_Cons_set (closed 'sx_fields_set V V `(ax_mp ,V nat_incSet)) V) ,V (Lsyl sksLeftSkip (iand (Lsyl anr anl) ,(left-list 'anl))))))
		(theorem F sksPatsVar ((Q A class) (k p x l v w n a f e z s set))
			#"((k = sx_Cons (sx_at p) l /\ w = sx_vAnon v) /\ (p = sx_pVar x /\ (sx_isNat x /\ sx_isSEnv v))) /\ sks_sim Q A (sx_dPats k w n a f e) z s -> sks_sim Q A (sx_dPats l (sx_vHas x v) n a f e) z s"
			`(!! sksPatsBy ,@left-names ,V ,(closed 'sx_vHas_set V V) (Lsyl sksLeftVar (iand (Lsyl anr anl)
				(mpbid (Lsyl congr_sksLeft (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,(pth 'anl 'anl 'anr) (iand ,refl ,(pth 'anl 'anl 'anl))))))))))) anr)))))

		# -- The end of a row: the body, by the step of the source that takes the row

		(def F local sksGoes ((X Q A C Z class) (s set) (dummy t set)) wff #"E. t (sks_sim Q A C Z t /\ sxm_to (srd_prog X) s t)")
		(define F (congr-lemmas F '((sksTo 3 #t))))
		(theorem F sksGoesC ((X Q A C D Z class) (s set)) #"C = D -> (sksGoes X Q A C Z s <-> sksGoes X Q A D Z s)" (proof (by congr)))
		(theorem F sksToC ((P class) (s t u v set)) #"s = u /\ t = v -> (sxm_to P s t <-> sxm_to P u v)"
			'(!! exeqd n (bitrd (Lsyl foldInit (Lsyl (bi1i mSetEq) anl)) (Lsyl foldR (Lsyl (bi1i mSetEq) anr)))))
		(theorem F sksGoesI ((X Q A C Z T class) (s set) (ht #"xSet T")) #"sks_sim Q A C Z T /\ sksTo (srd_prog X) s T -> sksGoes X Q A C Z s"
			(uses '(s1 t1) 'anr (ex '(t1)
				`(iand (mpbird (Lsyl congr_sks_sim (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(pth 'anr 'anl 'anr)))))) (Lsyl anl anl))
					(mpbid (Lsyl sksToC (iand ,(pth 'anr 'anl 'anl) ,refl)) ,(snd 'anr))))))
		(theorem F sksGoesHere ((X Q A C Z class) (s set)) #"sks_sim Q A C Z s -> sksGoes X Q A C Z s" `(Lsyl (sksGoesI ,V) (iand Lid (La1i (sksTo0 ,V)))))

		(theorem F sksSameAtC ((O U G S W H J K class)) #"J = K -> ((sxm_binds O U G J <-> sxm_binds S W H J) <-> (sxm_binds O U G K <-> sxm_binds S W H K))" (proof (by congr)))
		(theorem F sksSameAt ((O U G S W H J class) (hj #"xSet J")) #"sksSame O U G S W H -> (sxm_binds O U G J <-> sxm_binds S W H J)"
			'(ax_mp hj (!! skqSpec y8 sksSameAtC)))
		(define (matched y) (string-append "((sks_env v " y " z /\\ sks_kont Q A (sx_kRet n) v z c) /\\ sxm_binds o u g " y ")"))
		(theorem F sksMatchedC ((Q A X Y class) (c n o u g v z set)) (string-append "X = Y -> (" (matched "X") " <-> " (matched "Y") ")") (proof (by congr)))
		(theorem F sksLeftEnd ((Q A class) (c n o u g v z k set) (bound y set)) (string-append "k = sx_Nil /\\ sksLeft Q A c n o u g v z k -> E. y " (matched "y"))
			(with-left (note `(Lsyl (!! sksAsksNil1 q9 l9 r9 c9 u9 h9) (mpbid (Lsyl congr_sks_asks (iand ,refl (iand ,refl (iand anl (iand ,refl ,refl))))) ,asks))
				(exists '(y) 'sksMatchedC (list any)
					`(iand (Lsyl ,frame anl) (mpbird (Lsyl (sksSameAt ,V) (Lsyl ,(pth 'anr 'anr 'anr) anl))
						(mpbird (Lsyl smBindC (iand anr (iand ,refl ,refl))) (La1i (ax_mp (iani mEqId mEqId) (bi2i (smBindNil ,(num 0) ,V)))))))))))

		(define (first-row n q)
			(string-append "(pr " n " (pr " q " J) e. R /\\ (sxm_binds " q " V G H /\\ A. m A. p A. k (paLT m " n " -> pr m (pr p k) e. R -> ~ E. h sxm_binds p V G h)))"))
		(theorem F sksFirstC ((R V G J H N Q M K class) (bound m p k h set)) (string-append "N = M /\\ Q = K -> (" (first-row "N" "Q") " <-> " (first-row "M" "K") ")") (proof (by congr)))
		(theorem F sksFirstI ((R P Q J V G H class) (hp #"xSet P") (hq #"xSet Q"))
			#"(sks_past R P V G /\ skv_is R P (pr Q J)) /\ sxm_binds Q V G H -> sxm_first R V G J H"
			(exists '(n7 q7) '(!! sksFirstC m7 p7 k7 h7) '((La1i hp) (La1i hq)) `(iand (Lsyl skv_val (Lsyl anr anl)) (iand anr (Lsyl anr (Lsyl anl anl))))))
		(theorem F sksPatsDone ((X Q A class) (k v n a f e z s set)) #"k = sx_Nil /\ sks_sim Q A (sx_dPats k v n a f e) z s -> sksGoes X Q A (sx_dEval e v (sx_kRet n)) z s"
			(uses '(m1 p1 b1 u1 g1 c1 q1 j1 o1) '(Lsyl (!! sksPatsOut m1 p1 b1 u1 g1 c1 q1 j1 o1) anr)
				(uses '(y1) `(Lsyl (!! sksLeftEnd y1) (iand (Lsyl anl anl) ,(pth 'anr 'anr 'anr 'anl)))
					`(Lsyl (sksGoesI ,(pS (num 0) 'srd_expSet V V)) (iand
						(Lsyl sksOfEval (Lsyl ,(state-of 'sks_eval V V (closed 'sx_kRet_set V) V V) ,(fst 'anr)))
						(Lsyl (sksRtMatch ,V ,V ,V ,V ,V ,V ,V srd_expSet)
							(iand (mpbid (Lsyl congr_sksTo (iand ,refl (iand ,refl ,(pth 'anl 'anr 'anl)))) (La1i (sksTo0 ,V)))
								(iand (Lsyl (sksFirstI ,V ,V) (iand ,(pth 'anl 'anr 'anr 'anl 'anl) ,(snd 'anr))) ,(pth 'anl 'anr 'anr 'anl 'anr)))))))))

		# -- What the step is, by the form of the list and of its first pattern

		(define (is a b) (list 'wceq a b))
		(define at-p (is 'K '(sx_Cons (sx_at P) R)))
		(define fields-p (is 'K '(sx_Cons (sx_fields P M I) R)))
		(define p-arg (is 'P '(sx_pArg G H)))
		(define tag '(sk_tag T (sk_count H)))
		(generate F (λ (env mutation)
			(calls env '(sk_pats sk_pats__1)
				(map (λ (g) (list (car g) (append '(K W N D F E L B) (cadr g)) (caddr g) '(sk_step (sx_dPats K W N D F E) L B)))
					`((sksStepNil () (,(is 'K '(sx_Nil))))
						(sksStepAny (P R) (,at-p ,(is 'P '(sx_pAny))))
						(sksStepAtNil (P R) (,at-p ,(is 'P '(sx_pNil))))
						(sksStepAtArg (P R G H) (,at-p ,p-arg))
						(sksStepVarNone (P R T) (,at-p ,(is 'P '(sx_pVar T)) ,(is 'W '(sx_vNone))))
						(sksStepVarHas (P R T G H) (,at-p ,(is 'P '(sx_pVar T)) ,(is 'W '(sx_vHas G H))))
						(sksStepVar (P R T V) (,at-p ,(is 'P '(sx_pVar T)) ,(is 'W '(sx_vAnon V))))
						(sksStepNoTag (P R T H) (,at-p ,(is 'P '(sx_pCon T H)) ,(is tag '(sx_None))))
						(sksStepTest (P R T H U) (,at-p ,(is 'P '(sx_pCon T H)) ,(is tag '(sx_Some U))))
						(sksStepNoField (P M I R) (,fields-p ,(is 'P '(sx_pNil))))
						(sksStepFieldsAny (P M I R) (,fields-p ,(is 'P '(sx_pAny))))
						(sksStepFieldsVar (P M I R T) (,fields-p ,(is 'P '(sx_pVar T))))
						(sksStepFieldsCon (P M I R T H) (,fields-p ,(is 'P '(sx_pCon T H))))
						(sksStepSkip (P M I R G H) (,fields-p ,p-arg ,(is 'G '(sx_pAny))))
						(sksStepField (P M I R G H) (,fields-p ,p-arg (wn ,(is '(sx_head G) '(sym_pAny))))))))))))
