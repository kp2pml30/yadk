# Within a row: what is left of its pattern after each step of the compiler
(define-library (frontend sx baseline proof sim-left)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx text terms) sym)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) with-sets closed val-set)
		(except (frontend sx baseline proof tac) with-sets)
		(prefix (only (frontend sx baseline proof sim-shift) F) frontend/sx/baseline/proof/sim-shift:))
	(export F left-is with-left asks frame)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-left"))
		(import-unit F frontend/sx/baseline/proof/sim-shift:F)
		(define V 'xSetS)
		(define any `(La1i ,V))
		(define (down-by p) `(Lsyl ,p anl))

		# -- A frame and the fields know only the size of what the compiler takes the stack to have

		(theorem F sksFieldsSize ((V W Z L S X class)) #"natv (sk_size V) = natv (sk_size W) -> (sks_fields V Z L S X <-> sks_fields W Z L S X)" (proof (by congr)))
		(theorem F sksKontSize1 ((Q A class) (n v w s c set)) #"natv (sk_size v) = natv (sk_size w) /\ sks_kont Q A (sx_kRet n) v s c -> sks_kont Q A (sx_kRet n) w s c"
			`(Lsyl (!! sksRetI d1 u1 w1 x2 k2 l2 ,V ,V ,V ,V)
				,(map-ex '(d1 u1 w1) `(Lsyl (!! sksRet d1 u1 w1 x2 k2 l2) anr)
					`(mpbid (Lsyl (!! sksFrameC x2 k2 l2) ,(facts '(Lsyl anl anl) refl refl refl)) anr))))
		(theorem F sksKontSize ((Q A V W class) (n s c set) (hv #"xSet V") (hw #"xSet W"))
			#"natv (sk_size V) = natv (sk_size W) /\ sks_kont Q A (sx_kRet n) V s c -> sks_kont Q A (sx_kRet n) W s c"
			(with-sets '((v1 (La1i hv)) (w1 (La1i hw))) (λ (d lf rl eq)
				(lf '(sks_kont Q A (sx_kRet n) w1 s c) `(Lsyl sksKontSize1 ,(rl '(and (= (natv (sk_size v1)) (natv (sk_size w1))) (sks_kont Q A (sx_kRet n) v1 s c)) (up d)))))))

		(theorem F sksOnFields ((V Z L S W class)) #"sks_fields V Z L S W -> sks_asks V Z L S W" (with-dummies (q1 l1 s1 w1 u1 x1) '(orld Lid)))
		# the value U on top, asked for by the pattern Q
		(define (at-top q l s w u x)
			(string-append "((L = sx_Cons (sx_at " q ") " l " /\\ sks_fields V Z " l " " s " " w ") /\\ (Z = pr (skd_val " u ") " x " /\\ (S = sxm_pArg (srd_pat " q ") " s " /\\ W = pr " u " " w ")))"))
		(theorem F sksAtTopC ((V Z L S W A B C D E J M N O P T R class))
			(string-append "((((A = M /\\ B = N) /\\ C = O) /\\ D = P) /\\ E = T) /\\ J = R -> (" (at-top "A" "B" "C" "D" "E" "J") " <-> " (at-top "M" "N" "O" "P" "T" "R") ")") (proof (by congr)))
		(theorem F sksAsksAtI ((V L S W class) (q u x set) (hl #"xSet L") (hs #"xSet S") (hw #"xSet W"))
			#"sks_fields V (pr (skd_val u) x) L S W -> sks_asks V (pr (skd_val u) x) (sx_Cons (sx_at q) L) (sxm_pArg (srd_pat q) S) (pr u W)"
			`(orrd ,(exists '(q1 l1 s1 w1 u1 x1) 'sksAtTopC `(,any (La1i hl) (La1i hs) (La1i hw) ,any ,any)
				`(iand (iand ,refl Lid) (iand ,refl (iand ,refl ,refl))))))

		# -- What is left to match, L, by the value U against the pattern O from G

		(define (left-of v z l h r w)
			(string-append "((sks_env " v " " h " " z " /\\ sks_kont Q A (sx_kRet N) " v " " z " C) /\\ (sks_asks " v " " z " " l " " r " " w " /\\ sksSame O U G " r " " w " " h "))"))
		(def F local sksLeft ((Q A C N O U G V Z L class) (dummy h r w set)) wff (string-append "E. h E. r E. w " (left-of "V" "Z" "L" "h" "r" "w")))
		(define F (congr-lemmas F '((sksLeft 10 #t))))
		(theorem F sksLeftC ((Q A C N O U G V Z L H R W I S X class))
			(string-append "(H = I /\\ R = S) /\\ W = X -> (" (left-of "V" "Z" "L" "H" "R" "W") " <-> " (left-of "V" "Z" "L" "I" "S" "X") ")") (proof (by congr)))
		(theorem F sksLeftI ((Q A C N O U G V Z L H R W class) (bound h r w set) (hh #"xSet H") (hr #"xSet R") (hw #"xSet W"))
			(string-append (left-of "V" "Z" "L" "H" "R" "W") " -> sksLeft Q A C N O U G V Z L")
			(exists '(h r w) 'sksLeftC '((La1i hh) (La1i hr) (La1i hw)) 'Lid))
		(define (left-is hh hr hw) `(!! sksLeftI h9 r9 w9 ,hh ,hr ,hw))
		# G -> sksSame .. S W H for what THM makes of the spine and list that S-IS and W-IS give, P the proof for these
		(define (same-by thm s-is w-is p)
			`(Lsyl (!! sksSameBy y9 ,thm) (mpbid (Lsyl congr_sksSame (iand ,refl (iand ,refl (iand ,refl (iand ,s-is (iand ,w-is ,refl)))))) ,p)))
		# COND /\ sksLeft .. -> .. from BODY in the context COND /\ what the state has
		(define (with-left body) `(imp (Lcom12 ,(foldr (λ (x p) `(!! eex ,x ,p)) `(Lcom12 (exp ,body)) '(h r w)))))
		(define cond-of 'anl)
		(define frame (pth 'anr 'anl))
		(define asks (pth 'anr 'anr 'anl))
		(define same (pth 'anr 'anr 'anr))
		(define (pat-is q-is known) `(mEqTrd (Lsyl congr_srd_pat ,q-is) ,known))
		(define (pat-arg q-is) `(Lsyl congr_sxm_pArg (iand ,q-is ,refl)))
		(define (arg-set a b) (pS (num 4) a b))
		(define asked-names '(r1 c1 u1 x1))
		(define asked `(Lsyl (!! sksAsksAt1 q2 l2 ,@asked-names) ,asks))
		(define field-names '(r1 c1 d1 t1 a1 b1 x1))
		(define fielded `(Lsyl (!! sksFieldsCons ,@field-names) (Lsyl (!! sksAsksFields1 q2 l2 r3 c3 u3 h3) ,asks)))

		(theorem F sksLeftAny ((Q A class) (c n o u g v z l p set))
			#"p = sx_pAny /\ sksLeft Q A c n o u g v z (sx_Cons (sx_at p) l) -> sksLeft Q A c n o u g v z l"
			(with-left (uses asked-names asked `(Lsyl ,(left-is V V V) (iand ,(down-by frame) (iand (Lsyl sksOnFields ,(fst 'anr))
				,(same-by `(sksSkipAny ,V ,V) `(mEqTrd ,(pth 'anr 'anr 'anr 'anl) ,(pat-arg (pat-is (down-by cond-of) '(La1i srd_patAny)))) (pth 'anr 'anr 'anr 'anr) (down-by same))))))))
		(theorem F sksLeftVar ((Q A class) (c n o u g v z l p x set))
			#"(p = sx_pVar x /\ (sx_isNat x /\ sx_isSEnv v)) /\ sksLeft Q A c n o u g (sx_vAnon v) z (sx_Cons (sx_at p) l) -> sksLeft Q A c n o u g (sx_vHas x v) z l"
			(with-left (uses asked-names asked
				(uses '(e1 y1) `(Lsyl (!! sksEnvAnon e1 y1) ,(down-by (fst frame)))
					(let* ((old (λ (p) (down-by (down-by p)))) (types (old (snd cond-of))) (value (val-set V)))
						(note `(mEqTrd (Lsyl sksSizeA ,(snd types)) (opsSym (Lsyl sksSizeH ,types)))
							(let* ((old (λ (p) (down-by (old p)))) (got (down-by (down-by 'anr))) (env (down-by 'anr)) (z-is (pth got 'anr 'anl)))
								`(Lsyl ,(left-is `(smSetSet ,V (xSetP sxd_natvSet ,V)) V V)
									(iand (iand
										(mpbird (Lsyl congr_sks_env (iand ,refl (iand ,refl (mEqTrd ,(snd env)
													(sylc xPairEq ,(fst `(xInjD ,V ,V ,value ,V ,(tr2 (snd env) z-is))) ,refl)))))
											(Lsyl sksEnvHasI ,(fst env)))
										(Lsyl (sksKontSize ,(closed 'sx_vAnon_set V) ,(closed 'sx_vHas_set V V)) (iand anr ,(old (snd frame)))))
									(iand (Lsyl sksOnFields (mpbid (Lsyl sksFieldsSize anr) ,(fst got)))
										,(same-by `(sksSkipVar sxd_natvSet ,V ,V)
											`(mEqTrd ,(pth got 'anr 'anr 'anl) ,(pat-arg (pat-is (old (fst cond-of)) `(Lsyl srd_patVar ,(old (pth cond-of 'anr 'anl)))))) (pth got 'anr 'anr 'anr)
											(old same))))))))))))
		# a constructor that is there: its fields are left
		(theorem F sksLeftCon ((Q A class) (c n o u g v z l p t q b x set))
			#"((p = sx_pCon t q /\ ((sx_isNat t /\ sx_isSPat q) /\ (sx_isNat n /\ sx_isSEnv v))) /\ (z = pr (skd_val (pr (natv t) b)) x /\ skd_len (natv (sk_count q)) b)) /\ sksLeft Q A c n o u g v z (sx_Cons (sx_at p) l) -> sksLeft Q A c n o u g v z (sx_Cons (sx_fields q (nat_pred (sk_size v)) sx_Z) l)"
			(with-left (uses asked-names asked
				(let* ((old down-by) (types (old (pth cond-of 'anl 'anr))) (z-is (old (pth cond-of 'anr 'anl))) (con `(xSetP sxd_natvSet ,V)) (val (val-set con)))
					`(Lsyl ,(left-is V (arg-set 'srd_patSet V) `(xSetP ,V ,V)) (iand ,(old frame) (iand
						(Lsyl sksOnFields (Lsyl (sksFieldsI ,V (ax_mp (ax_mp ,V sk_sizeSet) nat_predSet) sx_Z_set ,(num 0) sxd_natvSet ,V)
							(iand (iand ,(fst 'anr) (iand
									(opsSym (mEqTrd (Lsyl pAdd0 (Lsyl pSuccNat (Lsyl natvNat (Lsyl nat_predTy (Lsyl sk_sizeTy ,(pth types 'anr 'anr))))))
										(sylc sxa_predV (Lsyl sk_sizeTy ,(pth types 'anr 'anr)) (Lsyl (sksFilled ,con) (iand (iand ,(snd types) ,z-is) ,(old (snd frame)))))))
									(mpbird (Lsyl congr_skd_drop (iand ,refl (iand ,z-is ,refl))) (La1i (sksDrop0I (xSetP ,val ,V))))))
								(iand (mpbird (Lsyl congr_skd_drop (iand (La1i natv_Z) (iand ,refl ,refl))) (La1i (sksDrop0I ,V))) ,(old (pth cond-of 'anr 'anr))))))
						,(same-by `(sksSkipCon sxd_natvSet srd_patSet ,V ,V ,V)
							`(mEqTrd ,(pth 'anr 'anr 'anr 'anl) ,(pat-arg (pat-is (old (pth cond-of 'anl 'anl)) `(sylc srd_patCon ,(pth types 'anl 'anl) ,(pth types 'anl 'anr)))))
							`(mEqTrd ,(pth 'anr 'anr 'anr 'anr)
								(sylc xPairEq ,(snd `(xInjD ,(num 1) ,V ,(num 1) ,con ,(fst `(xInjD ,(val-set V) ,V ,val ,V ,(tr2 (pth 'anr 'anr 'anl) z-is))))) ,refl))
							(old same)))))))))

		(theorem F sksLeftNil ((Q A class) (c n o u g v z l p m f set))
			#"p = sx_pNil /\ sksLeft Q A c n o u g v z (sx_Cons (sx_fields p m f) l) -> sksLeft Q A c n o u g v z l"
			(with-left (uses field-names fielded `(Lsyl ,(left-is V V V) (iand ,(down-by frame) (iand (Lsyl sksOnFields ,(pth 'anr 'anl 'anl 'anl))
				,(same-by `(sksSkipNil ,V ,V) `(mEqTrd ,(pth 'anr 'anr 'anl) ,(pat-arg (pat-is (down-by cond-of) '(La1i srd_patNil))))
					`(mEqTrd ,(pth 'anr 'anr 'anr) (sylc xPairEq (Lsyl (!! sksLen0 q9)
						(mpbid (Lsyl congr_skd_len (iand (mEqTrd (Lsyl natvEq (Lsyl sk_countEq ,(down-by cond-of))) (La1i sksCount0)) ,refl)) ,(pth 'anr 'anl 'anr 'anr))) ,refl))
					(down-by same))))))))

		# -- The next field: `e` of the value `pr t a` that is under `d` slots, before the fields `b`

		(define arg-types "((sx_isSPat a /\\ sx_isSPat q) /\\ (sx_isNat m /\\ sx_isNat f))")
		(define rest "(sx_Cons (sx_fields q m (nat_inc f)) l)")
		(define old (λ (p) (down-by (down-by p))))
		(define types (old (pth cond-of 'anl 'anr)))
		(define p-is (old (pth cond-of 'anl 'anl)))
		(define got (down-by 'anr))
		# BODY in the context with the names of the fields and with b1 = pr e2 b2
		(define (with-field body)
			(with-left (uses field-names fielded
				(uses '(e2 b2) `(Lsyl (!! sksLenS1 e2 b2 l4 s4 w4 r4 q4 w5 sxd_natvSet) (iand (Lsyl sksCountNat ,(down-by (pth cond-of 'anl 'anr 'anl 'anr)))
						(mpbid (Lsyl congr_skd_len (iand (mEqTrd (Lsyl natvEq (Lsyl sk_countEq ,(down-by (pth cond-of 'anl 'anl)))) (Lsyl sksCountS ,(down-by (pth cond-of 'anl 'anr 'anl)))) ,refl))
							,(pth 'anr 'anl 'anr 'anr))))
					body))))
		(define first-drop `(mpbid (Lsyl congr_skd_drop (iand ,refl (iand ,refl ,(fst 'anr)))) ,(pth got 'anl 'anr 'anl)))
		(define inc-set `(ax_mp ,V nat_incSet))
		(define rest-fields
			`(Lsyl (sksFieldsI ,V ,V ,inc-set ,V ,V ,V)
				(iand ,(pth got 'anl 'anl) (iand
					(mpbird (Lsyl congr_skd_drop (iand (Lsyl sxa_incV ,(pth types 'anr 'anr)) (iand ,refl ,refl)))
						(Lsyl (sksDropMore ,V ,V ,V) (iand (Lsyl natvNat ,(pth types 'anr 'anr)) ,first-drop)))
					,(snd 'anr)))))
		(define fields-set (closed 'sx_Cons_set (closed 'sx_fields_set V V inc-set) V))
		(define list-is `(mEqTrd ,(pth got 'anr 'anr) (sylc xPairEq ,(fst 'anr) ,refl)))
		(define (spine-is known) `(mEqTrd ,(pth got 'anr 'anl) ,(pat-arg (pat-is p-is `(mEqTrd (sylc srd_patArg ,(pth types 'anl 'anl) ,(pth types 'anl 'anr)) ,known)))))

		(theorem F sksLeftSkip ((Q A class) (c n o u g v z l p a q m f set))
			(string-append "((p = sx_pArg a q /\\ " arg-types ") /\\ a = sx_pAny) /\\ sksLeft Q A c n o u g v z (sx_Cons (sx_fields p m f) l) -> sksLeft Q A c n o u g v z " rest)
			(with-field `(Lsyl ,(left-is V (arg-set 'srd_patSet V) `(xSetP ,V ,V)) (iand ,(old frame) (iand (Lsyl sksOnFields ,rest-fields)
				,(same-by `(sksSpreadAny srd_patSet ,V ,V ,V) (spine-is (pat-arg (pat-is (old (pth cond-of 'anr)) '(La1i srd_patAny)))) list-is (old same)))))))
		(define (pushed t d y x e b)
			(string-append "(((natv (sk_size v) = pAdd (ms (natv m)) " d " /\\ skd_drop " d " z (pr (skd_val (pr " t " " y ")) " x ")) /\\ skd_drop (natv f) " y " (pr " e " " b ")) /\\ "
				"sksLeft Q A c n o u g (sx_vAnon v) (pr (skd_val " e ") z) (sx_Cons (sx_at a) " rest "))"))
		(theorem F sksPushedC ((Q A T D Y X E B I J K L M N class) (c n o u g v z l a q m f set))
			(string-append "((((T = I /\\ D = J) /\\ Y = K) /\\ X = L) /\\ E = M) /\\ B = N -> (" (pushed "T" "D" "Y" "X" "E" "B") " <-> " (pushed "I" "J" "K" "L" "M" "N") ")") (proof (by congr)))
		(theorem F sksLeftPush ((Q A class) (c n o u g v z l p a q m f set) (bound t d y x e b set))
			(string-append "((p = sx_pArg a q /\\ " arg-types ") /\\ sx_isSEnv v) /\\ sksLeft Q A c n o u g v z (sx_Cons (sx_fields p m f) l) -> E. t E. d E. y E. x E. e E. b " (pushed "t" "d" "y" "x" "e" "b"))
			(with-field (exists '(t d y x e b) 'sksPushedC (list any any any any any any)
				(let ((env (old (pth cond-of 'anr))) (value (val-set V)))
					`(iand (iand ,(pth got 'anl 'anl 'anr) ,first-drop)
						(Lsyl ,(left-is V (arg-set 'srd_patSet (arg-set 'srd_patSet V)) `(xSetP ,V (xSetP ,V ,V)))
							(iand (iand (Lsyl (sksEnvAnonI ,value) ,(old (fst frame))) (Lsyl (sksKontPush ,value) (iand ,env ,(old (snd frame)))))
								(iand (Lsyl (sksAsksAtI ,fields-set ,(arg-set 'srd_patSet V) (xSetP ,V ,V)) (Lsyl (sksFieldsShift ,value) (iand (Lsyl sksSizeA ,env) ,rest-fields)))
									,(same-by `(sksSpread srd_patSet srd_patSet ,V ,V ,V) (spine-is refl) list-is (old same))))))))))))
