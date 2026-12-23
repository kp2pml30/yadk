# A variable that the compiler finds is on the stack at that place, with the value that the source has for it
(define-library (frontend sx baseline proof sim-find)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx source tac) ialds)
		(only (frontend sx text terms) sym)
		(only (frontend sx baseline proof queue-calls) calls)
		(only (frontend sx baseline proof queue-loop) clash-nodes facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) closed spec val-set)
		(only (frontend sx baseline proof sim-go-pats) down)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-args) F) frontend/sx/baseline/proof/sim-args:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-find"))
		(import-unit F frontend/sx/baseline/proof/sim-args:F)
		(define V 'xSetS)
		(define any `(La1i ,V))

		(define (set x) (list 'ws_isSet x))
		(define (find name vars v . more)
			(list name (append vars '(X I)) (append (list (list 'sx_sized v)) (map set (append vars '(X I))) more) (list 'sk_find v 'X 'I)))
		(define here '(wceq (nat_eq X Y) (sx_True)))
		(generate F (λ (env mutation)
			(calls env '()
				(list
					(find 'sksFindNone '() '(sx_vNone)) (find 'sksFindHere '(Y V) '(sx_vHas Y V) here) (find 'sksFindOn '(Y V) '(sx_vHas Y V) (list 'wn here))
					(find 'sksFindAnon '(V) '(sx_vAnon V))))))

		# -- By induction over the environment, from any number on

		(define (slot r i g s d u y) (string-append "((natv " r " = pAdd (natv " i ") " d " /\\ skd_drop " d " " s " (pr (skd_val " u ") " y ")) /\\ pr (natv x) " u " e. " g ")"))
		(define (found v i r g s)
			(string-append "((sx_isNat " i " /\\ sk_find " v " x " i " = sx_Some " r ") /\\ sks_env " v " " g " " s " -> E. d E. u E. y " (slot r i g s "d" "u" "y") ")"))
		(def F local sksFound ((x set) (V class) (dummy i r g s d u y set)) wff (string-append "A. i A. r A. g A. s " (found "V" "i" "r" "g" "s")))
		(theorem F sksFoundC ((x set) (V W class)) #"V = W -> (sksFound x V <-> sksFound x W)" (proof (by congr)))
		(theorem F sksFoundI ((x set) (V class) (bound i r g s d u y set)) (string-append "A. i A. r A. g A. s " (found "V" "i" "r" "g" "s") " -> sksFound x V") 'Lid)
		(theorem F sksFoundAtC ((x set) (V I R G S J Q H T class) (bound d u y set))
			(string-append "((I = J /\\ R = Q) /\\ G = H) /\\ S = T -> (" (found "V" "I" "R" "G" "S") " <-> " (found "V" "J" "Q" "H" "T") ")") (proof (by congr)))
		(theorem F sksFoundE ((x r g s set) (V I class) (bound i3 r3 g3 s3 d u y set) (hi #"xSet I")) (string-append "sksFound x V -> " (found "V" "I" "r" "g" "s"))
			(spec '(i3 r3 g3 s3) '(!! sksFoundAtC d u y) (list '(La1i hi) any any any) 'Lid))
		(theorem F sksSlotC ((x r i g s set) (D U Y E W T class)) (string-append "(D = E /\\ U = W) /\\ Y = T -> (" (slot "r" "i" "g" "s" "D" "U" "Y") " <-> " (slot "r" "i" "g" "s" "E" "W" "T") ")") (proof (by congr)))
		# in the context of what is given, `N` deep: the number's type, what is found and the environment
		(define (intros p) `(Lsyl (!! sksFoundI i r g s d u y) ,(ialds '(i r g s) `(exp ,p))))
		(define (i-ty n) (down (pth 'anr 'anl 'anl) n))
		(define (is n) (down (pth 'anr 'anl 'anr) n))
		(define env '(Lsyl anr anr))
		(define V-slot `(xSetP ,(val-set V) ,V))
		# from what is found with IH below a slot more, S-IS, the environment there ENV; IN has it from there in that of all.
		# TOP is that the slot is a set
		(define (deeper n top ih found env s-is in)
			(uses '(d3 u3 y3) `(Lmpd (iand (iand (Lsyl nat_incTy ,(i-ty n)) ,found) ,env) (Lsyl (!! sksFoundE i3 r3 g3 s3 d3 u3 y3 ,(closed 'nat_incSet V)) ,ih))
				(let ((drop (pth 'anr 'anl 'anr)))
					(exists '(d u y) 'sksSlotC (list '(La1i smMsSet) any any)
						`(iand (iand
								(mEqTrd ,(pth 'anr 'anl 'anl) (mEqTrd (sylc pAddEq (Lsyl sxa_incV ,(i-ty (+ n 1))) ,refl)
									(opsSym (sylc skqAddM (Lsyl natvNat ,(i-ty (+ n 1))) (Lsyl (sksDropNat ,V ,V ,V-slot) ,drop)))))
								(mpbird (Lsyl congr_skd_drop (iand ,refl (iand ,(down s-is 1) ,refl))) (Lsyl (sksDropSI ,V ,top ,V ,V-slot) ,drop)))
							,in)))))

		(theorem F sksFoundNone ((x set)) #"sksFound x sx_vNone"
			`(ax_mp tru ,(intros (clash-nodes 'Some 'None (tr2 (is 0) `(Lsyl sksFindNone ,(facts '(La1i (ax_mp sx_isSEnv_vNone sx_isSEnvSized)) any any)))))))
		(theorem F sksFoundAnon ((x a set)) #"sx_isSEnv a /\ sksFound x a -> sksFound x (sx_vAnon a)"
			(intros
				(uses '(e1 r1) `(Lsyl (!! sksEnvAnon e1 r1) ,env)
					(deeper 1 V (snd (up 2)) (tr2 `(Lsyl sksFindAnon ,(facts `(Lsyl sx_isSEnvSized (Lsyl sx_isSEnv_vAnon ,(fst (up 2)))) any any any)) (is 1))
						'(Lsyl anl anr) '(Lsyl anr anr) '(Lsyl anr anr)))))
		(theorem F sksFoundHas ((x a b set)) #"((sx_isNat x /\ sx_isNat a) /\ sx_isSEnv b) /\ sksFound x b -> sksFound x (sx_vHas a b)"
			(intros
				(uses '(u1 h1 r1) `(Lsyl (!! sksEnvHas u1 h1 r1) ,env)
					(let*
						((ty (λ (n . steps) (apply pth (cons (up (+ n 1)) steps)))) (x-ty (λ (n) (ty n 'anl 'anl 'anl))) (a-ty (λ (n) (ty n 'anl 'anl 'anr)))
							(sized (facts `(Lsyl sx_isSEnvSized (sylc sx_isSEnv_vHas ,(a-ty 2) ,(ty 2 'anl 'anr))) any any any any))
							(g-is (pth 'anr 'anr 'anl)) (s-is (pth 'anr 'anr 'anr)))
						(split '(La1i em)
							(let ((s-is (down s-is 1)) (g-is (down g-is 1)))
								(exists '(d u y) 'sksSlotC (list `(La1i ,(num 0)) any any)
									`(iand (iand
											,(to `(Lsyl natvEq (opsSym (Lsyl sx_Some_inj1 ,(tr2 `(Lsyl sksFindHere (iand ,sized anr)) (is 2))))) `(Lsyl pAdd0 (Lsyl natvNat ,(i-ty 2))))
											(mpbird (Lsyl congr_skd_drop (iand ,refl (iand ,s-is ,refl))) (La1i (sksDrop0I ,V-slot))))
										(mpbird (Lsyl skvElR ,g-is) (Lsyl (bi2i (smSetAt sxd_natvSet ,V)) (orld (iand (Lsyl natvEq (mpbid (sylc sxa_eqV ,(x-ty 2) ,(a-ty 2)) anr)) ,refl)))))))
							(deeper 2 (val-set V) (ty 2 'anr) (tr2 `(Lsyl sksFindOn (iand ,sized anr)) (is 2)) (down '(Lsyl anl anr) 1) (down s-is 1)
								`(mpbird (Lsyl skvElR ,(down g-is 2)) (Lsyl (bi2i (smSetAt sxd_natvSet ,V)) (orrd (iand
									(mtand ,(down 'anr 1) (mpbird (sylc sxa_eqV ,(x-ty 4) ,(a-ty 4)) (Lmpd anr (sylc natvInj ,(x-ty 4) ,(a-ty 4)))))
									(Lsyl anr anr)))))))))))
		(def F local sksFoundOk ((x set) (V class)) wff #"sx_isNat x -> sksFound x V")
		(theorem F sksFoundOkC ((x set) (V W class)) #"V = W -> (sksFoundOk x V <-> sksFoundOk x W)" '(imeq2d sksFoundC))
		(theorem F sksFoundAll ((x set) (V class)) #"sx_isSEnv V -> sksFoundOk x V"
			(let ((in (λ (set p) `(sylc (!! sx_abI q v sksFoundOkC) (La1i ,set) ,p))) (ih '(Lmpd anr (Lsyl (Lsyl (!! sx_abE q v sksFoundOkC) (Lsyl sx_elOf anr)) anl))))
				`(Lsyl (!! sx_abE q v sksFoundOkC) (!! sx_isSEnvInd a b
					(ax_mp tru ,(in 'sx_vNone_set '(La1i (La1i sksFoundNone))))
					(exp (exp ,(in (closed 'sx_vHas_set V V) `(exp (Lsyl sksFoundHas (iand (iand (iand anr ,(pth (up 1) 'anl 'anl)) ,(pth (up 1) 'anl 'anr)) ,ih))))))
					(exp ,(in (closed 'sx_vAnon_set V) `(exp (Lsyl sksFoundAnon (iand (Lsyl anl anl) ,ih)))))))))
		(theorem F sksSlotOf ((x r v g s set) (bound d u y set))
			#"((sx_isNat x /\ sx_isSEnv v) /\ sk_find v x (sx_B1 sx_Z) = sx_Some r) /\ sks_env v g s -> E. d E. u E. y ((natv r = ms d /\ skd_drop d s (pr (skd_val u) y)) /\ pr (natv x) u e. g)"
			(let ((one '(ax_mp sx_isNat_Z sx_isNat_B1)))
				(map-ex '(d u y) `(Lmpd (iand (iand (La1i ,one) (Lsyl anr anl)) anr) (Lsyl (!! sksFoundE i3 r3 g3 s3 d u y ,(closed 'sx_B1_set 'sx_Z_set)) (Lmpd ,(pth 'anl 'anl 'anl) (Lsyl sksFoundAll ,(pth 'anl 'anl 'anr)))))
					(let ((nat `(Lsyl (sksDropNat ,V ,V ,V-slot) ,(pth 'anr 'anl 'anr))))
						`(iand (iand
								(mEqTrd ,(pth 'anr 'anl 'anl) (mEqTrd (sylc pAddEq (La1i (mEqTr (mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq)) Tb10)) ,refl)
									(mEqTrd ,(sym `(sylc skqAddM (La1i pZeroNat) ,nat)) (Lsyl skqAdd0 (Lsyl pSuccNat ,nat)))))
								,(pth 'anr 'anl 'anr))
							(Lsyl anr anr))))))))
