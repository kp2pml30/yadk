# The blocks of 2 lists behind each other
(define-library (frontend lisp lower proof append)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) refl sym tr fst snd open downs)
		(only (frontend sx baseline proof tac) named with-sets up)
		(only (frontend sx baseline proof queue-calls) calls)
		(only (frontend sx baseline proof queue-lists) by-list equal-of step-in all-in)
		(only (frontend lisp lower proof code) runtime-code)
		(only (frontend lisp lower proof blocks) shared-blocks platform-blocks)
		(prefix (only (frontend lisp lower proof blocks) F) frontend/lisp/lower/proof/blocks:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/append"))
		(import-unit F frontend/lisp/lower/proof/blocks:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)

		(define any '(La1i xSetS))
		(define cons-facts '((sx_sized (sx_Cons A X)) (ws_isSet A) (ws_isSet X)))
		(generate F (λ (env mutation)
			(calls env '()
				`((lzaAppN (B) ((sx_sized (sx_Nil)) (ws_isSet B)) (list_append (sx_Nil) B))
					(lzaAppC (A X B) (,@cons-facts (ws_isSet B)) (list_append (sx_Cons A X) B))
					(lzaLenN () ((sx_sized (sx_Nil))) (list_len (sx_Nil)))
					(lzaLenC (A X) ,cons-facts (list_len (sx_Cons A X)))))))

		# -- The blocks in front

		(theorem F lzaNumberC ((M N J V class)) #"N = J -> (skv_is M N V <-> skv_is M J V)" (proof (by congr)))
		(def F local lzaMoves ((M N class) (g set) (dummy y set)) wff #"A. y (skv_is M y g -> skv_is N y g)")
		(theorem F lzaMovesC ((M N O P class) (g set)) #"M = O /\ N = P -> (lzaMoves M N g <-> lzaMoves O P g)" (proof (by congr)))
		(theorem F lzaMovesAt ((M N class) (g n set) (bound y set)) #"lzaMoves M N g -> skv_is M n g -> skv_is N n g"
			`(ax_mp xSetS (!! eex y (exp (mpbid (Lsyl (imeqd lzaNumberC lzaNumberC) anl) (Lsyl (!! eal y) anr))))))
		(theorem F lzaDown ((M W V class) (y j set)) #"y = ms j /\ skv_is (sxd_cons W M) y V -> skv_is M j V"
			`(!! skvI n w ,any (Lsyl skv_set anr)
				(bitrd (Lsyl skrElL (Lsyl xEq1 anr)) (bitrd (Lsyl bicom (Lsyl skvConsUp (Lsyl anl anl))) (Lsyl skvAt (Lsyl anr anl))))))
		(theorem F lzaMovesCons ((M N W class) (g set)) #"lzaMoves M N g -> lzaMoves (sxd_cons W M) (sxd_cons W N) g"
			(let ((is (λ (n v p) `(Lmpd ,p (Lsyl skv_isEq (iand (iand ,refl ,n) ,v))))))
				`(!! iald u (exp ,(open '(Lsyl (bi1i (!! sxd_consAt j)) (Lsyl skv_val anr))
					(list '() (is (sym (fst 'anr)) (sym (snd 'anr)) `(Lsyl skv_cons0 (sylc sxb_setEq ,(snd 'anr) ,any))))
					(list '(j) (is (sym (fst 'anr)) refl
						`(Lsyl skv_consS (Lmpd (Lsyl lzaDown (iand ,(fst 'anr) ,(downs 1 'anr))) (Lsyl (!! lzaMovesAt y) ,(downs 1 'anl)))))))))))

		(define block '(Lsyl sx_isOBlock_elE (Lsyl anl anl)))
		(define rest '(Lsyl anr anl))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define nil-set '(La1i (ax_mp sx_isList_Nil (ax_mp sxt_OBlockSized sx_isListSized))))
		# in a step with B in the context, D facts further than X and L: what `Cons X L` is, with B and without
		(define (consed d) `(iand (iand (Lsyl (ax_mp sxt_OBlockSized sx_isListSized) (sylc sx_isList_Cons ,(downs d '(Lsyl anl anl)) ,(downs d rest)))
			,(downs d '(Lsyl sxx_elSet (Lsyl anl anl)))) ,(set-of (downs d rest))))
		(define (decoded d l) `(sylc yod_progCons ,(downs d block) ,l))
		(define (appended d b)
			(tr `(Lsyl sxb_spEq (Lsyl lzaAppC (iand ,(consed d) ,(set-of b)))) (decoded d `(sxn_syl3 list_appendTy ,(downs d rest) ,b (La1i sxt_OBlockSized)))))

		(define (p-left x) (str "sx_isList sxt_OBlock B -> lzaMoves (yod_prog " x ") (yod_prog (list_append " x " B)) g"))
		(theorem F lzaLeftC ((B X Y class) (g set)) (equal-of p-left) (proof (by congr)))
		(theorem F lzaLeftZ ((B class) (g set)) (p-left "sx_Nil")
			'(!! iald u (exp (Lsyl xNone (iand (La1i yod_progNil) (Lsyl skv_val anr))))))
		(theorem F lzaLeftS ((B X L class) (g set)) (step-in "sxt_OBlock" p-left)
			`(exp (mpbird (Lsyl lzaMovesC (iand ,(decoded 1 (downs 1 rest)) ,(appended 1 'anr))) (Lsyl lzaMovesCons (Lmpd anr (Lsyl anr anl))))))
		(theorem F lzaLeft ((B X class) (g set)) (all-in "sxt_OBlock" p-left) (by-list 'lzaLeftC 'lzaLeftZ 'lzaLeftS))
		(theorem F lzaLeftAt ((A B class) (n g set))
			#"(sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ skv_is (yod_prog A) n g -> skv_is (yod_prog (list_append A B)) n g"
			'(Lmpd anr (Lsyl (!! lzaMovesAt y) (Lmpd (Lsyl anr anl) (Lsyl lzaLeft (Lsyl anl anl))))))
		(theorem F pub lz_progLeft ((A B N V class))
			#"(sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ skv_is (yod_prog A) N V -> skv_is (yod_prog (list_append A B)) N V"
			(named (with-sets '((q1 (Lsyl skv_name anr)) (q2 (Lsyl skv_set anr))) (λ (d lf rl eq)
				(lf '(skv_is (yod_prog (list_append A B)) q1 q2)
					`(Lsyl lzaLeftAt (iand (Lsyl anl ,(up d)) ,(rl '(skv_is (yod_prog A) q1 q2) `(Lsyl anr ,(up d))))))))))

		# -- The blocks behind

		(theorem F lzaAdd0 ((A class)) #"pNat A -> pAdd mz A = A" (proof (by lia)))
		(theorem F lzaAddS ((A B class)) #"pNat A -> pNat B -> pAdd (ms A) B = ms (pAdd A B)" (proof (by lia)))
		(define (p-right x)
			(str "sx_isList sxt_OBlock B /\\ (pNat N /\\ skv_is (yod_prog B) N V) -> skv_is (yod_prog (list_append " x " B)) (pAdd (natv (list_len " x ")) N) V"))
		(theorem F lzaRightC ((B N V X Y class)) (equal-of p-right) (proof (by congr)))
		(theorem F lzaRightZ ((B N V class)) (p-right "sx_Nil")
			`(Lmpd ,(snd 'anr) (Lsyl skv_isEq (iand (iand ,(sym `(Lsyl sxb_spEq (Lsyl lzaAppN (iand ,nil-set ,(set-of 'anl)))))
				,(sym (tr `(sylc pAddEq ,(tr `(Lsyl natvEq (Lsyl lzaLenN ,nil-set)) '(La1i natv_Z)) ,refl) `(Lsyl lzaAdd0 ,(fst 'anr))))) ,refl))))
		(theorem F lzaRightS ((B N V X L class)) (step-in "sxt_OBlock" p-right)
			(let ((len `(sylc list_lenTy ,(downs 1 rest) (La1i sxt_OBlockSized))))
				`(exp (Lmpd (Lsyl skv_consS (Lmpd anr (Lsyl anr anl))) (Lsyl skv_isEq (iand (iand ,(sym (appended 1 '(Lsyl anl anr)))
					,(sym (tr `(sylc pAddEq ,(tr `(Lsyl natvEq (Lsyl lzaLenC ,(consed 1))) `(Lsyl sxa_incV ,len)) ,refl)
						`(sylc lzaAddS (Lsyl natvNat ,len) ,(fst '(Lsyl anr anr)))))) ,refl))))))
		(theorem F lzaRight ((B N V X class)) (all-in "sxt_OBlock" p-right) (by-list 'lzaRightC 'lzaRightZ 'lzaRightS))
		(theorem F pub lz_progRight ((A B N V class))
			#"(sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ (pNat N /\ skv_is (yod_prog B) N V) -> skv_is (yod_prog (list_append A B)) (pAdd (natv (list_len A)) N) V"
			'(Lmpd (iand (Lsyl anr anl) anr) (Lsyl lzaRight (Lsyl anl anl))))
		(define (all-left ns)
			(foldr (λ (p q) (if q `(iand ,p ,q) p)) #false
				(map (λ (n) `(Lsyl lz_progLeft (iand anl (Lsyl ,(string->symbol (str "lzHas_" n)) anr)))) ns)))
		(theorem F pub lz_runtimeLeft ((A B class))
			#"(sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ lz_hasRuntime (yod_prog A) -> lz_hasRuntime (yod_prog (list_append A B))"
			(all-left (shared-blocks (length runtime-code))))
		(theorem F pub lz_linuxLeft ((A B class))
			#"(sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ lz_hasLinux (yod_prog A) -> lz_hasLinux (yod_prog (list_append A B))"
			(all-left platform-blocks))
))
