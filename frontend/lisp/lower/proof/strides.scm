# The steps with which the program makes its constants
(define-library (frontend lisp lower proof strides)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY set-of-body)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof blocks) block-of)
		(prefix (only (frontend lisp lower proof begun) F) frontend/lisp/lower/proof/begun:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/strides"))
		(import-unit F frontend/lisp/lower/proof/begun:F)
		(define V 'xSetS)
		(def F lz_makeNew ((R N L class)) class
			(flat #"yb_let (Tb1 u1) (yb_const u40 R) (yb_let u4 (yb_const u40 N)
				(yo_new (Tb1 u1) u4 L (sxd_from1 (sxd_from1 (sxd_cons u2 mz))) u1 (sxd_from1 mz)))"))
		(def F lz_place ((A I Y J class)) class #"yb_let (Tb1 u1) (yb_const u40 I) (yb_do (yo_writeSlot A (Tb1 u1) Y) J)")
		(def F lz_take ((I J class)) class #"yb_let (Tb1 u1) (yb_const u40 I) (yb_let u4 (yo_readSlot u2 (Tb1 u1)) J)")
		(def F lz_anys2 () class #"sxd_from1 (sxd_cons yo_any (sxd_cons yo_any mz))")

		(define (number n) (pS (num 0) (num 0) (num 64) n))
		(define (const-of p) `(iand (Lsyl (skv_opConst ,(num 64)) (iand anr ,p)) (La1i (xPairNe ,BV64))))
		(define (set-of env n v) `(ax_mp (iani ,env (iani ,(num n) ,v)) skvSetSet))
		(define (word v) (pS BV64 v))
		(define (past n k p) `(Lsyl skv_there (iand (La1i ,(ne n k)) ,p)))
		(define (here n v) `(La1i (ax_mp (iani ,(num n) ,v) skv_here)))
		(define (as-f f-set go) `(!! opsUse f (La1i ,f-set) ,go))
		(define (run p) `(mpbird (Lsyl lzRunSame (iand (opsSym ,(at 2 1)) (opsSym anr))) ,p))

		(theorem F lzyThree () #"~ paLT (Tb1 u1) (lz_free mz)" (proof (by lia)))
		(theorem F lzyFour () #"~ paLT u4 (lz_free mz)" (proof (by lia)))
		(define three '(ax_mp (iani pZeroNat lzyThree) lz_carriesSet))
		(define four '(ax_mp (iani pZeroNat lzyFour) lz_carriesSet))
		(theorem F lzyBoth ((G A B class)) #"lz_carries G (yb_set (yb_set G (Tb1 u1) A) u4 B) mz" `(ax_mp (iani ,three ,four) lz_carriesTrans))

		# -- A new object

		(define args "(sxd_from1 (sxd_from1 (sxd_cons u2 mz)))")
		(define env "(sxd_from1 (sxd_cons (pr yo_any (yo_ofObj O)) (sxd_cons W mz)))")
		(theorem F lzyEnv ((G O W class)) (str "skv_is G u2 W -> yo_newArgs G " args " O = " env)
			`(mEqTrd (La1i skv_newArgs) (Lsyl sxd_from1Eq (sylc sxd_consEq ,refl (mEqTrd skv_argsCons (sylc sxd_consEq ,refl (La1i skv_argsNil)))))))
		(theorem F lzyTypes ((G O Z class) (hO #"xSet (yo_ofObj O)") (hZ #"xSet Z")) (str "skv_is G u2 (pr yo_any Z) -> yb_types (yo_newArgs G " args " O) = lz_anys2")
			(let ((one (λ (h rest) `(Teqtr (ax_mp (iani ,ANY ,h) skv_typesCons) (ax_mp ,rest (ax_mp mEqId sxd_consEq))))))
				`(mEqTrd (Lsyl skxTypesC lzyEnv) (La1i (Teqtr skv_typesFrom (ax_mp ,(one 'hO (one 'hZ 'skv_typesNil)) sxd_from1Eq))))))
		(theorem F lzyOne ((O W class) (hO #"xSet (yo_ofObj O)")) (str "skv_is " env " u1 (pr yo_any (yo_ofObj O))")
			`(mpbi (ax_mp skxOne lzNameC) (ax_mp (ax_mp (xSetP ,ANY hO) skv_cons0) skv_from1)))
		(theorem F lzyTwo ((O W class) (hW #"xSet W")) (str "skv_is " env " u2 W")
			'(mpbi (ax_mp skxTwo lzNameC) (ax_mp (ax_mp (ax_mp hW skv_cons0) skv_consS) skv_from1)))
		(theorem F lzySome ((R N class)) #"~ N = mz -> ~ (R = mz /\ N = mz)" '(ax_mp anr con3))
		(theorem F lzyMade ((H R N G class) (o set)) #"yo_makes H R N o G /\ ((yb_bits u40 R /\ yb_bits u40 N) /\ ~ N = mz) -> lz_makingOf H G R N (lz_empty R) (seq_rep mz N) o"
			(let ((some '(Lsyl lzySome (Lsyl anr anr))))
				`(iand (Lsyl lz_newMade (iand anl ,some))
					(Lsyl skv_made (iand anl (iand ,some (iand ,(pth 'anr 'anl 'anl 'anr 'anl) ,(pth 'anr 'anl 'anr 'anr 'anl))))))))
		(theorem F pub lz_makeNewRun ((Q wff) (I T P X H M G R N L J Z B class) (bound o i f set) (hG #"xSet G") (hR #"xSet R") (hN #"xSet N")
				(hL #"xSet L") (hJ #"xSet J") (hZ #"xSet Z")
				(is #"Q -> skv_is G u2 (pr yo_any Z) /\ ((yb_bits u40 R /\ yb_bits u40 N) /\ ~ N = mz)")
				(at #"Q -> skv_is P L (pr lz_anys2 J) /\ skv_is P u1 (pr (sxd_from1 mz) lzb_1)")
				(go #"Q /\ (lz_makingOf H i R N (lz_empty R) (seq_rep mz N) o /\ (skv_is f u1 (pr yo_any (yo_ofObj o)) /\ skv_is f u2 (pr yo_any Z))) -> skr_run I T P X i M f J B")
				(no #"Q -> skr_run I T P X H M (sxd_from1 mz) lzb_1 B"))
			#"Q -> skr_run I T P X H M G (lz_makeNew R N L) B"
			(let* ((none `(skxFromSet ,(num 0))) (args `(skxFromSet (skxFromSet (skxConsSet ,(num 2) ,(num 0)))))
					(make (pS (num 12) (num 3) (num 4) (pS 'hL args) (num 1) none)) (env2 (set-of (set-of 'hG 3 (word 'hR)) 4 (word 'hN)))
					(bits (λ (side) `(Lsyl ,(pth 'anr 'anl side) (Lsyl is anl)))) (rt (λ (d) (past 2 4 (past 2 3 `(Lsyl anl (Lsyl is ,(up d)))))))
					(there (λ (p) `(mpbird (Lsyl lzIsC (mEqTrd anr (Lsyl lzyEnv ,(rt 3)))) (La1i ,p)))))
				`(skr_sets
					(skr_let ,(num 3) ,(number 'hR) ,(pS (num 5) (num 4) (number 'hN) make) ,(const-of (bits 'anl))
						(skr_let ,(num 4) ,(number 'hN) ,make ,(const-of (bits 'anr))
							(!! skr_new o i ,(num 3) ,(num 4) hL ,args ,(num 1) ,none hR hN (skxFromSet (skxConsSet ,ANY (skxConsSet ,ANY ,(num 0)))) hJ ,none
								,(set-of-body (cadr (block-of 1)))
								(iand ,(past 3 4 (here 3 (word 'hR))) ,(here 4 (word 'hN)))
								(iand (Lsyl skv_okFrom (Lsyl skv_okFrom (Lsyl skv_okCons (iand ,(rt 1) (La1i skv_okNil))))) (La1i (!! skv_noOne o)))
								(Lsyl (lzyTypes (xSetP ,(num 1) ,(num 0)) hZ) ,(rt 1))
								(Lsyl anl (Lsyl at anl))
								(La1i (ax_mp skv_okNil skv_okFrom)) (La1i (Teqtr (skxTypesI skxNoArgs) skxNoTypes)) (Lsyl anr (Lsyl at anl))
								,(as-f `(ax_mp ,env2 (!! skrNewArgsC g0 a0 ,args ,V))
									`(mpbid (Lsyl skxEnvC anr) (Lsyl go (iand ,(up 3) (iand
										(Lsyl lzyMade (iand ,(at 2 1) (Lsyl anr (Lsyl is ,(up 3)))))
										(iand ,(there `(lzyOne (xSetP ,(num 1) ,V))) ,(there `(lzyTwo (xSetP ,ANY hZ)))))))))
								(mpbird (La1i (ax_mp skxNoArgs skxEnvC)) (Lsyl no ,(up 2)))))))))

		# -- A slot is written, or read

		(define sets-of (pth 'anl 'anr 'anl))
		(theorem F lzyMakingSet ((K H R N S D U E class) (o set))
			#"lz_makingOf K H R N S D o /\ (xSet U /\ xSet E) -> lz_makingOf K (yb_set H o (yo_object yo_refKind R N U E)) R N U E o"
			(let ((o-set `(Lsyl abpD_natSet ,(pth 'anl 'anl 'anr))))
				`(iand (iand (Lsyl lz_newSet ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr))
					(iand (iand ,o-set (iand ,(pth 'anl 'anr 'anl 'anr 'anl) anr)) (Lsyl skv_here (iand ,o-set (Lsyl lzObjectSet ,(pth 'anr 'anr))))))))
		(theorem F lzyMakingC ((K H G R N S D class) (o set)) #"H = G -> (lz_makingOf K H R N S D o <-> lz_makingOf K G R N S D o)" (proof (by congr)))
		(theorem F pub lz_placeRun ((Q wff) (I T P X K H M G R N S D A V Y Z J B class) (o set) (bound h f set) (hG #"xSet G") (hA #"xSet A") (hV #"xSet V")
				(hY #"xSet Y") (hZ #"xSet Z") (hJ #"xSet J")
				(is #"Q -> (skv_is G A (pr yo_any (yo_ofObj o)) /\ lz_makingOf K H R N S D o) /\ ((yb_bits u40 V /\ paLT V R) /\ (skv_is G Y (pr yo_any Z) /\ (~ Y = Tb1 u1 /\ ~ A = Tb1 u1)))")
				(go #"Q /\ (lz_makingOf K h R N (yb_set S V Z) D o /\ lz_carries G f mz) -> skr_run I T P X h M f J B"))
			#"Q -> skr_run I T P X H M G (lz_place A V Y J) B"
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (store (pS (num 10) (num 7) 'hA (num 3) 'hY)) (v (word 'hV))
					(set-of-obj (λ (d side) (apply base (cons d (append '(anl anr anr anl anr anr) (list side)))))))
				`(skr_sets
					(skr_let ,(num 3) ,(number 'hV) ,(pS (num 6) store 'hJ) ,(const-of (base 1 'anr 'anl 'anl))
						(skr_do ,store hJ
							(Lsyl (skv_opWriteSlot hA ,(num 3) hY)
								(iand anr (iand
									(iand
										(iand (Lsyl skv_there (iand ,(base 1 'anr 'anr 'anr 'anr) ,(base 1 'anl 'anl))) ,(base 1 'anl 'anr 'anr))
										(iand (iand ,(here 3 v) ,(base 1 'anr 'anl 'anr)) (Lsyl skv_there (iand ,(base 1 'anr 'anr 'anr 'anl) ,(base 1 'anr 'anr 'anl)))))
									(La1i (iani hV hZ)))))
							(!! opsUse h (Lsyl skvSetSet (iand ,(fst 'anr) (iand (La1i ,V) (Lsyl lzObjectSet ,(set-of-obj 1 'anr)))))
								,(as-f (set-of 'hG 3 v) (run
									`(Lsyl go (iand ,(up 3) (iand
										(mpbird (Lsyl lzyMakingC ,(at 2 1))
											(Lsyl lzyMakingSet (iand ,(base 3 'anl 'anr) (iand (Lsyl skvSetSet (iand ,(set-of-obj 3 'anl) (La1i (iani hV hZ)))) ,(set-of-obj 3 'anr)))))
										(mpbird (Lsyl lzCarriesC anr) (La1i ,three)))))))))))))
		(theorem F pub lz_takeRun ((Q wff) (I T P X H M G R N S D O V Z J B class) (bound f set) (hG #"xSet G") (hV #"xSet V") (hZ #"xSet Z") (hJ #"xSet J")
				(is #"Q -> (skv_is G u2 (pr yo_any (yo_ofObj O)) /\ skv_obj H O R N S D) /\ ((yb_bits u40 V /\ paLT V R) /\ skv_is S V Z)")
				(go #"Q /\ (lz_carries G f mz /\ skv_is f u4 (pr yo_any Z)) -> skr_run I T P X H M f J B"))
			#"Q -> skr_run I T P X H M G (lz_take V J) B"
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (read (pS (num 10) (num 6) (num 2) (num 3))) (v (word 'hV)))
				`(skr_sets
					(skr_let ,(num 3) ,(number 'hV) ,(pS (num 5) (num 4) read 'hJ) ,(const-of (base 1 'anr 'anl 'anl))
						(skr_let ,(num 4) ,read hJ
							(iand (Lsyl (skv_opReadSlot ,(num 2) ,(num 3))
									(iand anr (iand (iand ,(past 2 3 (base 1 'anl 'anl)) ,(base 1 'anl 'anr))
										(iand (iand ,(here 3 v) ,(base 1 'anr 'anl 'anr)) (iand (La1i hV) ,(base 1 'anr 'anr))))))
								(La1i (xPairNe ,ANY)))
							,(as-f (set-of (set-of 'hG 3 v) 4 (pS ANY 'hZ))
								`(mpbird (Lsyl lzRunSame (iand ,refl (opsSym anr))) (Lsyl go (iand ,(up 2) (iand
									(mpbird (Lsyl lzCarriesC anr) (La1i lzyBoth))
									(mpbird (Lsyl lzIsC1 anr) ,(here 4 (pS ANY 'hZ)))))))))))))
		))
