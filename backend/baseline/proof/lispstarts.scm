# The lifts of the rows of rank 2 that set the names anew, `program`, `body` and `rest`, whatever they were, and of `enter`, which leaves them
(define-library (backend baseline proof lispstarts)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof lisprows) row-lift asks below ends)
		(prefix (only (backend baseline proof lisprows) F) backend/baseline/proof/lisprows:)
		(prefix (only (backend baseline proof open-wholes) F) backend/baseline/proof/open-wholes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lispstarts"))
		(import-unit F backend/baseline/proof/lisprows:F)
		(import-unit F backend/baseline/proof/open-wholes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define fields '(("Fn" . hFn) ("An" . hAn) ("Bv" . hBv) ("Cv" . hCv) ("Dv" . hDv) ("Vv" . hVv)))
		(define later "(blr_later A)")
		(define slots (number-text (expt 2 27)))
		(define (anys n) (str "(blr_anyTypes (ms (ms " n ")))"))
		(define (made n) (str "(yb_set Y blr_lispKey (pr " n " " (anys n) "))"))
		(define (fits-text kt) (str "(pNat " kt #" /\ ~ paLT (pAdd (pMul u80 E) u400) " kt ")"))
		(define block "(blt_with (blt_put blc_any_block mz mz Bv mz mz mz) (Tb1 u1) (blr_anyTypes (Tb1 u1)))")
		# that a body starts with the names N, for whatever they were: MACHINE has (what the row wants /\ (the names /\ (there is room /\ they start with 2 of any type)))
		(define (begins n-set nat-n room-n machine)
			`(Lsyl (blr_liftBegins hM hY ,n-set blr_anySet) (iand
				(Lsyl (!! blr_freshEachOf n x) (!! iald n (!! iald x (exp ,machine))))
				(iand ,room-n (Lsyl blz_lowsAny ,nat-n)))))
		(define any-now (on 'anr 'anr 'anr))
		(define (few k) (list (num k) `(La1i ,(bkM-nat k)) `(Lsyl blz_roomFew (La1i (iani ,(bkM-nat k) ,(bkM-lt k 3))))))
		(define (steps-of F name classes given text proof) (add-theorem F name `((,@classes class)) (str given " -> " (fits-text text)) `(:steps ,proof)))

		(define body-items (str "(pr " block " (pr (blt_with (blt_put blc_any_to_any mz u4 u1 mz mz mz) mz mz) Is))"))
		(define body-steps "(Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))")
		(define F (steps-of F 'bpl_stepsBody '(E) "pNat E" body-steps '(by lia)))
		(define F
			(row-lift F 'bpl_liftBody "op-body" fields "E" "row-body" later '(n x) (asks "op-body" fields "E" (str "blr_namesOn Lo M A Un " body-items " u2 " (anys "u2") " Bc"))
				body-items (made "u2") body-steps '(La1i bpl_stepsBody)
				(apply begins (append (few 2)
					(list `(Lsyl (blr_bodyStarts hM hA hIs xSetS xSetS hBv hBc hFn hAn hCv hDv hVv ,@ends) (iand ,any-now anl)))))))

		# `Nv` names, and `Nm` words to load, which is 1 less
		(define rest-items (str "(pr " block " (pr (blt_with (blt_put blc_op_load_names mz mz mz mz (pAdd (Tb1 u1) Nv) u1) Nm (blr_namesFrom Nm mz)) Is))"))
		(define rest-steps "(pAdd (Tb0 (Tb1 u2)) (pAdd (pMul (Tb1 (Tb0 (Tb0 (Tb1 u2)))) E) (pAdd (Tb1 (Tb1 (Tb1 u1))) (pAdd (pMul u10 Nv) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u2)))))))))")
		(define nats #"(pNat Nv /\ pNat E)")
		(define F (steps-of F 'bpl_stepsRest '(E Nv) (str nats #" /\ Nv = pAdd E (Tb1 u1)") rest-steps '(by lia :cert (#false ((0 16))))))
		(define rest-given
			(str "(" nats #" /\ ((paLT E " (number-text (- (offset "blc_names") 13)) #" /\ (Nv = pAdd E (Tb1 u1) /\ (pNat Nm /\ pAdd Nm u1 = Nv))) /\ blr_zeros X)) /\ "
				(asks "op-rest" fields "E" (str "blr_namesOn Lo M A Un " rest-items " Nv " (anys "Nv") " Bc"))))
		(define sum-is (on 'anl 'anr 'anl 'anr 'anl))
		(define F
			(row-lift F 'bpl_liftRest "op-rest" fields "E" "row-rest" later '(n x) rest-given rest-items (made "Nv") rest-steps
				`(a1d (Lsyl bpl_stepsRest (iand ,(on 'anl 'anl) ,sum-is)))
				(begins 'hNv (on 'anl 'anl 'anl) `(Lsyl blz_roomRest (iand ,(on 'anl 'anl) (iand ,(on 'anl 'anr 'anl 'anl) ,sum-is)))
					`(Lsyl (blr_restStarts hM hA hIs xSetS xSetS hBv hNv hNm hBc hE hX hFn hAn hCv hDv hVv ,@ends)
						(iand (iand ,any-now ,(on 'anl 'anl 'anr)) ,(on 'anl 'anr))))))

		(define program-items "(blr_programItems Bv Vv Lv Is)")
		(define program-steps "(Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u8)))))")
		(define F (steps-of F 'bpl_stepsProgram '(E) "pNat E" program-steps '(by lia)))
		(define F
			(row-lift F 'bpl_liftProgram "op-program" fields "E" "row-program" later '(n x)
				(str "(" (below "Vv" slots) #" /\ ~ paLT Vv " (number-text 10) #") /\ " (asks "op-program" fields "E" (str "blr_splitsRun Lo M A Un " program-items " Bc Sh Be Lv Vv")))
				program-items (made "mz") program-steps '(La1i bpl_stepsProgram)
				(apply begins (append (few 0)
					(list `(Lsyl (blr_programStarts hM hA hIs xSetS xSetS hBv hVv hLv hFn hAn hCv hDv ,@ends) (iand (iand ,any-now ,(on 'anl 'anl)) ,(on 'anl 'anr))))))))

		(define enter-items "(blr_enterItems Bv Is)")
		(define enter-steps "(Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u2)))))")
		(define F (steps-of F 'bpl_stepsEnter '(E) "pNat E" enter-steps '(by lia)))
		(define F
			(row-lift F 'bpl_liftEnter "op-enter" fields "E" "row-enter" "(blr_lispGrows A)" '(n x m k z)
				(asks "op-enter" fields "E" (str "blr_entersAny Lo M A Un " enter-items " Bc Sl")) enter-items "Y" enter-steps '(La1i bpl_stepsEnter)
				`(Lsyl (blr_liftStays hM hY) (Lsyl (!! blr_liftEachOf n x) (!! iald n (!! iald x (exp
					(Lsyl (blr_enterStarts hM hA hIs xSetS xSetS hBv hBc hFn hAn hCv hDv hVv ,@ends) (iand
						(iand (Lsyl (Lsyl anl (Lsyl anr (Lsyl blm_loadBits anl))) ,(on 'anr 'anl)) ,(on 'anr 'anr 'anl))
						(exp (Lsyl (!! blr_entersGoes m k z) (iand (Lmpd anr ,(on 'anl 'anl)) ,(on 'anl 'anr 'anl)))))))))))))
	))
