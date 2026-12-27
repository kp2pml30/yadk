# The lifts of the rows of rank 2 that make a constant: `word`, `two` and `octets`, whose words are those of its record
(define-library (backend baseline proof lispslots)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-lt)
		(backend object proof tac)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof lifting) heads most)
		(only (backend baseline proof lisplifting) lisp-lift)
		(only (backend baseline proof lisprows) row-lift asks below ends places)
		(prefix (only (backend baseline proof lisprows) F) backend/baseline/proof/lisprows:)
		(prefix (only (backend baseline proof firsts) F) backend/baseline/proof/firsts:)
		(prefix (only (backend baseline proof byte-row) F) backend/baseline/proof/byte-row:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lispslots"))
		(import-unit F backend/baseline/proof/lisprows:F)
		(import-unit F backend/baseline/proof/firsts:F)
		(import-unit F backend/baseline/proof/byte-row:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define fields '(("Fn" . hFn) ("An" . hAn) ("Bv" . hBv) ("Cv" . hCv) ("Dv" . hDv) ("Vv" . hVv)))
		(define grows "(blr_lispGrows A)")
		(define (fits-text kt) (str "(pNat " kt #" /\ ~ paLT " most " " kt ")"))
		(define (slot op js) (asks op fields "E" (str "blr_splitsSlot Lo M A Un " js " Bc Sh Be Lv Cv Sl")))
		(define row-sets `(hM hA hIs hFn hAn hBv hCv hDv hVv hLv))

		(define word-items "(blr_wordItems Cv Vv Lv Is)")
		(define word-steps "(Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u4))))))")
		(theorem F bpl_stepsWord ((E class)) (str "pNat E -> " (fits-text word-steps)) (proof (by lia)))
		(define F
			(row-lift F 'bpl_liftWord "op-word" fields "E" "row-word" grows '() (str (below "Vv" "u80000000") #" /\ " (slot "op-word" word-items)) word-items "Y" word-steps
				'(La1i bpl_stepsWord) `(blr_wordRow ,@row-sets hY ,@ends)))

		(define two-items "(blr_twoItems Bv Cv Dv Vv Lv Is)")
		(define two-steps "(Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u1))))))))")
		(theorem F bpl_stepsTwo ((E class)) (str "pNat E -> " (fits-text two-steps)) (proof (by lia)))
		(define F
			(row-lift F 'bpl_liftTwo "op-two" fields "E" "row-two" grows '()
				(str #"((paLT Bv Cv /\ paLT Dv Cv) /\ " (below "Vv" "u10") #") /\ " (slot "op-two" two-items)) two-items "Y" two-steps
				'(La1i bpl_stepsTwo) `(blr_twoRow ,@row-sets hY ,@ends)))

		# --An item that `Dp` lets be only a record has its words outside of the arena, with nothing added to them
		(define words
			(str "((mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_list) u8 l /\\ mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_shift) u8 mz) /\\ "
				"blt_words M (blr_outside A S) (pAdd A blf_current) mz l mz E X)"))
		(define lift (lisp-lift "Dp" "Ev" "Eh" "Fi" "E" "Js" "Yn" "Rn" "Kt" "Bl"))
		(define F
			(add-theorem F 'bpl_ownLift `((,@heads Fi E X Is Y Un Js Yn P L R N Rn Kt Bl class) (b set) (bound l p q set))
				(str #"(blr_onlyFirst Dp Fi /\ ~ E = mz) /\ A. l (" words " -> " lift ") -> " lift)
				(let* ((now (λ steps (apply on (cons 'anr (cons 'anl steps))))) (all (now 'anl 'anr)) (order (core-of (pth all 'anl 'anl 'anl) 'order)))
					(named `(Lsyl blr_liftIn (exp (Lsyl blr_liftOut (iand (Lsyl (!! eex l Lid) (Lmpd
						(Lmpd (Lsyl (!! blr_firstOuter p q) (iand ,(now 'anr 'anl 'anl) (iand (iand ,(now 'anl 'anl 'anr 'anl 'anr) ,(on 'anl 'anl 'anl)) (Lsyl bls_natA ,order))))
							(eord (exp (sylc absurd ,(on 'anl 'anl 'anl 'anr) anr)) (exp anr)))
						(Lsyl (!! exim l) ,(on 'anl 'anr)))) anr))))))))

		(define octets-items "(blr_octetsItems Cv Vv Lv E X Is)")
		(define octets-steps "(pAdd (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2))))) (pAdd (pMul (Tb1 (Tb1 u2)) Rv) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4))))))))")
		(theorem F bpl_stepsOctets ((E Rv class)) (str #"(pNat Rv /\ paLT Rv u8) /\ pNat E -> " (fits-text octets-steps)) (proof (by lia :cert (#false ((0 11))))))
		(theorem F bpl_oneMore ((E Hv class)) #"pNat Hv /\ E = pAdd u1 Hv -> ~ E = mz" (proof (by lia :cert (gt ((0 -1))))))
		(define octets-op (offset "blc_op-octets"))
		(define item-set (apply pS (map cdr fields)))
		(theorem F bpl_octetsFirst ((A R class) (hR "xSet R")) "blr_onlyFirst (blr_lispPlaces A) (pr blc_op_octets R)"
			(named `(ax_mp (ax_mp (iani ,(le (offset "blc_op-program") octets-op) ,(bkM-lt octets-op (offset "blc_op-fill"))) (blr_recordOf ,(num octets-op) hR))
				(blr_recordFirst ,(num octets-op) hR ,(le (offset "blc_up") octets-op)))))
		(define nums (on 'anl 'anl))
		(define F
			(row-lift F 'bpl_liftOctets "op-octets" fields "E" "row-octets" grows '(l p q0)
				(str #"(((pNat Hv /\ (pNat Rv /\ paLT Rv u8)) /\ (paLT Vv u8000000 /\ (Vv = pAdd (pMul u8 Hv) Rv /\ E = pAdd u1 Hv))) /\ "
					#"(pr Hv Wv e. X /\ (pNat Wv /\ paLT Wv (pow2 (pMul u8 Rv))))) /\ " (slot "op-octets" octets-items))
				octets-items "Y" octets-steps `(exp (Lsyl bpl_stepsOctets (iand ,(pth nums 'anl 'anl 'anr) anr)))
				`(Lsyl (!! bpl_ownLift l p q0) (iand
					(iand (La1i (bpl_octetsFirst ,item-set))
						(Lsyl bpl_oneMore (iand ,(pth nums 'anl 'anl) ,(pth nums 'anr 'anr 'anr))))
					(!! iald l (exp (Lsyl (blr_octetsRow ,@row-sets hE hX xSetS hHv hWv hY ,@ends)
						(iand (iand ,(on 'anl 'anl 'anl) (iand anr ,(on 'anl 'anl 'anr))) ,(on 'anl 'anr)))))))))
	))
