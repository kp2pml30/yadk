# The text of the ELF at the start of a 2nd arm: the hole of the jump has its octets, and the other holes are still 0
(define-library (backend baseline proof refilled)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof filled) F) backend/baseline/proof/filled:)
		(prefix (only (backend baseline proof shapes) F) backend/baseline/proof/shapes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/refilled"))
		(import-unit F backend/baseline/proof/filled:F)
		(import-unit F backend/baseline/proof/shapes:F)
		(define str string-append)
		(define same '(La1i mEqId))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define given (str #"((bls_order A B C O S /\ blm_same (blr_hollow A O E) M N) /\ ((((mem_raw_loadRel M (pAdd O E) u8 W /\ pNat (pAdd O E)) /\ blh_empty M (pAdd O E)) /\ "
			#"(pAdd W X = T /\ blt_four V E X)) /\ (pNat E /\ mem_raw_loadRel N (pAdd O E) u8 T)))"))
		(define filling (str given #" /\ (blo_has V M O I (blo_and H E) /\ blo_alone H E)"))
		(theorem F blr_obNat ((V J U class)) "abs_ob V J U -> pNat U" (named 'anrl))
		(theorem F blr_filledText ((V M N A B C O S E W X T I H class) (bound h i j b set)) (str filling " -> blo_text V N O I H")
			(let ((nat-j (on 'anl 'anl 'anr 'anl 'anl)) (all (on 'anl 'anl 'anl 'anl)))
				`(!! iald j (!! iald b (exp (casesd
					(exp (exp (Lsyl (!! blr_holeOctet i) (iand ,all (iand (iand ,nat-j ,(on 'anl 'anr)) anr)))))
					(exp (exp (Lmpd
						(Lmpd anr (Lmpd (iand ,(on 'anl 'anl 'anr 'anl) (mtd ,(on 'anl 'anl 'anr 'anr) (exp (Lmpd (Lsyl (!! blo_holeAnd h) anr)
								(eord (La1i Lid) (exp (sylc absurd ,(on 'anl 'anl 'anl 'anr) anr)))))))
							(Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anr 'anl 'anl)))))
						(Lsyl (blr_otherOctet xSetS) (iand ,all (iand (iand ,nat-j (Lsyl blr_obNat anr)) (Lsyl blo_notIn ,(on 'anl 'anr))))))))))))))
		(theorem F blr_filledBlank ((V M N A B C O S E W X T I H class) (bound h j set)) (str filling " -> blo_blank N O I H")
			(let ((old `(Lmpd (iand anrl (Lsyl (!! blo_holeMore h) anrr)) (Lsyl (!! eal j) ,(on 'anl 'anr 'anl 'anr)))))
				`(!! iald j (exp (iand ,(fst old) (Lmpd ,(snd old) (Lsyl (blr_otherOctet (xSetN pZeroNat)) (iand ,(on 'anl 'anl) (iand (iand anrl (La1i pZeroNat))
					(Lsyl (!! blo_aloneOut h) (iand (iand ,(on 'anl 'anr 'anr) (iand ,(on 'anl 'anl 'anr 'anr 'anl) anrl)) anrr)))))))))))
		(theorem F pub blr_filledHas ((V M N A B C O S E W X T I H class)) (str filling " -> blo_has V N O I H") (named '(iand (!! blr_filledText h i j b) (!! blr_filledBlank h j))))

		# --What the hole needs, from the shapes
		(theorem F pub blr_holeEmpty ((M O H E class) (hE "xSet E")) "blr_blank M O (blo_and H E) -> blh_empty M (pAdd O E)"
			(named `(!! opsUse h (La1i hE) (!! iald j (exp
				(mpbid ,(congr 'congr_wcel (congr 'congr_pr (congr 'congr_pAdd (congr 'congr_pAdd same 'anlr) same) same) same)
					(Lmpd (iand (Lsyl (bi2i blo_andAt) (orrd anlr)) anr) (Lsyl (!! eal j) (Lsyl (!! eal h) anll)))))))))
		(theorem F blr_endsBefore ((I E H class)) #"((pNat I /\ pNat E) /\ ~ paLT E I) /\ (pNat H /\ ~ paLT I (pAdd H u4)) -> ~ paLT E (pAdd H u4)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub blr_holeAlone ((H K I E class)) #"blr_holes H K I /\ ((pNat I /\ pNat E) /\ ~ paLT E I) -> blo_alone H E"
			(let ((is '(Lsyl anl (Lmpd anr (Lsyl (!! eal h) anll)))))
				(named `(!! iald h (exp (iand ,(fst is) (orld (Lsyl blr_endsBefore (iand anlr ,is)))))))))
))
