# The words of a target's other arguments stay as they were
(define-library (backend collector proof others)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof rooted) F) backend/collector/proof/rooted:)
		(prefix (only (backend collector proof outside) F) backend/collector/proof/outside:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/others"))
		(import-unit F backend/collector/proof/rooted:F)
		(import-unit F backend/collector/proof/outside:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))

		(theorem F cgr_insideAt ((O T K Q Y class) (bound j t x set))
			#"cgr_inside O T K Q Y -> (pr j t e. T /\ t e. cgr_notAny) /\ pr j x e. K -> obl_within (pAdd O (pMul u8 x)) u8 Q Y" (named (inst '(j t x))))
		(theorem F cgr_withinThen_ ((A K Q Y B M class))
			#"(((pNat A /\ pNat K) /\ (~ paLT A Q /\ ~ paLT (pAdd Q Y) (pAdd A K))) /\ ((pNat Q /\ pNat Y) /\ (~ paLT Q B /\ ~ paLT (pAdd B M) (pAdd Q Y)))) /\ (pNat B /\ pNat M) -> (pNat A /\ pNat K) /\ (~ paLT A B /\ ~ paLT (pAdd B M) (pAdd A K))"
			(proof (by lia :cert (#false (((2 1) (0 1)) ((1 1) (3 1)))))))
		(theorem F cgr_withinThen ((A K Q Y B M class)) #"(obl_within A K Q Y /\ obl_within Q Y B M) /\ (pNat B /\ pNat M) -> obl_within A K B M" 'cgr_withinThen_)
		(theorem F cgr_withinClear ((A K Q Y B M class))
			#"((pNat Q /\ pNat Y) /\ (pNat B /\ pNat M)) /\ (obl_within A K Q Y /\ obl_clear Q Y B M) -> obl_clear B M A K"
			(mps 'obl_clearIn '(iand (Lsyl anr anl) (Lsyl anl anl)) '(Lsyl obl_withinAll (Lsyl anr anl)) 'anrl '(Lsyl obl_clearSym anrr)))

		# all words at once: KEEP takes a word at the place of 1 other from the old memory to the new one, where WITHIN is a proof that it is inside
		(define (g . path) (apply pth (append '(anl anl) path)))
		(define (words keep)
			(named `(exp ,(all '(j t x a b) `(exp ,(keep
				(mps '(!! cgr_insideAt j t x) (g 'anr 'anl 'anl) `(iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anl)))
				(mps '(!! cgr_filedAt j t x a b) 'anlr 'anr)))))))

		(theorem F pub cgr_othersKept ((M W B O P T E D N X S K H Q Y class) (u w set))
			(str #"((cgm_both M W O P T E D N u w /\ cgm_sides B O P T E) /\ (pNat D /\ pNat N)) /\ ((cgr_inside X S K Q Y /\ (pNat Q /\ pNat Y)) /\ (obl_within Q Y B u10000 /\ obl_clear Q Y D N)) -> "
				"cgr_filed W X cgr_notAny S K H -> cgr_filed w X cgr_notAny S K H")
			(let ((sides (λ path (apply g (append '(anl anl anr) path)))))
				(words (λ (within word) (mps 'cgu_keptWord
					`(iand (iand ,(g 'anl 'anl 'anl 'anr) (iand (iand ,(sides 'anl 'anl 'anr) ,(sides 'anl 'anr)) ,(g 'anl 'anr)))
						(iand (Lsyl anl (Lsyl anl ,within)) (iand
							,(mps 'cgm_pageOff (sides) `(Lsyl cgr_withinThen (iand (iand ,within ,(g 'anr 'anr 'anl)) (iand ,(sides 'anl 'anl 'anl) (La1i ,(bkM-nat 65536))))))
							(Lsyl cgr_withinClear (iand (iand ,(g 'anr 'anl 'anr) ,(g 'anl 'anr)) (iand ,within ,(g 'anr 'anr 'anr)))))))
					word)))))
		(theorem F pub cgr_othersStore ((W U X S K H Q Y A V class))
			(str #"(cgr_inside X S K Q Y /\ (pNat Q /\ pNat Y)) /\ ((pNat A /\ obl_clear Q Y A u8) /\ mem_raw_storeRel W A u8 V U) -> "
				"cgr_filed W X cgr_notAny S K H -> cgr_filed U X cgr_notAny S K H")
			(let ((inside (mps '(!! cgr_insideAt j t x) (pth 'anl 'anl 'anl 'anl) `(iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anl)))))
				(named `(exp ,(all '(j t x a b) `(exp ,(mps 'cgs_wordKeep
					`(iand (iand (iand ,(g 'anr 'anl 'anl) (Lsyl anl (Lsyl anl ,inside)))
							(Lsyl cgr_withinClear (iand (iand ,(g 'anl 'anr) (iand ,(g 'anr 'anl 'anl) ,eight)) (iand ,inside ,(g 'anr 'anl 'anr)))))
						,(g 'anr 'anr))
					(mps '(!! cgr_filedAt j t x a b) 'anlr 'anr))))))))
		))
