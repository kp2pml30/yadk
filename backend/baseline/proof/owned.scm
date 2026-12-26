# The words of a record are in the record, so they stay while its row writes to the arena, and an item that the row pushes may have them
(define-library (backend baseline proof owned)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) field)
		(only (backend baseline proof walk) add-theorem)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:)
		(prefix (only (backend baseline proof highs) F) backend/baseline/proof/highs:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/owned"))
		(import-unit F backend/baseline/proof/zeros:F)
		(import-unit F backend/baseline/proof/highs:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define order "bls_order A B C O S")
		(define outside "(blr_outside A S)")
		(define current "(pAdd A blf_current)")

		# --That the words of the item at work are such ones
		(define own
			(str "(mem_raw_loadRel M (pAdd " current #" blf_work_list) u8 l /\ mem_raw_loadRel M (pAdd " current " blf_work_shift) u8 s) -> blt_words M " outside " " current " mz l s E X"))
		(def F pub blr_ownWords ((M A S E X class) (dummy l s set)) wff (str "A. l A. s (" own ")"))
		(theorem F pub blr_ownAll ((M A S E X class) (bound l s set)) (str "blr_ownWords M A S E X -> A. l A. s (" own ")") (named 'Lid))

		# --Which the loop knows of a record: where there are no words, it doesn't matter where they are
		(theorem F blr_ownNoPair ((A class)) "~ A e. mz" '(ax_mp (Lsyl xNone (iand (La1i mEqId) Lid)) inot))
		(theorem F blr_ownNone ((M T Q L W class) (bound j w set)) "T. -> blt_words M T Q mz L W mz mz"
			(named '(iand (!! iald j (exp (sylc absurd (Lsyl blr_notBelow anrl) anrr))) (!! iald j (!! iald w (exp (sylc absurd (La1i blr_ownNoPair) anr)))))))
		(theorem F blr_ownAnywhere ((M T R Q L W K V E X class) (bound j w set)) #"E = mz /\ blt_words M T Q mz L W E X -> blt_words M R Q mz K V E X"
			(let ((below (fst `(Lmpd anr (Lsyl (!! blr_wordOf j w) ,(on 'anl 'anr))))))
				(named `(iand (Lsyl anl anr) (!! iald j (!! iald w (exp (sylc absurd (Lsyl blr_notBelow ,(fst below)) (mpbid ,(congr 'congr_paLT same (on 'anl 'anl)) ,(snd below))))))))))
		(theorem F blr_ownWordsC ((M T Q L W K V E X G Y class))
			#"(L = K /\ W = V) /\ (E = G /\ X = Y) -> (blt_words M T Q mz L W E X <-> blt_words M T Q mz K V G Y)" (proof (by congr)))
		(theorem F pub blr_outerOwn ((M A S Fi E X class) (bound l s i k j w set)) #"blr_high M A S Fi E X /\ blr_outer M A S E X -> blr_ownWords M A S E X"
			(let ((lists (on 'anl 'anl 'anl 'anr 'anr)) (loaded (on 'anl 'anr)))
				(named `(!! iald l (!! iald s (exp (Lmpd (Lsyl anr anl) (eord
					(exp (Lmpd ,lists (eord
						(exp (mpbird (Lsyl blr_ownWordsC (iand (iand ,same ,same) ,(on 'anr 'anl))) (La1i (ax_mp tru (!! blr_ownNone j w)))))
						(!! opsElim i (!! opsElim k (exp (Lsyl (!! blr_ownAnywhere j w) (iand ,(on 'anl 'anr) ,(on 'anr 'anr 'anl)))))))))
					(!! opsElim i (!! opsElim k (exp
						(mpbid (Lsyl blr_ownWordsC (iand (iand (sylc abp_loadUniq ,(on 'anr 'anl 'anl) ,(fst loaded)) (sylc abp_loadUniq ,(on 'anr 'anl 'anr) ,(snd loaded))) (iand ,same ,same))) ,(on 'anr 'anr)))))))))))))

		# --They stay
		(theorem F pub blr_ownStays ((A B C O S M N Q L W E X class))
			(str "(" order #" /\ blm_same (blr_recording A) M N) /\ blt_words M " outside " Q mz L W E X -> blt_words N " outside " Q mz L W E X")
			'(Lmpd anr (Lsyl blt_words_keep (iand (Lsyl blm_sameLess (iand (Lsyl blr_splitArena anll) anlr)) (La1i (ax_mp tru blr_farOutside))))))

		# --Words that are all 0 have no shift
		(theorem F pub blr_noShift ((M T Q L W E X class) (bound j w v h z set))
			#"(blt_words M T Q mz L W E X /\ blr_zeros X) /\ pNat W -> blt_words M T Q mz L mz E X"
			(let* ((was `(Lmpd anr (Lsyl (!! blr_wordOf j w) ,(on 'anl 'anl 'anl)))) (none `(Lsyl (!! blr_zeroWord j v h z) (iand anl ,(fst was)))))
				(named `(iand (Lsyl anl anll) (!! iald j (!! iald w (exp (iand ,(fst was)
					(mpbid ,(congr 'congr_blt_word same same same same same `(Lsyl anl ,none) same same) ,(snd was))))))))))

		# --Where they are is no place of a push
		(theorem F blr_outsideFar ((A P S T class)) #"blm_far (blr_arena A S) T /\ (pNat P /\ ~ paLT P (pAdd A blf_stack)) -> blm_far (blr_free A P S) T"
			(let ((rest '(Lsyl blr_farSnd anl)))
				`(Lsyl blm_farAnd (iand (Lsyl blr_farFst anl)
					(Lsyl blm_farAnd (iand (Lsyl (blr_farLater blm_addSet blm_addSet) (iand (Lsyl blr_farFst ,rest) anr)) (Lsyl blr_farSnd (Lsyl blr_farSnd ,rest))))))))
		(theorem F blr_outsideApart ((A P S class) (bound x y set)) (str #"pNat P /\ ~ paLT P (pAdd A blf_stack) -> blm_less " outside " (blr_apart A P S)")
			(let ((has '(Lsyl (bi1i blr_outsideAt) anr)))
				(named `(!! iald x (!! iald y (exp (Lsyl blr_apartOf (iand ,(fst has) (Lsyl blr_outsideFar (iand ,(snd has) anl))))))))))
		(theorem F pub blr_ownApart ((M A B C O S Q L W E X class) (bound j w k z x y set))
			(str order #" /\ blt_words M " outside " Q mz L W E X -> blt_words M (blr_apart A (pAdd A blf_stack) S) Q mz L W E X")
			(let ((stack `(Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) (La1i ,(bkM-nat (field "stack")))))))
				(named `(Lsyl (!! blr_wordsFrom j w k z) (iand anr (Lsyl (!! blr_outsideApart x y) (iand ,stack (Lsyl ordIrrefl ,stack))))))))
	))
