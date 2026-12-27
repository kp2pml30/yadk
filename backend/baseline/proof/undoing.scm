# A 2nd arm in a program of the Lisp may take back what the 1st one did: names, blocks and items to come
(define-library (backend baseline proof undoing)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend baseline proof made) on from)
		(prefix (only (backend baseline proof armslo) F) backend/baseline/proof/armslo:)
		(prefix (only (backend baseline proof sized) F) backend/baseline/proof/sized:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/undoing"))
		(import-unit F backend/baseline/proof/armslo:F)
		(import-unit F backend/baseline/proof/sized:F)
		(define str string-append)
		(theorem F blp_oneMoreLia ((B K class)) #"pNat K /\ (pNat B /\ paLT B K) -> paLT B (pAdd u1 K)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_moreEntriesBy ((E K class) (bound b s n x set)) #"pNat K /\ blp_entries E K -> blp_entries E (pAdd u1 K)"
			(named `(iand ,(on 'anr 'anl) (!! iald b (!! iald s (!! iald n (!! iald x (exp
				(Lsyl (iand (iand ,(on 'anr 'anl 'anl) (Lsyl blp_oneMoreLia (iand anl ,(on 'anr 'anl)))) ,(on 'anr 'anr))
					(iand ,(from 1 'anl) (Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal n) (Lsyl (!! eal s) (Lsyl (!! eal b) ,(from 1 'anr 'anr))))))))))))))))
		(theorem F pub blp_moreEntries ((E K class)) #"pNat K /\ blp_entries E K -> blp_entries E (pAdd u1 K)" (named '(blp_moreEntriesBy)))
		(theorem F pub bli_undoesOf ((A B C O S N K Es G M W class))
			(str #"(bls_order A B C O S /\ (pNat W /\ ~ paLT W S)) /\ (pNat K /\ blp_entries Es K) -> "
				"blr_undoes A B C S (pAdd u1 K) (blr_sized (blr_lispRanked A) A (pAdd u1 K)) (blr_lispGrows A) (blp_lo A N (pAdd u1 K) Es G M W) blp_arms")
			`(Lsyl blr_sizedUndoes (iand (iand ,(on 'anl 'anl) (La1i (ax_mp tru blr_growsAtLeast)))
				(Lsyl blr_lispUndoes (iand ,(on 'anl 'anl) (Lsyl (blp_loArms blm_addSet) (iand anl (Lsyl blp_moreEntries anr))))))))
	))
