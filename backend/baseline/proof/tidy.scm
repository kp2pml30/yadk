# The words of an item that starts a block, as a list in the memory has them: each is a word, and a place has only 1
(define-library (backend baseline proof tidy)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend baseline proof made) F) backend/baseline/proof/made:)
		(prefix (only (backend baseline proof blockways) F) backend/baseline/proof/blockways:)
		(prefix (only (backend amd64-bootstrap proof mem) F) backend/amd64-bootstrap/proof/mem:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/tidy"))
		(import-unit F backend/baseline/proof/made:F)
		(import-unit F backend/baseline/proof/blockways:F)
		(import-unit F backend/amd64-bootstrap/proof/mem:F)
		(def F blp_tidy ((X class) (dummy j v w set)) wff #"blr_areWords X /\ A. j A. v A. w (pr j v e. X /\ pr j w e. X -> v = w)")
		(theorem F blp_wordBits ((O P J X class)) "blv_word O P J X -> yb_bits u40 X" 'blm_loadBits)
		(theorem F blp_wordOne ((O P J X Y class)) #"blv_word O P J X /\ blv_word O P J Y -> X = Y" '(sylc abp_loadUniq anl anr))
		(theorem F blp_listWord ((O P E class) (l j w set)) #"l = ble_list O P E /\ pr j w e. l -> pNat j /\ blv_word O P (pAdd u8 j) w"
			(let ((row '(mpbid (Lsyl ble_listIs anl) anr)))
				`(iand ,(fst (fst row)) ,(snd row))))
		(theorem F blp_listWords ((O P E class) (l set)) "l = ble_list O P E -> blr_areWords l"
			(with-dummies () '(!! iald j1 (!! ialda w1 (iand (Lsyl anl blp_listWord) (Lsyl blp_wordBits (Lsyl anr blp_listWord)))))))
		(theorem F blp_listOne ((O P E class) (l j v w set)) #"l = ble_list O P E /\ (pr j v e. l /\ pr j w e. l) -> v = w"
			(let ((word (λ (side) `(Lsyl anr (Lsyl blp_listWord (iand anl (Lsyl ,side anr)))))))
				`(Lsyl blp_wordOne (iand ,(word 'anl) ,(word 'anr)))))
		(theorem F pub blp_tidyList ((O P E class) (l set)) "l = ble_list O P E -> blp_tidy l"
			(with-dummies () '(iand blp_listWords (!! iald j1 (!! iald v1 (!! ialda w1 blp_listOne))))))
	))
