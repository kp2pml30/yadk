# Equal arguments give equal records, bodies and blocks: `congr_NAME` for the definitions of `records`, made once for all units that need them
(define-library (backend baseline proof samerecords)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/samerecords"))
		(import-unit F backend/baseline/proof/records:F)
		(define F
			(congr-lemmas F
				'((blv_at 2 #f) (blv_put 7 #f) (blv_word 4 #t) (blv_record 5 #t) (blv_item 4 #t) (blv_row 3 #t) (blv_names 6 #t) (blv_kind 3 #t) (blv_isFew 1 #t)
					(blv_isName 1 #t) (blv_op 7 #t) (blv_do 4 #t) (blv_goes 4 #t) (blv_blockGoes 5 #t) (blv_end 7 #t) (blv_isBody 4 #f) (blv_bodyRule 3 #f)
					(blv_block 6 #t) (blv_blocksRule 3 #f) (blv_blocks 6 #t) (blv_header 3 #t) (blv_small 2 #t))))
	))
