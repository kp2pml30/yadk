(define-library (model wasm wasm32 example sum_memory)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (model wasm wasm32 example sum) w32ex-sumSeq)
		(only (model wasm wasm32 example body) w32ex-nset)
		(prefix (only (model wasm wasm32 example add) F) add:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/sum_memory"))
		(import-unit F add:F)
		(def F w32ex_success () class #"w32ex_single w32ex_sumCode u1")
		(def F w32ex_page () class #"seq_rep mz u10000")
		(def F w32ex_written () class #"seq_write w32ex_page mz (mem_raw_le u4 u2) u4")
		(define four (lia-nat 4))
		(theorem F w32ex_pageBound () #"~ paLT u10000 u1" (proof (by lia)))
		(theorem F pub w32ex_pageLimits () #"w32_limitsOk u1 u1"
			`(iani (iani (iani ,(lia-nat 1) ,(lia-nat 1)) (ordIrrefl ,(lia-nat 1))) w32ex_pageBound))
		(theorem F pub w32ex_sumMem () #"w32_memLimits w32ex_success u1 u1"
			`(w32ex_memory (ws_seqSet ,(w32ex-sumSeq 7))))

		(theorem F w32ex_zeroOctet () #"paLT mz u100" (proof (by lia)))
		(theorem F pub w32ex_pageSeq () #"seq_of w32ex_page u10000 seq_octets"
			`(ax_mp tru @ !! opsUseNat x (La1i pZeroNat) @ mpbid (Lsyl seq_ofCong (Lsyl w32ex_repX anrr)) @
				Lsyl (seq_repSeq ,(lia-nat 65536)) @ Lsyl (bi2i seq_octetsAt) @ iand anrl
				(mpbird (Lsyl word_ltCongL anrr) (La1i w32ex_zeroOctet))))
		(theorem F w32ex_sumBytes () #"seq_of (mem_raw_le u4 u2) u4 seq_octets"
			`(ax_mp tru @ !! opsUseNat y (La1i ,(lia-nat 2)) @ Lsyl (bi1i seq_bytes) @ Lsyl xLeSeq @
				iand (iand (La1i ,four) anrl) anrr))
		# Both conclusions use the same split: 0 + 4 + 65532 = 65536.
		(define (write-proof rule)
			`(,rule w32ex_pageSeq w32ex_sumBytes pZeroNat ,(lia-nat 65532)
				(Teqtr (Taddeq1 ,(lia-add 0 4)) ,(lia-add 4 65532))))
		(theorem F pub w32ex_writtenSeq () #"seq_of w32ex_written u10000 seq_octets"
			(write-proof 'seq_writeSeq))
		(theorem F w32ex_sumSlice () #"bytes_slice w32ex_written mz u4 = mem_raw_le u4 u2"
			(write-proof 'seq_writeSlice))
		(theorem F w32ex_window () #"~ paLT u10000 (pAdd mz u4)" (proof (by lia)))
		(theorem F w32ex_octetVec ((A N class)) #"seq_of A N seq_octets -> seq_of A N seq_univ"
			'(Lmpd (!! iald x (La1i (La1i seq_univAt))) (Lsyl seq_widen Lid)))
		(theorem F pub w32ex_pageFits ((B class) (s #"seq_of B u10000 seq_octets")) #"w32_fits B mz u4"
			`(iani (w32ex_vecOf (w32ex_octetVec s)) (iani (iani pZeroNat ,four)
				(mt (bi1i (word_ltCongL (ws_lenOf s))) w32ex_window))))
		(define F (congr-lemmas F '((mem_raw_le 2 #f))))
		(theorem F pub w32ex_readBack () #"w32_loadBits w32ex_written mz u4 u20 mz u2"
			`(ax_mp tru @ !! xPut x ,(w32ex-nset 2) @ iand
				(iand (mpbird (Lsyl xBits (iand (La1i ,(lia-mul 8 4)) anr)) (La1i w32ex_bitsTwo))
					(mEqTrd (La1i w32ex_sumSlice) (opsSym (Lsyl congr_mem_raw_le (iand (La1i (! mEqId u4)) anr)))))
				(orld (iand (La1i (! mEqId mz)) (opsSym anr)))))))
