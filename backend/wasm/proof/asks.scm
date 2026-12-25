# The code of fd_read and fd_write up to the call
(define-library (backend wasm proof asks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-bits)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend wasm proof cells) F) backend/wasm/proof/cells:)
		(prefix (only (backend wasm proof fours) F) backend/wasm/proof/fours:)
		(prefix (only (backend wasm proof counted) F) backend/wasm/proof/counted:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/asks"))
		(import-unit F backend/wasm/proof/cells:F)
		(import-unit F backend/wasm/proof/fours:F)
		(import-unit F backend/wasm/proof/counted:F)
		(define four `(La1i ,(lia-nat 4)))
		(define half '(La1i (orl mEqId)))
		(define nil '(La1i bwd_vecNil))

		# -- The memory

		(def F bwd_asked ((B H I class)) class "seq_write (seq_write B mz (mem_raw_le u4 H) u4) u4 (mem_raw_le u4 I) u4")
		(theorem F bwd_zeroFree () "~ paLT u100000 (pAdd mz u4)" (proof (by lia)))
		(theorem F bwd_fourFree () "~ paLT u100000 (pAdd u4 u4)" (proof (by lia)))
		(theorem F bwd_cellZero () "bwd_cell mz" '(iani pZeroNat bwd_zeroFree))
		(theorem F bwd_cellFour () "bwd_cell u4" `(iani ,(lia-nat 4) bwd_fourFree))
		(theorem F bwd_wordsApart () "~ paLT u4 (pAdd mz u4)" (proof (by lia)))
		(define with-first "(seq_write B mz (mem_raw_le u4 H) u4)")
		(define (put-first mem h) `(Lsyl bwd_cellPut (iand (iand ,mem (La1i bwd_cellZero)) ,h)))
		(define (fits cell mem) `(Lsyl bwd_cellFits (iand ,mem (La1i ,cell))))
		(theorem F pub bwd_askedMem ((B M H I class))
			(string-append #"bwd_mem B M /\ (yb_bits u20 H /\ yb_bits u20 I) -> "
				#"bwd_mem (bwd_asked B H I) M /\ (wp1_word (bwd_asked B H I) mz H /\ wp1_word (bwd_asked B H I) u4 I)")
			(lets ((i '(Lsyl anr anr)) (one (put-first 'anl '(Lsyl anl anr))) (mem `(Lsyl anl ,one)) (two `(Lsyl bwd_cellPut (iand (iand ,mem (La1i bwd_cellFour)) ,i))))
				`(iand (Lsyl anl ,two) (iand
					(Lsyl bwd_pourWord (iand (iand
						(iand (iand (Lsyl bwd_memOctets ,mem) (Lsyl anr ,(fits 'bwd_cellFour mem))) (Lsyl bwd_leSeq (iand ,four ,(pth i 'anr 'anl))))
						(La1i (orr bwd_wordsApart))) (Lsyl anr ,one)))
					(Lsyl anr ,two)))))

		# -- The instructions

		(theorem F bwd_topAs ((M F X B K N J V L R class)) "N = J -> (bwd_does M F X B K (seq_cons (w32_val u20 N) V) L R <-> bwd_does M F X B K (seq_cons (w32_val u20 J) V) L R)" (proof (by congr)))
		(theorem F bwd_bitsAs ((N J class)) "N = J -> (yb_bits u20 N <-> yb_bits u20 J)" (proof (by congr)))
		(theorem F bwd_doesNat ((M F X B K V L R J N class))
			(string-append #"((sx_isNat J /\ natv J = N) /\ yb_bits u20 N) /\ (w32_vec V /\ bwd_does M F X B K (seq_cons (w32_val u20 N) V) L R) -> "
				"bwd_does M F X B (bw_const32 J K) V L R")
			(let ((is (pth 'anl 'anl 'anr)))
				`(Lsyl bwd_doesConst32 (iand (iand ,(pth 'anl 'anl 'anl) (mpbird (Lsyl bwd_bitsAs ,is) ,(pth 'anl 'anr)))
					(iand ,(pth 'anr 'anl) (mpbird (Lsyl bwd_topAs ,is) ,(pth 'anr 'anr)))))))
		(theorem F bwd_storeOf ((O J class)) "O = J -> bwd_st u20 u4 O = bwd_st u20 u4 J" (proof (by congr)))
		(theorem F bwd_doesStore32 ((M F X B K V L R J O Y class))
			(string-append #"((sx_isNat J /\ natv J = O) /\ (yb_bits u20 Y /\ (yb_bits u20 O /\ w32_fits B O u4))) /\ (w32_vec V /\ bwd_does M F X (seq_write B O (mem_raw_le u4 Y) u4) K V L R) -> "
				"bwd_does M F X B (sx_wThen (sx_wStore32 J) K) (seq_cons (w32_val u20 Y) (seq_cons (w32_val u20 mz) V)) L R")
			(lets ((bits (pth 'anl 'anr 'anr 'anl)) (at `(Dadd01 ,(pth bits 'anr 'anl))))
				`(Lsyl bwd_doesStore (iand (iand (Lsyl sx_isWIns_wStore32 ,(pth 'anl 'anl 'anl)) (mEqTrd (La1i bwv_iwStore32) (Lsyl bwd_storeOf ,(pth 'anl 'anl 'anr))))
					(iand (iand (iand (iand (La1i (iani (orl mEqId) (orl (orr mEqId)))) ,(pth 'anl 'anr 'anl)) (iand ,bits (La1i bwd_zero32)))
							(mpbird (Lsyl bwd_fitsAt ,at) ,(pth 'anl 'anr 'anr 'anr)))
						(iand ,(pth 'anr 'anl) (mpbird (Lsyl bwd_doesB (Lsyl bwd_writeAt ,at)) ,(pth 'anr 'anr))))))))

		# -- Up to the call

		(def F bwd_lowOf ((L Y A Z class)) wff #"(sx_isNat Y /\ w32_numAt L (natv Y) u40 A) /\ (yb_bits u20 Z /\ paRem A (pow2 u20) Z)")
		(theorem F bwd_meetsBack ((X D Q Z G K V J L R class))
			(let ((all (λ (v) (string-append "bwd_meets X (w32_pending (w32_importId D wp1_module Q) wp1_ioSig Z mz G (w32_toCaller K " v " L R w32_afterRequest))"))))
				(string-append "V = J -> (" (all "V") " <-> " (all "J") ")"))
			(proof (by congr)))
		(theorem F bwd_dropped ((z set)) "w32_vec (seq_drop (bwd_four z) (w32_len (seq_rep u20 u4)))" '(mpbir (bwd_vecEq bwd_dropFour) bwd_vecNil))
		(define two-numbers "(sx_B0 (sx_B0 (sx_B1 sx_Z)))")
		(define calling #"((sx_isNat I /\ bwd_ins (sx_wCall I) = w32_call D) /\ bwd_host (bwd_module M F) D wp1_module Q (seq_rep u20 u4) (bytes_one u20))")
		(define (meets b) (string-append "bwd_meets X (w32_pending (w32_importId D wp1_module Q) wp1_ioSig (bwd_fourArgs z) mz (w32_store " b " (bwd_table F) mz) (w32_toCaller (bwd_code K) mz L R w32_afterRequest))"))
		(define (number n) `(La1i (iani ,(sxb-isnat n) (ax_mp tru ,(sxb-natv n)))))
		(define (push v x) `(Lsyl bwd_pushVec (iand ,v (iand ,half ,x))))
		(define ones "(bw_const32 sx_Z (bw_const32 (sx_B1 sx_Z) (bw_const32 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) (sx_wThen (sx_wCall I) K))))")
		(theorem F bwd_callDoes ((M F X B I D Q Y A K L R class) (z set))
			(string-append "(" calling #" /\ bwd_lowOf L Y A z) /\ " (meets "B") " -> bwd_does M F X B (bw_low Y " ones ") mz L R")
			(lets ((low (pth 'anl 'anr)) (z (pth low 'anr 'anl)) (bits (λ (n) `(La1i ,(if (= n 0) 'bwd_zero32 (hi-bits n)))))
					(one (push nil z)) (two (push one (bits 0))) (three (push two (bits 1))))
				(named `(Lsyl bwd_doesLow (iand ,low (iand ,nil
					(Lsyl bwd_doesNat (iand (iand ,(number 0) ,(bits 0)) (iand ,one
						(Lsyl bwd_doesNat (iand (iand ,(number 1) ,(bits 1)) (iand ,two
							(Lsyl bwd_doesNat (iand (iand ,(number 8) ,(bits 8)) (iand ,three
								(Lsyl bwd_doesHost (iand
									(iand (iand (iand (Lsyl sx_isWIns_wCall ,(pth 'anl 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anr))
										(iand (Lsyl bwd_takeFour ,z) (La1i (iani bwd_fourVec bwd_dropped))))
									(mpbird (La1i (ax_mp bwd_dropFour bwd_meetsBack)) anr))))))))))))))))))
		(theorem F pub bwd_ioDoes ((M F X B N I D Q Y A E P C H J S K L R class) (z set))
			(string-append "(" calling #" /\ ((bwd_lowOf L Y A z /\ (bwd_lowOf L P C H /\ bwd_lowOf L E N J)) /\ bwd_mem B S)) /\ " (meets "(bwd_asked B H J)") " -> "
				"bwd_does M F X B (bw_const32 sx_Z (bw_low P (sx_wThen (sx_wStore32 sx_Z) (bw_const32 sx_Z (bw_low E (sx_wThen (sx_wStore32 " two-numbers ") (bw_low Y " ones "))))))) mz L R")
			(lets ((mem (pth 'anl 'anr 'anr)) (p (pth 'anl 'anr 'anl 'anr 'anl)) (c (pth 'anl 'anr 'anl 'anr 'anr)) (h (pth p 'anr 'anl)) (j (pth c 'anr 'anl))
					(zero `(iand ,(number 0) (La1i bwd_zero32))) (now `(Lsyl anl ,(put-first mem h))) (base (push nil '(La1i bwd_zero32)))
					(low-store (λ (name bits n cell m k) `(Lsyl bwd_doesNat (iand ,zero (iand ,nil (Lsyl bwd_doesLow (iand ,name (iand ,base
						(Lsyl bwd_doesStore32 (iand (iand ,(number n) (iand ,bits ,(fits cell m))) (iand ,nil ,k))))))))))))
				(low-store p h 0 'bwd_cellZero mem (low-store c j 4 'bwd_cellFour now
					`(Lsyl bwd_callDoes (iand (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl 'anl)) anr))))))
	))
