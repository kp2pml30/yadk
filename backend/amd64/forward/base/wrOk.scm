# Transpiled once from R3.1.3/stagebe/R3.4a/wrOk.mm1 at 53d8059; this is the source
(define-library (backend amd64 forward base wrOk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 block main) F) backend/amd64/block/main:)
		(prefix (only (backend amd64 forward base wrSeq) F) backend/amd64/forward/base/wrSeq:)
		(only (backend amd64 block dcell) sElim)
		(only (backend amd64 block image) iApp))
	(export F)
	(begin
		(define F (unit "backend/amd64/forward/base/wrOk"))
		(import-unit F backend/amd64/block/main:F)
		(import-unit F backend/amd64/forward/base/wrSeq:F)
		# Every slot is 10 octets and every data cell value a word, so the code is `10 T + 8 C` octets
		(theorem F r34w_slots ((L D class)) #"bk_layout L D -> r34w_slotsOk (bk_E L D) (bk_total L)"
			(mm1-proof
				(let* ((p (lambda (x) (list 'Lsyl x '(Lsyl anr anr)))) (u (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((wj (p 'anll)) (wM (p 'anlr)) (wT (p 'anrl)) (wq (p 'anrr)) (Keq '(Lsyl anl anr))
							(ok 'anll))
						(let*
							((KE (list 'mEqTrd (list 'Lsyl 'x_atCong (u Keq)) (iApp 'bk_EAt (u (list 'Lsyl 'anl ok)) (u wj) (u wM) (u wT) (u wq) '(Lsyl anl anr)))))
							(refine
								(list '!! 'iald 'y9 (list 'exp (list '!! 'bkS_idxCases 'j9 'm9 't9 'q9 '(Lsyl indNatCv (Lsyl anl anr)) '(Lsyl anr anr) (list 'Lmpd (iApp 'bkI_insEx ok wj wM wT wq) (sElim '(e9) (list 'mpbird (list 'Lsyl 'wrW_seqCongM KE) '(Lsyl anr anr)))))))))))))
		(theorem F r34w_cells ((L D class)) #"bk_layout L D -> r34w_cellsW (bk_DV L D) (bk_ncells D)"
			'(!! iald y9 @ exp @ sylc bkS_dvW anl (Lsyl indNatCv (Lsyl anl anr))))
		(theorem F r34w_seq ((L D class))
			#"bk_layout L D -> bytes_seq (bk_code L D) (pAdd (pMul bk_ten (bk_total L)) (pMul u8 (bk_ncells D)))"
			'(sylc r34w_codeSeq r34w_slots r34w_cells))
		# The writer's bounds: one `mov rax, 0` instruction, the code a sequence, the file below `2^31 + 1` octets
		(theorem F r34w_list () #"wr_list bk_T0 bk_Z0 bk_Z0 u1"
			'(iani tu1
				(!! ax_gen k
					(mpbird (Lsyl wrCode_insOkCong (sylc bkL_lt1 (Lsyl indNatCv anl) anr))
						(La1i
							(iani (iani (ax_mp bkI_T0 (Lsyl orl (Lsyl orl orl))) (ax_mp bkI_Z0 orl)) (iani (iani (mpbir (bNatCong bkI_Z0) pZeroNat) (mpbir (word_ltCongL bkI_wimm) word_m64Positive)) (La1i (iani bkI_Z0 bkI_Z0)))))))))
		(theorem F r34w_size ((L D class))
			#"bk_layout L D -> paLT (wr_size bk_T0 u1 (bk_code L D)) (ms u80000000)"
			(mm1-proof
				(let*
					((ne '(La1i x_elf78Nat)) (no '(La1i (ax_mp tu1 wr_offNat))) (n4 '(La1i tu400000))
						(nt '(sylc pMulNat (La1i bkL_tenNat) (La1i bkL_totalNat)))
						(nc
							'(sylc pMulNat (La1i tu8)
								(sylc pAddNat (La1i tu40) (sylc pMulNat (La1i bkL_lenNat) (La1i pTheNat))))))
					(let* ((ntc (list 'sylc 'pAddNat nt nc)) (neo (list 'sylc 'pAddNat ne no)))
						(let*
							((nS (list 'sylc 'pAddNat ne (list 'sylc 'pAddNat no ntc)))
								(SE '(Taddeq2d (Taddeq2d (Lsyl x_seqLength r34w_seq))))
								(CA (list 'mEqTrd (list 'Daddass (list 'sylc 'pAddNat n4 neo) nt nc) (list 'mEqTrd (list 'Daddass n4 neo ntc) (list 'Taddeq2d (list 'Daddass ne no ntc))))))
							(let* ((E (list 'Daddcom nS n4)))
								(let* ((LT31 (list 'bkS_Tsyl3 'bkL_leLt nS (list 'mpbid (list 'oreqd (list 'Lsyl 'ordLtCongR E) (list 'Lsyl 'Teqeq2 E)) (list 'sylc 'bkL_addLe nS n4)) (list 'mpbid (list 'Lsyl 'word_ltCongL CA) 'anr)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (list 'mpbird (list 'Lsyl 'word_ltCongL SE) (list 'bkS_Tsyl3 'ordTrans nS LT31 '(La1i (ax_mp tu80000000 ordLtSuccSelf))))))))))))
		(theorem F r34w_wrOk ((L D class)) #"bk_layout L D -> wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code L D)"
			'(iand (La1i (iani r34w_list (mt Teqcom bkM_ne01))) (iand (Lsyl x_seqView r34w_seq) r34w_size)))
		# Writer acceptance: the fragment and the numerical layout bound give `bk_ok`
		(theorem F pub r34_okI ((L D class))
			#"bk_src L D -> paLT (bk_ca L (bk_ncells D)) u80000000 -> bk_ok L D"
			'(exp @ iand anl @ iand r34w_wrOk anr))
		# Then the compiler outputs its image, an ELF the loader starts at its entry
		(theorem F pub r34_wr ((L D class))
			#"bk_src L D -> paLT (bk_ca L (bk_ncells D)) u80000000 -> bk_compile L D = bk_okv (bk_image L D) /\ (a64_elf (bk_image L D) /\ a64_start (bk_image L D) x_entry)"
			'(exp @ iand (Lsyl bkM_compT (sylc r34_okI anl anr))
				(Lsyl bk_elf (Lsyl bkM_compT (sylc r34_okI anl anr)))))))
