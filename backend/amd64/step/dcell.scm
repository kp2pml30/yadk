(define-library (backend amd64 step dcell)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step table) F) backend/amd64/step/table:)
		(prefix (only (backend amd64 step bkScong) F) backend/amd64/step/bkScong:)
		(prefix (only (backend amd64 block dcell) F) backend/amd64/block/dcell:)
		(only (model amd64 mem sem) bkM-lt)
		(only (backend amd64 block encM) bkMp)
		(only (backend amd64 step auto) tags-ne)
		(prefix (only (backend amd64 step table) bkLc-tab) table:)
		(only (backend amd64 block bkLcong) bkLc-cong)
		(only (backend amd64 block dcell) sH sExps sApp sElim sUp))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/dcell"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/table:F)
		(import-unit F backend/amd64/step/bkScong:F)
		(import-unit F backend/amd64/block/dcell:F)
		(define bkLc-tab table:bkLc-tab)
		(theorem F p4cL_srcData ((L D class)) #"p4c_src L D -> bk_dataOk L (p4_old D)"
			(with-dummies (aux1 aux2) '(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anr anr))))))
		# Congruences of the encoding
		(theorem F p4cS_fencCong ((L D Y Y2 X class)) #"Y = Y2 -> p4c_enc L D Y X = p4c_enc L D Y2 X"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkLc-cong bkLc-tab 'p4c_enc 2))))
		(theorem F p4cS_fencCongX ((L D Y X X2 class)) #"X = X2 -> p4c_enc L D Y X = p4c_enc L D Y X2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkLc-cong bkLc-tab 'p4c_enc 3))))
		(theorem F p4cS_jBlkEq ((L D V class) (bound r set))
			#"p4c_src L D -> word_below (bk_nb L) r -> bk_bv L r = V -> bk_blk L V = r"
			(mm1-proof
				(let*
					((src '(Lsyl anll (Lsyl anl anl))) (wbr '(Lsyl anlr (Lsyl anl anl)))
						(thr '(Lsyl anr (Lsyl anl anl))))
					(let* ((INJ (list 'Lsyl 'anll (list 'Lsyl 'anrr src))))
						(let*
							((FW (list 'Lmpd (list 'mEqTrd '(Lsyl anr anr) (list 'opsSym thr)) (list 'Lmpd wbr (list 'Lmpd '(Lsyl anl anr) (list 'Lsyl 'eal (list 'Lsyl 'eal INJ))))))
								(BW (list 'iand (list 'mpbird '(Lsyl bkS_sbelowCong (Lsyl (bi1i mSetEq) anr)) wbr) (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fatCong anr)) thr))))
							(with-dummies (aux1)
								(sExps 3 (list 'sylc '(bkS_Tthe bkS_jBlkP) '(Lsyl indNatCv (Lsyl anl anlr)) (list '!! 'iald 'y (list 'exp (list 'ibid (list 'exp FW) (list 'exp BW))))))))))))
		(theorem F p4cS_jBlk ((L D class) (S v set))
			#"p4c_src L D -> p4c_val L D (ir_tCode S) v -> bkS_jBlkG L S v"
			(mm1-proof
				(let* ((AT '(mEqTrd (Lsyl bkS_nthAt (Lsyl anr anr)) (Lsyl anl (Lsyl anr anl)))))
					(let* ((PARTS (list 'Lsyl 'bkS_fblockParts AT)) (X8V (list 'Lsyl 'anlr (sUp 3 'anr))))
						(let*
							((BODY (list 'Lsyl '(!! iex r) (list 'Lsyl '(!! iex b) (list 'iand '(Lsyl anl anr) (list 'iand (list 'mEqTrd (list 'Lsyl 'anl PARTS) X8V) (list 'Lsyl 'anr PARTS)))))))
							(with-dummies (aux1 aux2 aux3)
								(sExps 2 (list 'Lmpd (list 'Lsyl 'anll (sH 2 2)) (sElim '(y8 x8) (list 'Lmpd '(sylc irt_codeVal (Lsyl anll anr) (Lsyl anr anr)) (sElim '(b) (list 'Lmpd 'anr (sElim '(y9) (list 'Lmpd '(mpbid (La1i bkS_fprogEl) (Lsyl anr anr)) (sElim '(r) BODY)))))))))))))))
		# The initial data cells: an encoded value is a set; the value of cell `C` is its unique `p4c_dcell` value
		(theorem F p4cS_haNat ((L D R class)) #"pNat (p4c_ha L D R)"
			'(mpbir (bNatCong p4c_haAt) (pAddNat (pAddNat p4cL_caBase (pMulNat tu8 p4c_cellsN)) bkS_sumNat)))
		(theorem F p4cS_natSet ((A class) (bound e set) (h #"pNat A")) #"E. e e = A"
			'(ax_mp h (!! eximi e anr)))
		(theorem F p4cS_iteSet ((p wff) (A B class) (bound e set) (hA #"E. e e = A") (hB #"E. e e = B")) #"E. e e = wr_ite p A B"
			'(ax_mp tru @ casesd
				(exp @ Lmpd (La1i hA) @ !! eximd e @ exp @ mEqTrd anr (opsSym (Lsyl wr_iteT (Lsyl anr anl))))
				(exp @ Lmpd (La1i hB) @ !! eximd e @ exp @ mEqTrd anr (opsSym (Lsyl wr_iteF (Lsyl anr anl))))))
		(theorem F p4cS_fencSet ((L D Y class) (x set) (bound e set)) #"E. e e = p4c_enc L D Y x"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				'(p4cS_iteSet (p4cS_natSet (bk_addrNat p4cL_bsNat)) @ p4cS_iteSet
					(p4cS_natSet (pAddNat p4cL_caBase (pMulNat tu8 (pAddNat tu40 (pMulNat pTheNat pTheNat))))) @ p4cS_iteSet
					(p4cS_natSet p4cS_haNat) (!! put1 e (bi2i mSetEq)))))
		(def F local p4cS_fdvU ((L D C V class) (dummy c set)) wff #"A. c (p4c_dcell L D C c <-> c = V)")
		(theorem F p4cS_fdvAt ((L D C V class) (bound e set))
			#"E. e e = V -> pNat C -> p4cS_fdvU L D C V -> x_at (p4c_DV L D) C = V"
			(mm1-proof
				(let*
					((REL
							'(La1i
								(!! relationAt a8 b8 (exp (bitrd (Lsyl p4cSc_k_dcell_2 (Lsyl (bi2i mSetEq) anl)) (Lsyl p4cSc_k_dcell_3 (Lsyl (bi2i mSetEq) anr))))))))
					(refine
						(sExps 3
							(list '!! 'opsUseNat 'm9 (sH 3 2)
								(list 'mEqTrd '(Lsyl x_atCong (opsSym anrr)) (list 'sylc 'bkS_nxatSet (list 'Lsyl (sH 3 1) 'anl) (list '!! 'iald 'c (list 'bitrd REL (list 'bitrd '(Lsyl p4cSc_k_dcell_2 anrr) (list 'Lsyl 'eal (list 'Lsyl (sH 3 3) 'anl)))))))))))))
		# Frame cell `C` of the image holds entry value `i` of block 0, `C + i + 1 = k`
		(theorem F p4cS_fdvFr ((L D C class) (i t x set))
			#"p4c_src L D -> pNat C -> pAdd (pAdd C i) u1 = bk_k L mz -> bk_nth (bk_sig L mz) i t -> bk_nth (bk_dp (p4_old D)) i x -> x_at (p4c_DV L D) C = p4c_enc L D t x"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(let* ((ni (list 'Lsyl 'bkS_snthNat (h 4))) (nC (h 2)) (nk '(La1i pTheNat)))
						(let*
							((nCi (list 'sylc 'pAddNat nC ni))
								(DO (list 'Lsyl 'p4cL_srcData (h 1))))
							(let*
								((ltS (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'opsSym (h 3)) (list 'Lsyl 'bkS_fadd1 nCi))) (list 'Lsyl 'ordLtSuccSelf nCi))) (kfs (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anr DO))))))
								(let* ((ltCk (list 'Lmpd (list 'sylc 'bkL_addLe nC ni) (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (sUp 1 nC) 'anr (sUp 1 ltS))) (list 'exp (list 'mpbird '(Lsyl word_ltCongL anr) (sUp 1 ltS)))))) (ltS2 (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Daddcom ni nC)) ltS))) (let* ((ltik (list 'Lmpd (list 'sylc 'bkL_addLe ni nC) (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (sUp 1 ni) 'anr (sUp 1 ltS2))) (list 'exp (list 'mpbird '(Lsyl word_ltCongL anr) (sUp 1 ltS2)))))) (ltCfs (sApp 'bkS_fltLe nC nk '(La1i tu40) ltCk kfs))) (let* ((AT (lambda (I hn) (list 'mEqTrd (list 'Lsyl 'bkS_fatCong I) (list 'Lsyl 'bkS_nthAt hn)))) (p (lambda (q) (list 'Lsyl q '(Lsyl anl anr))))) (let* ((BW (list 'orld (list 'iand (sUp 1 ltCfs) (list 'orld (list '!! 'put 'i9 (list 'exp (list 'iand (list 'iand (list 'iand (list 'mpbird '(Lsyl bFin anl) (p (list 'Lsyl 'bkS_Tfin ni))) (list 'mpbird '(Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl)) (p ltik))) (list 'mEqTrd '(Lsyl Taddeq1 (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl))) (p (h 3)))) (list 'mEqTrd '(Lsyl anr anr) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'p4cS_fencCong (AT '(Lsyl (bi2i mSetEq) anl) (p (h 4)))) (list 'Lsyl 'p4cS_fencCongX (AT '(Lsyl (bi2i mSetEq) anl) (p (h 5)))))))))))))) (u2 (lambda (q) (sUp 1 q)))) (let* ((ni9 '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))))) (let* ((I9 (list 'wrLe_cancelD ni9 (u2 ni) (u2 nC) (list 'wrLe_cancelD (list 'sylc 'pAddNat (u2 nC) ni9) (u2 nCi) '(La1i tu1) (list 'mEqTrd (list 'Daddcom '(La1i tu1) (list 'sylc 'pAddNat (u2 nC) ni9)) (list 'mEqTrd (list 'mEqTrd '(Lsyl anr (Lsyl anl anr)) (list 'opsSym (u2 (h 3)))) (list 'Daddcom (u2 nCi) '(La1i tu1)))))))) (let* ((F1 (list 'mEqTrd '(Lsyl anr anr) (list 'mEqTrd (list 'Lsyl 'p4cS_fencCong (AT I9 (u2 (h 4)))) (list 'Lsyl 'p4cS_fencCongX (AT I9 (u2 (h 5))))))) (F2 (list 'exp (list 'sylc 'absurd '(Lsyl anl anr) (sUp 1 ltCk)))) (F3 (let* ((nX (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) '(La1i pTheNat)) '(Lsyl indNatCv (Lsyl anl (Lsyl anlr anr)))))) (list 'sylc 'absurd (sApp 'bkS_fgeFs '(La1i tu40) nX '(La1i (ax_mp tu40 ordIrrefl))) (list 'mpbid '(Lsyl word_ltCongL (Lsyl anl (Lsyl anr anr))) (u2 ltCfs)))))) (let* ((FW (list 'eord (list 'syl5 'anr (list 'eord (sElim '(i9) F1) F2)) (sElim '(r9 i9) F3)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18) (sExps 5 (sApp 'p4cS_fdvAt '(La1i p4cS_fencSet) (h 2) (list '!! 'iald 'c (list 'ibid FW (list 'exp BW))))))))))))))))))))
		# Table cell `(r, i)` of the image holds its declared value
		(theorem F p4cS_fdvTb ((L D class) (x set) (bound r i set))
			#"p4c_src L D -> word_below (bk_nt (p4_old D)) r -> word_below (bk_ncell (p4_old D)) i -> bk_nth (bk_tc (p4_old D) r) i x -> x_at (p4c_DV L D) (pAdd bk_fs (pAdd (pMul r (bk_ncell (p4_old D))) i)) = p4c_enc L D (bk_te (p4_old D) r) x"
			(mm1-proof
				(let* ((h (lambda (k) (sH 4 k))))
					(let*
						((nX
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2))) '(La1i pTheNat)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 3)))))
							(TE
								(lambda (R) (list 'Lsyl 'bkS_ffstCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))))
							(TC
								(lambda (R) (list 'Lsyl 'bkSc_k_bk_at_0 (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))))))
						(let* ((GE (sApp 'bkS_fgeFs '(La1i tu40) nX '(La1i (ax_mp tu40 ordIrrefl)))))
							(let*
								((GG (lambda (p) (list 'Lsyl p '(Lsyl anl (Lsyl anr anr))))) (RR '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (II '(Lsyl (bi2i mSetEq) anl)))
								(let* ((BW (list 'orrd (list '!! 'put 'r9 (list 'exp (list '!! 'put 'i9 (list 'exp (list 'iand (list 'iand (list 'mpbird '(Lsyl bkS_sbelowCong (Lsyl anl anr)) (GG (h 2))) (list 'mpbird '(Lsyl bkS_sbelowCong anl) (GG (h 3)))) (list 'iand (list 'opsSym (list 'Taddeq2d (list 'Taddeqd (list 'Lsyl 'Tmuleq1 RR) II))) (list 'mEqTrd '(Lsyl anr (Lsyl anr anr)) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'p4cS_fencCong (TE RR)) (list 'Lsyl 'p4cS_fencCongX (list 'mEqTrd (TC RR) (list 'mEqTrd (list 'Lsyl 'bkS_fatCong II) (list 'Lsyl 'bkS_nthAt (GG (h 4))))))))))))))))) (u (lambda (p) (sUp 1 p)))) (let* ((nX9 (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) '(La1i pTheNat)) '(Lsyl indNatCv (Lsyl anl (Lsyl anlr anr)))))) (let* ((INJ (sApp 'bkS_fcellInj '(La1i pTheNat) (list 'Lsyl 'anl (u (h 2))) '(Lsyl anl (Lsyl anll anr)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (u (h 3)))) '(Lsyl indNatCv (Lsyl anl (Lsyl anlr anr))) (list 'Lsyl 'anr (u (h 3))) '(Lsyl anr (Lsyl anlr anr)) (list 'wrLe_cancelD (u nX) nX9 '(La1i tu40) '(Lsyl anl (Lsyl anr anr)))))) (let* ((R9 (list 'opsSym (list 'Lsyl 'anl INJ))) (I9 (list 'opsSym (list 'Lsyl 'anr INJ)))) (let* ((FW (list 'eord (list 'syl5 'anl (list 'exp (list 'sylc 'absurd (u GE) 'anr))) (sElim '(r9 i9) (list 'mEqTrd '(Lsyl anr (Lsyl anr anr)) (list 'mEqTrd (list 'Lsyl 'p4cS_fencCong (TE R9)) (list 'Lsyl 'p4cS_fencCongX (list 'mEqTrd (TC R9) (list 'mEqTrd (list 'Lsyl 'bkS_fatCong I9) (list 'Lsyl 'bkS_nthAt (u (h 4)))))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (sExps 4 (sApp 'p4cS_fdvAt '(La1i p4cS_fencSet) (list 'sylc 'pAddNat '(La1i tu40) nX) (list '!! 'iald 'c (list 'ibid FW (list 'exp BW)))))))))))))))))
		# Parameters of block 0 have value types
		(theorem F p4cS_fsig0VT ((L D class) (t set) (bound i set))
			#"p4c_src L D -> word_below (bk_k L mz) i -> bk_nth (bk_sig L mz) i t -> bk_valTy t"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 1 (sH 3 k)))) (z0eq '(Lsyl anr anr)))
					(let*
						((blk
								(sApp 'p4cL_srcBlk (h 1) (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'word_ltCongL z0eq) (list 'Lsyl 'anr (list 'Lsyl 'anl (h 1))))))))
						(let*
							((inst (list 'Lmpd (list 'mpbird (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkSc_k_bk_k_1 z0eq)) (h 2)) (list 'Lsyl 'eal (list 'Lsyl 'anrr (list 'Lsyl 'anl blk))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
								(sExps 3 (list 'Lmpd '(La1i pZeroNat) (sElim '(z0) (list 'Lmpd inst (sElim '(t3) (list 'mpbid (list 'Lsyl 'bkS_fvalTyCong (sApp 'bkS_nthFun (list 'mpbid (list 'Lsyl 'bkS_LnthCongL (list 'Lsyl 'bkSc_k_bk_sig_1 (sUp 1 z0eq))) '(Lsyl anl anr)) (sUp 1 (h 3)))) '(Lsyl anr anr)))))))))))))
		# Every slot number below the total and past the startup is a slot position `p4c_idx L j m t q`
		(theorem F p4cS_idxCases
			((bound j m t q set) (G P wff) (L K class) (nK #"G -> pNat K") (lt #"G -> paLT K (p4c_total L)")
				(nk0 #"G -> ~ paLT K p4_k0")
				(h
					#"G /\ (K = p4c_idx L j m t q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) m) /\ (word_below (bk_gl L j m) t /\ word_below (p4c_size L j m t) q))) -> P"))
			#"G -> P"
			(mm1-proof
				(let* ((nat (lambda (p) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl p)))))
					(let*
						((BOUNDS
								(list 'iand '(iand (Lsyl anll (Lsyl anr (Lsyl anl anl))) (Lsyl anll (Lsyl anr anl))) (list 'iand '(Lsyl anll anr) (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'p4cL_szAt (nat '(Lsyl anll anr)))) '(Lsyl anlr anr)))))
							(EQ
								'(mEqTrd (Lsyl anr (Lsyl anr (Lsyl anl anl))) (Taddeq2d (mEqTrd (Lsyl anr (Lsyl anr anl)) (Taddeq2d (Lsyl anr anr)))))))
						(let*
							((B3 (list 'Lsyl 'h (list 'iand '(Lsyl anl (Lsyl anl (Lsyl anl anl))) (list 'iand (list 'mEqTrd '(opsSym (Lsyl anrr (Lsyl anl (Lsyl anl anl)))) (list 'mEqTrd (list 'Taddeq2d EQ) '(opsSym (Daddass (La1i p4cL_k0Nat) (La1i bkS_sumNat) (La1i (bkS_TaddNat bkS_sumNat)))))) BOUNDS))))
								# `K = p4_k0 + k8`, `k8` below the blocks' slots
								(LE '(Lmpd (sylc word_compare nK (La1i p4cL_k0Nat)) (eord (La1i Lid) (exp (sylc absurd (Lsyl nk0 anl) anr)))))
								(LT8
									'(casesd (exp anr)
										(exp (sylc absurd
											(sylc bkP4_leN (La1i p4cL_totalNat)
												(sylc p4cL_k0Le (La1i bkS_sumNat)
													(Lmpd (sylc bkS_Ttri (Lsyl indNatCv (Lsyl anrl anl)) (La1i bkS_sumNat)) (eord (La1i orcom) (exp (sylc absurd (Lsyl anr anl) anr))))))
											(mpbird (Lsyl word_ltCongL (Lsyl anrr anl)) (Lsyl lt (Lsyl anl anl))))))))
							(let*
								((S3 (sApp '(!! bkS_sumSplit i8 t q) (nat '(Lsyl anlr anr)) '(La1i pTheNat) '(La1i p4cL_szH) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_gszAt (nat '(Lsyl anll anr)))) '(Lsyl anr (Lsyl anlr anr))))))
								(let* ((S2 (sApp '(!! bkS_sumSplit i8 m b) (nat '(Lsyl anlr anr)) '(Lsyl pSuccNat (La1i pTheNat)) '(La1i p4cL_gszH) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_bszAt (nat '(Lsyl anll anr)))) '(Lsyl anr (Lsyl anlr anr)))))) (with-dummies (aux1 aux2) (list 'Lmpd LE (sElim '(k8) (list 'Lmpd (sApp '(!! bkS_sumSplit i8 j a) '(Lsyl indNatCv anrl) '(La1i bkL_lenNat) '(La1i p4cL_bszH) LT8) (sElim '(j a) (list 'Lmpd S2 (sElim '(m b) (list 'Lmpd S3 (sElim '(t q) B3))))))))))))))))
		(theorem F p4cS_bsLe ((L D class) (r set))
			#"p4c_src L D -> word_below (bk_nb L) r -> word_le (p4c_bs L r) (p4c_total L)"
			(with-dummies (aux1)
				(list 'exp
					(list 'sylc 'bkS_leW '(La1i p4cL_bsNat)
						(list 'sylc 'p4cL_k0Le '(La1i bkS_sumNat)
							(sApp 'bkS_sumLe '(Lsyl indNatCv (Lsyl anl anr)) '(La1i bkL_lenNat) '(La1i p4cL_bszH)
								'(orld (Lsyl anr anr))))))))
		(theorem F p4cS_ca0Lt ((L D class)) #"p4c_layout L D -> paLT (p4c_ca L mz) u80000000"
			(let* ((nca '(sylc p4c_caNat anl (La1i pZeroNat))))
				(list 'bkS_Tsyl3 'ordTrans nca
					(list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 nca))
						(list 'bkS_Tsyl3 'wrW_ltAddL '(La1i pZeroNat) nca (list 'La1i (bkM-lt 0 8))))
					(list 'bkS_Tsyl3 'p4c_caLt 'Lid '(La1i pZeroNat)
						(list 'La1i (bkMp 'wrW_ltAddR 'pZeroNat '(ax_mp bkL_lenNat bkMe_mulNat) (bkM-lt 0 64)))))))
		(theorem F p4cS_addrW ((L D K class))
			#"p4c_layout L D -> pNat K -> word_le K (p4c_total L) -> pNat (bk_addr K) /\ paLT (bk_addr K) u80000000"
			(let*
				((nA '(Lsyl bk_addrNat anlr))
					(CA '(opsSym (mEqTrd (Taddeq2d (Dmul02 (La1i tu8))) (Dadd02 (La1i p4cL_caBase))))))
				(sExps 3
					(list 'iand nA
						(list 'bkS_Tsyl3 'bkL_leLt nA '(sylc bkS_addrLe anlr anr)
							(list 'mpbird (list 'Lsyl 'word_ltCongL CA) '(Lsyl p4cS_ca0Lt anll)))))))
		# The block of a code value
		(theorem F p4cS_codeR ((L D class) (t s x set) (bound r set))
			#"p4c_src L D -> t = ir_tCode s -> ir_val word_V (bk_prog L) t x -> E. r (word_below (bk_nb L) r /\ bk_bv L r = x)"
			(mm1-proof
				(let* ((AT '(mEqTrd (Lsyl bkS_nthAt (Lsyl anr anr)) (Lsyl anl (Lsyl anr anl)))))
					(let*
						((BODY
								(list 'Lmpd (list 'iand '(Lsyl anl anr) (list 'Lsyl 'anl (list 'Lsyl 'bkS_fblockParts AT))) '(La1i (!! put r (exp (mpbird (Lsyl bkS_jBlkP anl) anr)))))))
						(refine
							(sExps 3
								(list 'Lmpd '(sylc irt_codeVal anlr anr) (sElim '(b) (list 'Lmpd 'anr (sElim '(y9) (list 'Lmpd '(mpbid (La1i bkS_fprogEl) (Lsyl anr anr)) (sElim '(r9) BODY))))))))))))
		(theorem F p4cS_encWord ((L D W X class) (hW #"ir_isSet W")) #"p4c_enc L D (ir_tWord W) X = X"
			(let ((other (lambda (k t) (tags-ne 0 'hW k t))))
				`(Teqtr (ax_mp (!! nexi s ,(other 1 'ir_setIsSet)) wr_iteF) @ Teqtr
					(ax_mp (!! nexi w (!! nexi e ,(other 3 '(ir_pairIsSet ir_setIsSet ir_setIsSet)))) wr_iteF)
					(ax_mp (!! nexi w ,(other 2 'ir_setIsSet)) wr_iteF))))
		(theorem F p4cS_encW1 ((L D X class)) #"p4c_enc L D (ir_tWord ir_w1) X = X"
			'(p4cS_encWord ir_czIsSet))
		(theorem F p4cS_encW8 ((L D X class)) #"p4c_enc L D (ir_tWord ir_w8) X = X"
			'(p4cS_encWord ir_n1IsSet))
		(theorem F p4cS_encW64 ((L D X class)) #"p4c_enc L D (ir_tWord ir_w64) X = X"
			'(p4cS_encWord ir_n2IsSet))
		(theorem F p4cS_encW ((L D class) (t x set))
			#"p4c_layout L D -> bk_valTy t -> ir_val word_V (bk_prog L) t x -> x_word (p4c_enc L D t x)"
			(mm1-proof
				(let*
					((W
							(lambda (enc val ww)
								(list 'exp (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'mEqTrd '(Lsyl p4cS_fencCong anr) (list 'La1i enc))) (list 'Lsyl ww (list 'mpbid (list 'Lsyl val 'anr) '(Lsyl anr anl)))))))
						(src3 '(Lsyl anl (Lsyl anll (Lsyl anl anl)))))
					(let*
						((EQ
								(list 'mEqTrd '(Lsyl wr_iteT (Lsyl (!! iex s) (Lsyl anr anl))) (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'p4cLc_k_bs_1 (sApp 'p4cS_jBlkEq src3 '(Lsyl anl anr) '(Lsyl anr anr))))))
							(AW
								(sApp 'p4cS_addrW '(Lsyl anll (Lsyl anl anl)) '(La1i p4cL_bsNat) (sApp 'p4cS_bsLe src3 '(Lsyl anl anr)))))
						(let*
							((CODE (sElim '(s) (list 'Lmpd (sApp 'p4cS_codeR '(Lsyl anl (Lsyl anll anl)) 'anr '(Lsyl anr anl)) (sElim '(r) (list 'mpbird (list 'Lsyl 'bkS_xwCong EQ) (list 'sylc 'bkS_31w (list 'Lsyl 'anl AW) (list 'Lsyl 'anr AW))))))))
							(with-dummies (aux1 aux2)
								(sExps 3 (list 'Lmpd 'anlr (list 'eord (list 'eord (W 'p4cS_encW1 'bkS_valW1 'bkS_w1W) (W 'p4cS_encW64 'bkS_valW64 'bkS_w64W)) CODE)))))))))
		# Every initial data cell value is a word
		(theorem F p4cS_dcW ((L D C class) (v set)) #"p4c_layout L D -> p4c_dcell L D C v -> x_word v"
			(mm1-proof
				(let* ((DO (lambda (src) (list 'Lsyl 'p4cL_srcData src))))
					(let*
						((ENT (lambda (src) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (DO src))))))
							(TABS (lambda (src) (list 'Lsyl 'anr (list 'Lsyl 'anr (DO src))))))
						(let*
							((FZ '(exp (mpbird (Lsyl bkS_xwCong (Lsyl anr anr)) (La1i bkS_x0W))))
								(FI (sElim '(i9) (list 'Lmpd (list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'eal (ENT '(Lsyl anl anll)))) (sElim '(t9 x9) (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'mEqTrd '(Lsyl anr (Lsyl anr anl)) '(mEqTrd (Lsyl p4cS_fencCong (Lsyl bkS_nthAt (Lsyl anll anr))) (Lsyl p4cS_fencCongX (Lsyl bkS_nthAt (Lsyl anlr anr)))))) (sApp 'p4cS_encW '(Lsyl anll anl) (sApp 'p4cS_fsig0VT '(Lsyl anl (Lsyl anll anl)) '(Lsyl anll (Lsyl anr anl)) '(Lsyl anll anr)) '(Lsyl anr anr)))))))
								(TR (list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'eal (list 'Lsyl 'anr (TABS '(Lsyl anl anll)))))))
							(let*
								((TB (sElim '(r9 i9) (list 'Lmpd (list 'Lmpd '(Lsyl anlr anr) (list 'Lsyl 'eal (list 'Lsyl 'anrr TR))) (sElim '(x9 t9) (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'mEqTrd '(Lsyl anrr (Lsyl anr anl)) '(mEqTrd (Lsyl p4cS_fencCongX (Lsyl bkS_nthAt (Lsyl anll anr))) (Lsyl p4cS_fencCong (opsSym (Lsyl anlr anr)))))) (sApp 'p4cS_encW '(Lsyl anll anl) (list 'mpbird '(Lsyl bkS_fvalTyCong (Lsyl anlr anr)) (list 'Lsyl 'anll (list 'Lsyl TR 'anl))) '(Lsyl anr anr))))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (list 'exp (list 'Lmpd 'anr (list 'eord (list 'syl5 'anr (list 'eord FI FZ)) TB))))))))))
		(theorem F p4cS_dcII ((L D C class) (v w i j set))
			#"pNat C -> ((word_below (bk_k L mz) i /\ pAdd (pAdd C i) u1 = bk_k L mz) /\ v = p4c_enc L D (bk_at (bk_sig L mz) i) (bk_at (bk_dp (p4_old D)) i)) -> ((word_below (bk_k L mz) j /\ pAdd (pAdd C j) u1 = bk_k L mz) /\ w = p4c_enc L D (bk_at (bk_sig L mz) j) (bk_at (bk_dp (p4_old D)) j)) -> v = w"
			(let*
				((nC 'anll) (ni '(Lsyl indNatCv (Lsyl anl (Lsyl anll anlr))))
					(nj '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr)))))
				(let* ((nCi (list 'sylc 'pAddNat nC ni)) (nCj (list 'sylc 'pAddNat nC nj)))
					(let*
						((S1
								(list 'wrLe_cancelD nCi nCj '(La1i tu1) (list 'mEqTrd (list 'Daddcom '(La1i tu1) nCi) (list 'mEqTrd '(mEqTrd (Lsyl anlr anlr) (opsSym (Lsyl anlr anr))) (list 'Daddcom nCj '(La1i tu1)))))))
						(let* ((IJ (list 'wrLe_cancelD ni nj nC S1)))
							(sExps 3
								(list 'mEqTrd '(Lsyl anr anlr) (list 'mEqTrd (list 'Lsyl 'p4cS_fencCong (list 'Lsyl 'bkS_fatCong IJ)) (list 'mEqTrd (list 'Lsyl 'p4cS_fencCongX (list 'Lsyl 'bkS_fatCong IJ)) '(opsSym (Lsyl anr anr)))))))))))
		(theorem F p4cS_dcFF ((L D C class) (v w set) (bound i j set))
			#"pNat C -> (E. i ((word_below (bk_k L mz) i /\ pAdd (pAdd C i) u1 = bk_k L mz) /\ v = p4c_enc L D (bk_at (bk_sig L mz) i) (bk_at (bk_dp (p4_old D)) i)) \/ (~ paLT C (bk_k L mz) /\ v = mz)) -> (E. j ((word_below (bk_k L mz) j /\ pAdd (pAdd C j) u1 = bk_k L mz) /\ w = p4c_enc L D (bk_at (bk_sig L mz) j) (bk_at (bk_dp (p4_old D)) j)) \/ (~ paLT C (bk_k L mz) /\ w = mz)) -> v = w"
			(mm1-proof
				(let*
					((X11 (sApp 'p4cS_dcII 'anll 'anlr 'anr))
						(X12
							(list 'exp
								(list 'sylc 'absurd '(Lsyl anl anr) (sApp 'bkS_ltK 'anll '(Lsyl indNatCv (Lsyl anl (Lsyl anll anlr))) '(Lsyl anlr anlr)))))
						(X21
							(list 'sylc 'absurd '(Lsyl anl anlr)
								(sApp 'bkS_ltK 'anll '(Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) '(Lsyl anlr anr))))
						(X22 '(exp (mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr))))))
					(refine
						(list 'eord (sElim '(i) (list 'eord (sElim '(j) X11) X12))
							(list 'exp (list 'eord (sElim '(j) X21) X22)))))))
		(theorem F p4cS_dcTT ((L D C class) (v w set) (bound r i r2 i2 set))
			#"p4c_src L D -> ((word_below (bk_nt (p4_old D)) r /\ word_below (bk_ncell (p4_old D)) i) /\ (C = pAdd bk_fs (pAdd (pMul r (bk_ncell (p4_old D))) i) /\ v = p4c_enc L D (bk_te (p4_old D) r) (bk_at (bk_tc (p4_old D) r) i))) -> ((word_below (bk_nt (p4_old D)) r2 /\ word_below (bk_ncell (p4_old D)) i2) /\ (C = pAdd bk_fs (pAdd (pMul r2 (bk_ncell (p4_old D))) i2) /\ w = p4c_enc L D (bk_te (p4_old D) r2) (bk_at (bk_tc (p4_old D) r2) i2))) -> v = w"
			(mm1-proof
				(let*
					((nX
							(lambda (rp ip)
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl rp)) '(La1i pTheNat)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl ip)))))
						(rA '(Lsyl anll anlr)) (iA '(Lsyl anlr anlr)) (rB '(Lsyl anll anr))
						(iB '(Lsyl anlr anr)))
					(let*
						((XEQ
								(list 'wrLe_cancelD (nX rA iA) (nX rB iB) '(La1i tu40) '(mEqTrd (opsSym (Lsyl anrl anlr)) (Lsyl anrl anr)))))
						(let*
							((INJ (sApp 'bkS_fcellInj '(La1i pTheNat) (list 'Lsyl 'anl rA) (list 'Lsyl 'anl rB) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl iA)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl iB)) (list 'Lsyl 'anr iA) (list 'Lsyl 'anr iB) XEQ)))
							(let* ((R (list 'Lsyl 'anl INJ)) (I (list 'Lsyl 'anr INJ)))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27) (sExps 3 (list 'mEqTrd '(Lsyl anrr anlr) (list 'mEqTrd (list 'Lsyl 'p4cS_fencCong (list 'Lsyl 'bkS_ffstCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))) (list 'mEqTrd (list 'Lsyl 'p4cS_fencCongX (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_at_0 (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fsndCong (list 'Lsyl 'bkS_fatCong R)))) (list 'Lsyl 'bkS_fatCong I))) '(opsSym (Lsyl anrr anr)))))))))))))
		(theorem F p4cS_dcFun ((L D C class) (v w set))
			#"p4c_src L D -> pNat C -> p4c_dcell L D C v -> p4c_dcell L D C w -> v = w"
			(mm1-proof
				(let*
					((nX
							(lambda (rp ip)
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl rp)) '(La1i pTheNat)) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl ip)))))
						(up (lambda (p) (list 'Lsyl p '(Lsyl anl anl)))))
					(let*
						((FF (sApp 'p4cS_dcFF (up (sH 4 2)) '(Lsyl anr (Lsyl anr anl)) '(Lsyl anr anr)))
							(FT
								(list 'sylc 'absurd (sApp 'bkS_fsNlt (nX '(Lsyl anll anr) '(Lsyl anlr anr)) '(Lsyl anrl anr)) '(Lsyl anl (Lsyl anr anl))))
							(TF
								(list 'sylc 'absurd (sApp 'bkS_fsNlt (nX '(Lsyl anll (Lsyl anr anl)) '(Lsyl anlr (Lsyl anr anl))) '(Lsyl anrl (Lsyl anr anl))) '(Lsyl anl anr)))
							(TT (sApp 'p4cS_dcTT (up (sH 4 1)) '(Lsyl anr anl) 'anr)))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(sExps 4
								(list 'Lmpd (sH 4 3) (list 'eord (list 'exp (list 'Lmpd (list 'Lsyl (sH 4 4) 'anl) (list 'eord (list 'exp FF) (sElim '(r8 i8) FT)))) (sElim '(r9 i9) (list 'Lmpd (list 'Lsyl (sH 4 4) 'anl) (list 'eord (list 'exp TF) (sElim '(r8 i8) TT))))))))))))
		# The initial value of every data cell is a word
		(theorem F p4cS_dvEx ((L D C class) (m z set) (bound v set))
			#"m = C -> E. v (bytes_at (p4c_DV L D) m v /\ z es. v) -> E. v p4c_dcell L D C v"
			(mm1-proof
				(let*
					((REL
							'(La1i
								(!! relationAt a8 b8 (exp (bitrd (Lsyl p4cSc_k_dcell_2 (Lsyl (bi2i mSetEq) anl)) (Lsyl p4cSc_k_dcell_3 (Lsyl (bi2i mSetEq) anr))))))))
					(refine
						(list '!! 'eximd 'v
							(list 'exp
								(list 'mpbid '(Lsyl p4cSc_k_dcell_2 anl) (list 'mpbid REL '(Lsyl anl anr)))))))))
		(theorem F p4cS_dvNone ((L D C class) (bound v set))
			#"pNat C -> ~ E. v p4c_dcell L D C v -> x_at (p4c_DV L D) C = mz"
			(list 'exp
				(list '!! 'opsUseNat 'm 'anl
					(list 'mEqTrd '(Lsyl x_atCong (opsSym anrr))
						(list '!! 'iald 'z
							(list 'binthd (list 'mtbird '(La1i (!! x_atEdge v)) '(mtd (Lsyl anr anl) (Lsyl p4cS_dvEx anrr))) '(La1i bkS_TnoMz)))))))
		(theorem F p4cS_dvW ((L D C class)) #"p4c_layout L D -> pNat C -> x_word (x_at (p4c_DV L D) C)"
			(mm1-proof
				(let*
					((FDVU
							(list '!! 'iald 'c
								(list 'ibid (list 'exp (sApp 'p4cS_dcFun '(Lsyl anl (Lsyl anll anl)) '(Lsyl anlr anl) 'anr '(Lsyl anr anl))) '(exp (mpbird (Lsyl p4cSc_k_dcell_3 anr) (Lsyl anr anl)))))))
					(let* ((AT (sApp 'p4cS_fdvAt '(La1i (!! put1 e (bi2i mSetEq))) 'anlr FDVU)))
						(refine
							(sExps 2
								(list 'casesd (sElim '(v) (list 'mpbird (list 'Lsyl 'bkS_xwCong AT) (sApp 'p4cS_dcW 'anll 'anr))) (list 'exp (list 'mpbird (list 'Lsyl 'bkS_xwCong (sApp 'p4cS_dvNone '(Lsyl anr anl) 'anr)) '(La1i bkS_x0W))))))))))
		# An operation node is a supported operation
		(theorem F p4cS_fopOk ((L D class) (j M T f a k set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f a k -> p4c_op0 L D j M T \/ p4c_op1 L D j M T"
			(mm1-proof
				(let*
					((no
							(lambda (ne n . p)
								(list 'sylc 'absurd (list 'La1i ne) (list 'mEqTrd (list 'opsSym (list 'Lsyl (sH 5 5) n)) (if (mm1-null? p) '(Lsyl anl anr) 'anr))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						(sExps 5
							(list 'Lmpd (sApp 'p4c_kind (sH 5 1) (sH 5 2) (sH 5 3) (sH 5 4))
								(list 'eord (list 'eord (list 'syl5 'anl (list 'eord (list 'eord '(La1i orl) (sElim '(f2 a2 k2) (no 'sem_neOE 'anl))) (list 'eord '(La1i orr) (sElim '(f2 a2 k2) (no 'sem_neOE 'anl))))) (list 'syl5 'anr (sElim '(x9 b9 d9) (no 'sem_neOB 'anl)))) (list 'syl5 'anr (list 'eord (sElim '(x9 a9) (no 'sem_neOJ 'anl 'r)) (sElim '(x9) (no 'sem_neOX 'anl 'r)))))))))))
		(def F local p4cS_fk3 ((L J M T class) (f a set) (dummy x y set)) wff
			#"(f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fLtU64) /\ E. x E. y (a = ir_l2 x y /\ (p4c_arg L J M T x (ir_tWord ir_w64) /\ p4c_arg L J M T y (ir_tWord ir_w64)))")
		(def F local p4cS_fk6 ((L J M T class) (f a set) (dummy e x y set)) wff
			#"E. e (f = ir_fGet e /\ E. x E. y (a = ir_l2 x y /\ (p4c_arg L J M T x (ir_tTable ir_w64 e) /\ p4c_arg L J M T y (ir_tWord ir_w64))))")
		(def F local p4cS_fokC ((L D J M T class) (f a set)) wff
			#"bkS_fk1 f a \/ bkS_fk2 f a \/ p4cS_fk3 L J M T f a \/ bkS_fk4 L f a \/ bkS_fk5 (p4_old D) f a \/ p4cS_fk6 L J M T f a")
		(theorem F p4cS_fokT ((L D J M T class) (f a f1 a1 set))
			#"f1 = f -> a1 = a -> p4cS_fokC L D J M T f1 a1 -> p4cS_fokC L D J M T f a"
			(mm1-proof
				(let* ((F% '(Lsyl Teqeq1 anl)) (A '(Lsyl Teqeq1 anr)))
					(let*
						((c1 (list 'exeqd (list 'aneq1d (list 'aneqd F% A))))
							(c3
								(list 'aneqd (list 'oreqd (list 'oreqd (list 'oreqd F% F%) F%) F%) (list 'exeqd (list 'exeqd (list 'aneq1d A)))))
							(c4 (list 'exeqd (list 'exeqd (list 'aneq1d (list 'aneqd F% A)))))
							(c6 (list 'exeqd (list 'aneqd F% (list 'exeqd (list 'exeqd (list 'aneq1d A)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
							(list 'exp
								(list 'bi1d (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd c1 c1) c3) c4) c4) c6))))))))
		(theorem F p4cS_fokE ((L D J M T class) (f a k set))
			#"p4c_op0 L D J M T -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs /\ p4cS_fokC L D J M T f a"
			(mm1-proof
				(let* ((inj '(Lsyl sem_injO (mEqTrd (opsSym (Lsyl anr anl)) anrl))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(sExps 2
							(list 'Lmpd (sH 2 1)
								(sElim '(f1 a1 k1) (list 'iand '(Lsyl anl anrr) (sApp 'p4cS_fokT (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anll inj)) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anlr inj)) '(Lsyl anr anrr))))))))))
		(theorem F p4cS_ftix ((L D H class) (bound r set))
			#"p4c_src L D -> word_below (bk_nt (p4_old D)) r -> bk_th (p4_old D) r = H -> bk_tix (p4_old D) H = r"
			(mm1-proof
				(let*
					((src '(Lsyl anll (Lsyl anl anl))) (wbr '(Lsyl anlr (Lsyl anl anl)))
						(thr '(Lsyl anr (Lsyl anl anl))))
					(let*
						((TB
								(list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'p4cL_srcData src))))))
						(let*
							((FW (list 'Lmpd (list 'mEqTrd '(Lsyl anr anr) (list 'opsSym thr)) (list 'Lmpd wbr (list 'Lsyl 'eal (list 'Lsyl 'anrl (list 'Lmpd '(Lsyl anl anr) (list 'Lsyl 'eal TB)))))))
								(BW (list 'iand (list 'mpbird '(Lsyl bkS_sbelowCong (Lsyl (bi1i mSetEq) anr)) wbr) (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fatCong anr)) thr))))
							(with-dummies (aux1 aux2 aux3 aux4)
								(sExps 3 (list 'sylc '(bkS_Tthe bkS_ftixP) '(Lsyl indNatCv (Lsyl anl anlr)) (list '!! 'iald 'y (list 'exp (list 'ibid (list 'exp FW) (list 'exp BW))))))))))))))
