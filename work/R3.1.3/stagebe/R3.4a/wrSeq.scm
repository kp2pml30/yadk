# Transpiled once from R3.1.3/stagebe/R3.4a/wrSeq.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.4a wrSeq)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 x folds) F) R3.1.3/stagebe/R3.2.3/x/folds:))
	(export F r34w-ind)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.4a/wrSeq"))
		(import-unit F R3.1.3/stagebe/R3.2.3/x/folds:F)
		# Folds of `N` slots (cells) whose entries are 10 (8) octets are `10 N` (`8 N`) octets, by induction on `N`
		(define (r34w-ind cong zero succ w nw sy)
			(mm1-lazy
				(let*
					((CONG
							(list 'imeqd '(oreqd word_ltCongL Teqeq1)
								(list 'bitrd (list 'Lsyl 'wrW_seqCongM cong) '(Lsyl xSqCong Tmuleq2))))
						(Gp '(Lsyl anl anll)) (ny '(Lsyl anr anll)))
					(let*
						((YLT
								(list 'Lmpd 'anr (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (list 'Lsyl ny 'anl) (list 'Lsyl 'ordLtSuccSelf (list 'Lsyl ny 'anl)) 'anr)) (list 'exp (list 'mpbid '(Lsyl ordLtCongR anr) (list 'Lsyl 'ordLtSuccSelf (list 'Lsyl ny 'anl))))))))
						(let ((IH (list 'Lmpd (list 'orld YLT) 'anlr)))
							(tac-bind (mm1-call sy YLT Gp)
								(lambda (SY) (let* ((BODY (list 'mpbird (list 'Lsyl 'wrW_seqCongM (list succ ny SY)) (list 'mpbid (list 'Lsyl 'xSqCong (list 'opsSym (list 'DmulS2 (list 'La1i nw) ny))) (list 'sylc 'bytes_catSeq IH SY)))) (BASE (list 'La1i (list 'La1i (list 'mpbir (list 'wrW_seqCongM zero) (list 'mpbir (list 'xSqCong (list 'Tmul0 nw)) 'bytes_emptySeq)))))) (refine (list 'Lmpd '(orrd (La1i mEqId)) (list 'Lmpd 'n (list '!! 'interpIndD 'x9 'y9 CONG CONG CONG CONG BASE (list 'exp (list 'exp BODY))))))))))))))
		# Entries `0 .. N - 1` of `E` are 10-octet slots; of `V` words, and their 8 octets
		(def F r34w_slotsOk ((E N class) (dummy y set)) wff
			#"A. y (word_below N y -> bytes_seq (x_at E y) bk_ten)")
		(def F r34w_cellsW ((V N class) (dummy y set)) wff #"A. y (word_below N y -> x_word (x_at V y))")
		(def F r34w_cellsOk ((V N class) (dummy y set)) wff
			#"A. y (word_below N y -> bytes_seq (wr_le64 (x_at V y)) u8)")
		(theorem F r34w_preSeq ((G wff) (E N class) (h #"G -> r34w_slotsOk E N") (n #"G -> pNat N"))
			#"G -> bytes_seq (xg_pre E N) (pMul bk_ten N)"
			(mm1-proof
				(r34w-ind 'xg_preCong 'xg_preZero 'xg_preSuccD 'bk_ten 'bkL_tenNat
					(lambda (YLT Gp)
						(list 'Lmpd (list 'iand '(Lsyl bkS_Tfin (Lsyl anr anll)) YLT)
							(list 'Lsyl '(!! eal y9) (list 'Lsyl 'h Gp)))))))
		(theorem F r34w_dpreSeq ((G wff) (V N class) (h #"G -> r34w_cellsOk V N") (n #"G -> pNat N"))
			#"G -> bytes_seq (xg_dpre V N) (pMul u8 N)"
			(mm1-proof
				(r34w-ind 'xg_dpreCong 'xg_dpreZero 'xg_dpreSuccD 'u8 'tu8
					(lambda (YLT Gp)
						(list 'Lmpd (list 'iand '(Lsyl bkS_Tfin (Lsyl anr anll)) YLT)
							(list 'Lsyl '(!! eal y9) (list 'Lsyl 'h Gp)))))))
		# The code is `10 T + 8 C` octets once every slot is 10 octets and every data cell value a word
		(theorem F r34w_codeSeq ((L D class))
			#"r34w_slotsOk (bk_E L D) (bk_total L) -> r34w_cellsW (bk_DV L D) (bk_ncells D) -> bytes_seq (bk_code L D) (pAdd (pMul bk_ten (bk_total L)) (pMul u8 (bk_ncells D)))"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ mpbird (La1i (wrW_seqCongM xg_code)) @ sylc bytes_catSeq
					(r34w_preSeq anl (La1i bkL_totalNat))
					(r34w_dpreSeq
						(!! iald y9 @ exp @ Lmpd (Lmpd anr (Lsyl (!! eal y9) (Lsyl anr anl)))
							(exp @ sylc wr_le64Seq (Lsyl anl anr) (Lsyl anr anr)))
						(sylc pAddNat (La1i tu40) (sylc pMulNat (La1i bkL_lenNat) (La1i pTheNat)))))))))
