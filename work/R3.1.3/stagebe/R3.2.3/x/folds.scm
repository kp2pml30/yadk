# Transpiled once from R3.1.3/stagebe/R3.2.3/x/folds.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 x folds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xiLib) F) R3.1.3/stagebe/R3.2.3/x/xiLib:)
		(only (R3.1.3 stagebe R3.2.3 x xiLib) xic-cong xic-tab))
	(export F xg-bodyD)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/x/folds"))
		(import-unit F R3.1.3/stagebe/R3.2.3/x/xiLib:F)
		# The code as a fold over the slots: the first `N` slots
		(def F xg_pre ((E N class) (dummy b i j k set)) class
			#"relationClass i b (E. k E. j ((word_below N k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b)))")
		# The data as a fold over the cells: the first `N` cells, eight octets each
		(def F xg_dpre ((V N class) (dummy b c i j set)) class
			#"relationClass i b (E. c E. j ((word_below N c /\ word_below u8 j) /\ (pAdd (pMul u8 c) j = i /\ bytes_at (wr_le64 (x_at V c)) j b)))")
		(theorem F xg_preCong ((E N N2 class)) #"N = N2 -> xg_pre E N = xg_pre E N2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'xg_pre 1))))
		(theorem F xg_dpreCong ((V N N2 class)) #"N = N2 -> xg_dpre V N = xg_dpre V N2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'xg_dpre 1))))
		(theorem F xg_preBit ((E N class) (i b set) (bound k j set))
			#"bytes_at (xg_pre E N) i b <-> E. k E. j ((word_below N k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b))"
			'(!! relationAt x y @ exp @ !! exeqd k @ !! exeqd j @ aneq2d @ aneqd
				(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeR anr)))
		(theorem F xg_dpreBit ((V N class) (i b set) (bound c j set))
			#"bytes_at (xg_dpre V N) i b <-> E. c E. j ((word_below N c /\ word_below u8 j) /\ (pAdd (pMul u8 c) j = i /\ bytes_at (wr_le64 (x_at V c)) j b))"
			'(!! relationAt x y @ exp @ !! exeqd c @ !! exeqd j @ aneq2d @ aneqd
				(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeR anr)))
		(define (xg-bodyD at)
			(let* ((ls '(sylc xi_ltSucc (Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) (Lsyl nn anl))))
				(let*
					((split
							(list 'exp
								(list 'Lmpd (list 'mpbid ls '(Lsyl (Lsyl anr anll) anr)) (list 'eord '(Lsyl (exp (orld (iand (iand (iand (Lsyl anl (Lsyl anll anl)) anr) (Lsyl anlr anl)) (Lsyl anr anl)))) anr) (list 'Lsyl (list 'exp (list 'orrd (list 'iand 'anr (list 'iand (list 'mpbid at '(Lsyl anrr anl)) '(mEqTrd (opsSym (Lsyl Taddeq1 (Lsyl Tmuleq2 anr))) (Lsyl anrl anl)))))) 'anr)))))
						(low '(ax_mp tru (eord (La1i orl) (La1i (Lsyl orr (!! eex k (!! eximi j anr)))))))
						(H
							(list 'iand
								'(iand (iand (bytes_catFin (Lsyl nn anll) (Lsyl Teqcom anr)) (mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf (Lsyl nn anll)))) (Lsyl anl (sylc bytes_bound (Lsyl s anll) (Lsyl anl (Lsyl anr anl)))))
								(list 'iand '(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq2 anr)) (Lsyl anr (Lsyl anr anl))) (list 'mpbird at '(Lsyl anl (Lsyl anr anl)))))))
					(list 'ibid
						(list 'syl6 low
							(list 'syl6 '(bi1i exor)
								(list 'syl6 '(!! eximi k (bi1i exor)) (list '!! 'eximd 'k (list '!! 'eximd 'j split)))))
						(list 'eord
							'(!! eximd k
								(!! eximd j (exp (iand (iand (iand (Lsyl anl (Lsyl anll anr)) (mpbird (sylc xi_ltSucc (Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) (Lsyl nn anl)) (orld (Lsyl anr (Lsyl anll anr))))) (Lsyl anlr anr)) (Lsyl anr anr)))))
							(list 'syl6 'excom
								(list '!! 'eximd 'j (list 'exp (list 'Lmpd '(Lsyl xi_natSet (Lsyl nn anl)) (list '!! 'eximd 'k (list 'exp H)))))))))))
		(theorem F xg_preBodyD
			((G wff) (E N class) (bound i b k j set) (nn #"G -> pNat N")
				(s #"G -> bytes_seq (x_at E N) bk_ten"))
			#"G -> (E. k E. j ((word_below (ms N) k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b)) <-> (E. k E. j ((word_below N k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b)) \/ E. j (bytes_at (x_at E N) j b /\ pAdd (pMul bk_ten N) j = i)))"
			(xg-bodyD '(Lsyl wrW_atCongM (Lsyl x_atCong anr))))
		(theorem F xg_dpreBodyD
			((G wff) (V N class) (bound i b k j set) (nn #"G -> pNat N")
				(s #"G -> bytes_seq (wr_le64 (x_at V N)) u8"))
			#"G -> (E. k E. j ((word_below (ms N) k /\ word_below u8 j) /\ (pAdd (pMul u8 k) j = i /\ bytes_at (wr_le64 (x_at V k)) j b)) <-> (E. k E. j ((word_below N k /\ word_below u8 j) /\ (pAdd (pMul u8 k) j = i /\ bytes_at (wr_le64 (x_at V k)) j b)) \/ E. j (bytes_at (wr_le64 (x_at V N)) j b /\ pAdd (pMul u8 N) j = i)))"
			(xg-bodyD '(Lsyl wrW_atCongM (Lsyl wrCode_le64Cong (Lsyl x_atCong anr)))))
		(theorem F xg_preSuccD
			((G wff) (E N class) (n #"G -> pNat N") (s #"G -> bytes_seq (x_at E N) bk_ten"))
			#"G -> xg_pre E (ms N) = bytes_cat (xg_pre E N) (pMul bk_ten N) (x_at E N)"
			'(!! mAbsCond aux1
				(exeqd (exeqd (aneq2d (bitrd (!! xg_preBodyD aux2 aux3 aux4 aux5 n s) (oreqd (La1i (bicom xg_preBit)) biidd)))))))
		(theorem F xg_dpreSuccD
			((G wff) (V N class) (n #"G -> pNat N") (s #"G -> bytes_seq (wr_le64 (x_at V N)) u8"))
			#"G -> xg_dpre V (ms N) = bytes_cat (xg_dpre V N) (pMul u8 N) (wr_le64 (x_at V N))"
			'(!! mAbsCond aux1
				(exeqd (exeqd (aneq2d (bitrd (!! xg_dpreBodyD aux2 aux3 aux4 aux5 n s) (oreqd (La1i (bicom xg_dpreBit)) biidd)))))))
		(theorem F xg_preSucc ((E N class) (n #"pNat N") (s #"bytes_seq (x_at E N) bk_ten"))
			#"xg_pre E (ms N) = bytes_cat (xg_pre E N) (pMul bk_ten N) (x_at E N)"
			'(ax_mp tru (xg_preSuccD (La1i n) (La1i s))))
		(theorem F xg_dpreSucc
			((V N class) (n #"pNat N") (nv #"pNat (x_at V N)") (lv #"paLT (x_at V N) word_mod64"))
			#"xg_dpre V (ms N) = bytes_cat (xg_dpre V N) (pMul u8 N) (wr_le64 (x_at V N))"
			'(ax_mp tru (xg_dpreSuccD (La1i n) (La1i (ax_mp lv (ax_mp nv wr_le64Seq))))))
		(theorem F xg_preZero ((E class)) #"xg_pre E mz = bytes_empty"
			'(!! ax_gen z
				(ibii
					(Lsyl
						(!! eex a
							(!! eex b (Lsyl (!! eex k (!! eex j (Lsyl (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr) (Lsyl anl anl)))) anr)))
						(bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		(theorem F xg_dpreZero ((V class)) #"xg_dpre V mz = bytes_empty"
			'(!! ax_gen z
				(ibii
					(Lsyl
						(!! eex a
							(!! eex b (Lsyl (!! eex c (!! eex j (Lsyl (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr) (Lsyl anl anl)))) anr)))
						(bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		# The code: the slots, then the data cells at octet `10 T`
		(theorem F xg_codeR ((V T C class) (i b set) (bound c j m set))
			#"E. c E. j ((word_below C c /\ word_below u8 j) /\ (pAdd (pMul bk_ten T) (pAdd (pMul u8 c) j) = i /\ bytes_at (wr_le64 (x_at V c)) j b)) <-> E. m (bytes_at (xg_dpre V C) m b /\ pAdd (pMul bk_ten T) m = i)"
			'(ibii
				(!! eex c
					(!! eex j
						(Lmpd
							(Lsyl xi_natSet (sylc pAddNat (sylc pMulNat (La1i tu8) (Lsyl indNatCv (Lsyl anl anll))) (Lsyl indNatCv (Lsyl anl anlr))))
							(!! eximd m (exp (iand (Lsyl (bi2i xg_dpreBit) (Lsyl (!! iex c) (Lsyl (!! iex j) (iand (Lsyl anl anl) (iand (Lsyl Teqcom anr) (Lsyl anrr anl)))))) (mEqTrd (Lsyl Taddeq2 anr) (Lsyl anrl anl))))))))
				(!! eex m
					(Lmpd (Lsyl (bi1i xg_dpreBit) anl)
						(!! eximd c
							(!! eximd j (exp (iand (Lsyl anl anr) (iand (mEqTrd (Lsyl Taddeq2 (Lsyl anrl anr)) (Lsyl anr anl)) (Lsyl anrr anr))))))))))
		(theorem F xg_code ((L D class))
			#"bk_code L D = bytes_cat (xg_pre (bk_E L D) (bk_total L)) (pMul bk_ten (bk_total L)) (xg_dpre (bk_DV L D) (bk_ncells D))"
			'(ax_mp tru
				(!! mAbsCond aux1
					(!! exeqd aux3
						(!! exeqd aux4
							(aneq2d (La1i (ax_mp tru (oreqd (La1i (bicom (!! xg_preBit aux2))) (La1i (!! xg_codeR aux5 aux6 aux7)))))))))))))
