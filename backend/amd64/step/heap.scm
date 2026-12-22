(define-library (backend amd64 step heap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 layout packedWriter) F) backend/amd64/layout/packedWriter:)
		(prefix (only (backend amd64 step insFun) F) backend/amd64/step/insFun:)
		(prefix (only (backend amd64 step table) F) backend/amd64/step/table:)
		(prefix (only (backend amd64 block image) F) backend/amd64/block/image:)
		(only (model amd64 mem sem) bkM-lt bkM-nat))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/heap"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/layout/packedWriter:F)
		(import-unit F backend/amd64/step/insFun:F)
		(import-unit F backend/amd64/step/table:F)
		(import-unit F backend/amd64/block/image:F)
		# A declared heap: its octets, its handle, and its place between the cells and the end of the image
		(theorem F p4cH_octets ((D class) (r set))
			#"p4c_heapsOk D -> word_below (p4_nh D) r -> x_seq (p4_hbytes D r) /\ (pNat (p4_hlen D r) /\ ~ paLT (p4_hlen D r) (p4_dlen D r))"
			(let ((hb '(Lsyl p4_hbytesCong (bi2i mSetEq))) (hl '(Lsyl p4_hlenCong (bi2i mSetEq))))
				(with-dummies (aux1)
					`(Lsyl (!! get i @ bi1d @ imeqd xBelowIdx @ aneqd (bitrd (Lsyl wrW_seqCongM ,hb) (Lsyl xSqCong (bkM_lenD ,hb))) @ aneqd (Lsyl bNatCong ,hl) @ noteqd @ bitrd
							(Lsyl word_ltCongL ,hl) (Lsyl ordLtCongR (bkM_lenD ,hb)))
						(Lsyl anr (Lsyl anr (Lsyl anl anl)))))))
		(theorem F p4cH_lenNat ((D class) (r set)) #"p4c_heapsOk D -> word_below (p4_nh D) r -> pNat (p4_hlen D r)"
			'(exp @ Lsyl anrl (imp p4cH_octets)))
		(theorem F p4cH_handle ((D class) (r set)) #"p4c_heapsOk D -> word_below (p4_nh D) r -> p4_handle D r = fe_hM"
			'(Lsyl (!! get i @ bi1d @ imeqd xBelowIdx @ Lsyl Teqeq1 (Lsyl p4cL_handleCong (bi2i mSetEq))) anr))
		(theorem F p4cH_one ((D class) (r s set))
			#"p4c_heapsOk D -> word_below (p4_nh D) r -> word_below (p4_nh D) s -> r = s"
			(with-dummies (aux1) '(exp @ exp @ Lmpd (mEqTrd (sylc p4cH_handle anll anlr) (opsSym (sylc p4cH_handle anll anr))) @ Lmpd anr @ Lmpd anlr @ Lsyl
				(Lsyl (!! get j @ bi1d @ imeq2d @ imeqd xBelowIdx @ imeqd (Lsyl Teqeq2 (Lsyl p4cL_handleCong (bi2i mSetEq)))
						(Lsyl Teqeq2 (bi2i mSetEq)))
					(!! get i @ bi1d @ !! aleqd j @ imeqd xBelowIdx @ imeq2d @ imeqd (Lsyl Teqeq1 (Lsyl p4cL_handleCong (bi2i mSetEq)))
						(Lsyl Teqeq1 (bi2i mSetEq)))) (Lsyl anr (Lsyl anl anll)))))
		(theorem F p4cH_hstartNat ((L D R class)) #"pNat (p4_hstart (p4c_total L) D R)"
			'(pAddNat (pAddNat x_elf78Nat bkL_tenNat)
				(pAddNat (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN)) bkS_sumNat)))
		(theorem F p4cH_fits ((L D class) (r set))
			#"p4c_heapsOk D -> word_below (p4_nh D) r -> p4_fits (p4_hstart (p4c_total L) D r) (p4_hlen D r) (p4_extent (p4c_total L) D)"
			(let*
				((ee '(La1i (pAddNat x_elf78Nat bkL_tenNat)))
					(ol '(La1i (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN)))) (ps '(La1i bkS_sumNat))
					(hl '(imp p4cH_lenNat)) (nr '(Lsyl indNatCv (Lsyl anl anr)))
					(all `(!! iald i (exp (mpbird (Lsyl bNatCong (p4_lenAtD (sylc p4cH_lenNat anll anr))) (sylc p4cH_lenNat anll anr)))))
					(le `(sylc bkS_leW ,ps
							(Lmpd (bkS_Tsyl3 bkI_ltSle ,nr (La1i bkL_lenNat) (Lsyl anr anr)) (Lmpd ,all (sylc bkS_sumLe (Lsyl pSuccNat ,nr) (La1i bkL_lenNat))))))
					(nt '(Lsyl indNatCv anrl)))
				`(exp @ !! opsUse t ,le @ Lsyl (!! iex t) @ iand anrl @ mEqTrd
					(Lsyl Taddeq1 (mEqTrd (Daddass ,ee (La1i (pAddNat (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN)) bkS_sumNat)) (anwl ,hl))
							(Taddeq2d (mEqTrd (Daddass ,ol ,ps (anwl ,hl))
									(Taddeq2d (opsSym (mEqTrd (Lsyl bkS_sumSucc (anwl ,nr)) (Taddeq2d (p4_lenAtD (anwl ,hl)))))))))) @ mEqTrd
					(Daddass ,ee (La1i (pAddNat (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN)) bkS_sumNat)) ,nt) @ Taddeq2d @ mEqTrd
					(Daddass ,ol ,ps ,nt) (Taddeq2d anrr))))
		# The heap ends below the bound on the addresses of the image
		(theorem F p4cH_end ((L D class) (r set))
			#"p4c_ok L D -> word_below (p4_nh D) r -> paLT (pAdd (p4c_ha L D r) (p4_hlen D r)) u80000000"
			(let ((hp '(Lsyl p4cL_srcHeaps (Lsyl anl anl))) (hs '(La1i p4cH_hstartNat)) (b '(La1i tu400000)) (nt '(Lsyl indNatCv anrl)))
				(let ((hl `(sylc p4cH_lenNat ,hp anr)))
					(let ((na `(sylc pAddNat (sylc pAddNat ,b ,hs) ,hl)))
						`(exp @ !! opsUse t (sylc p4cH_fits ,hp anr) @ bkS_Tsyl3 bkL_leLt (anwl ,na)
							(sylc bkL_addLe (anwl ,na) ,nt)
							(mpbird (Lsyl word_ltCongL (mEqTrd (Lsyl Taddeq1 (Daddass ,b ,hs (anwl ,hl))) @ mEqTrd
										(Daddass ,b (sylc pAddNat ,hs (anwl ,hl)) ,nt) (Taddeq2d anrr))) (Lsyl anrl anll)))))))
		(theorem F p4cH_haNat ((L D R class)) #"pNat (p4c_ha L D R)"
			'(pAddNat tu400000 p4cH_hstartNat))
		(theorem F p4cH_haWord ((L D class) (r set)) #"p4c_ok L D -> word_below (p4_nh D) r -> x_word (p4c_ha L D r)"
			`(exp @ iand (La1i p4cH_haNat) @ bkS_Tsyl3 bkL_leLt (La1i p4cH_haNat)
				(sylc bkL_addLe (La1i p4cH_haNat) (sylc p4cH_lenNat (Lsyl p4cL_srcHeaps (Lsyl anl anl)) anr)) @ bkS_Tsyl3 ordTrans
				(sylc pAddNat (La1i p4cH_haNat) (sylc p4cH_lenNat (Lsyl p4cL_srcHeaps (Lsyl anl anl)) anr)) (imp p4cH_end)
				(La1i ,(bkM-lt 2147483648 18446744073709551616))))
		(theorem F p4cH_lenWord ((L D class) (r set)) #"p4c_ok L D -> word_below (p4_nh D) r -> x_word (p4_hlen D r)"
			(let ((nl '(sylc p4cH_lenNat (Lsyl p4cL_srcHeaps (Lsyl anl anl)) anr)) (na '(La1i p4cH_haNat)))
				`(exp @ iand ,nl @ bkS_Tsyl3 bkL_leLt ,nl (mpbird (oreqd (Lsyl ordLtCongR (Daddcom ,na ,nl)) (Lsyl Teqeq2 (Daddcom ,na ,nl)))
						(sylc bkL_addLe ,nl ,na)) @ bkS_Tsyl3 ordTrans
					(sylc pAddNat ,na ,nl) (imp p4cH_end) (La1i ,(bkM-lt 2147483648 18446744073709551616)))))
		(theorem F p4cH_limLe ((F Z class)) #"pNat Z -> pNat (p4c_lim F Z) /\ (paLT (p4c_lim F Z) Z \/ p4c_lim F Z = Z)"
			'(casesd
				(exp (mpbird (aneqd (Lsyl bNatCong (Lsyl wr_iteT anr)) (oreqd (Lsyl word_ltCongL (Lsyl wr_iteT anr)) (Lsyl Teqeq1 (Lsyl wr_iteT anr))))
					(iand (La1i p4_lim64Nat) (Lsyl p4_lim64Le anl))))
				(exp (iand (mpbird (Lsyl bNatCong (Lsyl wr_iteF anr)) anl) (orrd (Lsyl wr_iteF anr))))))
		(theorem F p4cH_limWord ((F Z class)) #"x_word Z -> x_word (p4c_lim F Z)"
			'(iand (Lsyl anl (Lsyl p4cH_limLe anl))
				(Lmpd (Lsyl anr (Lsyl p4cH_limLe anl))
					(eord (exp (bkS_Tsyl3 ordTrans (Lsyl anl (Lsyl p4cH_limLe (Lsyl anl anl))) anr (Lsyl anr anl)))
						(exp (mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl)))))))
		(theorem F p4cH_limLt ((F Z E class)) #"pNat Z -> pNat E -> paLT E (p4c_lim F Z) -> paLT E Z"
			'(exp (exp (Lmpd (Lsyl anr (Lsyl p4cH_limLe anll))
				(eord (exp (bkS_Tsyl3 ordTrans (Lsyl anlr anl) (Lsyl anr anl) anr)) (exp (mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl))))))))
		# The heap declared at a handle
		(theorem F p4cH_hix ((D H class) (r set))
			#"p4c_heapsOk D -> word_below (p4_nh D) r -> p4_handle D r = H -> p4c_hix D H = r"
			(let ((hp '(Lsyl anll anl)) (br '(Lsyl anlr anl)) (eq '(Lsyl (bi1i mSetEq) anr)))
				`(exp @ exp @ sylc (!! xi_the s t @ aneqd xBelowIdx (Lsyl Teqeq1 (Lsyl p4cL_handleCong (bi2i mSetEq))))
					(Lsyl indNatCv (Lsyl anl anlr)) @ !! iald t @ exp @ ibid
					(exp (bkS_Tsyl3 p4cH_one (anwl ,hp) (Lsyl anl anr) (anwl ,br)))
					(exp @ iand (mpbird (Lsyl xBelowIdx ,eq) (anwl ,br))
						(mEqTrd (Lsyl p4cL_handleCong anr) (Lsyl anr (Lsyl anl anl)))))))))
