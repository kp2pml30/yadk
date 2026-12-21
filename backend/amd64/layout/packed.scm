# Transpiled once from R3.1.3/backend/packed.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout packed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward base wrOk) F) backend/amd64/forward/base/wrOk:)
		(only (backend amd64 block xiLib) xic-cong xic-tab))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/packed"))
		(import-unit F backend/amd64/forward/base/wrOk:F)
		(def F p4_old ((D class)) class #"bk_fst D")
		(def F p4_heaps ((D class)) class #"bk_snd D")
		(def F p4_nh ((D class)) class #"bk_len (p4_heaps D)")
		(def F p4_handle ((D R class)) class #"bk_fst (bk_at (p4_heaps D) R)")
		(def F p4_hlen ((D R class)) class #"bk_fst (bk_snd (bk_at (p4_heaps D) R))")
		# The most octets heap `R` may grow to
		(def F p4_hmax ((D R class)) class #"bk_fst (bk_snd (bk_snd (bk_at (p4_heaps D) R)))")
		(def F p4_hbytes ((D R class)) class #"bk_snd (bk_snd (bk_snd (bk_at (p4_heaps D) R)))")
		(def F p4_lengths ((D class) (dummy i n set)) class #"relationClass i n (n = p4_hlen D i)")
		(def F p4_prefix ((D R class)) class #"bk_sum (p4_lengths D) R")
		# Heap `R` keeps its first `p4_dlen D R` octets in the image; the startup maps the rest as zeros
		(def F p4_dlen ((D R class)) class #"x_len (p4_hbytes D R)")
		(def F p4_dlens ((D class) (dummy i n set)) class #"relationClass i n (n = p4_dlen D i)")
		(def F p4_blobLen ((D class)) class #"bk_sum (p4_dlens D) (p4_nh D)")
		(def F p4_hmaxs ((D class) (dummy i n set)) class #"relationClass i n (n = p4_hmax D i)")
		(def F p4_maxSum ((D class)) class #"bk_sum (p4_hmaxs D) (p4_nh D)")
		# At most 1 heap, as only the last one may end before its length
		(def F p4_heapOk ((D class) (dummy i set)) wff
			#"bk_list (p4_heaps D) (p4_nh D) /\ (paLT (p4_nh D) u2 /\ A. i (word_below (p4_nh D) i -> x_seq (p4_hbytes D i) /\ (pNat (p4_hlen D i) /\ ~ paLT (p4_hlen D i) (p4_dlen D i))))")
		# First R descriptors, concatenated at their actual byte offsets
		(def F p4_blob ((D R class) (dummy b i j k set)) class
			#"relationClass i b (E. k E. j ((word_below R k /\ word_below (p4_hlen D k) j) /\ (pAdd (p4_prefix D k) j = i /\ bytes_at (p4_hbytes D k) j b)))")
		(theorem F p4_hlenCong ((D Xc Yc class)) #"Xc = Yc -> p4_hlen D Xc = p4_hlen D Yc"
			(mm1-proof (xic-cong xic-tab 'p4_hlen 1)))
		(theorem F p4_hbytesCong ((D Xc Yc class)) #"Xc = Yc -> p4_hbytes D Xc = p4_hbytes D Yc"
			(mm1-proof (xic-cong xic-tab 'p4_hbytes 1)))
		(theorem F p4_prefixCong ((D Xc Yc class)) #"Xc = Yc -> p4_prefix D Xc = p4_prefix D Yc"
			'xi_sCong)
		(theorem F p4_blobCong ((D Xc Yc class)) #"Xc = Yc -> p4_blob D Xc = p4_blob D Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'p4_blob 1))))
		(theorem F p4_lenAt ((D class) (i set) (n #"pNat (p4_hlen D i)"))
			#"x_at (p4_lengths D) i = p4_hlen D i"
			'(xi_xatSet (!! eximi e anr n) @ !! ax_gen c @ !! relationAt r s @ exp @ Teqeqd
				(Lsyl (bi2i mSetEq) anr) (Lsyl p4_hlenCong (Lsyl (bi2i mSetEq) anl))))
		(theorem F pub p4_prefixZero ((D class)) #"p4_prefix D mz = mz"
			'xi_sumZero)
		(theorem F pub p4_prefixStep ((D class) (i set) (n #"pNat i") (l #"pNat (p4_hlen D i)"))
			#"p4_prefix D (ms i) = pAdd (p4_prefix D i) (p4_hlen D i)"
			'(Teqtr (xi_sumSucc n) (Taddeq2 (p4_lenAt l))))
		(theorem F p4_lenAtD ((G wff) (D class) (i set) (l #"G -> pNat (p4_hlen D i)"))
			#"G -> x_at (p4_lengths D) i = p4_hlen D i"
			'(sylc xi_xatSet (Lsyl (!! eximi e anr) l)
				(La1i @ !! ax_gen c @ !! relationAt r s @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
					(Lsyl p4_hlenCong (Lsyl (bi2i mSetEq) anl)))))
		(theorem F p4_blobBit ((D R class) (i b set) (bound k j set))
			#"bytes_at (p4_blob D R) i b <-> E. k E. j ((word_below R k /\ word_below (p4_hlen D k) j) /\ (pAdd (p4_prefix D k) j = i /\ bytes_at (p4_hbytes D k) j b))"
			'(!! relationAt x y @ exp @ !! exeqd k @ !! exeqd j @ aneq2d @ aneqd
				(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeR anr)))
		(theorem F pub p4_blobZero ((D class)) #"p4_blob D mz = bytes_empty"
			'(!! ax_gen z
				(ibii
					(Lsyl
						(!! eex a
							(!! eex b (Lsyl (!! eex k (!! eex j (Lsyl (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr) (Lsyl anl anl)))) anr)))
						(bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		(theorem F p4_dlenNat ((D R class)) #"pNat (p4_dlen D R)" (with-dummies (aux1) 'pTheNat))
		(theorem F p4_blobBody
			((G wff) (D N class) (bound i b k j set) (nn #"G -> pNat N") (s #"G -> x_seq (p4_hbytes D N)")
				(l #"G -> pNat (p4_hlen D N) /\ ~ paLT (p4_hlen D N) (p4_dlen D N)"))
			#"G -> (E. k E. j ((word_below (ms N) k /\ word_below (p4_hlen D k) j) /\ (pAdd (p4_prefix D k) j = i /\ bytes_at (p4_hbytes D k) j b)) <-> (E. k E. j ((word_below N k /\ word_below (p4_hlen D k) j) /\ (pAdd (p4_prefix D k) j = i /\ bytes_at (p4_hbytes D k) j b)) \/ E. j (bytes_at (p4_hbytes D N) j b /\ pAdd (p4_prefix D N) j = i)))"
			(let*
				((at '(Lsyl wrW_atCongM (Lsyl p4_hbytesCong anr)))
					(off '(Lsyl Taddeq1 (Lsyl p4_prefixCong anr)))
					(ls '(sylc xi_ltSucc (Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) (Lsyl nn anl)))
					(wb '(Lsyl anl (sylc bytes_bound (Lsyl s anll) (Lsyl anl (Lsyl anr anl))))))
				(let*
					((split
							(list 'exp
								(list 'Lmpd (list 'mpbid ls '(Lsyl (Lsyl anr anll) anr)) (list 'eord '(Lsyl (exp (orld (iand (iand (iand (Lsyl anl (Lsyl anll anl)) anr) (Lsyl anlr anl)) (Lsyl anr anl)))) anr) (list 'Lsyl (list 'exp (list 'orrd (list 'iand 'anr (list 'iand (list 'mpbid at '(Lsyl anrr anl)) (list 'mEqTrd (list 'opsSym off) '(Lsyl anrl anl)))))) 'anr)))))
						(low '(ax_mp tru (eord (La1i orl) (La1i (Lsyl orr (!! eex k (!! eximi j anr)))))))
						(H
							(list 'iand
								`(iand (iand (bytes_catFin (Lsyl nn anll) (Lsyl Teqcom anr)) (mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf (Lsyl nn anll))))
									(mpbird (aneq2d (Lsyl ordLtCongR (Lsyl p4_hlenCong anr)))
										(iand (Lsyl anl ,wb)
											(Lmpd (Lsyl anl (Lsyl l anll)) (Lmpd (La1i p4_dlenNat) (Lmpd (Lsyl anr (Lsyl l anll))
												(sylc bkK_ltNle (Lsyl indNatCv (Lsyl anl ,wb)) (Lsyl anr ,wb))))))))
								(list 'iand (list 'mEqTrd off '(Lsyl anr (Lsyl anr anl))) (list 'mpbird at '(Lsyl anl (Lsyl anr anl)))))))
					(list 'ibid
						(list 'syl6 low
							(list 'syl6 '(bi1i exor)
								(list 'syl6 '(!! eximi k (bi1i exor)) (list '!! 'eximd 'k (list '!! 'eximd 'j split)))))
						(list 'eord
							'(!! eximd k
								(!! eximd j (exp (iand (iand (iand (Lsyl anl (Lsyl anll anr)) (mpbird (sylc xi_ltSucc (Lsyl indNatCv (Lsyl anl (Lsyl anll anr))) (Lsyl nn anl)) (orld (Lsyl anr (Lsyl anll anr))))) (Lsyl anlr anr)) (Lsyl anr anr)))))
							(list 'syl6 'excom
								(list '!! 'eximd 'j (list 'exp (list 'Lmpd '(Lsyl xi_natSet (Lsyl nn anl)) (list '!! 'eximd 'k (list 'exp H)))))))))))
		(theorem F pub p4_blobSucc
			((G wff) (D N class) (n #"G -> pNat N") (s #"G -> x_seq (p4_hbytes D N)")
				(l #"G -> pNat (p4_hlen D N) /\ ~ paLT (p4_hlen D N) (p4_dlen D N)"))
			#"G -> p4_blob D (ms N) = bytes_cat (p4_blob D N) (p4_prefix D N) (p4_hbytes D N)"
			'(!! mAbsCond aux1
				(exeqd (exeqd (aneq2d (bitrd (!! p4_blobBody aux2 aux3 aux4 aux5 n s l) (oreqd (La1i (bicom p4_blobBit)) biidd)))))))))
