# Transpiled once from R3.2.1/lower/size.mm1 at 970aedb02225; this is the source
(define-library (example hello lower size)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello lower table) F) example/hello/lower/table:))
	(export F lwZ_nat lwZ_suc lwZ_add lwZ_mul lwZ_lt lwZ_ne lwZ_isNat lwZ_isPair lwZ_isRef0 lwZ_isW lwZ_lenStep)
	(begin
		(define F (unit "example/hello/lower/size"))
		(import-unit F example/hello/lower/table:F)
		# File size in source terms and supported fixtures
		(def F lw_42 () class #"Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))")
		(def F lw_22 () class #"Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))")
		# `pNat n`
		(define (lwZ_nat n)
			(if (= n 0) 'pZeroNat
				(if (= (modulo n 2) 1) (list 'gd1 (lwZ_nat (quotient (- n 1) 2)))
					(list 'gd0 (lwZ_nat (quotient n 2))))))
		# `ms n = n + 1`
		(define (lwZ_suc n)
			(if (= n 0) '(Teqcom Tb10)
				(if (= (modulo n 2) 0) (list 'Tsucb0 (lwZ_nat (quotient n 2)))
					(list 'Teqtr (list 'Tsucb1 (lwZ_nat (quotient (- n 1) 2)))
						(list 'Tb0eq (lwZ_suc (quotient (- n 1) 2)))))))
		# `pAdd a b = a + b`
		(define (lwZ_add a b)
			(if (= b 0) (list 'Tadd0 (lwZ_nat a))
				(if (= a 0) (list 'Tadd01 (lwZ_nat b))
					(let* ((i (quotient a 2)) (j (quotient b 2)) (pa (modulo a 2)) (pb (modulo b 2)))
						(if (= pa 0)
							(if (= pb 0)
								(list 'Teqtr (list 'Taddb00 (lwZ_nat i) (lwZ_nat j)) (list 'Tb0eq (lwZ_add i j)))
								(list 'Teqtr (list 'Taddb01 (lwZ_nat i) (lwZ_nat j)) (list 'Tb1eq (lwZ_add i j))))
							(if (= pb 0)
								(list 'Teqtr (list 'Taddb10 (lwZ_nat i) (lwZ_nat j)) (list 'Tb1eq (lwZ_add i j)))
								(list 'Teqtr (list 'Taddb11 (lwZ_nat i) (lwZ_nat j)) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (lwZ_add i j)) (lwZ_suc (+ i j)))))))))))
		# `pMul a b = a * b`
		(define (lwZ_mul a b)
			(if (= b 0) (list 'Tmul02 (lwZ_nat a))
				(if (= b 1) (list 'Teqtr '(Tmuleq2 Tb10) (list 'Tmul12 (lwZ_nat a)))
					(let* ((k (quotient b 2)))
						(if (= (modulo b 2) 0)
							(list 'Teqtr (list 'Tmuladd (lwZ_nat a) (lwZ_nat k) (lwZ_nat k))
								(list 'Teqtr (list 'Taddeq1 (lwZ_mul a k)) (list 'Teqtr (list 'Taddeq2 (lwZ_mul a k)) (lwZ_add (* a k) (* a k)))))
							(list 'Teqtr (list 'TmulS2 (lwZ_nat a) (lwZ_nat (* 2 k)))
								(list 'Teqtr (list 'Taddeq1 (lwZ_mul a (* 2 k))) (lwZ_add (* 2 (* a k)) a))))))))
		# `paLT a b`, for `a < b`
		(define (lwZ_lt a b)
			(list 'gLt (lwZ_nat (- (- b a) 1))
				(list 'Teqtr (list 'Taddeq1 (lwZ_suc a)) (lwZ_add (+ a 1) (- (- b a) 1)))))
		# `~ a = b`, for `a < b`
		(define (lwZ_ne a b) (list 'lwZ_neI (lwZ_nat a) (lwZ_lt a b)))
		# `quote_isSet n`
		(define (lwZ_isNat n) (list 'ax_mp (lwZ_nat n) 'quote_natIsSet))
		(theorem F lwZ_ltNe ((A B class)) #"pNat A -> paLT A B -> ~ A = B"
			'(exp @ mtand (Lsyl ordIrrefl anl) (mpbid (Lsyl ordLtCongR (Lsyl Teqcom anr)) (Lsyl anr anl))))
		(theorem F lwZ_neI ((A B class) (na #"pNat A") (lt #"paLT A B")) #"~ A = B"
			'(ax_mp lt (ax_mp na lwZ_ltNe)))
		(theorem F lwZ_insCongT ((G L X J Q T T2 V F class))
			#"T = T2 -> (lw_ins G L X J Q T V F <-> lw_ins G L X J Q T2 V F)"
			(let* ((c '(aneq1d (aneq2d Teqeq1))))
				`(oreqd (aneq2d (oreqd (oreqd (oreqd ,c ,c) (oreqd ,c ,c)) ,c))
					(aneq2d (oreqd (oreqd ,c ,c) ,c)))))
		(theorem F lwZ_insQNat ((G L X J Q T V F class)) #"lw_ins G L X J Q T V F -> pNat Q"
			(let* ((c (lambda (n) (list 'mpbird '(Lsyl bNatCong anll) (list 'La1i (lwZ_nat n))))))
				`(eori (Lsyl (eori (eori (eori ,(c 0) ,(c 1)) (eori ,(c 2) ,(c 3))) ,(c 4)) anr)
					(Lsyl (eori (eori ,(c 0) ,(c 1)) ,(c 2)) anr))))
		(theorem F lwZ_insSys ((G L X J Q V F class))
			#"lw_ins G L X J Q x_syscall V F -> (pNat J /\ paLT J (lw_len L)) /\ Q = u4 \/ J = lw_len L /\ Q = u2"
			(let* ((b (lambda (t) (list 'La1i (list 'Lsyl (list 'ax_mp (lwZ_ne 5 t) 'absurd) 'anlr)))))
				`(eori
					(Lmpd anr
						(eord (eord (eord ,(b 184) ,(b 191)) (eord ,(b 190) ,(b 186)))
							(exp (orld (iand (Lsyl anl anl) (Lsyl anll anr))))))
					(Lmpd anr
						(eord (eord ,(b 184) ,(b 191)) (exp (orrd (iand (Lsyl anl anl) (Lsyl anll anr)))))))))
		(theorem F lwZ_tagInv ((G L X K class) (bound j q v f set))
			#"wr_sys (lw_T G L X) K -> E. j E. q E. v E. f (K = lw_idx j q /\ lw_ins G L X j q x_syscall v f)"
			(mm1-proof
				(let*
					((mem '(mpbir mSuccBit (ax_mp eqid orr)))
						(h
							'(exp
								(!! exeqd j (!! exeqd q (!! exeqd v (!! exeqd f (aneqd (Lsyl bEqSet1 anl) (Lsyl lwZ_insCongT (Lsyl (bi2i mSetEq) anr)))))))))
						(jk '(Lsyl anll (Lsyl anr anl))))
					(let* ((keq (list 'sylc 'Teqtr3 jk 'anrl)))
						(let*
							((tab (list 'Lmpd '(La1i quote_setIsSet) (list 'Lmpd '(La1i quote_setIsSet) (list 'Lmpd '(La1i quote_setIsSet) (list 'Lmpd '(Lsyl lwZ_insQNat anrr) '(Lsyl lw_tableAt anrr)))))))
							(let*
								((beq (list 'sylc 'Teqtr3 (list 'Lsyl 'anll tab) (list 'mEqTrd (list 'Lsyl 'x_atCong (list 'opsSym keq)) 'an3l))))
								(refine `(!! opsUseNat n (La1i ,(lwZ_nat 4)) (Lmpd (Lsyl (bi1i (!! xAtBit j0 b0)) (mpbid (Lsyl bCEval (Lsyl Teqcom anl)) (mpbid (Lsyl bCEval (Lsyl Tsuceq anrr)) (La1i ,mem)))) (Lcom12 (!! eex j0 (!! eex b0 (Lcom12 (exp (Lmpd (Lsyl (bi1i (!! relationAt aux1 aux2 ,h)) (Lsyl anlr anr)) (!! eximd j (!! eximd q (!! eximd v (!! eximd f (exp (iand ,keq (mpbid (Lsyl lwZ_insCongT ,beq) anrr))))))))))))))))))))))
		(theorem F lwZ_posCong ((L A B C D class))
			#"A = C -> B = D -> ((pNat A /\ paLT A (lw_len L)) /\ B = u4 \/ A = lw_len L /\ B = u2 <-> (pNat C /\ paLT C (lw_len L)) /\ D = u4 \/ C = lw_len L /\ D = u2)"
			'(exp @ oreqd (aneqd (aneqd (Lsyl bNatCong anl) (Lsyl word_ltCongL anl)) (Lsyl Teqeq1 anr))
				(aneqd (Lsyl Teqeq1 anl) (Lsyl Teqeq1 anr))))
		(theorem F lwZ_segNat ((L J Q class)) #"lw_seg L J Q -> (pNat J /\ pNat Q) /\ paLT Q lw_five"
			`(eori (iand (iand anll anrl) anrr)
				(iand (iand (mpbird (Lsyl bNatCong anl) (La1i lw_lenNat)) anrl)
					(Lmpd (La1i ,(lwZ_lt 3 5)) (sylc ordTrans anrl anrr)))))
		(theorem F lwZ_posNat ((L J Q class))
			#"(pNat J /\ paLT J (lw_len L)) /\ Q = u4 \/ J = lw_len L /\ Q = u2 -> (pNat J /\ pNat Q) /\ paLT Q lw_five"
			`(eori
				(iand (iand anll (mpbird (Lsyl bNatCong anr) (La1i ,(lwZ_nat 4))))
					(mpbird (Lsyl word_ltCongL anr) (La1i ,(lwZ_lt 4 5))))
				(iand
					(iand (mpbird (Lsyl bNatCong anl) (La1i lw_lenNat))
						(mpbird (Lsyl bNatCong anr) (La1i ,(lwZ_nat 2))))
					(mpbird (Lsyl word_ltCongL anr) (La1i ,(lwZ_lt 2 5))))))
		# Only phase 4 of a write segment and phase 2 of the exit segment are `syscall`
		(theorem F lwZ_sysPos ((G L X J Q class))
			#"lw_seg L J Q -> wr_sys (lw_T G L X) (lw_idx J Q) -> (pNat J /\ paLT J (lw_len L)) /\ Q = u4 \/ J = lw_len L /\ Q = u2"
			(let* ((sn '(Lsyl lwZ_segNat (Lsyl anl anl))) (pn '(Lsyl lwZ_posNat (Lsyl lwZ_insSys anrr))))
				(let*
					((inj
							(list 'Lmpd 'anrl
								(list 'Lmpd (list 'Lsyl 'anr pn) (list 'Lmpd (list 'Lsyl 'anr sn) (list 'Lmpd (list 'Lsyl 'anlr pn) (list 'Lmpd (list 'Lsyl 'anll pn) (list 'Lmpd (list 'Lsyl 'anlr sn) (list 'Lsyl 'lw_idxInj (list 'Lsyl 'anll sn))))))))))
					`(exp
						(Lmpd (Lsyl lwZ_tagInv anr)
							(Lcom12
								(!! eex j (!! eex q (!! eex v (!! eex f (Lcom12 (exp (mpbird (sylc lwZ_posCong (Lsyl anl ,inj) (Lsyl anr ,inj)) (Lsyl lwZ_insSys anrr))))))))))))))
		(theorem F lwZ_movW ((G L X J Q class))
			#"lw_seg L J Q -> paLT J (lw_len L) -> ~ Q = u4 -> ~ wr_sys (lw_T G L X) (lw_idx J Q)"
			'(exp @ exp @ mtand
				(Lsyl (bi2i notor) @ iand (Lsyl (ax_mp anr con3) anr)
					(Lsyl (ax_mp anl con3) @ sylc lwZ_ltNe (Lsyl anll @ Lsyl lwZ_segNat anll) anlr))
				(sylc lwZ_sysPos an3l anr)))
		(theorem F lwZ_movE ((G L X Q class))
			#"lw_seg L (lw_len L) Q -> ~ Q = u2 -> ~ wr_sys (lw_T G L X) (lw_idx (lw_len L) Q)"
			'(exp @ mtand
				(Lsyl (bi2i notor) @ iand (La1i (ax_mp (ax_mp lw_lenNat ordIrrefl) (ax_mp anlr con3)))
					(Lsyl (ax_mp anr con3) anr)) (sylc lwZ_sysPos anll anr)))
		(theorem F lwZ_sysW ((G L X J class))
			#"pNat J /\ paLT J (lw_len L) -> wr_sys (lw_T G L X) (lw_idx J u4)"
			`(Lsyl anll @ Lmpd (La1i ,(lwZ_isNat 0)) @ Lmpd (La1i ,(lwZ_isNat 0)) @ Lmpd (La1i ,(lwZ_isNat 5))
				@ Lmpd (La1i ,(lwZ_nat 4)) @ Lsyl lw_tableAt @ orld @ iand Lid
				(La1i @ ax_mp (iani (iani mEqId mEqId) (iani mEqId mEqId)) orr)))
		(theorem F lwZ_sysE ((G L X class)) #"wr_sys (lw_T G L X) (lw_idx (lw_len L) u2)"
			`(anll @ ax_mp ,(lwZ_isNat 0) @ ax_mp ,(lwZ_isNat 0) @ ax_mp ,(lwZ_isNat 5) @ ax_mp ,(lwZ_nat 2) @
				ax_mp (ax_mp (iani mEqId (ax_mp (iani (iani mEqId mEqId) (iani mEqId mEqId)) orr)) orr)
				lw_tableAt))
		(theorem F lwZ_offStep
			((G wff) (T K K2 X A B C class) (nk #"G -> pNat K") (ek #"G -> ms K = K2") (nx #"G -> pNat X")
				(na #"pNat A") (nb #"pNat B") (e #"pAdd A B = C") (h #"G -> wr_off T K = pAdd X A")
				(l #"G -> wr_insLen T K = B"))
			#"G -> wr_off T K2 = pAdd X C"
			'(mEqTrd (Lsyl wrW_offCong (opsSym ek)) @ mEqTrd (Lsyl wr_offSucc nk) @ mEqTrd (Taddeqd h l) @
				mEqTrd (Daddass nx (La1i na) (La1i nb)) (La1i (Taddeq2 e))))
		# Offsets inside write segment `J`, given its start
		(theorem F lwZ_inW ((G L X J class))
			#"pNat J /\ paLT J (lw_len L) -> wr_off (lw_T G L X) (lw_idx J mz) = pMul J lw_42 -> ((wr_off (lw_T G L X) (lw_idx J u1) = pAdd (pMul J lw_42) x_lenMov /\ wr_off (lw_T G L X) (lw_idx J u2) = pAdd (pMul J lw_42) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) /\ (wr_off (lw_T G L X) (lw_idx J (Tb1 u1)) = pAdd (pMul J lw_42) (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))) /\ wr_off (lw_T G L X) (lw_idx J u4) = pAdd (pMul J lw_42) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) /\ wr_off (lw_T G L X) (lw_idx (ms J) mz) = pMul (ms J) lw_42"
			(let*
				((nx (list 'sylc 'pMulNat 'anll (list 'La1i (lwZ_nat 42))))
					(seg
						(lambda (q)
							(list 'orld (list 'iand 'anl (list 'La1i (list 'iani (lwZ_nat q) (lwZ_lt q 5)))))))
					(nk (lambda (q) (list 'sylc 'lw_idxNat 'anll (list 'La1i (lwZ_nat q)))))
					(ek
						(lambda (q s)
							(list 'mEqTrd (list 'sylc 'lw_idxSucc 'anll (list 'La1i (lwZ_nat q)))
								(list 'La1i (list 'Taddeq2 s))))))
				(let*
					((mov
							(lambda (q)
								(list 'Lsyl 'wr_insLenMov (list 'Lmpd (list 'La1i (lwZ_ne q 4)) (list 'sylc 'lwZ_movW (seg q) 'anlr)))))
						(h0 (list 'mEqTrd 'anr (list 'opsSym (list 'Dadd02 nx)))))
					(let*
						((s1
								(list 'lwZ_offStep (nk 0) (ek 0 'lw_s0) nx 'pZeroNat (lwZ_nat 10) (lwZ_add 0 10) h0 (mov 0))))
						(let*
							((s2 (list 'lwZ_offStep (nk 1) (ek 1 'lw_s1) nx (lwZ_nat 10) (lwZ_nat 10) (lwZ_add 10 10) s1 (mov 1))))
							(let*
								((s3 (list 'lwZ_offStep (nk 2) (ek 2 'lw_s2) nx (lwZ_nat 20) (lwZ_nat 10) (lwZ_add 20 10) s2 (mov 2))))
								(let* ((s4 (list 'lwZ_offStep (nk 3) (ek 3 'lw_s3) nx (lwZ_nat 30) (lwZ_nat 10) (lwZ_add 30 10) s3 (mov 3)))) (let* ((s5 (list 'lwZ_offStep (nk 4) '(Lsyl lw_idxWrap anll) nx (lwZ_nat 40) (lwZ_nat 2) (lwZ_add 40 2) s4 '(Lsyl wr_insLenSys (Lsyl lwZ_sysW anl))))) `(exp (iand (iand (iand ,s1 ,s2) (iand ,s3 ,s4)) (mEqTrd ,s5 (opsSym (DmulS1 anll (La1i ,(lwZ_nat 42)))))))))))))))
		(theorem F lwZ_seg0Cong ((G L X A B class))
			#"A = B -> (((A = lw_len L \/ paLT A (lw_len L)) -> wr_off (lw_T G L X) (lw_idx A mz) = pMul A lw_42) <-> ((B = lw_len L \/ paLT B (lw_len L)) -> wr_off (lw_T G L X) (lw_idx B mz) = pMul B lw_42))"
			'(imeqd (oreqd Teqeq1 word_ltCongL) (Teqeqd (Lsyl wrW_offCong (Lsyl Taddeq1 Tmuleq1)) Tmuleq1)))
		# Segment `J <= lw_len L` starts at offset 42 J
		(theorem F lwZ_seg0 ((G L X J class))
			#"pNat J -> (J = lw_len L \/ paLT J (lw_len L)) -> wr_off (lw_T G L X) (lw_idx J mz) = pMul J lw_42"
			`(!! interpInd x y lwZ_seg0Cong lwZ_seg0Cong lwZ_seg0Cong lwZ_seg0Cong
				(La1i @ Teqtr (wrW_offCong (Teqtr (Taddeq1 (Tmul01 ,(lwZ_nat 5))) (Tadd0 pZeroNat)))
					(Teqtr wr_offZero (Teqcom (Tmul01 ,(lwZ_nat 42)))))
				(exp @ exp @ Lsyl anr @ Lmpd (Lmpd (Lsyl orr (wrCode_predLt anll anr)) anlr)
					(Lsyl lwZ_inW (iand anll (wrCode_predLt anll anr))))))
		# Offsets inside the exit segment
		(theorem F lwZ_inE ((G L X class))
			#"((wr_off (lw_T G L X) (lw_idx (lw_len L) mz) = pAdd (pMul (lw_len L) lw_42) mz /\ wr_off (lw_T G L X) (lw_idx (lw_len L) u1) = pAdd (pMul (lw_len L) lw_42) x_lenMov) /\ wr_off (lw_T G L X) (lw_idx (lw_len L) u2) = pAdd (pMul (lw_len L) lw_42) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) /\ wr_off (lw_T G L X) (lw_idx (lw_len L) (Tb1 u1)) = pAdd (pMul (lw_len L) lw_42) lw_22"
			(let* ((nxc (list 'ax_mp (lwZ_nat 42) '(ax_mp lw_lenNat pMulNat))))
				(let*
					((nx (list 'La1i nxc))
						(h0
							(list 'La1i
								(list 'Teqtr '(ax_mp (ax_mp mEqId orl) (ax_mp lw_lenNat lwZ_seg0)) (list 'Teqcom (list 'Tadd0 nxc)))))
						(mov
							(lambda (q)
								(list 'La1i (list 'ax_mp (list 'ax_mp (lwZ_ne q 2) (list 'ax_mp (list 'ax_mp (list 'iani 'mEqId (list 'iani (lwZ_nat q) (lwZ_lt q 3))) 'orr) 'lwZ_movE)) 'wr_insLenMov))))
						(nk (lambda (q) (list 'La1i (list 'ax_mp (lwZ_nat q) '(ax_mp lw_lenNat lw_idxNat)))))
						(ek
							(lambda (q s)
								(list 'La1i (list 'Teqtr (list 'ax_mp (lwZ_nat q) '(ax_mp lw_lenNat lw_idxSucc)) (list 'Taddeq2 s))))))
					(let*
						((e1
								(list 'lwZ_offStep (nk 0) (ek 0 'lw_s0) nx 'pZeroNat (lwZ_nat 10) (lwZ_add 0 10) h0 (mov 0))))
						(let*
							((e2 (list 'lwZ_offStep (nk 1) (ek 1 'lw_s1) nx (lwZ_nat 10) (lwZ_nat 10) (lwZ_add 10 10) e1 (mov 1))))
							(let*
								((e3 (list 'lwZ_offStep (nk 2) (ek 2 'lw_s2) nx (lwZ_nat 20) (lwZ_nat 2) (lwZ_add 20 2) e2 '(La1i (ax_mp lwZ_sysE wr_insLenSys)))))
								`(ax_mp tru (iand (iand (iand ,h0 ,e1) ,e2) ,e3))))))))
		(theorem F lw_offSeg ((G L X J Q class))
			#"lw_seg L J Q -> wr_off (lw_T G L X) (lw_idx J Q) = pAdd (pMul J lw_42) (pMul Q x_lenMov)"
			(let*
				((nx (list 'sylc 'pMulNat 'anll (list 'La1i (lwZ_nat 42))))
					(b0 '(Lmpd (Lsyl orr anlr) (Lsyl lwZ_seg0 anll)))
					(iw
						(lambda (p)
							(list 'Lsyl p
								(list 'Lsyl 'anl (list 'Lmpd '(Lmpd (Lsyl orr anlr) (Lsyl lwZ_seg0 anll)) '(Lsyl lwZ_inW anl))))))
					(fin
						(lambda (o m)
							(list 'exp
								(list 'mEqTrd '(Lsyl wrW_offCong (Lsyl Taddeq2 anr)) (list 'mEqTrd (list 'Lsyl o 'anl) (list 'Taddeq2d (list 'opsSym (list 'mEqTrd '(Lsyl Tmuleq1 anr) (list 'La1i m)))))))))
					(fin2
						(lambda (o m)
							(list 'exp
								(list 'mEqTrd '(Lsyl wrW_offCong (Taddeqd (Lsyl Tmuleq1 (Lsyl anl anl)) anr)) (list 'mEqTrd (list 'La1i o) (list 'opsSym (list 'Taddeqd '(Lsyl Tmuleq1 (Lsyl anl anl)) (list 'mEqTrd '(Lsyl Tmuleq1 anr) (list 'La1i m))))))))))
				`(eori
					(Lmpd (sylc lw_lt5 anrl anrr)
						(eord
							(eord
								(eord ,(fin (list 'mEqTrd b0 (list 'opsSym (list 'Dadd02 nx))) (list 'Tmul01 (lwZ_nat 10))) ,(fin (iw 'anll) (lwZ_mul 1 10)))
								(eord ,(fin (iw 'anlr) (lwZ_mul 2 10)) ,(fin (iw 'anrl) (lwZ_mul 3 10))))
							,(fin (iw 'anrr) (lwZ_mul 4 10))))
					(Lmpd (sylc lw_lt3 anrl anrr)
						(eord
							(eord ,(fin2 '(anli (anli (anli lwZ_inE))) (list 'Tmul01 (lwZ_nat 10)))
								,(fin2 '(anri (anli (anli lwZ_inE))) (lwZ_mul 1 10)))
							,(fin2 '(anri (anli lwZ_inE)) (lwZ_mul 2 10)))))))
		(theorem F lw_offN ((G L X class))
			#"wr_off (lw_T G L X) (lw_N L) = pAdd (pMul (lw_len L) lw_42) lw_22"
			'(anri lwZ_inE))
		# An accepted block is supported exactly when 120 + 42 k + 22 + |D| <= 2^31 for its k statements
		(theorem F pub lw_okIff ((M D G L X class))
			#"quote_accepted M D G L X -> (lw_ok M D G L X <-> paLT (pAdd x_elf78 (pAdd (pAdd (pMul (lw_len L) lw_42) lw_22) (x_len D))) (ms u80000000))"
			'(syl6bb (word_ltCongL (Taddeq2 (Taddeq1 lw_offN))) bian1))
		(theorem F lwZ_restIdx ((L class) (a b l set)) #"a =s b -> (lw_rest L a l <-> lw_rest L b l)"
			'(!! exeqd z @ aneq2d foldL))
		(theorem F lwZ_abAt ((L class) (y set) (bound n l set))
			#"finiteNat y -> (pEl y (pAb n (E. l (lw_rest L n l /\ zEmpty l))) <-> E. l (lw_rest L y l /\ zEmpty l))"
			'(syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin (!! exeqd l @ aneq1d lwZ_restIdx))) bian1))
		(theorem F lwZ_restSet ((L class) (s j l set)) #"s = L -> (lw_rest L j l <-> foldVal s lw_tl j l)"
			'(ibid
				(Lcom12 @ !! eex z @ Lcom12 @ exp @ mpbid
					(Lsyl quote_foldBaseEq @ Lsyl (bi1i mSetEq) @ sylc Teqtr anrl (Lsyl Teqcom anl)) anrr)
				(exp @ !! put z @ exp @ iand (mpbird (Lsyl bEqSet1 anl) (Lsyl anl anr))
					(mpbird (Lsyl quote_foldBaseEq anl) (Lsyl anr anr)))))
		(theorem F lwZ_tlAt ((a b set) (bound w set)) #"iterEdge a b lw_tl <-> E. w zOp w b a"
			'(!! relationAt aux2 aux1 (exp @ !! exeqd w @ bitrd (Lsyl fOpR anr) (Lsyl pairEqOut anl))))
		(theorem F lwZ_tlNE ((z w set)) #"iterEdge z w lw_tl -> ~ zEmpty z"
			'(Lsyl (!! eex q opNonEmpty) (bi1i lwZ_tlAt)))
		(theorem F lwZ_tlFun ((s w r v set)) #"zOp w r s -> iterEdge s v lw_tl -> v =s r"
			'(exp @ Lmpd (Lsyl (bi1i lwZ_tlAt) anr) @ Lcom12 @ !! eex q @ Lcom12 @ exp @ Lsyl anr
				(sylc opInject anr (Lsyl anl anl))))
		(theorem F lwZ_fcAt ((t set) (bound x m set))
			#"t ec. {x | zEmpty x \/ E. m (finiteNat m /\ zSucc m x)} <-> zEmpty t \/ E. m (finiteNat m /\ zSucc m t)"
			'(!! mBeta x @ oreqd emptyCong (!! exeqd m @ aneq2d succEqR)))
		(theorem F lwZ_finCases ((bound y m set))
			#"finiteNat y -> zEmpty y \/ E. m (finiteNat m /\ zSucc m y)"
			'(Lsyl (bi1i (!! lwZ_fcAt aux1)) @ ax_mp
				(iani (!! ax_gen z @ Lsyl (bi2i lwZ_fcAt) orl)
					(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i lwZ_fcAt) @ orrd @ Lsyl
						(!! put m @ exp @ iand (mpbird (Lsyl bFin anl) (Lsyl anl anr))
							(mpbird (Lsyl succEqL anl) (Lsyl anr anr))) @ iand
						(Lsyl (eori finiteZero (!! eex m (imp finiteStep))) (Lsyl (bi1i lwZ_fcAt) anl))
						anr)) finiteInduction))
		(theorem F lwZ_restZeroEq ((L class) (bound e l set))
			#"quote_isSet L -> zEmpty e -> lw_rest L e l -> l = L"
			'(exp @ !! opsUse s anl @ exp @ mEqTrd
				(Lsyl (bi2i mSetEq) @ mpbid (Lsyl foldZeroEq (Lsyl anlr anl))
					(mpbid (Lsyl lwZ_restSet (Lsyl anr anl)) anr)) (Lsyl anr anl)))
		(theorem F lwZ_restNilSucc ((bound y m l set)) #"finiteNat m -> zSucc m y -> ~ lw_rest quote_nil y l"
			'(exp @ !! nexd z @ inotda @ sylc absurd
				(Lsyl (!! eex w @ Lsyl lwZ_tlNE anl) (Lmpd anrr (sylc quote_foldUncons anll anlr)))
				(Lsyl quote_eqNil anrl)))
		(theorem F lwZ_restCons ((W R class) (bound y m l set))
			#"finiteNat m -> zSucc m y -> quote_isSet W -> quote_isSet R -> (lw_rest (quote_cons W R) y l <-> lw_rest R m l)"
			(let*
				((fm '(Lsyl an3l (Lsyl an3l anl))) (sm '(Lsyl anllr (Lsyl an3l anl)))
					(seq '(mEqTrd (Lsyl (bi1i quote_pairOp) anr) (sylc quote_pairEq (Lsyl anr anll) anlr))))
				`(exp
					(exp
						(exp
							(!! opsUse w anlr
								(!! opsUse r (Lsyl anr anl) (!! opsUse s (La1i orderedPairExists) (bitrd (Lsyl lwZ_restSet ,seq) (bitr4d (ibid (exp (Lmpd (Lmpd anr (sylc quote_foldUncons ,fm ,sm)) (Lcom12 (!! eex v (Lcom12 (exp (mpbid (Lsyl quote_foldBaseEq (sylc lwZ_tlFun (Lsyl anr anll) anrl)) anrr))))))) (exp (Lmpd (Lsyl anllr (Lsyl an3l anl)) (Lmpd anr (Lmpd (Lsyl an3l (Lsyl an3l anl)) (Lsyl quote_foldCons (Lsyl (bi2i lwZ_tlAt) (Lsyl (!! iex w) (Lsyl anr anl))))))))) (Lsyl lwZ_restSet anlr)))))))))))
		(theorem F lwZ_lenNil ((bound y l set))
			#"A. y (finiteNat y -> (E. l (lw_rest quote_nil y l /\ zEmpty l) <-> y = mz))"
			'(!! ax_gen y @ Lmpd lwZ_finCases @ eord
				(exp @ bithd
					(Lsyl
						(!! put l @ exp @ iand
							(sylc lw_restZero anr (Lsyl mZeroBridge (mpbird (Lsyl emptyCong anl) anr)))
							(mpbird (Lsyl emptyCong anl) anr)) anr) (Lsyl mZeroBridge anr))
				(Lcom12 @ !! eex m @ Lcom12 @ exp @ binthd
					(!! nexd l @ Lsyl (ax_mp anl con3) (sylc lwZ_restNilSucc anrl anrr))
					(mtand (Lsyl pPeano1 (Lsyl indNatCv anrl))
						(mEqTrd (Lsyl Teqcom (Lsyl mSuccBridge (Lsyl anrr anl))) anr)))))
		(theorem F lwZ_lenConsZ ((W R A class) (bound y l set))
			#"quote_isSet W -> quote_isSet R -> pNat A -> zEmpty y -> (E. l (lw_rest (quote_cons W R) y l /\ zEmpty l) <-> y = ms A)"
			(let* ((iw '(Lsyl anll (Lsyl anl anl))) (ir '(Lsyl anlr (Lsyl anl anl))))
				`(exp
					(exp
						(exp
							(binthd
								(!! nexd l (inotda (sylc absurd (Lmpd (Lmpd anrl (Lmpd (Lsyl anr anl) (Lsyl lwZ_restZeroEq (sylc quote_pairIsSet ,iw ,ir)))) (sylc quote_consNonEmpty ,iw ,ir)) anrr)))
								(mtand (Lsyl pPeano1 (Lsyl anr anl)) (mEqTrd (Lsyl Teqcom anr) (Lsyl mZeroBridge (Lsyl anr anl))))))))))
		(theorem F lwZ_lenConsS ((W R class) (bound y m l set))
			#"finiteNat m -> zSucc m y -> quote_isSet W -> quote_isSet R -> (E. l (lw_rest (quote_cons W R) y l /\ zEmpty l) <-> E. l (lw_rest R m l /\ zEmpty l))"
			'(exp @ exp @ exp @ !! exeqd l @ aneq1d @ Lmpd anr @ Lmpd anlr @ sylc lwZ_restCons an3l anllr))
		(theorem F lwZ_lenCons ((W R A class) (bound y k l set))
			#"quote_isSet W -> quote_isSet R -> pNat A -> A. k (finiteNat k -> (E. l (lw_rest R k l /\ zEmpty l) <-> k = A)) -> finiteNat y -> (E. l (lw_rest (quote_cons W R) y l /\ zEmpty l) <-> y = ms A)"
			(let*
				((iw '(Lsyl anll (Lsyl anll anl))) (ir '(Lsyl anlr (Lsyl anll anl)))
					(na '(Lsyl anr (Lsyl anll anl)))
					(cg '(imeqd bFin (bieqd (!! exeqd l (aneq1d lwZ_restIdx)) bEqSet1))))
				`(exp
					(exp
						(exp
							(exp
								(Lmpd (Lsyl lwZ_finCases anr) (eord (exp (Lmpd anr (Lmpd ,na (Lmpd ,ir (Lsyl lwZ_lenConsZ ,iw))))) (Lcom12 (!! eex m (Lcom12 (exp (bitrd (Lmpd ,ir (Lmpd ,iw (sylc lwZ_lenConsS anrl anrr))) (bitrd (Lmpd anrl (Lsyl (!! get k (bi1d ,cg)) (Lsyl anlr anl))) (bicomd (bitrd (Lsyl Teqeq1 (Lsyl mSuccBridge anrr)) (sylc pPeano2 (Lsyl indNatCv anrl) ,na)))))))))))))))))
		(theorem F lwZ_lenOf ((L A class) (bound y l set))
			#"pNat A -> A. y (finiteNat y -> (E. l (lw_rest L y l /\ zEmpty l) <-> y = A)) -> lw_len L = A"
			'(exp @ sylc (!! pTheid aux2) anl @ Lsyl
				(alimi @ exp @ bitrd (Lsyl (!! lwZ_abAt aux1) anr) @ bitrd (Lmpd anr anl)
					(bicomd (Lsyl bSingleAt anr))) anr))
		(define (lwZ_isPair a b) (list 'ax_mp b (list 'ax_mp a 'quote_pairIsSet)))
		(define lwZ_isRef0 (lwZ_isPair (lwZ_isNat 1) (lwZ_isNat 0)))
		(define (lwZ_isW x y) (lwZ_isPair (lwZ_isNat 0) (lwZ_isPair (lwZ_isNat 0) (lwZ_isPair x y))))
		# `A. y (... <-> y = n)` for `quote_cons W R`, from the facts for `R`
		(define (lwZ_lenStep v isw isr na h)
			(list '!! 'ax_gen v
				(list 'ax_mp h (list 'ax_mp na (list 'ax_mp isr (list 'ax_mp isw 'lwZ_lenCons))))))
		(theorem F lwZ_lenHello () #"lw_len quote_helloBody = ms mz"
			(with-dummies (aux1 aux2)
				(list 'ax_mp
					(lwZ_lenStep 'y (lwZ_isW lwZ_isRef0 (lwZ_isPair (lwZ_isNat 1) (lwZ_isNat 1)))
						(lwZ_isNat 0) 'pZeroNat 'lwZ_lenNil) '(ax_mp (ax_mp pZeroNat pSuccNat) lwZ_lenOf))))
		(theorem F lwZ_lenSwap () #"lw_len quote_swapBody = ms (ms mz)"
			(with-dummies (aux1 aux2)
				(let* ((lit5 (lwZ_isPair (lwZ_isNat 0) (lwZ_isNat 5))))
					(let* ((tl (lwZ_isW (lwZ_isPair (lwZ_isNat 0) (lwZ_isNat 0)) lit5)))
						(list 'ax_mp
							(lwZ_lenStep 'y (lwZ_isW lwZ_isRef0 lit5) (lwZ_isPair tl (lwZ_isNat 0))
								'(ax_mp pZeroNat pSuccNat)
								(lwZ_lenStep 'k tl (lwZ_isNat 0) 'pZeroNat 'lwZ_lenNil))
							'(ax_mp (ax_mp (ax_mp pZeroNat pSuccNat) pSuccNat) lwZ_lenOf))))))
		# The hello and two-writes quotes of R2.5.1 are supported
		(theorem F pub lw_helloOk () #"lw_ok mz lit_data quote_helloLets quote_helloBody quote_helloExit"
			(list 'mpbir '(ax_mp quote_helloAccepted lw_okIff)
				(list 'mpbir
					(list 'word_ltCongL
						(list 'Teqtr
							(list 'Taddeq2
								(list 'Teqtr (list 'Taddeq1 (list 'Teqtr (list 'Taddeq1 (list 'Teqtr '(Tmuleq1 lwZ_lenHello) (list 'Tmul11 (lwZ_nat 42)))) (lwZ_add 42 22))) (list 'Teqtr '(Taddeq2 (ax_mp lit_data_seq x_seqLength)) (lwZ_add 64 12))))
							(lwZ_add 120 76))) (lwZ_lt 196 (+ (expt 2 31) 1)))))
		(theorem F pub lw_swapOk () #"lw_ok mz quote_swapData quote_swapLets quote_swapBody quote_swapExit"
			(list 'mpbir '(ax_mp quote_swapAccepted lw_okIff)
				(list 'mpbir
					(list 'word_ltCongL
						(list 'Teqtr
							(list 'Taddeq2
								(list 'Teqtr (list 'Taddeq1 (list 'Teqtr (list 'Taddeq1 (list 'Teqtr '(Tmuleq1 lwZ_lenSwap) (list 'Tmul21 (lwZ_nat 42)))) (lwZ_add 84 22))) (list 'Teqtr '(Taddeq2 (ax_mp quote_swapSeq x_seqLength)) (lwZ_add 106 10))))
							(lwZ_add 120 116))) (lwZ_lt 236 (+ (expt 2 31) 1)))))))
