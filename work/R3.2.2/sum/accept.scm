# Transpiled once from R3.2.2/sum/accept.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 sum accept)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 sum valid) F) R3.2.2/sum/valid:)
		(prefix (only (R3.2.2 bk table) F) R3.2.2/bk/table:)
		(only (R3.2.2 stage R3.3.1 writer writer) wrW_growN)
		(only (R3.2.2 sum valid) sx-add sx-by sx-cnum sx-lt sx-nat sx-nth sx-suc))
	(export F sx-syl3 sx-ls sx-pr sx-bnum sx-gen sx-litN sx-litM sx-lift sx-split sx-tree sx-tree%m sx-atK sx-ltNb sx-addE sx-nlt sx-nodesF sx-nodes sx-sigG sx-kG sx-arg sx-argL sx-opC64 sx-opAddr sx-opBin sx-jmp sx-pq sx-termJmp sx-block)
	(begin
		(define F (unit "R3.2.2/sum/accept"))
		(import-unit F R3.2.2/sum/valid:F)
		(import-unit F R3.2.2/bk/table:F)
		(define (sx-syl3 h h1 h2 h3) `(Lmpd ,h3 (sylc ,h ,h1 ,h2)))
		# `anl` taken `d` times, and the conjunct `d` places from the right of a left-nested context
		(define (sx-ls d) (if (= d 1) 'anl `(Lsyl anl ,(sx-ls (- d 1)))))
		(define (sx-pr d) (if (= d 0) 'anr `(Lsyl anr ,(sx-ls d))))
		# Congruences
		(theorem F sxa_opEq ((F F2 A A2 K K2 class))
			#"F = F2 -> A = A2 -> K = K2 -> ir_op F A K = ir_op F2 A2 K2"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll @ sylc ir_pairEq anlr anr))
		(theorem F sxa_numCong ((N N2 class)) #"N = N2 -> bk_num N = bk_num N2"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq2d ir_eqeq2))
		(theorem F sxa_atCong ((L J J2 class)) #"J = J2 -> bk_at L J = bk_at L J2"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq1d ir_eqeq2))
		(theorem F sxa_fstCong ((X Y class)) #"X = Y -> bk_fst X = bk_fst Y"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq1d ir_eqeq2))
		(theorem F sxa_sndCong ((X Y class)) #"X = Y -> bk_snd X = bk_snd Y"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq1d ir_eqeq2))
		(theorem F sxa_bvCong ((L J J2 class)) #"J = J2 -> bk_bv L J = bk_bv L J2"
			'(Lsyl sxa_fstCong sxa_atCong))
		(theorem F sxa_nodeCong ((L J M M2 class)) #"M = M2 -> bk_node L J M = bk_node L J M2"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq2d ir_eqeq2))
		(theorem F sxa_isOpCong ((T T2 class)) #"T = T2 -> (bk_isOp T <-> bk_isOp T2)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 ir_eqeq1))
		(theorem F sxa_wbCong ((M M2 class) (x set)) #"M = M2 -> (word_below M x <-> word_below M2 x)"
			'(aneq2d ordLtCongR))
		(theorem F sxa_listCong ((L L2 N N2 class)) #"L = L2 -> N = N2 -> (bk_list L N <-> bk_list L2 N2)"
			'(exp @ aneqd (Lsyl bNatCong anr) (!! exeqd aux1 @ aneq1d @ sylc sxv_dropCong anl anr)))
		(theorem F sxa_chainCong ((L J N N2 class)) #"N = N2 -> (bk_chain L J N <-> bk_chain L J N2)"
			'(aneqd bNatCong @ aneqd (noteqd @ Lsyl sxa_isOpCong sxa_nodeCong) (!! aleqd aux1 @ imeq1d sxa_wbCong)))
		(theorem F sxa_resCongX ((X X2 T class)) #"X = X2 -> (bk_resTy X T <-> bk_resTy X2 T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) '(exeqd @ exeqd @ exeqd @ aneq1d ir_eqeq1)))
		(theorem F sxa_resCongT ((X T T2 class)) #"T = T2 -> (bk_resTy X T <-> bk_resTy X T2)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exeqd @ exeqd @ exeqd @ aneq2d @ oreqd
					(oreqd (oreqd (oreqd (aneq2d ir_eqeq1) (aneq2d ir_eqeq1)) (aneq2d ir_eqeq1))
						(aneq2d ir_eqeq1)) (exeqd @ exeqd @ aneq2d ir_eqeq1))))
		(theorem F sxa_tyCongM ((L J M M2 N T class)) #"M = M2 -> (bk_ty L J M N T <-> bk_ty L J M2 N T)"
			'(oreqd (aneqd ordLtCongR (!! exeqd aux1 @ aneq1d ir_eqeq2))
				(aneqd (noteqd ordLtCongR) (exeqd @ aneq1d @ Lsyl Teqeq1 Taddeq1))))
		(theorem F sxa_tyCongT ((L J M N T T2 class)) #"T = T2 -> (bk_ty L J M N T <-> bk_ty L J M N T2)"
			`(oreqd (aneq2d @ !! exeqd aux1 @ aneq2d sxa_resCongT)
				(aneq2d @ exeqd @ aneq2d ,(sx-syl3 'sxv_nthCong '(La1i mEqId) '(La1i mEqId) 'Lid))))
		(theorem F sxa_argCongM ((L J M M2 X T class)) #"M = M2 -> (bk_arg L J M X T <-> bk_arg L J M2 X T)"
			'(!! exeqd aux1 @ aneq2d @ aneqd (Lsyl ordLtCongR Taddeq2) sxa_tyCongM))
		(theorem F sxa_argCongX ((L J M X X2 T class)) #"X = X2 -> (bk_arg L J M X T <-> bk_arg L J M X2 T)"
			'(!! exeqd aux1 @ aneq1d ir_eqeq1))
		(theorem F sxa_argCongT ((L J M X T T2 class)) #"T = T2 -> (bk_arg L J M X T <-> bk_arg L J M X T2)"
			'(!! exeqd aux1 @ aneq2d @ aneq2d sxa_tyCongT))
		(theorem F sxa_argWCongM ((L J M M2 X class))
			#"M = M2 -> (bk_argWord L J M X <-> bk_argWord L J M2 X)"
			'(!! exeqd aux1 @ aneq2d sxa_argCongM))
		(theorem F sxa_argWCongX ((L J M X X2 class))
			#"X = X2 -> (bk_argWord L J M X <-> bk_argWord L J M X2)"
			'(!! exeqd aux1 @ aneq2d sxa_argCongX))
		(theorem F sxa_opOkCong ((L J M M2 class)) #"M = M2 -> (bk_opOk L J M <-> bk_opOk L J M2)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				'(exeqd @ exeqd @ exeqd @ aneqd (Lsyl ir_eqeq1 sxa_nodeCong)
					(oreqd
						(oreqd (oreqd biidd biidd)
							(aneq2d @ exeqd @ exeqd @ aneq2d @ aneqd sxa_argCongM sxa_argCongM)) biidd))))
		(theorem F sxa_jmpCongM ((L J M M2 X A class))
			#"M = M2 -> (bk_jmpOk L J M X A <-> bk_jmpOk L J M2 X A)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				'(aneqd
					(aneqd (exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq1d @ aneq2d ir_eqeq2)
						(aneq2d @ aneq2d @ Lsyl word_ltCongL @ Lsyl Taddeq1 Taddeq2))
					(aleqd @ imeq2d @ exeqd @ aneq2d sxa_argWCongM))))
		# `bk_termOk` at a given terminator position
		(def F local sxa_termN ((L J N class) (dummy a a1 a2 b c x x1 x2 set)) wff
			#"E. x (bk_node L J N = ir_exit x /\ bk_arg L J N x (ir_tWord ir_w1)) \/ E. x E. a (bk_node L J N = ir_jmp x a /\ bk_jmpOk L J N x a) \/ E. x E. b E. c (bk_node L J N = ir_br x b c /\ (bk_arg L J N x (ir_tWord ir_w1) /\ E. x1 E. a1 E. x2 E. a2 ((b = ir_jmp x1 a1 /\ c = ir_jmp x2 a2) /\ (bk_jmpOk L J N x1 a1 /\ bk_jmpOk L J N x2 a2))))")
		(theorem F sxa_termNCong ((L J N N2 class)) #"N = N2 -> (sxa_termN L J N <-> sxa_termN L J N2)"
			'(oreqd
				(oreqd (!! exeqd aux2 @ aneqd (Lsyl ir_eqeq1 sxa_nodeCong) sxa_argCongM)
					(exeqd @ !! exeqd aux1 @ aneqd (Lsyl ir_eqeq1 sxa_nodeCong) sxa_jmpCongM))
				(exeqd @ !! exeqd aux3 @ !! exeqd aux4 @ aneqd (Lsyl ir_eqeq1 sxa_nodeCong) @ aneqd sxa_argCongM @ !! exeqd aux5 @
					!! exeqd aux6 @ !! exeqd aux7 @ !! exeqd aux8 @ aneq2d @ aneqd sxa_jmpCongM sxa_jmpCongM)))
		(theorem F sxa_termI ((L J N class)) #"bk_n L J = N -> sxa_termN L J N -> bk_termOk L J"
			'(bi2d @ sxa_termNCong))
		# Components of pairs and blocks
		(theorem F sxa_fst ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_fst (ir_pair A B) = A"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux4 @ !! eex aux2 @ mpbid
					(Lsyl eal @ Lsyl anl @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anll anr) (Lsyl anl anl)))))
		(theorem F sxa_snd ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_snd (ir_pair A B) = B"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux2 @ !! eex aux4 @ mpbid
					(Lsyl eal @ Lsyl anr @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anlr anr) (Lsyl anl anl)))))
		(theorem F sxa_nthAt ((L N X class) (hX #"ir_isSet X")) #"bk_nth L N X -> bk_at L N = X"
			'(mpi hX @ Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ sylc ir_eqtr
				(Lsyl bk_nthAt @ mpbird (Lmpd anr @ sylc sxv_nthCong (La1i mEqId) (La1i mEqId)) anl) anr))
		(theorem F sxa_atSnd ((L J V S B class) (hV #"ir_isSet V") (hS #"ir_isSet S") (hB #"ir_isSet B"))
			#"bk_at L J = ir_block V S B -> bk_snd (bk_at L J) = ir_pair S B"
			(mm1-proof (sx-by '(sylc ir_eqtr sxa_sndCong (La1i (sxa_snd _ _))))))
		(theorem F sxa_atSig ((L J V S B class) (hV #"ir_isSet V") (hS #"ir_isSet S") (hB #"ir_isSet B"))
			#"bk_at L J = ir_block V S B -> bk_sig L J = S"
			(mm1-proof (sx-by '(sylc ir_eqtr (Lsyl sxa_fstCong (sxa_atSnd hV hS hB)) (La1i (sxa_fst _ _))))))
		(theorem F sxa_atBody ((L J V S B class) (hV #"ir_isSet V") (hS #"ir_isSet S") (hB #"ir_isSet B"))
			#"bk_at L J = ir_block V S B -> bk_body L J = B"
			(mm1-proof (sx-by '(sylc ir_eqtr (Lsyl sxa_sndCong (sxa_atSnd hV hS hB)) (La1i (sxa_snd _ _))))))
		(theorem F sxa_atBv ((L J V S B class) (hV #"ir_isSet V") (hS #"ir_isSet S") (hB #"ir_isSet B"))
			#"bk_at L J = ir_block V S B -> bk_bv L J = V"
			(mm1-proof (sx-by '(sylc ir_eqtr sxa_fstCong (La1i (sxa_fst _ _))))))
		# Nodes
		(theorem F sxa_isOp ((F A K T class) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"T = ir_op F A K -> bk_isOp T"
			`(mpi hF @ !! eximd aux1 @ exp @ mpi hA @ !! eximd aux2 @ exp @ mpi hK @ !! eximd aux3 @ exp @ sylc ir_eqtr an3l
				,(sx-syl3 'sxa_opEq '(Lsyl ir_eqcom (Lsyl anlr anl)) '(Lsyl ir_eqcom anlr)
					'(Lsyl ir_eqcom anr))))
		(theorem F sxa_notOp ((A R T class) (hA #"ir_isSet A") (hR #"ir_isSet R"))
			#"T = ir_pair (ir_s A) R -> ~ bk_isOp T"
			(mm1-proof
				(sx-by
					'(mtd (La1i ir_sNeCz)
						(Lcom12
							(!! eex f
								(!! eex a (!! eex k (Lcom12 (exp (Lsyl anl (Lsyl (sv_inj _ _ _ _) (sylc ir_eqtr3 anl anr)))))))))))))
		(theorem F sxa_nodeS ((L J M F A K class) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"pNat M -> bk_node L J M = ir_op F A K -> bk_node L J (ms M) = K"
			`(exp @ mpi hF @ Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ mpi hA @ Lcom12 @ !! eex aux2 @ Lcom12 @ exp @ mpi hK @
				Lcom12 @ !! eex aux3 @ Lcom12 @ exp @ sylc ir_eqtr
				(sylc bk_nodeSucc (Lsyl anl an3l)
					(sylc ir_eqtr (Lsyl anr an3l)
						,(sx-syl3 'sxa_opEq '(Lsyl ir_eqcom (Lsyl anlr anl)) '(Lsyl ir_eqcom anlr)
							'(Lsyl ir_eqcom anr)))) anr))
		# Static result types
		(theorem F sxa_resI
			((bound f l v s set) (X F A K T class) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"f = F -> (E. l f = ir_fConst1 l /\ T = ir_tWord ir_w1) \/ (E. l f = ir_fConst64 l /\ T = ir_tWord ir_w64) \/ (f = ir_fEq64 /\ T = ir_tWord ir_w1) \/ ((f = ir_fAdd64 \/ f = ir_fSub64) /\ T = ir_tWord ir_w64) \/ E. v E. s (f = ir_fAddr v s /\ T = ir_tCode s)"))
			#"X = ir_op F A K -> bk_resTy X T"
			`(mpi hF @ eximd @ exp @ mpi hA @ !! eximd aux1 @ exp @ mpi hK @ !! eximd aux2 @ exp @ iand
				(sylc ir_eqtr an3l
					,(sx-syl3 'sxa_opEq '(Lsyl ir_eqcom (Lsyl anlr anl)) '(Lsyl ir_eqcom anlr)
						'(Lsyl ir_eqcom anr))) (Lsyl h (Lsyl anlr anl))))
		(theorem F sxa_resC64 ((X Lt A K class) (hL #"ir_isSet Lt") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"X = ir_op (ir_fConst64 Lt) A K -> bk_resTy X (ir_tWord ir_w64)"
			(mm1-proof
				(sx-by
					'(sxa_resI _ hA hK
						(Lsyl orl
							(Lsyl orl
								(Lsyl orl (Lsyl orr (iand (mpi hL (eximd (exp (sylc ir_eqtr anl (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))))) (La1i mEqId))))))))))
		(theorem F sxa_resEq ((X A K class) (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"X = ir_op ir_fEq64 A K -> bk_resTy X (ir_tWord ir_w1)"
			(mm1-proof (sx-by '(sxa_resI _ hA hK (Lsyl orl (Lsyl orl (Lsyl orr (iand Lid (La1i mEqId)))))))))
		(theorem F sxa_resAdd ((X A K class) (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"X = ir_op ir_fAdd64 A K -> bk_resTy X (ir_tWord ir_w64)"
			(mm1-proof (sx-by '(sxa_resI _ hA hK (Lsyl orl (Lsyl orr (iand orl (La1i mEqId))))))))
		(theorem F sxa_resSub ((X A K class) (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"X = ir_op ir_fSub64 A K -> bk_resTy X (ir_tWord ir_w64)"
			(mm1-proof (sx-by '(sxa_resI _ hA hK (Lsyl orl (Lsyl orr (iand orr (La1i mEqId))))))))
		# Arguments: a result `N` back from node `M`, or parameter `N - M`
		(theorem F sxa_argRes
			((G wff) (L J M X T N I class) (nN #"pNat N") (nI #"pNat I") (hx #"G -> X = bk_num N")
				(hlt #"G -> paLT N (pAdd (bk_k L J) M)") (hm #"paLT N M") (hi #"pAdd (pAdd I N) u1 = M")
				(hr #"G -> bk_resTy (bk_node L J I) T"))
			#"G -> bk_arg L J M X T"
			'(mpi nN @ !! eximd aux1 @ exp @ iand
				(sylc ir_eqtr (Lsyl hx anl) (Lsyl sxa_numCong (Lsyl ir_eqcom (Lsyl anr anr))))
				(iand (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl hlt anl))
					(orld @ iand (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i hm))
						(mpi nI @ !! eximd aux2 @ exp @ iand
							(sylc ir_eqtr (Lsyl Taddeq1 (sylc pAddEq (Lsyl anr anr) (Lsyl anr (Lsyl anr anl)))) (La1i hi))
							(mpbird (Lsyl sxa_resCongX (Lsyl sxa_nodeCong (Lsyl anr anr))) (Lsyl hr (Lsyl anl anl))))))))
		(theorem F sxa_argPar
			((G wff) (L J M X T N I S class) (nN #"pNat N") (nI #"pNat I") (hx #"G -> X = bk_num N")
				(hlt #"G -> paLT N (pAdd (bk_k L J) M)") (hm #"~ paLT N M") (hi #"pAdd M I = N")
				(hs #"G -> bk_sig L J = S") (hn #"bk_nth S I T"))
			#"G -> bk_arg L J M X T"
			`(mpi nN @ !! eximd aux1 @ exp @ iand
				(sylc ir_eqtr (Lsyl hx anl) (Lsyl sxa_numCong (Lsyl ir_eqcom (Lsyl anr anr))))
				(iand (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl hlt anl))
					(orrd @ iand (mpbird (Lsyl noteq (Lsyl word_ltCongL (Lsyl anr anr))) (La1i hm))
						(mpi nI @ !! eximd aux2 @ exp @ iand
							(sylc ir_eqtr (Lsyl Taddeq2 (Lsyl anr anr)) (sylc ir_eqtr (La1i hi) (Lsyl ir_eqcom (Lsyl anr (Lsyl anr anl)))))
							(mpbird ,(sx-syl3 'sxv_nthCong '(Lsyl hs (Lsyl anl anl)) '(Lsyl anr anr) '(La1i mEqId)) (La1i hn)))))))
		(theorem F sxa_w64Set () #"ir_isSet (ir_tWord ir_w64)"
			(mm1-proof (sx-by '(ir_pairIsSet _ _))))
		(theorem F sxa_argW ((G wff) (L J M X class) (h #"G -> bk_arg L J M X (ir_tWord ir_w64)"))
			#"G -> bk_argWord L J M X"
			'(mpi sxa_w64Set @ !! eximd aux1 @ exp @ iand (orrd anr) (mpbird (Lsyl sxa_argCongT anr) (Lsyl h anl))))
		(theorem F sxa_ltK ((G wff) (L J M N K0 class) (kG #"G -> bk_k L J = K0") (h #"paLT N (pAdd K0 M)"))
			#"G -> paLT N (pAdd (bk_k L J) M)"
			'(mpbird (Lsyl ordLtCongR (Lsyl Taddeq1 kG)) (La1i h)))
		# Supported operations: one lemma per disjunct of `bk_opOk`
		(theorem F sxa_opOkI
			((bound f a l x y v s j b set) (G wff) (L J M F A K class) (hF #"ir_isSet F") (hA #"ir_isSet A")
				(hK #"ir_isSet K") (e #"G -> bk_node L J M = ir_op F A K")
				(h
					#"G -> f = F -> a = A -> (E. l ((f = ir_fConst1 l /\ a = cz) /\ word_below word_mod1 l) \/ E. l ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l) \/ ((f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64) /\ E. x E. y (a = ir_l2 x y /\ (bk_arg L J M x (ir_tWord ir_w64) /\ bk_arg L J M y (ir_tWord ir_w64)))) \/ E. v E. s ((f = ir_fAddr v s /\ a = cz) /\ E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b)))"))
			#"G -> bk_opOk L J M"
			`(mpi hF @ eximd @ exp @ mpi hA @ eximd @ exp @ mpi hK @ !! eximd aux1 @ exp @ iand
				(sylc ir_eqtr (Lsyl e an3l)
					,(sx-syl3 'sxa_opEq '(Lsyl ir_eqcom (Lsyl anlr anl)) '(Lsyl ir_eqcom anlr)
						'(Lsyl ir_eqcom anr))) (Lmpd anlr @ Lmpd (Lsyl anlr anl) (Lsyl h an3l))))
		(theorem F sxa_dC64 ((bound l set) (Lt class) (f a set) (n #"pNat Lt") (lt #"paLT Lt word_mod64"))
			#"f = ir_fConst64 Lt -> a = cz -> E. l ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l)"
			'(exp @ mpi n @ eximd @ exp @ iand
				(iand (sylc ir_eqtr anll (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom (Lsyl anr anr))))
					anlr) (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i lt)))))
		(theorem F sxa_dBin
			((bound x y set) (G wff) (L J M X1 X2 class) (a set) (hX1 #"ir_isSet X1") (hX2 #"ir_isSet X2")
				(h1 #"G -> bk_arg L J M X1 (ir_tWord ir_w64)") (h2 #"G -> bk_arg L J M X2 (ir_tWord ir_w64)"))
			#"G -> a = ir_l2 X1 X2 -> E. x E. y (a = ir_l2 x y /\ (bk_arg L J M x (ir_tWord ir_w64) /\ bk_arg L J M y (ir_tWord ir_w64)))"
			'(exp @ mpi hX1 @ eximd @ exp @ mpi hX2 @ eximd @ exp @ iand
				(sylc ir_eqtr (Lsyl anr anll)
					(sylc ir_pairEq (Lsyl ir_eqcom anlr) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId))))
				(iand (mpbird (Lsyl sxa_argCongX anlr) (Lsyl h1 an3l))
					(mpbird (Lsyl sxa_argCongX anr) (Lsyl h2 an3l)))))
		(theorem F sxa_dAddr
			((bound v s j b set) (L V S B K0 class) (f a set) (hV #"ir_isSet V") (hS #"ir_isSet S")
				(hB #"ir_isSet B") (nK #"pNat K0") (lt #"paLT K0 (bk_nb L)")
				(at #"bk_at L K0 = ir_block V S B"))
			#"f = ir_fAddr V S -> a = cz -> E. v E. s ((f = ir_fAddr v s /\ a = cz) /\ E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b))"
			'(exp @ mpi hV @ eximd @ exp @ mpi hS @ eximd @ exp @ iand
				(iand
					(sylc ir_eqtr (Lsyl anl anll)
						(sylc ir_pairEq (La1i mEqId)
							(sylc ir_pairEq (Lsyl ir_eqcom anlr) (Lsyl ir_eqcom anr)))) (Lsyl anr anll))
				(mpi nK @ eximd @ exp @ mpi hB @ eximd @ exp @ iand
					(iand (Lsyl anl (Lsyl anr anl))
						(mpbird (Lsyl word_ltCongL (Lsyl anr (Lsyl anr anl))) (La1i lt)))
					(sylc ir_eqtr (Lsyl sxa_atCong (Lsyl anr (Lsyl anr anl)))
						(sylc ir_eqtr (La1i at)
							(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr (Lsyl anl anl))) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr (Lsyl anl anl))) (Lsyl ir_eqcom anr))))))))
		# A direct jump through the `addr` result `N` back from node `M`, to block `JJ`, with the literal arguments `AL`
		(theorem F sxa_jmpI
			((bound t y set) (G wff) (L J M X A XL AL N I V S K JJ NA class) (nN #"pNat N") (nI #"pNat I")
				(hV #"ir_isSet V") (hS #"ir_isSet S") (hK #"ir_isSet K") (nJ #"pNat JJ")
				(ltJ #"paLT JJ (bk_nb L)") (hbv #"bk_bv L JJ = V") (hX #"G -> X = XL") (eX #"XL = bk_num N")
				(hi #"pAdd (pAdd I N) u1 = M") (hnode #"G -> bk_node L J I = ir_op (ir_fAddr V S) cz K")
				(hA #"G -> A = AL") (hl #"bk_list AL NA") (h5 #"paLT NA (Tb1 u2)")
				(h12 #"G -> paLT (pAdd (pAdd (bk_k L J) M) NA) (Tb0 (Tb0 (Tb1 u1)))")
				(ha #"G -> A. t (word_below NA t -> E. y (bk_nth AL t y /\ bk_argWord L J M y))"))
			#"G -> bk_jmpOk L J M X A"
			(mm1-proof
				(let*
					((len '(Lsyl bk_listLen (mpbird (sylc sxa_listCong hA (La1i mEqId)) (La1i hl))))
						(g (sx-ls 5)) (nn `(Lsyl anr ,(sx-pr 4))) (ii `(Lsyl anr ,(sx-pr 3))) (vv (sx-pr 2))
						(ss (sx-pr 1)) (kk (sx-pr 0)))
					(refine
						`(iand
							(iand
								(mpi nN (!! eximd aux1 (exp (mpi nI (!! eximd aux2 (exp (mpi hV (!! eximd aux3 (exp (mpi hS (!! eximd aux4 (exp (mpi hK (!! eximd aux5 (exp (iand (iand (sylc ir_eqtr (Lsyl hX ,g) (sylc ir_eqtr (La1i eX) (Lsyl sxa_numCong (Lsyl ir_eqcom ,nn)))) (sylc ir_eqtr (Lsyl Taddeq1 (sylc pAddEq ,ii ,nn)) (La1i hi))) (iand (sylc ir_eqtr (Lsyl sxa_nodeCong ,ii) (sylc ir_eqtr (Lsyl hnode ,g) ,(sx-syl3 'sxa_opEq `(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom ,vv) (Lsyl ir_eqcom ,ss))) '(La1i mEqId) `(Lsyl ir_eqcom ,kk)))) (mpi nJ (!! eximd aux6 (exp (iand (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i ltJ))) (sylc ir_eqtr (Lsyl sxa_bvCong (Lsyl anr anr)) (sylc ir_eqtr (La1i hbv) (Lsyl ir_eqcom (Lsyl ,vv anl)))))))))))))))))))))))))
								(iand (mpbird (sylc sxa_listCong hA ,len) (La1i hl)) (iand (mpbird (Lsyl word_ltCongL ,len) (La1i h5)) (mpbird (Lsyl word_ltCongL (Lsyl Taddeq2 ,len)) h12))))
							(mpbird
								(aleqd (imeqd (aneq2d (Lsyl ordLtCongR ,len)) (exeqd (aneq1d ,(sx-syl3 'sxv_nthCong 'hA '(La1i mEqId) '(La1i mEqId))))))
								ha))))))
		# A supported block from its parts
		(theorem F sxa_blockI
			((bound i t m set) (G wff) (L J V S B K0 N class) (hV #"ir_isSet V") (hS #"ir_isSet S")
				(hB #"ir_isSet B") (at #"G -> bk_at L J = ir_block V S B") (hl #"bk_list S K0")
				(hsig #"G -> A. i (word_below (bk_k L J) i -> E. t (bk_nth (bk_sig L J) i t /\ bk_wordTy t))")
				(hch #"G -> bk_chain L J N") (hlt #"paLT (pAdd K0 N) (Tb0 (Tb0 (Tb1 u1)))")
				(hops #"G -> A. m (word_below (bk_n L J) m -> bk_opOk L J m)") (ht #"G -> bk_termOk L J"))
			#"G -> bk_blockOk L J"
			(mm1-proof
				(let* ((sig '(Lsyl (sxa_atSig hV hS hB) at)))
					(let* ((kG `(Lsyl bk_listLen (mpbird (sylc sxa_listCong ,sig (La1i mEqId)) (La1i hl)))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5)
							`(iand
								(iand (mpi hV (eximd (exp (mpi hS (eximd (exp (mpi hB (eximd (exp (sylc ir_eqtr (Lsyl at an3l) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr anl)) (sylc ir_pairEq (Lsyl ir_eqcom anlr) (Lsyl ir_eqcom anr))))))))))))) (iand (mpbird (sylc sxa_listCong ,sig ,kG) (La1i hl)) hsig))
								(iand (Lmpd (Lsyl anl hch) (eximd (exp (iand (mpbird (Lsyl sxa_chainCong (Lsyl anr anr)) (Lsyl hch anl)) (mpbird (Lsyl word_ltCongL (sylc pAddEq (Lsyl ,kG anl) (Lsyl anr anr))) (La1i hlt)))))) (iand hops ht))))))))
		# Small literal facts
		(theorem F sxa_get ((A class) (h #"ir_isSet A")) #"ir_isSet A"
			'h)
		(theorem F sxa_nlt ((A B class) (nB #"pNat B") (h #"paLT B A")) #"~ paLT A B"
			'(mt (ordTrans nB h) (ordIrrefl nB)))
		(theorem F sxa_wordCong ((T T2 class)) #"T = T2 -> (bk_wordTy T <-> bk_wordTy T2)"
			'(oreqd ir_eqeq1 ir_eqeq1))
		(theorem F sxa_wW () #"bk_wordTy sx_w"
			'(orr mEqId))
		(theorem F sxa_sigW
			((bound t set) (L J S I T class) (i set) (hT #"ir_isSet T") (hn #"bk_nth S I T")
				(hw #"bk_wordTy T"))
			#"bk_sig L J = S -> i = I -> E. t (bk_nth (bk_sig L J) i t /\ bk_wordTy t)"
			`(exp @ mpi hT @ eximd @ exp @ iand
				(mpbird ,(sx-syl3 'sxv_nthCong '(Lsyl anl anl) '(Lsyl anr anl) 'anr) (La1i hn))
				(mpbird (Lsyl sxa_wordCong anr) (La1i hw))))
		(theorem F sxa_jArg
			((bound y set) (G wff) (L J M AL Q Y class) (t set) (hY #"ir_isSet Y") (hn #"bk_nth AL Q Y")
				(hw #"G -> bk_argWord L J M Y"))
			#"G -> t = Q -> E. y (bk_nth AL t y /\ bk_argWord L J M y)"
			`(exp @ mpi hY @ eximd @ exp @ iand
				(mpbird ,(sx-syl3 'sxv_nthCong '(La1i mEqId) '(Lsyl anr anl) 'anr) (La1i hn))
				(mpbird (Lsyl sxa_argWCongX anr) (Lsyl hw anll))))
		(theorem F sxa_czList () #"bk_list cz mz"
			'(sxv_dlList pZeroNat (sxv_dl0 ir_czIsSet)))
		(theorem F sxa_l2d1 ((X Y class) (hX #"ir_isSet X") (hY #"ir_isSet Y"))
			#"sxv_dl (ir_l2 X Y) u1 (ir_pair Y cz)"
			(mm1-proof (sx-by '(mpbi (sxv_dlCong wrW_s0) (sxv_dlS pZeroNat hX _ (sxv_dl0 _))))))
		(theorem F sxa_l2list ((X Y class) (hX #"ir_isSet X") (hY #"ir_isSet Y")) #"bk_list (ir_l2 X Y) u2"
			(mm1-proof
				(sx-by '(sxv_dlList tu2 (mpbi (sxv_dlCong wrW_s1) (sxv_dlS tu1 hY _ (sxa_l2d1 hX hY)))))))
		(theorem F sxa_l2n0 ((X Y class) (hX #"ir_isSet X") (hY #"ir_isSet Y")) #"bk_nth (ir_l2 X Y) mz X"
			(mm1-proof (sx-by '(sxv_dlNth hX _ (sxv_dl0 _)))))
		(theorem F sxa_l2n1 ((X Y class) (hX #"ir_isSet X") (hY #"ir_isSet Y")) #"bk_nth (ir_l2 X Y) u1 Y"
			(mm1-proof (sx-by '(sxv_dlNth hY _ (sxa_l2d1 hX hY)))))
		(theorem F sxa_l1list ((X class) (hX #"ir_isSet X")) #"bk_list (ir_l1 X) u1"
			(mm1-proof
				(sx-by '(sxv_dlList tu1 (mpbi (sxv_dlCong wrW_s0) (sxv_dlS pZeroNat hX _ (sxv_dl0 _)))))))
		(theorem F sxa_l1n0 ((X class) (hX #"ir_isSet X")) #"bk_nth (ir_l1 X) mz X"
			(mm1-proof (sx-by '(sxv_dlNth hX _ (sxv_dl0 _)))))
		# `ir_nK = bk_num K`
		(define (sx-bnum k)
			(if (= k 0) '(Teqcom bk_numZero)
				`(Teqtr (ir_pairEq mEqId ,(sx-bnum (- k 1)))
					(Teqtr (Teqcom (bk_numSucc ,(sx-nat (- k 1)))) (sxa_numCong ,(sx-suc (- k 1)))))))
		(define (sx-gen n d)
			(let* ((pq (sx-nth '(anl anll an3l an4l an5l an6l) d)))
				(if (= n 0) `(sylc absurd (Lsyl ordZeroLeast ,pq) anr)
					(if (= n 1)
						`(Lmpd (sylc (sxv_step pZeroNat wrW_s0) ,pq anr)
							(eord (exp ,(sx-gen 0 (+ d 1))) (exp anr)))
						`(Lmpd (sylc (sxv_step ,(sx-nat (- n 1)) ,(sx-suc (- n 1))) ,pq anr)
							(eord (exp (orld ,(sx-gen (- n 1) (+ d 1)))) (exp (orrd anr))))))))
		(theorem F sxa_i0 () #"cz = bk_num mz"
			(sx-bnum 0))
		(theorem F sxa_i1 () #"ir_n1 = bk_num u1"
			(sx-bnum 1))
		(theorem F sxa_i2 () #"ir_n2 = bk_num u2"
			(sx-bnum 2))
		(theorem F sxa_i3 () #"ir_n3 = bk_num (Tb1 u1)"
			(sx-bnum 3))
		(theorem F sxa_i4 () #"ir_n4 = bk_num u4"
			(sx-bnum 4))
		(theorem F sxa_i5 () #"ir_n5 = bk_num (Tb1 u2)"
			(sx-bnum 5))
		(theorem F sxa_lt1 ((Q class)) #"pNat Q -> paLT Q u1 -> Q = mz"
			`(exp ,(sx-gen 1 0)))
		(theorem F sxa_lt2 ((Q class)) #"pNat Q -> paLT Q u2 -> Q = mz \/ Q = u1"
			`(exp ,(sx-gen 2 0)))
		(theorem F sxa_lt3 ((Q class)) #"pNat Q -> paLT Q (Tb1 u1) -> (Q = mz \/ Q = u1) \/ Q = u2"
			`(exp ,(sx-gen 3 0)))
		(theorem F sxa_ecz () #"cz = mz"
			'mEqId)
		(theorem F sxa_ec1 () #"c1 = u1"
			(sx-cnum 1))
		(define (sx-litN e k) `(mpbir (bNatCong ,e) ,(sx-nat k)))
		(define (sx-litM e k)
			`(mpbir (word_ltCongL ,e) (anri ,(wrW_growN 61 (sx-nat k) `(iani tu8 ,(sx-lt k 8))))))
		(theorem F sxa_nCz () #"pNat cz"
			(sx-litN 'sxa_ecz 0))
		(theorem F sxa_nC1 () #"pNat c1"
			(sx-litN 'sxa_ec1 1))
		(theorem F sxa_nC3 () #"pNat c3"
			(sx-litN 'sxv_c3 3))
		(theorem F sxa_nC6 () #"pNat c6"
			(sx-litN 'sxv_c6 6))
		(theorem F sxa_mCz () #"paLT cz word_mod64"
			(sx-litM 'sxa_ecz 0))
		(theorem F sxa_mC1 () #"paLT c1 word_mod64"
			(sx-litM 'sxa_ec1 1))
		(theorem F sxa_mC3 () #"paLT c3 word_mod64"
			(sx-litM 'sxv_c3 3))
		(theorem F sxa_mC6 () #"paLT c6 word_mod64"
			(sx-litM 'sxv_c6 6))
		(theorem F sxa_at0 () #"bk_at sx_L mz = sxv_B0"
			(mm1-proof (sx-by '(sxa_nthAt _ sxv_n0))))
		(theorem F sxa_at1 () #"bk_at sx_L u1 = sxv_B1"
			(mm1-proof (sx-by '(sxa_nthAt _ sxv_n1))))
		(theorem F sxa_at2 () #"bk_at sx_L u2 = sxv_B2"
			(mm1-proof (sx-by '(sxa_nthAt _ sxv_n2))))
		(theorem F sxa_at3 () #"bk_at sx_L (Tb1 u1) = sxv_B3"
			(mm1-proof (sx-by '(sxa_nthAt _ sxv_n3))))
		(define (sx-lift d p) (if (= d 0) p `(Lsyl ,p ,(sx-ls d))))
		(define (sx-split n) (sx-nth `(,mm1-undef sxa_lt1 sxa_lt2 sxa_lt3 sxv_lt4) n))
		(define (sx-tree n f) (if (= n 1) (f 0) `(eord ,(sx-tree (- n 1) f) ,(f (- n 1)))))
		(define (sx-tree%m n f)
			(mm1-lazy
				(if (= n 1) (mm1-call f 0)
					(tac-bind (sx-tree%m (- n 1) f)
						(lambda (%u1)
							(tac-bind (mm1-call f (- n 1)) (lambda (%u2) (tac-return `(eord ,%u1 ,%u2)))))))))
		(define (sx-atK k) (sx-nth '(sxa_at0 sxa_at1 sxa_at2 sxa_at3) k))
		(define (sx-ltNb k) `(mpbir (ordLtCongR sxv_nb) ,(sx-lt k 4)))
		(define (sx-addE a b c) `(Teqtr (Taddeq1 ,(sx-add a b)) ,(sx-add (+ a b) c)))
		(define (sx-nlt n m) (if (= n m) `(ordIrrefl ,(sx-nat n)) `(sxa_nlt ,(sx-nat m) ,(sx-lt m n))))
		# Facts of the block in context `bk_at sx_L J = B`: nodes `0 .. n`, `bk_k`, `bk_sig`
		(define (sx-nodesF i p n)
			(if (> i n) '()
				(cons p
					(sx-nodesF (+ i 1)
						`(sylc ir_eqtr (La1i (sxa_nodeCong (Teqcom ,(sx-suc i))))
							(Lsyl (sxa_nodeS _ _ _ ,(sx-nat i)) ,p)) n))))
		(define (sx-nodes n) (sx-nodesF 0 '(sylc ir_eqtr (La1i bk_nodeZero) (sxa_atBody _ _ _)) n))
		(define sx-sigG '(sxa_atSig _ _ _))
		(define (sx-kG sl) `(Lsyl bk_listLen (mpbird (sylc sxa_listCong ,sx-sigG (La1i mEqId)) (La1i ,sl))))
		# Argument `spec` at node `M` in context depth `d` with `hx: X = bk_num n`; `blk` is `(kG K0 nodes)`;
		# `spec` is `(r n res)` (result of node `M - 1 - n`) or `(p n nth)` (parameter `n - M`)
		(define (sx-arg blk d M spec hx)
			(let ((%m2 blk))
				(cond
					((and (pair? %m2) (pair? (cdr %m2)) (pair? (cdr (cdr %m2))) (null? (cdr (cdr (cdr %m2)))))
						(let* ((kG (car %m2)) (K0 (car (cdr %m2))) (nodes (car (cdr (cdr %m2)))))
							(let ((%m3 spec))
								(cond ((and (pair? %m3) (equal? (car %m3) 'r) (pair? (cdr %m3)) (pair? (cdr (cdr %m3))) (null? (cdr (cdr (cdr %m3))))) (let* ((n (car (cdr %m3))) (res (car (cdr (cdr %m3))))) (let* ((i (- (- M 1) n))) `(sxa_argRes ,(sx-nat n) ,(sx-nat i) ,hx (sxa_ltK ,(sx-lift d kG) (mpbir (ordLtCongR ,(sx-add K0 M)) ,(sx-lt n (+ K0 M)))) ,(sx-lt n M) ,(sx-addE i n 1) (Lsyl ,res ,(sx-lift d (sx-nth nodes i))))))) ((and (pair? %m3) (equal? (car %m3) 'p) (pair? (cdr %m3)) (pair? (cdr (cdr %m3))) (null? (cdr (cdr (cdr %m3))))) (let* ((n (car (cdr %m3))) (nth (car (cdr (cdr %m3))))) (let* ((i (- n M))) `(sxa_argPar ,(sx-nat n) ,(sx-nat i) ,hx (sxa_ltK ,(sx-lift d kG) (mpbir (ordLtCongR ,(sx-add K0 M)) ,(sx-lt n (+ K0 M)))) ,(sx-nlt n M) ,(sx-add M i) ,(sx-lift d sx-sigG) ,nth)))) (else (error "match: no arm matches" %m3))))))
					(else (error "match: no arm matches" %m2)))))
		(define (sx-argL blk M spec)
			(let ((%m4 spec))
				(cond
					((and (pair? %m4) (pair? (cdr %m4)) (pair? (cdr (cdr %m4))) (null? (cdr (cdr (cdr %m4)))))
						(let* ((n (car (cdr %m4))))
							(sx-arg blk 0 M spec
								`(La1i ,(sx-nth '(sxa_i0 sxa_i1 sxa_i2 sxa_i3 sxa_i4 sxa_i5) n)))))
					(else (error "match: no arm matches" %m4)))))
		(define (sx-opC64 nodes q n m)
			`(sxa_opOkI _ _ _ ,(sx-nth nodes q) (La1i (syl6 (Lsyl orl (Lsyl orl orr)) (sxa_dC64 ,n ,m)))))
		(define (sx-opAddr nodes q k)
			`(sxa_opOkI _ _ _ ,(sx-nth nodes q)
				(La1i (syl6 orr (sxa_dAddr _ _ _ ,(sx-nat k) ,(sx-ltNb k) ,(sx-atK k))))))
		(define (sx-opBin blk q fc s1 s2)
			(let ((%m5 blk))
				(cond
					((and (pair? %m5) (pair? (cdr %m5)) (pair? (cdr (cdr %m5))) (null? (cdr (cdr (cdr %m5)))))
						(let* ((nodes (car (cdr (cdr %m5)))))
							`(sxa_opOkI _ _ _ ,(sx-nth nodes q)
								(exp (exp (Lsyl orl (Lsyl orr (iand (Lsyl ,fc (Lsyl anr anl)) (Lmpd anr (Lsyl (sxa_dBin _ _ ,(sx-argL blk q s1) ,(sx-argL blk q s2)) anll))))))))))
					(else (error "match: no arm matches" %m5)))))
		# A jump at terminator `N` in context depth `d`: `XL = ir_n nx`, through node `N - 1 - nx`, to block `jj`,
		# arguments `AL` of length `na` with list proof `al`, element proofs `ans`, argument specs `ss`
		(define (sx-jmp blk d N hX hA nx jj al na ans ss)
			(let ((%m6 blk))
				(cond
					((and (pair? %m6) (pair? (cdr %m6)) (pair? (cdr (cdr %m6))) (null? (cdr (cdr (cdr %m6)))))
						(let* ((kG (car %m6)) (K0 (car (cdr %m6))) (nodes (car (cdr (cdr %m6)))))
							(let* ((ix (- (- N 1) nx)))
								`(sxa_jmpI ,(sx-nat nx) ,(sx-nat ix) _ _ _ ,(sx-nat jj) ,(sx-ltNb jj) (sxa_atBv _ _ _ ,(sx-atK jj)) ,hX ,(sx-bnum nx) ,(sx-addE ix nx 1) ,(sx-lift d (sx-nth nodes ix)) ,hA ,al ,(sx-lt na 5) ,(sx-lift d `(mpbird (Lsyl word_ltCongL (Lsyl Taddeq1 (Lsyl Taddeq1 ,kG))) (La1i (mpbir (word_ltCongL ,(sx-addE K0 N na)) ,(sx-lt (+ (+ K0 N) na) 12))))) ,(sx-lift d `(iald (exp (Lmpd (sylc ,(sx-split na) (Lsyl bNatCv (Lsyl anl anr)) (Lsyl anr anr)) ,(sx-tree na (lambda (q) `(Lsyl (sxa_jArg _ ,(sx-nth ans q) (sxa_argW ,(sx-argL blk N (sx-nth ss q)))) anl)))))))))))
					(else (error "match: no arm matches" %m6)))))
		(define sx-pq '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom anlr) (Lsyl ir_eqcom anr))))
		(define (sx-termJmp blk N nx jj al na ans ss)
			(let ((%m7 blk))
				(cond
					((and (pair? %m7) (pair? (cdr %m7)) (pair? (cdr (cdr %m7))) (null? (cdr (cdr (cdr %m7)))))
						(let* ((nodes (car (cdr (cdr %m7)))))
							`(orld
								(orrd (mpi (sxa_get _) (eximd (exp (mpi (sxa_get _) (eximd (exp (iand (sylc ir_eqtr (Lsyl ,(sx-nth nodes N) anll) ,sx-pq) ,(sx-jmp blk 2 N 'anlr 'anr nx jj al na ans ss))))))))))))
					(else (error "match: no arm matches" %m7)))))
		# The block: signature list `sl` of length `K0` with element proofs `sn`, terminator `N`, op proofs, terminator proof
		(define (sx-block blk sl sn N ops term%)
			(let ((%m8 blk))
				(cond
					((and (pair? %m8) (pair? (cdr %m8)) (pair? (cdr (cdr %m8))) (null? (cdr (cdr (cdr %m8)))))
						(let* ((kG (car %m8)) (K0 (car (cdr %m8))) (nodes (car (cdr (cdr %m8)))))
							(let* ((wbN '(Lsyl bNatCv (Lsyl anl anr))))
								(let* ((chain `(iand (La1i ,(sx-nat N)) (iand (Lsyl (sxa_notOp _ _) ,(sx-nth nodes N)) (iald (exp (Lmpd (sylc ,(sx-split N) ,wbN (Lsyl anr anr)) ,(sx-tree N (lambda (q) `(exp (mpbird (Lsyl sxa_isOpCong (Lsyl sxa_nodeCong anr)) (Lsyl (Lsyl (sxa_isOp _ _ _) ,(sx-nth nodes q)) anll)))))))))))) (let* ((nu `(Lsyl bk_nUniq ,chain)) (kl `(mpbid (Lsyl ordLtCongR (Lsyl ,kG anl)) (Lsyl anr anr)))) `(sxa_blockI _ _ _ Lid ,sl ,(if (= K0 0) `(iald (exp (sylc absurd (Lsyl ordZeroLeast ,wbN) ,kl))) `(iald (exp (Lmpd (sylc ,(sx-split K0) ,wbN ,kl) ,(sx-tree K0 (lambda (q) `(exp (sylc (sxa_sigW _ ,(sx-nth sn q) sxa_wW) (Lsyl ,sx-sigG anll) anr)))))))) ,chain (mpbir (word_ltCongL ,(sx-add K0 N)) ,(sx-lt (+ K0 N) 12)) (iald (exp (Lmpd (sylc ,(sx-split N) ,wbN (mpbid (Lsyl ordLtCongR (Lsyl ,nu anl)) (Lsyl anr anr))) ,(sx-tree N (lambda (q) `(exp (mpbird (Lsyl sxa_opOkCong anr) (Lsyl ,(sx-nth ops q) anll)))))))) (sylc sxa_termI ,nu ,term%)))))))
					(else (error "match: no arm matches" %m8)))))
		# The four blocks are supported
		(theorem F sxa_ok0 ((J class)) #"bk_at sx_L J = sxv_B0 -> bk_blockOk sx_L J"
			(mm1-proof
				(let* ((nodes (sx-nodes 3)))
					(let* ((blk (list (sx-kG 'sxa_czList) 0 nodes)))
						(sx-by
							(sx-block blk 'sxa_czList '() 3
								(list (sx-opC64 nodes 0 'sxa_nC3 'sxa_mC3) (sx-opC64 nodes 1 'sxa_nCz 'sxa_mCz) (sx-opAddr nodes 2 1))
								(sx-termJmp blk 3 0 1 '(sxa_l2list _ _) 2 '((sxa_l2n0 _ _) (sxa_l2n1 _ _)) '((r 1 (sxa_resC64 _ _ _)) (r 2 (sxa_resC64 _ _ _))))))))))
		(theorem F sxa_ok1 ((J class)) #"bk_at sx_L J = sxv_B1 -> bk_blockOk sx_L J"
			(mm1-proof
				(let* ((nodes (sx-nodes 4)) (l2 '(sxa_l2list _ _)) (n0 '(sxa_l2n0 _ _)) (n1 '(sxa_l2n1 _ _)))
					(let* ((blk (list (sx-kG l2) 2 nodes)))
						(sx-by
							(sx-block blk l2 (list n0 n1) 4
								(list (sx-opC64 nodes 0 'sxa_nCz 'sxa_mCz) (sx-opBin blk 1 '(Lsyl orl orl) `(p 1 ,n0) '(r 0 (sxa_resC64 _ _ _))) (sx-opAddr nodes 2 3) (sx-opAddr nodes 3 2))
								`(orrd (mpi (sxa_get _) (eximd (exp (mpi (sxa_get _) (eximd (exp (mpi (sxa_get _) (eximd (exp (iand (sylc ir_eqtr (Lsyl ,(sx-nth nodes 4) ,(sx-ls 3)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom ,(sx-pr 2)) (sylc ir_pairEq (Lsyl ir_eqcom ,(sx-pr 1)) (Lsyl ir_eqcom ,(sx-pr 0)))))) (iand ,(sx-arg blk 3 4 '(r 2 (sxa_resEq _ _)) `(sylc ir_eqtr ,(sx-pr 2) (La1i sxa_i2))) (mpi (sxa_get _) (eximd (exp (mpi (sxa_get _) (eximd (exp (mpi (sxa_get _) (eximd (exp (mpi (sxa_get _) (eximd (exp (iand (iand (sylc ir_eqtr ,(sx-pr 5) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom ,(sx-pr 3)) (Lsyl ir_eqcom ,(sx-pr 2))))) (sylc ir_eqtr ,(sx-pr 4) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom ,(sx-pr 1)) (Lsyl ir_eqcom ,(sx-pr 0)))))) (iand ,(sx-jmp blk 7 4 (sx-pr 3) (sx-pr 2) 1 3 '(sxa_l1list _) 1 '((sxa_l1n0 _)) (list `(p 5 ,n1))) ,(sx-jmp blk 7 4 (sx-pr 1) (sx-pr 0) 0 2 l2 2 (list n0 n1) (list `(p 5 ,n1) `(p 4 ,n0)))))))))))))))))))))))))))))))))))
		(theorem F sxa_ok2 ((J class)) #"bk_at sx_L J = sxv_B2 -> bk_blockOk sx_L J"
			(mm1-proof
				(let* ((nodes (sx-nodes 4)) (l2 '(sxa_l2list _ _)) (n0 '(sxa_l2n0 _ _)) (n1 '(sxa_l2n1 _ _)))
					(let* ((blk (list (sx-kG l2) 2 nodes)))
						(sx-by
							(sx-block blk l2 (list n0 n1) 4
								(list (sx-opBin blk 0 '(Lsyl orl orr) `(p 1 ,n1) `(p 0 ,n0)) (sx-opC64 nodes 1 'sxa_nC1 'sxa_mC1) (sx-opBin blk 2 'orr `(p 2 ,n0) '(r 0 (sxa_resC64 _ _ _))) (sx-opAddr nodes 3 1))
								(sx-termJmp blk 4 0 1 l2 2 (list n0 n1) '((r 3 (sxa_resAdd _ _)) (r 1 (sxa_resSub _ _))))))))))
		(theorem F sxa_ok3 ((J class)) #"bk_at sx_L J = sxv_B3 -> bk_blockOk sx_L J"
			(mm1-proof
				(let* ((nodes (sx-nodes 2)) (l1 '(sxa_l1list _)) (n0 '(sxa_l1n0 _)))
					(let* ((blk (list (sx-kG l1) 1 nodes)))
						(sx-by
							(sx-block blk l1 (list n0) 2
								(list (sx-opC64 nodes 0 'sxa_nC6 'sxa_mC6) (sx-opBin blk 1 '(Lsyl orl orl) `(p 1 ,n0) '(r 0 (sxa_resC64 _ _ _))))
								`(orld (orld (mpi (sxa_get _) (eximd (exp (iand (sylc ir_eqtr (Lsyl ,(sx-nth nodes 2) anl) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr))) ,(sx-arg blk 1 2 '(r 0 (sxa_resEq _ _)) '(sylc ir_eqtr anr (La1i sxa_i0)))))))))))))))
		# Code values are the block indices
		(theorem F sxa_bvNum ((j set)) #"word_below (bk_nb sx_L) j -> bk_bv sx_L j = bk_num j"
			(mm1-proof
				(sx-by
					`(Lmpd (sylc sxv_lt4 (Lsyl bNatCv anl) (mpbid (La1i (ordLtCongR sxv_nb)) anr))
						,(sx-tree 4
							(lambda (q)
								`(exp (sylc ir_eqtr (Lsyl sxa_bvCong anr) (sylc ir_eqtr (La1i (Teqtr (sxa_atBv _ _ _ ,(sx-atK q)) ,(sx-nth '(sxa_i0 sxa_i1 sxa_i2 sxa_i3) q))) (Lsyl sxa_numCong (Lsyl ir_eqcom anr)))))))))))
		# `sum` is in the source fragment
		(theorem F pub sx_src () #"bk_src sx_L"
			(mm1-proof
				(sx-by
					`(iani
						(iani (mpbir (sxa_listCong mEqId sxv_nb) sxv_list)
							(mpbir (ordLtCongR sxv_nb) ,(sx-lt 0 4)))
						(iani
							(ax_gen
								(Lmpd (sylc sxv_lt4 (Lsyl bNatCv anl) (mpbid (La1i (ordLtCongR sxv_nb)) anr)) ,(sx-tree 4 (lambda (q) `(exp (Lsyl ,(sx-nth '(sxa_ok0 sxa_ok1 sxa_ok2 sxa_ok3) q) (sylc ir_eqtr (Lsyl sxa_atCong anr) (La1i ,(sx-atK q)))))))))
							(iani
								(iani (ax_gen (ax_gen (exp (exp ,(sx-syl3 'bk_numInj '(Lsyl bNatCv (Lsyl anl anll)) '(Lsyl bNatCv (Lsyl anl anlr)) '(sylc ir_eqtr (Lsyl ir_eqcom (Lsyl sxa_bvNum anll)) (sylc ir_eqtr anr (Lsyl sxa_bvNum anlr)))))))) (sxa_atSig _ _ _ sxa_at0))
								sx_valid))))))))
