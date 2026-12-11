# Transpiled once from R2.3.2-hello/stage/R2.4.1/sysmem/request.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R2.4.1 sysmem request)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.2.1 bytes seq) F) R1.2.1/bytes/seq:)
		(prefix (only (R2.3.2-hello stage R1.1.1 model) F) R2.3.2-hello/stage/R1.1.1/model:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R2.4.1/sysmem/request"))
		(import-unit F R1.2.1/bytes/seq:F)
		(import-unit F R2.3.2-hello/stage/R1.1.1/model:F)
		(def F sys_at ((g h v set) (dummy u set)) wff #"yByte g h v /\ A. u (yByte g h u -> u =s v)")
		(def F sys_mem ((s h m set) (dummy g t set)) wff #"E. g E. t (zOp g t s /\ sys_at g h m)")
		(def F sys_read ((m a i b set) (dummy q set)) wff
			#"E. q (pAdd a i = q /\ word_below word_mod64 q /\ sys_at m q b)")
		(def F sys_request ((s h a n set) (B class) (dummy b i m set)) wff
			#"word_below word_mod64 a /\ word_below word_mod64 n /\ bytes_seq B n /\ E. m (sys_mem s h m /\ A. i A. b (bytes_at B i b -> sys_read m a i b))")
		(theorem F pub sys_requestSeq ((s h a n set) (B class)) #"sys_request s h a n B -> bytes_seq B n"
			(fresh 'anlr))
		(theorem F pub sys_requestAt ((s h a n set) (B class) (bound i b m set))
			#"sys_request s h a n B -> bytes_at B i b -> E. m (sys_mem s h m /\ sys_read m a i b)"
			(fresh
				'(Lsyl
					(Lcom12 @ !! eximd m @ exp @ iand anrl (Lmpd anl @ Lsyl (!! eal b) @ Lsyl (!! eal i) anrr))
					anr)))
		(theorem F pub sys_requestIndex ((s h a n set) (B class) (bound i b m set))
			#"sys_request s h a n B -> word_below n i -> E. b (bytes_at B i b /\ E. m (sys_mem s h m /\ sys_read m a i b))"
			(fresh
				'(exp @ Lmpd (Lmpd anr @ Lsyl (!! eal i) @ Lsyl anllr @ Lsyl sys_requestSeq anl) @ !! eximd b
					@ exp @ iand anr (Lmpd anr @ Lsyl (!! sys_requestAt i b m) anll))))
		(theorem F pub sys_readWrong ((m q b set) (bound c set)) #"sys_at m q b -> ~ c =s b -> ~ yByte m q c"
			(fresh '(exp @ mtd anr @ Lsyl (!! eal c) anlr)))
		(theorem F sys_memZeroWord ((z set)) #"z = mz -> word_below word_mod64 z"
			(fresh
				'(iand
					(!! eex e (exp @ mpbird (Lsyl bFin @ Lsyl (bi1i mSetEq) @ sylc Teqtr4 anr anlr) anll)
						pZeroNat) (mpbird word_ltCongL (La1i word_m64Positive)))))
		(theorem F sys_emptyNo ((i b set)) #"~ bytes_at bytes_empty i b"
			(fresh '(!! nexi p @ mt anr mNoBits)))
		(theorem F sys_noIndex ((n i set)) #"n = mz -> ~ word_below n i"
			'(Lsyl inot @ exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anrl))
				(mpbid (Lsyl ordLtCongR anl) anrr)))
		(theorem F sys_emptySeq ((n set)) #"n = mz -> bytes_seq bytes_empty n"
			(fresh
				'(iand
					(iand
						(iand (iand (mpbird bNatCong (La1i pZeroNat)) (La1i @ !! ax_gen t @ absurd mNoBits))
							(!! iald i @ Lsyl absurd sys_noIndex))
						(La1i @ !! ax_gen i @ !! ax_gen b @ absurd sys_emptyNo))
					(La1i @ !! ax_gen i @ !! ax_gen b @ !! ax_gen c @ absurd sys_emptyNo))))
		(theorem F sys_atCongV ((g h v w set)) #"v =s w -> (sys_at g h v <-> sys_at g h w)"
			(fresh '(aneqd byteCongB @ !! aleqd u @ imeq2d eqeq2)))
		(theorem F sys_memCong ((s h m k set)) #"m =s k -> (sys_mem s h m <-> sys_mem s h k)"
			(fresh '(!! exeqd g @ !! exeqd t @ aneq2d sys_atCongV)))
		(theorem F pub sys_requestEmpty ((s h m a n set))
			#"sys_mem s h m -> word_below word_mod64 a -> n = mz -> sys_request s h a n bytes_empty"
			(fresh
				'(exp @ exp @ iand (iand (iand anlr (Lsyl sys_memZeroWord anr)) (Lsyl sys_emptySeq anr))
					(!! put k @ exp @ iand (mpbird (Lsyl sys_memCong anl) (Lsyl anll anr))
						(La1i @ !! ax_gen i @ !! ax_gen b @ absurd sys_emptyNo)))))
		(theorem F sys_edge ((m i b set)) #"bytes_at m i b <-> yByte m i b"
			(fresh '(!! exeqi p @ aneq2i mMember)))
		(theorem F sys_graphBound ((m n set) (bound i b set))
			#"bytes_seq m n -> bytes_at m i b -> word_below n i"
			(fresh '(exp @ Lsyl anl @ Lmpd anr @ Lsyl (!! eal b) @ Lsyl (!! eal i) anllr)))
		(theorem F sys_graphAt ((m n set) (bound i b set)) #"bytes_seq m n -> bytes_at m i b -> sys_at m i b"
			(fresh
				'(exp @ iand (Lsyl (bi1i sys_edge) anr) @ !! iald c @ exp @ Lmpd anlr @ Lmpd
					(Lsyl (bi2i sys_edge) anr) @ Lsyl (!! eal b) @ Lsyl (!! eal c) @ Lsyl (!! eal i)
					(Lsyl anr anll))))
		(theorem F sys_atCongQ ((m i j b set)) #"i =s j -> (sys_at m i b <-> sys_at m j b)"
			(fresh '(aneqd byteCongQ @ !! aleqd u @ imeq1d byteCongQ)))
		(theorem F sys_atCongM ((m k i b set)) #"m =s k -> (sys_at m i b <-> sys_at k i b)"
			(fresh '(aneqd byteCongH @ !! aleqd u @ imeq1d byteCongH)))
		(theorem F sys_originRead
			((G wff) (z m i b n set) (hz #"G -> z = mz") (hi #"G -> word_below n i")
				(hn #"G -> word_below word_mod64 n") (hb #"G -> sys_at m i b"))
			#"G -> sys_read m z i b"
			(fresh
				'(!! put q @ exp @ iand
					(iand
						(mEqTrd (Lsyl Taddeq1 (anwr hz))
							(mEqTrd (Dadd01 (word_belowNat (anwr hi))) (opsSym (Lsyl (bi2i mSetEq) anl))))
						(iand (mpbird (Lsyl bFin anl) (Lsyl anl (anwr hi)))
							(mpbird (Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl))
								(Lmpd (Lsyl anr (anwr hn)) @ sylc ordTrans (word_belowNat (anwr hi)) (Lsyl anr (anwr hi))))))
					(mpbird (Lsyl sys_atCongQ anl) (anwr hb)))))
		(theorem F pub sys_requestOrigin ((s h m z n set))
			#"sys_mem s h m -> z = mz -> word_below word_mod64 n -> bytes_seq m n -> sys_request s h z n m"
			(fresh
				'(exp @ exp @ exp @ iand (iand (iand (Lsyl sys_memZeroWord anllr) anlr) anr)
					(!! put k @ exp @ iand (mpbird (Lsyl sys_memCong anl) (Lsyl an3l anr)) @ !! iald i @ !!
						iald b @ exp @ sys_originRead (Lsyl anllr anlr)
						(sylc (!! sys_graphBound i b) (Lsyl anr anlr) anr) (Lsyl anlr anlr)
						(mpbird (Lsyl sys_atCongM anll) (sylc (!! sys_graphAt i b) (Lsyl anr anlr) anr))))))))
