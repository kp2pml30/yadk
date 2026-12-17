(define-library (R3.1.3 top heap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top dataOk) F) R3.1.3/top/dataOk:)
		(prefix (only (R3.1.3 top auto) F) R3.1.3/top/auto:)
		(prefix (only (R3.1.3 fe memWorld) F) R3.1.3/fe/memWorld:)
		(prefix (only (R3.1.3 fg hz) F) R3.1.3/fg/hz:)
		(prefix (only (R3.1.3 bk table) F) R3.1.3/bk/table:)
		(prefix (only (R3.1.3 stage R3.1.2 fg layB) F) R3.1.3/stage/R3.1.2/fg/layB:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/heap"))
		(import-unit F R3.1.3/top/dataOk:F)
		(import-unit F R3.1.3/top/auto:F)
		(import-unit F R3.1.3/fe/memWorld:F)
		(import-unit F R3.1.3/fg/hz:F)
		(import-unit F R3.1.3/bk/table:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/layB:F)
		# The initial memory of a valid module is octets
		(theorem F r34m_repOct ((N class)) #"pNat N -> seq_of (seq_rep mz N) N seq_octets"
			'(!! opsUse z (La1i emptySet) @ mpbid (Lsyl seq_ofCong (Lsyl ws_repEqX (Lsyl mZeroBridge anr)))
				(sylc seq_repSeq anl @ Lsyl (bi2i seq_octetsAt) (cv_bLit (La1i pZeroNat) (La1i fem_zLt8) (Lsyl mZeroBridge anr)))))
		(theorem F r34m_le ((A B class)) #"pNat A -> pNat B -> ws_le A B -> word_le A B"
			'(exp @ exp @ sylc bkS_leW anll (Lsyl orcom (bkS_Tsyl3 bkS_LltSucc anll anlr anr))))
		(theorem F r34m_img ((M class))
			#"ws_valid M -> ws_fits M -> bytes_seq (ws_image (ws_data M) (ws_memSize M)) (ws_memSize M)"
			(let*
				((ds '(Lsyl (bi1i seq_bytes) anr)) (nn `(Lsyl seq_nat ,ds))
					(wd `(sylc (!! seq_widen x) ,ds (iald (La1i (La1i seq_univAt))))) (ln `(Lsyl ws_lenOf ,wd))
					(le `(mpbid (sylc ws_leCong ,ln (La1i mEqId)) anlr)) (nz `(sylc fgl_leNatR ,nn ,le))
					(nd '(Lsyl indNatCv (Lsyl anl anr)))
					(mi `(opsSym (mEqTrd (anwl (Lsyl ws_minusEqN ,ln)) (bkS_Tsyl3 ws_minusOf (anwl ,nn) ,nd (Lsyl anr anr))))))
				(with-dummies (aux1 aux2) `(exp @ Lmpd (Lsyl anr (Lsyl anl (Lsyl anl anl))) @ !! sem_eexd n @ exp @ !! opsUse d
					(bkS_Tsyl3 r34m_le ,nn ,nz ,le) @ Lsyl (bi2i seq_bytes) @ mpbid (Lsyl seq_lenCong (Lsyl anr anr)) @ mpbid
					(Lsyl seq_lenCong (Lsyl Taddeq1 (anwl ,ln))) @ sylc ws_appSeq (mpbird (Lsyl seq_lenCong (anwl ,ln)) (anwl ,ds)) @ mpbid (Lsyl seq_ofCong (Lsyl ws_repEq ,mi))
					(Lsyl r34m_repOct ,nd)))))
		(theorem F r34m_litW ((A K class) (b set)) #"b = A -> word_below K b -> pNat A /\ paLT A K"
			'(exp @ iand (mpbid (Lsyl bNatCong anl) (Lsyl indNatCv (Lsyl anl anr))) (mpbid (Lsyl word_ltCongL anl) (Lsyl anr anr))))
		(theorem F r34m_oct ((M class)) #"ws_valid M -> fem_oct M"
			(let*
				((im '(sylc r34m_img anll anr)) (bl '(mpbid (Lsyl ordLtCongR (Lsyl fg_hzMem anll)) (Lsyl anr anlr)))
					(zv '(Lsyl ws_ifF anr)))
				`(!! iald i @ exp @ casesda
					(!! opsUse b (sylc bytes_total ,im (iand (Lsyl anl anlr) ,bl)) @ sylc r34m_litW
						(opsSym @ mEqTrd (Lsyl ws_ifT anlr) @ bkS_Tsyl3 ws_atVal (Lsyl (bi1i seq_bytes) (anwl ,im)) anr (La1i mEqId))
						(Lsyl anr (sylc bytes_bound (anwl ,im) anr)))
					(iand (mpbird (Lsyl bNatCong ,zv) (La1i pZeroNat)) (mpbird (Lsyl word_ltCongL ,zv) (La1i fem_zLt8))))))
		(theorem F r34m_at ((M class) (i b set)) #"bytes_at (r34_mem M) i b <-> word_below (fe_hz M) i /\ b = fe_hval M i"
			'(!! relationAt x y @ exp @ aneqd (Lsyl xBelowIdx anl) (Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl fem_hvalEq (Lsyl (bi2i mSetEq) anl)))))
		# Data of 1 heap
		(theorem F r34m_parts
			((G wff) (T H Z B class) (t #"G -> ir_isSet T") (h #"G -> ir_isSet H") (z #"G -> ir_isSet Z") (b #"G -> ir_isSet B"))
			#"G -> p4_old (ir_pair T (ir_pair (ir_pair H (ir_pair Z B)) cz)) = T /\ p4_heaps (ir_pair T (ir_pair (ir_pair H (ir_pair Z B)) cz)) = ir_pair (ir_pair H (ir_pair Z B)) cz"
			(let* ((zb '(sylc ir_pairIsSet z b)) (r `(sylc ir_pairIsSet h ,zb)) (hs `(sylc ir_pairIsSet ,r (La1i ir_czIsSet))))
				`(iand (sylc r34t_ffst t ,hs) (sylc r34t_fsnd t ,hs))))
		(theorem F r34m_rows
			((G wff) (D H Z B class) (e #"G -> p4_heaps D = ir_pair (ir_pair H (ir_pair Z B)) cz") (h #"G -> ir_isSet H")
				(z #"G -> ir_isSet Z") (b #"G -> ir_isSet B"))
			#"G -> p4_nh D = ms mz /\ (p4_handle D mz = H /\ (p4_hlen D mz = Z /\ p4_hbytes D mz = B)) /\ bk_list (p4_heaps D) (p4_nh D)"
			(let*
				((zb '(sylc ir_pairIsSet z b)) (r `(sylc ir_pairIsSet h ,zb))
					(at `(mEqTrd (Lsyl bkLc_k_bk_at_0 e) (Lsyl r34t_atIs (sylc r34t_nthHead ,r (La1i ir_czIsSet)))))
					(li `(bkS_Tsyl3 r34t_listCons ,r (La1i ir_czIsSet) (La1i r34t_listCz))) (nh `(mEqTrd (Lsyl bkLc_k_bk_len_0 e) (Lsyl bkS_listLen ,li)))
					(sn `(mEqTrd (Lsyl bkLc_k_bk_snd_0 ,at) (sylc r34t_fsnd h ,zb))))
				`(iand (iand ,nh (iand (mEqTrd (Lsyl bkLc_k_bk_fst_0 ,at) (sylc r34t_ffst h ,zb))
						(iand (mEqTrd (Lsyl bkLc_k_bk_fst_0 ,sn) (sylc r34t_ffst z b))
							(mEqTrd (Lsyl bkLc_k_bk_snd_0 ,sn) (sylc r34t_fsnd z b)))))
					(mpbird (bitrd (Lsyl r34t_listCongL e) (Lsyl r34t_listCongN ,nh)) ,li))))
		# The octets of the heap
		(theorem F r34m_seq ((M class)) #"fem_oct M -> bytes_seq (r34_mem M) (fe_hz M)"
			(let* ((oc '(Lmpd anr (Lsyl (!! eal i) anl))))
				`(iand (iand (iand (iand (La1i (ax_mp fe_hzW anl)) (La1i (!! ax_gen t bytes_cleanRel)))
								(!! iald i @ exp @ Lmpd (Lsyl ws_natSet (Lsyl anl ,oc)) @ !! eximd b @ exp @ Lsyl (bi2i r34m_at) (iand anlr anr)))
							(!! iald i @ !! iald b @ exp @ Lmpd (Lsyl (bi1i r34m_at) anr) @ exp @ iand (Lsyl anl anr)
								(cv_bLit (Lsyl anl (Lmpd (Lsyl anl anr) (Lsyl (!! eal i) anll))) (Lsyl anr (Lmpd (Lsyl anl anr) (Lsyl (!! eal i) anll))) (Lsyl anr anr))))
						(La1i (!! ax_gen i @ !! ax_gen b @ !! ax_gen c @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anr (Lsyl (bi1i r34m_at) anl))
								(opsSym (Lsyl anr (Lsyl (bi1i r34m_at) anr))))))))
		(theorem F r34m_read ((M class) (bound i set)) #"fem_oct M -> word_below (fe_hz M) i -> x_at (r34_mem M) i = fe_hval M i"
			'(exp @ sylc (!! xi_xatSet c e) (Lsyl ws_natSet (Lsyl anl (Lmpd anr (Lsyl (!! eal i) anl)))) @ !! iald c @ bitrd (La1i r34m_at) (ibid (La1i anr) (exp @ iand anlr anr))))
		(theorem F r34m_set ((M class) (bound s set)) #"ws_valid M -> E. s s = r34_mem M"
			'(Lsyl seq_materialize @ Lsyl (bi1i seq_bytes) @ Lsyl r34m_seq r34m_oct))
		# The data of an invocation, its heap and its tables
		(theorem F r34m_tabsS ((M Args B K class)) #"pNat K -> pNat (ws_len Args) -> ir_isSet (r34_tabs M Args B K)"
			'(exp @ sylc ir_pairIsSet (Lsyl r34h_natSet anl) @ sylc ir_pairIsSet (sylc ir_pairIsSet (Lsyl r34h_natSet anr) (La1i r34d_dp0S))
				(La1i r34d_rowsS)))
		(def F local r34m_G ((M Args K class)) wff #"(ws_valid M /\ pNat K) /\ pNat (ws_len Args)")
		(theorem F r34m_D ((M Args B K class))
			#"r34m_G M Args K -> p4_old (r34_data M Args B K) = r34_tabs M Args B K /\ (p4_nh (r34_data M Args B K) = ms mz /\ (p4_handle (r34_data M Args B K) mz = fe_hM /\ (p4_hlen (r34_data M Args B K) mz = fe_hz M /\ p4_hbytes (r34_data M Args B K) mz = r34_mem M)) /\ bk_list (p4_heaps (r34_data M Args B K)) (p4_nh (r34_data M Args B K)))"
			(let*
				((z '(La1i (ax_mp (ax_mp fe_hzW anl) r34h_natSet))) (b '(Lsyl (!! r34m_set s) anll))
					(p `(r34m_parts (sylc r34m_tabsS anlr anr) (La1i ir_czIsSet) ,z ,b)))
				`(iand (Lsyl anl ,p) (r34m_rows (Lsyl anr ,p) (La1i ir_czIsSet) ,z ,b))))
		(theorem F r34m_zero ((N class) (r set)) #"N = ms mz -> word_below N r -> r = mz"
			'(exp @ Lmpd (bkS_Tsyl3 bkS_LltSucc (Lsyl indNatCv (Lsyl anl anr)) (La1i pZeroNat) (mpbid (Lsyl ordLtCongR anl) (Lsyl anr anr)))
				(eord (La1i Lid) (Lsyl absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr)))))))
		(theorem F r34m_at0 ((M Args B K class) (r set))
			#"r34m_G M Args K -> word_below (p4_nh (r34_data M Args B K)) r -> p4_handle (r34_data M Args B K) r = fe_hM /\ (p4_hlen (r34_data M Args B K) r = fe_hz M /\ p4_hbytes (r34_data M Args B K) r = r34_mem M)"
			(let* ((r0 '(sylc r34m_zero (Lsyl anll (Lsyl anr (Lsyl r34m_D anl))) anr)) (d '(Lsyl anlr (Lsyl anr (Lsyl r34m_D anl)))))
				`(exp @ iand (mEqTrd (Lsyl p4cL_handleCong ,r0) (Lsyl anl ,d))
					(iand (mEqTrd (Lsyl p4_hlenCong ,r0) (Lsyl anl (Lsyl anr ,d))) (mEqTrd (Lsyl p4_hbytesCong ,r0) (Lsyl anr (Lsyl anr ,d)))))))
		(theorem F pub r34_heapsOk ((M Args B K class)) #"ws_valid M -> pNat K -> pNat (ws_len Args) -> p4c_heapsOk (r34_data M Args B K)"
			(let*
				((a '(sylc r34m_at0 anl anr)) (sq '(Lsyl r34m_seq (Lsyl r34m_oct (Lsyl anll anl)))))
				`(exp @ exp @ iand
					(iand (iand (Lsyl anr (Lsyl anr (Lsyl r34m_D Lid))) (!! iald i @ exp @ mpbird (bitrd (Lsyl wasm_bseqCong (Lsyl anr (Lsyl anr ,a))) (Lsyl xSqCong (Lsyl anl (Lsyl anr ,a)))) ,sq))
						(!! iald r @ !! iald s @ exp @ exp @ a1d @ mEqTrd (sylc r34m_zero (Lsyl anll (Lsyl anr (Lsyl r34m_D anll))) anlr)
							(opsSym (sylc r34m_zero (Lsyl anll (Lsyl anr (Lsyl r34m_D anll))) anr))))
					(!! iald r @ exp @ Lsyl anl ,a))))
		# A world with the tables and the module's initial heap is a start of the backend
		(theorem F r34m_initC ((L D E class) (c w set)) #"D = E -> (bk_init L D c w <-> bk_init L E c w)"
			(proof (by cong)))
		(theorem F r34m_dataC ((L D E class)) #"D = E -> (bk_dataOk L D <-> bk_dataOk L E)"
			(proof (by cong)))
		(theorem F r34m_heapZ ((w set) (Y Z class)) #"Y = Z -> (fe_heap Y w <-> fe_heap Z w)"
			(proof (by cong)))
		(theorem F pub r34_initHeap ((M Args B K L class) (c w set))
			#"ws_valid M -> pNat K -> pNat (ws_len Args) -> bk_init L (r34_tabs M Args B K) c w -> fe_hinit M w -> p4c_init L (r34_data M Args B K) c w"
			(let* ((a '(sylc r34m_at0 (Lsyl anll anl) anr)) (hi '(Lsyl anr anl)))
				(with-dummies (aux1) `(exp @ exp @ exp @ exp @ iand (mpbird (Lsyl r34m_initC (Lsyl anl (Lsyl r34m_D anll))) anlr)
					(!! iald r @ exp @ iand (mpbird (Lsyl r34m_heapZ (Lsyl anl (Lsyl anr ,a))) (Lsyl anl ,hi))
						(!! iald i @ exp @ Lmpd (iand (Lsyl anl anr) (mpbid (Lsyl ordLtCongR (Lsyl anl (Lsyl anr (anwl ,a)))) (Lsyl anr anr))) @ exp @ mpbird
							(Lsyl fem_hbCongB (mEqTrd (Lsyl bkSc_atCongM (Lsyl anr (Lsyl anr (anwll ,a)))) (sylc r34m_read (Lsyl r34m_oct (Lsyl anll (Lsyl anll (Lsyl anl anll)))) anr)))
							(Lmpd anr (Lsyl (!! eal i) (Lsyl anr (anwll ,hi))))))))))
		# The data of an invocation is supported
		(theorem F pub r34_dataOkC ((M D Args B K class))
			#"ws_valid M -> fg_deep M D -> fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> pNat K -> paLT K u20 -> ws_w64 B -> p4c_dataOk (r34_blocks M) (r34_data M Args B K)"
			(let ((n '(Lsyl r34_spNat (Lsyl anr an4l))))
				`(exp @ exp @ exp @ exp @ exp @ exp @ iand
					(mpbird (Lsyl r34m_dataC (Lsyl anl (Lsyl r34m_D (iand (iand an6l anllr) ,n))))
						(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lmpd (Lsyl anr an3l) @ Lmpd (Lsyl anr an4l) @ Lmpd (Lsyl anr an5l) @ Lsyl r34_dataOk an6l))
					(bkS_Tsyl3 r34_heapsOk an6l anllr ,n))))))
