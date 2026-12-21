(define-library (R3.1.3 top heap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top dataOk) F) R3.1.3/top/dataOk:)
		(prefix (only (backend amd64 step unfold) F) backend/amd64/step/unfold:)
		(prefix (only (frontend wasm instr memWorld) F) frontend/wasm/instr/memWorld:)
		(prefix (only (frontend wasm module hz) F) frontend/wasm/module/hz:)
		(prefix (only (backend amd64 step table) F) backend/amd64/step/table:)
		(prefix (only (frontend wasm module layB) F) frontend/wasm/module/layB:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat bkM-suc))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/heap"))
		(import-unit F R3.1.3/top/dataOk:F)
		(import-unit F backend/amd64/step/unfold:F)
		(import-unit F frontend/wasm/instr/memWorld:F)
		(import-unit F frontend/wasm/module/hz:F)
		(import-unit F backend/amd64/step/table:F)
		(import-unit F frontend/wasm/module/layB:F)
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
		(theorem F r34m_ltC ((A B C D class)) #"A = B -> C = D -> (paLT A C <-> paLT B D)"
			'(exp @ bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR anr)))
		(theorem F r34m_ltSC ((A B C D class)) #"A = B -> C = D -> (paLT A (ms C) <-> paLT B (ms D))"
			'(exp @ bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR (Lsyl Tsuceq anr))))
		(theorem F r34m_bsC ((A B N K class)) #"A = B -> N = K -> (bytes_seq A N <-> bytes_seq B K)"
			'(exp @ bitrd (Lsyl wasm_bseqCong anl) (Lsyl xSqCong anr)))
		(theorem F r34m_xsC ((A B class)) #"A = B -> (x_seq A <-> x_seq B)" (proof (by cong)))
		(theorem F r34m_lenC ((A B class)) #"A = B -> x_len A = x_len B" (proof (by cong)))
		(theorem F r34m_hmaxC ((D A B class)) #"A = B -> p4_hmax D A = p4_hmax D B" (proof (by cong)))
		# Past the end of a sequence it has no octet
		(theorem F r34m_past ((S N class) (bound i set)) #"bytes_seq S N -> ~ paLT i N -> x_at S i = mz"
			'(exp @ !! iald k @ binthd
				(mtbird (La1i (!! x_atEdge c)) (mtd anr (!! sem_eexd c @ exp @ Lsyl anr @ Lsyl anl @ sylc bytes_bound anll (Lsyl anl anr))))
				(La1i bkS_TnoMz)))
		# The octets kept in the image: a sequence no longer than the memory
		(theorem F r34m_ex ((M class) (bound n set)) #"ws_valid M -> E. n (bytes_seq (r34_mem M) n /\ ~ paLT (fe_hz M) n)"
			(let*
				((hz '(La1i (ax_mp fe_hzW anl)))
					(fit `(iand (mpbird (Lsyl wasm_bseqCong (Lsyl ws_ifT anlr)) anr)
						(bkS_Tsyl3 fem_notLt ,hz (Lsyl bytes_nat anr)
							(mpbid (sylc r34m_ltSC (Lsyl ws_lenOf (Lsyl (bi1i seq_bytes) anr)) (opsSym (Lsyl fg_hzMem anll))) anlr))))
					(none `(Lmpd (La1i emptySet) @ !! eximd n @ exp @ iand
						(mpbird (sylc r34m_bsC (Lsyl ws_ifF anlr) (Lsyl mZeroBridge anr)) (La1i bytes_emptySeq))
						(mtbird (Lsyl ordLtCongR (Lsyl mZeroBridge anr)) (La1i (ax_mp (ax_mp fe_hzW anl) ordZeroLeast))))))
				(with-dummies (aux1 aux2) `(casesda (Lmpd (Lsyl anr (Lsyl anl (Lsyl anl anl))) (!! eximd n (exp ,fit))) ,none))))
		(theorem F r34m_seq ((M class)) #"ws_valid M -> x_seq (r34_mem M)"
			'(Lsyl (!! eex n @ Lsyl x_seqView anl) r34m_ex))
		(theorem F r34m_dle ((M class)) #"ws_valid M -> ~ paLT (fe_hz M) (x_len (r34_mem M))"
			'(Lsyl (!! eex n @ mtbird (Lsyl ordLtCongR (Lsyl x_seqLength anl)) anr) r34m_ex))
		(theorem F r34m_set ((M class) (bound s set)) #"ws_valid M -> E. s s = r34_mem M"
			'(Lsyl seq_materialize @ Lsyl (bi1i seq_bytes) r34m_seq))
		# Octet `i` of the memory: in the data, or past it a zero of the image's padding, as past the kept octets
		(theorem F r34m_read ((M class) (bound i set)) #"ws_valid M -> word_below (fe_hz M) i -> x_at (r34_mem M) i = fe_hval M i"
			(let*
				((im '(sylc r34m_img anll anr))
					(wb '(iand (Lsyl anl anlr) (mpbid (Lsyl ordLtCongR (Lsyl fg_hzMem anll)) (Lsyl anr anlr))))
					(mem '(Lsyl bkSc_atCongM (Lsyl ws_ifT anr)))
					(hv '(Lsyl ws_ifT anr))
					(ds '(Lsyl anr anll))
					(rep '(Lsyl (bi1i seq_repAt) (Lsyl anl anr)))
					(ln `(Lsyl ws_lenOf (Lsyl (bi1i seq_bytes) ,ds)))
					(nn `(Lsyl bytes_nat ,ds))
					(sum `(mEqTrd (Lsyl Taddeq1 (opsSym ,ln)) (Lsyl anr anr)))
					(past `(mtbird (Lsyl word_ltCongL (opsSym ,sum))
						(bkS_Tsyl3 bkS_fgeFs ,nn (Lsyl indNatCv (Lsyl anl (Lsyl anl ,rep))) (Lsyl ordIrrefl ,nn))))
					(brA '(exp @ sylc x_atRead (Lsyl anr anll) anr))
					(brB `(!! sem_eexd j @ exp @ mEqTrd (sylc r34m_past ,ds ,past) (opsSym (Lsyl anr ,rep))))
					(xb `(Lmpd (Lsyl (bi1i bytes_catAt) anr) (eord ,brA ,brB)))
					(at `(bkS_Tsyl3 ws_atVal (Lsyl (bi1i seq_bytes) (anwll ,im)) anr (La1i mEqId)))
					(fits `(!! opsUse n (Lsyl anr (Lsyl anl (Lsyl anl anll))) @ !! opsUse b (sylc bytes_total (anwl ,im) (anwl ,wb)) @
						mEqTrd (mEqTrd (anwll ,mem) ,xb) (opsSym (mEqTrd (anwll ,hv) ,at))))
					(none '(mEqTrd (Lsyl bkSc_atCongM (Lsyl ws_ifF anr))
						(mEqTrd (sylc r34m_past (La1i bytes_emptySeq) (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anlr))))
							(opsSym (Lsyl ws_ifF anr))))))
				(with-dummies (aux1 aux2) `(exp @ casesda ,fits ,none))))
		# Data of 1 heap
		(theorem F r34m_parts
			((G wff) (T H Z X B class) (t #"G -> ir_isSet T") (h #"G -> ir_isSet H") (z #"G -> ir_isSet Z") (x #"G -> ir_isSet X")
				(b #"G -> ir_isSet B"))
			#"G -> p4_old (ir_pair T (ir_pair (ir_pair H (ir_pair Z (ir_pair X B))) cz)) = T /\ p4_heaps (ir_pair T (ir_pair (ir_pair H (ir_pair Z (ir_pair X B))) cz)) = ir_pair (ir_pair H (ir_pair Z (ir_pair X B))) cz"
			(let* ((zb '(sylc ir_pairIsSet z (sylc ir_pairIsSet x b))) (r `(sylc ir_pairIsSet h ,zb))
					(hs `(sylc ir_pairIsSet ,r (La1i ir_czIsSet))))
				`(iand (sylc r34t_ffst t ,hs) (sylc r34t_fsnd t ,hs))))
		(theorem F r34m_rows
			((G wff) (D H Z X B class) (e #"G -> p4_heaps D = ir_pair (ir_pair H (ir_pair Z (ir_pair X B))) cz") (h #"G -> ir_isSet H")
				(z #"G -> ir_isSet Z") (x #"G -> ir_isSet X") (b #"G -> ir_isSet B"))
			#"G -> p4_nh D = ms mz /\ (p4_handle D mz = H /\ (p4_hlen D mz = Z /\ (p4_hmax D mz = X /\ p4_hbytes D mz = B))) /\ bk_list (p4_heaps D) (p4_nh D)"
			(let*
				((xb '(sylc ir_pairIsSet x b)) (zb `(sylc ir_pairIsSet z ,xb)) (r `(sylc ir_pairIsSet h ,zb))
					(at `(mEqTrd (Lsyl bkLc_k_bk_at_0 e) (Lsyl r34t_atIs (sylc r34t_nthHead ,r (La1i ir_czIsSet)))))
					(li `(bkS_Tsyl3 r34t_listCons ,r (La1i ir_czIsSet) (La1i r34t_listCz))) (nh `(mEqTrd (Lsyl bkLc_k_bk_len_0 e) (Lsyl bkS_listLen ,li)))
					(sn `(mEqTrd (Lsyl bkLc_k_bk_snd_0 ,at) (sylc r34t_fsnd h ,zb)))
					(sn2 `(mEqTrd (Lsyl bkLc_k_bk_snd_0 ,sn) (sylc r34t_fsnd z ,xb))))
				`(iand (iand ,nh (iand (mEqTrd (Lsyl bkLc_k_bk_fst_0 ,at) (sylc r34t_ffst h ,zb))
						(iand (mEqTrd (Lsyl bkLc_k_bk_fst_0 ,sn) (sylc r34t_ffst z ,xb))
							(iand (mEqTrd (Lsyl bkLc_k_bk_fst_0 ,sn2) (sylc r34t_ffst x b))
								(mEqTrd (Lsyl bkLc_k_bk_snd_0 ,sn2) (sylc r34t_fsnd x b))))))
					(mpbird (bitrd (Lsyl r34t_listCongL e) (Lsyl r34t_listCongN ,nh)) ,li))))
		# The data of an invocation, its heap and its tables
		(theorem F r34m_tabsS ((M Args B K class)) #"pNat K -> pNat (ws_len Args) -> ir_isSet (r34_tabs M Args B K)"
			'(exp @ sylc ir_pairIsSet (Lsyl r34h_natSet anl) @ sylc ir_pairIsSet (sylc ir_pairIsSet (Lsyl r34h_natSet anr) (La1i r34d_dp0S))
				(La1i r34d_rowsS)))
		(def F local r34m_G ((M Args K class)) wff #"(ws_valid M /\ pNat K) /\ pNat (ws_len Args)")
		(theorem F r34m_D ((M Args B K class))
			#"r34m_G M Args K -> p4_old (r34_data M Args B K) = r34_tabs M Args B K /\ (p4_nh (r34_data M Args B K) = ms mz /\ (p4_handle (r34_data M Args B K) mz = fe_hM /\ (p4_hlen (r34_data M Args B K) mz = fe_hz M /\ (p4_hmax (r34_data M Args B K) mz = r34_hmax /\ p4_hbytes (r34_data M Args B K) mz = r34_mem M))) /\ bk_list (p4_heaps (r34_data M Args B K)) (p4_nh (r34_data M Args B K)))"
			(let*
				((z '(La1i (ax_mp (ax_mp fe_hzW anl) r34h_natSet))) (x `(La1i (ax_mp ,(bkM-nat 4294967296) r34h_natSet)))
					(b '(Lsyl (!! r34m_set s) anll)) (p `(r34m_parts (sylc r34m_tabsS anlr anr) (La1i ir_czIsSet) ,z ,x ,b)))
				`(iand (Lsyl anl ,p) (r34m_rows (Lsyl anr ,p) (La1i ir_czIsSet) ,z ,x ,b))))
		(theorem F r34m_zero ((N class) (r set)) #"N = ms mz -> word_below N r -> r = mz"
			'(exp @ Lmpd (bkS_Tsyl3 bkS_LltSucc (Lsyl indNatCv (Lsyl anl anr)) (La1i pZeroNat) (mpbid (Lsyl ordLtCongR anl) (Lsyl anr anr)))
				(eord (La1i Lid) (Lsyl absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr)))))))
		(theorem F r34m_at0 ((M Args B K class) (r set))
			#"r34m_G M Args K -> word_below (p4_nh (r34_data M Args B K)) r -> p4_handle (r34_data M Args B K) r = fe_hM /\ (p4_hlen (r34_data M Args B K) r = fe_hz M /\ (p4_hmax (r34_data M Args B K) r = r34_hmax /\ p4_hbytes (r34_data M Args B K) r = r34_mem M))"
			(let* ((r0 '(sylc r34m_zero (Lsyl anll (Lsyl anr (Lsyl r34m_D anl))) anr)) (d '(Lsyl anlr (Lsyl anr (Lsyl r34m_D anl)))))
				`(exp @ iand (mEqTrd (Lsyl p4cL_handleCong ,r0) (Lsyl anl ,d))
					(iand (mEqTrd (Lsyl p4_hlenCong ,r0) (Lsyl anl (Lsyl anr ,d)))
						(iand (mEqTrd (Lsyl r34m_hmaxC ,r0) (Lsyl anl (Lsyl anr (Lsyl anr ,d))))
							(mEqTrd (Lsyl p4_hbytesCong ,r0) (Lsyl anr (Lsyl anr (Lsyl anr ,d)))))))))
		(theorem F pub r34_heapsOk ((M Args B K class)) #"ws_valid M -> pNat K -> pNat (ws_len Args) -> p4c_heapsOk (r34_data M Args B K)"
			(let*
				((a '(sylc r34m_at0 anl anr)) (nh '(Lsyl anll (Lsyl anr (Lsyl r34m_D Lid))))
					(hb `(Lsyl anr (Lsyl anr (Lsyl anr ,a)))) (hl `(Lsyl anl (Lsyl anr ,a))))
				`(exp @ exp @ iand
					(iand (iand (Lsyl anr (Lsyl anr (Lsyl r34m_D Lid)))
							(iand (mpbird (Lsyl word_ltCongL ,nh) (La1i (mpbir (word_ltCongL ,(bkM-suc 0)) ,(bkM-lt 1 2))))
								(!! iald i @ exp @ iand (mpbird (Lsyl r34m_xsC ,hb) (Lsyl r34m_seq an3l))
									(iand (mpbird (Lsyl bNatCong ,hl) (La1i (ax_mp fe_hzW anl)))
										(mtbird (sylc r34m_ltC ,hl (Lsyl r34m_lenC ,hb)) (Lsyl r34m_dle an3l))))))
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
							(Lsyl fem_hbCongB (mEqTrd (Lsyl bkSc_atCongM (Lsyl anr (Lsyl anr (Lsyl anr (anwll ,a))))) (sylc r34m_read (Lsyl anll (Lsyl anll (Lsyl anl anll))) anr)))
							(Lmpd anr (Lsyl (!! eal i) (Lsyl anr (anwll ,hi))))))))))
		# The data of an invocation is supported
		(theorem F pub r34_dataOkC ((M D Args B K class))
			#"ws_valid M -> fg_deep M D -> fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> pNat K -> paLT K u20 -> ws_w64 B -> p4c_dataOk (r34_blocks M) (r34_data M Args B K)"
			(let ((n '(Lsyl r34_spNat (Lsyl anr an4l))))
				`(exp @ exp @ exp @ exp @ exp @ exp @ iand
					(mpbird (Lsyl r34m_dataC (Lsyl anl (Lsyl r34m_D (iand (iand an6l anllr) ,n))))
						(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lmpd (Lsyl anr an3l) @ Lmpd (Lsyl anr an4l) @ Lmpd (Lsyl anr an5l) @ Lsyl r34_dataOk an6l))
					(bkS_Tsyl3 r34_heapsOk an6l anllr ,n))))
		# The heaps' most octets: 1 heap of `r34_hmax`
		(theorem F r34m_maxAt ((G wff) (D class) (i set) (l #"G -> pNat (p4_hmax D i)"))
			#"G -> x_at (p4_hmaxs D) i = p4_hmax D i"
			'(sylc xi_xatSet (Lsyl (!! eximi e anr) l)
				(La1i @ !! ax_gen c @ !! relationAt r s @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
					(Lsyl r34m_hmaxC (Lsyl (bi2i mSetEq) anl)))))
		(theorem F r34m_max1 ((D class) (i set)) #"i = mz -> p4_nh D = ms mz /\ pNat (p4_hmax D mz) -> p4_maxSum D = p4_hmax D mz"
			'(exp @ mEqTrd (Lsyl xi_sCong (Lsyl anl anr)) @ mEqTrd (La1i (ax_mp pZeroNat bkS_sumSucc)) @
				mEqTrd (Taddeqd (La1i bkS_sumZero) (mEqTrd (Lsyl x_atCong (Lsyl ir_eqcom anl))
					(mEqTrd (r34m_maxAt (mpbird (Lsyl bNatCong (Lsyl r34m_hmaxC anl)) (Lsyl anr anr))) (Lsyl r34m_hmaxC anl))))
					(Dadd01 (Lsyl anr anr))))
		(theorem F r34m_maxS ((D class)) #"p4_nh D = ms mz /\ pNat (p4_hmax D mz) -> p4_maxSum D = p4_hmax D mz"
			(with-dummies () '(ax_mp (ws_natSet pZeroNat) (!! eex i r34m_max1))))
		# The reservation of an invocation: its end, the heap's start plus `2^32`, is a word as the heap starts below `2^31`,
		# and is past the heap's end, below `2^31`
		(theorem F pub r34_resOk ((M Args B K T class))
			#"ws_valid M -> pNat K -> pNat (ws_len Args) -> pNat T -> paLT (x_addr (p4_extent T (r34_data M Args B K))) u80000000 -> p4_resOk T (r34_data M Args B K)"
			(let*
				((dd '(Lsyl r34m_D anll)) (nhE `(Lsyl anll (Lsyl anr ,dd)))
					(hmE `(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anlr (Lsyl anr ,dd))))))
					(n32 `(La1i ,(bkM-nat 4294967296))) (n4 `(La1i ,(bkM-nat 4194304)))
					(sE `(mEqTrd (Lsyl r34m_maxS (iand ,nhE (mpbird (Lsyl bNatCong ,hmE) ,n32))) ,hmE))
					(ee '(La1i p4_hdrNat)) (nol '(Lsyl bkS_TaddNat (sylc pMulNat (La1i bkL_tenNat) anlr))) (np1 '(La1i bkS_sumNat))
					(nE `(Lsyl bkS_TaddNat ,ee)) (nH '(La1i (ax_mp p4_hdrNat bkS_TaddNat)))
					(h0E `(Taddeq2d (mEqTrd (La1i (Taddeq2 p4_prefixZero)) (Dadd02 ,nol))))
					(eE `(opsSym (Daddass ,ee ,nol ,np1)))
					(f1 `(bkS_Tsyl3 bkL_leLt ,nE (sylc bkL_addLe ,nE ,n4) (mpbid (Lsyl word_ltCongL (Daddcom ,n4 ,nE)) anr)))
					(f2 `(bkS_Tsyl3 bkL_leLt ,nH (sylc bkL_addLe ,nH ,np1) (mpbid (Lsyl word_ltCongL ,eE) ,f1)))
					(f3 `(mpbird (Lsyl word_ltCongL ,h0E) ,f2))
					(rE `(Lsyl Taddeq2 ,sE)) (rE2 `(mEqTrd ,rE (Daddcom (Lsyl bkS_TaddNat ,ee) ,n32)))
					(mono `(mpbid (Lsyl ordLtCongR (La1i ,(bkM-add 4294967296 2147483648)))
						(bkS_Tsyl3 wrW_ltAddL (Lsyl bkS_TaddNat ,ee) ,n32 ,f3)))
					(lt64 `(mpbird (Lsyl word_ltCongL ,rE2) (bkS_Tsyl3 ordTrans (Lsyl bkS_TaddNat ,n32) ,mono
						(La1i ,(bkM-lt 6442450944 18446744073709551616)))))
					(e32 `(bkS_Tsyl3 ordTrans ,nE ,f1 (La1i ,(bkM-lt 2147483648 4294967296))))
					(elr `(mpbird (Lsyl ordLtCongR ,rE2)
						(Lmpd (sylc bkL_addLe ,n32 (Lsyl bkS_TaddNat ,ee))
							(eord (exp (bkS_Tsyl3 ordTrans (anwl ,nE) (anwl ,e32) anr)) (exp (mpbid (Lsyl ordLtCongR anr) (anwl ,e32))))))))
				`(exp @ exp @ exp @ exp @ iand (iand (Lsyl bkS_TaddNat (Lsyl bkS_TaddNat ,ee)) ,lt64) (sylc r34o_asym ,nE ,elr))))))
