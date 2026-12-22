# The 8-octet accesses of YAIR and of the machine agree on the source heap
(define-library (backend amd64 layout refMem64)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout oct64) F) backend/amd64/layout/oct64:)
		(only (backend amd64 block dcell) sApp sElim sExps sH sUp)
		(only (model yair irData) ir_numNe)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/refMem64"))
		(import-unit F backend/amd64/layout/oct64:F)
		(def F p4Q_ok ((Z class) (e k set) (dummy t set)) wff
			#"(wNum word_V c64 c8 k /\ ws_w64 Z) /\ (finiteNat e /\ E. t (finiteNat t /\ pAdd (pAdd e u8) t = Z))")
		(define id '(La1i mEqId))
		(theorem F p4Q_cS ((A B class)) #"A = B -> cS A = ms B"
			'Tsuceq)
		(theorem F p4Q_c8 () #"c8 = u8"
			(let go ((k 8)) (if (= k 0) 'fe_czMz `(Teqtr (ax_mp ,(go (- k 1)) p4Q_cS) ,(bkM-suc (- k 1))))))
		(theorem F p4Q_lt8 () #"paLT u8 word_mod64"
			`(ordTrans tu8 ,(bkM-lt 8 256) word_bound256w64))
		(theorem F p4Q_num8 ((bound k set)) #"E. k wNum word_V c64 c8 k"
			'(ax_mp (mpbir (bNatCong p4Q_c8) tu8) @ !! eximi k @ mpbird
				(La1i (ax_mp (iani (mpbir (bNatCong p4Q_c8) tu8) (mpbir (word_ltCongL p4Q_c8) p4Q_lt8)) fer_num64)) anr))
		(theorem F p4Q_okMk ((Z E class) (e k set))
			#"wNum word_V c64 c8 k -> ws_w64 Z -> pNat E -> paLT E (p4_lim64 Z) -> e = E -> p4Q_ok Z e k"
			(let ((ne `(mpbird (Lsyl bNatCong ,(sH 5 5)) ,(sH 5 3))))
				(sExps 5
					`(iand (iand ,(sH 5 1) ,(sH 5 2))
						(iand (Lsyl fer_finOf ,ne)
							,(sApp '(!! p4_lim64Fit t) `(Lsyl anl ,(sH 5 2)) ne `(mpbird (Lsyl word_ltCongL ,(sH 5 5)) ,(sH 5 4))))))))
		(theorem F p4Q_okN ((Z class) (e k set)) #"p4Q_ok Z e k -> pNat e"
			(with-dummies (aux1) '(Lsyl indNatCv anrl)))
		(theorem F p4Q_okK ((Z class) (e k set)) #"p4Q_ok Z e k -> wNum word_V c64 c8 k"
			(with-dummies (aux1) 'anll))
		(theorem F p4Q_okZ ((Z class) (e k set)) #"p4Q_ok Z e k -> ws_w64 Z"
			(with-dummies (aux1) 'anlr))
		(theorem F p4Q_okLt ((Z I class) (e k set)) #"p4Q_ok Z e k -> pNat I -> paLT I u8 -> paLT (pAdd e I) Z"
			(let ((ne `(Lsyl p4Q_okN ,(sUp 1 (sH 3 1)))) (ni (sUp 1 (sH 3 2))))
				(sExps 3
					`(!! opsUse t (Lsyl anrr ,(sH 3 1))
						(mpbid (Lsyl ordLtCongR anrr)
							,(sApp 'wrW_ltAddR `(sylc pAddNat ,ne ,ni) '(Lsyl indNatCv anrl)
								(sApp 'wrW_ltAddL ni ne (sUp 1 (sH 3 3)))))))))
		(theorem F p4Q_okW ((Z I class) (e k set)) #"p4Q_ok Z e k -> pNat I -> paLT I u8 -> ws_w64 (pAdd e I)"
			(let ((ns `(sylc pAddNat (Lsyl p4Q_okN ,(sH 3 1)) ,(sH 3 2))))
				(sExps 3
					`(iand ,ns ,(sApp 'ordTrans ns (sApp 'p4Q_okLt (sH 3 1) (sH 3 2) (sH 3 3)) `(Lsyl anr (Lsyl p4Q_okZ ,(sH 3 1))))))))
		(theorem F p4Q_okE ((Z class) (e k set)) #"p4Q_ok Z e k -> wW word_V c64 e"
			`(mpbird (Lsyl fer_w64W (opsSym (Dadd02 p4Q_okN))) ,(sApp 'p4Q_okW 'Lid '(La1i pZeroNat) `(La1i ,(bkM-lt 0 8)))))
		(theorem F p4Q_okI ((Z class) (e k i set)) #"p4Q_ok Z e k -> (wLt word_V c64 i k <-> word_below u8 i)"
			(let ((k8 '(mEqTrd (Lsyl word_numValue64 (Lsyl p4Q_okK anl)) (La1i p4Q_c8))))
				`(bitrd (La1i word_Lt64)
					(ibida (iand (Lsyl anl (Lsyl anll anr)) (mpbid (Lsyl ordLtCongR ,k8) (Lsyl anr anr)))
						(iand
							(iand (iand (Lsyl anl anr) ,(sApp 'ordTrans '(Lsyl indNatCv (Lsyl anl anr)) '(Lsyl anr anr) '(La1i p4Q_lt8)))
								(Lsyl word_numBound64 (Lsyl p4Q_okK anl)))
							(mpbird (Lsyl ordLtCongR ,k8) (Lsyl anr anr)))))))
		(theorem F p4Q_okA ((Z class) (e k i q set))
			#"p4Q_ok Z e k -> word_below u8 i -> (wAdd word_V c64 e i q <-> q = pAdd e i)"
			(let ((ni '(Lsyl indNatCv (Lsyl anl anr))) (li '(Lsyl anr anr)))
				`(exp (bitrd (La1i word_Add64)
					(fer_addD ,id ,id (mpbid (Lsyl fer_w64W ,id) (Lsyl p4Q_okE anl))
						(iand ,ni ,(sApp 'ordTrans ni li '(La1i p4Q_lt8))) ,id ,(sApp 'p4Q_okW 'anl ni li))))))
		(theorem F p4Q_off ((Z class) (e k i q set))
			#"p4Q_ok Z e k -> (store_offset word_V c64 e k q i <-> word_below u8 i /\ q = pAdd e i)"
			(let ((b '(mpbid (Lsyl p4Q_okI anl) (Lsyl anl anr))))
				`(ibida (iand ,b (mpbid (sylc p4Q_okA anl ,b) (Lsyl anr anr)))
					(iand (mpbird (Lsyl p4Q_okI anl) (Lsyl anl anr)) (mpbird (sylc p4Q_okA anl (Lsyl anl anr)) (Lsyl anr anr))))))
		(theorem F p4Q_byte ((x i b set)) #"word_below word_mod64 x -> (wByte word_V c64 x i b <-> word_octet x i b)"
			'(bitrd (La1i word_Byte64) bian1))
		(theorem F p4Q_inZ ((Z class) (e k i q set))
			#"p4Q_ok Z e k -> word_below u8 i -> q = pAdd e i -> word_below Z q"
			(let ((ni `(Lsyl indNatCv (Lsyl anl ,(sH 3 2)))))
				(sExps 3
					`(mpbird (Lsyl fer_belowEq anr)
						(iand (sylc pAddNat (Lsyl p4Q_okN ,(sH 3 1)) ,ni) ,(sApp 'p4Q_okLt (sH 3 1) ni `(Lsyl anr ,(sH 3 2))))))))
		# Loads
		(def F p4Q_mb ((m e set) (X class) (dummy b i q set)) wff
			#"A. i (word_below u8 i -> E. q E. b (q = pAdd e i /\ yOctet m q b /\ p4Q_o X i b))")
		(theorem F p4Q_mbC ((m n e set) (X class)) #"m =s n -> (p4Q_mb m e X <-> p4Q_mb n e X)"
			'(!! aleqd i @ imeq2d @ !! exeqd q @ !! exeqd b @ aneq1d @ aneq2d octetCongH))
		(theorem F p4Q_exI ((X Y I class) (bound b set) (c set))
			#"p4Q_o X I c /\ p4Q_o Y I c -> E. b (p4Q_o X I b /\ p4Q_o Y I b)"
			(let ((c `(Lsyl p4Q_oC (iand (iand ,id ,id) (Lsyl (bi2i mSetEq) anl)))))
				`(!! put b @ exp @ mpbird (aneqd ,c ,c) anr)))
		(theorem F p4Q_ldF ((Z X class) (m e k x set))
			#"p4Q_ok Z e k -> p4Q_mb m e X -> ws_w64 X -> x = X -> yLoadV word_V c64 c64 m e k x"
			(let ((wx (lambda (p) `(mpbird (Lsyl ,p ,(sH 4 4)) ,(sH 4 3)))) (bl `(mpbid (Lsyl p4Q_okI ,(sUp 1 (sH 4 1))) anr)))
				(sExps 4
					`(iand ,(wx 'fer_w64W)
						(!! iald i
							(exp
								(Lmpd (Lmpd ,bl (Lsyl (!! eal i) ,(sUp 1 (sH 4 2))))
									(!! eximd q
										(!! eximd b
											(exp
												(iand (iand (mpbird (sylc p4Q_okA ,(sUp 2 (sH 4 1)) (anwl ,bl)) (Lsyl anll anr)) (Lsyl anlr anr))
													(mpbird (Lsyl p4Q_byte ,(sUp 2 (wx 'fer_belowEq)))
														(Lsyl p4Q_oE (mpbird (Lsyl p4Q_oC (iand (iand ,(sUp 2 (sH 4 4)) ,id) ,id)) (Lsyl anr anr)))))))))))))))
		(theorem F p4Q_ldW ((m e k x set)) #"yLoadV word_V c64 c64 m e k x -> wW word_V c64 x"
			(with-dummies (aux1 aux2 aux3) 'anl))
		(theorem F p4Q_ldB ((Z X class) (m e k x set))
			#"p4Q_ok Z e k -> p4Q_mb m e X -> ws_w64 X -> yLoadV word_V c64 c64 m e k x -> x = X"
			(let*
				((wx `(Lsyl p4Q_ldW ,(sH 4 4))) (bl 'anr)
					(lt `(mpbird (Lsyl p4Q_okI ,(sUp 1 (sH 4 1))) ,bl))
					(q2 `(mpbid (sylc p4Q_okA ,(sUp 3 (sH 4 1)) (Lsyl anr anll)) (Lsyl anll anr)))
					(qq `(Lsyl (bi1i mSetEq) (mEqTrd ,q2 (opsSym (Lsyl anll anlr)))))
					(oc `(sylc octet_unique (mpbid (Lsyl octetCongQ ,qq) (Lsyl anlr anr)) (Lsyl anlr anlr))))
				(sExps 4
					(sApp '(!! p4Q_ext i b) `(mpbid (Lsyl fer_w64W ,id) ,wx) (sH 4 3)
						`(!! iald i
							(exp
								(Lmpd (Lmpd ,bl (Lsyl (!! eal i) ,(sUp 1 (sH 4 2))))
									,(sElim '(q1 b1)
										`(Lmpd (anwl (Lmpd ,lt (Lsyl (!! eal i) (Lsyl anr ,(sUp 1 (sH 4 4))))))
											,(sElim '(q2 b2)
												`(Lsyl p4Q_exI
													(iand
														(Lsyl p4Q_oP
															(mpbid (Lsyl p4Q_byte ,(sUp 3 `(Lsyl (bi1i word_W64) ,wx)))
																(mpbid (Lsyl wByteCong3 ,oc) (Lsyl anr anr))))
														(Lsyl anr anlr)))))))))))))
		(theorem F p4Q_ldIff ((Z X class) (w h m e k x set))
			#"state_mem w h m -> p4Q_ok Z e k -> p4Q_mb m e X -> ws_w64 X -> (state_loadV word_V c64 c64 w h e k x <-> x = X)"
			(sExps 4
				`(ibid
					(!! opsElim n
						(exp
							,(sApp 'p4Q_ldB (sUp 1 (sH 4 2)) `(mpbid (Lsyl p4Q_mbC (sylc store_memUnique ,(sUp 1 (sH 4 1)) anrl)) ,(sUp 1 (sH 4 3)))
								(sUp 1 (sH 4 4)) 'anrr)))
					(exp (sylc sum_loadOf ,(sUp 1 (sH 4 1)) ,(sApp 'p4Q_ldF (sUp 1 (sH 4 2)) (sUp 1 (sH 4 3)) (sUp 1 (sH 4 4)) 'anr))))))
		(theorem F p4Q_read ((Z class) (m e k set)) #"p4Q_ok Z e k -> fe_hels Z m -> fe_hall Z m -> yReadable word_V c64 m e k"
			(sExps 3
				`(!! iald q
					(exp
						(Lmpd (Lsyl anr anr)
							,(sElim '(d)
								(let ((bl `(mpbid (Lsyl p4Q_okI ,(sUp 2 (sH 3 1))) (Lsyl anr anr))))
									`(Lmpd
										(Lmpd
											,(sApp 'p4Q_inZ (sUp 2 (sH 3 1)) bl
												`(mpbid (sylc p4Q_okA ,(sUp 2 (sH 3 1)) ,bl) (Lsyl (bi2i word_Add64) (Lsyl (bi1i word_Sub64) (Lsyl anl anr)))))
											(Lsyl (!! eal q) ,(sUp 2 (sH 3 3))))
										(!! eximd b (exp (iand anr (sylibr word_W8 (Lsyl anr (sylc fem_elsOct ,(sUp 3 (sH 3 2)) anr))))))))))))))
		(theorem F p4Q_hbOf ((w h m set) (Q B class) (bound q b set))
			#"fe_hb w Q B -> state_mem w h m -> h = fe_hM -> E. q E. b (q = Q /\ yOctet m q b /\ b = B)"
			(sExps 3
				`(Lmpd ,(sH 3 1) @ Lcom12 @ !! eex h2 @ !! eex m2 @ Lcom12 @ !! eximd q @ !! eximd b @ exp @ iand
					(iand (Lsyl an3lr anr)
						(mpbid
							(Lsyl octetCongH
								(sylc store_memUnique
									(mpbid (Lsyl state_memCongH (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl an5l anr) (opsSym ,(sUp 1 (sH 3 3)))))) (Lsyl an4lr anr))
									,(sUp 1 (sH 3 2))))
							(Lsyl anr anr)))
					(Lsyl anllr anr))))
		(theorem F p4Q_mbI ((M N H Z E X class) (w h m e k set))
			#"p4_matches N H Z w M -> pNat H -> a64_rd M (x_addr (pAdd H E)) X -> pNat E -> e = E -> p4Q_ok Z e k -> state_mem w h m -> h = fe_hM -> p4Q_mb m e X"
			(let*
				((g (lambda (n) (sUp 2 (sH 8 n)))) (ni '(Lsyl indNatCv (Lsyl anl anlr))) (qe `(mEqTrd anrr (Lsyl Taddeq1 ,(g 5))))
					(at
						`(mEqTrd (Lsyl x_atCong (mEqTrd (Lsyl Taddeq2 ,qe) (opsSym (Daddass ,(g 2) ,(g 4) ,ni)))) ,id)))
				(sExps 8
					`(!! iald i
						(exp
							(!! opsUseNat p (sylc pAddNat (Lsyl p4Q_okN ,(sUp 1 (sH 8 6))) (Lsyl indNatCv (Lsyl anl anr)))
								(Lmpd
									,(sApp '(!! p4Q_hbOf q b)
										`(Lmpd ,(sApp 'p4Q_inZ (g 6) 'anlr 'anrr) (Lsyl (!! eal p) (Lsyl anr ,(g 1)))) (g 7) (g 8))
									(!! eximd q
										(!! eximd b
											(exp
												(iand (iand (mEqTrd (Lsyl anll anr) (anwl anrr)) (Lsyl anlr anr))
													(mpbird (Lsyl p4Q_oC (iand (iand ,id ,id) (mEqTrd (Lsyl anr anr) (anwl ,at))))
														(anwl
															,(sApp 'p4Q_rdO (g 3) id `(sylc pAddNat ,(g 2) ,(g 4)) ni '(Lsyl anr anlr)))))))))))))))
		(theorem F p4Q_mtHeap ((M N H Z class) (w set)) #"p4_matches N H Z w M -> fe_heap Z w"
			(with-dummies (aux1) 'anlr))
		(theorem F p4Q_mtSeq ((M N H Z class) (w set)) #"p4_matches N H Z w M -> bytes_seq M N"
			(with-dummies (aux1) 'an3l))
		(theorem F p4Q_mtFits ((M N H Z class) (w set)) #"p4_matches N H Z w M -> p4_fits H Z N"
			(with-dummies (aux1) 'anllr))
		(theorem F p4Q_mtAt ((M N H Z class) (bound i set) (w set))
			#"p4_matches N H Z w M -> word_below Z i -> fe_hb w i (x_at M (pAdd H i))"
			'(Lsyl (!! eal i) anr))
		# At a readable address the fetched quadword is exactly the result of the YAIR operation
		(theorem F pub p4_refLoad64 ((M N H Z P E X class) (w set))
			#"p4_matches N H Z w M -> pNat H -> pNat E -> paLT E (p4_lim64 Z) -> ws_w64 Z -> a64_rd M (x_addr (pAdd H E)) X -> fer_op word_V P ir_fLoad64 (ir_l3 E fe_hM w) X"
			(let*
				# `n` levels below `e = E`
				((g (lambda (n i) (sUp (+ n 4) (sH 6 i)))) (hb (lambda (n p) (sUp (+ n 3) `(Lsyl ,p anr))))
					(ok (lambda (n num) (sApp 'p4Q_okMk num (g n 5) (g n 3) (g n 4) (sUp n 'anr))))
					(mb (lambda (n num) (sApp 'p4Q_mbI (g n 1) (g n 2) (g n 6) (g n 3) (sUp n 'anr) (ok n num) (hb n 'anllr) (hb n 'an3l))))
					(wX (lambda (n) `(Lsyl bk_rdWord ,(g n 6))))
					(iff (lambda (n num) (sApp 'p4Q_ldIff (hb n 'anllr) (ok n num) (mb n num) (wX n))))
					(sem
						`(sylc (! ir_semLoad64 k _ _ _ _ _ _ x)(Lsyl anr anll)
							(sylc ir_eqtr (Lsyl anr anl)
								(sylc ir_pairEq (Lsyl ir_eqcom anr) (sylc ir_pairEq (Lsyl ir_eqcom ,(hb 0 'an3l)) (La1i mEqId))))))
					(ex
						`(ibid (!! opsElim k (exp (mpbid ,(iff 1 'anrl) anrr)))
							(exp (Lmpd (La1i (!! p4Q_num8 k)) (!! eximd k (exp (iand anr (mpbird ,(iff 2 'anr) (Lsyl anr anl))))))))))
				(sExps 6
					`(Lmpd (Lsyl p4Q_mtHeap ,(sH 6 1))
						,(sElim '(h m)
							`(!! fer_opId f q x
								(exp
									(exp
										(!! ir_use e (Lsyl ws_natSet ,(sUp 3 (sH 6 3)))
											(iand
												(mpbird (Lsyl anl ,sem)
													(Lmpd (La1i (!! p4Q_num8 k))
														(!! eximd k
															(exp
																(iand anr
																	(Lsyl (!! iex m) (iand ,(hb 1 'anllr) ,(sApp 'p4Q_read (ok 1 'anr) (hb 1 'anlr) (hb 1 'anr)))))))))
												(bitrd (aneqd (Lsyl anr ,sem) (Lsyl ir_gateLoad64 (Lsyl anr anll)))
													(bitrd (Lsyl bian2a (exp (mpbird (Lsyl fer_w64W (mpbid (anwl ,ex) anr)) ,(wX 1)))) ,ex))))))))))))
		# Stores. The address `Q` is one of the 8 at `E`
		(def F p4Q_hit ((E Q class) (dummy j set)) wff #"E. j (word_below u8 j /\ Q = pAdd E j)")
		(theorem F p4Q_emMk((e x i t q b set))
			#"q = pAdd e i -> word_octet x i b -> zOp q b t -> p4Q_em e x i t"
			(sExps 3
				`(!! put q2 @ exp @ !! put b2 @ exp @ iand
					(iand (mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl ,(sH 3 1) (Lsyl anr anr)))
						(mpbird (word_octetCong (La1i eqid) (La1i eqid) anl) (Lsyl ,(sH 3 2) (Lsyl anr anr))))
					(mpbird (bitrd (Lsyl opCongA anrl) (Lsyl opCongB anl)) (Lsyl ,(sH 3 3) (Lsyl anr anr))))))
		(theorem F p4Q_emQ ((e x i t q c set)) #"p4Q_em e x i t -> zOp q c t -> q = pAdd e i"
			'(!! eex q2 @ !! eex b2 @ exp @ mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (sylc opInject anr (Lsyl anr anl)))) (Lsyl anll anl)))
		# Two pairs at one address have one index and one octet
		(theorem F p4Q_emD ((bound j set) (e x i t q u c set))
			#"p4Q_em e x i t -> zOp q u t -> pNat e -> q = pAdd e j -> word_octet x j c -> u =s c"
			(let*
				((in '(sylc opInject (Lsyl anr an4l) an3lr))
					(nj '(Lsyl indNatCv (Lsyl anlr (Lsyl p4Q_octF anr)))) (ni '(Lsyl indNatCv (Lsyl anlr (Lsyl p4Q_octF (Lsyl anlr an4l)))))
					(ij
						`(Lsyl (bi1i mSetEq)
							(Lmpd (mEqTrd (opsSym (Lsyl anll an4l)) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl ,in)) anlr))
								,(sApp 'word_cancel ni nj 'anllr)))))
				`(!! eex q2 @ !! eex b2 @ exp @ exp @ exp @ exp @ sylc eqtr (Lsyl eqcom (Lsyl anr ,in))
					(Lsyl (bi1i mSetEq) (sylc p4Q_octU (mpbid (word_octetCong (La1i eqid) ,ij (La1i eqid)) (Lsyl anlr an4l)) anr)))))
		(theorem F p4Q_emitF ((Z class) (bound i set) (e k x t set))
			#"p4Q_ok Z e k -> word_below word_mod64 x -> store_emit word_V c64 c64 e k x t -> E. i (word_below u8 i /\ p4Q_em e x i t)"
			(let ((off `(mpbid (Lsyl p4Q_off ,(sUp 1 (sH 3 1))) (Lsyl anll anr))))
				(sExps 3
					`(Lmpd ,(sH 3 3)
						(!! eximd i @ !! opsElim q @ !! opsElim b @ exp @ iand (Lsyl anl ,off)
							,(sApp 'p4Q_emMk `(Lsyl anr ,off) `(mpbid (Lsyl p4Q_byte ,(sUp 1 (sH 3 2))) (Lsyl anlr anr)) '(Lsyl anr anr)))))))
		(theorem F p4Q_emitB ((Z class) (bound i set) (e k x t set))
			#"p4Q_ok Z e k -> word_below word_mod64 x -> word_below u8 i -> p4Q_em e x i t -> store_emit word_V c64 c64 e k x t"
			(sExps 4
				`(Lmpd ,(sH 4 4)
					(!! opsElim q @ !! opsElim b @ exp @ Lsyl store_emitOf
						(iand
							(iand (mpbird (Lsyl p4Q_off ,(sUp 1 (sH 4 1))) (iand ,(sUp 1 (sH 4 3)) (Lsyl anll anr)))
								(mpbird (Lsyl p4Q_byte ,(sUp 1 (sH 4 2))) (Lsyl anlr anr)))
							(Lsyl anr anr))))))
		(theorem F p4Q_dropF ((Z class) (e k q c t set))
			#"p4Q_ok Z e k -> store_drop word_V c64 e k t -> zOp q c t -> p4Q_hit e q"
			(let ((off `(mpbid (Lsyl p4Q_off ,(sUp 1 (sH 3 1))) (Lsyl anl anr))))
				(sExps 3
					`(Lmpd ,(sH 3 2)
						(!! eximd i @ !! opsElim q2 @ !! opsElim b2 @ exp @ iand (Lsyl anl ,off)
							(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (sylc opInject ,(sUp 1 (sH 3 3)) (Lsyl anr anr)))) (Lsyl anr ,off)))))))
		(theorem F p4Q_dropB ((Z class) (bound i b set) (e k q t set))
			#"p4Q_ok Z e k -> word_below u8 i -> q = pAdd e i -> zOp q b t -> store_drop word_V c64 e k t"
			(sExps 4
				`(Lsyl store_dropOf (iand (mpbird (Lsyl p4Q_off ,(sH 4 1)) (iand ,(sH 4 2) ,(sH 4 3))) ,(sH 4 4)))))
		(theorem F p4Q_ctIn ((Z class) (bound j set) (m n e k x q c set))
			#"store_content word_V c64 c64 m e k x n -> p4Q_ok Z e k -> word_below word_mod64 x -> word_below u8 j -> q = pAdd e j -> word_octet x j c -> yOctet n q c"
			(let ((g (lambda (n i) (sUp n (sH 6 i)))))
				(sExps 6
					`(iand
						(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr @ mpbird (Lsyl store_contentAt ,(g 1 1)) @ orld
							,(sApp 'p4Q_emitB (g 1 2) (g 1 3) (g 1 4) (sApp 'p4Q_emMk (g 1 5) (g 1 6) 'anr)))
						(!! iald u @ !! opsElim t @ exp @ Lmpd (mpbid (Lsyl store_contentAt ,(g 1 1)) anrr) @ eord
							(exp
								(Lmpd ,(sApp '(!! p4Q_emitF i) (g 2 2) (g 2 3) 'anr)
									,(sElim '(i)
										(sApp 'p4Q_emD 'anrr (sUp 2 'anrl) `(Lsyl p4Q_okN ,(g 3 2)) (g 3 5) (g 3 6)))))
							(exp @ sylc absurd anrr ,(sApp 'p4Q_dropB (g 2 2) (g 2 4) (g 2 5) '(Lsyl anrl anl))))))))
		(theorem F p4Q_ctOutT ((Z class) (bound t set) (m n e k x q c set))
			#"store_content word_V c64 c64 m e k x n -> p4Q_ok Z e k -> word_below word_mod64 x -> ~ p4Q_hit e q -> zOp q c t -> (t es. n <-> t es. m)"
			(let ((g (lambda (n i) (sUp n (sH 5 i)))))
				(sExps 5
					`(bitrd (Lsyl store_contentAt ,(g 0 1))
						(ibid
							(eord
								(exp
									(sylc absurd ,(g 1 4)
										(Lmpd ,(sApp '(!! p4Q_emitF j) (g 1 2) (g 1 3) 'anr)
											(!! eximd j (exp (iand anrl (sylc p4Q_emQ anrr ,(g 2 5))))))))
								(exp anrl))
							(exp (orrd (iand anr (mtd ,(g 1 4) (exp ,(sApp 'p4Q_dropF (g 2 2) 'anr (g 2 5))))))))))))
		(theorem F p4Q_ctOutB ((Z class) (m n e k x q c set))
			#"store_content word_V c64 c64 m e k x n -> p4Q_ok Z e k -> word_below word_mod64 x -> ~ p4Q_hit e q -> (yByte n q c <-> yByte m q c)"
			(let ((t (sApp '(!! p4Q_ctOutT t) (sUp 1 (sH 4 1)) (sUp 1 (sH 4 2)) (sUp 1 (sH 4 3)) (sUp 1 (sH 4 4)) 'anrl)))
				(sExps 4 `(!! exeqd t (ibid (exp (iand anrl (mpbid ,t anrr))) (exp (iand anrl (mpbird ,t anrr))))))))
		(theorem F p4Q_ctOut ((Z class) (m n e k x q c set))
			#"store_content word_V c64 c64 m e k x n -> p4Q_ok Z e k -> word_below word_mod64 x -> ~ p4Q_hit e q -> (yOctet n q c <-> yOctet m q c)"
			(let ((t (sApp 'p4Q_ctOutB (sH 4 1) (sH 4 2) (sH 4 3) (sH 4 4))))
				(sExps 4 `(aneqd ,t (!! aleqd u @ imeq1d ,t)))))
		(theorem F p4Q_ctNew ((Z class) (bound i t set) (m n e k x set))
			#"store_content word_V c64 c64 m e k x n -> p4Q_ok Z e k -> word_below word_mod64 x -> t es. n -> E. i (word_below u8 i /\ p4Q_em e x i t) \/ t es. m"
			(sExps 4
				`(Lmpd (mpbid (Lsyl store_contentAt ,(sH 4 1)) ,(sH 4 4))
					(eord (exp (orld ,(sApp '(!! p4Q_emitF i) (sUp 1 (sH 4 2)) (sUp 1 (sH 4 3)) 'anr))) (exp (orrd anrl))))))
		(theorem F p4Q_ctC ((m m2 e k x n set))
			#"m =s m2 -> (store_content word_V c64 c64 m e k x n <-> store_content word_V c64 c64 m2 e k x n)"
			'(!! aleqd t @ bieq2d @ oreq2d @ aneq1d elemEq2))
		(theorem F p4Q_upMem ((bound n set) (w h m e k x d set))
			#"store_update word_V c64 c64 w h e k x d -> state_mem w h m -> E. n (state_mem d h n /\ store_content word_V c64 c64 m e k x n)"
			'(!! eex g @ !! eex t @ !! eex m1 @ Lcom12 @ !! eximd n @ !! opsElim g2 @ exp @ iand
				(sylc state_memFrom (Lsyl anr anr) (Lsyl graph_putAt (Lsyl anlr anr)))
				(mpbid (Lsyl p4Q_ctC (sylc store_memUnique (sylc state_memFrom (Lsyl an4l anr) (Lsyl an3lr anr)) anl)) (Lsyl anllr anr))))
		(theorem F p4Q_hitC ((E Q A B class)) #"E = A /\ Q = B -> (p4Q_hit E Q <-> p4Q_hit A B)"
			'(!! exeqd j @ aneq2d @ Teqeqd anr (Lsyl Taddeq1 anl)))
		# The 8-octet store of `X` at `E` into `heap0`, from world `w` to `d`
		(def F p4_st64 ((w set) (E X class) (d set) (dummy b e h k set)) wff
			#"E. h E. e E. b (h = fe_hM /\ e = E /\ b = X /\ E. k (wNum word_V c64 c8 k /\ store_update word_V c64 c64 w h e k b d))")
		# The same with the two memories
		(def F p4Q_core ((Z E X class) (w d set) (dummy e h k m n x set)) wff
			#"E. h E. m E. n E. e E. k E. x ((h = fe_hM /\ state_mem w h m /\ state_mem d h n) /\ (e = E /\ x = X) /\ (p4Q_ok Z e k /\ word_below word_mod64 x /\ store_content word_V c64 c64 m e k x n))")
		(theorem F p4Q_impK ((G A B C wff) (h #"G /\ A -> B -> C")) #"G -> A /\ B -> C"
			'(exp @ Lmpd (Lsyl anr anr) (Lsyl h (iand anl (Lsyl anl anr)))))
		(theorem F p4Q_coreI ((Z E X class) (w d set))
			#"fe_heap Z w -> p4_st64 w E X d -> ws_w64 Z -> pNat E -> paLT E (p4_lim64 Z) -> ws_w64 X -> p4Q_core Z E X w d"
			(let*
				((g (lambda (n i) (sUp (+ n 1) (sH 6 i)))) (s (lambda (n p) (sUp n `(Lsyl ,p anr)))) (ee (s 2 'anlr)) (xe (s 2 'anr))
					(mem
						`(mpbid (Lsyl state_memCongH (Lsyl (bi1i mSetEq) (mEqTrd ,(s 2 'an3l) (opsSym ,(s 1 'anll))))) ,(s 2 'anllr))))
				(sExps 6
					`(Lmpd ,(sH 6 1)
						,(sElim '(h0 m)
							`(Lmpd ,(g 0 2) @ !! opsElim h @ !! opsElim e @ !! opsElim x @ p4Q_impK @ !! opsElim k @ exp
								(Lmpd ,(sApp '(!! p4Q_upMem n) '(Lsyl anr anr) mem)
									,(sElim '(n)
										`(Lsyl (!! iex h) @ Lsyl (!! iex m) @ Lsyl (!! iex n) @ Lsyl (!! iex e) @ Lsyl (!! iex k) @ Lsyl (!! iex x) @ iand
											(iand (iand (iand ,(s 2 'anll) (anwl ,mem)) (Lsyl anl anr)) (iand ,ee ,xe))
											(iand
												(iand ,(sApp 'p4Q_okMk (s 1 'anl) (g 3 3) (g 3 4) (g 3 5) ee)
													(mpbird (Lsyl fer_belowEq ,xe) ,(g 3 6)))
												(Lsyl anr anr)))))))))))
		# parts of the body of `p4Q_core`
		(define c-h '(Lsyl anll anll))
		(define c-mw '(Lsyl anlr anll))
		(define c-md '(Lsyl anr anll))
		(define c-e '(Lsyl anl anlr))
		(define c-x '(Lsyl anr anlr))
		(define c-ok '(Lsyl anll anr))
		(define c-wx '(Lsyl anlr anr))
		(define c-ct '(Lsyl anr anr))
		(define c-vars '(h m n e k x))
		(theorem F p4Q_coreIn ((Z E X J C Q class) (w d set))
			#"p4Q_core Z E X w d -> p4Q_o X J C -> pNat J -> paLT J u8 -> Q = pAdd E J -> fe_hb d Q C"
			(let*
				((g (lambda (n i) (sUp (+ n 1) (sH 5 i)))) (s (lambda (n p) (sUp n `(Lsyl ,p anr))))
					(jj (sUp 2 'anrr)) (cc (sUp 1 'anrr)))
				(sExps 5
					`(Lmpd ,(sH 5 1)
						,(sElim c-vars
							`(!! opsUseNat j ,(g 0 3) @ !! opsUseNat c (Lsyl anl (Lsyl p4Q_oB ,(g 1 2))) @ !! opsUseNat q
								(mpbird (Lsyl bNatCong (mEqTrd ,(g 2 5) (Lsyl Taddeq1 (opsSym ,(s 2 c-e))))) (sylc pAddNat (Lsyl p4Q_okN ,(s 2 c-ok)) ,(g 2 3)))
								(Lsyl (!! iex h) @ Lsyl (!! iex n) @ Lsyl (!! iex q) @ Lsyl (!! iex c) @ iand
									(iand (iand (iand (iand ,(s 3 c-h) ,(s 3 c-md)) anrr) ,cc) (mpbird (Lsyl fer_belowEq ,cc) (Lsyl p4Q_oB ,(g 3 2))))
									,(sApp 'p4Q_ctIn (s 3 c-ct) (s 3 c-ok) (s 3 c-wx) `(mpbird (Lsyl fer_belowEq ,jj) (iand ,(g 3 3) ,(g 3 4)))
										`(mEqTrd anrr (mEqTrd ,(g 3 5) (Taddeqd (opsSym ,(s 3 c-e)) (opsSym ,jj))))
										`(Lsyl p4Q_oE (mpbird (Lsyl p4Q_oC (iand (iand ,(s 3 c-x) ,jj) ,cc)) ,(g 3 2)))))))))))
		(theorem F p4Q_coreOut ((Z E X Q B class) (w d set))
			#"p4Q_core Z E X w d -> ~ p4Q_hit E Q -> fe_hb w Q B -> fe_hb d Q B"
			(let*
				((s (lambda (p) (sUp 1 `(Lsyl ,p anr)))) (f (lambda (p) `(Lsyl ,p anr)))
					(mm
						`(sylc store_memUnique
							(mpbid (Lsyl state_memCongH (Lsyl (bi1i mSetEq) (mEqTrd ,(f 'an5l) (opsSym ,(s c-h))))) ,(f 'an4lr)) ,(s c-mw))))
				(sExps 3
					`(Lmpd ,(sH 3 1)
						,(sElim c-vars
							`(Lmpd ,(sUp 1 (sH 3 3))
								,(sElim '(h2 m2 q b)
									`(Lsyl (!! iex h) @ Lsyl (!! iex n) @ Lsyl (!! iex q) @ Lsyl (!! iex b) @ iand
										(iand (iand (iand (iand ,(s c-h) ,(s c-md)) ,(f 'an3lr)) ,(f 'anllr)) ,(f 'anlr))
										(mpbird
											,(sApp 'p4Q_ctOut (s c-ct) (s c-ok) (s c-wx)
												`(mpbird (noteqd (Lsyl p4Q_hitC (iand ,(s c-e) ,(f 'an3lr)))) ,(sUp 2 (sH 3 2))))
											(mpbid (Lsyl octetCongH ,mm) ,(f 'anr)))))))))))
		(def F p4Q_all8 ((X class) (dummy b i set)) wff #"A. i (word_below u8 i -> E. b p4Q_o X i b)")
		(theorem F p4Q_coreHeap ((Z E X class) (w d set))
			#"p4Q_core Z E X w d -> fe_heap Z w -> p4Q_all8 X -> fe_heap Z d"
			(let*
				((s (lambda (n p) (sUp (+ n 1) `(Lsyl ,p anr)))) (f (lambda (n p) (sUp n `(Lsyl ,p anr))))
					(mm
						(lambda (n)
							`(sylc store_memUnique
								(mpbid (Lsyl state_memCongH (Lsyl (bi1i mSetEq) (mEqTrd ,(f n 'an3l) (opsSym ,(s n c-h))))) ,(f n 'anllr)) ,(s n c-mw)))))
				(sExps 3
					`(Lmpd ,(sH 3 1)
						,(sElim c-vars
							`(Lmpd ,(sUp 1 (sH 3 2))
								,(sElim '(h2 m2)
									`(Lsyl (!! iex h) @ Lsyl (!! iex n) @ iand
										(iand (iand ,(s 0 c-h) ,(s 0 c-md))
											(!! iald t
												(exp
													(Lmpd ,(sApp '(!! p4Q_ctNew i t) (s 1 c-ct) (s 1 c-ok) (s 1 c-wx) 'anr)
														(eord
															(!! opsElim i
																(exp
																	(Lmpd anrr
																		(!! eximd q
																			(!! eximd b
																				(exp
																					(iand
																						(iand (Lsyl anr anr) ,(sApp 'p4Q_inZ (s 3 c-ok) '(Lsyl anrl anl) '(Lsyl anll anr)))
																						(mpbird (Lsyl fer_belowEq ,id) (Lsyl p4Q_octL (Lsyl anlr anr))))))))))
															(exp (Lmpd (mpbird (Lsyl elemEq2 ,(mm 2)) anr) (Lsyl (!! eal t) ,(f 2 'anlr)))))))))
										(!! iald q
											(exp
												(! casesd _ #"p4Q_hit e q" _
													(!! opsElim j
														(exp
															(Lmpd (Lmpd anrl (Lsyl (!! eal j) ,(sUp 4 (sH 3 3))))
																(!! eximd b
																	(exp
																		,(sApp 'p4Q_ctIn (s 3 c-ct) (s 3 c-ok) (s 3 c-wx) '(Lsyl anrl anl) '(Lsyl anrr anl)
																			`(Lsyl p4Q_oE (mpbird (Lsyl p4Q_oC (iand (iand ,(s 3 c-x) ,id) ,id)) anr))))))))
													(exp
														(Lmpd (Lmpd anlr (Lsyl (!! eal q) ,(f 2 'anr)))
															(!! eximd b
																(exp
																	(mpbird ,(sApp 'p4Q_ctOut (s 3 c-ct) (s 3 c-ok) (s 3 c-wx) 'anlr)
																		(mpbid (Lsyl octetCongH ,(mm 3)) anr)))))))))))))))))
		(theorem F p4Q_all8I ((M Q X class)) #"a64_rd M (x_addr Q) X -> pNat Q -> p4Q_all8 X"
			(let ((o (sApp 'p4Q_rdO '(Lsyl anl anl) id '(Lsyl anr anl) '(Lsyl indNatCv (Lsyl anl anr)) '(Lsyl anr anr))))
				`(exp @ !! iald i @ exp @ Lmpd (Lsyl anl (Lsyl p4Q_oB ,o)) @ !! eximd b @ exp @ mpbird
					(Lsyl p4Q_oC (iand (iand ,id ,id) anrr)) (anwl ,o))))
		# A native write leaves the octets out of its 8 addresses
		(theorem F p4Q_wrOut ((M Q X W I class))
			#"a64_wr M (x_addr Q) X W -> pNat Q -> pNat I -> (paLT I Q \/ ~ paLT I (pAdd Q u8)) -> x_at W I = x_at M I"
			(let* ((off `(Lsyl x_offsetAddr ,(sUp 1 (sH 4 2)))))
				(sExps 4
					`(!! opsUseNat i ,(sH 4 3)
						(mEqTrd (Lsyl x_atCong (opsSym anrr))
							(mEqTrd
								(Lmpd
									(mpbird (oreqd (bitrd (Lsyl word_ltCongL anrr) (Lsyl ordLtCongR ,off))
											(noteqd (bitrd (Lsyl word_ltCongL anrr) (Lsyl ordLtCongR (Lsyl Taddeq1 ,off)))))
										,(sUp 1 (sH 4 4)))
									(Lmpd (Lsyl indNatCv anrl) (Lsyl (!! eal i) (Lsyl anr ,(sUp 1 (sH 4 1))))))
								(Lsyl x_atCong anrr)))))))
		(theorem F p4Q_hitI ((E Q class) (d set)) #"word_below u8 d -> Q = pAdd E d -> p4Q_hit E Q"
			'(exp @ !! put j @ exp @ iand (mpbird (Lsyl word_belowCong anl) (Lsyl anl anr))
				(mEqTrd (Lsyl anr anr) (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))))
		(theorem F p4Q_apart ((H E I class))
			#"pNat H -> pNat E -> pNat I -> ~ p4Q_hit E I -> paLT (pAdd H I) (pAdd H E) \/ ~ paLT (pAdd H I) (pAdd (pAdd H E) u8)"
			(let*
				((nd '(Lsyl indNatCv anrl)) (g (lambda (n i) (sUp n (sH 4 i)))) (HE `(sylc pAddNat ,(g 4 1) ,(g 4 2))) (nr nd))
				(sExps 4
					`(Lmpd (sylc word_compare ,(sH 4 3) ,(sH 4 2))
						(eord
							(!! opsElim d
								(exp
									(Lmpd (sylc word_compare ,nd (La1i tu8))
										(eord
											(!! opsElim r
												(exp
													(orrd
														(inotda
															(word_noUp (sylc pAddNat ,(g 3 1) ,(g 3 3)) ,(sUp 1 nr) anr
																(mEqTrd (Daddass (sylc pAddNat ,(g 3 1) ,(g 3 2)) (La1i tu8) ,(sUp 1 nr))
																	(mEqTrd (Taddeq2d ,(sUp 1 'anrr))
																		(mEqTrd (Daddass ,(g 3 1) ,(g 3 2) ,(sUp 2 nd)) (Taddeq2d ,(sUp 2 'anrr))))))))))
											(exp
												(sylc absurd ,(g 2 4)
													(sylc p4Q_hitI (iand ,(sUp 1 'anrl) anr) (opsSym ,(sUp 1 'anrr)))))))))
							(exp (orld ,(sApp 'wrW_ltAddL (g 1 3) (g 1 1) 'anr))))))))
		# The native write of the word of a YAIR store preserves the relation
		(theorem F pub p4_refStore64 ((M W N H Z E X class) (w d set))
			#"p4_matches N H Z w M -> pNat H -> pNat E -> paLT E (p4_lim64 Z) -> ws_w64 Z -> pNat X /\ paLT X word_mod64 -> p4_st64 w E X d -> a64_wr M (x_addr (pAdd H E)) X W -> p4_matches N H Z d W"
			(let*
				((g (lambda (n i) (sUp n (sH 8 i)))) (he (lambda (n) `(sylc pAddNat ,(g n 2) ,(g n 3)))) (rd (lambda (n) `(Lsyl bk_wrRd ,(g n 8))))
					(core
						(lambda (n) (sApp 'p4Q_coreI `(Lsyl p4Q_mtHeap ,(g n 1)) (g n 7) (g n 5) (g n 3) (g n 4) (g n 6))))
					(j '(Lsyl indNatCv (Lsyl anl anrl))) (i (lambda (n) (sUp n '(Lsyl indNatCv (Lsyl anl anr))))))
				(sExps 8
					`(iand
						(iand
							(iand
								(mpbid (Lsyl xSqCong (mEqTrd (Lsyl anr (Lsyl bk_wrSeq ,(g 0 8))) (Lsyl x_seqLength (Lsyl p4Q_mtSeq ,(g 0 1)))))
									(Lsyl anl (Lsyl bk_wrSeq ,(g 0 8))))
								(Lsyl p4Q_mtFits ,(g 0 1)))
							,(sApp 'p4Q_coreHeap (core 0) `(Lsyl p4Q_mtHeap ,(g 0 1)) `(sylc p4Q_all8I ,(rd 0) ,(he 0))))
						(!! iald i
							(exp
								(! casesd _ #"p4Q_hit E i" _
									(!! opsElim j
										(exp
											(mpbird (Lsyl fem_hbCongB (Lsyl x_atCong (mEqTrd (Lsyl Taddeq2 anrr) (opsSym (Daddass ,(g 2 2) ,(g 2 3) ,j)))))
												,(sApp 'p4Q_coreIn (core 2) (sApp 'p4Q_rdO (rd 2) id (he 2) j '(Lsyl anr anrl)) j '(Lsyl anr anrl) 'anrr))))
									(exp
										,(sApp 'p4Q_coreOut (core 2) 'anr
											`(mpbird
												(Lsyl fem_hbCongB
													,(sApp 'p4Q_wrOut (g 2 8) (he 2) `(sylc pAddNat ,(g 2 2) ,(i 1))
														(sApp 'p4Q_apart (g 2 2) (g 2 3) (i 1) 'anr)))
												(Lmpd anlr (Lsyl p4Q_mtAt ,(g 2 1)))))))))))))
		# The effect of the operation, its precondition and its tables
		(theorem F p4Q_effG ((bound c b a k set) (P class) (f q w set))
			#"f = ir_eStore64 -> q = ir_pair c (ir_l3 b a w) -> E. k (wNum word_V c64 c8 k /\ state_readable word_V c64 w a b k) -> wW word_V c64 c -> ir_effG word_V P f q"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ exp @ exp @ orrd @ Lsyl iex @ Lsyl iex @ Lsyl iex @ put @ exp @ iand
					(iand
						(iand (Lsyl an3l anr)
							(sylc ir_eqtr (Lsyl anllr anr) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
								(La1i mEqId) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
								(Lsyl ir_eqcom @ Lsyl (bi2i mSetEq) anl) (La1i mEqId)))
						(mpbird (Lsyl (!! exeqd k @ aneq2d fem_rdCongS) anl) (Lsyl anlr anr))) (Lsyl anr anr))))
		(theorem F p4Q_updEx ((bound k set) (h a v d s s2 set))
			#"s =s s2 -> (E. k (wNum word_V c64 c8 k /\ store_update word_V c64 c64 s h a k v d) <-> E. k (wNum word_V c64 c8 k /\ store_update word_V c64 c64 s2 h a k v d))"
			'(exeqd @ aneq2d fem_updCongS))
		(theorem F pub p4_refStoreRes64 ((X E class) (f q w d set))
			#"ir_isSet X -> ir_isSet E -> f = ir_eStore64 -> q = ir_pair X (ir_l3 E fe_hM w) -> (ir_effR word_V f q d <-> p4_st64 w E X d)"
			(let*
				((g (lambda (n i) (sUp n (sH 4 i)))) (p (lambda (x) `(Lsyl ,x anr)))
					(ne (lambda (n sa sb) `(ir_pairNe1 ,sa ,sb ir_n2IsSet ir_czIsSet ,(ir_numNe n 2))))
					(no (lambda (pf row) `(exp (sylc absurd (La1i ,pf) (sylc ir_eqtr3 (Lsyl ,row anr) ,(g 1 3))))))
					(inj
						(sApp 'fer_qInj (g 1 1) (g 1 2) '(La1i ir_czIsSet) `(sylc ir_eqtr3 (Lsyl anlr anr) ,(g 1 4)))))
				(with-dummies (aux1 aux2 aux3) (sExps 4
					`(ibid
						(eord
							(eord (!! opsElim c @ !! opsElim b @ !! opsElim a @ !! opsElim w2 ,(no (ne 0 'ir_czIsSet 'ir_czIsSet) 'anll))
								(!! opsElim e @ !! opsElim c @ !! opsElim b @ !! opsElim a @ !! opsElim w2 ,(no (ne 1 'ir_n1IsSet 'ir_setIsSet) 'anll)))
							(!! opsElim c @ !! opsElim b @ !! opsElim a @ !! opsElim w2 @ exp @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ Lsyl (!! iex c) @ iand
								(iand (iand (Lsyl anlr ,inj) (Lsyl anllr ,inj)) (Lsyl an3l ,inj)) (mpbid (Lsyl p4Q_updEx (Lsyl anr ,inj)) ,(p 'anr))))
						(!! opsElim h @ !! opsElim e @ !! opsElim b @ exp @ orrd @ Lsyl (!! iex b) @ Lsyl (!! iex e) @ Lsyl (!! iex h) @ !! put w2 @ exp @ iand
							(iand (Lsyl ,(g 1 3) anr)
								(sylc ir_eqtr (Lsyl ,(g 1 4) anr)
									(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl ,(p 'anlr) anr))
										(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl ,(p 'anllr) anr))
											(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl ,(p 'an3l) anr))
												(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl)) (La1i mEqId)))))))
							(mpbird (Lsyl p4Q_updEx anl) (Lsyl ,(p 'anr) anr))))))))
		(theorem F pub p4_st64Same ((w d set) (E X class))
			#"p4_st64 w E X d -> pNat E -> paLT E word_mod64 -> pNat X /\ paLT X word_mod64 -> fem_tsame w d"
			(sExps 4
				`(Lsyl
					(!! eex h @ !! eex e @ !! eex b @ Lsyl (!! eex k @ !! iald j @ !! iald x @ Lsyl store_tableFrame anr) anr) ,(sH 4 1))))
		(theorem F p4Q_ctEx ((Z class) (bound n set) (m e k x set))
			#"p4Q_ok Z e k -> word_below word_mod64 x -> E. n store_content word_V c64 c64 m e k x n"
			`(exp @ Lmpd (La1i p4Q_cov8)
				,(sElim '(u)
					`(Lsyl store_patchExists @ !! iald t @ exp @ Lmpd ,(sApp '(!! p4Q_emitF j) (sUp 2 'anl) (sUp 2 'anr) 'anr) @ !! opsElim j @ exp @ Lmpd
						(iand (Lsyl anr anrl) anrr) (Lsyl (!! p4Q_covAt i0 t0) ,(sUp 2 'anr))))))
		(theorem F p4Q_stEx ((Z class) (bound e k x d m set) (w h set))
			#"state_mem w h m -> p4Q_ok Z e k -> word_below word_mod64 x -> E. d store_update word_V c64 c64 w h e k x d"
			`(!! eex g @ !! eex t @ exp @ exp @ Lmpd (sylc p4Q_ctEx anlr anr)
				,(sElim '(n) '(Lsyl store_bankExists (iand (Lsyl anll anl) anr)))))
		# Precondition of the store effect at `E` of the word `X`, and a successor world
		(def F p4_sok64 ((P X E class) (w set) (dummy d f q set)) wff
			#"ir_isSet X /\ ir_isSet E /\ A. f A. q (f = ir_eStore64 -> q = ir_pair X (ir_l3 E fe_hM w) -> ir_effG word_V P f q) /\ E. d p4_st64 w E X d")
		(theorem F pub p4_refSok64 ((M N H Z P E X class) (w set))
			#"p4_matches N H Z w M -> pNat E -> paLT E (p4_lim64 Z) -> ws_w64 Z -> pNat X /\ paLT X word_mod64 -> p4_sok64 P X E w"
			(let*
				((g (lambda (n i) (sUp (+ n 1) (sH 5 i)))) (b (lambda (n p) (sUp n `(Lsyl ,p anr))))
					(sX (lambda (n) `(Lsyl ws_natSet (Lsyl anl ,(g n 5))))) (sE (lambda (n) `(Lsyl ws_natSet ,(g n 2))))
					(ok (lambda (n num ee) (sApp 'p4Q_okMk num (g n 4) (g n 2) (g n 3) ee))))
				(sExps 5
					`(Lmpd (Lsyl p4Q_mtHeap ,(sH 5 1))
						,(sElim '(h m)
							`(iand
								(iand (iand ,(sX 0) ,(sE 0))
									(!! iald f @ !! iald q @ exp @ exp @ !! ir_use x ,(sX 2) @ !! ir_use e ,(sE 3)
										,(sApp '(!! p4Q_effG x e h k) '(Lsyl anr an3l)
											`(sylc ir_eqtr (Lsyl anr anll)
												(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anl))
													(sylc ir_pairEq (Lsyl ir_eqcom anr) (sylc ir_pairEq (Lsyl ir_eqcom ,(b 4 'an3l)) (La1i mEqId)))))
											`(Lmpd (La1i (!! p4Q_num8 k))
												(!! eximd k
													(exp
														(iand anr
															(Lsyl (!! iex m) (iand ,(b 5 'anllr) ,(sApp 'p4Q_read (ok 5 'anr '(Lsyl anr anl)) (b 5 'anlr) (b 5 'anr))))))))
											`(mpbird (Lsyl fer_w64W (Lsyl anr anl)) ,(g 4 5)))))
								(Lmpd (La1i (!! p4Q_num8 k))
									,(sElim '(k)
										`(!! ir_use x ,(sX 1) @ !! ir_use e ,(sE 2) @ Lmpd
											,(sApp '(!! p4Q_stEx e k x d) (b 3 'anllr) (ok 3 (sUp 2 'anr) 'anr) `(mpbird (Lsyl fer_belowEq (Lsyl anr anl)) ,(g 3 5)))
											(!! eximd d @ exp @ Lsyl (!! iex h) @ Lsyl (!! iex e) @ Lsyl (!! iex x) @ iand
												(iand (iand ,(b 4 'an3l) (Lsyl anr anl)) (Lsyl anr anll)) (Lsyl (!! iex k) (iand ,(sUp 3 'anr) anr))))))))))))))

