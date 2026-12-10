# Transpiled from R2.5.1/quote/link.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 quote link)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 quote fixtures) F) R2.5.1/quote/fixtures:)
		(prefix (only (hello R2.5.1 source closure) F) R2.5.1/source/closure:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/link.mm1"))
		(import-unit F R2.5.1/quote/fixtures:F)
		(import-unit F R2.5.1/source/closure:F)
		(theorem F quote_exTail ((bound x set) (P Q wff) (R (wff x)) (h #"P /\ R -> Q")) #"P /\ E. x R -> Q"
			'(imp @ Lcom12 @ !! eex x @ Lcom12 @ exp h))
		(theorem F quote_exTail2 ((bound x y set) (P Q wff) (R (wff x y)) (h #"P /\ R -> Q"))
			#"P /\ E. x E. y R -> Q"
			'(imp @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h))
		(theorem F quote_use4
			((bound x y z u set) (G Q wff) (P (wff x y z u)) (n #"G -> E. x E. y E. z E. u P")
				(h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ !! eex u @ Lcom12 @ exp h))
		(theorem F quote_sliceCong ((A B S K class)) #"A = B -> bytes_slice A S K = bytes_slice B S K"
			(fresh '(out_relCong @ aneq2d @ !! exeqd j @ aneq2d sys_atEq)))
		(theorem F quote_respCong ((A B N R D class))
			#"A = B -> (sys_response A N R D <-> sys_response B N R D)"
			'(aneqd (aneq1d sys_seqEq) (oreq1d @ aneq2d @ Lsyl Teqeq2 quote_sliceCong)))
		(theorem F quote_write1Cong ((s h a n s2 e set) (A B R D class))
			#"A = B -> (sys_write1 s h a n s2 A R D e <-> sys_write1 s h a n s2 B R D e)"
			'(aneqd (aneq1d @ aneqd sys_reqCong quote_respCong) raw_eventCong))
		(theorem F quote_srcWriteCong ((bound x t set) (s h a n tr set) (A B R D class) (K (wff x t)))
			#"A = B -> (src_write s h a n tr A R D x t K <-> src_write s h a n tr B R D x t K)"
			(fresh '(!! exeqd e @ !! exeqd x @ !! exeqd t @ aneq1d @ aneq1d @ aneq1d quote_write1Cong)))
		# hello.yair's memory is R2.3.2-hello's `img_hello` and two-writes' is `img_two` (same balanced literal trees)
		(theorem F pub quote_helloImg () #"lit_data = img_hello"
			'mEqId)
		(theorem F pub quote_swapImg () #"quote_swapData = img_two"
			'mEqId)
		(theorem F quote_helloSpan ((a n set))
			#"a = mz -> n = Tb0 (Tb0 (Tb1 (Tb1 mz))) -> quote_span lit_data a n"
			(fresh
				'(exp @ !! opsUse ks (La1i quote_twelveSet) @ iand
					(Lsyl (!! iex ks) @ iand
						(iand (mpbird (Lsyl quote_seqLen anr) (La1i lit_data_seq))
							(mpbird (Lsyl word_ltCongL anr) (La1i quote_word12)))
						(Lsyl orl @ mEqTrd (Taddeqd anll anlr) @ mEqTrd (La1i quote_add0w12) (Lsyl Teqcom anr)))
					(mpbird (Lsyl quote_fitsCong anlr) (La1i sys_fits12)))))
		# R2.3.2-hello's labelled hello block body with some response
		(def F quote_helloLetsRun ((s h o tr set) (dummy l r set)) wff
			#"E. r E. l lets_hello s h o tr img_hello r l")
		# Gate (R2.5.1b): the quoted hello block denotes R2.3.2-hello's `lets_hello` from its initial world
		(theorem F pub quote_helloIsLets ((s h set) (bound tr o set))
			#"quote_run quote_anyHost mz lit_data quote_helloLets quote_helloBody quote_helloExit s h tr o <-> quote_world lit_data s h /\ quote_helloLetsRun s h o tr"
			(fresh
				(let*
					((req '(imgHelloRequest (mEqTrd an5l (La1i quote_helloImg)) an4lr anllr anlr))
						(sw
							`(mpbid (Lsyl quote_srcWriteCong (sylc raw_requestUnique (Lsyl raw_req anr) ,req))
								anr)) (c2 '(Lsyl anl (Lsyl anl anl))) (dlm `(Lsyl anr (Lsyl anl ,c2)))
						(wa '(Lsyl (bi1i word_Num64) (Lsyl anr (Lsyl anl anl))))
						(wn '(Lsyl (bi1i word_Num64) (Lsyl anr anl))) (wb '(Lsyl (bi1i word_Num1) anrl))
						(reqs
							`(quote_request (Lsyl anl ,dlm) (Lsyl anr ,dlm) (Lsyl anl ,wa) (Lsyl anl ,wn)
								(sylc quote_helloSpan (Lsyl anr ,wa) (Lsyl anr ,wn))))
						(sws
							`(mpbid
								(Lsyl quote_srcWriteCong (sylc raw_requestUnique (Lsyl raw_req anrr) ,reqs))
								anrr)))
					`(ibii
						(Lsyl
							(!! eex d
								(!! eex b (quote_exTail (Lsyl (quote_exTail (Lsyl (quote_exTail2 (iand (Lsyl (!! iex d) (iand an5l an4lr)) (Lsyl (!! iex r) (Lsyl (!! iex l) (Lsyl (!! iex a) (iand (Lsyl (bi2i word_Num64) (iand (Lsyl sys_memZeroWord anllr) anllr)) (Lsyl (!! iex n) (iand (Lsyl (bi2i word_Num64) (iand (lit_belowRep (La1i quote_nat12) (La1i quote_word12) anlr) anlr)) (Lsyl (!! iex b) (iand (Lsyl (bi2i word_Num1) (iand (lit_belowRep (La1i pZeroNat) (La1i word_bound0w1) an3lr) an3lr)) ,sw)))))))))) (bi2i anass))) (bi2i anass)))))
							(bi1i quote_helloRun))
						(!! opsUse d anl
							(!! quote_use2 r l (Lsyl anr anl)
								(Lmpd anr (Lcom12 (!! eex a (Lcom12 (exp (Lsyl (quote_exTail (Lsyl (quote_exTail (Lsyl (bi2i quote_helloRun) (Lsyl (!! iex d) (Lsyl (!! iex b) (iand (iand (iand (Lsyl anl ,dlm) (Lsyl anr ,dlm)) (Lsyl anr ,wb)) (Lsyl (!! iex a) (iand (Lsyl anr ,wa) (Lsyl (!! iex n) (iand (Lsyl anr ,wn) (Lsyl (!! iex r) (Lsyl (!! iex l) ,sws))))))))))) (bi2i anass))) (bi2i anass)))))))))))))
		(theorem F quote_cfgUnique ((pc s t c set)) #"block_config pc s c -> block_config pc t c -> s =s t"
			(fresh
				'(!! eex z @ quote_exTail @ Lcom12 @ !! eex z2 @ Lcom12 @ exp @ Lsyl
					(quote_exTail @ Lsyl anl @ sylc opInject (Lsyl anl @ Lsyl anr anll)
						(mpbid (Lsyl opCongP @ Lsyl anr @ sylc opInject anrr (Lsyl anr @ Lsyl anr anll)) anrl))
					(bi2i anass))))
		(theorem F quote_yExitCong ((o o2 r set)) #"o =s o2 -> (yExit word_V o r <-> yExit word_V o2 r)"
			'(bitrd (oreq1d @ bitrd (oreq1d @ aneq2d block_xCong) (oreq2d @ aneq2d block_xCong))
				(oreq2d @ aneq2d emptyCong)))
		(theorem F quote_memCongS ((s s2 h m set)) #"s =s s2 -> (sys_mem s h m <-> sys_mem s2 h m)"
			(fresh '(!! exeqd g @ !! exeqd t @ aneq1d opCongP)))
		(theorem F quote_reqCongS ((s s2 h a n set) (B class))
			#"s =s s2 -> (sys_request s h a n B <-> sys_request s2 h a n B)"
			(fresh '(aneq2d @ !! exeqd m @ aneq1d quote_memCongS)))
		(theorem F quote_letsHelloSO ((s s2 h o o2 t set) (B R D class))
			#"s =s s2 -> o =s o2 -> (lets_hello s h o t B R D <-> lets_hello s2 h o2 t B R D)"
			(fresh
				'(exp @ !! exeqd z @ aneq2d @ !! exeqd n @ aneq2d @ !! exeqd b @ aneq2d @ !! exeqd e @ !!
					exeqd x @ !! exeqd t1 @ aneqd
					(aneq1d @ aneq1d @ aneq1d @ aneqd (aneq1d @ Lsyl quote_reqCongS anl)
						(La1i @ bith eqid eqid)) (aneq2d @ Lsyl quote_yExitCong anr))))
		# R2.3.2-hello's hello block run (`yRun` of `block_hello`) with some response
		(def F quote_helloBlockRun ((pc h tr c o set) (dummy l r set)) wff
			#"E. r E. l yRun (block_hello pc h tr img_hello r l) c o")
		# Gate (R2.5.1b): from any entry `c` of world `s`, the quoted hello block runs exactly as R2.3.2-hello's `block_hello`
		(theorem F pub quote_helloIsBlock ((pc h set) (bound s c tr o set))
			#"block_config pc s c -> (quote_run quote_anyHost mz lit_data quote_helloLets quote_helloBody quote_helloExit s h tr o <-> quote_world lit_data s h /\ quote_helloBlockRun pc h tr c o)"
			(fresh
				'(bitrd (La1i quote_helloIsLets) @ aneq2d @ ibid
					(exp @ !! quote_use2 r l anr @ !! opsUse z0 (La1i quote_zeroIsSet) @ !! opsUse n0
						(La1i quote_twelveSet) @ Lsyl (!! iex r) @ Lsyl (!! iex l) @ Lmpd
						(mpbid (Lsyl lets_helloEval @ iand (Lsyl anr anl) anr) anllr) @ Lmpd an4l @ Lsyl
						block_helloAt @ iand (Lsyl anr anl) anr)
					(exp @ !! quote_use2 r l anr @ Lsyl (!! iex r) @ Lsyl (!! iex l) @ Lmpd anll @ Lsyl
						(!! block_elim s1 o1 t1 @ exp @ exp @ exp @ exp @ mpbid (Lsyl block_helloIndex anllr)
							(mpbid (sylc quote_letsHelloSO (sylc quote_cfgUnique an4l anr) an3lr) anlr)) anr))))
		# Gate (R2.5.1b): for every admissible response `(r, l)` (full, short, zero or error), the quoted hello block has
		# a run from its initial world whose one event carries exactly that response
		(theorem F pub quote_helloEvery ((s h z n set) (bound r l tr o set))
			#"z = mz -> n = Tb0 (Tb0 (Tb1 (Tb1 mz))) -> quote_world lit_data s h -> sys_response img_hello n r l -> E. tr E. o (quote_run quote_anyHost mz lit_data quote_helloLets quote_helloBody quote_helloExit s h tr o /\ fix_oneTrace tr img_hello r l)"
			(fresh
				(let* ((c1 '(Lsyl anl anl)) (zn `(iand (Lsyl an3l ,c1) (Lsyl anllr ,c1))))
					`(exp
						(exp
							(exp
								(!! opsUse d anlr (Lsyl excom (Lmpd (sylc fix_helloProgress (imgHelloRequest (mEqTrd (Lsyl anl anr) (La1i quote_helloImg)) (Lsyl anr anr) (Lsyl an3l anl) (Lsyl anllr anl)) (Lsyl anr anl)) (!! eximd o (!! eximd tr (exp (iand (Lsyl (bi2i quote_helloIsLets) (iand (Lsyl anlr ,c1) (Lsyl (!! iex r) (Lsyl (!! iex l) (mpbird (Lsyl lets_helloEval ,zn) anr))))) (Lsyl anr (sylc fix_helloInv (Lsyl anl ,zn) anr)))))))))))))))
		(theorem F quote_w0 ((a set)) #"a = mz <-> wNum word_V c64 cz a"
			(fresh '(bicom @ bitr word_Num64 @ bian1a sys_memZeroWord)))
		(theorem F quote_w5 ((a set)) #"a = img_5 <-> wNum word_V c64 img_5 a"
			'(bicom @ bitr word_Num64 @ bian1a @ lit_belowRep (La1i quote_nat5) (La1i quote_word5) Lid))
		(theorem F quote_w1 ((u set)) #"u = c1 <-> wNum word_V c1 c1 u"
			(fresh
				'(bicom @ bitr word_Num1 @ bian1a @ lit_belowRep (La1i @ pSuccNat pZeroNat)
					(La1i word_bound1w1) Lid)))
		(theorem F quote_wNumX ((V N L class) (u b set)) #"u =s b -> (wNum V N L u <-> wNum V N L b)"
			(fresh '(!! exeqd l @ aneq2d @ !! exeqd t @ aneq1d opCongB)))
		(theorem F quote_yXR ((o u b set)) #"u =s b -> (yX o u <-> yX o b)"
			(fresh '(!! exeqd w @ aneq2d @ !! exeqd t @ aneq1d @ bitrd fUpL fUpR)))
		(theorem F quote_exitBit ((o u b t set)) #"u =s b -> (src_exit o u t <-> src_exit o b t)"
			'(aneq2d @ bitrd
				(oreq1d @ bitrd (oreq1d @ aneqd quote_wNumX quote_yXR) (oreq2d @ aneqd quote_wNumX quote_yXR))
				(oreq2d @ aneq1d @ aneqd (noteqd quote_wNumX) (noteqd quote_wNumX))))
		(theorem F quote_oneC1 () #"Tb1 mz = c1"
			(fresh 'Tb10))
		(theorem F quote_exitOne ((o b q set) (bound u set))
			#"b = Tb1 mz -> (E. u (wNum word_V c1 c1 u /\ src_exit o u q) <-> src_exit o b q)"
			(fresh
				'(bitrd (La1i @ exeqi @ aneq1i @ bicom quote_w1)
					(quote_onePtD
						(Lsyl quote_exitBit @ Lsyl (bi1i mSetEq) @ mEqTrd anr @ Lsyl Teqcom @ mEqTrd anl
							(La1i quote_oneC1)) (La1i @ quote_natIsSet @ pSuccNat pZeroNat)))))
		(theorem F quote_srcPull ((bound x t r set) (s h a n tr set) (B R D class) (K (wff x t r)))
			#"src_write s h a n tr B R D x t (E. r K) <-> E. r src_write s h a n tr B R D x t K"
			(fresh
				'(bitr (!! exeqi e @ !! exeqi x @ !! exeqi t @ bicom word_exAn) @ bitr (exeqi @ exeqi excomb)
					@ bitr (exeqi excomb) excomb)))
		(theorem F quote_pull1 ((bound n r set) (N (wff n)) (Y (wff n r)))
			#"E. n (N /\ E. r Y) <-> E. r E. n (N /\ Y)"
			'(bitr (exeqi @ bicom word_exAn) excomb))
		(theorem F quote_pull2 ((bound a n r set) (A (wff a)) (N (wff n)) (Y (wff a n r)))
			#"E. a (A /\ E. n (N /\ E. r Y)) <-> E. r E. a (A /\ E. n (N /\ Y))"
			'(bitr (exeqi @ aneq2i quote_pull1) quote_pull1))
		(theorem F quote_srcKCong
			((P wff) (bound x t set) (s h a n tr set) (B R D class) (K L (wff x t)) (k #"P -> (K <-> L)"))
			#"P -> (src_write s h a n tr B R D x t K <-> src_write s h a n tr B R D x t L)"
			(fresh '(!! exeqd e @ !! exeqd x @ !! exeqd t @ aneq2d k)))
		(theorem F quote_dropEqC ((bound x set) (V class) (P Q wff) (hs #"quote_isSet V"))
			#"E. x (P /\ x = V /\ Q) <-> P /\ Q"
			'(ibii (!! eex x @ iand anll anr)
				(Lmpd (La1i hs) @ !! eximd x @ exp @ iand (iand (Lsyl anl anl) anr) (Lsyl anr anl))))
		(theorem F quote_swapSpanHead ((a n set)) #"a = img_5 -> n = img_5 -> quote_span quote_swapData a n"
			(fresh
				'(exp @ !! opsUse ks (La1i quote_tenSet) @ iand
					(Lsyl (!! iex ks) @ iand
						(iand (mpbird (Lsyl quote_seqLen anr) (La1i quote_swapSeq))
							(mpbird (Lsyl word_ltCongL anr) (La1i quote_word10)))
						(Lsyl orl @ mEqTrd (Taddeqd anll anlr) @ mEqTrd (La1i quote_add5w5) (Lsyl Teqcom anr)))
					(mpbird (Lsyl quote_fitsCong anlr) (La1i quote_fits5)))))
		(theorem F quote_swapSpanTail ((a n set)) #"a = mz -> n = img_5 -> quote_span quote_swapData a n"
			(fresh
				'(exp @ !! opsUse ks (La1i quote_tenSet) @ iand
					(Lsyl (!! iex ks) @ iand
						(iand (mpbird (Lsyl quote_seqLen anr) (La1i quote_swapSeq))
							(mpbird (Lsyl word_ltCongL anr) (La1i quote_word10)))
						(Lsyl orr @ mpbird
							(Lsyl word_ltCongL @ mEqTrd (Taddeqd anll anlr) (La1i quote_add0w5)) @ mpbird
							(Lsyl ordLtCongR anr) (La1i quote_lt5w10)))
					(mpbird (Lsyl quote_fitsCong anlr) (La1i quote_fits5)))))
		(theorem F quote_swapB1
			((bound d set) (P (wff d)) (s h a n set) (hd #"P -> d = quote_swapData")
				(hm #"P -> sys_mem s h d") (ha #"P -> a = img_5") (hn #"P -> n = img_5"))
			#"P -> bytes_slice d a n = img_head"
			(fresh
				'(!! opsUse z0 (La1i quote_zeroIsSet) @ sylc raw_requestUnique
					(quote_request (Lsyl hd anl) (Lsyl hm anl)
						(lit_belowRep (La1i quote_nat5) (La1i quote_word5) (Lsyl ha anl))
						(lit_belowRep (La1i quote_nat5) (La1i quote_word5) (Lsyl hn anl))
						(sylc quote_swapSpanHead (Lsyl ha anl) (Lsyl hn anl)))
					(mpbid
						(lets_req eqidd @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl ha anl)
							(Lsyl Teqcom @ Lsyl hn anl)) @ Lsyl anl @ imgRequests
						(mEqTrd (Lsyl hd anl) (La1i quote_swapImg)) (Lsyl hm anl) anr (Lsyl ha anl)))))
		(theorem F quote_swapB2
			((bound d set) (P (wff d)) (s h a n set) (hd #"P -> d = quote_swapData")
				(hm #"P -> sys_mem s h d") (ha #"P -> a = mz") (hn #"P -> n = img_5"))
			#"P -> bytes_slice d a n = img_tail"
			'(sylc raw_requestUnique
				(quote_request hd hm (Lsyl sys_memZeroWord ha)
					(lit_belowRep (La1i quote_nat5) (La1i quote_word5) hn) (sylc quote_swapSpanTail ha hn))
				(Lsyl anr @ imgRequests (mEqTrd hd (La1i quote_swapImg)) hm ha hn)))
		# R2.3.2-hello's labelled two-writes block body with some responses
		(def F quote_swapLetsRun ((s h o tr set) (dummy l l2 r r2 set)) wff
			#"E. r E. l E. r2 E. l2 lets_two s h o tr img_head r l img_tail r2 l2")
		# Gate (R2.5.1b): the quoted two-writes block denotes R2.3.2-hello's `lets_two` from its initial world
		(theorem F pub quote_swapIsLets ((s h set) (bound tr o set))
			#"quote_run quote_anyHost mz quote_swapData quote_swapLets quote_swapBody quote_swapExit s h tr o <-> quote_world quote_swapData s h /\ quote_swapLetsRun s h o tr"
			(fresh
				(let* ((c3 '(Lsyl anl anl)))
					`(bitr quote_swapRun
						(bitr
							(exeqi
								(exeqi (aneq2a (bitrd (!! exeqd a (bitrd (aneq2da (!! exeqd n (bitrd (aneq2da (!! exeqd r (!! exeqd l (bitrd (bitrd (Lsyl quote_srcWriteCong (quote_swapB1 an4l an3lr anlr anr)) (quote_srcKCong (bitrd (!! exeqd a2 (bitrd (aneq2da (!! exeqd n2 (bitrd (aneq2da (!! exeqd r2 (!! exeqd l2 (bitrd (Lsyl quote_srcWriteCong (quote_swapB2 (Lsyl an4l ,c3) (Lsyl an3lr ,c3) anlr anr)) (quote_srcKCong (bicomd (Lsyl quote_exitOne (Lsyl anllr ,c3)))))))) (La1i (aneq1i quote_w5))))) (La1i (aneq1i quote_w0)))) (La1i (bitr quote_pull2 (exeqi quote_pull2)))))) (La1i (bitr quote_srcPull (exeqi quote_srcPull))))))) (La1i (aneq1i quote_w5))))) (La1i (aneq1i quote_w5)))) (La1i (bitr quote_pull2 (exeqi (bitr quote_pull2 (exeqi (bitr quote_pull2 (exeqi quote_pull2)))))))))))
							(bitr (exeqi (quote_dropEqC quote_oneIsSet)) quote_exAnR))))))
		# Gate (R2.5.1b): for every admissible pair of responses, the quoted two-writes block has a run from its initial
		# world whose two events carry exactly those responses, in order
		(theorem F pub quote_swapEvery ((s h z f u set) (bound r l r2 l2 tr o set))
			#"z = mz -> f = img_5 -> u = c1 -> quote_world quote_swapData s h -> sys_response img_head f r l -> sys_response img_tail f r2 l2 -> E. tr E. o (quote_run quote_anyHost mz quote_swapData quote_swapLets quote_swapBody quote_swapExit s h tr o /\ fix_twoTrace tr img_head r l img_tail r2 l2)"
			(fresh
				(let*
					((c '(Lsyl anl anl)) (zfu `(iand (iand (Lsyl an5l ,c) (Lsyl an4lr ,c)) (Lsyl an3lr ,c))))
					`(exp
						(exp
							(exp
								(exp (exp (!! opsUse d anllr (Lsyl excom (Lmpd (sylc fix_twoProgress (imgRequests (mEqTrd (Lsyl anl anr) (La1i quote_swapImg)) (Lsyl anr anr) (Lsyl an5l anl) (Lsyl an4lr anl)) (iand (Lsyl anlr anl) (Lsyl anr anl))) (!! eximd o (!! eximd tr (exp (iand (Lsyl (bi2i quote_swapIsLets) (iand (Lsyl anllr ,c) (Lsyl (!! iex r) (Lsyl (!! iex l) (Lsyl (!! iex r2) (Lsyl (!! iex l2) (mpbird (Lsyl lets_twoEval ,zfu) anr))))))) (Lsyl anr (sylc fix_twoInv (Lsyl an3lr ,c) anr)))))))))))))))))
		(theorem F quote_srcCongS
			((P wff) (bound x t set) (s s2 h a n tr set) (B R D class) (K L (wff x t)) (hs #"P -> s =s s2")
				(k #"P -> (K <-> L)"))
			#"P -> (src_write s h a n tr B R D x t K <-> src_write s2 h a n tr B R D x t L)"
			(fresh
				'(!! exeqd e @ !! exeqd x @ !! exeqd t @ aneqd
					(aneq1d @ aneq1d @ aneq1d @ aneqd (aneq1d @ Lsyl quote_reqCongS hs)
						(La1i @ bith eqid eqid)) k)))
		(theorem F quote_letsTwoSO ((s s2 h o o2 t set) (B R D C S F class))
			#"s =s s2 -> o =s o2 -> (lets_two s h o t B R D C S F <-> lets_two s2 h o2 t B R D C S F)"
			(fresh
				'(exp @ !! exeqd f @ aneq2d @ !! exeqd n @ aneq2d @ quote_srcCongS anl @ !! exeqd z @ aneq2d @
					!! exeqd k @ aneq2d @ quote_srcCongS anl @ !! exeqd u @ aneq2d @ aneq2d @ Lsyl
					quote_yExitCong anr)))
		# R2.3.2-hello's two-writes block run (`yRun` of `block_two`) with some responses
		(def F quote_swapBlockRun ((pc h tr c o set) (dummy l l2 r r2 set)) wff
			#"E. r E. l E. r2 E. l2 yRun (block_two pc h tr img_head r l img_tail r2 l2) c o")
		# Gate (R2.5.1b): from any entry `c` of world `s`, the quoted two-writes block runs exactly as `block_two`
		(theorem F pub quote_swapIsBlock ((pc h set) (bound s c tr o set))
			#"block_config pc s c -> (quote_run quote_anyHost mz quote_swapData quote_swapLets quote_swapBody quote_swapExit s h tr o <-> quote_world quote_swapData s h /\ quote_swapBlockRun pc h tr c o)"
			(fresh
				'(bitrd (La1i quote_swapIsLets) @ aneq2d @ ibid
					(exp @ !! quote_use4 r l r2 l2 anr @ !! opsUse z0 (La1i quote_zeroIsSet) @ !! opsUse f0
						(La1i quote_fiveSet) @ !! opsUse u0 (La1i @ quote_natIsSet @ pSuccNat pZeroNat) @ Lsyl
						(!! iex r) @ Lsyl (!! iex l) @ Lsyl (!! iex r2) @ Lsyl (!! iex l2) @ Lmpd
						(mpbid (Lsyl lets_twoEval @ iand (iand (Lsyl anr @ Lsyl anl anl) (Lsyl anr anl)) anr)
							(Lsyl anr @ Lsyl anl @ Lsyl anl anl)) @ Lmpd an5l @ Lsyl block_twoAt @ iand
						(iand (Lsyl anr @ Lsyl anl anl) (Lsyl anr anl)) anr)
					(exp @ !! quote_use4 r l r2 l2 anr @ Lsyl (!! iex r) @ Lsyl (!! iex l) @ Lsyl (!! iex r2)
						@ Lsyl (!! iex l2) @ Lmpd anll @ Lsyl
						(!! block_elim s1 o1 t1 @ exp @ exp @ exp @ exp @ mpbid (Lsyl block_twoIndex anllr)
							(mpbid (sylc quote_letsTwoSO (sylc quote_cfgUnique an4l anr) an3lr) anlr)) anr))))
		# A binding added by `quote_let` is a typed literal
		(theorem F quote_letsHead ((G I T V class))
			#"quote_isSet I -> quote_isSet T -> quote_isSet V -> quote_letsOk (quote_let G (quote_bind I T V)) -> quote_typed T V"
			(fresh
				(let*
					((c '(Lsyl anl anl))
						(pi1
							`(Lmpd (mEqTrd (Lsyl Teqcom anrl) (Lsyl anr anl))
								(Lmpd (sylc quote_pairIsSet (Lsyl anllr ,c) (Lsyl anlr ,c)) (Lmpd (Lsyl an3l ,c) (Lmpd (La1i (quote_pairIsSet (! quote_setIsSet t) (! quote_setIsSet v))) (La1i (quote_pairInjC (! quote_setIsSet i))))))))
						(pi2
							`(Lmpd (Lsyl anr ,pi1)
								(Lmpd (Lsyl anlr ,c) (Lmpd (Lsyl anllr ,c) (Lmpd (La1i (! quote_setIsSet v)) (La1i (quote_pairInjC (! quote_setIsSet t)))))))))
					`(exp
						(exp
							(exp
								(!! opsUse b (Lmpd anlr (Lmpd anllr (Lsyl quote_bindSet an3l))) (!! quote_use3 i t v (Lmpd (Lsyl (bi2i quote_letAt) (Lsyl orr anr)) (Lsyl (!! eal b) (Lsyl anl (Lsyl anr anl)))) (mpbid (sylc quote_typedCong (Lsyl anl ,pi2) (Lsyl anr ,pi2)) anrr)))))))))
		# In a one-binding environment, a reference read at type `U` forces `U` to be the binding's type
		(theorem F quote_valOnly ((I T V U J class) (v set))
			#"quote_isSet I -> quote_isSet T -> quote_isSet V -> quote_isSet U -> quote_isSet J -> quote_val (quote_let quote_noLets (quote_bind I T V)) (quote_ref J) U v -> U = T"
			(fresh
				(let*
					((c '(Lsyl anl anl))
						(eq
							'(mEqTrd (Lsyl Teqcom anrl)
								(Lsyl (eor (absurd quote_noLetsAt) Lid) (Lsyl (bi1i quote_letAt) anrr))))
						(pi1
							`(Lsyl anr
								(Lmpd ,eq (Lmpd (sylc quote_pairIsSet (Lsyl an4lr ,c) (Lsyl an3lr ,c)) (Lmpd (Lsyl an5l ,c) (Lmpd (sylc quote_pairIsSet (Lsyl anllr ,c) (La1i (! quote_setIsSet v))) (La1i (quote_pairInjC (! quote_setIsSet i))))))))))
					`(exp
						(exp
							(exp
								(exp (exp (Lmpd (Lsyl anr anr) (eord (exp (Lsyl (absurd quote_zeroNeOne) (Lsyl Teqcom (Lsyl anl (Lmpd anr (Lmpd (La1i (! quote_setIsSet v)) (Lmpd (La1i quote_zeroIsSet) (Lmpd (Lsyl anlr anl) (La1i (quote_pairInjC quote_oneIsSet)))))))))) (Lcom12 (!! eex i (Lcom12 (exp (Lsyl (quote_exTail (Lsyl anl (Lmpd ,pi1 (Lmpd (Lsyl an3lr ,c) (Lmpd (Lsyl an4lr ,c) (Lmpd (La1i (! quote_setIsSet v)) (Lsyl quote_pairInjC (Lsyl anllr ,c)))))))) (bi2i anass))))))))))))))))
		# Rejected: `let len: bit = 1` used as the `(bv 64)` count of `sys_write1(heap, 0, len)`
		(def F quote_badTypeLets () class #"quote_let quote_noLets (quote_bind mz quote_tyBit (Tb1 mz))")
		(def F quote_badTypeWrite () class #"quote_write1 mz (quote_lit mz) (quote_ref mz)")
		(def F quote_badTypeBody () class #"quote_cons quote_badTypeWrite quote_nil")
		(theorem F quote_badTypeStmt ((w set))
			#"w = quote_badTypeWrite -> quote_stmtOk mz lit_data quote_badTypeLets w -> quote_tyWord = quote_tyBit"
			(fresh
				'(exp @ !! quote_use5 hh x y a n anr @ Lmpd
					(mpbid
						(Lsyl quote_valCong @ Lsyl anr @ Lsyl
							(bi1i @ quote_writeEq quote_zeroIsSet quote_lit0Set quote_ref0Set) @ mEqTrd
							(Lsyl Teqcom @ Lsyl an4l anr) anll) (Lsyl anlr anr)) @ La1i @ quote_valOnly
					quote_zeroIsSet quote_oneIsSet quote_oneIsSet quote_wordSet quote_zeroIsSet)))
		(theorem F pub quote_badTypeRejected ()
			#"~ quote_accepted mz lit_data quote_badTypeLets quote_badTypeBody (quote_lit mz)"
			(fresh
				'(mt
					(Lsyl (!! eex w @ imp quote_badTypeStmt)
						(Lsyl
							(quote_listHead (quote_writeSet quote_zeroIsSet quote_lit0Set quote_ref0Set)
								quote_zeroIsSet) anlr)) (mt Teqcom quote_bitNe))))
		# Rejected: `let x: (bv 32) = 0`; only widths 1 and 64 are in the fragment
		(def F quote_badBv32Lets () class
			#"quote_let quote_noLets (quote_bind mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) mz)")
		(theorem F pub quote_badBv32Rejected ()
			#"~ quote_accepted mz lit_data quote_badBv32Lets quote_nil (quote_lit mz)"
			(fresh
				'(mt
					(Lsyl (Lsyl (eor (Lsyl orl anl) (Lsyl orr anl)) anr) @ Lsyl
						(quote_letsHead quote_zeroIsSet (quote_natIsSet quote_nat32) quote_zeroIsSet) anllr)
					(bi2i notor @ iani (mt Teqcom @ lit_lessNe (gd1 pZeroNat) quote_lt1w32)
						(lit_lessNe quote_nat32 quote_lt32w64)))))))
