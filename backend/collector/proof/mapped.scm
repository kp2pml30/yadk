# What `mmap` gives as the arena and the memory that only the ghost has
(define-library (backend collector proof mapped)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all sym)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/mapped"))
		(import-unit F backend/collector/proof/state:F)
		(define str string-append)
		(define Z (num 0))
		(define obj (pS V V V V V))
		(define empty (pS (num 7) Z Z Z Z))
		(define (sole p) `(Lsyl (obl_soleAt ,V ,V) ,p))

		# -- The empty object is the only one

		(theorem F cgp_noFills () "cgc_fills mz mz"
			(named `(ax_mp tru (iand ,(all '(i x y) '(exp (Lsyl obl_inNone anr)))
				(!! iald i (ibid (exp (Lsyl (!! eex x obl_inNone) anr)) (exp (Lsyl obl_noWindow anr))))))))
		(theorem F cgp_voidSound () "cgc_sound obl_void"
			(let ((is (λ (p) `(Lsyl anr (Lsyl (obl_soleAt ,V ,V) ,p)))))
				(named `(ax_mp tru (iand
					,(all '(o x y) `(exp (exp (mEqTrd ,(is 'anlr) ,(sym (is 'anr))))))
					,(all '(o x) `(exp ,(put-names '() `((k ,(num 7)) (r ,Z) (b ,Z) (s ,Z) (d ,Z)) (λ (lf eq)
						`(iand (mEqTrd ,(is (at 6 1)) ,(eq #f '(yo_object k r b s d)))
							(iand ,(lf '(cgc_fills s r) '(La1i cgp_noFills))
								,(lf '(iff (= o (mz)) (and (= r (mz)) (= b (mz)))) `(ibid (exp (iand ,same ,same)) (exp (Lsyl ,(fst (sole 'anr)) anl)))))))))))))))
		(theorem F cgp_voidHas ((o set) (bound e set)) "o = mz -> E. e pr o e e. obl_void"
			`(!! xPut e ,empty (mpbird (La1i (obl_setAt ,V ,V)) (orld (iand anl anr)))))
		(theorem F cgp_voidIs ((o set) (bound e set)) "E. e pr o e e. obl_void -> o = mz" `(!! eex e ,(fst (sole 'Lid))))
		(theorem F cgp_voidAddrs () "cgc_addrs obl_void obl_nowhere"
			(named `(ax_mp tru (iand
				(!! xPut e1 ,empty (mpbird (La1i (obl_setAt ,Z ,V)) (orld (iand ,same anr))))
				,(all '(o w) `(ibid
					(exp (iand (mEqTrd ,(fst (sole 'anr)) ,(sym (snd (sole 'anr)))) (Lsyl (!! cgp_voidHas e1) ,(fst (sole 'anr)))))
					(exp ,(let ((null (λ (p) `(Lsyl (!! cgp_voidIs e1) ,(snd p)))))
						`(mpbird (La1i (obl_setAt ,V ,V)) (orld (iand ,(null 'anr) (mEqTrd ,(sym (fst 'anr)) ,(null 'anr)))))))))))))
		(theorem F cgp_voidObj ((v r b s d set) (bound k set) (Q wff)) "cgc_obj obl_void v r b s d -> Q"
			(named `(Lmpd anr (!! opsElim k (exp (sylc absurd (Lsyl anl anl) ,(fst `(Lsyl (obl_soleAt ,V ,obj) anr))))))))
		(theorem F cgp_voidApart ((O P class)) "cgc_apart obl_void O P" (named `(ax_mp tru ,(all '(v r b s d q n) '(exp (Lsyl cgp_voidObj (Lsyl anl anr)))))))
		(theorem F cgp_voidCounts ((E O class)) "cgm_counts E obl_void O O"
			(named `(ax_mp tru (iand ,(all '(v r b s d) '(exp (Lsyl cgp_voidObj anr))) (!! iald i1 (exp (sylc absurd ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr))))))))

		# -- An arena in the memory M, W beside E

		(theorem F cgp_storeIs ((M E W L P G Q class) (hW "xSet W") (hG "xSet G"))
			#"(obl_split M E W /\ obl_under W) /\ (obl_space W P G /\ (pAdd P G = Q /\ ~ paLT u800000000000 Q)) -> obl_store M E obl_void L obl_nowhere P Q"
			(put-names '() '((w1 hW) (k1 hG)) (λ (lf eq)
				(lf '(and (and (obl_split M E w1) (obl_under w1)) (and (obl_heap w1 L (obl_nowhere) (obl_void) P k1) (and (= (pAdd P k1) Q) (not (paLT TOP Q)))))
					'(iand anl (iand (Lsyl obl_voidHeap anrl) anrr))))))
		(def F cgp_arena ((M L C S P Q class) (dummy e set)) wff
			#"E. e (obl_store M e obl_void L obl_nowhere P Q /\ cgm_extra e L C S obl_nowhere obl_void P Q)")
		(theorem F cgp_facts ((L C E class)) #"cgc_low L obl_void C /\ obl_under E -> (cgc_low L obl_void C /\ (cgc_addrs obl_void obl_nowhere /\ cgc_sound obl_void)) /\ obl_under E"
			'(iand (iand anl (La1i (iani cgp_voidAddrs cgp_voidSound))) anr))
		(theorem F pub cgp_noArena ((L C S class) (m set)) #"obl_under m /\ cgc_low L obl_void C -> cgp_arena m L C S mz mz"
			(named `(!! xPut e1 ,V (iand
				(Lsyl (cgp_storeIs ,Z ,Z) (iand
					(iand (mpbird ,(congr 'congr_obl_split same 'anr same) (La1i (ax_mp (ax_mp tru obl_splitNone) obl_splitSym))) (La1i (ax_mp tru obl_noneUnder)))
					(iand (La1i (ax_mp tru obl_noSpace)) (iand (La1i (pAdd0 pZeroNat)) (La1i (ax_mp ,(bkM-nat (expt 2 47)) ordZeroLeast))))))
				(iand (Lsyl cgp_facts (iand (Lsyl anr anl) (mpbird (Lsyl congr_obl_under anr) (Lsyl anl anl))))
					(orld (iand (iand ,same ,same) (La1i cgp_voidApart))))))))

		# -- A memory without a window

		(define cut "(seq_write M A mz K)")
		(define zeros "(seq_write mz A (seq_rep mz K) K)")
		(theorem F cgp_cutAt ((M A K class) (i b set)) (str "bytes_at " cut #" i b <-> ~ seq_win A K i /\ bytes_at M i b")
			(named '(bitr (!! seq_writeAt j) (ibii (eori (!! eex j (Lsyl obl_atNone anr)) Lid) orr))))
		(theorem F cgp_zeroAt ((A K class) (i b set) (bound j set)) (str "bytes_at " zeros #" i b -> E. j ((word_below K j /\ pAdd A j = i) /\ b = mz)")
			`(Lsyl (eori (!! eximi j (iand anl (Lsyl anr (Lsyl (bi1i seq_repAt) anr)))) (Lsyl obl_atNone anr)) (bi1i (!! seq_writeAt j))))
		(theorem F cgp_zeroPut ((A K class) (i b set) (bound j set)) (str #"(word_below K j /\ pAdd A j = i) /\ b = mz -> bytes_at " zeros " i b")
			'(mpbird (La1i (!! seq_writeAt j)) (orld (Lsyl (!! iex j) (iand anl (mpbird (La1i seq_repAt) (iand (Lsyl anl anl) anr)))))))
		(theorem F cgp_winE ((A K class) (i set) (bound j set)) #"seq_win A K i -> E. j (word_below K j /\ pAdd A j = i)" 'Lid)
		(theorem F cgp_atCg ((A B class) (i b set)) "A = B -> (bytes_at A i b <-> bytes_at B i b)" '(:steps (by congr)))
		(theorem F cgp_spaceAt ((M A K class) (bound i b j set)) #"obl_space M A K -> word_below K j /\ pAdd A j = i -> (bytes_at M i b <-> b = mz)"
			`(exp (bitrd (Lsyl bicom (abp_ix ,(fst 'anr) ,(snd 'anr))) (bitrd (Lsyl cgp_atCg (Lsyl (Lsyl anr anr) anl))
				(bitrd (La1i seq_repAt) (ibid (exp ,(snd 'anr)) (exp (iand ,(fst 'anlr) anr))))))))
		(theorem F cgp_cutOut ((M A K class) (i set) (bound b set)) (str "E. b bytes_at " cut " i b -> ~ seq_win A K i") '(!! eex b (Lsyl anl (bi1i cgp_cutAt))))
		(theorem F cgp_zeroIn ((A K class) (i set) (bound b set)) (str "E. b bytes_at " zeros " i b -> seq_win A K i")
			(named '(!! eex b (Lsyl (!! eximi j anl) (!! cgp_zeroAt j)))))
		(theorem F cgp_cutSplit ((M A K class)) (str "obl_space M A K -> obl_split M " cut " " zeros)
			(let ((zero (λ (d in p) `(mpbid ,(mps 'cgp_spaceAt (up d) in) ,p))))
				(named `(!! iald i (iand
					(!! iald b (ibid
						(exp (casesd
							(exp (orrd (Lmpd (Lsyl (!! cgp_winE j) anr) ,(elim '(j) `(Lsyl (!! cgp_zeroPut j) (iand anr ,(zero 3 'anr (at 3 1))))))))
							(exp (orld (mpbird (La1i cgp_cutAt) (iand anr anlr))))))
						(eord (exp (Lsyl anr (Lsyl (bi1i cgp_cutAt) anr)))
							(exp (Lmpd (Lsyl (!! cgp_zeroAt j) anr) ,(elim '(j) `(mpbird ,(mps 'cgp_spaceAt (up 2) (fst 'anr)) ,(snd 'anr))))))))
					(casesd
						(exp (mtd (Lsyl (ax_mp (!! cgp_cutOut b) Lcon2) anr) (La1i anl)))
						(exp (mtd (Lsyl (ax_mp (!! cgp_zeroIn b) con3) anr) (La1i anr)))))))))
		(theorem F cgp_cutUnder ((M A K class)) (str "obl_under M -> obl_under " cut)
			(named '(!! iald i (syl5 (!! eximi b (Lsyl anr (bi1i cgp_cutAt))) (!! eal i)))))
		(theorem F cgp_cutSet ((M A K class) (hM "xSet M")) (str "pNat A -> xSet " cut)
			(named (mps '(!! abp_writeSet j b hM) 'Lid '(La1i (!! ax_gen j (!! ax_gen b obl_atNone))))))
		(theorem F cgp_zeroSet ((A K class)) (str "pNat A -> xSet " zeros)
			(named (mps `(!! abp_writeSet j b ,Z) 'Lid '(La1i (!! ax_gen j (!! ax_gen b (Lsyl obl_natFin
				(mpbird (Lsyl obl_natC (Lsyl anr (bi1i seq_repAt))) (La1i pZeroNat)))))))))

		# with the same octets in a window
		(define slices "bytes_slice U P N = bytes_slice M P N -> ")
		(theorem F cgp_sameRead ((U M P N class)) (str slices "mem_raw_readable M P N -> mem_raw_readable U P N") '(exp (mpbird (Lsyl xSeqC anl) anr)))
		(theorem F cgp_sameSpace ((U M P N class)) (str slices "obl_space M P N -> obl_space U P N")
			'(exp (iand (Lsyl anl anr) (iand (mpbird (Lsyl xSeqC anl) (Lsyl anl (Lsyl anr anr))) (mEqTrd anl (Lsyl anr (Lsyl anr anr)))))))
		(theorem F cgp_sameWord ((U M P X class)) #"bytes_slice U P u8 = bytes_slice M P u8 -> cgc_word M P X -> cgc_word U P X"
			`(exp (iand (iand ,(pth 'anr 'anl 'anl) (mpbird (Lsyl xSeqC anl) ,(pth 'anr 'anl 'anr))) (iand ,(pth 'anr 'anr 'anl) (mEqTrd anl ,(pth 'anr 'anr 'anr))))))

		# -- What `mmap` gives

		(define size "(pAdd u10000 (pMul u2 S))")
		(define nats #"((pNat R /\ pNat S) /\ (pNat G /\ pNat K)) /\ (pNat O /\ (pNat T /\ pNat Q))")
		(define places (str #"(O = pAdd R u10000 /\ (T = pAdd O S /\ Q = pAdd O G)) /\ (pAdd (pAdd G u8) K = S /\ ~ paLT u800000000000 (pAdd R " size "))"))
		(def F cgp_fresh ((R S G K O T Q N class)) wff (str "((" nats #") /\ (" places #")) /\ N = seq_write mz R (seq_rep mz " size ") " size))
		(define (fact-of goal) (str "(" nats #") /\ (" places ") -> " goal))
		(theorem F cgp_f1 ((R S G K O T Q class)) (fact-of "paLT O u1000000000000") (proof (by lia :cert ((0 1) (4 1)))))
		(theorem F cgp_f2 ((R S G K O T Q class)) (fact-of "paLT R u1000000000000") (proof (by lia :cert ((4 1)))))
		(theorem F cgp_f3 ((R S G K O T Q class)) (fact-of (str "~ paLT " size " (pAdd u10000 G)")) (proof (by lia :cert ((3 1)))))
		(theorem F cgp_f4 ((R S G K O T Q class)) (fact-of (str "~ paLT " size " (pAdd mz u10000)")) (proof (by lia :cert ())))
		(theorem F cgp_f5 ((R S G K O T Q class)) (fact-of (str "~ paLT " size " (pAdd mz u8)")) (proof (by lia :cert ())))
		(theorem F cgp_f6 ((R S G K O T Q class)) (fact-of "pAdd R mz = R") (proof (by lia :cert ())))
		(theorem F cgp_f7 ((R S G K O T Q class)) (fact-of (str "~ paLT " size " (pAdd (pAdd u10000 G) u8)")) (proof (by lia :cert ((3 1)))))
		(theorem F cgp_f8 ((R S G K O T Q class)) (fact-of "pAdd R (pAdd u10000 G) = Q") (proof (by lia :cert ((2 -1) (0 -1)))))
		(theorem F cgp_f9 ((R S G K O T Q class)) (fact-of (str "~ paLT " size " (pAdd (pAdd (pAdd u10000 G) u8) K)")) (proof (by lia :cert ((3 1)))))
		(theorem F cgp_f10 ((R S G K O T Q class)) (fact-of "pAdd R (pAdd (pAdd u10000 G) u8) = pAdd Q u8") (proof (by lia :cert ((2 -1) (0 -1)))))
		(theorem F cgp_f11 ((R S G K O T Q class)) (fact-of (str "~ paLT " size " (pAdd (pAdd u10000 S) S)")) (proof (by lia :cert ())))
		(theorem F cgp_f12 ((R S G K O T Q class)) (fact-of "pAdd R (pAdd u10000 S) = T") (proof (by lia :cert ((1 -1) (0 -1)))))
		(theorem F cgp_f13 ((R S G K O T Q class)) (fact-of "~ paLT O (pAdd R u8)") (proof (by lia :cert ((0 -1)))))
		(theorem F cgp_f14 ((R S G K O T Q class)) (fact-of "~ paLT Q (pAdd O G)") (proof (by lia :cert ((2 -1)))))
		(theorem F cgp_f15 ((R S G K O T Q class)) (fact-of "~ paLT (pAdd Q u8) (pAdd R u8)") (proof (by lia :cert ((2 -1) (0 -1)))))
		(theorem F cgp_f16 ((R S G K O T Q class)) (fact-of "~ paLT (pAdd Q u8) (pAdd Q u8)") (proof (by lia :cert ())))
		(theorem F cgp_f17 ((R S G K O T Q class)) (fact-of "~ paLT T (pAdd R u8)") (proof (by lia :cert ((1 -1) (0 -1)))))
		(theorem F cgp_f18 ((R S G K O T Q class)) (fact-of "~ paLT T (pAdd Q u8)") (proof (by lia :cert ((1 -1) (2 1) (3 1)))))
		(theorem F cgp_f19 ((R S G K O T Q class)) (fact-of "~ paLT Q (pAdd R u8)") (proof (by lia :cert ((2 -1) (0 -1)))))
		(theorem F cgp_f20 ((R S G K O T Q class)) (fact-of "~ paLT O (pAdd R u10000)") (proof (by lia :cert ((0 -1)))))
		(theorem F cgp_f21 ((R S G K O T Q class)) (fact-of "~ paLT (pAdd Q u8) (pAdd O G)") (proof (by lia :cert ((2 -1)))))
		(theorem F cgp_f22 ((R S G K O T Q class)) (fact-of "~ paLT T (pAdd O G)") (proof (by lia :cert ((1 -1) (3 1)))))
		(theorem F cgp_f23 ((R S G K O T Q class)) (fact-of "~ paLT u800000000000 Q") (proof (by lia :cert ((2 1) (0 1) (3 1) (4 1)))))
		(theorem F cgp_f24 ((R S G K O T Q class)) (fact-of "~ paLT u800000000000 (pAdd O G)") (proof (by lia :cert ((0 1) (3 1) (4 1)))))
		(theorem F cgp_f25 ((R S G K O T Q class)) (fact-of "~ paLT (pAdd O S) (pAdd Q u8)") (proof (by lia :cert ((2 1) (3 1)))))
		(theorem F cgp_f26 ((R S G K O T Q class)) (fact-of "pAdd (pAdd Q u8) K = pAdd O S") (proof (by lia :cert ((2 1) (3 1)))))
		(define (fact i) `(Lsyl ,(string->symbol (str "cgp_f" (number->string i))) anl))
		(define vars '((R anl anl anl anl anl) (S anl anl anl anl anr) (G anl anl anl anr anl) (K anl anl anl anr anr) (O anl anl anr anl) (T anl anl anr anr anl) (Q anl anl anr anr anr)))
		(define (nat v) (let ((p (cdr (assq v vars)))) (apply pth p)))
		(define (known n) `(La1i ,(bkM-nat n)))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define fresh "cgp_fresh R S G K O T Q N -> ")
		(define given '((R S G K O T Q N class)))
		(define size-nat (add (known 65536) `(sylc pMulNat ,(known 2) ,(nat 'S))))
		(theorem F pub cgp_freshUnder ((R S G K O T Q N class)) (str fresh "obl_under N")
			`(mpbird (Lsyl congr_obl_under anr) (Lsyl obl_windowUnder (iand (iand ,(nat 'R) ,size-nat) ,(pth 'anl 'anr 'anr 'anr)))))
		(theorem F cgp_freshSpace ((R S G K O T Q N class)) (str fresh "obl_space N R " size)
			`(mpbird ,(congr 'congr_obl_space 'anr same same) (Lsyl obl_zeroSpace (iand ,(nat 'R) ,size-nat))))
		(define (window j k below at) (mps 'obl_spaceAt 'cgp_freshSpace `(iand (iand ,j ,k) (iand ,(fact below) ,at))))
		(define page-and-half (add (known 65536) (nat 'G)))
		(theorem F cgp_free ((R S G K O T Q N class)) (str fresh "obl_space N O G") (window (known 65536) (nat 'G) 3 (sym (pth 'anl 'anr 'anl 'anl))))
		(theorem F cgp_front ((R S G K O T Q N class)) (str fresh "obl_space N R u10000") (window (known 0) (known 65536) 4 (fact 6)))
		(theorem F cgp_first8 ((R S G K O T Q N class)) (str fresh "obl_space N R u8") (window (known 0) (known 8) 5 (fact 6)))
		(theorem F cgp_last8 ((R S G K O T Q N class)) (str fresh "obl_space N Q u8") (window page-and-half (known 8) 7 (fact 8)))
		(theorem F cgp_behind ((R S G K O T Q N class)) (str fresh "obl_space N (pAdd Q u8) K") (window (add page-and-half (known 8)) (nat 'K) 9 (fact 10)))
		(theorem F cgp_other ((R S G K O T Q N class)) (str fresh "obl_space N T S") (window (add (known 65536) (nat 'S)) (nat 'S) 11 (fact 12)))

		# -- The 2 stores

		(define (bits v i) `(iand (La1i (ax_mp mEqId orr)) (Lsyl obl_bits88 (Lsyl obl_bits48 (iand ,(nat v) ,(fact i))))))
		(define (read-of p) `(Lsyl (Lsyl anl anr) ,p))
		(theorem F cgp_stores1 ((R S G K O T Q class) (n set) (bound u m w1 w2 set)) #"cgp_fresh R S G K O T Q n -> E. u E. m (mem_raw_storeRel n R u8 O u /\ mem_raw_storeRel u Q u8 R m)"
			(let ((there (λ (p) `(Lsyl ,p anl))) (none '(La1i (ax_mp tru obl_splitNone))))
				`(Lmpd ,(mps '(!! obl_stored u w1) none `(iand ,(nat 'R) ,(read-of 'cgp_first8)) (bits 'O 1)) (!! eximd u (!! opsElim w1 (exp
					(Lmpd ,(mps '(!! obl_stored m w2) none
							`(iand ,(there (nat 'Q)) ,(mps 'abp_readKeep (there (nat 'R)) (pth 'anr 'anl 'anl) (there (read-of 'cgp_last8)))) (there (bits 'R 2)))
						(!! eximd m (!! opsElim w2 (exp (iand ,(pth (at 2 1) 'anl 'anl) ,(pth 'anr 'anl 'anl))))))))))))
		(theorem F pub cgp_stores ((R S G K O T Q class) (n set) (bound u m set)) #"cgp_fresh R S G K O T Q n -> E. u E. m (mem_raw_storeRel n R u8 O u /\ mem_raw_storeRel u Q u8 R m)"
			(named '(!! cgp_stores1 u m w1 w2)))
		(define stores #"cgp_fresh R S G K O T Q N /\ (mem_raw_storeRel N R u8 O U /\ mem_raw_storeRel U Q u8 R M)")
		(define st1 '(Lsyl anl anr))
		(define st2 '(Lsyl anr anr))
		(define (was p) `(Lsyl ,p anl))
		(define (kept p clear1 clear2) (mps 'obl_spaceSet `(iand ,(mps 'obl_spaceSet `(iand ,(was p) ,st1) `(iand ,(was (nat 'R)) ,clear1)) ,st2) `(iand ,(was (nat 'Q)) ,clear2)))
		(define (after i) `(orld ,(was (fact i))))
		(define (before i) `(orrd ,(was (fact i))))
		(theorem F cgp_sFree ((R S G K O T Q N U M class)) (str stores " -> obl_space M O G") (kept 'cgp_free (after 13) (before 14)))
		(theorem F cgp_sBehind ((R S G K O T Q N U M class)) (str stores " -> obl_space M (pAdd Q u8) K") (kept 'cgp_behind (after 15) (after 16)))
		(theorem F cgp_sOther ((R S G K O T Q N U M class)) (str stores " -> obl_space M T S") (kept 'cgp_other (after 17) (after 18)))
		(theorem F cgp_sFront ((R S G K O T Q N U M class)) (str stores " -> mem_raw_readable M R u10000")
			(mps 'abp_readKeep (was (nat 'Q)) st2 (mps 'abp_readKeep (was (nat 'R)) st1 (was (read-of 'cgp_front)))))
		(theorem F cgp_sHalf ((R S G K O T Q N U M class)) (str stores " -> cgc_word M R O")
			(mps 'abp_loadKeep (was (nat 'Q)) (was (nat 'R)) (before 19) st2 (mps 'mem_raw_storeLoad (was (nat 'R)) st1)))
		(theorem F cgp_sStart ((R S G K O T Q N U M class)) (str stores " -> cgc_word M Q R") (mps 'mem_raw_storeLoad (was (nat 'Q)) st2))
		(theorem F cgp_sUnder ((R S G K O T Q N U M class)) (str stores " -> obl_under M")
			(mps 'obl_underStore (mps 'obl_underStore (was 'cgp_freshUnder) `(iand ,(was (nat 'R)) ,st1)) `(iand ,(was (nat 'Q)) ,st2)))

		# -- The memory E of the ghost is what the stores leave, without the free part

		(define (old p) `(Lsyl ,p anl))
		(define (slice b clear) `(mEqTrd ,(congr 'congr_bytes_slice 'anr same same) ,(mps 'abp_sliceKeep (old (was (nat 'O))) (old b) clear)))
		(theorem F cgp_ePage ((R S G K O T Q N U M E class) (hK "xSet K")) (str "(" stores #") /\ E = seq_write M O mz G -> cgm_page E S R O Q T")
			(let ((r (was (nat 'R))) (q (was (nat 'Q))) (q8 (add (was (nat 'Q)) (known 8))) (from (λ (i) `(orld ,(old (was (fact i)))))) (to (λ (i) `(orrd ,(old (was (fact i)))))))
				`(iand (iand ,(mps 'cgp_sameRead (slice r (to 20)) (old 'cgp_sFront))
						(iand ,(mps 'cgp_sameWord (slice r (to 13)) (old 'cgp_sHalf)) ,(mps 'cgp_sameWord (slice q (from 14)) (old 'cgp_sStart))))
					(iand
						,(put-names '() '((n1 hK)) (λ (lf eq) (lf '(and (obl_space E X n1) (= (pAdd X n1) Y))
							`(iand ,(mps 'cgp_sameSpace (slice q8 (from 21)) (old 'cgp_sBehind)) ,(old (was (fact 26)))))))
						,(mps 'cgp_sameSpace (slice (was (nat 'T)) (from 22)) (old 'cgp_sOther))))))
		(theorem F cgp_noWords ((O J class)) #"pNat O -> J = mz -> pAdd O (pMul u8 J) = O" (proof (by lia :cert ((0 8)))))
		(theorem F cgp_halvesAre ((R S G K O T Q N C class)) #"cgp_fresh R S G K O T Q N /\ ~ paLT R C -> cgm_halves C S R O O Q T"
			(named `(iand (iand (iand (iand ,(was (nat 'R)) ,(was (nat 'S))) (iand anr ,(was (pth 'anl 'anr 'anr 'anr)))) (orld (iand ,(was (pth 'anl 'anr 'anl 'anl)) ,(was (pth 'anl 'anr 'anl 'anr 'anl)))))
				(iand (!! xPut j1 ,Z (iand (mpbird (Lsyl obl_natC anr) (La1i pZeroNat)) ,(mps 'cgp_noWords (old (was (nat 'O))) 'anr))) ,(was (fact 25))))))
		(define F (congr-lemmas F '((cgm_halves 7 #t) (cgm_page 6 #t) (cgm_counts 4 #t) (cgc_apart 3 #t))))
		(theorem F cgp_eExtra ((r k o t set) (S G Q N U M E L C class))
			(str #"((cgp_fresh r S G k o t Q N /\ (mem_raw_storeRel N r u8 o U /\ mem_raw_storeRel U Q u8 r M)) /\ E = seq_write M o mz G) /\ (~ paLT r C /\ cgc_low L obl_void C) -> "
				"cgm_extra E L C S obl_nowhere obl_void o Q")
			`(iand (Lsyl cgp_facts (iand anrr (Lsyl (mpbird (Lsyl congr_obl_under anr) (Lsyl (Lsyl cgp_cutUnder cgp_sUnder) anl)) anl)))
				(orrd ,(put-names '() `((b1 ,V) (o1 ,V) (t1 ,V)) (λ (lf eq)
					(lf '(and (and (cgm_halves C S b1 o1 P Q t1) (cgm_page E S b1 o1 Q t1)) (and (cgm_counts E I o1 P) (cgc_apart I o1 P)))
						`(iand (iand (Lsyl cgp_halvesAre (iand (Lsyl anl (Lsyl anl anl)) anrl)) (Lsyl (cgp_ePage ,V) anl)) (La1i (iani cgp_voidCounts cgp_voidApart)))))))))
		(theorem F pub cgp_mapped ((S G Q L C class) (r k o t n u m set) (hG "xSet G"))
			(str #"cgp_fresh r S G k o t Q n /\ (~ paLT r C /\ cgc_low L obl_void C) -> mem_raw_storeRel n r u8 o u /\ mem_raw_storeRel u Q u8 r m -> cgp_arena m L C S o Q")
			(let* ((fresh (fst (up 4))) (all-of `(iand ,fresh ,(at 4 1))) (e-is `(mEqTrd anr ,(at 4 2))) (w-is (at 4 3))
					(window `(iand (Lsyl ,(nat 'O) ,fresh) (Lsyl ,(nat 'G) ,fresh))))
				(named `(exp (!! opsUse e2 (Lsyl (cgp_cutSet ,V) (Lsyl ,(nat 'O) anll)) (!! opsUse w2 (Lsyl (Lsyl cgp_zeroSet ,(nat 'O)) ,(fst (up 2))) (!! xPut e1 ,V (iand
					(Lsyl (cgp_storeIs ,V hG) (iand
						(iand (mpbird ,(congr 'congr_obl_split same e-is w-is) (Lsyl cgp_cutSplit (Lsyl cgp_sFree ,all-of)))
							(mpbird (Lsyl congr_obl_under ,w-is) (Lsyl obl_windowUnder (iand ,window (Lsyl ,(fact 24) ,fresh)))))
						(iand (mpbird ,(congr 'congr_obl_space w-is same same) (Lsyl obl_zeroSpace ,window))
							(iand ,(sym `(Lsyl ,(pth 'anl 'anr 'anl 'anr 'anr) ,fresh)) (Lsyl ,(fact 23) ,fresh)))))
					(Lsyl cgp_eExtra (iand (iand ,all-of ,e-is) ,(snd (up 4))))))))))))
		))
