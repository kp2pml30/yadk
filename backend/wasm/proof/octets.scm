# The bottom's memory within the module's: the module has those octets and others
(define-library (backend wasm proof octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx lib context) mp*)
		(prefix (only (backend wasm proof rel) F) backend/wasm/proof/rel:)
		(prefix (only (backend object proof mem) F) backend/object/proof/mem:)
		(prefix (only (backend wasm proof mem) F) backend/wasm/proof/mem:)
		(prefix (only (backend amd64-bootstrap proof valload) F) backend/amd64-bootstrap/proof/valload:)
		(prefix (only (backend amd64-baseline proof doops) F) backend/amd64-baseline/proof/doops:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/octets"))
		(import-unit F backend/wasm/proof/rel:F)
		(import-unit F backend/object/proof/mem:F)
		(import-unit F backend/wasm/proof/mem:F)
		(import-unit F backend/amd64-bootstrap/proof/valload:F)
		(import-unit F backend/amd64-baseline/proof/doops:F)

		(define (old p) `(Lsyl ,p anl))
		(define (use c p k) `(Lmpd ,p (Lcom12 (!! eex ,c (Lcom12 (exp ,k))))))
		# The module's memory is that of the bottom and the rest
		(def F local bwd_rest((B M class) (dummy i b c set)) class #"relationClass i b (bytes_at B i b /\ ~ E. c bytes_at M i c)")
		(theorem F bwd_restAt ((B M class) (i b set) (bound c set)) #"bytes_at (bwd_rest B M) i b <-> bytes_at B i b /\ ~ E. c bytes_at M i c"
			(named '(!! relationAt x y (exp (aneqd (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)) (noteqd (!! exeqd c (Lsyl edgeL anl))))))))
		(theorem F bwd_memOf ((B M class) (bound i o set)) #"bwd_mem B M -> bytes_at M i o -> bytes_at B i o /\ ~ paLT i u100000"
			(named '(Lsyl (Lsyl (!! eal o) (!! eal i)) (Lsyl anr anr))))
		(theorem F bwd_memOctets ((B M class)) #"bwd_mem B M -> bytes_seq B (w32_len B)" (named '(Lsyl anl anl)))
		(theorem F bwd_atRenamed ((M class) (i set) (bound b c set)) "E. b bytes_at M i b -> E. c bytes_at M i c"
			'(!! eex b (!! xPut c xSetS (mpbird (Lsyl abp_vAtC (Lsyl (bi1i mSetEq) anr)) anl))))
		(theorem F bwd_restNone ((B M class) (i set) (bound b c set)) #"E. b bytes_at (bwd_rest B M) i b -> ~ E. c bytes_at M i c"
			'(!! eex b (Lsyl anr (bi1i (!! bwd_restAt c)))))
		(theorem F bwd_restNo ((B M class) (i set) (bound b c set)) #"E. b bytes_at (bwd_rest B M) i b -> ~ E. b bytes_at M i b"
			'(mtd (!! bwd_restNone b c) (La1i (!! bwd_atRenamed b c))))
		(theorem F bwd_memSplit ((B M class) (bound i b c set)) #"bwd_mem B M -> obl_split B M (bwd_rest B M)"
			`(!! iald i (iand
				(!! iald b (ibid
					(exp (casesda
						(orld (Lmpd anr ,(old `(Lcom12 (!! eex c (Lcom12 (exp (mpbid (Lsyl abp_vAtC (Lmpd ,(old 'anr) (Lmpd (Lsyl anl (Lmpd anr (Lsyl (!! bwd_memOf i c) ,(old 'anl))))
							(Lsyl (!! bytes_unique i c b) (Lsyl bwd_memOctets ,(old 'anl)))))) anr))))))))
						(orrd (mpbird (La1i (!! bwd_restAt c)) (iand (Lsyl anr anl) anr)))))
					(eord (exp (Lsyl anl (Lmpd anr ,(old '(!! bwd_memOf i b)))))(La1i (Lsyl anl (bi1i (!! bwd_restAt c)))))))
				(La1i (ax_mp (sylc absurd (Lsyl (!! bwd_restNo b c) anr) anl) inot)))))

		# -- The bounds

		(theorem F bwd_belowLast ((I J K class)) #"(pNat J /\ I = J) /\ K = ms J -> paLT I K" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F bwd_lastFits ((A J K I N class)) #"((pNat A /\ (pNat J /\ pNat N)) /\ (K = ms J /\ I = pAdd A J)) /\ paLT I N -> ~ paLT N (pAdd A K)" (proof (by lia :cert ((0 1) (1 -1) (2 1)))))
		(theorem F bwd_readFits ((B N A K J class) (bound i j b set))
			#"((bytes_seq B N /\ pNat A) /\ mem_raw_readable B A K) /\ (K = ms J /\ pNat J) -> ~ paLT N (pAdd A K)"
			(lets ((octets (pth 'anl 'anl 'anl)) (nA (pth 'anl 'anl 'anr)) (nJ (pth 'anr 'anr)) (is (pth 'anr 'anl)) (far (λ (p) (old (old p)))))
				`(!! opsUseNat j ,nJ (!! opsUseNat i (sylc pAddNat ,(old nA) ,(old nJ))
					,(use 'b `(Lsyl (!! obl_has j i b) (iand (iand ,(far nA) ,(far (pth 'anl 'anr)))
							(iand (iand ,(old '(Lsyl anl anr)) (Lsyl bwd_belowLast (iand (iand ,(far nJ) ,(old '(Lsyl anr anr))) ,(far is))))
								(mEqTrd (Lsyl Taddeq2 ,(old '(Lsyl anr anr))) (opsSym (Lsyl anr anr))))))
						`(Lsyl bwd_lastFits (iand (iand ,(old (far `(iand ,nA (iand ,nJ (Lsyl seq_nat (Lsyl (bi1i seq_bytes) ,octets)))))) (iand ,(old (far is)) ,(old '(Lsyl anr anr))))
							(Lsyl anr (Lsyl anl (Lmpd anr (Lsyl seq_bound (Lsyl (bi1i seq_bytes) ,(old (far octets))))))))))))))
		(theorem F bwd_oneIs ((K class)) "K = u1 -> K = ms mz" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_sizeOne ((K class)) #"K = u1 -> K = ms mz /\ pNat mz" '(iand bwd_oneIs (La1i pZeroNat)))
		(theorem F bwd_eightIs ((K class)) "K = u8 -> K = ms (Tb1 (Tb1 u1))" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_sizeEight ((K class)) #"K = u8 -> K = ms (Tb1 (Tb1 u1)) /\ pNat (Tb1 (Tb1 u1))" `(iand bwd_eightIs (La1i ,(lia-nat 7))))
		(theorem F bwd_lowNum ((A K N class)) #"((pNat A /\ (pNat N /\ pNat K)) /\ paLT mz K) /\ (~ paLT N (pAdd A K) /\ ~ paLT u100000000 N) -> paLT A u100000000" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F bwd_octetsVec ((B N class)) "bytes_seq B N -> seq_of B N seq_univ"
			'(sylc seq_widen (bi1i seq_bytes) (La1i (!! ax_gen x (La1i seq_univAt)))))
		(theorem F bwd_sizeNat ((K class)) #"mem_raw_size K -> pNat K /\ paLT mz K"
			(let ((at (λ (k) `(iand (mpbird bNatCong (La1i ,(lia-nat k))) (mpbird ordLtCongR (La1i ,(hi-lt 0 k)))))))
				`(eor ,(at 1) ,(at 8))))
		(theorem F bwd_not32 () "~ paLT u40 u20" (proof (by lia :cert ())))
		(theorem F bwd_memHigh ((B M class)) "bwd_mem B M -> ~ paLT u100000000 (w32_len B)" (named `(Lsyl anr ,(pth 'anl 'anr))))
		(define fits #"yb_bits u20 A /\ w32_fits B A K")
		(theorem F bwd_memFits ((B M A K class) (bound i j b c set)) (string-append #"(bwd_mem B M /\ pNat A) /\ (mem_raw_size K /\ mem_raw_readable M A K) -> " fits)
			(lets ((mem (pth 'anl 'anl)) (nA (pth 'anl 'anr)) (size (pth 'anr 'anl)) (octets `(Lsyl bwd_memOctets ,mem)) (nK `(Lsyl anl (Lsyl bwd_sizeNat ,size)))
					(there `(Lmpd ,(pth 'anr 'anr) (Lsyl obl_readable (iand (Lsyl (!! bwd_memSplit i b c) ,mem) ,nA))))
					(case (λ (rule) `(exp (Lsyl (!! bwd_readFits i j b) (iand ,(old `(iand (iand ,octets ,nA) ,there)) (Lsyl ,rule anr))))))
					(high `(Lmpd ,size (eord ,(case 'bwd_sizeOne) ,(case 'bwd_sizeEight)))))
				`(Lmpd ,high (exp (iand
					(iand (La1i (iani (iani ,(lia-nat 32) ,(hi-lt 0 32)) bwd_not32))
						(iand ,(old nA) (mpbird (Lsyl ordLtCongR (La1i w32ex_pow32)) (Lsyl bwd_lowNum (iand
							,(old `(iand (iand ,nA (iand (Lsyl seq_nat (Lsyl bwd_octetsVec ,octets)) ,nK)) (Lsyl anr (Lsyl bwd_sizeNat ,size))))
							(iand anr ,(old `(Lsyl bwd_memHigh ,mem))))))))
					(iand ,(old `(Lsyl bwd_octetsVec ,octets)) (iand (iand ,(old nA) ,(old nK)) anr)))))))

		# -- Load, store and forget

		(theorem F bwd_loadBits ((B A K N S class)) #"ws_isSet S /\ (yb_bits (pMul u8 K) S /\ bytes_slice B A K = mem_raw_le K S) -> w32_loadBits B A K N mz S"
			(named `(!! opsUse x anl (Lsyl (!! iex x) (iand (iand (mpbird (Lsyl xBits (iand ,same anr)) ,(old '(Lsyl anl anr)))
				(mEqTrd ,(old '(Lsyl anr anr)) (Lsyl bwd_leEq (opsSym anr)))) (orld (iand ,same (opsSym anr))))))))
		(theorem F pub bwd_memLoad ((B M A K N class) (s set)) (string-append #"bwd_mem B M /\ (pNat A /\ mem_raw_loadRel M A K s) -> (" fits #") /\ w32_loadBits B A K N mz s")
			(lets ((nA (pth 'anr 'anl)) (load (pth 'anr 'anr)) (window (pth load 'anl)))
				(named `(iand (Lsyl (!! bwd_memFits i j b c) (iand (iand anl ,nA) ,window))
					(Lsyl bwd_loadBits (iand (La1i xSetS)
						(Lsyl anr (mpbird (Lmpd (Lsyl anr ,window) (Lsyl obl_loadIn (iand (Lsyl (!! bwd_memSplit i b c) anl) ,nA))) ,load))))))))

		(theorem F bwd_notLow ((B M class) (bound i b set)) "bwd_mem B M -> E. b bytes_at M i b -> ~ paLT i u100000"
			'(Lcom12 (!! eex b (Lcom12 (exp (Lsyl anr (Lmpd anr (Lsyl (!! bwd_memOf i b) anl))))))))
		(theorem F bwd_pagesC ((B C class) (p set)) "w32_len B = w32_len C -> (w32_memPages B p <-> w32_memPages C p)" (proof (by congr)))
		(theorem F bwd_lenLow ((X Y class)) #"X = Y -> (~ paLT X u100000 /\ ~ paLT u100000000 X <-> ~ paLT Y u100000 /\ ~ paLT u100000000 Y)" (proof (by congr)))
		(theorem F bwd_octetsAre ((B N L class)) "N = L -> (bytes_seq B N <-> bytes_seq B L)" (proof (by congr)))
		# a memory as long, whose octets the bottom's are
		(theorem F bwd_memI ((B M C O class) (bound i o p set))
			#"(bwd_mem B M /\ bytes_seq C (w32_len B)) /\ A. i A. o (bytes_at O i o -> bytes_at C i o /\ ~ paLT i u100000) -> bwd_mem C O"
			(let ((len '(Lsyl ws_lenOf (Lsyl bwd_octetsVec (Lsyl anr anl)))) (mem (pth 'anl 'anl)))
				(named `(iand (iand (mpbird (Lsyl bwd_octetsAre ,len) (Lsyl anr anl)) (mpbird (Lsyl bwd_lenLow ,len) ,(pth mem 'anl 'anr)))
					(iand (mpbird (!! exeqd p (Lsyl bwd_pagesC ,len)) ,(pth mem 'anr 'anl)) anr)))))
		(theorem F pub bwd_memLess ((B M O class) (bound i o set)) #"bwd_mem B M /\ abl_less M O -> bwd_mem B O"
			(named `(Lsyl (!! bwd_memI i o q) (iand (iand anl (Lsyl bwd_memOctets anl))
				(!! iald i (!! iald o (exp (Lmpd (Lmpd anr ,(old '(Lsyl (Lsyl (!! eal o) (!! eal i)) anr))) ,(old '(Lsyl (!! bwd_memOf i o) anl))))))))))
		(theorem F bwd_splitTo ((N M O W class)) "O = M -> (obl_split N O W <-> obl_split N M W)" `(Lsyl congr_obl_split (iand ,same (iand Lid ,same))))
		(theorem F pub bwd_memStore ((B M A K X O class))
			(string-append #"bwd_mem B M /\ (pNat A /\ mem_raw_storeRel M A K X O) -> (" fits #") /\ bwd_mem (seq_write B A (mem_raw_le K X) K) O")
			(lets ((nA (pth 'anr 'anl)) (store (pth 'anr 'anr)) (window (pth store 'anl)) (split '(Lsyl (!! bwd_memSplit i b c) anl)))
				(named `(Lmpd (Lsyl (!! bwd_memFits i j b c) (iand (iand anl ,nA) ,window)) (exp (iand anr (Lsyl (!! bwd_memI i o q) (iand
					(iand ,(old 'anl) (Lsyl bwd_writeSeq (iand (iand ,(old '(Lsyl bwd_memOctets anl)) (Lsyl anr anr)) ,(old (pth store 'anr 'anl 'anr 'anl)))))
					,(old `(!! iald i (!! iald o (exp (iand
						(mpbird (Lsyl anl (Lsyl (!! obl_at i o) ,(old `(mpbird (Lsyl bwd_splitTo ,(pth store 'anr 'anr))
							(Lsyl obl_wrote (iand (iand (iand ,split ,nA) ,(pth window 'anr)) ,same)))))) (Lsyl orl anr))
						(casesda
							(Lmpd (Lmpd anr ,(old `(Lcom12 (!! eex j (Lcom12 (exp (Lsyl (!! obl_has j i o) (iand (iand ,(old (old nA)) ,(old (old (pth window 'anr)))) anr)))))))) (Lsyl (!! bwd_notLow i o) ,(old (old 'anl))))
							(Lmpd (Lsyl (!! iex o) (mpbid (Lmpd ,(old (old store)) (Lsyl abp_atKeep anr)) ,(old 'anr))) (Lsyl (!! bwd_notLow i o) ,(old (old 'anl))))))))))))))))))
	))
