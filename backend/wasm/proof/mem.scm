# The memory: loading and storing within its bounds is the only step
(define-library (backend wasm proof mem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example hi_program) hi-unary)
		(only (backend object proof tac) up at pth pS dis named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof vars) F) backend/wasm/proof/vars:)
		(prefix (only (backend wasm proof dec) F) backend/wasm/proof/dec:)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/mem"))
		(import-unit F backend/wasm/proof/vars:F)
		(import-unit F backend/wasm/proof/dec:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		(define F (congr-lemmas F '((w32_loadRun 5 #t) (w32_storeRun 6 #t) (w32_memLimits 3 #t) (w32_limitsOk 2 #t) (w32_loadWidth 3 #t)
			(w32_accessWidth 2 #t) (w32_loadBits 6 #t) (w32_fits 3 #t))))
		(define (curried f . ps) (fold (λ (f p) `(Lmpd ,p ,f)) `(Lsyl ,f ,(car ps)) (cdr ps)))

		(def F bwd_machine ((M B T H class) (dummy a h set)) wff
			#"(E. a E. h (w32_memLimits M a h /\ w32_limitsOk a h) /\ bytes_seq B (w32_len B)) /\ (ws_isSet T /\ ws_isSet H)")

		# -- Vectors

		(theorem F bwd_leEq ((K X Y class)) #"X = Y -> mem_raw_le K X = mem_raw_le K Y" (proof (by congr)))
		(theorem F bwd_leSeq ((K Y class)) #"pNat K /\ pNat Y -> bytes_seq (mem_raw_le K Y) K"
			`(!! opsUseNat y anr (Lsyl xLeSeq (iand (iand ,(pth 'anl 'anl) ,first) ,rest))))
		(theorem F bwd_gap ((A B class) (bound d set)) #"(pNat A /\ pNat B) /\ ~ paLT B A -> E. d (finiteNat d /\ pAdd A d = B)"
			`(Lmpd (sylc word_compare ,(pth 'anl 'anr) ,(pth 'anl 'anl)) (eord (exp anr) (exp (sylc absurd ,(pth 'anl 'anr) anr)))))
		(theorem F pub bwd_writeSeq ((B A K Y class)) #"(bytes_seq B (w32_len B) /\ w32_fits B A K) /\ pNat Y -> bytes_seq (seq_write B A (mem_raw_le K Y) K) (w32_len B)"
			(lets ((octets (pth 'anl 'anl)) (nat-a (pth 'anl 'anr 'anr 'anl 'anl)) (nat-k (pth 'anl 'anr 'anr 'anl 'anr)) (old (λ (p) `(Lsyl ,p anl)))
					(seq (λ (p) `(Lsyl (bi1i seq_bytes) ,p))))
				`(!! opsUse d (Lsyl (!! bwd_gap d) (iand (iand (sylc pAddNat ,nat-a ,nat-k) (Lsyl seq_nat ,(pth 'anl 'anr 'anl))) ,(pth 'anl 'anr 'anr 'anr)))
					(Lsyl (bi2i seq_bytes) ,(curried 'seq_writeSeq (old (seq octets)) (old (seq `(Lsyl bwd_leSeq (iand ,nat-k anr)))) (old nat-a)
						`(Lsyl indNatCv ,first) rest)))))
		(theorem F bwd_dropTwoI ((X Y K N class) (hy #"ws_isSet Y")) #"seq_of K N seq_univ -> seq_drop (seq_cons X (seq_cons Y K)) (ms (ms mz)) = K"
			(named `(opsSym (ws_extR Lid (La1i bytes_cleanRel) (!! iald i (!! iald b (seq_guardIff
				(exp (Lsyl anl (Lsyl anl (sylc seq_bound anl anr)))) (La1i (Lsyl anl (bi1i (!! seq_dropAt j))))
				(exp (!! opsUse m (La1i successorExists) (!! opsUse n (La1i successorExists) (bicomd (bitrd
					(sylc seq_dropIndex (Lsyl anlr anl)
						(mEqTrd (DaddS1 (La1i (pSuccNat pZeroNat)) (Lsyl indNatCv (Lsyl anlr anl)))
							(mEqTrd (Tsuceqd (Dadd11 (Lsyl indNatCv (Lsyl anlr anl)))) (mEqTrd (Tsuceqd (opsSym (Lsyl mSuccBridge anlr))) (opsSym (Lsyl mSuccBridge anr))))))
					(bitrd
						(Lmpd (Lsyl mSuccBridge anr) (sylc ws_consTail (Lsyl (ws_consSeq (ws_univ hy)) an3l) (sylc finiteStep (Lsyl anlr anl) anlr)))
						(Lmpd (Lsyl mSuccBridge anlr) (sylc ws_consTail an3l (Lsyl anlr anl))))))))))))))))
		(theorem F bwd_dropTwo ((X K N class) (y set)) #"seq_of K N seq_univ -> seq_drop (seq_cons X (seq_cons y K)) u2 = K"
			`(mEqTrd (La1i (w32ex_dropEq mEqId (Teqcom ,(hi-unary 2)))) (bwd_dropTwoI ws_setSet)))
		(theorem F bwd_dropEq ((A B X V class)) #"A = B -> seq_drop (seq_cons X (seq_cons A V)) u2 = seq_drop (seq_cons X (seq_cons B V)) u2" (proof (by congr)))
		(theorem F bwd_popTwo((X N Y V class)) #"w32_vec V /\ yb_bits N Y -> seq_drop (seq_cons X (seq_cons (w32_val N Y) V)) u2 = V"
			`(!! opsUse y (Lsyl bwd_valSet anr) (mEqTrd (Lsyl bwd_dropEq (opsSym anr)) (Lsyl bwd_dropTwo ,(pth 'anl 'anl)))))
		(theorem F bwd_loadIs ((B A K N Z class)) #"w32_loadBits B A K N mz Z -> yb_bits (pMul u8 K) Z /\ bytes_slice B A K = mem_raw_le K Z"
			(alone (ex '(x) `(Lsyl
				,(alts
					`(iand (mpbird (Lsyl xBits (iand ,same ,rest)) ,(pth 'anl 'anr 'anl)) (mEqTrd ,(pth 'anl 'anr 'anr) (opsSym (Lsyl bwd_leEq ,rest))))
					`(sylc absurd (La1i ,(tag-ne 'mz 'u1)) ,first))
				(iand (iand anl (iand ,(item 'anr 0 3) ,(item 'anr 1 3))) ,(item 'anr 2 3))))))
		(theorem F bwd_loadOne ((B A K N X Y class)) #"pNat K /\ (w32_loadBits B A K N mz X /\ w32_loadBits B A K N mz Y) -> X = Y"
			(let ((x `(Lsyl bwd_loadIs ,first)) (y `(Lsyl bwd_loadIs ,rest)))
				(curried 'abpD_leInj 'anl (pth x 'anl) (pth y 'anl) `(mEqTrd (opsSym ,(pth x 'anr)) ,(pth y 'anr)))))

		# -- Tuples

		(define (tuple-eq . es) (let ((r (reverse es))) (fold (λ (t e) `(sylc xPairEq ,e ,t)) (car r) (cdr r))))
		# from the equality E of the tuples with the parts LS and RS, in sets, those of the parts
		(define (parts-eq e ls rs)
			(if (null? (cdr ls)) (list e)
				(let ((both `(xInjD ,(car ls) ,(apply pS (cdr ls)) ,(car rs) ,(apply pS (cdr rs)) ,e)))
					(cons `(Lsyl anl ,both) (parts-eq `(Lsyl anr ,both) (cdr ls) (cdr rs))))))
		(define (nth l i) (if (= i 0) (car l) (nth (cdr l) (- i 1))))
		(define N1 (set-of 'u1))
		(theorem F bwd_ldInj ((n k o m l s p a set)) #"w32_load n k mz o mz = w32_load m l s p a -> (n = m /\ k = l) /\ (mz = s /\ o = p)"
			(let ((es (parts-eq 'Lid (list N1 Z V V Z V Z) (list N1 Z V V V V V))))
				`(iand (iand ,(nth es 2) ,(nth es 3)) (iand ,(nth es 4) ,(nth es 5)))))
		(theorem F bwd_stInj ((n k o m l p a set)) #"w32_storeInt n k o mz = w32_storeInt m l p a -> (n = m /\ k = l) /\ o = p"
			(let ((es (parts-eq 'Lid (list N1 N1 V V V Z) (list N1 N1 V V V V))))
				`(iand (iand ,(nth es 2) ,(nth es 3)) ,(nth es 4))))
		(theorem F bwd_storeEq ((A B C D E X class)) #"A = B /\ (C = D /\ E = X) -> w32_store A C E = w32_store B D X"
			(tuple-eq 'anl first rest))
		(theorem F bwd_storeInj ((B T H class) (m j q set))
			#"(ws_isSet B /\ (ws_isSet T /\ ws_isSet H)) /\ w32_store B T H = w32_store m j q -> m = B /\ (j = T /\ q = H)"
			(lets ((es (parts-eq `(mEqTrd ,(tuple-eq (at 3 1) (at 3 2) 'anr) (Lsyl anr ,(up 3))) (list V V V) (list V V V)))
					(is (λ (i) `(mEqTrd (opsSym ,(nth es i)) ,(at 3 (+ i 1))))))
				`(!! opsUse b ,(pth 'anl 'anl) (!! opsUse t (Lsyl ,(pth 'anl 'anr 'anl) anl) (!! opsUse h (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2))
					(iand ,(is 0) (iand ,(is 1) ,(is 2))))))))
		(theorem F bwd_storeSet ((B T H class)) #"ws_isSet B /\ (ws_isSet T /\ ws_isSet H) -> ws_isSet (w32_store B T H)"
			`(!! opsUse b anl (!! opsUse t (Lsyl ,first anl) (!! opsUse h (Lsyl ,rest ,(up 2)) (!! opsUse s (La1i ,(pS V V V)) (Lsyl (!! iex s)
				(mEqTrd anr ,(tuple-eq (at 4 1) (at 4 2) (at 4 3)))))))))

		# -- An access: what it does to the octets and the operands, and that it does nothing else

		(def F local bwd_memOp ((O class) (dummy y set)) wff #"E. y (O = pr u1 (pr mz y) \/ O = pr u1 (pr u1 y))")
		(def F local bwd_memRun ((O B V E C W class)) wff #"C = B /\ w32_loadRun O B V E W \/ w32_storeRun O B V E C W")
		(define F (congr-lemmas F '((bwd_memRun 6 #t))))
		(def F local bwd_mem1 ((O B V C W class) (dummy e c w set)) wff
			(string-append #"(bwd_memOp O /\ (ws_isSet C /\ ws_isSet W)) /\ (bwd_memRun O B V mz C W /\ "
				#"A. e A. c A. w (bwd_memRun O B V e c w -> e = mz /\ (c = C /\ w = W)))"))
		(theorem F bwd_memOne ((O B V C W class) (bound e c w set)) #"bwd_mem1 O B V C W -> bwd_memRun O B V e c w -> e = mz /\ (c = C /\ w = W)"
			`(Lsyl (Lsyl (Lsyl (!! eal w) (!! eal c)) (!! eal e)) ,rest))
		(theorem F bwd_memFam ((O class)) #"bwd_memOp O -> bwd_fam u1 O"
			(let ((is (λ (s) `(Lsyl (bwd_famI (xSetP ,(set-of s) ,V)) (iand (opsSym anr) ,same)))))
				(alone (ex '(y) (alts (is 'mz) (is 'u1))))))
		(theorem F bwd_memNot ((O T Y class) (Q wff) (t #"xSet T") (y #"xSet Y") (l #"~ mz = T") (s #"~ u1 = T"))
			#"bwd_memOp O -> O = pr u1 (pr T Y) -> Q"
			(let ((is (λ (s ne) `(xTag ,(set-of s) t ,ne ,same (Lsyl anr (xInjD ,N1 (xSetP ,(set-of s) ,V) ,N1 (xSetP t y) (mEqTrd (opsSym anr) anl)))))))
				`(exp (Lsyl ,(ex '(z) (alts (is 'mz 'l) (is 'u1 's))) (iand anr anl)))))
		(define (other fact o t) `(sylc (bwd_memNot ,(set-of t) ,Z ,(tag-ne 'mz t) ,(tag-ne 'u1 t)) ,fact ,o))
		(theorem F bwd_octetsEq ((A B class)) #"A = B -> (bytes_seq A (w32_len A) <-> bytes_seq B (w32_len B))" (proof (by congr)))
		(theorem F bwd_machineIs ((M B T H class)) #"bwd_machine M B T H -> bytes_seq B (w32_len B) /\ (ws_isSet T /\ ws_isSet H)"
			(named `(iand ,(pth 'anl 'anr) anr)))
		(theorem F bwd_memIs ((O B V C W class)) #"bwd_mem1 O B V C W -> (bwd_memOp O /\ (ws_isSet C /\ ws_isSet W)) /\ bwd_memRun O B V mz C W"
			(named `(iand anl ,first)))
		# in the context (the state /\ the machine) /\ the access
		(define machine `(Lsyl bwd_machineIs ,(pth 'anl 'anr)))
		(define access '(Lsyl bwd_memIs anr))
		(define octets-set `(Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) ,(pth machine 'anl))))
		(define (store-sets b) `(iand ,b ,(pth machine 'anr)))
		(theorem F bwd_memHappens ((M S O K B T H V L R Q C W class) (a0 h0 set))
			(string-append #"((bwd_on S O K (w32_store B T H) V L R Q /\ bwd_machine M B T H) /\ bwd_mem1 O B V C W) /\ (w32_memLimits M a0 h0 /\ w32_limitsOk a0 h0) -> "
				#"w32_memoryStep M S mz (w32_run (w32_store C T H) K W L R Q)")
			(lets ((h (λ (p d) `(Lsyl (Lsyl ,p anl) ,(up d)))) (put (λ (x p d k) `(!! bwd_putD ,x ,(h p d) ,k))) (eq (λ (i) (at 14 i))))
				(named (fetched (pth 'anl 'anl 'anl) (λ (fetch)
					(put 'm octets-set 7 `(!! xPut a ,V (!! xPut h ,V ,(put 'j (pth machine 'anr 'anl) 10 (put 'q (pth machine 'anr 'anr) 11
						(put 'c (pth access 'anl 'anr 'anl) 12 (put 'w (pth access 'anl 'anr 'anr) 13 `(iand (iand (iand (iand (iand (iand
							(Lsyl ,fetch ,(up 7))
							(mEqTrd ,(eq 2) (opsSym (Lsyl bwd_storeEq ,(eqs (eq 8) (eq 11) (eq 12))))))
							(mpbird (Lsyl congr_w32_memLimits ,(eqs same (eq 9) (eq 10))) (Lsyl ,first ,(up 14))))
							(mpbird (Lsyl congr_w32_limitsOk ,(eqs (eq 9) (eq 10))) (Lsyl ,rest ,(up 14))))
							(mpbird (Lsyl bwd_octetsEq ,(eq 8)) ,(h (pth machine 'anl) 14)))
							,(dis 0 5 `(mpbird (Lsyl congr_bwd_memRun ,(eqs (eq 1) (eq 8) (eq 4) same (eq 13) (eq 14))) ,(h (pth access 'anr) 14))))
							(orld (iand ,same (opsSym (Lsyl congr_w32_run ,(eqs `(Lsyl bwd_storeEq ,(eqs (eq 13) (eq 11) (eq 12))) (eq 3) (eq 14) (eq 5) (eq 6) (eq 7)))))))))))))))))))
		(theorem F bwd_onlyMem ((M S O K B T H V L R Q C W class))
			#"(bwd_on S O K (w32_store B T H) V L R Q /\ bwd_machine M B T H) /\ bwd_mem1 O B V C W -> bwd_only M S (w32_run (w32_store C T H) K W L R Q)"
			(lets ((on (pth 'anl 'anl)) (base (pth 'anl 'anl 'anl)) (the-op `(Lsyl ,(pth access 'anl 'anl) ,base))
					(fetch `(sylc bwd_onFetch ,(pth 'anl on) ,(item 'anr 0 7)))
					(is (λ (d steps) (apply pth (cons (pth (up d) 'anl 'anr) steps))))
					(by (λ (p) `(mEqTrd (opsSym ,(is 1 '(anl anl))) ,p)))
					(store (λ (d) (pth (up d) 'anr 'anl)))
					(state (λ (d) (pth (up d) 'anl 'anl)))
					(one `(Lmpd (mpbid (Lsyl congr_bwd_memRun ,(eqs (is 1 '(anl anl)) (pth (store 1) 'anl) (is 1 '(anr anl anl anr)) same same same)) anr)
						(Lsyl bwd_memOne ,(pth base 'anr))))
					(new (pth 'anl 'anr)))
				(named `(iand
					(iand (Lsyl bwd_runSet (iand (iand (iand (Lsyl bwd_storeSet ,(store-sets (pth access 'anl 'anr 'anl))) ,(on-code on)) (iand ,(pth access 'anl 'anr 'anr) ,(on-locals on)))
							(iand ,(on-labels on) ,(on-calls on))))
						(iand (mpbird (Lsyl (noteqd bwd_eqNe) ,(pth on 'anl)) (La1i bwd_runNe))
							,(dis 1 9 `(Lsyl ,(ex '(a0 h0) 'bwd_memHappens) (iand Lid ,(pth 'anl 'anr 'anl 'anl))))))
					(!! iald e (!! iald t (exp (Lsyl
						,(ex '(i g k v l b r m a h j q c w) `(Lsyl
							(Lsyl
								,(alts
									`(iand ,(pth new 'anl) (mEqTrd ,rest (Lsyl congr_w32_run ,(eqs
										`(Lsyl bwd_storeEq ,(eqs (pth new 'anr 'anl) (pth (store 2) 'anr 'anl) (pth (store 2) 'anr 'anr)))
										(is 2 '(anl anr)) (pth new 'anr 'anr) (is 2 '(anr anl anr anl)) (is 2 '(anr anl anr anr)) (is 2 '(anr anr))))))
									`(sylc absurd (La1i (xPairNe ,(set-of 'u2))) (mEqTrd (opsSym ,first) ,(pth new 'anl))))
								(iand (iand anl
									,(alts one (other the-op (by first) 'u4) (other the-op (by first) '(ms u4)) (other the-op (by first) 'u2) (other the-op (by (item 'anr 0 3)) '(ms u2))))
									,(pth 'anl 'anr 'anr)))
							(iand (iand (iand anl ,fetch) (iand
								(Lsyl bwd_storeInj (iand (Lsyl ,(store-sets octets-set) anl) (mEqTrd (opsSym ,(pth fetch 'anr 'anl 'anl 'anl)) ,(item 'anr 1 7))))
								,(item 'anr 6 7))) ,(item 'anr 5 7))))
						(iand anl (Lmpd anr (Lsyl bwd_onMemory (iand ,(pth 'anl on) (Lsyl bwd_memFam (Lsyl ,(pth access 'anl 'anl) anl))))))))))))))

		# -- The 2 accesses

		(theorem F bwd_pushTo ((N X V K Y U class)) #"(N = K /\ X = Y) /\ V = U -> seq_cons (w32_val N X) V = seq_cons (w32_val K Y) U" (proof (by congr)))
		(theorem F bwd_writeEq ((B A K Y C L Z class)) #"A = C /\ (K = L /\ Y = Z) -> seq_write B A (mem_raw_le K Y) K = seq_write B C (mem_raw_le L Z) L" (proof (by congr)))
		(define (nat-in bits) `(Lsyl ws_natSet ,(pth bits 'anr 'anl)))
		# in the context of both: the vector below the operands, the widths and the numbers
		(define below (pth 'anl 'anl))
		(define widths (pth 'anr 'anl 'anl 'anl))
		(define value-bits (pth 'anr 'anl 'anl 'anr))
		(define offset-bits (pth 'anr 'anl 'anr 'anl))
		(define base-bits (pth 'anr 'anl 'anr 'anr))
		(define address `(iand ,below (iand (La1i (orl mEqId)) ,base-bits)))
		(define sum-set `(Lsyl ws_natSet (sylc pAddNat ,(pth base-bits 'anr 'anl) ,(pth offset-bits 'anr 'anl))))
		(define (reversed e) `(opsSym ,e))

		(theorem F bwd_loadMem ((B V X Z class) (n k o set))
			(string-append #"(w32_vec V /\ ws_isSet B) /\ (((w32_loadWidth n k mz /\ yb_bits n Z) /\ (yb_bits u20 o /\ yb_bits u20 X)) /\ "
				#"(w32_fits B (pAdd X o) k /\ w32_loadBits B (pAdd X o) k n mz Z)) -> "
				#"bwd_mem1 (bwd_ld n k o) B (seq_cons (w32_val u20 X) V) B (seq_cons (w32_val n Z) V)")
			(lets ((fits (pth 'anr 'anr 'anl)) (loaded (pth 'anr 'anr 'anr)) (top `(Lsyl bwd_numTop ,address)) (popped `(Lsyl w32ex_dropCons ,below))
					(old (λ (d p) `(Lsyl ,p ,(up d)))) (eq (λ (i) (at 7 i)))
					# what an access with other names has
					(inj `(Lsyl bwd_ldInj ,(item 'anr 0 6)))
					(base `(Lsyl anr (Lsyl bwd_numAtOne (iand ,(old 2 `(Lsyl bwd_pushVec ,address)) (iand ,(item 'anr 3 6) ,(old 2 top))))))
					(is (λ (steps) (apply pth (cons (pth 'anl 'anr 'anl) steps)))) (address-is (pth 'anl 'anr 'anr)))
				(named `(iand
					(iand (!! xPut y ,(pS V V Z V Z) (orld ,(tuple-eq same same '(opsSym anr))))
						(iand ,(pth 'anl 'anr) (Lsyl ws_seqSet (Lsyl bwd_pushVec (iand ,below (iand ,(pth widths 'anl 'anl) ,value-bits))))))
					(iand
						(orld (iand ,same (!! xPut n1 ,V (!! xPut k1 ,V (!! xPut s1 ,Z (!! xPut o1 ,V (!! xPut a1 ,Z
							(!! bwd_putD x1 ,(old 5 (nat-in base-bits)) (!! bwd_putD d1 ,(old 6 sum-set) (iand (iand (iand (iand (iand
								,(apply tuple-eq (append (list same same) (map reversed (map eq '(1 2 3 4 5)))))
								(mpbird (Lsyl congr_w32_loadWidth ,(eqs (eq 1) (eq 2) (eq 3))) ,(old 7 widths)))
								(mpbird (Lsyl xBits (iand ,same ,(eq 4))) ,(old 7 offset-bits)))
								(mpbird (Lsyl congr_w32_numAt ,(eqs same same same (eq 6))) ,(old 7 top)))
								(mEqTrd ,(eq 7) (opsSym (sylc pAddEq ,(eq 6) ,(eq 4)))))
								(orld (iand (mpbird (Lsyl congr_w32_fits ,(eqs same (eq 7) (eq 2))) ,(old 7 fits))
									(!! bwd_putD z1 ,(old 7 (nat-in value-bits)) (iand
										(iand (mpbird (Lsyl congr_w32_loadBits ,(eqs same (at 8 7) (at 8 2) (at 8 1) (at 8 3) (at 8 8))) ,(old 8 loaded)) ,same)
										(Lsyl bwd_pushTo (iand (iand (opsSym ,(at 8 1)) (opsSym ,(at 8 8))) ,(old 8 (reversed popped))))))))))))))))))
						(!! iald e (!! iald c (!! iald w (exp ,(alts
							`(Lsyl ,(ex '(n1 k1 s1 o1 a1 x1 d1) `(Lsyl
									,(alts
										(into rest (ex '(z1) (lets ((lid (λ (p) (pth 'anl 'anl 'anl p)))
												(value `(Lsyl bwd_loadOne (iand ,(lid (pth fits 'anr 'anl 'anr)) (iand
													(mpbid (Lsyl congr_w32_loadBits ,(eqs same address-is (reversed (is '(anl anr))) (reversed (is '(anl anl))) (reversed (is '(anr anl))) same)) ,(item 'anr 0 3))
													,(lid loaded))))))
											`(iand ,(item 'anr 1 3) (iand ,(pth 'anl 'anl 'anr)
												(mEqTrd ,(item 'anr 2 3) (Lsyl bwd_pushTo (iand (iand ,(reversed (is '(anl anl))) ,value) ,(lid popped)))))))))
										`(sylc absurd ,first (mpbird (Lsyl congr_w32_fits ,(eqs same address-is (reversed (is '(anl anr))))) ,(pth 'anl 'anl 'anl fits))))
									(iand (iand anl (iand ,inj (mEqTrd ,(item 'anr 4 6) (sylc pAddEq ,base (opsSym ,(pth inj 'anr 'anr)))))) ,(item 'anr 5 6))))
								(iand (iand anl ,first) ,rest))
							(ex '(n1 k1 o1 a1 x1 y1 d1) (tag-clash 'u1 same 'mz (pS V V Z V Z) (item 'anr 0 7) 'u1 (pS V V V V)))))))))))))

		(theorem F bwd_storeMem ((B V X Y class) (n k o set))
			(string-append #"(w32_vec V /\ bytes_seq B (w32_len B)) /\ (((w32_accessWidth n k /\ yb_bits n Y) /\ (yb_bits u20 o /\ yb_bits u20 X)) /\ w32_fits B (pAdd X o) k) -> "
				#"bwd_mem1 (bwd_st n k o) B (seq_cons (w32_val n Y) (seq_cons (w32_val u20 X) V)) (seq_write B (pAdd X o) (mem_raw_le k Y) k) V")
			(lets ((fits rest) (next `(iand ,(pth widths 'anl) ,value-bits)) (lower `(Lsyl bwd_pushVec ,address))
					(top `(Lsyl bwd_numTop (iand ,lower ,next))) (second `(Lsyl bwd_numNext ,address)) (operands `(Lsyl bwd_pushVec (iand ,lower ,next)))
					(popped `(Lsyl bwd_popTwo (iand ,below ,base-bits)))
					(old (λ (d p) `(Lsyl ,p ,(up d)))) (eq (λ (i) (at 7 i)))
					(inj `(Lsyl bwd_stInj ,(item 'anr 0 7)))
					(same-width `(opsSym ,(pth inj 'anl 'anl)))
					(one-of (λ (i p) `(Lsyl anr (Lsyl bwd_numAtOne (iand ,(old 1 operands) (iand ,(item 'anr i 7) ,(old 1 p)))))))
					(is (λ (steps) (apply pth (cons (pth 'anl 'anr 'anl) steps)))) (address-is (pth 'anl 'anr 'anr 'anr)) (value-is (pth 'anl 'anr 'anr 'anl)))
				(named `(iand
					(iand (!! xPut y ,(pS V V V Z) (orrd ,(tuple-eq same same '(opsSym anr))))
						(iand (Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) (Lsyl bwd_writeSeq (iand (iand ,(pth 'anl 'anr) ,fits) ,(pth value-bits 'anr 'anl))))) (Lsyl ws_seqSet ,below)))
					(iand
						(orrd (!! xPut n1 ,V (!! xPut k1 ,V (!! xPut o1 ,V (!! xPut a1 ,Z
							(!! bwd_putD x1 ,(old 4 (nat-in base-bits)) (!! bwd_putD y1 ,(old 5 (nat-in value-bits)) (!! bwd_putD d1 ,(old 6 sum-set) (iand (iand (iand (iand (iand (iand
								,(apply tuple-eq (append (list same same) (map reversed (map eq '(1 2 3 4)))))
								(mpbird (Lsyl congr_w32_accessWidth ,(eqs (eq 1) (eq 2))) ,(old 7 widths)))
								(mpbird (Lsyl xBits (iand ,same ,(eq 3))) ,(old 7 offset-bits)))
								(mpbird (Lsyl congr_w32_numAt ,(eqs same same (eq 1) (eq 6))) ,(old 7 top)))
								(mpbird (Lsyl congr_w32_numAt ,(eqs same same same (eq 5))) ,(old 7 second)))
								(mEqTrd ,(eq 7) (opsSym (sylc pAddEq ,(eq 5) ,(eq 3)))))
								(orld (iand (iand (iand (mpbird (Lsyl congr_w32_fits ,(eqs same (eq 7) (eq 2))) ,(old 7 fits)) ,same)
									(Lsyl bwd_writeEq (iand (opsSym ,(eq 7)) (iand (opsSym ,(eq 2)) (opsSym ,(eq 6)))))) ,(old 7 (reversed popped)))))))))))))
						(!! iald e (!! iald c (!! iald w (exp ,(alts
							(into rest (ex '(n1 k1 s1 o1 a1 x1 d1) (tag-clash 'u1 same 'u1 (pS V V V Z) (item 'anr 0 6) 'mz (pS V V V V V))))
							(ex '(n1 k1 o1 a1 x1 y1 d1) `(Lsyl
								,(alts
									`(iand ,(item 'anr 1 4) (iand
										(mEqTrd ,(item 'anr 2 4) (Lsyl bwd_writeEq (iand ,address-is (iand ,(reversed (is '(anl anr))) ,value-is))))
										(mEqTrd ,(item 'anr 3 4) ,(pth 'anl 'anl popped))))
									`(sylc absurd ,first (mpbird (Lsyl congr_w32_fits ,(eqs same address-is (reversed (is '(anl anr))))) ,(pth 'anl 'anl fits))))
								(iand (iand anl (iand ,inj (iand ,(one-of 3 top) (mEqTrd ,(item 'anr 5 7) (sylc pAddEq ,(one-of 4 second) (opsSym ,(pth inj 'anr)))))))
									,(item 'anr 6 7))))))))))))))

		# The same for classes: the widths and the offset are sets by the facts about them
		(define all-three #"n = N /\ (k = K /\ o = O) -> ")
		(theorem F bwd_loadPre ((N K O B X Z class) (n k o set))
			(string-append all-three #"(((w32_loadWidth n k mz /\ yb_bits n Z) /\ (yb_bits u20 o /\ yb_bits u20 X)) /\ "
				#"(w32_fits B (pAdd X o) k /\ w32_loadBits B (pAdd X o) k n mz Z) <-> ((w32_loadWidth N K mz /\ yb_bits N Z) /\ (yb_bits u20 O /\ yb_bits u20 X)) /\ "
				#"(w32_fits B (pAdd X O) K /\ w32_loadBits B (pAdd X O) K N mz Z))") (proof (by congr)))
		(theorem F bwd_loadGen ((N K O B V U Z class) (n k o set))
			(string-append all-three #"(bwd_mem1 (bwd_ld n k o) B V B (seq_cons (w32_val n Z) U) <-> bwd_mem1 (bwd_ld N K O) B V B (seq_cons (w32_val N Z) U))") (proof (by congr)))
		(theorem F bwd_storePre ((N K O B X Y class) (n k o set))
			(string-append all-three #"(((w32_accessWidth n k /\ yb_bits n Y) /\ (yb_bits u20 o /\ yb_bits u20 X)) /\ w32_fits B (pAdd X o) k <-> "
				#"((w32_accessWidth N K /\ yb_bits N Y) /\ (yb_bits u20 O /\ yb_bits u20 X)) /\ w32_fits B (pAdd X O) K)") (proof (by congr)))
		(theorem F bwd_storeGen ((N K O B X Y U W class) (n k o set))
			(string-append all-three #"(bwd_mem1 (bwd_st n k o) B (seq_cons (w32_val n Y) U) (seq_write B (pAdd X o) (mem_raw_le k Y) k) W <-> "
				#"bwd_mem1 (bwd_st N K O) B (seq_cons (w32_val N Y) U) (seq_write B (pAdd X O) (mem_raw_le K Y) K) W)") (proof (by congr)))
		(define (general fits octets gen mem pre)
			(let ((all `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))
				`(!! opsUse n (Lsyl ws_natSet ,(pth value-bits 'anl 'anl 'anl)) (!! opsUse k (Lsyl (Lsyl ws_natSet ,(pth fits 'anr 'anl 'anr)) anl)
					(!! opsUse o (Lsyl ,(nat-in offset-bits) ,(up 2)) (Lsyl bwd_onlyMem (iand (Lsyl ,(pth 'anl 'anl) ,(up 3))
						(mpbid (Lsyl ,gen ,all) (Lsyl ,mem (iand (Lsyl (iand ,(pth 'anl 'anr) ,octets) ,(up 3)) (mpbird (Lsyl ,pre ,all) (Lsyl anr ,(up 3)))))))))))))
		(define octets (pth `(Lsyl bwd_machineIs ,(pth 'anl 'anl 'anr)) 'anl))
		(theorem F pub bwd_onlyLoad ((M S N K O C B T H V L R Q X Z class))
			(string-append #"((bwd_on S (bwd_ld N K O) C (w32_store B T H) (seq_cons (w32_val u20 X) V) L R Q /\ bwd_machine M B T H) /\ w32_vec V) /\ "
				#"(((w32_loadWidth N K mz /\ yb_bits N Z) /\ (yb_bits u20 O /\ yb_bits u20 X)) /\ (w32_fits B (pAdd X O) K /\ w32_loadBits B (pAdd X O) K N mz Z)) -> "
				#"bwd_only M S (w32_run (w32_store B T H) C (seq_cons (w32_val N Z) V) L R Q)")
			(general (pth 'anr 'anr 'anl) `(Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) ,octets)) 'bwd_loadGen 'bwd_loadMem 'bwd_loadPre))
		(theorem F pub bwd_onlyStore ((M S N K O C B T H V L R Q X Y class))
			(string-append #"((bwd_on S (bwd_st N K O) C (w32_store B T H) (seq_cons (w32_val N Y) (seq_cons (w32_val u20 X) V)) L R Q /\ bwd_machine M B T H) /\ w32_vec V) /\ "
				#"(((w32_accessWidth N K /\ yb_bits N Y) /\ (yb_bits u20 O /\ yb_bits u20 X)) /\ w32_fits B (pAdd X O) K) -> "
				#"bwd_only M S (w32_run (w32_store (seq_write B (pAdd X O) (mem_raw_le K Y) K) T H) C V L R Q)")
			(general rest octets 'bwd_storeGen 'bwd_storeMem 'bwd_storePre))
	))
