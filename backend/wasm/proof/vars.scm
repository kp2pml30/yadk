# The locals: reading and writing one is the only step
(define-library (backend wasm proof vars)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth dis named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof nums) F) backend/wasm/proof/nums:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/vars"))
		(import-unit F backend/wasm/proof/nums:F)
		(import-unit F logic/word/lia:F)
		(define F (congr-lemmas F '((w32_localRun 5 #t))))
		(define (curried f . ps) (fold (λ (f p) `(Lmpd ,p ,f)) `(Lsyl ,f ,(car ps)) (cdr ps)))
		(define var '(ms u2))
		(define v-get 'u2)
		(define v-set '(ms u2))

		(theorem F bwd_plusOne ((A class)) #"pNat A -> pAdd A u1 = ms A" (proof (by lia)))
		(theorem F pub bwd_putSeq ((L N J X class)) #"(seq_of L N seq_univ /\ ws_isSet X) /\ (pNat J /\ paLT J N) -> seq_of (w32_put L J X) N seq_univ"
			`(!! opsUse d ,(pth 'anr 'anr) ,(curried 'seq_writeSeq (pth 'anl 'anl 'anl) `(Lsyl w32ex_oneSeq ,(pth 'anl 'anl 'anr)) (pth 'anl 'anr 'anl)
				`(Lsyl indNatCv ,first) `(mEqTrd (sylc pAddEq (Lsyl bwd_plusOne ,(pth 'anl 'anr 'anl)) ,same) ,rest))))

		(theorem F bwd_valSet ((N X class)) #"yb_bits N X -> ws_isSet (w32_val N X)"
			`(!! opsUse n (Lsyl ws_natSet ,(pth 'anl 'anl 'anl)) (!! opsUse x (Lsyl ws_natSet (Lsyl ,(pth 'anr 'anl) anl))
				(!! opsUse v (La1i (xSetP ,V ,V)) (Lsyl (!! iex v) (mEqTrd anr (sylc xPairEq ,(at 3 1) ,(at 3 2))))))))
		(define val-set `(Lsyl bwd_valSet ,rest))
		(theorem F pub bwd_pushVec ((V N X class)) #"w32_vec V /\ (w32_width N /\ yb_bits N X) -> w32_vec (seq_cons (w32_val N X) V)"
			`(Lsyl w32ex_vecOf (sylc ws_consSeq (Lsyl ws_univ ,val-set) anl)))
		(theorem F bwd_headAt ((X S N V class)) #"ws_isSet X /\ seq_of S N V -> w32_hasAt (seq_cons X S) mz X"
			`(!! xPut i ,Z (!! bwd_putD x (Lsyl anl anl) (iand (iand anlr anr) (mpbird (sylc seq_consHead (Lsyl anr ,(up 2)) anlr) anr)))))
		(theorem F pub bwd_numTop ((V N X class)) #"w32_vec V /\ (w32_width N /\ yb_bits N X) -> w32_numAt (seq_cons (w32_val N X) V) mz N X"
			`(iand anr (Lsyl bwd_headAt (iand ,val-set anl))))
		(theorem F bwd_hasIdx ((S I J X class)) #"I = J -> (w32_hasAt S I X <-> w32_hasAt S J X)" (proof (by congr)))
		(theorem F pub bwd_numNext ((V N X K Y class))
			#"w32_vec V /\ (w32_width N /\ yb_bits N X) -> w32_numAt (seq_cons (w32_val K Y) (seq_cons (w32_val N X) V)) u1 N X"
			`(iand anr (Lsyl (bi1i (ax_mp (Teqcom Tb10) bwd_hasIdx)) (sylc w32ex_consTail bwd_pushVec (Lsyl bwd_headAt (iand ,val-set anl))))))

		# A local's instruction: what it does to the operands and the locals, and that it does nothing else
		(def F local bwd_localOp ((O class) (dummy j set)) wff #"E. j (O = w32_localGet j \/ O = w32_localSet j)")
		(def F local bwd_local ((O V L W D class) (dummy w d set)) wff
			#"(bwd_localOp O /\ (ws_isSet W /\ ws_isSet D)) /\ (w32_localRun O V L W D /\ A. w A. d (w32_localRun O V L w d -> w = W /\ d = D))")
		(theorem F bwd_localOne ((O V L W D class) (bound w d set)) #"bwd_local O V L W D -> w32_localRun O V L w d -> w = W /\ d = D"
			`(Lsyl (Lsyl (!! eal d) (!! eal w)) ,rest))
		(theorem F bwd_localFam ((O class)) #"bwd_localOp O -> bwd_fam (Tb1 u1) O"
			(let ((is (λ (s) `(Lsyl (bwd_famV (xSetP ,(set-of s) ,V)) (iand (opsSym anr) ,same)))))
				(alone (ex '(j) (alts (is v-get) (is v-set))))))
		(theorem F bwd_localNot ((O T Y class) (Q wff) (t #"xSet T") (y #"xSet Y") (g #"~ u2 = T") (s #"~ (ms u2) = T"))
			#"bwd_localOp O -> O = pr (ms u2) (pr T Y) -> Q"
			(let ((is (λ (s ne) `(xTag ,(set-of s) t ,ne ,same (Lsyl anr (xInjD ,(set-of var) (xSetP ,(set-of s) ,V) ,(set-of var) (xSetP t y) (mEqTrd (opsSym anr) anl)))))))
				`(exp (Lsyl ,(ex '(j) (alts (is v-get 'g) (is v-set 's))) (iand anr anl)))))
		(define (other fact o t y) `(sylc (bwd_localNot ,(set-of t) ,y ,(tag-ne v-get t) ,(tag-ne v-set t)) ,fact ,o))

		(theorem F bwd_localHappens ((M S O K G V L B R W D class))
			#"bwd_on S O K G V L B R /\ bwd_local O V L W D -> w32_variableStep M S mz (w32_run G K W D B R)"
			(let ((set (λ (d st) `(Lsyl ,(pth 'anr 'anl 'anr st) ,(up d)))))
				(named (fetched 'anl (λ (fetch) `(!! bwd_putD w ,(set 7 'anl) (!! bwd_putD d ,(set 8 'anr) (!! bwd_putD h (Lsyl ,(on-store 'anl) ,(up 9)) (iand
					(iand (iand (Lsyl ,fetch ,(up 3)) ,same) (orld (orrd (iand (mEqTrd anr (opsSym ,(at 10 2)))
						(mpbird (Lsyl congr_w32_localRun ,(eqs (at 10 1) (at 10 4) (at 10 5) (at 10 8) (at 10 9))) (Lsyl ,(pth 'anr 'anr 'anl) ,(up 10)))))))
					(opsSym (Lsyl congr_w32_run ,(eqs 'anr (at 10 3) (at 10 8) (at 10 9) (at 10 6) (at 10 7)))))))))))))
		(theorem F bwd_onlyLocal ((M S O K G V L B R W D class))
			#"bwd_on S O K G V L B R /\ bwd_local O V L W D -> bwd_only M S (w32_run G K W D B R)"
			(lets ((is (λ (steps) (apply pth (cons (pth 'anl 'anl 'anr) steps)))) (what (pth 'anl 'anl 'anl 'anr)) (the-op (pth what 'anl 'anl))
					(by (λ (p) `(mEqTrd (opsSym ,(is '(anl anl))) ,p)))
					(one `(Lmpd (mpbid (Lsyl congr_w32_localRun ,(eqs (is '(anl anl)) (is '(anr anl anl anr)) (is '(anr anl anr anl)) same same)) ,rest)
						(Lsyl bwd_localOne ,what))))
				(named `(iand
					(iand (Lsyl bwd_runSet (iand (iand (iand ,(on-store 'anl) ,(on-code 'anl)) ,(pth 'anr 'anl 'anr)) (iand ,(on-labels 'anl) ,(on-calls 'anl))))
						(iand (mpbird (Lsyl (noteqd bwd_eqNe) ,(pth 'anl 'anl)) (La1i bwd_runNe)) ,(dis 2 9 'bwd_localHappens)))
					(!! iald e (!! iald t (exp (Lsyl
						,(ex '(i h k w m a q w1 d1 h1) `(Lsyl
							,(alts
								(into rest (alts
									(other the-op (by first) 'mz Z)
									(ex '(a1) (other the-op (by first) 'u1 V))))
								`(iand ,(pth 'anl 'anr 'anl) (mEqTrd ,(pth 'anl 'anr 'anr) (Lsyl congr_w32_run ,(eqs `(mEqTrd ,first ,(is '(anr anl anl anl))) (is '(anl anr))
									(pth one 'anl) (pth one 'anr) (is '(anr anl anr anr)) (is '(anr anr))))))
								(into rest (ex '(m2 j2 t2 z2) (into (item 'anr 1 3) (ex '(j3 m3 n3 x3) (into rest (alts
									(other the-op (by (item 'anr 0 3)) '(ms u4) V)
									(other the-op (by (item 'anr 0 3)) '(Tb0 (ms u2)) V))))))))
							(iand (iand (iand anl (sylc bwd_onFetch ,(pth 'anl 'anl) ,(item 'anr 0 4))) (iand ,(item 'anr 1 4) ,(item 'anr 3 4))) ,(item 'anr 2 4))))
						(iand anl (Lmpd anr (Lsyl bwd_onVariable (iand ,(pth 'anl 'anl) (Lsyl bwd_localFam ,(pth 'anl 'anr 'anl 'anl))))))))))))))

		# The 2 instructions
		(theorem F bwd_consEq ((N X K Y V class)) #"N = K /\ X = Y -> seq_cons (w32_val N X) V = seq_cons (w32_val K Y) V" (proof (by congr)))
		(theorem F bwd_putEq ((L I J N X K Y class)) #"I = J /\ (N = K /\ X = Y) -> w32_put L I (w32_val N X) = w32_put L J (w32_val K Y)" (proof (by congr)))
		(theorem F bwd_localEq ((A B V L W D class)) #"A = B -> (bwd_local A V L W D <-> bwd_local B V L W D)" (proof (by congr)))
		(theorem F bwd_setEq ((A B V L W D E class)) #"A = B /\ D = E -> (bwd_local A V L W D <-> bwd_local B V L W E)" (proof (by congr)))
		(define (op-eq e) `(sylc xPairEq ,same (sylc xPairEq ,same ,e)))
		(define (nat-set num . steps) `(Lsyl ws_natSet ,(apply pth (cons num steps))))
		# the local that the instruction names has the number NUM; ARM is the disjunct, behind the names of the local, the width and the value
		(define (local-run nat num arm)
			`(!! xPut j1 ,V (!! bwd_putD n0 (Lsyl ,(nat-set num 'anl 'anr 'anl 'anl 'anl) ,(up 1)) (!! bwd_putD x0 (Lsyl ,(nat-set num 'anl 'anr 'anr 'anl) ,(up 2)) (iand
				(iand (mpbird (Lsyl bNatCong ,(at 3 1)) (Lsyl ,nat ,(up 3))) (mpbird (Lsyl congr_w32_numAt ,(eqs same (at 3 1) (at 3 2) (at 3 3))) (Lsyl ,num ,(up 3)))) ,arm)))))
		(define (local-one . cases) `(!! iald w (!! iald d (exp ,(ex '(j2 n2 x2) `(Lsyl ,(apply alts cases) (iand (iand anl ,first) ,rest)))))))
		(theorem F bwd_getLocal ((V L N X class) (j set))
			#"(w32_vec V /\ w32_vec L) /\ (pNat j /\ w32_numAt L j N X) -> bwd_local (w32_localGet j) V L (seq_cons (w32_val N X) V) L"
			(lets ((vec-v (pth 'anl 'anl)) (vec-l (pth 'anl 'anr)) (old (λ (p) (pth 'anl 'anl p)))
					(same-local (tag-payload var same v-get V (pth 'anr 'anl 'anl) V))
					(one `(Lsyl bwd_numAtOne (iand ,(old vec-l) (iand
						(mpbird (Lsyl congr_w32_numAt ,(eqs same same-local same same)) ,(pth 'anl 'anr 'anr)) ,(old rest))))))
				(named `(iand
					(iand (!! xPut j0 ,V (orld ,(op-eq '(opsSym anr))))
						(iand (Lsyl ws_seqSet (Lsyl bwd_pushVec (iand ,vec-v ,(pth 'anr 'anr 'anl)))) (Lsyl ws_seqSet ,vec-l)))
					(iand
						,(local-run first rest `(orld (iand (iand ,(op-eq `(opsSym ,(at 3 1))) ,same) (opsSym (Lsyl bwd_consEq (iand ,(at 3 2) ,(at 3 3)))))))
						,(local-one
							`(iand (mEqTrd ,rest (Lsyl bwd_consEq ,one)) ,(pth 'anr 'anl 'anr))
							(ex '(y2) (into rest (alts (tag-clash var same v-get V first v-set V) (tag-clash var same v-get V first 'u4 V))))))))))
		(theorem F bwd_setLocal ((V L Q N X Y class) (j set))
			(string-append #"(w32_vec V /\ seq_of L Q seq_univ) /\ (((pNat j /\ paLT j Q) /\ yb_bits N Y) /\ w32_numAt L j N X) -> "
				#"bwd_local (w32_localSet j) (seq_cons (w32_val N Y) V) L V (w32_put L j (w32_val N Y))")
			(lets ((vec-v (pth 'anl 'anl)) (vec-l (pth 'anl 'anr)) (bits (pth 'anr 'anl 'anr)) (val `(iand ,vec-v (iand ,(pth 'anr 'anr 'anl 'anl) ,bits)))
					(top `(Lsyl bwd_numTop ,val)) (popped `(Lsyl w32ex_dropCons ,vec-v)) (old (λ (p) (pth 'anl 'anl 'anl p)))
					(same-local (tag-payload var same v-set V first V))
					(one `(Lsyl bwd_numAtOne (iand ,(old `(Lsyl bwd_pushVec ,val)) (iand ,(pth 'anl 'anr 'anl) ,(old top))))))
				(named `(iand
					(iand (!! xPut j0 ,V (orrd ,(op-eq '(opsSym anr))))
						(iand (Lsyl ws_seqSet ,vec-v) (Lsyl ws_seqSet (Lsyl bwd_putSeq (iand (iand ,vec-l (Lsyl bwd_valSet ,bits)) ,(pth 'anr 'anl 'anl))))))
					(iand
						,(local-run (pth 'anr 'anl 'anl 'anl) rest `(orrd (!! bwd_putD y0 (Lsyl ,(nat-set bits 'anr 'anl) ,(up 3)) (iand
							(iand (mpbird (Lsyl congr_w32_numAt ,(eqs same same (at 4 2) (at 4 4))) (Lsyl ,top ,(up 4)))
								(opsSym (Lsyl bwd_putEq (iand ,(at 4 1) (iand ,(at 4 2) ,(at 4 4))))))
							(orld (iand ,(op-eq `(opsSym ,(at 4 1))) (opsSym (Lsyl ,popped ,(up 4)))))))))
						,(local-one
							(tag-clash var same v-set V (pth 'anr 'anl 'anl) v-get V)
							(ex '(y2) `(Lsyl
								,(alts
									`(iand (mEqTrd ,rest ,(old popped)) (mEqTrd ,(pth 'anl 'anr 'anr) (Lsyl bwd_putEq (iand (opsSym ,same-local) ,one))))
									(tag-clash var same v-set V first 'u4 V))
								(iand (iand anl ,first) ,rest)))))))))

		(define (by-op nat what) `(!! opsUse j (Lsyl ws_natSet ,nat) (Lsyl bwd_onlyLocal (iand ,(pth 'anl 'anl 'anl) ,what))))
		(define (for-j t) `(iand (Lsyl ,(pth 'anl 'anr) anl) ,t))
		(theorem F bwd_natHas ((J L N X class) (j set)) #"j = J -> (pNat j /\ w32_numAt L j N X <-> pNat J /\ w32_numAt L J N X)" (proof (by congr)))
		(theorem F bwd_natIn ((J Q N Y L X class) (j set))
			#"j = J -> (((pNat j /\ paLT j Q) /\ yb_bits N Y) /\ w32_numAt L j N X <-> ((pNat J /\ paLT J Q) /\ yb_bits N Y) /\ w32_numAt L J N X)" (proof (by congr)))
		(theorem F pub bwd_onlyGet ((M S J K G V L B R N X class))
			(string-append #"(bwd_on S (w32_localGet J) K G V L B R /\ (w32_vec V /\ w32_vec L)) /\ (pNat J /\ w32_numAt L J N X) -> "
				#"bwd_only M S (w32_run G K (seq_cons (w32_val N X) V) L B R)")
			(by-op first `(mpbid (Lsyl bwd_localEq ,(op-eq 'anr)) (Lsyl bwd_getLocal ,(for-j `(mpbird (Lsyl bwd_natHas anr) (Lsyl anr anl)))))))
		(theorem F pub bwd_onlySet ((M S J K G V L B R Q N X Y class))
			(string-append #"(bwd_on S (w32_localSet J) K G (seq_cons (w32_val N Y) V) L B R /\ (w32_vec V /\ seq_of L Q seq_univ)) /\ "
				#"(((pNat J /\ paLT J Q) /\ yb_bits N Y) /\ w32_numAt L J N X) -> bwd_only M S (w32_run G K V (w32_put L J (w32_val N Y)) B R)")
			(by-op (pth 'anr 'anl 'anl 'anl) `(mpbid (Lsyl bwd_setEq (iand ,(op-eq 'anr) (Lsyl bwd_putEq (iand anr (iand ,same ,same)))))
				(Lsyl bwd_setLocal ,(for-j `(mpbird (Lsyl bwd_natIn anr) (Lsyl anr anl)))))))
	))
