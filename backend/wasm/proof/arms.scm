# An `if` and the end of its arm: the only steps
(define-library (backend wasm proof arms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS dis named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof vars) F) backend/wasm/proof/vars:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/arms"))
		(import-unit F backend/wasm/proof/vars:F)
		(define F (congr-lemmas F '((w32_enter 10 #t) (w32_takeTyped 3 #t) (w32_i32At 3 #t) (w32_hasAt 3 #t) (w32_typed 2 #t) (w32_cat 2 #f) (seq_cons 2 #f))))
		(define none '(! seq_emptySeq seq_univ))
		(define none-vec `(La1i (ax_mp ,none w32ex_vecOf)))

		# -- Entering without operands

		(theorem F bwd_revNil () #"w32_rev mz = mz" `(mEqTr (ws_revEqN mEqId ws_lenEmpty) (mEqTr (Teqcom (ws_takeAll (seq_revSeq ,none))) ws_takeZero)))
		(theorem F bwd_takeEq ((S N M class)) #"N = M -> seq_take S N = seq_take S M" (proof (by congr)))
		(theorem F bwd_noneTyped () #"w32_typed mz mz"
			(named `(ax_mp tru (!! xPut n ,Z (iand
				(iand (mpbird (Lsyl seq_lenCong anr) (La1i ,none)) (mpbird (Lsyl seq_lenCong anr) (La1i ,none)))
				(!! iald i (!! iald v (!! iald w (La1i (Lsyl (absurd bytes_emptyAt) anl))))))))))
		(theorem F bwd_noneTaken ((V A class)) #"w32_takeTyped V mz A -> A = mz"
			`(mEqTrd ,(pth 'anl 'anr) (La1i (mEqTr (ws_revEq (mEqTr (bwd_takeEq ws_lenEmpty) ws_takeZero)) bwd_revNil))))
		(theorem F bwd_takeNone () #"w32_takeTyped mz mz mz"
			`(iani (iani (iani (mpbir (seq_lenCong ws_lenEmpty) ,none)
				(iani (iani pZeroNat (mpbir (bNatCong ws_lenEmpty) pZeroNat))
					(mpbir (noteqi (word_ltCongL ws_lenEmpty)) (mpbir (noteqi (ordLtCongR (mEqTr (Taddeq2 ws_lenEmpty) (Tadd01 pZeroNat)))) (ordIrrefl pZeroNat)))))
				(Teqcom (mEqTr (ws_revEq (mEqTr (bwd_takeEq ws_lenEmpty) ws_takeZero)) bwd_revNil))) bwd_noneTyped))
		(theorem F bwd_noneRev ((A class)) #"A = mz -> w32_rev A = mz" '(mEqTrd ws_revEq (La1i bwd_revNil)))
		(theorem F bwd_noneLen ((A class)) #"A = mz -> w32_len A = mz" '(mEqTrd ws_lenEq (La1i ws_lenEmpty)))
		(theorem F bwd_dropZero ((S N V class) (h #"seq_of S N V")) #"seq_drop S mz = S"
			'(Teqcom (mEqTr (Teqcom (seq_takeDrop h pZeroNat (seq_nat h) (Tadd01 (seq_nat h)))) (mEqTr
				(ws_catEq ws_takeZero (Teqcom ws_lenEmpty) mEqId) (ws_appEmptyL (seq_dropSeq h pZeroNat (seq_nat h) (Tadd01 (seq_nat h))))))))
		(theorem F bwd_noneDrop ((V P class)) #"V = mz /\ P = mz -> seq_drop V (w32_len P) = mz"
			`(mEqTrd (Lsyl congr_seq_drop (iand anl (Lsyl bwd_noneLen anr))) (La1i (bwd_dropZero ,none))))
		(define (cons-eq x s) `(Lsyl congr_seq_cons (iand ,x ,s)))
		(define (label-eq y k v) (tuple-eq same y same k v))
		(define ends #"(w32_run G C mz L (seq_cons (w32_label (w32_sig mz mz) mz K mz) B) R)")
		(theorem F bwd_enterI ((Y C K V G L B R class))
			(string-append #"Y = w32_sig mz mz /\ V = mz -> w32_enter Y mz C K V G L B R " ends)
			`(!! xPut p ,Z (!! xPut r ,Z (!! xPut a ,Z (iand
				(iand (mEqTrd ,(pth (up 3) 'anl) (opsSym (sylc xPairEq ,(at 3 1) ,(at 3 2))))
					(mpbird (Lsyl congr_w32_takeTyped ,(eqs (pth (up 3) 'anr) (at 3 1) (at 3 3))) (La1i bwd_takeNone)))
				(opsSym (Lsyl congr_w32_run ,(eqs same same `(Lsyl bwd_noneRev ,(at 3 3)) same
					(cons-eq (label-eq (pth (up 3) 'anl) same `(Lsyl bwd_noneDrop (iand ,(pth (up 3) 'anr) ,(at 3 1)))) same) same))))))))
		(theorem F bwd_enterIs ((Y C K V G L B R T class))
			(string-append #"Y = w32_sig mz mz /\ V = mz -> w32_enter Y mz C K V G L B R T -> T = " ends)
			(let ((p-is `(opsSym (Lsyl anl (xInjD ,Z ,Z ,V ,V (mEqTrd (opsSym ,(pth 'anl 'anl)) ,(item 'anr 0 3)))))))
				`(exp ,(ex '(p r a) `(mEqTrd ,rest (Lsyl congr_w32_run ,(eqs same same
					`(Lsyl bwd_noneRev (Lsyl bwd_noneTaken (mpbid (Lsyl congr_w32_takeTyped ,(eqs same p-is same)) ,(item 'anr 1 3))))
					same (cons-eq (label-eq (pth 'anl 'anl) same `(Lsyl bwd_noneDrop (iand ,(pth 'anl 'anr) ,p-is))) same) same)))))))

		# -- The `if`

		(theorem F bwd_i32Top ((V X class)) #"w32_vec V /\ yb_bits u20 X -> w32_i32At (seq_cons (w32_val u20 X) V) mz X"
			`(iand (Lsyl bwd_headAt (iand (Lsyl bwd_valSet anr) anl)) anr))
		(theorem F bwd_i32One ((V X Y class)) #"w32_vec V /\ yb_bits u20 X -> w32_i32At (seq_cons (w32_val u20 X) V) mz Y -> Y = X"
			(let ((val '(iand anl (iand (La1i (orl mEqId)) anr))))
				`(exp (Lsyl anr (Lsyl bwd_numAtOne (iand (Lsyl (Lsyl bwd_pushVec ,val) anl)
					(iand (iand (iand (La1i (orl mEqId)) ,rest) ,first) (Lsyl (Lsyl bwd_numTop ,val) anl))))))))
		(theorem F bwd_onNotEnd ((S O K G V L B R class) (h w m a q set) (Q wff)) #"bwd_on S O K G V L B R -> S = w32_run h mz w m a q -> Q"
			`(!! bwd_onUse g0 c0 v0 l0 b0 r0 (Lsyl bwd_notEnd ,(pth 'anr 'anl))))
		(theorem F bwd_labelSet ((K class)) #"ws_isSet K -> ws_isSet (w32_label (w32_sig mz mz) mz K mz)"
			`(!! opsUse k Lid (!! opsUse s (La1i ,(pS Z (pS Z Z) Z V Z)) (Lsyl (!! iex s) (mEqTrd anr ,(label-eq same (at 2 1) same))))))
		(theorem F bwd_labelsVec ((K B class)) #"ws_isSet K /\ w32_vec B -> w32_vec (seq_cons (w32_label (w32_sig mz mz) mz K mz) B)"
			`(Lsyl w32ex_vecOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl bwd_labelSet anl)) anr)))
		(theorem F bwd_eqSet ((A class) (b set)) #"A = b -> ws_isSet A" `(!! xPut s ,V (mEqTrd anr (opsSym anl))))

		(define N2 (set-of 'u2))
		(define N4 (set-of 'u4))
		(define sig-set (pS Z Z))
		(define fork-pre (string-append #"(bwd_on S (w32_if (w32_sig mz mz) a0 b0) K G (seq_cons (w32_val u20 X) mz) L R Q /\ "
			#"((ws_isSet a0 /\ ws_isSet b0) /\ (yb_bits u20 X /\ w32_vec R))) /\ ((X = mz -> D = b0) /\ (~ X = mz -> D = a0)) -> "))
		(define goes #"(w32_run G D mz L (seq_cons (w32_label (w32_sig mz mz) mz K mz) R) Q)")
		(define on (pth 'anl 'anl))
		(define bits (pth 'anl 'anr 'anr 'anl))
		(define popped `(La1i (ax_mp ,none w32ex_dropCons)))
		(define (popped-by v) `(mEqTrd (Lsyl congr_seq_drop (iand ,v ,same)) ,popped))
		(theorem F bwd_ifGoes ((M S D K G X L R Q class) (a0 b0 set)) (string-append fork-pre #"w32_controlStep M S mz " goes)
			(lets ((put (λ (x i part p) `(!! bwd_putD ,x (Lsyl ,(part on) ,(up i)) ,p))) (eq (λ (i) (at 11 i)))
					(old (λ (e) `(Lsyl ,e anl)))
					(enter (λ (arm is) `(iand anr (mpbird (Lsyl congr_w32_enter
						,(eqs (at 12 8) same `(mEqTrd ,(at 12 arm) (opsSym ,is)) (at 12 7) (popped-by (at 12 2)) (at 12 1) (at 12 3) (at 12 4) (at 12 5) same))
						(Lsyl bwd_enterI (iand ,same ,same)))))))
				(named (put 'g 0 on-store (put 'v 1 on-stack (put 'l 2 on-locals (put 'b 3 on-labels (put 'r 4 on-calls `(orrd ,(put 'i 5 on-op (put 'k 6 on-code
					`(iand (mpbird (Lsyl congr_w32_fetch ,(eqs same (at 7 6) (at 7 1) (at 7 7) (at 7 2) (at 7 3) (at 7 4) (at 7 5))) (Lsyl (Lsyl bwd_onFetchI ,on) ,(up 7)))
						(orrd (iand ,same ,(dis 1 3 `(!! xPut y ,sig-set (!! xPut c ,V ,(dis 2 3 `(!! xPut d ,V
							(!! bwd_putD x (Lsyl ws_natSet (Lsyl ,(pth bits 'anr 'anl) ,(up 10))) (iand
								(iand (mEqTrd ,(eq 6) (opsSym ,(tuple-eq same same (eq 8) (eq 9) (eq 10))))
									(mpbird (Lsyl congr_w32_i32At ,(eqs (eq 2) same (eq 11))) (Lsyl bwd_i32Top (iand ,none-vec (Lsyl ,bits ,(up 11))))))
								(casesd
									(exp (orld ,(enter 10 `(Lmpd (mEqTrd (opsSym ,(at 12 11)) anr) (Lsyl ,(pth 'anr 'anl) ,(up 12))))))
									(exp (orrd ,(enter 9 `(Lmpd (mpbid (Lsyl (noteqd bwd_eqNe) ,(at 12 11)) anr) (Lsyl ,(pth 'anr 'anr) ,(up 12))))))))))))))))))))))))))))
		(theorem F bwd_ifBack ((M S D K G X L R Q class) (a0 b0 e t set)) (string-append fork-pre #"w32_controlStep M S e t -> e = mz /\ t = " goes)
			(lets ((fact (pth 'anl 'anr 'anl 'anl)) (is (λ (steps) (apply pth (cons (pth 'anl 'anr) steps))))
					(clash (λ (p t y) (tag-clash 'u2 fact 'u4 (pS sig-set V V) p t y)))
					# in the case of the `if`, and in those of the operand
					(parts (parts-eq `(mEqTrd (opsSym ,fact) ,(item 'anr 0 3)) (list N2 N4 sig-set V V) (list N2 N4 V V V)))
					(number `(sylc bwd_i32One (iand ,none-vec ,(pth 'anl 'anl bits)) (mpbid (Lsyl congr_w32_i32At ,(eqs (is '(anr anl anl anr)) same same)) ,(item 'anr 1 3))))
					(was (λ (steps) (apply pth (cons (pth 'anl 'anl 'anr) steps)))) (new (pth 'anl 'anr)) (premise (pth 'anl 'anl 'anl 'anr))
					(enter (λ (arm is-arm) `(Lmpd (mpbid (Lsyl congr_w32_enter ,(eqs same same `(mEqTrd (opsSym ,(apply pth (cons new arm))) (opsSym ,is-arm)) (was '(anl anr))
							(popped-by (was '(anr anl anl anr))) (was '(anr anl anl anl)) (was '(anr anl anr anl)) (was '(anr anl anr anr)) (was '(anr anr)) same)) ,rest)
						(Lsyl bwd_enterIs (iand (opsSym ,(pth new 'anl 'anl)) ,same))))))
				(named `(exp ,(ex '(g v l b r) (alts
					`(sylc bwd_onNotEnd ,(pth 'anl on) ,(item 'anr 0 3))
					(ex '(i k) `(Lsyl
						,(alts
							(clash first 'mz Z)
							`(iand ,first ,(into rest (alts
								(clash first 'u1 Z)
								(ex '(y c) (alts
									(clash first 'u2 (pS V V))
									(clash first '(ms u2) (pS V V))
									(ex '(d x) `(Lsyl
										,(alts
											(enter '(anl anr anr) `(Lmpd (mEqTrd (opsSym ,(pth new 'anr)) ,first) ,(pth premise 'anl)))
											(enter '(anl anr anl) `(Lmpd (mpbid (Lsyl (noteqd bwd_eqNe) ,(pth new 'anr)) ,first) ,(pth premise 'anr))))
										(iand (iand anl (iand (iand ,(nth parts 2) (iand ,(nth parts 3) ,(nth parts 4))) ,number)) ,rest)))))
								(ex '(d) (alts
									(clash first '(ms u4) V)
									(ex '(x) (into rest (alts
										(clash first '(Tb0 (ms u2)) V)
										(ex '(j y) (clash (item 'anr 0 3) '(Tb1 (ms u2)) (pS V V))))))))))))
						(iand (iand anl (sylc bwd_onFetch ,(pth 'anl on) ,first)) ,rest)))))))))
		(theorem F bwd_ifOnly ((M S D K G X L R Q class) (a0 b0 set)) (string-append fork-pre #"bwd_only M S " goes)
			(lets ((arm-set `(casesd (exp (Lsyl bwd_eqSet (Lmpd anr ,(pth 'anl 'anr 'anl)))) (exp (Lsyl bwd_eqSet (Lmpd anr ,(pth 'anl 'anr 'anr))))))
					(labels `(Lsyl ws_seqSet (Lsyl bwd_labelsVec (iand ,(on-code on) ,(pth 'anl 'anr 'anr 'anr)))))
					(what (pS N4 sig-set V V)))
				(named `(iand
					(iand (Lsyl bwd_runSet (iand (iand (iand ,(on-store on) ,arm-set) (iand (La1i ,Z) ,(on-locals on))) (iand ,labels ,(on-calls on))))
						(iand (mpbird (Lsyl (noteqd bwd_eqNe) ,(pth on 'anl)) (La1i bwd_runNe)) ,(dis 3 9 'bwd_ifGoes)))
					(!! iald e (!! iald t (exp (sylc bwd_ifBack anl (Lmpd anr (Lsyl bwd_onControl (iand
						(iand ,(pth 'anl on) (La1i (ax_mp (iani mEqId mEqId) (bwd_famI ,what)))) (inotda ,(tag-clash 'u2 same 'u4 (pS sig-set V V) 'anr 'u8 Z)))))))))))))
		(theorem F bwd_ifSame ((S A B D K G X L R Q class) (a0 b0 set))
			(string-append #"a0 = A /\ b0 = B -> ((bwd_on S (w32_if (w32_sig mz mz) a0 b0) K G (seq_cons (w32_val u20 X) mz) L R Q /\ "
				#"((ws_isSet a0 /\ ws_isSet b0) /\ (yb_bits u20 X /\ w32_vec R))) /\ ((X = mz -> D = b0) /\ (~ X = mz -> D = a0)) <-> "
				#"(bwd_on S (w32_if (w32_sig mz mz) A B) K G (seq_cons (w32_val u20 X) mz) L R Q /\ "
				#"((ws_isSet A /\ ws_isSet B) /\ (yb_bits u20 X /\ w32_vec R))) /\ ((X = mz -> D = B) /\ (~ X = mz -> D = A)))") (proof (by congr)))
		(theorem F pub bwd_onlyIf ((M S A B D K G X L R Q class))
			(string-append #"(bwd_on S (w32_if (w32_sig mz mz) A B) K G (seq_cons (w32_val u20 X) mz) L R Q /\ "
				#"((ws_isSet A /\ ws_isSet B) /\ (yb_bits u20 X /\ w32_vec R))) /\ ((X = mz -> D = B) /\ (~ X = mz -> D = A)) -> bwd_only M S " goes)
			`(!! opsUse a0 ,(pth 'anl 'anr 'anl 'anl) (!! opsUse b0 (Lsyl ,(pth 'anl 'anr 'anl 'anr) anl)
				(Lsyl bwd_ifOnly (mpbird (Lsyl bwd_ifSame (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))

		# -- The end of an arm

		(theorem F bwd_topLabel ((B X C class)) #"(ws_isSet X /\ w32_vec C) /\ B = seq_cons X C -> w32_vec B /\ w32_hasAt B mz X"
			`(iand (Lsyl w32ex_vecOf (mpbird (Lsyl seq_ofCong anr) (sylc ws_consSeq (Lsyl ws_univ ,(pth 'anl 'anl)) ,(pth 'anl 'anr))))
				(mpbird (Lsyl congr_w32_hasAt ,(eqs 'anr same same)) (Lsyl (Lsyl bwd_headAt (iand anl anr)) anl))))
		# the state has no code and no operands, and a label before the others, D
		(define end-pre #"(S = w32_run g c v l b r /\ (c = mz /\ v = mz)) /\ (w32_vec d /\ b = seq_cons (w32_label (w32_sig mz mz) mz k mz) d) -> ")
		(define state (pth 'anl 'anl))
		(define label-set (pS Z sig-set Z V Z))
		(define top `(Lsyl bwd_topLabel (iand (iand (La1i ,label-set) ,first) ,rest)))
		(define no-more `(La1i (ax_mp ,none ws_appEmptyL)))
		(define (dropped b vec) `(mEqTrd (Lsyl congr_seq_drop (iand ,b ,same)) (Lsyl w32ex_dropCons ,vec)))
		(theorem F bwd_leaveGoes ((M S class) (g c v l b r d k set)) (string-append end-pre #"w32_controlStep M S mz (w32_run g k mz l d r)")
			(lets ((eq (λ (i) (at 10 i))) (old (λ (p) `(Lsyl ,p ,(up 10)))) (v-none `(mEqTrd ,(eq 2) ,(old (pth 'anl 'anr 'anr)))) (b-is `(mEqTrd ,(eq 4) ,(old rest))))
				(named `(!! xPut g1 ,V (!! xPut v1 ,V (!! xPut l1 ,V (!! xPut b1 ,V (!! xPut r1 ,V (orld (iand
					(iand (mEqTrd (Lsyl ,state ,(up 5)) (Lsyl congr_w32_run ,(eqs `(opsSym ,(at 5 1)) (pth (up 5) 'anl 'anr 'anl) `(opsSym ,(at 5 2)) `(opsSym ,(at 5 3)) `(opsSym ,(at 5 4)) `(opsSym ,(at 5 5))))) ,same)
					(!! xPut p1 ,Z (!! xPut z1 ,Z (!! xPut y1 ,Z (!! xPut k1 ,V (!! xPut w1 ,Z (iand (iand (iand
						(mpbird (Lsyl congr_w32_hasAt ,(eqs (eq 4) same (tuple-eq same `(sylc xPairEq ,(eq 6) ,(eq 7)) (eq 8) (eq 9) (eq 10)))) ,(old (pth top 'anr)))
						(mpbird (Lsyl seq_ofCong ,v-none) (mpbird (Lsyl seq_lenCong (Lsyl bwd_noneLen ,(eq 7))) (La1i ,none))))
						(mpbird (Lsyl congr_w32_typed (iand (Lsyl bwd_noneRev ,v-none) ,(eq 7))) (La1i bwd_noneTyped)))
						(opsSym (Lsyl congr_w32_run ,(eqs (eq 1) (eq 9) `(mEqTrd (Lsyl congr_w32_cat (iand ,v-none ,(eq 10))) ,no-more) (eq 3) (dropped b-is (old first)) (eq 5))))))))))))))))))))
		# no family steps from there but control
		(define no-code #"S = w32_run g c v l b r /\ c = mz -> ")
		(define (no-fetch p) `(sylc absurd (Lsyl bwd_fetchNil anl) ,p))
		(theorem F bwd_endNumeric ((M S E T class) (g c v l b r set) (Q wff)) (string-append no-code #"w32_numericStep M S E T -> Q")
			(named `(exp ,(ex '(i1 g1 k1 v1 l1 b1 r1) (no-fetch first)))))
		(theorem F bwd_endMemory ((M S E T class) (g c v l b r set) (Q wff)) (string-append no-code #"w32_memoryStep M S E T -> Q")
			(named `(exp ,(ex '(i1 g1 k1 v1 l1 b1 r1 m1 a1 h1 j1 t1 c1 w1) (no-fetch (item 'anr 0 7))))))
		(theorem F bwd_endVariable ((M S E T class) (g c v l b r set) (Q wff)) (string-append no-code #"w32_variableStep M S E T -> Q")
			(named `(exp ,(ex '(i1 g1 k1 v1 l1 b1 r1 w1 d1 h1) (no-fetch (item 'anr 0 4))))))
		(theorem F bwd_endCall ((M S E T class) (g c v l b r set) (Q wff)) (string-append no-code #"w32_callStep M S E T -> Q")
			(named `(exp ,(ex '(o1 g1 k1 v1 l1 b1 r1 h1) (no-fetch first)))))
		(define sets (list Z V V V V V V))
		(define (no-end p) `(sylc absurd (Lsyl bwd_fetchNil (iand ,(pth 'anl state) ,(pth 'anl 'anl 'anr 'anl))) ,p))
		(theorem F bwd_endReturn ((M S E T class) (g c v l b r d k set) (Q wff)) (string-append end-pre #"w32_returnStep M S E T -> Q")
			# the state has the labels of a function that has ended
			(lets ((func (parts-eq `(mEqTrd (opsSym ,(pth 'anl state)) ,(item 'anr 0 4)) sets (list Z V Z V V `(xOneSet (xSetP ,(set-of 'u1) ,V)) V)))
					(func-top `(Lsyl bwd_topLabel (iand (La1i (iani (xSetP ,(set-of 'u1) ,V) (ax_mp ,none w32ex_vecOf)))
						(mEqTrd ,(nth func 5) (La1i (Teqcom (w32ex_consOne (xSetP ,(set-of 'u1) ,V)))))))))
				(named `(exp ,(into rest (ex '(a1 g1 r1) (into first (ex '(v1 l1 b1 w1) (alts
					`(xTag ,Z ,(set-of 'u1) ,(tag-ne 'mz 'u1) ,same (Lsyl bwd_hasOne (iand (Lsyl ,(pth top 'anl) anl) (iand (Lsyl ,(pth top 'anr) anl) ,(pth func-top 'anr)))))
					(ex '(i1 k1) `(!! opsUse i2 (La1i ,(pS N2 (set-of 'u8) Z)) (sylc absurd (Lsyl (Lsyl bwd_fetchNil (iand ,(pth 'anl state) ,(pth 'anl 'anl 'anr 'anl))) anl)
						(mpbird (Lsyl congr_w32_fetch ,(eqs same 'anr same same same same same same)) (Lsyl ,(item 'anr 0 5) anl))))))))))))))
		(theorem F bwd_leaveControl ((M S E T class) (g c v l b r d k set)) (string-append end-pre #"w32_controlStep M S E T -> E = mz /\ T = w32_run g k mz l d r")
			(lets ((premise (pth 'anl 'anl)) (parts (parts-eq (pth 'anl 'anr) sets sets))
					(label`(Lsyl bwd_hasOne (iand (Lsyl ,(pth top 'anl) ,premise) (iand (Lsyl ,(pth top 'anr) ,premise)
						(mpbird (Lsyl congr_w32_hasAt ,(eqs (nth parts 5) same same)) ,(item 'anr 0 4))))))
					(saved (parts-eq label (list Z sig-set Z V Z) (list Z (pS V V) V V V))))
				(named `(exp ,(ex '(g1 v1 l1 b1 r1) (alts
						`(iand ,(item 'anr 1 3) (Lsyl
							,(ex '(p1 z1 y1 k1 w1) `(mEqTrd ,rest (Lsyl congr_w32_run ,(eqs
								`(opsSym ,(nth parts 1)) `(opsSym ,(nth saved 3))
								`(mEqTrd (Lsyl congr_w32_cat (iand (mEqTrd (opsSym ,(nth parts 3)) (Lsyl ,(pth 'anl 'anr 'anr) ,premise)) (opsSym ,(nth saved 4)))) ,no-more)
								`(opsSym ,(nth parts 4)) (dropped `(mEqTrd (opsSym ,(nth parts 5)) (Lsyl ,rest ,premise)) `(Lsyl ,first ,premise)) `(opsSym ,(nth parts 6))))))
							(iand (iand anl (mEqTrd (opsSym ,(pth 'anl state)) (mEqTrd ,(item 'anr 0 3) (Lsyl congr_w32_run ,(eqs same `(opsSym ,(pth 'anl 'anl 'anr 'anl)) same same same same))))) ,rest)))
						(ex '(i1 k1) (no-end first))))))))
		(theorem F bwd_leaveBack ((M H S class) (g c v l b r d k e t set)) (string-append end-pre #"w32_step M H S e t -> e = mz /\ t = w32_run g k mz l d r")
			(let ((other (λ (rule) `(sylc ,rule (Lsyl (iand ,state ,(pth 'anl 'anr 'anl)) anl) anr))))
				(named `(exp ,(into rest (alts (other 'bwd_endNumeric) (other 'bwd_endMemory) (other 'bwd_endVariable) '(sylc bwd_leaveControl anl anr)
					(other 'bwd_endCall) '(sylc bwd_endReturn anl anr)
					`(sylc bwd_notHost ,(pth 'anl state) anr) `(sylc bwd_notBoot ,(pth 'anl state) anr) `(sylc bwd_notDone ,(pth 'anl state) anr)))))))
		(theorem F bwd_leaveOnly ((M S class) (g c v l b r d k set)) (string-append end-pre #"bwd_only M S (w32_run g k mz l d r)")
			(named `(iand
				(iand (La1i ,(pS Z V V Z V V V)) (iand (mpbird (Lsyl (noteqd bwd_eqNe) ,state) (La1i bwd_runNe)) ,(dis 3 9 'bwd_leaveGoes)))
				(!! iald e (!! iald t bwd_leaveBack)))))
		(theorem F bwd_leaveSame ((M S G K L R B class) (g k l d r set)) #"(g = G /\ k = K) /\ ((l = L /\ d = B) /\ r = R) -> (bwd_only M S (w32_run g k mz l d r) <-> bwd_only M S (w32_run G K mz L B R))"
			(proof (by congr)))
		(theorem F pub bwd_onlyLeave ((M S K G L B R class))
			(string-append #"S = w32_run G mz mz L (seq_cons (w32_label (w32_sig mz mz) mz K mz) B) R /\ "
				#"(((ws_isSet G /\ ws_isSet K) /\ (ws_isSet L /\ w32_vec B)) /\ ws_isSet R) -> bwd_only M S (w32_run G K mz L B R)")
			(lets ((old (λ (i . steps) `(Lsyl ,(apply pth (cons 'anr steps)) ,(up i)))) (vec (λ (i) (old i 'anl 'anr 'anr))) (eq (λ (i) (at 8 i)))
					(labels `(mEqTrd ,(eq 8) (opsSym ,(cons-eq (label-eq same (eq 2) same) (eq 4))))))
				`(!! opsUse g ,(old 0 'anl 'anl 'anl) (!! opsUse k ,(old 1 'anl 'anl 'anr) (!! opsUse l ,(old 2 'anl 'anr 'anl) (!! opsUse d (Lsyl ws_seqSet ,(vec 3))
					(!! opsUse r ,(old 4 'anr) (!! opsUse c (La1i ,Z) (!! opsUse v (La1i ,Z)
						(!! opsUse b (Lsyl ws_seqSet (Lsyl bwd_labelsVec (iand ,(old 7 'anl 'anl 'anr) ,(vec 7))))
							(mpbid (Lsyl bwd_leaveSame ,(eqs `(iand ,(eq 1) ,(eq 2)) `(iand ,(eq 3) ,(eq 4)) (eq 5))) (Lsyl bwd_leaveOnly (iand
								(iand (mEqTrd (Lsyl anl ,(up 8)) (opsSym (Lsyl congr_w32_run ,(eqs (eq 1) (eq 6) (eq 7) (eq 3) (eq 8) (eq 5))))) (iand ,(eq 6) ,(eq 7)))
								(iand (Lsyl w32ex_vecOf (mpbird (Lsyl seq_ofCong ,(eq 4)) ,(vec 8))) ,labels))))))))))))))
	))
