# The boot with 1 element segment, which fits the table, and without data
(define-library (backend wasm proof segments)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS named)
		(only (backend wasm proof valtac) puts)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof boots) F) backend/wasm/proof/boots:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/segments"))
		(import-unit F backend/wasm/proof/boots:F)
		(define N1 (set-of 'u1))
		(define N2 (set-of 'u2))
		(define (old p) `(Lsyl ,p anl))

		(define F (congr-lemmas F '((seq_of 3 #t) (w32_initSegment 5 #t) (w32_boot 2 #f) (w32_bootElems 3 #f))))

		# -- Writing a segment

		(theorem F bwd_writeC ((T A B P Q N K class)) #"(A = B /\ P = Q) /\ N = K -> seq_write T A P N = seq_write T B Q K" (proof (by congr)))
		(theorem F bwd_endC ((L A B N K class)) #"A = B /\ N = K -> (paLT L (pAdd A N) <-> paLT L (pAdd B K))" (proof (by congr)))
		(theorem F bwd_noTrap ((E T class) (Q wff)) #"E = mz /\ w32_trap E T -> Q"
			`(sylc absurd (La1i (xPairNe ,N2)) (mEqTrd (opsSym ,(pth 'anr 'anl)) anl)))
		(define fits "~ paLT (w32_len t) (pAdd a (w32_len p))")
		(define written "seq_write t a p (w32_len p)")
		(theorem F bwd_segmentIs ((E C class) (t a p set) (bound a2 p2 n2 set))
			(string-append fits #" /\ w32_initSegment t (w32_segment a p) seq_univ E C -> E = mz /\ C = " written)
			(ex '(a2 p2 n2) (lets ((parts (parts-eq (item 'anr 0 5) (list V V) (list V V))) (len `(mEqTrd (Lsyl ws_lenEq ,(nth parts 1)) (Lsyl w32ex_lenOf ,(item 'anr 2 5)))) (now (λ (q) `(iand ,(old q) ,(old len)))))
				`(Lmpd ,(item 'anr 4 5) (eord
					(exp (iand ,(pth 'anr 'anl 'anr) (mEqTrd ,(pth 'anr 'anr) (Lsyl bwd_writeC (iand (iand (opsSym ,(old (nth parts 0))) (opsSym ,(old (nth parts 1)))) (opsSym ,(old len)))))))
					(exp (sylc absurd ,(pth 'anl 'anl) (mpbird (Lsyl bwd_endC ,(now (nth parts 0))) ,(pth 'anr 'anl)))))))))
		(define fitting (string-append #"(yb_bits u20 a /\ (w32_vec t /\ w32_vec p)) /\ " fits))
		(theorem F bwd_segmentI ((t a p set))
			(string-append fitting " -> w32_initSegment t (w32_segment a p) seq_univ mz (" written ")")
			(named (puts `((a1 (La1i ,V)) (p1 (La1i ,V)) (n1 (Lsyl ws_natSet (Lsyl seq_nat ,(pth 'anl 'anr 'anr)))))
				(λ (lf _) `(iand (iand (iand (iand
					,(lf '(= V (w32_segment a1 p1)) same) ,(lf '(yb_bits V a1) (pth 'anl 'anl)))
					,(lf '(seq_of p1 n1 V) (pth 'anl 'anr 'anr)))
					,(lf '(seq_of V V V) (pth 'anl 'anr 'anl)))
					(orld ,(lf '(and (and (not (paLT V (pAdd a1 n1))) V) (= V (seq_write V a1 p1 n1))) `(iand (iand anr ,same) ,same))))))))

		(theorem F bwd_writtenSeq ((t a p set) (bound d set)) (string-append fitting " -> seq_of (" written ") (w32_len t) seq_univ")
			(let ((nat-a `(Lsyl anrl ,(pth 'anl 'anl))) (t-seq (pth 'anl 'anr 'anl)) (p-seq (pth 'anl 'anr 'anr)))
				`(!! opsUse d (Lsyl (!! bwd_gap d) (iand (iand (sylc pAddNat ,nat-a (Lsyl seq_nat ,p-seq)) (Lsyl seq_nat ,t-seq)) anr))
					(Lmpd ,rest (Lmpd (Lsyl indNatCv ,first) (Lmpd ,(old nat-a) (Lmpd ,(old p-seq) (Lsyl seq_writeSeq ,(old t-seq)))))))))
		(theorem F bwd_writeSet ((t a p set) (bound d set)) (string-append fitting " -> ws_isSet (" written ")") '(Lsyl ws_seqSet (!! bwd_writtenSeq d)))

		# -- The element phase

		(theorem F bwd_noHead ((I class) (P wff) (bound k v set)) #"w32_hasAt mz mz I -> P"
			'(!! eex k (!! eex v (Lsyl (absurd bytes_emptyAt) anr))))
		(theorem F bwd_oneNot ((x set) (Q wff) (bound k v set)) "bytes_one x = mz -> Q"
			`(Lsyl (!! bwd_noHead k v)(mpbid (Lsyl congr_w32_hasAt ,(eqs 'Lid same same)) (La1i (w32ex_atZero ,V)))))
		(theorem F bwd_oneHas ((x i set)) "w32_hasAt (bytes_one x) mz i -> i = x"
			`(Lsyl bwd_hasOne (iand (La1i (ax_mp (ax_mp ,V w32ex_oneSeq) w32ex_vecOf)) (iand Lid (La1i (w32ex_atZero ,V))))))
		(theorem F bwd_segmentC ((T S I J E C class)) #"T = S /\ I = J -> (w32_initSegment T I seq_univ E C <-> w32_initSegment S J seq_univ E C)" (proof (by congr)))
		(define store "(w32_store b t v)")
		(define filled (string-append "(w32_store b (" written ") v)"))
		(theorem F bwd_fillC ((Q B C D V2 U L K R class)) #"((B = C /\ D = V2) /\ U = R) /\ L = K -> w32_boot Q (w32_bootElems (w32_store B D U) L mz) = w32_boot Q (w32_bootElems (w32_store C V2 R) K mz)" (proof (by congr)))
		(theorem F bwd_elemIs ((M E T class) (q b t v a p i set) (bound b2 t2 v2 i2 n2 c2 a3 p3 n3 set))
			(string-append "(" fits #" /\ i = w32_segment a p) /\ w32_bootElemStep M q " store " (bytes_one i) mz E T -> E = mz /\\ T = w32_boot q (w32_bootElems " filled " mz mz)")
			(alts
				`(Lsyl (!! bwd_oneNot b2 t2) ,(pth 'anr 'anl 'anl))
				(ex '(b2 t2 v2 i2 n2 c2)
					(lets ((parts (parts-eq (item 'anr 0 5) (list V V V) (list V V V)))
							(is `(Lsyl (!! bwd_segmentIs a3 p3 n3)(iand ,(pth 'anl 'anl) (mpbid
								(Lsyl bwd_segmentC (iand (opsSym ,(nth parts 1)) (mEqTrd (Lsyl bwd_oneHas ,(item 'anr 2 5)) ,(pth 'anl 'anr)))) ,(item 'anr 3 5))))))
						`(Lmpd ,(item 'anr 4 5) (eord
							(exp (iand ,(pth 'anr 'anl) (mEqTrd ,(pth 'anr 'anr) (Lsyl bwd_fillC
								(iand (iand (iand (opsSym ,(old (nth parts 0))) ,(old `(Lsyl anr ,is))) (opsSym ,(old (nth parts 2)))) (La1i (w32ex_dropOne ,V)))))))
							(exp (Lsyl bwd_noTrap (iand ,(old `(Lsyl anl ,is)) anr)))))))))
		(theorem F bwd_elemI ((M class) (q b t v a p i n set))
			(string-append "(((yb_bits u20 a /\\ (w32_vec t /\\ w32_vec p)) /\\ " fits #") /\ i = w32_segment a p) /\ w32_tableSize M n -> w32_bootElemStep M q " store
				" (bytes_one i) mz mz (w32_boot q (w32_bootElems " filled " mz mz))")
			(named `(orrd ,(puts `((b1 (La1i ,V)) (t1 (La1i ,V)) (v1 (La1i ,V)) (i1 (La1i ,V)) (n1 (La1i ,V)) (c1 (Lsyl bwd_writeSet ,(pth 'anl 'anl))))
				(λ (lf _) `(iand (iand (iand (iand
					,(lf '(= V (w32_store b1 t1 v1)) same) ,(lf '(w32_tableSize V n1) 'anr))
					,(lf '(w32_hasAt V V i1) `(La1i (w32ex_atZero ,V))))
					,(lf '(w32_initSegment t1 i1 V V c1) `(mpbird (Lsyl bwd_segmentC (iand ,same ,(pth 'anl 'anr))) (Lsyl bwd_segmentI ,(pth 'anl 'anl)))))
					(orld (iand ,same ,(lf '(= V (w32_boot V (w32_bootElems (w32_store b1 c1 v1) V V)))
						`(Lsyl bwd_fillC (iand (iand (iand ,same ,same) ,same) (opsSym (La1i (w32ex_dropOne ,V))))))))))))))
		(theorem F bwd_noElems ((M E T class) (q g d set) (bound b2 t2 v2 i2 n2 c2 set))
			#"w32_bootElemStep M q g mz d E T -> E = mz /\ T = w32_boot q (w32_bootData g d)"
			`(ax_mp tru (exp ,(alts
				`(iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr))
				(ex '(b2 t2 v2 i2 n2 c2) `(Lsyl (!! bwd_noHead b2 t2) ,(item 'anr 2 5)))))))
	))
