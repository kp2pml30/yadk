# What the host does to a call of WASIp1 for 1 valid buffer: its cases for more descriptors, faults and short copies are impossible
(define-library (backend wasm proof one-buffer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model wasm wasm32 wasi_io) F) model/wasm/wasm32/wasi_io:)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:)
		(prefix (only (model wasm core list) F) model/wasm/core/list:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/one-buffer"))
		(import-unit F model/wasm/wasm32/wasi_io:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		(import-unit F model/wasm/core/list:F)
		(import-unit F logic/word/lia:F)

		(def F wo_buffer ((B P A N Q class)) wff
			#"((wp1_word B P A /\ wp1_word B (pAdd P u4) N) /\ wp1_buffer B A N) /\ ((paRem P u4 mz /\ paRem Q u4 mz) /\ w32_fits B Q u4)")
		(def F wo_refused ((D F E X class) (dummy e set)) wff
			#"X = w32_hostAbort /\ E = mz \/ E. e (wp1_errno e /\ E = w32_refusedEvent D F e /\ X = wp1_return e)")
		(def F wo_failed ((L E X class) (dummy e set)) wff
			#"X = w32_hostContinue u2 /\ E = L \/ E. e (wp1_errno e /\ E = w32_failedEvent L e /\ X = wp1_return e)")

		# -- A descriptor is 1 pair of words
		(theorem F woBitsC ((X N M class)) #"N = M -> (yb_bits N X <-> yb_bits M X)" (proof (by congr)))
		(theorem F woFour () #"u20 = pMul u8 u4" (proof (by lia)))
		(theorem F woWordC ((B C P Q X class)) #"B = C /\ P = Q -> (wp1_word B P X <-> wp1_word C Q X)" (proof (by congr)))
		(theorem F woWordOnce ((B P X Y class)) #"wp1_word B P X /\ wp1_word B P Y -> X = Y"
			(lets ((bits (λ (p) `(mpbid (La1i (ax_mp woFour woBitsC)) ,(snd (fst p))))))
				`(Lmpd ,(tr (sym (snd 'anl)) (snd 'anr)) (Lmpd ,(bits 'anr) (Lmpd ,(bits 'anl) (La1i (ax_mp ,(nat 4) abpD_leInj)))))))
		(theorem F woFirst ((P J class)) #"pNat P /\ J = mz -> pAdd P (pMul u8 J) = P" (proof (by lia :cert ((0 8)))))
		(theorem F woAt ((B P X class)) #"wp1_word B P X -> pNat P" (fst (fst (snd (fst (fst 'Lid))))))
		(theorem F woNext ((P Q class)) #"P = Q -> pAdd P u4 = pAdd Q u4" (proof (by congr)))
		(theorem F woDescriptor ((B P A N C J X L class))
			#"(wp1_word B P A /\ wp1_word B (pAdd P u4) N) /\ (wp1_iovec B C P J X L /\ (C = B /\ J = mz)) -> X = A /\ L = N"
			(open (fst 'anr)
				(list '(m q)
					(lets ((of (snd (snd (up 1)))) (d (λ (k) (fold (λ (p _) (fst p)) 'anr (iota 0 1 k))))
							(m= (cases* (fst (d 2)) 'anr (tr 'anr (downs 1 (fst of)))))
							(q= (tr (snd (d 2)) `(Lsyl woFirst (iand (Lsyl woAt ,(fst (fst (up 1)))) ,(snd of))))))
						`(iand
							(Lsyl woWordOnce (iand (mpbid (Lsyl woWordC (iand ,m= ,q=)) ,(snd (d 1))) ,(fst (fst (up 1)))))
							(Lsyl woWordOnce (iand (mpbid (Lsyl woWordC (iand ,m= (Lsyl woNext ,q=))) ,(snd (d 0))) ,(snd (fst (up 1))))))))))

		# -- A run over 1 descriptor is 1 step, over none it is none
		(theorem F woSucInj ((n m set)) #"ms n = ms m -> n = m"
			`(!! opsUse u (La1i successorExists) @ !! opsUse v (La1i successorExists) @ mpbid (opsInj ,refl ,refl anlr anr) ,(up 2)))
		(theorem F woPred ((a set)) #"ms a = u1 -> a = mz"
			`(!! opsUse e (La1i (xSetN pZeroNat)) ,(tr `(Lsyl woSucInj ,(tr 'anl `(mEqTrd (La1i Tb10) (Lsyl Tsuceq ,(sym 'anr))))) 'anr)))
		(theorem F woEmpty ((n set)) #"n = mz -> zEmpty n"
			'(!! opsUseZero e (mpbird (Lsyl emptyArg (Lsyl (bi1i mSetEq) (mEqTrd anl (opsSym (Lsyl mZeroBridge anr))))) anr)))
		(theorem F woFoldNone ((R class) (z set) (bound n v set)) #"foldVal z R n v /\ n = mz -> v = z"
			'(Lsyl (bi2i mSetEq) (mpbid (Lsyl foldZeroEq (Lsyl woEmpty anr)) anl)))
		(theorem F woEdgeL ((R class) (s z v set)) #"s = z -> (iterEdge s v R <-> iterEdge z v R)" '(Lsyl edgeL (bi1i mSetEq)))
		(theorem F woFoldOne ((R class) (z set) (bound n v set)) #"foldVal z R n v /\ n = u1 -> iterEdge z v R"
			(open '(Lsyl (bi1i foldUnfold) anl)
				(list '() `(sylc absurd (La1i ,(ne 1 0)) ,(tr (sym (snd (up 1))) `(Lsyl mZeroBridge ,(fst 'anr)))))
				(list '(a b)
					`(mpbid (Lsyl woEdgeL (Lsyl woFoldNone (iand ,(fst (fst 'anr))
										(Lsyl woPred ,(tr (sym `(Lsyl mSuccBridge ,(snd (fst 'anr)))) (snd (up 1)))))))
						,(snd 'anr)))))
		(def F local woStep ((D B P W class) (s t set) (dummy j u c a l m set)) wff
			#"E. j E. u E. c E. a E. l E. m (s = wp1_cursor j u c /\ pNat j /\ pNat u /\ wp1_iovec B c P j a l /\ wp1_chunk D c a l (bytes_slice W u l) m /\ t = wp1_cursor (ms j) (pAdd u l) m)")
		(theorem F woStepC ((D B P W class) (s t z v set)) #"s = z /\ t = v -> (woStep D B P W s t <-> woStep D B P W z v)" (proof (by congr)))
		(theorem F woStepAt ((D B P W class) (s t set)) #"iterEdge s t (wp1_chunks D B P W) <-> woStep D B P W s t"
			(with-dummies (n1 n2 n3 n4 n5 n6) `(!! relationAt i1 y1 @ exp @ Lsyl woStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F woChunkC ((D C B X A L N V W T M class)) #"(C = B /\ X = A) /\ (L = N /\ (V = W /\ T = M)) -> (wp1_chunk D C X L V T <-> wp1_chunk D B A N W M)"
			(proof (by congr)))
		(theorem F woSliceC ((W U L N class)) #"U = mz /\ L = N -> bytes_slice W U L = bytes_slice W mz N" (proof (by congr)))
		(theorem F woSum ((U L K class)) #"(U = mz /\ pNat L) /\ K = pAdd U L -> K = L" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F woSets ((C W N K class)) #"bytes_seq W N /\ bytes_seq C K -> pNat N /\ xSet C" '(iand (Lsyl seq_nat (Lsyl (bi1i seq_bytes) anl)) (Lsyl (!! bytes_materialize a) anr)))
		(define zero '(La1i (xSetN pZeroNat)))
		# the parts of 2 equal cursors
		(theorem F woCursorS ((j u c k v d set)) #"wp1_cursor j u c = wp1_cursor k v d -> j = k /\ (u = v /\ c = d)"
			(let* ((v 'xSetS) (vv '(xSetP xSetS xSetS)) (i `(xInjD ,v ,vv ,v ,vv Lid)))
				`(iand ,(fst i) (xInjD ,v ,v ,v ,v ,(snd i)))))
		(theorem F woCursorC ((J U C K V D class)) #"J = K /\ (U = V /\ C = D) -> wp1_cursor J U C = wp1_cursor K V D" (proof (by congr)))
		(theorem F woCursor ((J U C K V D class))
			#"(((xSet J /\ xSet U) /\ xSet C) /\ ((xSet K /\ xSet V) /\ xSet D)) /\ wp1_cursor J U C = wp1_cursor K V D -> J = K /\ (U = V /\ C = D)"
			(lets ((half (λ (h) (list (fst (fst h)) (snd (fst h)) (snd h)))) (sets (append (half (fst 'anl)) (half (snd 'anl))))
					(is (λ (i) (at 6 i))) (moved (λ (i) `(iand ,(is i) (iand ,(is (+ i 1)) ,(is (+ i 2))))))
					(back (λ (p i) (tr (sym (is i)) (tr p (is (+ i 3)))))))
				(foldr (λ (xsi p) `(!! opsUse ,(car xsi) ,(downs (cddr xsi) (cadr xsi)) ,p))
					`(Lmpd (Lsyl woCursorS ,(tr `(Lsyl woCursorC ,(moved 1)) (tr (downs 6 'anr) (sym `(Lsyl woCursorC ,(moved 4))))))
						,(let ((is (λ (i) (downs 1 (at 6 i)))) (p (list 'anr)))
							`(exp (iand ,(tr (sym (is 1)) (tr (fst 'anr) (is 4)))
									(iand ,(tr (sym (is 2)) (tr (fst (snd 'anr)) (is 5))) ,(tr (sym (is 3)) (tr (snd (snd 'anr)) (is 6))))))))
					(zip cons '(j u c k v d) (zip cons sets (iota 0 1 6))))))
		(theorem F woNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F woMsNat ((N class)) #"pNat N -> pNat (ms N)" (proof (by lia)))
		(theorem F woNatSet ((N class)) #"pNat N -> xSet N" '(!! eximi a anr))
		(theorem F woBytes ((B P X class)) #"wp1_word B P X -> xSet B /\ pNat X"
			`(iand (Lsyl ws_seqSet ,(fst (fst (fst 'Lid)))) ,(fst (snd (snd (fst 'Lid))))))
		# no descriptor read: nothing moved
		(theorem F woJoinSeqs ((D B P J W N C class)) #"wp1_join D B P J W N C -> bytes_seq W N /\ bytes_seq C (w32_len B)" (with-dummies (n1 n2 n3) 'anl))
		(theorem F woJoinNone ((D B P J W N C class)) #"(wp1_join D B P J W N C /\ J = mz) /\ xSet B -> C = B"
			(open (snd (fst 'anl))
				(list '(s t k)
					(lets ((g (up 1)) (h 'anr) (k= (snd (fst (fst h)))) (sets `(Lsyl woSets (Lsyl woJoinSeqs ,(fst (fst g))))) (nj `(mpbid (Lsyl woNatC ,k=) (Lsyl indNatCv ,(snd (fst h))))))
						(snd (snd `(Lsyl woCursor (iand
										(iand
											(iand (iand (Lsyl woNatSet ,nj) (Lsyl woNatSet ,(fst sets))) ,(snd sets))
											(iand (iand ,zero ,zero) ,(snd g)))
										,(tr (sym (snd (fst (fst (fst h))))) (tr `(Lsyl woFoldNone (iand ,(snd h) ,(tr k= (snd (fst g))))) (fst (fst (fst (fst h))))))))))))))
		(theorem F woJoinNat ((D B P J W N C class)) #"wp1_join D B P J W N C -> pNat J"
			(open '(Lsyl anr Lid) (list '(s t k) `(mpbid (Lsyl woNatC ,(snd (fst (fst 'anr)))) (Lsyl indNatCv ,(snd (fst 'anr)))))))
		(define words (fst (fst 'Lid)))
		(theorem F woSetB ((B P A N Q class)) #"wo_buffer B P A N Q -> xSet B" (fst `(Lsyl woBytes ,(fst words))))
		(theorem F woNatN ((B P A N Q class)) #"wo_buffer B P A N Q -> pNat N" (snd `(Lsyl woBytes ,(snd words))))
		(theorem F woTake ((W N class)) #"seq_of W N seq_octets -> bytes_slice W mz N = W" 'ws_takeAll)
		(theorem F woTakeAll ((W N class)) #"bytes_seq W N -> bytes_slice W mz N = W" '(Lsyl woTake (bi1i seq_bytes)))
		(theorem F woJoinOne ((D B P A K Q W N C class)) #"wo_buffer B P A K Q /\ wp1_join D B P u1 W N C -> bytes_seq W N /\ (N = K /\ wp1_chunk D B A K W C)"
			`(iand (Lsyl anl (Lsyl woJoinSeqs anr)) ,(open (snd 'anr)
				(list '(s t k)
					(open `(Lsyl (bi1i woStepAt) (Lsyl woFoldOne (iand ,(snd 'anr) ,(snd (fst (fst 'anr))))))
						(list '(j u c a l m)
							(lets ((e (λ (n) (snd (fold (λ (p _) (fst p)) 'anr (iota 0 1 (- 6 n))))))
									(b (fst (up 2))) (sets `(Lsyl woSets (Lsyl woJoinSeqs ,(snd (up 2))))) (setB `(Lsyl woSetB ,b)) (h (at 2 1))
									(from (tr (sym (fst (fold (λ (p _) (fst p)) 'anr (iota 0 1 4)))) (fst (fst (fst (fst h))))))
									(c1 `(Lsyl woCursor (iand (iand (La1i (iani (iani xSetS xSetS) xSetS)) (iand (iand ,zero ,zero) ,setB)) ,from)))
									(j= (fst c1)) (u= (fst (snd c1))) (c= (snd (snd c1)))
									(d `(Lsyl woDescriptor (iand (Lsyl ,words ,b) (iand ,(e 4) (iand ,c= ,j=)))))
									(natL `(mpbird (Lsyl woNatC ,(snd d)) (Lsyl woNatN ,b)))
									(natJ (e 2)) (natU (e 3))
									(c2 `(Lsyl woCursor (iand
												(iand (iand (iand (La1i (xSetN ,(nat 1))) (Lsyl woNatSet ,(fst sets))) ,(snd sets))
													(iand (iand (Lsyl woNatSet (Lsyl woMsNat ,natJ)) (Lsyl woNatSet (sylc pAddNat ,natU ,natL))) (La1i xSetS)))
												,(tr (sym (snd (fst (fst (fst h))))) (e 6)))))
									(n=l `(Lsyl woSum (iand (iand ,u= ,natL) ,(fst (snd c2)))))
									(w= (tr `(Lsyl woSliceC (iand ,u= ,(sym n=l))) `(Lsyl woTakeAll (Lsyl anl (Lsyl woJoinSeqs ,(snd (up 2))))))))
								`(iand ,(tr n=l (snd d))
									(mpbid (Lsyl woChunkC (iand (iand ,c= ,(fst d)) (iand ,(snd d) (iand ,w= ,(sym (snd (snd c2))))))) ,(e 5))))))))))

		# -- What 1 valid buffer excludes: a fault, and a copy that does not fit
		(theorem F woBufferC ((B H X A L N class)) #"H = B /\ (X = A /\ L = N) -> (wp1_buffer H X L <-> wp1_buffer B A N)" (proof (by congr)))
		(theorem F woWithin ((B P A N Q H J X L class) (ph wff))
			#"wo_buffer B P A N Q /\ ((H = B /\ J = mz) /\ (wp1_iovec B H P J X L /\ ~ wp1_buffer H X L)) -> ph"
			(let ((d `(Lsyl woDescriptor (iand (Lsyl ,words anl) (iand ,(fst (snd 'anr)) ,(fst 'anr))))))
				`(sylc absurd ,(snd (snd 'anr)) (mpbird (Lsyl woBufferC (iand ,(fst (fst 'anr)) ,d)) ,(snd (fst 'anl))))))
		(theorem F woNot ((J class)) #"pNat J /\ paLT J u1 -> ~ paLT mz J" (proof (by lia :cert ((0 1)))))
		(theorem F woNeg ((J class)) #"pNat J -> ~ paLT J mz" (proof (by lia)))
		(theorem F woNone ((J class)) #"pNat J /\ paLT J u1 -> J = mz"
			(cases* '(sylc word_compare anl (La1i pZeroNat))
				(cases* '(bytes_leCases (La1i pZeroNat) anr) '(opsSym anr) `(sylc absurd (Lsyl woNot ,(up 2)) anr))
				`(sylc absurd (Lsyl woNeg ,(fst 'anl)) anr)))
		(theorem F woNoFirst ((B P A N Q J V U H X L class) (ph wff))
			#"wo_buffer B P A N Q /\ (((paLT J u1 /\ wp1_join mz B P J V U H) /\ wp1_iovec B H P J X L) /\ ~ wp1_buffer H X L) -> ph"
			(lets ((h 'anr) (j (snd (fst (fst h)))) (j= `(Lsyl woNone (iand (Lsyl woJoinNat ,j) ,(fst (fst (fst h)))))))
				`(Lsyl woWithin (iand anl (iand (iand (Lsyl woJoinNone (iand (iand ,j ,j=) (Lsyl woSetB anl))) ,j=) (iand ,(snd (fst h)) ,(snd h)))))))
		# the I-th of N facts, joined to the left, in P
		(define (nth i n p) (let ((q (fold (λ (p _) (fst p)) p (iota 0 1 (- n (max i 2)))))) (if (= i 1) (fst q) (snd q))))
		(define (first-of i n p) `(iand (iand (iand ,(nth i n p) ,(nth (+ i 1) n p)) ,(nth (+ i 2) n p)) ,(nth (+ i 3) n p)))
		(theorem F woNoShort ((B P A N Q W M R C class) (ph wff)) #"wo_buffer B P A N Q /\ wp1_shortCopy B P u1 W M R C -> ph"
			(open 'anr (list '(j u a l h v) `(Lsyl woNoFirst (iand ,(fst 'anl) ,(first-of 1 9 'anr))))))
		(theorem F woNoFailed ((B P A N Q W M R C class) (ph wff)) #"wo_buffer B P A N Q /\ wp1_failedCopy B P u1 W M R C -> ph"
			(open 'anr (list '(j u a l h v) `(Lsyl woNoFirst (iand ,(fst 'anl) ,(first-of 4 13 'anr))))))
		(theorem F woReach ((M P Z K class)) #"((pNat M /\ pNat P) /\ ~ paLT M (pAdd (pAdd P u4) u4)) /\ (Z = P /\ K = u8) -> (pNat Z /\ pNat K) /\ ~ paLT M (pAdd Z K)"
			(proof (by lia :cert (#false ((0 1) (1 1) (2 1))))))
		(theorem F woFits ((B P A N Z K class)) #"(wp1_word B P A /\ wp1_word B (pAdd P u4) N) /\ (Z = P /\ K = u8) -> w32_fits B Z K"
			(lets ((fit (λ (p) (fst (fst p)))) (seq (fst (fit (fst 'anl)))))
				`(iand ,seq (Lsyl woReach (iand (iand (iand (Lsyl seq_nat ,seq) (Lsyl woAt ,(fst 'anl))) ,(snd (snd (fit (snd 'anl))))) anr)))))
		(theorem F woEight () #"pMul u8 u1 = u8" (proof (by lia)))
		(theorem F woNoFault ((B P A N Q class) (ph wff)) #"wo_buffer B P A N Q /\ wp1_fault B P u1 Q -> ph"
			(lets ((b (fst (up 1))) (al (fst (snd b))) (w `(Lsyl ,words ,b)) (no (λ (p) (list '() `(sylc absurd anr ,p)))))
				(open 'anr (no (fst al)) (no (snd al)) (no (snd (snd b))) (no `(Lsyl woFits (iand ,w (iand ,refl (La1i woEight)))))
					(list '(j)
						(let ((j= `(Lsyl woNone (iand (Lsyl indNatCv ,(fst (fst 'anr))) ,(snd (fst 'anr))))))
							(open (snd 'anr)
								(no (downs 1 `(Lsyl woFits (iand ,w (iand (Lsyl woFirst (iand (Lsyl woAt ,(fst w)) ,j=)) ,refl)))))
								(list '(a l) `(Lsyl woWithin (iand ,(downs 1 b) (iand (iand ,refl ,(downs 1 j=)) anr))))))))))

		# -- What is left of a transfer and of a failure
		# the disjunctions as definitions, as a fact with a bound name in it can't stay while its cases are opened
		(def F local woMore ((D B P W M R C class) (dummy j set)) wff
			(flat #"E. j (paLT j u1 /\ paLT mz j /\ wp1_join D B P j W M C /\ wp1_badNext B C P j) \/
				(D = mz /\ linux_amd64_count M R /\ wp1_shortCopy B P u1 W M R C)"))
		(theorem F woNoMore ((D B P A N Q W M R C class) (ph wff)) #"wo_buffer B P A N Q /\ woMore D B P W M R C -> ph"
			(let ((j (fst 'anr)))
				(open 'anr
					(list '(j) `(sylc absurd (Lsyl woNot (iand (Lsyl woJoinNat ,(snd j)) ,(fst (fst j)))) ,(snd (fst j))))
					(list '() `(Lsyl woNoShort (iand ,(fst 'anl) ,(snd 'anr)))))))
		(theorem F woJoined ((D B P A N Q W M R C class)) #"wo_buffer B P A N Q /\ wp1_ioJoin D B P u1 W M R C -> bytes_seq W M /\ (M = N /\ wp1_chunk D B A N W C)"
			(with-dummies (n1) (open 'anr
				(list '() `(Lsyl woJoinOne (iand ,(fst 'anl) anr)))
				(list '() `(Lsyl woNoMore (iand ,(fst 'anl) ,(snd 'anr)))))))
		(theorem F woFailed ((B P A N Q L C T E X class)) #"wo_buffer B P A N Q /\ wp1_failed B P u1 Q L C T E X -> T = C /\ wo_failed L E X"
			(with-dummies (n1 n2 n3)
				`(iand ,(fst 'anr) ,(open (snd 'anr)
					(list '() '(orrd anr))
					(list '()
						(open (snd 'anr)
							(list '() `(Lsyl woNoFault (iand ,(fst (fst 'anl)) ,(fst 'anr))))
							(list '() `(orld (iand anr ,(downs 1 (fst 'anr)))))))))))
		(theorem F woSilent ((D F E X class)) #"X = w32_hostAbort /\ E = mz -> wo_refused D F E X" (with-dummies (n1) '(orld Lid)))
		(def F local woTransfer ((D F B P A N Q w n r c l T E X class)) wff
			#"(wp1_event D F w n r l /\ (bytes_seq w n /\ (n = N /\ wp1_chunk D B A N w c))) /\ (wp1_success c Q n r T X /\ E = l \/ T = c /\ wo_failed l E X)")
		(def F local woNow ((D F B P Q T E X class) (dummy e set)) wff
			(flat #"E. e (wp1_errno e /\ T = B /\ E = w32_refusedEvent D F e /\ X = wp1_return e) \/ (wp1_fault B P u1 Q /\ wp1_trap B T E X) \/
				wp1_abort B T E X \/ wp1_transfer D F B P u1 Q T E X"))
		(define (io-to given) (flat (string-append "wo_buffer B P A N Q /\\ " given #" -> T = B /\ wo_refused D F E X \/
				E. w E. n E. r E. c E. l woTransfer D F B P A N Q w n r c l T E X")))
		# as `open`, with a last case E. NAMES, which gives the last part of the goal; its KEPT names are those of the goal
		(define (open-to p names kept body . cases)
			(el p (el-or (append (map (λ (c) (el-ex (car c) (leaf (cadr c)))) cases)
				(list `(Lcom12 (syl6 orr ,(foldr (λ (x k) (if (memq x kept) `(!! eximd ,x ,k) `(Lcom12 (!! eex ,x (Lcom12 ,k))))) `(exp ,body) names))))))))
		(theorem F woIoNow ((D F B P A N Q T E X class) (bound e w n r c l set)) (io-to "woNow D F B P Q T E X")
			(let ((b (fst (up 1))) (names '(w n r c l)))
				(open-to 'anr names names
					(open (snd 'anr)
						(list '()
							(let ((j `(Lsyl woJoined (iand ,(downs 1 b) ,(fst 'anr)))))
								`(iand (iand ,(fst (snd 'anl)) ,j) ,(open (snd 'anr)
									(list '() '(orld anr))
									(list '() `(orrd (Lsyl woFailed (iand ,(downs 2 b) anr))))))))
						(list '() `(Lsyl woNoFailed (iand ,(downs 1 b) ,(snd (fst 'anr))))))
					(list '(e) `(orld (iand ,(snd (fst (fst 'anr)))
						(orrd (Lsyl (!! iex e) (iand (iand ,(fst (fst (fst 'anr))) ,(snd (fst 'anr))) ,(snd 'anr)))))))
					(list '() `(Lsyl woNoFault (iand ,b ,(fst 'anr))))
					(list '() `(orld (iand ,(fst (fst 'anr)) (Lsyl woSilent (iand ,(snd 'anr) ,(snd (fst 'anr))))))))))
		(theorem F woIo ((D F B P A N Q T E X class) (bound w n r c l set)) (io-to "wp1_io D F B P u1 Q mz T E X")
			(with-dummies (n1)
				(open 'anr
					(list '() `(Lsyl (!! woIoNow n2 w n r c l) (iand ,(fst 'anl) ,(snd 'anr))))
					(list '() `(sylc absurd (La1i ,(ne 0 1)) ,(fst 'anr)))
					(list '() `(sylc absurd (La1i ,(ne 0 2)) ,(fst 'anr))))))
		(theorem F woReadMem ((B A N W C class)) #"wp1_chunk mz B A N W C -> C = seq_write B A W N"
			(open '(Lsyl anr Lid) (list '() (snd 'anr)) (list '() `(sylc absurd (La1i ,(ne 0 1)) ,(fst (fst 'anr))))))
		(theorem F woWriteMem ((B A N W C class)) #"wp1_chunk u1 B A N W C -> W = bytes_slice B A N /\ C = B"
			(open '(Lsyl anr Lid) (list '() `(sylc absurd (La1i ,(ne 1 0)) ,(fst 'anr))) (list '() `(iand ,(snd (fst 'anr)) ,(snd 'anr)))))
		(theorem F woEventC ((D F W V N M R E class)) #"W = V /\ N = M -> (wp1_event D F W N R E <-> wp1_event D F V M R E)" (proof (by congr)))
		(theorem F woOctetsC ((W N M class)) #"N = M -> (bytes_seq W N <-> bytes_seq W M)" (proof (by congr)))
		(theorem F woDoneC ((C D Q N M R L T E X class))
			#"C = D /\ N = M -> (wp1_success C Q N R T X /\ E = L \/ T = C /\ wo_failed L E X <-> wp1_success D Q M R T X /\ E = L \/ T = D /\ wo_failed L E X)" (proof (by congr)))
		(define moved (fst 'anr))
		(define count= (fst (snd (snd moved))))
		(define chunk (snd (snd (snd moved))))
		(define (event w=) `(mpbid (Lsyl woEventC (iand ,w= ,count=)) ,(fst moved)))
		(define (done c=) `(mpbid (Lsyl woDoneC (iand ,c= ,count=)) ,(snd 'anr)))
		(define (cases-of kept p) (open-to '(!! woIo w n s c l) '(w n s c l) kept p (list '() '(orld anr))))
		(define (call d) (string-append "wo_buffer B P A N Q /\\ wp1_io " d #" F B P u1 Q mz T E X -> T = B /\ wo_refused " d #" F E X \/ "))
		(theorem F pub wo_read ((F B P A N Q T E X class) (bound w s l set))
			(string-append (call "mz") (flat #"E. w E. s E. l ((bytes_seq w N /\ wp1_event mz F w N s l) /\
				(wp1_success (seq_write B A w N) Q N s T X /\ E = l \/ T = seq_write B A w N /\ wo_failed l E X))"))
			(cases-of '(w s l) `(iand (iand (mpbid (Lsyl woOctetsC ,count=) ,(fst (snd moved))) ,(event refl)) ,(done `(Lsyl woReadMem ,chunk)))))
		(theorem F pub wo_write ((F B P A N Q T E X class) (bound s l set))
			(string-append (call "u1") (flat #"E. s E. l (wp1_event u1 F (bytes_slice B A N) N s l /\
				(wp1_success B Q N s T X /\ E = l \/ T = B /\ wo_failed l E X))"))
			(let ((is `(Lsyl woWriteMem ,chunk))) (cases-of '(s l) `(iand ,(event (fst is)) ,(done (snd is))))))))
