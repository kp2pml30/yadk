# The loop of `octets-slot` that copies the E octets Z to Q, from the text or from the nodes of a list: W has the pairs of an index and the place it is read from
(define-library (frontend lisp reader proof octetcopy)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) words-text)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof ways) needs way-steps below-word)
		(only (frontend lisp reader proof rounds) add-def)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof climbs) climb)
		(only (frontend lisp reader proof octetways) text-way node-way)
		(prefix (only (backend baseline proof relate) F) backend/baseline/proof/relate:)
		(prefix (only (frontend lisp reader proof octetzero) F) frontend/lisp/reader/proof/octetzero:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/octetcopy"))
		(import-unit F backend/baseline/proof/relate:F)
		(import-unit F frontend/lisp/reader/proof/octetzero:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define size (number-text (expt 2 29)))

		# -- Where an octet comes from, apart from S: from the text for H 0, else from a node with the number C
		(def F lrc_inText ((M S X C Y class)) wff
			#"((blm_area M X u1 /\ mem_raw_loadRel M X u1 C) /\ (blm_far S (blm_span X (pAdd X u1)) /\ Y = pAdd X u1))")
		(def F lrc_inNode ((M S X C Y class)) wff
			#"((blm_area M X u20 /\ (mem_raw_loadRel M (pAdd X u8) u8 (pMul u2 C) /\ mem_raw_loadRel M (pAdd X u10) u8 Y)) /\ blm_far S (blm_span X (pAdd X u20)))")
		(def F lrc_octetFrom ((M S H X C Y class)) wff #"(H = mz /\ lrc_inText M S X C Y) \/ (H = u1 /\ lrc_inNode M S X C Y)")
		(def F lrc_source ((M S E H W Z class) (dummy i x c y set)) wff
			#"A. i A. x ((paLT i E /\ pr i x e. W) -> E. c E. y (bytes_at Z i c /\ (lrc_octetFrom M S H x c y /\ pr (pAdd u1 i) y e. W)))")
		(def F lrc_copying ((M Q E W Z I X N class)) wff
			#"(blm_same (blm_span Q (pAdd Q E)) M N /\ lrc_fill N Q Z I) /\ (pr I X e. W /\ yb_bits u40 X)")

		# -- A load that is far from the change
		(theorem F lrc_loadStays ((S M N P K X class) (hP "xSet P"))
			#"(blm_same S M N /\ blm_far S (blm_span P (pAdd P K))) /\ (blm_area M P K /\ mem_raw_loadRel M P K X) -> mem_raw_loadRel N P K X"
			(named `(iand (iand ,(on 'anr 'anr 'anl 'anl) (Lsyl anr (Lsyl (blk_sameArea hP) (iand ,(on 'anl 'anl) ,(on 'anr 'anl)))))
				(iand ,(on 'anr 'anr 'anr 'anl) (mEqTrd (opsSym (Lsyl (!! lrc_sliceStays i b c j hP) (iand (iand ,(on 'anl 'anl) ,(on 'anr 'anl)) ,(on 'anl 'anr)))) ,(on 'anr 'anr 'anr 'anr))))))
		(define (part-of-node k)
			(let ((e (+ k 8)) (t number-text))
				(str "pNat X -> ((pNat (pAdd X " (t k) ") /\\ pNat (pAdd (pAdd X " (t k) ") u8)) /\\ (pNat X /\\ pNat (pAdd X u20))) /\\ (~ paLT (pAdd X " (t k) ") X /\\ ~ paLT (pAdd X u20) (pAdd (pAdd X " (t k) ") u8))")))
		(theorem F lrcNodePart8 ((X class)) (part-of-node 8) (proof (by lia)))
		(theorem F lrcNodePart16 ((X class)) (part-of-node 16) (proof (by lia)))
		(define (node-load F name k part)
			(let ((p (str "(pAdd X " (number-text k) ")")) (in `(Lsyl ,part ,(on 'anr 'anl 'anl 'anl 'anl))) (area (on 'anr 'anl)))
				(add-theorem F name '((S M N X V class) (hX "xSet X"))
					(str #"(blm_same S M N /\ blm_far S (blm_span X (pAdd X u20))) /\ (blm_area M X u20 /\ mem_raw_loadRel M " p " u8 V) -> mem_raw_loadRel N " p " u8 V")
					`(Lsyl (lrc_loadStays blm_addSet) (iand (iand ,(on 'anl 'anl) (Lsyl blm_farLess (iand ,(on 'anl 'anr) (Lsyl blm_lessSpan (Lsyl (blm_underSpan hX blm_addSet) ,in)))))
						(iand (Lsyl blk_part (iand ,area (iand (iand ,(pth in 'anl 'anl 'anl) ,(n 8)) ,(snd in)))) ,(on 'anr 'anr)))))))
		(define F (node-load F 'lrcNodeLoad8 8 'lrcNodePart8))
		(define F (node-load F 'lrcNodeLoad16 16 'lrcNodePart16))

		# -- The loop
		(define (ok m i x h k) (str "blp_ok P L R bln_" (mm0-name "copy-octets") " " m " " (words-text (list i x "E" h "A" "S" "Q")) " b " k))
		(define words '(P L R M A E H S Q W Z N))
		(define F (add-def F 'lrcCopyThen (list '(P L R M A E H S Q W Z I K class) '(b set) '(dummy m x set)) 'wff (str "A. m A. x (lrc_copying M Q E W Z I x m -> " (ok "m" "I" "x" "H" "K") ")")))
		(define (then i k) (str "lrcCopyThen P L R M A E H S Q W Z " i " " k " b"))
		(define given
			(str #"(lrw_ready P L M A N /\ ((yb_bits u40 S /\ (pNat E /\ paLT E " size #")) /\ ((bytes_seq Z E /\ lrc_source M (blm_span Q (pAdd Q E)) E H W Z) /\ blm_area M Q E)))"))
		(theorem F lrcCopyThenAt ((P L R M A E H S Q W Z I K class) (b set) (bound m x set)) (str (then "I" "K") #" /\ lrc_copying M Q E W Z I x m -> " (ok "m" "I" "x" "H" "K")) (named '(imp (Lsyl (!! eal x) (!! eal m)))))
		(theorem F lrcCopyOkC ((P L R M A E H S Q I J X Y G K class) (b set)) (str #"(I = J /\ X = Y) /\ H = G -> (" (ok "M" "I" "X" "H" "K") " <-> " (ok "M" "J" "Y" "G" "K") ")") (proof (by congr)))

		(theorem F lrcCopyPlace ((Q E I class)) #"(pNat Q /\ pNat E) /\ (pNat I /\ paLT I E) -> ((pNat (pAdd Q I) /\ pNat (pAdd (pAdd Q I) u1)) /\ (pNat Q /\ pNat (pAdd Q E))) /\ (~ paLT (pAdd Q I) Q /\ ~ paLT (pAdd Q E) (pAdd (pAdd Q I) u1))"
			(proof (by lia :cert (#false (#false ((0 1)))))))
		(theorem F lrcCopyApart1 ((Q E I X class)) #"((pNat Q /\ pNat E) /\ (pNat I /\ paLT I E)) /\ (pNat X /\ ~ paLT X (pAdd Q E)) -> ~ paLT (pAdd X mz) (pAdd (pAdd Q I) u1)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lrcCopyApart2 ((Q I X class)) #"((pNat Q /\ pNat I) /\ pNat X) /\ ~ paLT Q (pAdd X u20) -> ~ paLT (pAdd (pAdd Q I) mz) (pAdd X u20)" (proof (by lia :cert ((0 1)))))
		(theorem F lrcCopyApart ((Q E I X class)) (str #"((pNat Q /\ pNat E) /\ (pNat I /\ paLT I E)) /\ (((pNat Q /\ pNat (pAdd Q E)) /\ (pNat X /\ pNat (pAdd X u20))) /\ (~ paLT X (pAdd Q E) \/ ~ paLT Q (pAdd X u20))) -> "
				"blm_apart (pAdd X mz) (pAdd X u20) (pAdd (pAdd Q I) mz) (pAdd (pAdd Q I) u1)")
			(let ((x (on 'anl 'anr 'anl 'anr 'anl)))
				`(Lmpd ,(on 'anr 'anr) (eord (exp (orld (Lsyl lrcCopyApart1 (iand (Lsyl anl anl) (iand ,x anr)))))
					(exp (orrd (Lsyl lrcCopyApart2 (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anl)) ,x) anr))))))))
		(theorem F lrcAtNone ((Q E class)) #"pNat Q /\ pNat E -> ~ paLT Q Q /\ ~ paLT (pAdd Q E) (pAdd Q mz)" (proof (by lia)))
		(theorem F lrcTwiceSum ((C class)) "pNat C -> pAdd mz (pMul u2 C) = pMul u2 C" (proof (by lia)))
		(define F
			(lifted F 'lrcFarOf '(S X Y) '((hX "xSet X") (hY "xSet Y")) '((x U) (y V))
				(λ (u v) (str #"blm_far S (blm_span X Y) /\ pr " u " " v #" e. S -> ((pNat " u #" /\ pNat " v #") /\ (pNat X /\ pNat Y)) /\ (~ paLT X " v #" \/ ~ paLT " u " Y)")) '(!! lrcFarAt x y v w hX hY)))
		(theorem F lrcSourceAt ((M S E H W Z class) (bound i x c y set))
			#"lrc_source M S E H W Z /\ (paLT i E /\ pr i x e. W) -> E. c E. y (bytes_at Z i c /\ (lrc_octetFrom M S H x c y /\ pr (pAdd u1 i) y e. W))" (named '(imp (Lsyl (!! eal x) (!! eal i)))))

		# 1 turn of either way: I, the place X and the next one Y, and the octet C
		(define turn-text (str "(" given #" /\ ((pNat i /\ paLT i E) /\ pNat K)) /\ " (then "(pAdd u1 i)" "K")))
		(define inv "lrc_copying M Q E W Z i x m")
		(define goes-on #"(bytes_at Z i c /\ pr (pAdd u1 i) y e. W)")
		(define base (str "((" turn-text #") /\ " inv #") /\ " goes-on))
		(define (in-base . steps) (apply on (cons 'anl (cons 'anl steps))))
		(define gives (in-base 'anl 'anl)) (define ready (fst gives)) (define rest (snd gives)) (define i-in (in-base 'anl 'anr 'anl)) (define nat-k (in-base 'anl 'anr 'anr)) (define old (on 'anl 'anr))
		(define e-in (pth rest 'anl 'anr)) (define z-seq (pth rest 'anr 'anl 'anl)) (define area-q (pth rest 'anr 'anr)) (define nat-q (pth area-q 'anl 'anl 'anl))
		(define place `(Lsyl lrcCopyPlace (iand (iand ,nat-q ,(fst e-in)) ,i-in)))
		(define o-nat (pth place 'anl 'anl 'anl))
		(define area-o `(Lsyl blk_part (iand ,area-q (iand (iand ,o-nat ,(n 1)) ,(snd place)))))
		(define (over p) `(Lsyl ,p anl))
		(define mem-o (str #"(blm_same (blm_span (pAdd (pAdd Q i) mz) (pAdd (pAdd Q i) u1)) m o /\ mem_raw_loadRel o (pAdd Q i) u1 c)"))
		(define F
			(add-theorem F 'lrcCopyNext '((P L R M A E H S Q W Z N K class) (b m x set) (bound i c y o set) (hQ "xSet Q"))
				(str "((" base #") /\ yb_bits u40 y) /\ " mem-o " -> " (ok "o" "(pAdd u1 i)" "y" "H" "K"))
				(let* ((g (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (q (g nat-q)) (i (g (fst i-in)))
						(moved `(mpbid ,(congr 'congr_blm_same (congr 'congr_blm_span `(opsSym (Lsyl blm_zero ,(g o-nat))) same) same same) ,(on 'anr 'anl))))
					(named `(Lsyl (!! lrcCopyThenAt o y) (iand ,(g (in-base 'anr)) (iand
						(iand (Lsyl blm_sameThen (iand ,(g (pth old 'anl 'anl)) (Lsyl blm_sameLess (iand (Lsyl blm_lessSpan (Lsyl (blm_underSpan hQ blm_addSet) ,(g place))) ,moved))))
							(Lsyl (!! lrcFillOctet i c j b1 q k) (iand (iand (iand ,q ,i) (iand ,(g z-seq) ,(g (on 'anr 'anl)))) (iand ,(on 'anr 'anr)
								(Lsyl lrc_fillStays (iand (iand
										(iand ,moved (Lsyl blm_farSpan (iand (iand ,(g (pth place 'anl 'anl)) (iand ,q ,(g o-nat))) (orrd (Lsyl ordIrrefl ,(g o-nat))))))
										(iand ,(g z-seq) (iand ,q ,i)))
									,(g (pth old 'anl 'anr))))))))
						(iand ,(g (on 'anr 'anr)) ,(on 'anl 'anr)))))))))

		# -- The 2 ways
		(define T (max (apply way-steps text-way) (apply way-steps node-way)))
		(define (more k) (str "(pAdd " (number-text k) " K)"))
		(define source-at 'anr) (define (from-text . steps) (apply on (cons source-at (cons 'anr steps))))
		(define hyps '((hA "xSet A") (hQ "xSet Q")))
		(define F
			(lifted F 'lrcCopyArgs '() '() `((i I ,(on 'anl 'anl)) (x X ,(on 'anl 'anr)) (e E ,(on 'anr 'anl 'anl)) (h H ,(on 'anr 'anl 'anr)) (a A ,(on 'anr 'anr 'anl)) (s S ,(on 'anr 'anr 'anr 'anl)) (q Q ,(on 'anr 'anr 'anr 'anr)))
				(λ (i x e h a s q) (str "(pNat " i #" /\ pNat " x #") /\ ((pNat " e #" /\ pNat " h #") /\ (pNat " a #" /\ (pNat " s #" /\ pNat " q "))) -> xSet " (words-text (list i x e h a s q))))
				`(La1i (ax_mp ,(foldr (λ (x r) `(ax_mp ,r (ax_mp (xSetP ,(pS (num 0) (num 64)) ,x) sxd_consSet))) (num 0) (list V V V V V V V)) sxd_from1Set))))
		# from the way WAY with the lemma NAME, for H the number K; SOURCE is what it says of the place, NEXT the text of the next one, IS that Y is it
		(define (turn-of F name way lemma k source next is bits keyed)
			(define t (apply way-steps way))
			(define h (number-text k))
			(define up-to (string->symbol (str (symbol->string name) "Steps")))
			(let* ((F (add-theorem F up-to '((K class)) (str "pNat K -> pNat " (more T) #" /\ ~ paLT " (more T) " " (more t)) '(:steps (by lia)))))
				(add-theorem F name (append '((P L R M A E H S Q W Z N K class) (b m set) (bound i x c y o set)) hyps)
					(str "(" base #") /\ (H = " h #" /\ " source " M (blm_span Q (pAdd Q E)) x c y) -> " (ok "m" "i" "x" "H" (more T)))
					(let* ((b (λ (p) `(Lsyl ,p anl))) (h-is (on 'anr 'anl)) (m-same (b (pth old 'anl 'anl))) (nat-x (from-text 'anl 'anl 'anl 'anl 'anl)) (octet `(sylc bytes_bound ,(b z-seq) ,(on 'anl 'anr 'anl)))
							(nats `(iand (iand ,(b (fst i-in)) ,(b `(Lsyl anl (Lsyl anr ,(pth old 'anr 'anr))))) (iand (iand ,(b (fst e-in)) ,(n k)) (iand ,(b (pth ready 'anr 'anl 'anl 'anl)) (iand ,(b `(Lsyl anl (Lsyl anr ,(pth rest 'anl 'anl)))) ,(b nat-q)))))))
						(named `(mpbird (Lsyl lrcCopyOkC (iand (iand ,same ,same) ,h-is))
							(Lmpd
								(Lsyl (,lemma xSetS) (iand (Lsyl (lrwReadyNext hA) (iand (iand ,(b ready) ,(b nat-k)) ,m-same)) (iand
									(!! iald o (exp (mpbid (Lsyl lrcCopyOkC (iand (iand ,same (Lsyl ,is anl)) (Lsyl ,h-is anl)))
										(Lsyl (!! lrcCopyNext i c y o hQ) (iand (iand (Lsyl anl anl) (Lsyl ,bits anl)) anr)))))
									,(needs (list-ref way 2)
										(append (keyed b m-same octet)
											`(((below I) . (iand ,(b (fst i-in)) (Lsyl lrcBelowMore (iand (iand ,(b (fst i-in)) (iand ,(b (fst e-in)) ,(n (expt 2 29)))) (iand ,(b (snd i-in)) ,(b (snd e-in)))))))
												((word F) . ,(below-word (expt 2 29) (b e-in))) ((word S) . ,(b (pth rest 'anl 'anl)))
												((base Q) . (Lsyl (blk_sameArea hQ) (iand ,m-same (Lsyl blk_part (iand ,(b area-q) (iand (iand ,(b nat-q) ,(n 0)) (Lsyl lrcAtNone (iand ,(b nat-q) ,(b (fst e-in))))))))))
												((base O) . (Lsyl (blk_sameArea blm_addSet) (iand ,m-same ,(b area-o)))) ((below C) . (iand (word_belowNat (Lsyl anr ,octet)) (Lsyl anr (Lsyl anr ,octet))))
												((fact (ltu I F)) . ,(b (snd i-in))) ((fact (add (at Q 0) I)) . (iand ,same (Lsyl blm_baseBits ,(b area-o))))))))))
								(Lsyl (blr_upto xSetS) (iand (Lsyl lrcCopyArgs ,nats) (Lsyl ,up-to ,(b nat-k)))))))))))
		(define F
			(turn-of F 'lrcCopyText text-way 'lrw_octetsText_in 0 "lrc_inText" "(pAdd x u1)" (from-text 'anr 'anr)
				`(mpbird ,(congr 'congr_yb_bits same (from-text 'anr 'anr)) (Lsyl (blm_atBits ,(bkM-nat 1) (ordIrrefl ,(bkM-nat 1))) ,(from-text 'anl 'anl)))
				(λ (b m-same octet)
					`(((base X) . (Lsyl (blk_sameArea xSetS) (iand ,m-same ,(from-text 'anl 'anl))))
						((octet X) . (Lsyl (lrc_loadStays xSetS) (iand (iand ,m-same ,(from-text 'anr 'anl)) (iand ,(from-text 'anl 'anl) ,(from-text 'anl 'anr)))))))))
		(define F
			(turn-of F 'lrcCopyNode node-way 'lrw_octetsNode_in 1 "lrc_inNode" "y" same `(Lsyl blm_loadBits ,(from-text 'anl 'anr 'anr))
				(λ (b m-same octet)
					(let ((x (from-text 'anl 'anl 'anl 'anl 'anl)) (loads (λ (p) `(iand (iand ,m-same ,(from-text 'anr)) (iand ,(from-text 'anl 'anl) ,p)))) (nat-c `(word_belowNat (Lsyl anr ,octet))))
						`(((base X) . (Lsyl (blk_sameArea xSetS) (iand ,m-same ,(from-text 'anl 'anl)))) ((word Y) . (Lsyl blm_loadBits ,(from-text 'anl 'anr 'anr)))
							((load X 8) . (mpbird ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl lrcTwiceSum ,nat-c)) (Lsyl (lrcNodeLoad8 xSetS) ,(loads (from-text 'anl 'anr 'anl)))))
							((load X 16) . (Lsyl (lrcNodeLoad16 xSetS) ,(loads (from-text 'anl 'anr 'anr))))
							((apart X) . (Lsyl lrcCopyApart (iand (iand (iand ,(b nat-q) ,(b (fst e-in))) ,(b i-in)) (Lsyl (lrcFarOf xSetS blm_addSet hQ blm_addSet) (iand ,(from-text 'anr) (La1i (blm_spanHas hQ blm_addSet))))))))))))

		# -- 1 turn from either
		(define F
			(add-theorem F 'lrcCopyTurn1 (append '((P L R M A E H S Q W Z N K class) (b m set) (bound i x c y o set)) hyps)
				(str turn-text " /\\ " inv " -> " (ok "m" "i" "x" "H" (more T)))
				(let ((either (λ (lemma) `(exp (Lsyl (!! ,lemma i x c y o hA hQ) (iand (iand (Lsyl anl anl) (iand ,(on 'anl 'anr 'anl) ,(on 'anl 'anr 'anr 'anr))) anr))))))
					`(Lmpd (Lsyl (!! lrcSourceAt i x c y) (iand ,(on 'anl 'anl 'anl 'anr 'anr 'anl 'anr) (iand ,(on 'anl 'anl 'anr 'anl 'anr) ,(on 'anr 'anr 'anl))))
						(!! opsElim c (!! opsElim y (exp (Lmpd ,(on 'anr 'anr 'anl) (eord ,(either 'lrcCopyText) ,(either 'lrcCopyNode))))))))))
		(define F
			(lifted F 'lrcCopyTurn2 '(P L R M A E H S Q W Z N K) '((b set) (hA "xSet A") (hQ "xSet Q")) `((i I ,(on 'anl 'anr 'anl 'anl)))
				(λ (i) (str "(" given #" /\ ((pNat " i #" /\ paLT " i #" E) /\ pNat K)) /\ " (then (str "(pAdd u1 " i ")") "K") " -> " (then i (more T))))
				'(!! iald m (!! iald x (exp (!! lrcCopyTurn1 i x c y o hA hQ))))))
		(define F (climb F 'lrcCopies words T then given `(iand ,(on 'anr 'anl 'anr 'anl) ,(on 'anl 'anl 'anr)) '(lrcCopyTurn2 hA hQ) '(hA "xSet A") '(hQ "xSet Q")))
))
