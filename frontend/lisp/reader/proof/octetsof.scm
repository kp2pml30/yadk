# What a call of `octets-slot` for the F octets Z does, from any state of the arena: it goes on with the slot of a new constant, or it refuses
(define-library (frontend lisp reader proof octetsof)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof common) offset words-text)
		(only (backend baseline proof walk) le bits-of)
		(only (backend baseline proof ways) needs way-steps way-go below-word)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) num-set)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof arena) by-parts)
		(only (frontend lisp reader proof constway) most)
		(only (frontend lisp reader proof gets) frames)
		(only (frontend lisp reader proof octetlist) state-words)
		(only (frontend lisp reader proof octetways) start-way const-way many-way room-way zero-way zeroed-way back-way text-way node-way copied-way)
		(prefix (only (frontend lisp reader proof octetstate) F) frontend/lisp/reader/proof/octetstate:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/octetsof"))
		(import-unit F frontend/lisp/reader/proof/octetstate:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(define (over p) `(Lsyl ,p anl))
		(define F (apply way-go (cons F back-way)))
		(define size (expt 2 29))

		# -- What is given: the arena, the octets and where they come from, the arguments, and what comes behind. Then the cursor u, and the list of E words for them
		(define given
			(str #"(((((lrc_ready P L M A Q K /\ pNat N) /\ (lrc_has M A Q Y T g s j /\ lrc_count M A C j)) /\ (((bytes_seq Z F /\ (pNat F /\ paLT F " (number-text size) #")) /\ lrc_source M (lrc_gets A Q) F H W Z) /\ "
				#"((pr mz X e. W /\ (yb_bits u40 X /\ yb_bits u40 H)) /\ lrc_field M A blf_reader_octets_frame V))) /\ (lrc_gives P L R M A Q Y T g s C (lp_bytes Z) V N b /\ lrc_fails P L R M A Q N b)))"))
		(define (here-with e) (str "(" given #" /\ (lrc_pads F " e #" B /\ lrc_field M A blf_reader_const u))"))
		(define here (here-with "E"))
		(define counts "(pAdd u1 (pAdd (pAdd C j) E))")
		(define q0 "(pAdd u u40)") (define qf "(pAdd (pAdd u u40) F)") (define t0 "(pAdd (pAdd u u40) (pMul u8 E))")
		(define few (str "~ paLT " (number-text most) " " counts)) (define fits (str "~ paLT (lrc_out A Q) " t0))
		(define full (str "(" here #" /\ (" few #" /\ " fits "))"))
		(define (bind . extra) (list (append '(P L R M A Q K Y T C F W Z H X V E B N) (append extra '(class))) '(g s j u b set)))
		(define hyps '((hM "xSet M") (hA "xSet A") (hZ "xSet Z") (hF "xSet F") (hE "xSet E") (hB "xSet B")))
		(define of-o '((hO "xSet O")))
		(define (call name . more) (cons name (append '(hM hA hZ hF hE hB) more)))

		# the facts, from a proof H of `here`
		(define (base h . steps) (apply pth (cons h (append '(anl anl anl) steps))))
		(define (octets h . steps) (apply pth (cons h (append '(anl anl anr anl) steps))))
		(define (args h . steps) (apply pth (cons h (append '(anl anl anr anr) steps))))
		(define (gives h) (pth h 'anl 'anr 'anl)) (define (fails h) (pth h 'anl 'anr 'anr))
		(define (pads h . steps) (apply pth (cons h (append '(anr anl) steps)))) (define (cursor h) (pth h 'anr 'anr))
		(define (ready h) (base h 'anl 'anl)) (define (nat-n h) (base h 'anl 'anr)) (define (has h) (base h 'anr 'anl)) (define (count h) (base h 'anr 'anr))
		(define (seq h) (octets h 'anl 'anl)) (define (few-f h) (octets h 'anl 'anr)) (define (nat-f h) (fst (few-f h))) (define (source h) (octets h 'anr))
		(define (few-e h) (pads h 'anl 'anl)) (define (nat-e h) (fst (few-e h))) (define (nat-b h) (pads h 'anl 'anr)) (define (sum h) (pads h 'anr 'anl))
		(define (sized h) `(Lsyl lrc_readyNats ,(ready h)))
		(define (filled h) `(Lsyl lrc_filledAt (iand ,(has h) ,(cursor h))))
		(define (from-u h) (pth (filled h) 'anl 'anr 'anl)) (define (nat-u h) (fst (from-u h))) (define (to-u h) (pth (filled h) 'anl 'anr 'anr))
		(define (sizes h) `(Lsyl lrc_hasSizes ,(has h))) (define (nat-s h) (pth (sizes h) 'anl 'anl)) (define (nat-j h) (pth (sizes h) 'anl 'anr))
		(define (bits-f h) (below-word size (few-f h)))
		(define (below-s h) `(Lsyl lrcSlotBound (iand ,(snd (count h)) (iand ,(nat-s h) ,(snd (sizes h))))))
		(define (bits-s h) (below-word (+ most 1) (below-s h)))

		# -- Where the record is
		(define nat-out `(Lsyl lrc_nat_out ,(sized 'Lid))) (define order-out `(iand ,nat-out (Lsyl ordIrrefl ,nat-out)))
		(theorem F lrcSpanNone ((U class)) #"pNat U -> (pNat U /\ pNat mz) /\ (~ paLT U U /\ ~ paLT U (pAdd U mz))" (proof (by lia)))
		(define F
			(add-theorem F 'lrcOctLow (bind) (str here " -> pNat u /\\ ~ paLT u A")
				`(iand ,(nat-u 'Lid) (Lsyl lrcUpZero (iand (iand ,(fst (sized 'Lid)) ,(nat-u 'Lid)) (Lsyl anl (Lsyl lrcConstBefore
					(iand ,(sized 'Lid) (iand ,(from-u 'Lid) (iand (iand (iand ,(nat-u 'Lid) (Lsyl ordIrrefl ,(nat-u 'Lid))) ,(to-u 'Lid)) ,order-out))))))))))
		(define F
			(add-theorem F 'lrcOctCursor (bind 'O) (str here #" /\ lrc_ready P L O A Q K -> blm_area O u mz")
				`(Lsyl lrcOctArea (iand (iand anr (iand (Lsyl lrcOctLow anl) (iand ,(nat-u 'anl) ,(to-u 'anl)))) (Lsyl lrcSpanNone ,(nat-u 'anl))))))
		(define F
			(add-theorem F 'lrcOctNums (bind) (str full #" -> (pNat u /\ pNat E) /\ ((pNat F /\ pNat B) /\ pAdd F B = pMul u8 E)")
				`(iand (iand ,(nat-u 'anl) ,(nat-e 'anl)) (iand (iand ,(nat-f 'anl) ,(nat-b 'anl)) ,(sum 'anl)))))
		(define F
			(add-theorem F 'lrcOctReach (bind) (str full " -> pNat " t0 #" /\ ~ paLT (lrc_out A Q) " t0) `(iand (Lsyl ,(on 'anl 'anr 'anl) (Lsyl lrcSpanNats lrcOctNums)) ,(on 'anr 'anr))))
		(define F
			(add-theorem F 'lrcOctOrder (bind)
				(str full #" -> (pNat A /\ pNat Q) /\ ((pNat u /\ ~ paLT u (lrc_consts_at A Q)) /\ (((pNat " t0 #" /\ ~ paLT " t0 #" u) /\ ~ paLT (lrc_out A Q) " t0 #") /\ (pNat (lrc_out A Q) /\ ~ paLT (lrc_out A Q) (lrc_out A Q))))")
				`(iand ,(sized 'anl) (iand ,(from-u 'anl) (iand (iand (iand (Lsyl anl lrcOctReach) (Lsyl ,(on 'anr 'anr) (Lsyl lrcSpanNats lrcOctNums))) (Lsyl anr lrcOctReach)) (Lsyl ,order-out anl))))))
		# from a proof G of `full`
		(define (nums g) `(Lsyl lrcOctNums ,g)) (define (nats g) `(Lsyl lrcSpanNats ,(nums g)))
		(define (area g ready span) `(Lsyl lrcOctArea (iand (iand ,ready (iand (Lsyl lrcOctLow ,(fst g)) (Lsyl lrcOctReach ,g))) (Lsyl ,span ,(nums g)))))
		(define (listing g part) `(Lsyl lrcListOrder (iand (Lsyl lrcOctOrder ,g) (Lsyl ,part ,(nums g)))))

		# -- The state in O, W a proof of it, and one behind it that differs in PART only by the proof STEP
		(define (writing o) (str "lrcWriting L M A Q u E F s (pAdd C j) X H V " o))
		(define (same-gets w) (pth w 'anl 'anl))
		(define (word i w) (part i (length state-words) (snd w)))
		(define (ready-by same h) `(Lsyl (lrc_getsReady hA) (iand ,(ready h) ,same)))
		(define (ready-in g w) (ready-by (same-gets w) (fst g)))
		(define (moved g w step part) `(Lsyl (!! lrcWritingMoves x xSetS) (iand ,(listing g part) (iand ,w ,step))))
		(define (still g w step) (moved g w `(Lsyl (!! lrcSameNone x y v) ,step) 'lrcPartNone))
		(define (fill-still step seq nat-q nat-i fill) `(Lsyl (!! lrcFillStill x y v w z) (iand (iand ,step (iand ,seq (iand ,nat-q ,nat-i))) ,fill)))

		# -- The steps from a place on, and that they are a number, from a proof H of `here`
		(define T (apply way-steps zero-way)) (define copy-steps (max (apply way-steps text-way) (apply way-steps node-way)))
		(define (more k steps) (cons (str "(pAdd " (number-text k) " " (car steps) ")") (λ (h) `(sylc pAddNat ,(n k) ,((cdr steps) h)))))
		(define (times k of nat steps) (cons (str "(pAdd (pMul " (number-text k) " " of ") " (car steps) ")") (λ (h) `(sylc pAddNat (sylc pMulNat ,(n k) ,(nat h)) ,((cdr steps) h)))))
		(define done-steps (cons "N" nat-n))
		(define copied-steps (more (apply way-steps copied-way) done-steps))
		(define copies-steps (times copy-steps "F" nat-f copied-steps))
		(define back-steps (more (apply way-steps back-way) copies-steps))
		(define zeroed-steps (more (apply way-steps zeroed-way) back-steps))
		(define zeros-steps (times T "E" nat-e zeroed-steps))
		(define const-steps (more (apply way-steps const-way) zeros-steps))
		(define (ok block o words steps) (str "blp_ok P L R bln_" block " " o " " (words-text words) " b " (car steps)))
		(define (items-of way) (list-ref way 2))
		(define (walk-ready ready nat) `(Lsyl lrc_readyWalk (iand ,ready ,nat)))

		# -- All octets are there
		(define filled-text (λ (o) (str "(lrc_fill " o " " q0 #" Z F /\ lrc_fill " o " " qf " (seq_rep mz B) B)")))
		(define done (λ (o) (str "(" (writing o) #" /\ " (filled-text o) ")")))
		(define bytes-set `(xSetP ,(num-set 4) hZ))
		(define F
			(add-theorem F 'lrcOctDone (append (bind 'O) hyps of-o) (str full #" /\ " (done "O") " -> blp_leads P L R V O (sxd_from1 (cgr_w A (cgr_w s mz))) b N")
				(let* ((g 'anl) (h (fst g)) (w (on 'anr 'anl)) (o-ready (ready-in g w)) (more `(Lsyl lrcMoreSlots ,(nat-s h))) (counted `(iand (iand ,(pth (count h) 'anr 'anl 'anl) ,(nat-j h)) ,(nat-e h)))
						(slice (λ (seq area fill) `(Lsyl lrc_fillAll (iand (iand ,seq (Lsyl anr ,area)) ,fill))))
						(put `(Lsyl (lrc_octetsPut hZ hF hE hB) (iand
							(iand (iand (iand ,(nat-u h) ,(nat-j h)) (iand (iand ,same ,(seq h)) ,(pads h))) (iand ,(snd w) ,same))
							(iand ,(slice (seq h) (area g o-ready 'lrcSpanOctets) (on 'anr 'anr 'anl)) ,(slice `(Lsyl obl_zeroOct ,(nat-b h)) (area g o-ready 'lrcSpanPads) (on 'anr 'anr 'anr))))))
						(order `(Lsyl lrcOctOrder ,g)))
					(named `(Lsyl (lrc_givesAt hO (lnAddSet xSetS (xSetP xSetS ,bytes-set)) obl_msSet blm_addSet xSetS) (iand ,(gives h) (iand
						(iand ,(same-gets w) (iand
							(Lsyl (lrc_added hA ,bytes-set) (iand
								(iand (iand (iand ,(ready h) ,(has h)) ,(cursor h)) (iand ,(pth order 'anr 'anr 'anl) (Lsyl lrcListSlot (iand ,(sizes h) ,(nat-e h)))))
								(iand (iand ,(pth w 'anl 'anr) (iand ,(word 0 w) (mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl lrcNextSlot ,(nat-s h))) ,(word 1 w)))) ,put)))
							(iand (mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl lrcListCount ,counted)) ,(word 2 w)) (Lsyl lrcListMany (iand ,counted ,(on 'anl 'anr 'anl))))))
						(iand (iand (La1i (lrcLessMore xSetS ,bytes-set)) (iand (iand ,(nat-s h) ,(fst more)) ,(snd more))) (La1i (lrc_plusIn xSetS ,bytes-set))))))))))
		(define F
			(add-theorem F 'lrcOctCopied (append (bind 'G 'O) hyps of-o) (str "(" full #" /\ " (done "O") #") /\ yb_bits u40 G -> " (ok "copy_octets" "O" (list "F" "G" "F" "H" "A" "s" q0) copied-steps))
				(let* ((g (on 'anl 'anl)) (h (fst g)) (w (on 'anl 'anr 'anl)) (o-ready (ready-in g w)) (in (λ (p) `(Lsyl ,p anl))) (m-g (in g)) (m-h (fst m-g)) (places (pth (nats m-g) 'anl 'anl)))
					(named `(Lsyl (lrw_octetsCopied_in hO) (iand ,(walk-ready o-ready ((cdr done-steps) h)) (iand
						(!! iald m (exp (Lsyl ,(call 'lrcOctDone 'xSetS) (iand ,m-g (iand ,(still m-g (in w) 'anr) (iand
							,(fill-still 'anr (seq m-h) (fst places) (nat-f m-h) (in (on 'anl 'anr 'anr 'anl)))
							,(fill-still 'anr `(Lsyl obl_zeroOct ,(nat-b m-h)) (snd places) (nat-b m-h) (in (on 'anl 'anr 'anr 'anr)))))))))
						,(needs (items-of copied-way)
							`(((word I) . ,(bits-f h)) ((word F) . ,(bits-f h)) ((word S) . ,(bits-s h)) ((word X) . anr) ((word H) . ,(args h 'anl 'anr 'anr)) ((word Q) . (Lsyl blm_baseBits ,(area g o-ready 'lrcSpanOctets)))
								((fact (ltu I F)) . (Lsyl ordIrrefl ,(nat-f h))) ((load A "reader_octets-frame") . ,(word 8 w)))))))))))

		# -- The octets are copied into the list of zeros
		(define zeros (λ (o) (str "(" (writing o) #" /\ lrc_fill " o " " q0 " (seq_rep mz (pMul u8 E)) (pMul u8 E))")))
		(define with-zeros (str full #" /\ " (zeros "O") " -> "))
		(define refl '(La1i (ax_mp tru blm_same0)))
		(define F
			(add-theorem F 'lrcOctCopies (append (bind 'O) hyps of-o) (str with-zeros (ok "copy_octets" "O" (list "mz" "X" "F" "H" "A" "s" q0) copies-steps))
				(let* ((g 'anl) (h (fst g)) (w (on 'anr 'anl)) (o-ready (ready-in g w)) (m-g (over g)) (m-h (fst m-g)) (m-same (on 'anr 'anl 'anl)) (places (nats m-g)) (at-q (pth places 'anl 'anl 'anl)) (at-f (pth places 'anl 'anl 'anr))
						(part-gets (λ (g) `(Lsyl (!! lrcPartGets x y) ,(listing g 'lrcPartOctets))))
						(tail `(Lsyl (!! lrc_fillStays x y v) (iand
							(iand (iand ,m-same (Lsyl blm_farSpan (iand (iand (iand ,at-q ,at-f) (iand ,at-f ,(pth places 'anl 'anr 'anr))) (orld (Lsyl ordIrrefl ,at-f)))))
								(iand (Lsyl obl_zeroOct ,(nat-b m-h)) (iand ,at-f ,(nat-b m-h))))
							(Lsyl lrc_lastZeros (iand (iand (iand ,at-q ,(nat-f m-h)) ,(sum m-h)) ,(over (on 'anr 'anr))))))))
					(named `(Lsyl (lrcCopyThenFrom hO) (iand
						(Lsyl (lrcCopies hA blm_addSet) (iand
							(iand ,(walk-ready o-ready ((cdr copied-steps) h)) (iand (iand ,(bits-s h) ,(few-f h))
								(iand (iand ,(seq h) (Lsyl lrc_sourceMoves (iand (iand ,(same-gets w) ,(part-gets g)) ,(source h)))) ,(area g o-ready 'lrcSpanOctets))))
							(!! iald m (!! iald c (exp (Lsyl ,(call 'lrcOctCopied 'xSetS) (iand
								(iand ,m-g (iand ,(moved m-g (over w) m-same 'lrcPartOctets) (iand ,(on 'anr 'anl 'anr) ,tail)))
								,(on 'anr 'anr 'anr))))))))
						(iand (iand ,refl (Lsyl (!! lrcFillNone x y v) ,(seq h))) (iand ,(args h 'anl 'anl) ,(args h 'anl 'anr 'anl)))))))))
		(define (zeros-still g w step fill) (fill-still step `(Lsyl obl_zeroOct (sylc pMulNat ,(n 8) ,(nat-e (fst g)))) (pth (nats g) 'anl 'anl 'anl) `(sylc pMulNat ,(n 8) ,(nat-e (fst g))) fill))
		(theorem F lrcListBack ((U E class)) #"pNat U /\ pNat E -> pAdd (pAdd U u40) (pAdd mz (pMul u8 E)) = pAdd (pAdd U u40) (pMul u8 E)" (proof (by lia)))
		(define F
			(add-theorem F 'lrcOctBack (append (bind 'O) hyps of-o) (str with-zeros (ok "octets_slot_33" "O" '("A" "s") back-steps))
				(let* ((g 'anl) (h (fst g)) (w (on 'anr 'anl)) (o-ready (ready-in g w)) (m-g (over g)) (first (area g o-ready 'lrcSpanFirst)) (end (area g o-ready 'lrcSpanEnd)))
					(named `(Lsyl (lrw_octetsBack_in hO) (iand ,(walk-ready o-ready ((cdr copies-steps) h)) (iand
						(!! iald m (exp (Lsyl ,(call 'lrcOctCopies 'xSetS) (iand ,m-g (iand ,(still m-g (over w) 'anr) ,(zeros-still m-g w 'anr (over (on 'anr 'anr))))))))
						,(needs (items-of back-way)
							`(((below E) . ,(few-e h)) ((word S) . ,(bits-s h)) ((word F) . ,(bits-f h)) ((word X) . ,(args h 'anl 'anr 'anl)) ((word H) . ,(args h 'anl 'anr 'anr)) ((base T) . ,end) ((base Q) . ,first)
								((load A 3768) . ,(word 4 w)) ((load A 3776) . ,(word 5 w)) ((load A 3784) . ,(word 6 w)) ((load A 3792) . ,(word 7 w)) ((load A "reader_const") . ,(word 0 w))
								((fact (sub (at T 0) (lin 0 (8 E)))) . (iand (Lsyl lrcListBack (iand ,(nat-u h) ,(nat-e h))) (iand (Lsyl blm_baseBits ,end) (Lsyl blm_baseBits ,first)))))))))))))

		# -- The zeros
		(define const-words (λ (i) (list i "A" "E" "u" "s")))
		(define F
			(add-theorem F 'lrcOctZeroed (append (bind 'O) hyps of-o) (str with-zeros (ok "constant_no_words_31" "O" (const-words "E") zeroed-steps))
				(let* ((g 'anl) (h (fst g)) (w (on 'anr 'anl)) (o-ready (ready-in g w)) (m-g (over g)) (m-w (still m-g (over w) 'anr)))
					(named `(Lsyl (lrw_octetsZeroed_in hO) (iand ,(walk-ready o-ready ((cdr back-steps) h)) (iand
						(!! iald m (exp (Lmpd (Lsyl ,(call 'lrcOctBack 'xSetS) (iand ,m-g (iand ,m-w ,(zeros-still m-g w 'anr (over (on 'anr 'anr))))))
							(Lsyl lrw_octetsBack_go ,(pth (ready (fst m-g)) 'anl 'anl 'anl 'anl)))))
						,(needs (items-of zeroed-way)
							`(((below I) . ,(few-e h)) ((below E) . ,(few-e h)) ((word S) . ,(bits-s h)) ((word D) . (Lsyl blm_baseBits ,(area g o-ready 'lrcSpanRecord)))
								((fact (ltu I E)) . (Lsyl ordIrrefl ,(nat-e h))) ((load A "reader_const-frame") . ,(word 3 w)))))))))))
		(define F
			(add-theorem F 'lrcOctZeros (append (bind 'O) hyps of-o) (str full #" /\ " (writing "O") " -> " (ok "constant_no_words_31" "O" (const-words "mz") zeros-steps))
				(let* ((g 'anl) (h (fst g)) (w 'anr) (o-ready (ready-in g w)) (m-g (over g)))
					(named `(Lsyl (lrcZeroThenFrom hO) (iand
						(Lsyl (lrcZeroes hA xSetS) (iand
							(iand ,(walk-ready o-ready ((cdr zeroed-steps) h)) (iand (iand ,(bits-s h) ,(few-e h)) (iand ,(area g o-ready 'lrcSpanRecord) ,(area g o-ready 'lrcSpanList))))
							(!! iald m (exp (Lsyl ,(call 'lrcOctZeroed 'xSetS) (iand ,m-g (iand ,(moved m-g (over w) (on 'anr 'anl) 'lrcPartAll) ,(on 'anr 'anr))))))))
						(iand ,refl (mpbid (Lsyl lrcFillC (Lsyl lrcNoWords ,(nat-u h))) (Lsyl (!! lrcFillNone x y v) (Lsyl obl_zeroOct (sylc pMulNat ,(n 8) ,(nat-e h))))))))))))

		# -- `constant`
		(define frames-text "(blm_span (pAdd A blf_reader_const_frame) (pAdd A blf_reader_slot_frame))")
		(define called
			(λ (o e) (str "(blm_same " frames-text " M " o #" /\ (lrc_field " o #" A blf_reader_const_frame (blm_word L bln_octets_slot_33) /\ (mem_raw_loadRel " o " (pAdd A " (number-text 3768) #") u8 F /\ (mem_raw_loadRel "
				o " (pAdd A " (number-text 3776) #") u8 X /\ (mem_raw_loadRel " o " (pAdd A " (number-text 3784) #") u8 H /\ mem_raw_loadRel " o " (pAdd A " (number-text 3792) ") u8 " e ")))))")))
		(define takes '(("count" "made") ("const" "consts") ("slots" "blocks") (consts_at out)))
		(define const-args (list "A" (number-text 88) "E" "mz" "mz" "F"))
		(theorem F lrcCountGets ((A Q class)) "pNat A /\\ pNat Q -> blm_less (blm_span (pAdd A blf_reader_count) (pAdd A blf_reader_made)) (lrc_gets A Q)"
			(named `(Lsyl (!! lrcLessThen x y) (iand ,((by-parts 'less) 'Lid '(("count" "made")) takes) lrc_takesGets))))
		# OLD, a load of the word at C, behind the step BY that is FAR from TO
		(define (stays sized old by c far to)
			`(Lmpd ,old (Lsyl (!! blr_wordStays x blm_addSet) (iand ,by (iand (Lsyl blr_fieldNat (iand (Lsyl anl ,sized) ,(n c))) ,((by-parts 'far-word) sized c far to))))))
		(define (apart h from to) ((by-parts 'far) (sized h) from to))
		(define (field name) (offset (str "blf_reader_" name)))
		# from a proof H of `here` and a proof SAME of the first part of `called`
		(define (called-ready h same) `(Lsyl (lrc_framesReady hA) (iand ,(ready h) ,same)))
		(define (called-has h same) `(Lsyl (lrc_framesHas hA xSetS xSetS) (iand (iand ,(ready h) ,same) ,(has h))))
		(define (called-count h same) `(Lsyl lrc_framesCount (iand (iand ,(ready h) ,same) ,(count h))))
		(define (called-cursor h same) (stays (sized h) (cursor h) same (field "const") (apart h frames '(("const" "consts"))) '(("const" "consts"))))
		(define (called-gets h same) `(Lsyl blm_sameLess (iand (Lsyl lrc_framesGets ,(sized h)) ,same)))
		(define (const-end h same) `(Lsyl ,(on 'anl 'anl 'anl 'anr 'anr 'anr) (Lsyl lrc_hasParts ,(called-has h same))))
		(define (counted h same) `(((below C) . (Lsyl lrcCountLia ,(snd (count h)))) ((below E) . ,(few-e h)) ((word V) . ,(bits-f h)) ((load A "reader_count") . ,(fst (called-count h same)))))
		(define count-fact `(fact (ltu ,most (lin 1 (1 C) (1 E)))))
		(define F
			(add-theorem F 'lrcOctConst (append (bind 'O) hyps of-o) (str full #" /\ " (called "O" "E") " -> " (ok "constant" "O" const-args const-steps))
				(let* ((g 'anl) (h (fst g)) (same-frames (on 'anr 'anl)) (o-ready (called-ready h same-frames)) (filled-o `(Lsyl lrc_filledAt (iand ,(called-has h same-frames) ,(called-cursor h same-frames))))
						(before `(Lsyl lrcConstBefore (Lsyl lrcOctOrder ,g))) (away (λ (p) `(orrd (Lsyl lrcZeroBehind (iand ,(nat-u h) ,p))))) (end (area g o-ready 'lrcSpanEnd))
						(m-g (over g)) (m-h (fst m-g)) (m-frames (over same-frames)) (record (listing m-g 'lrcPartRecord)) (step (on 'anr 'anl)) (step-takes `(Lsyl blm_sameLess (iand (Lsyl lrc_wroteTakes ,record) ,step)))
						(written (λ (i) (part i 11 (on 'anr 'anr))))
						# the word I of what `called` says, and that of the frame of `octets-slot`
						(frame (λ (i c) (stays (sized m-h) (over (part i 5 (on 'anr 'anr))) step-takes c (apart m-h takes frames) frames)))
						(own '(("octets-frame" "is-frame")))
						(back (stays (sized m-h) (stays (sized m-h) (args m-h 'anr) m-frames (field "octets-frame") (apart m-h frames own) own) step-takes (field "octets-frame") (apart m-h takes own) own))
						(words (append (list (written 9) (written 10) (written 8) (frame 0 (field "const-frame")) (frame 1 3768) (frame 2 3776) (frame 3 3784) (frame 4 3792) back) (map written (iota 0 1 8)))))
					(named `(Lsyl (lrw_octetsConst_in hO) (iand ,(walk-ready o-ready ((cdr zeros-steps) h)) (iand
						(!! iald m (exp (Lsyl ,(call 'lrcOctZeros 'xSetS) (iand ,m-g (iand
							(iand (Lsyl blm_sameThen (iand ,(called-gets m-h m-frames) (Lsyl blm_sameLess (iand (Lsyl lrc_takesGets ,(sized m-h)) ,step-takes))))
								(Lsyl blm_sameThen (iand (Lsyl blm_sameLess (iand (Lsyl lrc_framesAdds ,record) ,m-frames)) (Lsyl blm_sameLess (iand (Lsyl lrc_wroteAdds ,record) ,step)))))
							,(foldr (λ (p r) (if r `(iand ,p ,r) p)) #false words))))))
						,(needs (items-of const-way)
							(append (counted h same-frames)
								`((,count-fact . ,(on 'anl 'anr 'anl)) ((below S) . ,(below-s h)) ((base D) . ,(area g o-ready 'lrcSpanRecord))
									((apart A 0) . ,(away (pth before 'anr 'anl))) ((apart A "reader_const-frame") . ,(away (pth before 'anr 'anr)))
									((word Z) . (Lsyl blm_loadBits ,(const-end h same-frames))) ((base T) . ,end) ((load A "reader_const") . ,(called-cursor h same-frames)) ((load A "reader_const-end") . ,(const-end h same-frames))
									((fact (add (at D 64) (lin 0 (8 E)))) . (iand (Lsyl lrcListBack (iand ,(nat-u h) ,(nat-e h))) (Lsyl blm_baseBits ,end)))
									((load A "reader_slots") . ,(pth filled-o 'anl 'anl 'anr)) ((fact (ltu Z (at T 0))) . ,(on 'anl 'anr 'anr))))))))))))

		# -- The 2 refusals
		(define many-steps (more (apply way-steps many-way) done-steps)) (define room-steps (more (apply way-steps room-way) done-steps))
		(define (refusing h same code)
			(let ((m-h (over h)))
				`(!! iald m (exp (Lsyl (!! lrc_failsWith m ,(num code)) (iand ,(fails m-h) (iand
					(Lsyl blm_sameThen (iand ,(called-gets m-h (over same)) (Lsyl blm_sameLess (iand (Lsyl lrcCountGets ,(sized m-h)) anr)))) (La1i ,(bits-of 64 code)))))))))
		(define many (str "paLT " (number-text most) " " counts))
		(define (refused case) (str "(" here #" /\ " case #") /\ " (called "O" "E") " -> "))
		(define F
			(add-theorem F 'lrcOctMany (append (bind 'O) hyps of-o) (str (refused many) (ok "constant" "O" const-args many-steps))
				(let* ((h (on 'anl 'anl)) (same-frames (on 'anr 'anl)) (o-ready (called-ready h same-frames)))
					(named `(Lsyl (lrw_octetsMany_in hO) (iand ,(walk-ready o-ready (nat-n h)) (iand ,(refusing h same-frames 40)
						,(needs (items-of many-way) (append (counted h same-frames) `(((base D) . (Lsyl lrcOctCursor (iand ,h ,o-ready))) (,count-fact . ,(on 'anl 'anr))))))))))))
		(theorem F lrcListBits ((U E class)) (str #"(pNat U /\ ~ paLT u800000000000 (pAdd U mz)) /\ (pNat E /\ paLT E " (number-text size) #") -> (pNat (pAdd U u40) /\ paLT (pAdd U u40) u10000000000000000) /\ "
				#"(pNat (pAdd (pAdd U u40) (pMul u8 E)) /\ paLT (pAdd (pAdd U u40) (pMul u8 E)) u10000000000000000)")
			(proof (by lia :cert ((#false ((0 1))) (#false ((0 1) (1 8)))))))
		(define F
			(add-theorem F 'lrcOctNoRoom (append (bind 'O) hyps of-o) (str (refused (str "(" few #" /\ paLT (lrc_out A Q) " t0 ")")) (ok "constant" "O" const-args room-steps))
				(let* ((h (on 'anl 'anl)) (same-frames (on 'anr 'anl)) (o-ready (called-ready h same-frames)) (at-u `(Lsyl lrcOctCursor (iand ,h ,o-ready)))
						(bits `(Lsyl lrcListBits (iand (iand ,(nat-u h) (Lsyl ,(on 'anl 'anr) ,at-u)) ,(few-e h)))) (first `(Lsyl blm_bitsOf ,(fst bits))) (end `(Lsyl blm_bitsOf ,(snd bits))))
					(named `(Lsyl (lrw_octetsRoom_in hO) (iand ,(walk-ready o-ready (nat-n h)) (iand ,(refusing h same-frames 41)
						,(needs (items-of room-way)
							(append (counted h same-frames)
								`((,count-fact . ,(on 'anl 'anr 'anl)) ((word Z) . (Lsyl blm_loadBits ,(const-end h same-frames))) ((word T) . ,end) ((word O) . ,first) ((base D) . ,at-u)
									((load A "reader_const") . ,(called-cursor h same-frames)) ((load A "reader_const-end") . ,(const-end h same-frames))
									((fact (add (at D 0) 64)) . (iand ,same ,first)) ((fact (add O (lin 0 (8 E)))) . (iand (Lsyl lrcListBack (iand ,(nat-u h) ,(nat-e h))) ,end))
									((fact (ltu Z T)) . ,(on 'anl 'anr 'anr))))))))))))

		# -- All of them, in steps for each octet
		(define k (let loop ((k 1)) (if (< k (+ copy-steps (+ (* 2 T) (fold (λ (r way) (+ r (apply way-steps way))) 0 (list copied-way back-way zeroed-way const-way many-way room-way))))) (loop (* k 2)) k)))
		(define (all-steps k) (cons (str "(pAdd (pMul " (number-text k) " (ms F)) N)") #false))
		(theorem F lrcListLong ((E F B class)) #"(((pNat E /\ pNat F) /\ pNat B) /\ (pAdd F B = pMul u8 E /\ ~ paLT u8 B)) /\ paLT (pAdd F u1) E -> paLT mz mz" (proof (by lia :cert ((0 -1) (1 1) (2 8)))))
		(theorem F lrcListShort ((E F B class)) #"((pNat E /\ pNat F) /\ pNat B) /\ (pAdd F B = pMul u8 E /\ ~ paLT u8 B) -> ~ paLT (pAdd F u1) E"
			`(Lmpd (La1i em) (eord (exp (sylc absurd (La1i (ordIrrefl ,(bkM-nat 0))) lrcListLong)) (exp anr))))
		(define (most-lemma F name steps steps-by)
			(add-theorem F name '((E F N class)) (str #"((pNat E /\ pNat F) /\ pNat N) /\ ~ paLT (pAdd F u1) E -> pNat " (car (all-steps k)) #" /\ ~ paLT " (car (all-steps k)) " " (car steps)) steps-by))
		(define F (most-lemma F 'lrcConstShort const-steps `(:steps (by lia :cert (#false ((0 ,T)))))))
		(define F (most-lemma F 'lrcManyShort many-steps '(:steps (by lia))))
		(define F (most-lemma F 'lrcRoomShort room-steps '(:steps (by lia))))
		(define F
			(lifted F 'lrcListArgs '() '() `((a A ,(on 'anl)) (e E ,(on 'anr 'anl)) (f F ,(on 'anr 'anr)))
				(λ (a e f) (str "pNat " a #" /\ (pNat " e #" /\ pNat " f ") -> xSet " (words-text (list a (number-text 88) e "mz" "mz" f))))
				(let ((type64 (pS (num 0) (num 64))))
					`(La1i (ax_mp ,(foldr (λ (x r) `(ax_mp ,r (ax_mp (xSetP ,type64 ,x) sxd_consSet))) (num 0) (list V (num 88) V (num 0) (num 0) V)) sxd_from1Set)))))
		(define F
			(add-theorem F 'lrcOctCases (append (bind 'O) hyps of-o) (str here #" /\ " (called "O" "E") " -> " (ok "constant" "O" const-args (all-steps k)))
				(let ((upto (λ (lemma short from given)
							(let ((h `(Lsyl anl ,from)))
								`(Lmpd (Lsyl ,(call lemma 'hO) ,given) (Lsyl (blr_upto hO) (iand (Lsyl lrcListArgs (iand ,(fst (sized h)) (iand ,(nat-e h) ,(nat-f h))))
									(Lsyl ,short (iand (iand (iand ,(nat-e h) ,(nat-f h)) ,(nat-n h)) (Lsyl lrcListShort (iand (iand (iand ,(nat-e h) ,(nat-f h)) ,(nat-b h)) (iand ,(sum h) ,(pads h 'anr 'anr 'anr)))))))))))))
					(named `(Lmpd (La1i em) (eord (exp ,(upto 'lrcOctMany 'lrcManyShort 'anl '(iand (iand anll anr) anlr)))
						(exp (Lmpd (La1i em) (eord
							(exp ,(upto 'lrcOctNoRoom 'lrcRoomShort 'anll '(iand (iand (Lsyl anl anll) (iand anlr anr)) (Lsyl anr anll))))
							(exp ,(upto 'lrcOctConst 'lrcConstShort 'anll '(iand (iand (Lsyl anl anll) (iand anlr anr)) (Lsyl anr anll)))))))))))))

		# -- From the call on
		(define call-steps (more (apply way-steps start-way) (all-steps k)))
		(define slot-of-octets (λ (steps) (ok "octets_slot" "M" '("A" "F" "X" "H") steps)))
		(define q-hyps (filter (λ (h) (not (eq? (car h) 'hE))) hyps))
		(theorem F lrcOneBelow ((J class)) (str #"pNat J /\ paLT (pAdd u1 J) " (number-text size) " -> paLT J " (number-text size)) (proof (by lia :cert ((0 1)))))
		(define F
			(add-theorem F 'lrcOctCall (append (list (filter (λ (v) (not (eq? v 'E))) (car (bind 'J))) (cadr (bind))) q-hyps) (str (here-with "(pAdd u1 J)") #" /\ cgr_shr u8 F J -> " (slot-of-octets call-steps))
				(let* ((h 'anl) (nat-q `(Lsyl ,(on 'anr 'anl) (Lsyl anl anr))) (steps `(sylc pAddNat (sylc pMulNat ,(n k) (Lsyl pSuccNat ,(nat-f h))) ,(nat-n h))))
					(named `(Lsyl (lrw_octetsStart_in hM) (iand ,(walk-ready (ready h) steps) (iand
						(!! iald m (exp (Lsyl (lrcOctCases hM hA hZ hF blm_addSet hB xSetS) (iand ,(over h) anr))))
						,(needs (items-of start-way)
							`(((below F) . ,(few-f h)) ((below J) . (iand ,nat-q (Lsyl lrcOneBelow (iand ,nat-q ,(snd (few-e h)))))) ((word X) . ,(args h 'anl 'anr 'anl)) ((word H) . ,(args h 'anl 'anr 'anr)) ((fact (shr 3 F)) . anr))))))))))
		(define octet-steps (all-steps (* 2 k)))
		(theorem F lrcCallShort ((F N class)) (str #"pNat F /\ pNat N -> pNat " (car octet-steps) #" /\ ~ paLT " (car octet-steps) " " (car call-steps)) (proof (by lia)))
		(theorem F pub lrc_octetsSlot ((P L R M A Q K Y T C F W Z H X V N class) (g s j b set) (hM "xSet M") (hA "xSet A") (hZ "xSet Z") (hF "xSet F")) (str given " -> " (slot-of-octets octet-steps))
			(let* ((g (on 'anl 'anl)) (in (λ steps `(Lsyl ,(apply on steps) ,g))) (nat-of (λ (bits) `(Lsyl anl (Lsyl anr ,bits)))) (few (in 'anl 'anr 'anl 'anl 'anr)) (bits (λ (side) (in 'anl 'anr 'anr 'anl 'anr side))))
				(named `(Lmpd ,(on 'anl 'anl 'anr 'anl 'anr 'anr) (!! opsElim u (exp (Lmpd (Lsyl (!! lrc_padded q r1 z) (Lsyl ,(on 'anl 'anr 'anl 'anl 'anr) anl)) (!! opsElim q (!! opsElim z (exp
					(Lmpd (Lsyl (lrcOctCall hM hA hZ hF xSetS) (iand (iand ,g (iand (Lsyl anr anr) (Lsyl ,(on 'anl 'anl 'anl) (Lsyl anr anl)))) (Lsyl anl anr)))
						(Lsyl (blr_upto hM) (iand
							(Lsyl blr_args4 (iand (Lsyl anl (Lsyl lrc_readyNats ,(in 'anl 'anl 'anl 'anl))) (iand (Lsyl anl ,few) (iand ,(nat-of (bits 'anl)) ,(nat-of (bits 'anr))))))
							(Lsyl lrcCallShort (iand (Lsyl anl ,few) ,(in 'anl 'anl 'anl 'anr))))))))))))))))
))
