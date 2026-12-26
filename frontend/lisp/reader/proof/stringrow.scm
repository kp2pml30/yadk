# The turn of quoted data for a string: the slot of `utf8`, that of its octets, and the constant of both
(define-library (frontend lisp reader proof stringrow)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend baseline proof ways) needs way-steps below-word)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) num-set)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof owns) letters)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof constway) most)
		(only (frontend lisp reader proof frees) far-of slot symbol)
		(only (frontend lisp reader proof quoted) by-ends ordered gets moves)
		(only (frontend lisp reader proof midst) midst-text step)
		(only (frontend lisp reader proof dataways) leaf-ways)
		(only (frontend lisp reader proof waitways) string-way typed-way)
		(only (frontend lisp reader proof plainrows) node-text node-at behind-text goal-text after given way-in items-of fails-behind
			word-of args-of made-of nat-of at-midst constant-call bits-all closed-bits lift binders turn leaf-text leaf-turn leaf-midst leaf-given leaf-node leaf-extra leaf-n behind-then behind-stops)
		(prefix (only (frontend lisp reader proof strings) F) frontend/lisp/reader/proof/strings:)
		(prefix (only (frontend lisp reader proof octetsof) F) frontend/lisp/reader/proof/octetsof:)
		(prefix (only (frontend lisp reader proof plainrows) F) frontend/lisp/reader/proof/plainrows:))
	(export F kept-word order-of)
	(begin
		(define F (unit "frontend/lisp/reader/proof/stringrow"))
		(import-unit F frontend/lisp/reader/proof/strings:F)
		(import-unit F frontend/lisp/reader/proof/octetsof:F)
		(import-unit F frontend/lisp/reader/proof/plainrows:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define old (λ (p) `(Lsyl ,p anl)))
		(define utf8-set (tset (cons 10 (letters (string->list "utf8")))))
		(define bytes-set `(xSetP ,(num-set 4) xSetS))
		(define string-set `(xSetP ,(num-set 11) (xSetP ,utf8-set ,bytes-set)))

		# -- A call for a slot leaves the frames of its callers
		(define slot-frame '(("slot-frame" "bind-frame"))) (define octets-frame '(("octets-frame" "is-frame")))
		(theorem F lrcGetsSlotFrame ((A Q U I Z class)) (str ordered " -> blm_far (lrc_gets A Q) (blm_span (pAdd A blf_reader_slot_frame) (pAdd A blf_reader_bind_frame))") (far-of by-ends gets (list slot symbol) slot-frame))
		(theorem F lrcGetsOctetsFrame ((A Q U I Z class)) (str ordered " -> blm_far (lrc_gets A Q) (blm_span (pAdd A blf_reader_octets_frame) (pAdd A blf_reader_is_frame))") (far-of by-ends gets (list slot symbol) octets-frame))
		(define (order-of ready placed) `(Lsyl lrcPlacedOrder (iand ,ready ,placed)))
		# the word at K of a frame behind a call, from SAME and what it was; X is a name that isn't used
		(define (kept-word x order same k word)
			(let ((frame (if (< k 5000) (cons 'lrcGetsSlotFrame slot-frame) (cons 'lrcGetsOctetsFrame octets-frame))))
				`(Lmpd ,word (Lsyl (!! blr_wordStays ,x blm_addSet) (iand ,same (iand (Lsyl blr_fieldNat (iand ,(pth order 'anl 'anl) ,(n k))) ,((by-ends 'far-word) order k `(Lsyl ,(car frame) ,order) (cdr frame))))))))
		(define (word-text o k x) (str "mem_raw_loadRel " o " (pAdd A " (number-text k) ") u8 " x))
		(define data "(lp_utf8 l)")
		(define then-text (str "(" (behind-text data) #" /\ pNat N)"))
		(define during (str "(lrc_placed A Q U I /\\ " (midst-text "M1" "f" "q" "r") ")"))

		# -- Behind `octets-slot`: z is the slot of the octets l, and a that of `utf8`
		(define made (made-of "String"))
		(define typed-steps (after typed-way (str "(pAdd " (number-text 128) " " (after made "N") ")")))
		(define (nat-typed nat-n) `(sylc pAddNat ,(n (apply way-steps typed-way)) (sylc pAddNat ,(n 128) ,((nat-of made) nat-n))))
		(define F
			(add-theorem F 'lrcStringTyped (list '(P L R M M1 A Q K U I Y T C N class) '(g s f q r z a l b set) '(bound o m t w x u set) '(hM1 "xSet M1") '(hA "xSet A"))
				(str "((" during #" /\ (pr z (lp_bytes l) e. f /\ (pr a ln_utf8 e. f /\ " (word-text "M1" 5560 "a") #"))) /\ " then-text ") -> blp_leads P L R " (word-of (cadr typed-way)) " M1 " (args-of "z") " b " typed-steps)
				(let* ((placed (on 'anl 'anl 'anl)) (midst (on 'anl 'anl 'anr)) (ready (at-midst 'ready midst)) (has (at-midst 'has midst)) (nat-n (on 'anr 'anr)) (z-in (on 'anl 'anr 'anl)) (a-in (on 'anl 'anr 'anr 'anl)) (a-at (on 'anl 'anr 'anr 'anr))
						(bits (λ (d-set in) (below-word (+ most 1) `(Lsyl (lrc_slotLow xSetS xSetS xSetS xSetS ,d-set) (iand (iand ,has ,(at-midst 'count midst)) ,in)))))
						(slot-in (λ (d-set in) `(iand (Lsyl anr (Lsyl (lrc_slotIn xSetS xSetS xSetS xSetS ,d-set) (iand ,(old has) ,(old in)))) ,(old in))))
						(midst-o (step 'x '(xSetS xSetS) (old placed) (old midst) '(("const-frame" "slot-frame")) (on 'anr 'anl))))
					(named `(Lmpd
						(Lsyl (,(way-in typed-way) hM1) (iand (Lsyl lrc_readyWalk (iand ,ready (sylc pAddNat ,(n 128) ,((nat-of made) nat-n)))) (iand
							(!! iald o (exp ,(constant-call "String" string-set (old placed) midst-o (old `(Lsyl anl (Lsyl anl (Lsyl lrc_hasSizes ,has))))
								(bits-all (closed-bits 87) (old (bits utf8-set a-in)) (old (bits bytes-set z-in)) (closed-bits 7)) (on 'anr 'anr)
								`(Lsyl (lrc_putsTyped xSetS xSetS ,utf8-set ,bytes-set) (iand ,(slot-in utf8-set a-in) ,(slot-in bytes-set z-in))) (old (on 'anr 'anl 'anl)) (old (on 'anr 'anl 'anr)) (old nat-n))))
							,(needs (items-of typed-way) `(((word S) . ,(bits bytes-set z-in)) ((load A 5560) . ,a-at))))))
						(Lsyl lrw_stringTyped_go (Lsyl lrc_readyLayout ,ready)))))))

		# -- Behind `slot-of`: z is the slot of `utf8`. The string v at the quote p is that of the node X
		(define string-text #"(bytes_seq l v /\ lrc_copied T (ms p) v l)")
		(define place-text "lrn_slot M (lrc_nodes A Q) X (Tb1 u1) p")
		(define octets-steps (str "(pAdd (pMul u200 (ms v)) " typed-steps ")"))
		(define slot-steps (after string-way octets-steps))
		(theorem F lrcTypedMore ((N class)) (str "pNat N -> pNat " typed-steps #" /\ ~ paLT " typed-steps " N") (proof (by lia)))
		(theorem F lrcStringSlotMore ((N v class)) (str #"pNat N /\ pNat v -> pNat " slot-steps #" /\ ~ paLT " slot-steps " N") (proof (by lia)))
		(theorem F lrcOctetsFew ((V Q class)) #"(pNat V /\ (pNat Q /\ paLT Q u10000000)) /\ ~ paLT Q V -> paLT V u20000000" (proof (by lia :cert ((1 1) (0 1)))))
		(define (nat-bits p) `(Lsyl anl (Lsyl anr ,p)))
		(define F
			(add-theorem F 'lrcStringSlot (list '(P L R M M1 A Q K U I Y T C X E N class) '(g s f q r z p v l b set) '(bound o m f1 p1 r1 z1 t w x h y e c u i k set) '(hM1 "xSet M1") '(hA "xSet A"))
				(str "(((lrc_ready P L M A Q K /\\ " during #") /\ (pr z ln_utf8 e. f /\ (" (word-text "M1" 3896 node-at) #" /\ " (word-text "M1" 3904 "v") #"))) /\ ((" node-text #" /\ " place-text #") /\ " string-text #")) /\ " then-text
					" -> blp_leads P L R " (word-of (cadr string-way)) " M1 " (args-of "z") " b " slot-steps)
				(let* ((placed (on 'anl 'anl 'anl 'anr 'anl)) (midst (on 'anl 'anl 'anl 'anr 'anr)) (ready (at-midst 'ready midst)) (has (at-midst 'has midst)) (count (at-midst 'count midst)) (z-in (on 'anl 'anl 'anr 'anl))
						(node (on 'anl 'anr 'anl 'anl)) (seq (on 'anl 'anr 'anr 'anl)) (copied (on 'anl 'anr 'anr 'anr)) (nat-v `(Lsyl bytes_nat ,seq)) (nat-n (on 'anr 'anr))
						(place `(Lsyl lrcSlotTo3 (Lsyl (lrc_writtenSlot xSetS) (iand (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,placed) ,(pth midst 'anl 'anl 'anl)) ,node) (iand (La1i (iani ,(bkM-nat 3) ,(bkM-lt 3 4))) ,(on 'anl 'anr 'anl 'anr))))))
						(nats `(Lsyl lrc_readyNats ,ready)) (nat-p (nat-bits `(Lsyl blm_loadBits ,place))) (text (pth `(Lsyl lrc_hasParts ,has) 'anl 'anl 'anr))
						(fits `(Lsyl lrc_stringFits (iand (iand ,text ,copied) (iand ,nat-p ,(snd nats)))))
						# 3 facts behind these: the text at h in an arena up to y, and the 2 sums
						(l3 (λ (p) (lift 3 p))) (words (on 'anl 'anl 'anr)) (field (pth words 'anl 'anl 'anl)) (area (pth words 'anl 'anl 'anr)) (ends (pth words 'anl 'anr)) (apart (pth words 'anr 'anl)) (octets (pth words 'anr 'anr))
						(nat-h (nat-bits `(Lsyl blm_loadBits ,(on 'anr 'anl 'anl 'anl)))) (sums `(iand ,(on 'anl 'anr) anr)) (bits-c (on 'anr 'anr)) (here (l3 `(iand ,ready ,placed)))
						(source `(Lsyl (!! lrc_stringSource i k t u) (iand
							(iand (iand (iand ,area ,octets) (Lsyl lrc_textFar (iand (iand (iand ,(l3 (fst nats)) ,(pth ends 'anr 'anl)) (iand ,(pth area 'anl 'anl 'anl) (sylc pAddNat ,(pth area 'anl 'anl 'anl) ,(pth area 'anl 'anl 'anr)))) ,apart)))
								(iand (iand ,(l3 nat-p) ,(l3 nat-v)) ,(l3 copied))) ,sums)))
						(within `(Lsyl (lrc_writesIn xSetS) (iand ,here ,ends))) (gets-in `(Lsyl (!! lrcLessThen i k) (iand (Lsyl lrcGetsWrites (Lsyl lrcPlacedEnds (iand ,here ,ends))) ,within)))
						# in the memory o of the call
						(placed-o (old (l3 placed))) (midst-o (step 'x '(xSetS xSetS) placed-o (old (l3 midst)) octets-frame (on 'anr 'anl))) (ready-o (at-midst 'ready midst-o))
						(moved `(Lsyl lrc_movesSame (iand ,(old here) (Lsyl blm_sameLess (iand ,((by-ends 'less) (old (l3 (order-of ready placed))) octets-frame moves) ,(on 'anr 'anl)))))))
					(named `(Lmpd ,text (!! opsElim h (!! opsElim y (exp (Lmpd (Lsyl (!! lrcTurned e) (sylc pAddNat ,nat-h ,(old nat-p))) (!! opsElim e (exp
						(Lmpd (Lsyl (!! lrcTurned c) (sylc pAddNat ,(nat-bits (on 'anr 'anr)) ,(n 1))) (!! opsElim c (exp
							(Lmpd
								(Lsyl (,(way-in string-way) hM1) (iand (Lsyl lrc_readyWalk (iand ,(l3 ready) (sylc pAddNat (sylc pMulNat ,(n 512) (Lsyl pSuccNat ,(l3 nat-v))) ,(l3 (nat-typed nat-n))))) (iand
									(!! iald o (exp (Lsyl (lrc_octetsSlot xSetS hA xSetS xSetS) (iand
										(iand (iand (iand ,ready-o ,(old (l3 (nat-typed nat-n)))) (iand ,(at-midst 'has midst-o) ,(at-midst 'count midst-o))) (iand
											(iand (iand ,(old (l3 seq)) (iand ,(old (l3 nat-v)) ,(old (l3 `(Lsyl lrcOctetsFew (iand (iand ,nat-v ,(pth ready 'anl 'anl 'anr)) ,fits))))))
												(Lsyl lrc_sourceMoves (iand (iand (Lsyl blm_sameLess (iand ,(old within) ,moved)) ,(old gets-in)) ,(old source))))
											(iand (iand ,(old `(Lsyl (lrc_fromPut xSetS) (iand (La1i pZeroNat) (Lsyl blm_zero ,(nat-bits bits-c))))) (iand ,(old bits-c) ,(closed-bits 0))) ,(on 'anr 'anr 'anl))))
										(iand
											(!! iald m (!! iald f1 (!! iald p1 (!! iald r1 (!! iald z1 (exp (Lsyl (!! lrcStringTyped o h y e w u xSetS hA) (iand
												(iand
													(iand ,(old placed-o) (Lsyl (!! lrc_midstGets x hA) (iand (iand ,(old placed-o) ,(old midst-o)) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anl)))))
													(iand ,(on 'anr 'anr 'anr) (iand (Lsyl (lrcLessAll xSetS ,utf8-set) (iand ,(on 'anr 'anr 'anl 'anl) ,(lift 5 z-in)))
														,(kept-word 'x (lift 5 (order-of ready placed)) (on 'anr 'anl 'anl) 5560 (old (on 'anr 'anr 'anr))))))
												,(lift 5 'anr)))))))))
											,(fails-behind 'm 'w placed-o midst-o (lift 4 (on 'anr 'anl 'anr)) (lift 4 `(Lsyl lrcTypedMore ,nat-n))))))))
									,(needs (items-of string-way)
										`(((word S) . ,(l3 (below-word (+ most 1) `(Lsyl (lrc_slotLow xSetS xSetS xSetS xSetS ,utf8-set) (iand (iand ,has ,count) ,z-in))))) ((base X) . ,(l3 `(Lsyl lrc_nodeArea (iand ,ready ,node))))
											((load A 3896) . ,(l3 (on 'anl 'anl 'anr 'anr 'anl))) ((load A 3904) . ,(l3 (on 'anl 'anl 'anr 'anr 'anr))) ((word V) . ,(l3 `(Lsyl blm_loadBits ,(on 'anl 'anl 'anr 'anr 'anr))))
											((word H) . (Lsyl blm_loadBits ,field)) ((word C) . ,(l3 `(Lsyl blm_loadBits ,place))) ((word B) . ,(on 'anl 'anr 'anr)) ((word O) . ,bits-c)
											((load A "reader_text") . (Lsyl lrcTextWord (iand ,(l3 ready) ,field))) ((load X 24) . ,(l3 place)) ((fact (add H C)) . ,(on 'anl 'anr)) ((fact (add B 1)) . anr))))))
								(Lsyl lrw_stringOctets_go (Lsyl lrc_readyLayout ,(l3 ready))))))))))))))))))

		# -- The turn
		(define F
			(lifted F 'lrc_slotRuns '(P L R M A Q K Y T C W N) '((g s j b set) (hM "xSet M") (hA "xSet A")) '((i I) (d D))
				(λ (i d) (str #"(((lrc_ready P L M A Q K /\ pNat N) /\ (lrc_has M A Q Y T g s j /\ lrc_count M A C j)) /\ (lrn_symbol Y " i " " d #" /\ lrc_field M A blf_reader_slot_frame W)) /\ (lrc_gives P L R M A Q Y T g s C " d
					#" W N b /\ lrc_fails P L R M A Q N b) -> blp_ok P L R bln_slot_of M (sxd_from1 (cgr_w A (cgr_w " i " mz))) b (pAdd u100 N)")) '(lrc_slotOfRuns hM hA)))
		(define way (caddr leaf-ways))
		(define all-steps (after way (str "(pAdd " (number-text 256) " " slot-steps ")")))
		(theorem F lrcStringMore ((Q N v class)) (str #"pNat Q /\ (pNat N /\ (pNat v /\ ~ paLT Q v)) -> pNat " turn #" /\ ~ paLT " turn " " all-steps) (proof (by lia :cert (#false ((0 512))))))
		(theorem F lrcThenC ((P L R M A Q I Y T C G S D E N class) (b set)) "D = E -> (lrc_then P L R M A Q I Y T C G S D N b <-> lrc_then P L R M A Q I Y T C G S E N b)" (proof (by congr)))
		(define (more-binders sets) (let ((b (binders sets))) (append (list (car b) (cadr b) (caddr b)) '((bound f1 p1 r1 z1 n1 i k set)) (cdddr b))))
		(define F
			(add-theorem F 'lrcStringRow (more-binders '(v p l)) (str (leaf-text 2 (str "(d = " data #" /\ (" place-text #" /\ " string-text "))") "v") " -> " (goal-text turn))
				(let* ((midst (leaf-midst (car slot-frame))) (placed (lift 2 (given leaf-given 'placed))) (nat-n leaf-n) (string (snd (snd leaf-extra))) (place (fst (snd leaf-extra))) (nat-v `(Lsyl bytes_nat ,(fst string)))
						(nat-p (nat-bits `(Lsyl blm_loadBits (Lsyl lrcSlotTo3 ,place)))) (fits `(Lsyl lrc_stringFits (iand (iand ,(given leaf-given 'text) ,(snd string)) (iand ,nat-p ,(snd (given leaf-given 'nats))))))
						(more `(Lsyl lrcStringSlotMore (iand ,nat-n ,nat-v))) (has (at-midst 'has midst)) (l3 (λ (p) (lift 3 p)))
						(then `(iand (mpbid (Lsyl lrcThenC ,(fst leaf-extra)) ,behind-then) ,behind-stops))
						(kept (λ (k word) (kept-word 'x (l3 (order-of (given leaf-given 'ready) (given leaf-given 'placed))) (on 'anr 'anl 'anl) k (old word)))))
					(named (leaf-turn way 'lrcStringMore `(iand ,nat-n (iand ,nat-v ,fits)) `(sylc pAddNat ,(n 256) ,(fst more))
						`(Lsyl (lrc_slotRuns xSetS hA ,(num-set 0) ,utf8-set) (iand
							(iand (iand (iand ,(at-midst 'ready midst) ,(lift 2 (fst more))) (iand ,has ,(at-midst 'count midst)))
								(iand (Lsyl lrc_symbolUtf8 ,(pth `(Lsyl lrc_hasParts ,has) 'anl 'anr 'anl 'anr 'anl)) ,(on 'anr 'anr 'anr 'anl)))
							(iand
								(!! iald m (!! iald f (!! iald q (!! iald r (!! iald z (exp (Lsyl (!! lrcStringSlot o n1 f1 p1 r1 z1 t w x h y e c u i k xSetS hA) (iand
									(iand
										(iand (iand ,(l3 (given leaf-given 'ready)) (iand ,(old placed) (Lsyl (!! lrc_midstGets x hA) (iand (iand ,(old placed) ,(old midst)) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anl))))))
											(iand ,(on 'anr 'anr 'anr) (iand ,(kept 3896 (on 'anr 'anr 'anr 'anr 'anl)) ,(kept 3904 (on 'anr 'anr 'anr 'anr 'anr)))))
										(iand (iand ,(l3 leaf-node) ,(l3 place)) ,(l3 string)))
									(iand ,(l3 then) ,(l3 nat-n)))))))))) ,(fails-behind 'm 'w placed midst (lift 2 behind-stops) (lift 2 more))))))))))
		(define F
			(add-theorem F 'lrc_stringRow (more-binders '(v p)) (str (leaf-text 2 (str "(" place-text #" /\ lrn_string T v p d)") "v") " -> " (goal-text turn))
				(named `(Lmpd (Lsyl (!! lrc_stringOf a) ,(snd leaf-extra)) (!! opsElim a (exp (Lsyl (!! lrcStringRow o m f q r t z w x h c e y u f1 p1 r1 z1 n1 i k hM hA) (iand
					(iand ,(on 'anl 'anl 'anl) (iand ,(on 'anr 'anl) (iand ,(old (fst leaf-extra)) ,(on 'anr 'anr)))) ,(on 'anl 'anr)))))))))
))
