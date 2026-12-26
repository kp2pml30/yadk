# The turns of quoted data that make 1 constant without octets: a symbol, a number, a pair. And what is behind each call
(define-library (frontend lisp reader proof plainrows)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof walk) bits-of)
		(only (backend baseline proof ways) needs way-steps below-word)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) num-set)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof constway) most)
		(only (frontend lisp reader proof quoted) by-ends moves)
		(only (frontend lisp reader proof midst) midst-text item-needs node-needs row-steps)
		(only (frontend lisp reader proof dataways) leaf-ways pair-way)
		(only (frontend lisp reader proof waitways) made-ways)
		(prefix (only (frontend lisp reader proof dataways) F) frontend/lisp/reader/proof/dataways:)
		(prefix (only (frontend lisp reader proof waitways) F) frontend/lisp/reader/proof/waitways:)
		(prefix (only (frontend lisp reader proof midst) F) frontend/lisp/reader/proof/midst:))
	(export F given-text item-text node-text node-at slots-text behind-text goal-text after given opened way-in items-of of-item of-node first-midst behind fails-behind finished
		word-of args-of made-of nat-of at-midst constant-call bits-all closed-bits lift binders turn popped leaf-text leaf-turn leaf-midst leaf-given leaf-node leaf-slots leaf-extra leaf-n
		behind-then behind-stops)
	(begin
		(define F (unit "frontend/lisp/reader/proof/plainrows"))
		(import-unit F frontend/lisp/reader/proof/dataways:F)
		(import-unit F frontend/lisp/reader/proof/waitways:F)
		(import-unit F frontend/lisp/reader/proof/midst:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define old (λ (p) `(Lsyl ,p anl)))
		(define items-of (λ (way) (list-ref way 2)))
		(define (way-in way) (string->symbol (str (car way) "_in")))
		(define (after way then) (str "(pAdd " (number-text (apply way-steps way)) " " then ")"))

		# -- The slot of a constant is a small number
		(define most1 (number-text (+ most 1)))
		(theorem F lrcSlotLess ((z r class)) (str #"(pNat z /\ paLT z r) /\ (pNat r /\ paLT r " most1 #") -> pNat z /\ paLT z " most1) (proof (by lia :cert (#false ((0 1) (1 1))))))
		(define (in-has h r v z d) (str "lrc_has M A Q Y T " h " " r " " v #" /\ pr " z " " d " e. " h))
		(theorem F lrcSlotInSet ((M A Q Y T class) (h r v z d set) (bound u set)) (str (in-has "h" "r" "v" "z" "d") #" -> pNat z /\ paLT z r")
			(named `(Lmpd ,(on 'anl 'anr 'anr) (!! opsElim u (exp (Lsyl lrcRowMember (iand (iand (Lsyl anl (Lsyl lrcRowOf ,(on 'anr 'anr 'anr 'anl))) (Lsyl anl (Lsyl anl (Lsyl lrc_hasSizes ,(on 'anl 'anl))))) ,(on 'anl 'anr))))))))
		(define F (lifted F 'lrc_slotIn '(M A Q Y T) '() '((h H) (r J) (v V) (z Z) (d D)) (λ (h r v z d) (str (in-has h r v z d) " -> pNat " z #" /\ paLT " z " " r)) '(!! lrcSlotInSet u)))
		(theorem F lrc_slotLow ((M A Q Y T C H J V Z D class) (hH "xSet H") (hJ "xSet J") (hV "xSet V") (hZ "xSet Z") (hD "xSet D"))
			(str #"(lrc_has M A Q Y T H J V /\ lrc_count M A C V) /\ pr Z D e. H -> pNat Z /\ paLT Z " most1)
			(let ((sizes `(Lsyl lrc_hasSizes ,(on 'anl 'anl))))
				`(Lsyl lrcSlotLess (iand (Lsyl (lrc_slotIn hH hJ hV hZ hD) (iand ,(on 'anl 'anl) anr)) (Lsyl lrcSlotBound (iand (Lsyl anr ,(on 'anl 'anr)) (iand ,(pth sizes 'anl 'anl) (Lsyl anr ,sizes))))))))

		# -- Behind the call for the constant D: its slot z goes to `made`, and all goes on
		(theorem F lrc_readyLayout ((P L M A Q K class)) #"lrc_ready P L M A Q K -> yb_layout P L /\ blb_has P" (named (on 'anl 'anl 'anl 'anl)))
		(define args "(sxd_from1 (cgr_w A mz))")
		(define args-of (λ (z) (str "(sxd_from1 (cgr_w A (cgr_w " z " mz)))")))
		(define tags '("Symbol" "Number" "String" "Octets" "Pair"))
		(define (behind-name tag) (string->symbol (str "lrcBehind" tag)))
		(define word-of (λ (block) (str "(blm_word L bln_" (mm0-name block) ")")))
		(define behind-given (str #"((lrc_placed A Q U I /\ " (midst-text "M1" "H" "J" "V") #") /\ pr z D e. H) /\ (lrc_then P L R M A Q I Y T C g s D N b /\ pNat N)"))
		(define (behind-way F tag way)
			(let* ((midst (on 'anl 'anl 'anr)) (ready (pth midst 'anl 'anl 'anr)) (kept (pth midst 'anl 'anr)))
				(add-theorem F (behind-name tag) '((P L R M M1 A Q K U I Y T C D N H J V class) (g s z b set) (bound o x set) (hM1 "xSet M1") (hA "xSet A") (hD "xSet D") (hH "xSet H") (hJ "xSet J") (hV "xSet V"))
					(str behind-given " -> blp_leads P L R " (word-of (cadr way)) " M1 " (args-of "z") " b " (after way "N"))
					`(Lmpd
						(Lsyl (,(way-in way) hM1) (iand (Lsyl lrc_readyWalk (iand ,ready ,(on 'anr 'anr))) (iand
							(!! iald o (exp (Lsyl (!! lrc_midstMade o x hA hH hJ hV) (iand (iand ,(old 'anl) ,(on 'anl 'anr 'anl)) anr))))
							,(needs (items-of way) `(((word S) . ,(below-word (+ most 1) `(Lsyl (lrc_slotLow hH hJ hV xSetS hD) (iand (iand ,(pth kept 'anl 'anl) ,(snd kept)) ,(on 'anl 'anr))))))))))
						(Lsyl ,(string->symbol (str (car way) "_go")) (Lsyl lrc_readyLayout ,ready))))))
		(define F (fold (λ (F p) (behind-way F (car p) (cdr p))) F (zip cons tags made-ways)))
		(define (made-of tag) (let loop ((ts tags) (ws made-ways)) (if (equal? (car ts) tag) (car ws) (loop (cdr ts) (cdr ws)))))
		# TAG at the names of 2 bound variables, from proofs of `lrc_placed`, `lrc_midst`, the slot, `lrc_then` and `pNat N`; SETS prove M1 D H J V
		(define (behind tag o x sets placed midst slot then nat-n)
			`(Lsyl (!! ,(behind-name tag) ,o ,x ,(car sets) hA ,@(cdr sets)) (iand (iand (iand ,placed ,midst) ,slot) (iand ,then ,nat-n))))
		# a refusal of a call, with X steps left and not fewer than N
		(theorem F lrcBehindFails ((P L R M M1 A Q K U I Y T C N X H J V class) (g s b set) (bound o w t u set))
			(str #"((lrc_placed A Q U I /\ " (midst-text "M1" "H" "J" "V") #") /\ (lrc_stops P L R M A Q I N b /\ (pNat X /\ ~ paLT X N))) /\ (blm_same (lrc_gets A Q) M1 o /\ yb_bits u40 w) -> blp_ok P L R lrc_unreadable o (lrc_two A w) b X")
			(let* ((midst (on 'anl 'anl 'anr)) (ready (pth midst 'anl 'anl 'anr)))
				`(Lmpd
					(Lsyl (!! lrcStopsSet o w) (iand ,(on 'anl 'anr 'anl) (iand (Lsyl blm_sameThen (iand ,(pth midst 'anl 'anl 'anl) (Lsyl lrc_getsSame (iand (iand ,ready ,(on 'anl 'anl 'anl)) ,(on 'anr 'anl))))) ,(on 'anr 'anr))))
					(Lsyl (!! blr_upto t u xSetS) (iand (Lsyl blr_args2 (iand (Lsyl anl (Lsyl lrc_readyNats ,ready)) (Lsyl anl (Lsyl anr ,(on 'anr 'anr))))) ,(on 'anl 'anr 'anr))))))
		# MORE proves that the steps are a number and not fewer than N
		(define (fails-behind o w placed midst stops more)
			`(!! iald ,o (!! iald ,w (exp (Lsyl (!! lrcBehindFails ,o ,w t u) (iand (iand (iand ,(old placed) ,(old midst)) (iand ,(old stops) ,(old more))) anr))))))

		# -- What a turn begins with
		(define given-text #"(((lrc_ready P L M A Q K /\ pNat N) /\ (lrc_placed A Q U I /\ ~ paLT (lrc_consts_at A Q) (pAdd I u40))) /\ (lrc_consts M A Q Y T g s j /\ lrc_count M A C j))")
		(define (item-text what node) (str #"(lrc_top M A (pAdd I u40) /\ (mem_raw_loadRel M I u8 " (number-text what) #" /\ mem_raw_loadRel M (pAdd I u8) u8 " node "))"))
		(define node-text #"((pNat X /\ paLT X E) /\ (pNat E /\ ~ paLT (pAdd (pMul u2 Q) u2) E))")
		(define node-at "(lrn_at (lrc_nodes A Q) X)")
		(define (slots-text kind value) (str "(lrn_slot M (lrc_nodes A Q) X mz " (number-text kind) #" /\ lrn_slot M (lrc_nodes A Q) X u1 " value ")"))
		(define (behind-text d) (str "(lrc_then P L R M A Q I Y T C g s " d #" N b /\ lrc_stops P L R M A Q I N b)"))
		(define (goal-text steps) (str "blp_ok P L R lrc_next M " args " b " steps))
		# from a proof of `given-text`
		(define (given p what)
			(let ((g (λ steps (apply pth (cons p steps)))))
				(case what
					((ready) (g 'anl 'anl 'anl)) ((nat-n) (g 'anl 'anl 'anr)) ((placed) (g 'anl 'anr 'anl)) ((fits) (g 'anl 'anr 'anr)) ((consts) (g 'anr 'anl)) ((has) (g 'anr 'anl 'anl)) ((count) (g 'anr 'anr))
					((nats) `(Lsyl lrc_readyNats ,(g 'anl 'anl 'anl))) ((text) (pth `(Lsyl lrc_hasParts ,(g 'anr 'anl 'anl)) 'anl 'anl 'anr)) ((nat-s) (pth `(Lsyl lrc_hasSizes ,(g 'anr 'anl 'anl)) 'anl 'anl))
					(else (error "plainrows: not given" what)))))
		(define (of-item k g item) (item-needs k (given g 'ready) (given g 'placed) (given g 'fits) (given g 'has) (fst item) (fst (snd item)) (snd (snd item))))
		(define (of-node g node slots seen) (node-needs (given g 'ready) node (and slots (fst slots)) (and slots (snd slots)) (pth seen 'anl 'anl) (pth seen 'anl 'anr) (snd seen)))
		# with the start of the text, the place of the node and its octet: INNER is given a proof of what they are
		(define (opened g node inner) `(Lmpd (Lsyl (!! lrc_nodePlace h c e w) (iand (iand ,(given g 'ready) ,node) ,(given g 'text))) (!! opsElim h (!! opsElim c (!! opsElim e (exp ,(inner 'anr)))))))
		# `lrc_midst` in the memory behind a way that changes SPANS, from SAME and TOP there
		(define (first-midst g spans same top)
			(let ((order `(Lsyl lrcPlacedOrder (iand ,(given g 'ready) ,(given g 'placed)))))
				`(Lsyl (lrc_midstFirst hA) (iand (iand (iand ,(given g 'ready) ,(given g 'placed)) (iand ,(given g 'consts) ,(given g 'count))) (iand (Lsyl blm_sameLess (iand ,((by-ends 'less) order spans moves) ,same)) ,top)))))
		# STEPS up to those of a turn, by the lemma MORE
		(define (finished more p nats nat-n) `(Lmpd ,p (Lsyl (!! blr_upto y u hM) (iand (Lsyl blr_args1 ,(fst nats)) (Lsyl ,more (iand ,(snd nats) ,nat-n))))))

		# -- The rows
		(define popped '(("begun" "number") ("todo" "todos")))
		(define turn "(pAdd (lrc_turn Q) N)")
		(define bounds '(bound o m f q r t z w x h c e y u set))
		(define G (on 'anl 'anl))
		(define behind-then (on 'anr 'anl)) (define behind-stops (on 'anr 'anr))
		(define (lift k p) (if (= k 0) p (old (lift (- k 1) p))))

		(define (steps-of way made call) (after way (str "(pAdd " (number-text call) " " (after made "N") ")")))
		(define symbol-steps (steps-of (car leaf-ways) (made-of "Symbol") 256))
		(define F (row-steps F 'lrcSymbolMore symbol-steps))
		(define (nat-of made) (λ (nat-n) `(sylc pAddNat ,(n (apply way-steps made)) ,nat-n)))
		(define leaf-text (λ (kind extra value) (str "((" given-text #" /\ (" (item-text 11 node-at) #" /\ (" node-text #" /\ " (slots-text kind value) #"))) /\ " extra #") /\ " (behind-text "d"))))
		(define leaf-item (on 'anl 'anl 'anr 'anl)) (define leaf-node (on 'anl 'anl 'anr 'anr 'anl)) (define leaf-slots (on 'anl 'anl 'anr 'anr 'anr)) (define leaf-extra (on 'anl 'anr)) (define leaf-given (on 'anl 'anl 'anl))
		# up to the call, for a proof that its STEPS are a number: FORALL is of what holds in its memory o, 2 facts behind the theorem's. MORE needs NATS besides `pNat Q`
		(define (leaf-turn way more nats steps forall)
			(finished more
				(opened leaf-given leaf-node (λ (seen)
					`(Lsyl (,(way-in way) hM) (iand (Lsyl lrc_readyWalk (iand ,(old (given leaf-given 'ready)) ,(old steps)))
						(iand (!! iald o (exp ,forall)) ,(needs (items-of way) (append (of-item 11 (old leaf-given) (old leaf-item)) (of-node (old leaf-given) (old leaf-node) (old leaf-slots) seen))))))))
				(given leaf-given 'nats) nats))
		(define leaf-n (given leaf-given 'nat-n))
		(define (called k made) `(sylc pAddNat ,(n k) ,((nat-of made) leaf-n)))
		(define (leaf-midst frame) (first-midst (lift 2 leaf-given) (append popped (list frame)) (on 'anr 'anl) (on 'anr 'anr 'anl)))
		(define (at-midst what midst) (case what ((ready) (pth midst 'anl 'anl 'anr)) ((has) (pth midst 'anl 'anr 'anl 'anl)) ((count) (pth midst 'anl 'anr 'anr)) (else (error "plainrows: not there" what))))
		(define binders (λ (more) (list '(P L R M A Q K U I Y T C X E N class) (append '(g s j) (append more '(d b set))) bounds '(hM "xSet M") '(hA "xSet A"))))
		(define F
			(add-theorem F 'lrc_symbolRow (binders '(i)) (str (leaf-text 0 "lrn_symbol Y i d" "i") " -> " (goal-text turn))
				(let* ((made (made-of "Symbol")) (midst (leaf-midst '("slot-frame" "bind-frame"))) (placed (lift 2 (given leaf-given 'placed))) (nat-n (lift 2 (given leaf-given 'nat-n))))
					(car (list (leaf-turn (car leaf-ways) 'lrcSymbolMore leaf-n (called 256 made)
						`(Lsyl (lrc_slotOfRuns xSetS hA) (iand
							(iand (iand (iand ,(at-midst 'ready midst) ,((nat-of made) nat-n)) (iand ,(at-midst 'has midst) ,(at-midst 'count midst))) (iand ,(lift 2 leaf-extra) ,(on 'anr 'anr 'anr)))
							(iand
								(!! iald m (!! iald f (!! iald q (!! iald r (!! iald z (exp ,(behind "Symbol" 't 'u '(xSetS xSetS xSetS xSetS xSetS) (old placed)
									`(Lsyl (!! lrc_midstGets x hA) (iand (iand ,(old placed) ,(old midst)) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anl)))) (on 'anr 'anr 'anr) (lift 3 behind-then) (old nat-n))))))))
								,(fails-behind 'm 'w placed midst (lift 2 behind-stops) `(Lsyl lrcStepsMore (iand ,(n (apply way-steps made)) ,nat-n))))))))))))

		# the call of `constant` in the memory O of MIDST gives the slot s to D, the constant of PUTS, and TAG is behind it
		(define (constant-call tag d-set placed midst nat-s bits frame puts then stops nat-n)
			(let* ((made (made-of tag)) (nats `(Lsyl lrc_readyNats ,(at-midst 'ready midst))) (gets (λ (p) `(Lsyl blm_sameLess (iand (Lsyl lrc_takesGets ,(old nats)) ,p)))))
				`(Lsyl (lrc_constant xSetS hA ,d-set) (iand
					(iand (iand (iand ,(at-midst 'ready midst) ,((nat-of made) nat-n)) (iand ,(at-midst 'has midst) ,(at-midst 'count midst))) (iand ,bits (iand ,frame ,puts)))
					(iand
						(!! iald m (exp ,(behind tag 't 'u `(xSetS ,d-set (lnAddSet xSetS (xSetP xSetS ,d-set)) obl_msSet obl_msSet) (old placed)
							`(Lsyl (!! lrc_midstGets x hA) (iand (iand ,(old placed) ,(old midst)) (iand (iand ,(gets (on 'anr 'anl)) ,(on 'anr 'anr))
								(iand (La1i (lrcLessMore xSetS ,d-set)) (iand (iand ,(old nat-s) (Lsyl anl (Lsyl lrcMoreSlots ,(old nat-s)))) (Lsyl anr (Lsyl lrcMoreSlots ,(old nat-s)))))))) `(La1i (lrc_plusIn xSetS ,d-set)) (old then) (old nat-n))))
						(!! iald m (!! iald w (exp (Lsyl (!! lrcBehindFails m w t u) (iand (iand (iand ,(old placed) ,(old midst)) (iand ,(old stops) (Lsyl lrcStepsMore (iand ,(n (apply way-steps made)) ,(old nat-n))))) (iand ,(gets (on 'anr 'anl)) ,(on 'anr 'anr))))))))))))
		(define (bits-all . ps) `(iand (iand ,(car ps) ,(cadr ps)) (iand ,(caddr ps) ,(cadddr ps))))
		(define (closed-bits k) `(La1i ,(bits-of 64 k)))
		(define number-steps (steps-of (cadr leaf-ways) (made-of "Number") 128))
		(define F (row-steps F 'lrcNumberMore number-steps))
		(define F
			(add-theorem F 'lrc_numberRow (binders '(v)) (str (leaf-text 1 "lrn_integer v d" "v") " -> " (goal-text turn))
				(car (list (leaf-turn (cadr leaf-ways) 'lrcNumberMore leaf-n (called 128 (made-of "Number"))
					(constant-call "Number" 'xSetS (lift 2 (given leaf-given 'placed)) (leaf-midst '("const-frame" "slot-frame")) (lift 2 (given leaf-given 'nat-s))
						(bits-all (closed-bits 86) (closed-bits 0) (closed-bits 0) `(Lsyl blm_loadBits ,(lift 2 (snd leaf-slots)))) (on 'anr 'anr 'anr)
						`(Lsyl lrc_putsSmall (Lsyl lrc_smallInteger ,(lift 2 leaf-extra))) (lift 2 behind-then) (lift 2 behind-stops) (lift 2 (given leaf-given 'nat-n))))))))

		# the pair of the slots z, which was made, and a, whose item it is
		(define pair-given (on 'anl 'anl)) (define pair-item (on 'anl 'anr 'anl)) (define pair-loads (on 'anl 'anr 'anr 'anl)) (define pair-slots (on 'anl 'anr 'anr 'anr))
		(define pair-steps (steps-of pair-way (made-of "Pair") 128))
		(define F (row-steps F 'lrcPairMore pair-steps))
		(define F
			(add-theorem F 'lrc_pairRow (list '(P L R M A Q K U I Y T C N class) '(g s j k a c1 d1 b set) bounds '(hM "xSet M") '(hA "xSet A"))
				(str "(" given-text #" /\ (" (item-text 13 "mz") #" /\ ((mem_raw_loadRel M (pAdd I (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u8 a /\ lrc_made M A k) /\ (pr k c1 e. g /\ pr a d1 e. g)))) /\ " (behind-text "(lm_pair c1 d1)") " -> " (goal-text turn))
				(let* ((d-set `(xSetP ,(num-set 2) (xSetP xSetS xSetS))) (g (old pair-given)) (nat-n (given pair-given 'nat-n)) (midst (first-midst g (append '(("todo" "todos")) '(("const-frame" "slot-frame"))) (on 'anr 'anl) (on 'anr 'anr 'anl)))
						(slot-in (λ (p) `(iand (Lsyl anr (Lsyl (lrc_slotIn xSetS xSetS xSetS xSetS xSetS) (iand ,(given g 'has) ,p))) ,p))) (bits (λ (p) `(Lsyl blm_loadBits ,(old p)))))
					(car (list (finished 'lrcPairMore
						`(Lsyl (,(way-in pair-way) hM) (iand (Lsyl lrc_readyWalk (iand ,(given pair-given 'ready) (sylc pAddNat ,(n 128) ,((nat-of (made-of "Pair")) nat-n))))
							(iand (!! iald o (exp ,(constant-call "Pair" d-set (given g 'placed) midst (given g 'nat-s) (bits-all (closed-bits 87) (bits (snd pair-loads)) (bits (fst pair-loads)) (closed-bits 1)) (on 'anr 'anr 'anr)
									`(Lsyl (lrc_putsPair xSetS xSetS xSetS xSetS) (iand ,(slot-in (old (fst pair-slots))) ,(slot-in (old (snd pair-slots))))) (old behind-then) (old behind-stops) (old nat-n))))
								,(needs (items-of pair-way) (append (of-item 13 pair-given pair-item) `(((load I 40) . ,(fst pair-loads)) ((load A "reader_made") . ,(snd pair-loads))))))))
						(given pair-given 'nats) nat-n))))))
))
