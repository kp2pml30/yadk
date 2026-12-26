# A row of the first loop: its state before the octet is taken, what it carries over whatever it writes elsewhere, and how the loop goes on
(define-library (frontend lisp reader proof rowstate)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx text terms) cases* ex open)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push ops) use-all)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (frontend lisp reader proof arena) by-parts part-at)
		(only (frontend lisp reader proof frees) far-of joined)
		(only (frontend lisp reader proof loopstays) places-text token-places word-places node-places frames)
		(only (frontend lisp reader proof stepputs) walk-places)
		(prefix (only (frontend lisp reader proof octets) F) frontend/lisp/reader/proof/octets:)
		(prefix (only (frontend lisp reader proof ledger) F) frontend/lisp/reader/proof/ledger:)
		(prefix (only (frontend lisp reader proof walks) F) frontend/lisp/reader/proof/walks:))
	(export F add-quiet put-all)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rowstate"))
		(import-unit F frontend/lisp/reader/proof/octets:F)
		(import-unit F frontend/lisp/reader/proof/ledger:F)
		(import-unit F frontend/lisp/reader/proof/walks:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define eq0 '(La1i mEqId))
		(define sizes #"pNat A /\ pNat Q")
		(define (field c x) (str "lrc_field M A blf_reader_" c " " x))

		# -- Before a row: the octet C of the class D at K is read, and `at` is behind it. Only the end of the last line is behind the text
		(def F lrt_rowAt ((P L M A Q I X K Y Z R G J S W O F E C V N B D class)) wff
			(flat #"((lrt_firm P L M A Q I X N /\ ((pNat K /\ ~ paLT Q K) /\ lrn_ledger K R E C V)) /\
				((lrt_reads M A X (ms K) R G J S /\ (lrt_stepped M A Q Z R W /\ lrt_wordsAt M A Q Y Z C V)) /\ (lrt_makes M A Q O F E /\ lrn_ready (lrt_lined I) K M (lrc_nodes A Q) Y R G J S W O F E))) /\
				((pr K B e. lrt_lined I /\ (paLT K Q \/ D = mz)) /\ ((pNat B /\ paLT B u100) /\ (pNat D /\ lrn_class B D)))"))

		# -- What there is of the nodes, the steps and the symbols has room
		(def F local lrwRooms ((Q E C V class)) wff
			(str #"((pNat E /\ ~ paLT (pAdd (pMul u2 Q) u2) E) /\ (pNat C /\ ~ paLT (pAdd (pMul " (number-text 160) " Q) " (number-text 58280) ") (pMul " (number-text 40) " C))) /\\ (pNat V /\\ ~ paLT (pAdd (pMul u10 Q) " (number-text 1888) ") (pMul u20 V))"))
		(theorem F lrwNodesOver ((Q E class)) #"(pNat Q /\ pNat E) /\ paLT (pAdd (pMul u2 Q) u2) E -> paLT (pAdd (pMul u40 Q) u40) (pMul u20 E)" (proof (by lia :cert ((0 32)))))
		(theorem F lrwNodesLess ((Q E class)) #"(pNat Q /\ pNat E) /\ ~ paLT (pAdd (pMul u40 Q) u40) (pMul u20 E) -> ~ paLT (pAdd (pMul u2 Q) u2) E" '(mtand anr (Lsyl lrwNodesOver (iand (Lsyl anl anl) anr))))
		(theorem F lrwPaidNats ((K U A V P H W class)) #"lrn_paid K U A V P H W -> pNat U /\ (pNat A /\ pNat V)" (named `(iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr))))
		(theorem F lrwLedgerNats ((K R U A V class)) #"lrn_ledger K R U A V -> pNat U /\ (pNat A /\ pNat V)"
			(let ((c '(Lsyl lrwPaidNats (Lsyl anr anr)))) (named (cases* 'Lid (cases* 'anr c c) (cases* 'anr c c)))))
		(theorem F lrwPaidSteps ((K A B H X class)) #"((pNat K /\ pNat A) /\ (pNat H /\ pNat X)) /\ (~ paLT (pAdd (pMul u4 K) X) (pAdd A H) /\ (pNat B /\ ~ paLT A B)) -> ~ paLT (pAdd (pMul u4 K) X) (pAdd B H)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrwPaidSome ((K U A B V P H W class)) #"(lrn_paid K U A V P H W /\ pNat H) /\ (pNat B /\ ~ paLT A B) -> lrn_paid K U B V P H W"
			(let* ((paid (on 'anl 'anl)) (nats (fst paid)) (sums (snd paid)))
				(named `(iand (iand ,(fst nats) (iand ,(on 'anr 'anl) ,(pth nats 'anr 'anr))) (iand ,(fst sums) (iand
					(Lsyl lrwPaidSteps (iand (iand (iand ,(pth nats 'anl 'anl) ,(pth nats 'anr 'anl)) (iand ,(on 'anl 'anr) ,(n 1457))) (iand ,(pth sums 'anr 'anl) anr))) ,(pth sums 'anr 'anr)))))))
		# with fewer steps it is paid too
		(theorem F lrwPaidLess ((K R U A B V class)) #"lrn_ledger K R U A V /\ (pNat B /\ ~ paLT A B) -> lrn_ledger K R U B V"
			(let ((c (λ (side1 side2 h) `(,side1 (,side2 (iand (Lsyl anl anr) (Lsyl lrwPaidSome (iand (iand (Lsyl anr anr) ,(n h)) (Lsyl anr ,(up 2))))))))))
				(named (cases* 'anl (cases* 'anr (c 'orld 'orld 0) (c 'orld 'orrd 4)) (cases* 'anr (c 'orrd 'orld 0) (c 'orrd 'orrd 0))))))
		(theorem F lrwRoomsOf ((K R Q E C V class)) #"lrn_ledger K R E C V /\ (pNat Q /\ ~ paLT Q K) -> lrwRooms Q E C V"
			(let ((nats '(Lsyl lrwLedgerNats anl)) (fits 'lrn_ledgerFits))
				(named `(iand (iand (iand ,(fst nats) (Lsyl lrwNodesLess (iand (iand ,(on 'anr 'anl) ,(fst nats)) ,(fst fits)))) (iand ,(pth nats 'anr 'anl) ,(pth fits 'anr 'anl)))
					(iand ,(pth nats 'anr 'anr) ,(pth fits 'anr 'anr))))))

		# -- What a row carries: all but `token`, `begun`, `number`, `minus`, `step` and the tree, which are for themselves
		(define rest-places '(("at" "stop") ("open" "root") ("node" "nodes-end") ("symbol-count" "symbol-end")))
		(define far-rest `(,rest-places ((symbols undones)) ((nodes symbols))))
		(define (fars w) (str "((blm_far " w " " (places-text (list-ref far-rest 0)) #" /\ blm_far " w " " (places-text (list-ref far-rest 1)) #") /\ blm_far " w " " (places-text (list-ref far-rest 2)) ")"))
		(def F local lrwQuiet ((W A Q class)) wff (str "blm_less W (lrt_writes A Q) /\\ " (fars "W")))
		(define carried "P L M A Q I X H K Y V R G J S U o f e")
		(def F local lrwCarry ((P L M A Q I X H K Y V R G J S U O F E class)) wff
			(flat (str #"(lrt_firm P L M A Q I X H /\ (" (field "at" "(pAdd X K)") #" /\ ((lrt_blanks M A Q V /\ " (field "symbol_count" "V") #") /\ lrc_words Y))) /\
				(lrt_makes M A Q O F E /\ lrn_ready (lrt_lined I) K M (lrc_nodes A Q) Y R G J S U O F E)")))
		(define (keep sized same-mem c set far places)
			`(Lsyl (blm_sameLoad blm_addSet ,set) (iand ,same-mem (iand (Lsyl blr_fieldNat (iand ,(fst sized) ,(n (part-at c)))) ,((by-parts 'far-word) sized c far places)))))
		(theorem F lrwCarryStays ((W P L M N A Q I X H K Y V R G J S U C class) (o f e set) (hA "xSet A") (hX "xSet X") (hV "xSet V"))
			(str "(lrwCarry " carried #" /\ lrwRooms Q e C V) /\ (blm_same W M N /\ lrwQuiet W A Q) -> lrwCarry P L N A Q I X H K Y V R G J S U o f e")
			(let* ((old (on 'anl 'anl)) (rooms (on 'anl 'anr)) (same-mem (on 'anr 'anl)) (quiet (on 'anr 'anr)) (firm (pth old 'anl 'anl)) (sized `(Lsyl lrc_readyNats ,(pth firm 'anl 'anl)))
					(f (λ (c set p) `(Lmpd ,p ,(keep sized same-mem c set (pth quiet 'anr 'anl 'anl) rest-places)))) (words (pth old 'anl 'anr 'anr 'anr)) (makes (pth old 'anr 'anl)))
				(named `(iand (iand (Lsyl (lrt_firmStays hA hX) (iand ,firm (Lsyl blm_sameLess (iand ,(fst quiet) ,same-mem))))
						(iand ,(f "at" 'blm_addSet (pth old 'anl 'anr 'anl)) (iand (iand (Lsyl lrt_blanksStays (iand (iand ,sized (iand ,same-mem ,(pth quiet 'anr 'anl 'anr))) (iand ,(snd rooms) ,(pth old 'anl 'anr 'anr 'anl 'anl))))
							,(f "symbol-count" 'hV (pth old 'anl 'anr 'anr 'anl 'anr))) ,words)))
					(iand (iand (iand ,(f "open" 'blm_addSet (pth makes 'anl 'anl)) ,(f "last" 'xSetS (pth makes 'anl 'anr))) ,(f "node" 'blm_addSet (pth makes 'anr)))
						(Lsyl lrn_readyStays (iand ,(pth old 'anr 'anr) (iand (iand (Lsyl lrcNodesKept (iand (iand ,sized (iand ,same-mem ,(pth quiet 'anr 'anr))) ,(pth rooms 'anl 'anl))) (La1i lrcLessSame))
							,(pth words 'anl 'anl)))))))))

		# the theorems (NAME . `Quiet`), that what is only at PLACES is quiet
		(define (add-quiet F name places)
			(add-theorem F name '((A Q class)) (str sizes " -> lrwQuiet " (places-text places) " A Q")
				`(iand ,(joined 'blm_lessAnd (map (λ (s) ((by-parts 'less) 'Lid (list s) (append token-places (append word-places (append node-places frames))))) places))
					(iand (iand ,(far-of by-parts places #false (list-ref far-rest 0)) ,(far-of by-parts places #false (list-ref far-rest 1))) ,(far-of by-parts places #false (list-ref far-rest 2))))))
		(define F (add-quiet F 'lrwWalkQuiet walk-places))

		# -- The octet that begins the token, and the number that it is so far
		(define letter-places '(("begun" "step")))
		(def F local lrwLetters ((M A X G J S class)) wff (str "(" (field "begun" "(pAdd X G)") #" /\ pNat G) /\ (" (field "number" "J") #" /\ " (field "minus" "S") ")"))
		(theorem F lrwLettersStays ((W M N A Q X G J S class) (hJ "xSet J") (hS "xSet S"))
			(str "((" sizes #") /\ (blm_same W M N /\ blm_far W " (places-text letter-places) #")) /\ lrwLetters M A X G J S -> lrwLetters N A X G J S")
			(let ((f (λ (c set . steps) `(Lmpd ,(apply on (cons 'anr steps)) ,(keep (on 'anl 'anl) (on 'anl 'anr 'anl) c set (on 'anl 'anr 'anr) letter-places)))))
				(named `(iand (iand ,(f "begun" 'blm_addSet 'anl 'anl) ,(on 'anr 'anl 'anr)) (iand ,(f "number" 'hJ 'anr 'anl) ,(f "minus" 'hS 'anr 'anr))))))
		(theorem F lrwWalkLetters ((A Q class)) (str sizes " -> blm_far (lrt_walkPlaces A Q) " (places-text letter-places)) (far-of by-parts walk-places #false letter-places))

		# -- The state behind a row, and the loop from there on
		(define tree #"(lrt_tree M (lrc_steps_at A Q) C Z Y V /\ lrc_field M A blf_reader_free_step (lrt_at (lrc_steps_at A Q) C))")
		(define (state a) (str "lrt_state " a))
		(theorem F lrwStateOf ((P L M A Q I X K Y Z R G J S W O F E C V H class))
			(str #"((lrwCarry P L M A Q I X H K Y V R G J S W O F E /\ ((pNat K /\ ~ paLT (ms Q) K) /\ lrn_ledger K R E C V)) /\ (lrwLetters M A X G J S /\ " (field "token" "R") #")) /\ (lrt_stepped M A Q Z R W /\ " tree ") -> "
				(state "P L M A Q I X K Y Z R G J S W O F E C V H"))
			(let* ((c (on 'anl 'anl 'anl)) (letters (on 'anl 'anr 'anl)))
				(named `(iand (iand ,(pth c 'anl 'anl) ,(on 'anl 'anl 'anr))
					(iand (iand (iand (iand ,(pth c 'anl 'anr 'anl) (iand ,(on 'anl 'anr 'anr) ,(fst letters))) ,(snd letters)) (iand ,(on 'anr 'anl) (iand ,(on 'anr 'anr) ,(pth c 'anl 'anr 'anr)))) ,(snd c))))))
		(define F (congr-lemmas F '((lrn_token 8 #t) (lrn_top 7 #t) (lrn_pointed 9 #t) (lrn_sofar 4 #t) (lrn_state 15 #t) (lrn_ready 13 #t) (lrn_ledger 5 #t) (lrt_firm 8 #t) (lrt_stepped 6 #t) (lrt_wordsAt 7 #t) (lrt_state 21 #t) (lrt_token 16 #t) (lrt_loop 8 #t))))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x " /\\ " r ")") x)) #false xs))
		(define (words xs) (foldr (λ (x r) (if r (str x " " r) x)) #false xs))
		(define (paired xs ys) (conj (zip (λ (x y) (str x " = " y)) xs ys)))
		# E. over the NAMES of the def TO from the def FROM at classes
		(theorem F lrwStepped ((M A Q Z R W class) (bound x set)) "lrt_stepIs M A Q Z W -> lrt_stepped M A Q Z R W" (open 'Lid (list '(x) (ex '(x) '(iand (Lsyl anl anr) (exp (Lsyl (Lsyl anr anr) anl)))))))
		(define (put-all F lemma from others names to)
			(let* ((d (length names)) (news (map (λ (x) (str x "1")) names)) (text (λ (xs) (from others xs))) (c (string->symbol (str lemma "C"))) (hyps (map (λ (x) (string->symbol (str "h" x))) names)))
				(let ((F (add-theorem F c (list (append (map string->symbol others) (append (map string->symbol names) (append (map string->symbol news) '(class))))) (str (paired news names) " -> (" (text news) " <-> " (text names) ")") '(:steps (by congr)))))
					(add-theorem F (string->symbol lemma) (cons (append (map string->symbol others) (append (map string->symbol names) '(class))) (zip (λ (h x) (list h (str "xSet " x))) hyps names)) (str (text names) " -> " to)
						(let loop ((i 0) (hs hyps) (xs names))
							(if (null? hs) `(mpbird (Lsyl ,c ,(foldr (λ (j r) (if r `(iand ,(at d j) ,r) (at d j))) #false (iota 1 1 (+ d 1)))) ,(up d))
								`(!! xPut ,(string->symbol (str "p" (number->string i))) ,(car hs) ,(loop (+ i 1) (cdr hs) (cdr xs)))))))))
		(define F (put-all F "lrwTokenPut" (λ (o x) (str "lrt_state P L M A Q I X K Y Z " (words x) " O F E C V H")) '("P" "L" "M" "A" "Q" "I" "X" "K" "Y" "Z" "O" "F" "E" "C" "V" "H") '("R" "G" "J" "S" "W")
			"lrt_token P L M A Q I X K Y Z O F E C V H"))
		(define F (put-all F "lrwLoopPut" (λ (o x) (str "lrt_token P L M A Q I " (list-ref x 0) " K " (words (cdr x)) " H")) '("P" "L" "M" "A" "Q" "I" "K" "H") '("X" "Y" "Z" "O" "F" "E" "C" "V")
			"lrt_loop P L M A Q I K H"))
		(def F local lrwGoesOnAt ((P L R M A Q I K H N D class) (b set)) wff #"blm_same (lrt_writes A Q) M D /\ lrt_loop P L D A Q I K H -> blp_ok P L R bln_next_octet D (sxd_from1 (cgr_w A mz)) b N")
		(def F local lrwGoesOn ((P L R M A Q I K H N class) (b set) (dummy m set)) wff "A. m lrwGoesOnAt P L R M A Q I K H N m b")
		(theorem F lrwGoesOnC ((P L R M A Q I K H N D E class) (b set)) "D = E -> (lrwGoesOnAt P L R M A Q I K H N D b <-> lrwGoesOnAt P L R M A Q I K H N E b)" (proof (by congr)))
		(theorem F lrwGoesOnSet ((P L R M A Q I K H N class) (m b set)) "lrwGoesOn P L R M A Q I K H N b -> lrwGoesOnAt P L R M A Q I K H N m b" (use-all '(m1) '(m) 'lrwGoesOnC))
))
