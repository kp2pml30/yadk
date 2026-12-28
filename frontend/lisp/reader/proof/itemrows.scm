# The turns of quoted data that only put items where they wait: a list, an element of it, and each of its nodes in `wait-elements`
(define-library (frontend lisp reader proof itemrows)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) le bits-of)
		(only (backend baseline proof ways) needs)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof frees) joined)
		(only (frontend lisp reader proof quoted) by-ends moves ordered)
		(only (frontend lisp reader proof midst) node-needs row-steps)
		(only (frontend lisp reader proof plainrows) given-text item-text node-text slots-text goal-text after given opened way-in items-of of-item of-node finished)
		(only (frontend lisp reader proof piles) record-text)
		(only (frontend lisp reader proof dataways) list-ways element-ways)
		(only (frontend lisp reader proof waitways) end-way push-ways full-way)
		(only (frontend myair ways) path-way)
		(prefix (only (frontend lisp reader proof plainrows) F) frontend/lisp/reader/proof/plainrows:)
		(prefix (only (frontend lisp reader proof piles) F) frontend/lisp/reader/proof/piles:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/itemrows"))
		(import-unit F frontend/lisp/reader/proof/plainrows:F)
		(import-unit F frontend/lisp/reader/proof/piles:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define old (λ (p) `(Lsyl ,p anl)))
		(define (cat . xs) (string->symbol (apply str xs)))
		(define less (by-ends 'less))

		# -- The octets of the items, and what else a turn changes
		(theorem F lrcItemUnder ((I K C class)) #"((pNat I /\ pNat C) /\ pNat K) /\ ~ paLT C (pAdd I K) -> blm_less (blm_span (pAdd I mz) (pAdd I K)) (blm_span I C)"
			`(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (iand (sylc pAddNat ,(on 'anl 'anl 'anl) ,(n 0)) (sylc pAddNat ,(on 'anl 'anl 'anl) ,(on 'anl 'anr))) ,(on 'anl 'anl))
				(iand (Lsyl lrcZeroBehind (iand ,(on 'anl 'anl 'anl) (Lsyl ordIrrefl ,(on 'anl 'anl 'anl)))) anr)))))
		(define (cells k) (str "(blm_span (pAdd I mz) (pAdd I " (number-text k) "))"))
		(define popped '(("begun" "number") ("todo" "todos")))
		(define some '(("begun" "number") ("todo" "todos") (I consts_at)))
		(define span-of (λ (a b) (str "(blm_span (pAdd A blf_reader_" a ") (pAdd A blf_reader_" b "))")))
		(define (right k p) (if (= k 0) p `(Lsyl lrcLessRight ,(right (- k 1) p))))
		# G -> the item's K octets are in the spans SS, whose last one is that of the items. HERE proves the order, and FITS that they fit
		(define (in-items ss here nat-k fits)
			(right (- (length ss) 1) `(Lsyl lrcItemUnder (iand (iand (iand ,(pth here 'anr 'anr 'anl 'anl 'anl) (Lsyl lrc_nat_consts_at ,(fst here))) ,nat-k) ,fits))))
		(define (cells-less F name k parts to)
			(add-theorem F name '((A Q U I Z class)) (str "(" ordered #") /\ ~ paLT (lrc_consts_at A Q) (pAdd I " (number-text k) ") -> blm_less "
					(foldr (λ (p r) (str "(blm_and (blm_span (pAdd A blf_reader_" (car p) ") (pAdd A blf_reader_" (cadr p) ")) " r ")")) (cells k) parts) " " (car to))
				(joined 'blm_lessAnd (append (map (λ (s) (less 'anl (list s) (cdr to))) parts) (list (in-items (cdr to) 'anl (n k) 'anr))))))
		(define some-text (str "(blm_and " (span-of "begun" "number") " (blm_and " (span-of "todo" "todos") " (blm_span I (lrc_consts_at A Q))))"))
		(define all-moves (cons "(lrc_moves A Q I)" moves))
		(define F (cells-less F 'lrcElementMoves 128 popped all-moves))
		(define F (cells-less F 'lrcElementSome 128 popped (cons some-text some)))
		(define F (cells-less F 'lrcWaitMoves 64 '(("todo" "todos")) all-moves))
		(define F (cells-less F 'lrcWaitSome 64 '(("todo" "todos")) (cons some-text some)))
		(define F (cells-less F 'lrcOneMoves 64 popped all-moves))
		(theorem F lrcSomeMade ((A Q U I Z class)) (str ordered " -> blm_far " some-text " (blm_span (pAdd A blf_reader_made) (pAdd A blf_reader_primitives))") ((by-ends 'far) 'Lid some '(("made" "primitives"))))
		(theorem F lrcMadeStays ((A Q U I Z M N class) (z set) (bound x set)) (str "(" ordered #") /\ (blm_same " some-text #" M N /\ lrc_made M A z) -> lrc_made N A z")
			`(Lmpd ,(on 'anr 'anr) (Lsyl (!! blr_wordStays x blm_addSet) (iand ,(on 'anr 'anl) (iand (Lsyl blr_fieldNat (iand ,(on 'anl 'anl 'anl) ,(n (offset "blf_reader_made"))))
				,((by-ends 'far-word) 'anl (offset "blf_reader_made") '(Lsyl lrcSomeMade anl) '(("made" "primitives"))))))))

		# -- The rows
		(define turn "(pAdd (lrc_turn Q) N)")
		(define bounds '(bound o m f q r t z w x h c e y u set))
		(define (wait-args-ok m x k steps) (str "blp_ok P L R bln_wait_elements " m " (sxd_from1 (cgr_w " x " (cgr_w A (cgr_w " k " mz)))) b " steps))
		(define (wait-ok m x k steps) (wait-args-ok m x (number-text k) steps))
		(define moved #"blm_same (lrc_moves A Q I) M o")
		(define node-at "(lrn_at (lrc_nodes A Q) X)")
		(define stops-text "lrc_stops P L R M A Q I N b")
		(define (order-of ready placed) `(Lsyl lrcPlacedOrder (iand ,ready ,placed)))

		# a list has none so far: 1 is in `made`
		(define row-given (on 'anl 'anl)) (define row-item (on 'anl 'anr 'anl)) (define row-node (on 'anl 'anr 'anr 'anl)) (define row-slots (on 'anl 'anr 'anr 'anr))
		(def F local lrc_listThen ((P L R M A Q I V K N class) (b set) (dummy o set)) wff (str "A. o ((" moved #" /\ (lrc_top o A I /\ lrc_made o A u1)) -> " (wait-args-ok "o" "V" "K" "N") ")"))
		(define (list-row F name k way)
			(let ((more (cat (str name "More"))))
				(add-theorem (row-steps F more (after way "N")) (cat name) (list '(P L R M A Q K U I Y T C X E N class) '(g s j p b set) bounds '(hM "xSet M") '(hA "xSet A"))
					(str "((" given-text #" /\ (" (item-text 11 node-at) #" /\ (" node-text #" /\ " (slots-text k "p") #"))) /\ lrc_listThen P L R M A Q I p " (number-text k) " N b) -> " (goal-text turn))
					(named (finished more
						(opened row-given row-node (λ (seen)
							`(Lsyl (,(way-in way) hM) (iand (Lsyl lrc_readyWalk (iand ,(old (given row-given 'ready)) ,(old (given row-given 'nat-n))))
								(iand (!! iald o (exp (Lmpd
										(iand (Lsyl blm_sameLess (iand ,(less (order-of (old (old (given row-given 'ready))) (old (old (given row-given 'placed)))) (append popped '(("made" "primitives"))) moves) ,(on 'anr 'anl))) ,(on 'anr 'anr))
										,(old (old '(Lsyl (!! eal o) anr))))))
									,(needs (items-of way) (append (of-item 11 (old row-given) (old row-item)) (of-node (old row-given) (old row-node) (old row-slots) seen))))))))
						(given row-given 'nats) (given row-given 'nat-n))))))
		(define F (list-row F "lrc_listRow" 3 (car list-ways)))
		(define F (list-row F "lrc_dottedRow" 4 (cadr list-ways)))

		# an element leaves the item of its pair, with what was made, and that of its datum
		(define (nested-loads x) (record-text "o" 0 "(Tb1 (Tb0 (Tb1 u1)))" "mz" x))
		(def F local lrc_elementThen ((P L R M A Q I X K N class) (b set) (dummy o set)) wff
			(str "A. o ((((" moved #" /\ ~ paLT (lrc_consts_at A Q) (pAdd I u80)) /\ (lrc_top o A (pAdd I u80) /\ lrc_made o A K)) /\ (" (nested-loads "K") #" /\ " (record-text "o" 64 "(Tb1 (Tb1 u2))" node-at "mz") ")) -> blp_ok P L R lrc_next o (sxd_from1 (cgr_w A mz)) b N)"))
		(define element-way (car element-ways)) (define one-way (caddr element-ways))
		(define F (row-steps F 'lrcElementMore (after element-way "N")))
		(define F (row-steps F 'lrcElementStop (after one-way "N")))
		(theorem F lrcTwice ((I class)) "pNat I -> pAdd (pAdd I u40) u40 = pAdd I u80" (proof (by lia)))
		(theorem F lrcTwiceLow ((I class)) #"pNat I /\ ~ paLT u800000000000 (pAdd I u40) -> pNat (pAdd I u80) /\ paLT (pAdd I u80) u10000000000000000" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcOnceLow ((I class)) #"pNat I /\ ~ paLT u800000000000 (pAdd I mz) -> pNat (pAdd I u40) /\ paLT (pAdd I u40) u10000000000000000" (proof (by lia :cert (#false ((0 1))))))
		(define (low-word lemma area) `(Lsyl obl_ltBits (Lsyl ,lemma (iand ,(pth area 'anl 'anl 'anl) ,(pth area 'anl 'anr)))))
		(define (area-of ready placed k fits) `(Lsyl lrc_itemArea (iand (iand ,ready ,placed) (iand ,(n k) ,fits))))
		(define (nat-of-item placed) (pth placed 'anr 'anl 'anl))
		# the node lies in front of the items
		(define (apart-node ready placed node) `(orrd (Lsyl lrcZeroBehind (iand ,(nat-of-item placed) (Lsyl lrc_nodesBelow (iand (iand ,ready ,placed) ,node))))))
		(define (todo-end-of has) (pth `(Lsyl lrc_hasParts ,has) 'anl 'anl 'anl 'anr 'anl 'anr))
		(define (joined-all ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))
		# the K facts of a post from the Ith on, nested to the right; it has N in all
		(define (facts-from post i k n)
			(joined-all (map (λ (j) (let ((p (apply pth (cons post (map (λ (_) 'anr) (iota 0 1 j)))))) (if (= j (- n 1)) p (fst p)))) (iota i 1 (+ i k)))))
		(define (made-kept lemma order fits same made)
			`(Lsyl (!! lrcMadeStays x) (iand ,order (iand (Lsyl blm_sameLess (iand (Lsyl ,lemma (iand ,order ,fits)) ,same)) ,made))))
		(define (goes-on order fits lemma same) `(Lsyl blm_sameLess (iand (Lsyl ,lemma (iand ,order ,fits)) ,same)))
		# a refusal, from the order, the 2 proofs of `here`, that the spans of SAME are among `lrc_moves`, and STOPS
		(define (refused here less-moves same stops)
			`(Lsyl (!! lrc_stopsAt o ,(num 41)) (iand ,stops (iand (Lsyl lrc_movesSame (iand ,here (Lsyl blm_sameLess (iand ,less-moves ,same)))) (La1i ,(bits-of 64 41))))))

		(define el-node (on 'anl 'anr 'anr 'anl)) (define el-made (on 'anl 'anr 'anr 'anr))
		(define (element-turn way more extra forall)
			(let ((g (old row-given)))
				(finished more
					(opened g (old el-node) (λ (seen)
						`(Lsyl (,(way-in way) hM) (iand (Lsyl lrc_readyWalk (iand ,(old (given g 'ready)) ,(old (given g 'nat-n))))
							(iand (!! iald o (exp ,forall)) ,(needs (items-of way) (append extra (of-item 12 (old g) (old (old row-item))) (of-node (old g) (old (old el-node)) #false seen))))))))
					(given g 'nats) (given g 'nat-n))))
		(define F
			(add-theorem F 'lrc_elementRow (list '(P L R M A Q K U I Y T C X E N class) '(g s j a b set) bounds '(hM "xSet M") '(hA "xSet A"))
				(str "((" given-text #" /\ (" (item-text 12 node-at) #" /\ (" node-text #" /\ lrc_made M A a))) /\ (lrc_elementThen P L R M A Q I X a N b /\ " stops-text ")) -> " (goal-text turn))
				(let* ((up2 (λ (p) (old (old p)))) (g (up2 row-given)) (ready (given g 'ready)) (placed (given g 'placed)) (here `(iand ,ready ,placed)) (order (order-of ready placed)) (made (up2 el-made)) (todo-end (todo-end-of (given g 'has)))
						(common `(((load A "reader_todo-end" E) . ,todo-end) ((word E) . (Lsyl blm_loadBits ,todo-end)) ((load A "reader_made" Z) . ,made) ((fact (ltu E (at I 64))) . ,(given g 'fits)))))
					(named `(casesd
						(exp ,(element-turn one-way 'lrcElementStop
							(append common
								`(((word O) . ,(low-word 'lrcTwiceLow (area-of ready placed 64 (given g 'fits)))) ((fact (ltu E O)) . ,(on 'anl 'anr))
									((fact (add (at I 64) 64)) . (iand (Lsyl lrcTwice ,(nat-of-item placed)) ,(low-word 'lrcTwiceLow (area-of ready placed 64 (given g 'fits)))))))
							(let* ((g (old g)) (ready (given g 'ready)) (placed (given g 'placed)))
								(refused `(iand ,ready ,placed) `(Lsyl lrcOneMoves (iand ,(order-of ready placed) ,(given g 'fits))) 'anr (old (up2 (on 'anr 'anr)))))))
						(exp ,(let ((area (area-of ready placed 128 (on 'anl 'anr))))
							(element-turn element-way 'lrcElementMore
								(append common
									`(((base I) . ,area) ((apart X) . ,(apart-node ready placed (up2 el-node))) ((fact (ltu E (at I 128))) . ,(on 'anl 'anr))))
								(let* ((g (old g)) (order (order-of (given g 'ready) (given g 'placed))) (fits (on 'anl 'anl 'anr)) (same (on 'anr 'anl)) (post (on 'anr 'anr)))
									`(Lmpd
										(iand (iand (iand ,(goes-on order fits 'lrcElementMoves same) ,fits) (iand ,(fst post) ,(made-kept 'lrcElementSome order fits same (old made))))
											(iand ,(facts-from post 1 7 15) ,(facts-from post 8 7 15)))
										(Lsyl (!! eal o) ,(on 'anl 'anl 'anl 'anr 'anl))))))))))))

		# -- `wait-elements` for the nodes from X on, which will wait at I
		(define wait-given #"(((lrc_ready P L M A Q K /\ pNat N) /\ lrc_placed A Q U I) /\ (lrc_consts M A Q Y T g s j /\ lrc_count M A C j))")
		(def F local lrc_waitThen ((P L R M A Q I X V W C K N class) (b set) (dummy o set)) wff
			(str "A. o ((((" moved #" /\ ~ paLT (lrc_consts_at A Q) (pAdd I u40)) /\ (lrc_top o A (pAdd I u40) /\ lrc_made o A C)) /\ " (record-text "o" 0 "W" node-at "mz") ") -> " (wait-args-ok "o" "V" "K" "N") ")"))
		(define (waited more p nat-x kind nats nat-n) `(Lmpd ,p (Lsyl (!! blr_upto y u hM) (iand (Lsyl blr_args3 (iand ,nat-x (iand ,(fst nats) ,(n kind)))) (Lsyl ,more (iand ,(snd nats) ,nat-n))))))
		(theorem F lrcEndZero ((I C class)) #"pNat I /\ ~ paLT C I -> ~ paLT C (pAdd I mz)" `(mpbid (noteqd (Lsyl ordLtCongR (Lsyl blm_zero anl))) anr))
		(theorem F lrcSameOf ((S M O class)) "M = O -> blm_same S M O" `(mpbid ,(congr 'congr_blm_same same same 'Lid) (La1i (ax_mp tru blm_same0))))
		(define prim-in `(La1i (iani ,(bkM-nat (offset "blf_reader_primitives")) ,(le (offset "blf_reader_primitives") (offset "blc_size_reader")))))
		(define F (row-steps F 'lrcWaitStop (after full-way "N")))
		(define (push-row F name way kind what is)
			(let* ((more (cat name "More")) (up2 (λ (p) (old (old p)))) (g (old (on 'anl 'anl))) (node (old (on 'anl 'anr 'anl 'anl 'anl))) (slot (old (on 'anl 'anr 'anl 'anl 'anr))) (is-proof (old (on 'anl 'anr 'anl 'anr)))
					(top (old (on 'anl 'anr 'anr 'anl))) (made (old (on 'anl 'anr 'anr 'anr))) (goes (old (on 'anr 'anl))) (stops (old (on 'anr 'anr)))
					(ready (pth g 'anl 'anl 'anl)) (nat-n (pth g 'anl 'anl 'anr)) (placed (pth g 'anl 'anr)) (has (pth g 'anr 'anl 'anl)) (nats `(Lsyl lrc_readyNats ,ready)) (here `(iand ,ready ,placed)) (order (order-of ready placed))
					(there `(iand ,ready ,node)) (nat-x `(Lsyl anl (Lsyl lrcNodeIn ,there))) (todo-end (todo-end-of has))
					(common `(((word K) . (La1i ,(bits-of 64 kind))) ((base X) . (Lsyl lrc_nodeArea ,there)) ((fact (eq (at X 0) 0)) . (Lsyl lrc_nodeNot0 ,there)) ((word Y) . (Lsyl blm_loadBits (Lsyl lrcSlotTo2 ,slot))) ((load X 16) . (Lsyl lrcSlotTo2 ,slot))
						((load A "reader_todo") . ,top) ((load A "reader_todo-end") . ,todo-end) ((word E) . (Lsyl blm_loadBits ,todo-end))))
					(turn-of (λ (way more extra forall)
						(waited more `(Lsyl (,(way-in way) hM) (iand (Lsyl lrc_readyWalk (iand ,ready ,nat-n)) (iand (!! iald o (exp ,forall)) ,(needs (items-of way) (append extra common))))) nat-x kind nats nat-n))))
				(add-theorem (row-steps F more (after way "N")) (cat name) (list '(P L R M A Q K U I Y T C X E N class) '(g s j a v b set) bounds '(hM "xSet M") '(hA "xSet A"))
					# the node X, whose next one is v
					(str "((" wait-given #" /\ (((" node-text #" /\ lrn_slot M (lrc_nodes A Q) X u2 v) /\ " is #") /\ (lrc_top M A I /\ lrc_made M A a))) /\ (lrc_waitThen P L R M A Q I X v " (number-text what) " a " (number-text kind) #" N b /\ " stops-text ")) -> " (wait-ok "M" node-at kind turn))
					(let ((full-area (area-of ready placed 0 `(Lsyl lrcEndZero (iand ,(nat-of-item placed) ,(pth placed 'anr 'anr))))))
						(named `(casesd
							(exp ,(turn-of full-way 'lrcWaitStop
								`(((base I) . ,full-area) ((word O) . ,(low-word 'lrcOnceLow full-area)) ((fact (add (at I 0) 64)) . (iand (La1i mEqId) ,(low-word 'lrcOnceLow full-area)))
									((fact (ltu E O)) . anr))
								`(Lsyl (!! lrc_stopsAt o ,(num 41)) (iand ,(old stops) (iand (Lsyl lrcSameOf anr) (La1i ,(bits-of 64 41)))))))
							(exp ,(turn-of way more
								`(((base I) . ,(area-of ready placed 64 'anr)) ((apart A) . (orrd (Lsyl lrcZeroBehind (iand ,(nat-of-item placed) (Lsyl lrc_itemBehind (iand ,here ,prim-in))))))
									((apart X) . ,(apart-node ready placed node)) ((fact (ltu E (at I 64))) . anr) ((fact (eq Y 0)) . ,is-proof))
								(let* ((order (old order)) (fits (on 'anl 'anr)) (same (on 'anr 'anl)) (post (on 'anr 'anr)))
									`(Lmpd
										(iand (iand (iand ,(goes-on order fits 'lrcWaitMoves same) ,fits) (iand ,(fst post) ,(made-kept 'lrcWaitSome order fits same (old made)))) ,(facts-from post 1 7 8))
										(Lsyl (!! eal o) ,(old goes))))))))))))
		(define F
			(fold (λ (F r) (apply push-row (cons F r))) F
				(map (λ (r) (cons (car r) (cons (path-way push-ways (caddr r) (cadr r)) (cddr r))))
					'(("lrc_waitMore" more 3 12 "~ v = mz") ("lrc_waitLast" last 3 12 "v = mz") ("lrc_dottedMore" more 4 12 "~ v = mz") ("lrc_dottedLast" last 4 11 "v = mz")))))

		# all nodes wait
		(define F (row-steps F 'lrcEndMore (after end-way "N")))
		(define (end-row F name kind)
			(add-theorem F name (list '(P L R M A Q K N class) '(b set) '(bound o y u set) '(hM "xSet M"))
				(str "((lrc_ready P L M A Q K /\\ pNat N) /\\ " (goal-text "N") ") -> " (wait-ok "M" "mz" kind turn))
				(let ((nats `(Lsyl lrc_readyNats ,(on 'anl 'anl))))
					(named (waited 'lrcEndMore
						`(Lsyl (,(way-in end-way) hM) (iand (Lsyl lrc_readyWalk anl) (iand (!! iald o (exp (mpbid ,(congr 'congr_blp_ok same same same same 'anr same same same) (Lsyl anr anl)))) (La1i ,(bits-of 64 kind)))))
						(n 0) kind nats (on 'anl 'anr))))))
		(define F (end-row (end-row F 'lrc_waitEnd 3) 'lrc_dottedEnd 4))
))
