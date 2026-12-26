# The turns of quoted data lead on from each place of `lrc_world`, so the whole datum of a node becomes 1 constant
(define-library (frontend lisp reader proof datum)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) le)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) num-set cases* ne)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof worlds) place-words steps-of)
		(prefix (only (frontend lisp reader proof worlds) F) frontend/lisp/reader/proof/worlds:)
		(prefix (only (frontend lisp reader proof itemrows) F) frontend/lisp/reader/proof/itemrows:)
		(prefix (only (frontend lisp reader proof octetsrow) F) frontend/lisp/reader/proof/octetsrow:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/datum"))
		(import-unit F frontend/lisp/reader/proof/worlds:F)
		(import-unit F frontend/lisp/reader/proof/itemrows:F)
		(import-unit F frontend/lisp/reader/proof/octetsrow:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (lift k p) (if (= k 0) p `(Lsyl ,(lift (- k 1) p) anl)))
		(define old (λ (p) (lift 1 p)))

		(define nodes "(lrc_nodes A Q)")
		(define leafs "(lrn_leafs Y T)")
		(define world (str "(lrc_world " place-words " b)"))
		(define base #"(((lrc_ready P L M A Q K /\ pNat N) /\ lrc_stops P L R M A Q U N b) /\ (pNat E /\ ~ paLT (pAdd (pMul u2 Q) u2) E))")
		(define rule-args (str "M " nodes " " leafs " E " world))

		# -- What is known in a turn: BOTH proves `base` with what the turn is given, RUN the state in front of it, HELD that behind the item
		(define (from-base both what)
			(let ((g (λ steps (apply pth (cons both (cons 'anl steps))))))
				(case what ((ready) (g 'anl 'anl 'anl)) ((nat-n) (g 'anl 'anl 'anr)) ((stops) (g 'anl 'anr)) ((high) (g 'anr))
					((nat-q) `(Lsyl anr (Lsyl lrc_readyNats ,(g 'anl 'anl 'anl)))) ((nat-a) `(Lsyl anl (Lsyl lrc_readyNats ,(g 'anl 'anl 'anl)))) (else (error "datum: not in the base" what)))))
		(define (from-held held what)
			(let ((g (λ steps (apply pth (cons held steps)))))
				(case what ((ready) (g 'anl 'anl 'anl)) ((placed) (g 'anl 'anl 'anr)) ((nat-i) (g 'anl 'anl 'anr 'anr 'anl 'anl)) ((same) (g 'anl 'anr 'anl)) ((consts) (g 'anl 'anr 'anr 'anl)) ((count) (g 'anl 'anr 'anr 'anr)) ((stack) (g 'anr))
					(else (error "datum: not held" what)))))
		(define (steps-more both fits) `(Lsyl lrcStepsNat (iand ,(from-base both 'nat-q) (iand ,(from-base both 'nat-n) ,(pth fits 'anl 'anl)))))
		(define (nat-more both fits) `(Lsyl anl ,(steps-more both fits)))
		# a turn is 1 step more: ROW proves it for the steps of 1 turn and those behind it
		(define (up-to-more row args both fits) `(Lmpd ,row (Lsyl (!! blr_upto y2 u2 xSetS) (iand ,args (Lsyl (!! lrcTurnMore d2) (iand ,(from-base both 'nat-q) (iand ,(from-base both 'nat-n) ,fits)))))))
		(define (next-args both) `(Lsyl blr_args1 ,(from-base both 'nat-a)))
		(define (then-of both held after) `(Lsyl (!! lrc_heldThen o2 h2 r2 v2 z2) (iand ,held (Lsyl (!! lrcAfterOnward o2 h2 r2 v2 z2) ,after))))
		(define (stops-of both held fits)
			`(Lsyl (!! lrc_heldStops o2 w2) (iand ,held (Lsyl (!! lrc_stopsMore o2 w2 t2 u2) (iand (iand ,(from-base both 'ready) ,(from-base both 'stops)) ,(steps-more both fits))))))
		# the slot J of a node, which is as it was in M
		(define (moved-slot both held below set j slot)
			`(Lsyl (lrc_writtenSlot ,set) (iand (iand (iand (iand ,(from-base both 'ready) (Lsyl lrcPlacedSelf ,(from-held held 'placed))) ,(from-held held 'same)) (iand ,below ,(from-base both 'high)))
				(iand (La1i (iani ,(bkM-nat j) ,(bkM-lt j 4))) ,slot))))
		(define (slot-is eq p) `(mpbid (Lsyl lrnSlotC (iand ,same (iand ,same (iand ,same (iand ,same ,eq))))) ,p))
		# the next memory o behind a row that only puts items, up to J: PLACED is for J
		(define (runs-on held moved placed top made) `(Lsyl (lrcHeldRuns hA xSetS xSetS) (iand (iand ,held ,moved) (iand (iand ,placed ,top) ,made))))
		(define (placed-up held k ends) `(Lsyl lrcPlacedUp (iand ,(from-held held 'placed) (iand ,(n k) ,ends))))

		# -- 1 rule: the names of what it is for, and the proof of its place from `base` and what it is given
		(define fresh '(o5 m5 f5 q5 r5 t5 z5 w5 x5 h5 c5 e5 y5 u5))
		(define auxiliary '(o1 j1 v1 i1 r1 o2 h2 r2 v2 z2 w2 t2 u2 y2 d2 o7 q7 a4 r4 d4 k2 f6 p6 r6 z6 n6 i6 k6 m6))
		(define (rule F name names body)
			(add-theorem F (string->symbol (str "lrcTurn" name "Holds")) (list '(P L R M A Q K U Y T C N E class) '(b set) `(bound ,@names ,@fresh ,@auxiliary set) '(hA "xSet A"))
				(str base " -> lrc_does" name " " rule-args)
				(foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,body) names)))
		# in front of `next-item`, whose item is that of 3 sets. INNER is in the context of 1 fact more than `both` and the state
		(define (next-turn item what node slot inner)
			`(Lsyl (lrcAtPut ,item) (!! iald o1 (!! iald j1 (!! iald v1 (exp
				(Lmpd (Lsyl (!! lrcPopped i1 r1 hA ,what ,node ,slot) (iand (iand ,(from-base (on 'anl) 'ready) ,(on 'anr 'anl)) ,(on 'anr 'anr)))
					(!! opsElim i1 (exp ,inner)))))))))
		(define (both-at k) (lift k (on 'anl 'anl))) (define (run-at k) (lift k (on 'anl 'anr 'anl))) (define (held-at k) (lift k (on 'anr 'anl))) (define (rest-at k) (lift k (on 'anr 'anr)))
		(define (prem-at k) `(Lsyl anr ,(both-at k)))
		(define (given-at k fits)
			(let ((both (both-at k)) (held (held-at k)))
				`(iand (iand (iand ,(from-held held 'ready) ,(nat-more both fits)) (iand ,(from-held held 'placed) ,(pth (rest-at k) 'anl 'anl))) (iand ,(from-held held 'consts) ,(from-held held 'count)))))
		(define (item-at k) `(iand ,(pth (rest-at k) 'anl 'anr) ,(pth (rest-at k) 'anr 'anl)))
		(define made-at (λ (k) (pth (run-at k) 'anr 'anr)))
		(define (node-item k t) `((,k (the n lqaAddSet) 0 0 0 0 . 0) . ,t))
		(define node-set 'lqaAddSet)

		# a leaf, by its kind
		(define F
			(rule F "Leaf" '(k3 w3 q3 d3 x3 t3 g3 s3 z3 n3 m3)
				(next-turn (tset (node-item 11 't)) (num-set 11) node-set (num-set 0)
					(let* ((slots (λ (k) (pth (prem-at k) 'anl 'anr 'anr))) (below (λ (k) (pth (prem-at k) 'anl 'anl))) (after (λ (k) (pth (prem-at k) 'anr 'anl))) (fits (λ (k) (pth (prem-at k) 'anr 'anr)))
							(slot (λ (k j p) (moved-slot (both-at k) (held-at k) (below k) 'xSetS j p)))
							(row (λ (k name bounds extra)
								`(Lsyl (!! ,name ,@fresh ,@bounds xSetS hA) (iand
									(iand (iand ,(given-at k (fits k)) (iand ,(item-at k) (iand (iand ,(below k) ,(from-base (both-at k) 'high)) (iand ,(slot-is (on 'anr 'anl) (slot k 0 (fst (slots k)))) ,(slot k 1 (fst (snd (slots k))))))))
										,extra)
									(iand ,(then-of (both-at k) (held-at k) (after k)) ,(stops-of (both-at k) (held-at k) (fits k))))))))
						(up-to-more
							(cases* `(Lsyl lrn_leafsOf ,(pth (prem-at 0) 'anl 'anr 'anl))
								(row 1 'lrc_symbolRow '() (on 'anr 'anr))
								(cases* 'anr
									(row 2 'lrc_numberRow '() (on 'anr 'anr))
									(row 2 'lrc_stringRow '(f6 p6 r6 z6 n6 i6 k6) `(iand ,(slot 2 3 (snd (snd (slots 2)))) ,(on 'anr 'anr)))))
							(next-args (both-at 0)) (both-at 0) (fits 0))))))

		# a list goes to `wait-elements`, with 1 in `made`
		(theorem F lrcListedLast () "lrn_listed u4" '(ax_mp tru (orrd (La1i mEqId))))
		(theorem F lrcListedPlain () "lrn_listed (Tb1 u1)" '(ax_mp tru (orld (La1i mEqId))))
		(define (listed-as kind) `(La1i ,(if (= kind 4) 'lrcListedLast 'lrcListedPlain)))
		(define F
			(rule F "List" '(w3 p3 x3 t3 g3 s3 z3 n3 m3)
				(next-turn (tset (node-item 11 't)) (num-set 11) node-set (num-set 0)
					(let* ((given (λ (k) (pth (prem-at k) 'anl 'anr))) (below (λ (k) (pth (prem-at k) 'anl 'anl))) (go (λ (k) (pth (prem-at k) 'anr 'anl))) (fits (λ (k) (pth (prem-at k) 'anr 'anr)))
							(slot (λ (k j p) (moved-slot (both-at k) (held-at k) (below k) 'xSetS j p)))
							(row (λ (name kind)
								`(Lsyl (!! ,name ,@fresh xSetS hA) (iand
									(iand ,(given-at 1 (fits 1)) (iand ,(item-at 1) (iand (iand ,(below 1) ,(from-base (both-at 1) 'high)) (iand ,(slot-is 'anr (slot 1 0 (fst (snd (given 1))))) ,(slot 1 1 (snd (snd (given 1))))))))
									(!! iald o7 (exp (Lmpd ,(runs-on (held-at 2) (on 'anr 'anl) (from-held (held-at 2) 'placed) (on 'anr 'anr 'anl) (on 'anr 'anr 'anr))
										(Lsyl (lrcGoesLoopUse xSetS xSetS xSetS)(iand (Lsyl (lrcLoopGet ,(num-set kind) xSetS xSetS) (mpbid (Lsyl lrcLoopC (iand ,(old 'anr) (iand ,same ,same))) ,(go 2))) ,(listed-as kind)))))))))))
						(up-to-more (cases* (fst (given 0)) (row 'lrc_listRow 3) (row 'lrc_dottedRow 4)) (next-args (both-at 0)) (both-at 0) (fits 0))))))

		# octets, whose nodes are as they were in M
		(theorem F lrcListMoved ((M N B Q class) (p s e d set) (bound k set)) #"lrn_list M B Q (Tb1 u1) p s e d /\ lrn_kept M N B s e e -> lrn_list N B Q (Tb1 u1) p s e d"
			(let ((move `(Lsyl lrnListC (iand anr (iand ,same (iand ,same (iand ,same ,same)))))))
				`(!! opsUse k (La1i ,(num-set 3)) (mpbid ,move (Lsyl lrn_listStays (iand (mpbird ,move ,(on 'anl 'anl)) (iand ,(on 'anl 'anr) (La1i lrcLessSame))))))))
		(theorem F lrcOctetsFits ((i e n m class)) #"((pNat i /\ pNat e) /\ ~ paLT e i) /\ ((pNat n /\ pNat m) /\ paLT (pAdd n e) (pAdd m i)) -> (pNat n /\ pNat m) /\ paLT n m" (proof (by lia)))
		(define F
			(rule F "Octets" '(p3 i3 e3 d3 c3 x3 t3 g3 s3 z3 n3 m3)
				(next-turn (tset (node-item 11 't)) (num-set 11) node-set (num-set 0)
					(let* ((below (λ (k) (pth (prem-at k) 'anl 'anl 'anl))) (ends (λ (k) (pth (prem-at k) 'anl 'anl 'anr))) (data (λ (k) (pth (prem-at k) 'anl 'anr)))
							(listed (λ (k) (pth (data k) 'anr 'anr))) (nats (λ (k) `(Lsyl lrcOpenEnds ,(listed k)))) (fits (λ (k) `(Lsyl lrcOctetsFits (iand ,(nats k) ,(pth (prem-at k) 'anr 'anr)))))
							(slot (λ (k j p) (moved-slot (both-at k) (held-at k) (below k) 'xSetS j p)))
							(high `(Lsyl lrcListHigh (iand (iand ,(pth (nats 1) 'anl 'anr) ,(snd (ends 1))) (iand ,(from-base (both-at 1) 'nat-q) ,(from-base (both-at 1) 'high)))))
							(here `(iand ,(from-base (both-at 1) 'ready) (Lsyl lrcPlacedSelf ,(from-held (held-at 1) 'placed))))
							(moved `(Lsyl (!! lrcListMoved k2) (iand ,(listed 1) (Lsyl lrcNodesKept (iand
								(iand (Lsyl lrc_readyNats ,(from-base (both-at 1) 'ready)) (iand ,(from-held (held-at 1) 'same) (Lsyl lrc_writesNodes (Lsyl lrcPlacedWrites ,here)))) ,high))))))
						(up-to-more
							`(!! opsUse d4 (La1i (xSetP ,(num-set 4) xSetS)) (Lsyl (!! lrc_octetsRow ,@fresh f6 p6 r6 z6 n6 i6 k6 m6 xSetS hA) (iand
								(iand (iand ,(given-at 1 (fits 1)) (iand ,(item-at 1) (iand (iand ,(below 1) ,(from-base (both-at 1) 'high)) (iand ,(slot 1 0 (pth (data 1) 'anr 'anl 'anl)) ,(slot 1 1 (pth (data 1) 'anr 'anl 'anr))))))
									(iand anr (iand (iand ,moved ,(fst (data 1))) ,(ends 1))))
								(iand (mpbird (Lsyl lrcThenC anr) ,(then-of (both-at 1) (held-at 1) (pth (prem-at 1) 'anr 'anl))) ,(stops-of (both-at 1) (held-at 1) (fits 1))))))
							(next-args (both-at 0)) (both-at 0) (fits 0))))))

		# an element leaves 2 items
		(define F
			(rule F "Element" '(a3 t3 g3 s3 z3 n3 m3)
				(next-turn (tset (node-item 12 't)) (num-set 12) node-set (num-set 0)
					(let* ((below (λ (k) (pth (prem-at k) 'anl 'anl))) (go (λ (k) (pth (prem-at k) 'anl 'anr))) (fits (λ (k) (pth (prem-at k) 'anr))) (held (held-at 1))
							(nat-i (from-held held 'nat-i)) (zero (num-set 0)) (nodes-p (on 'anr 'anr)) (rest '((13 0 0 0 0 z . 0) . t))
							(stacked (λ (state-stack)
								`(Lsyl (!! lrcPushItem q7 ,(num-set 11) ,node-set ,zero ,(tset rest)) (iand
									(iand (sylc pAddNat ,nat-i ,(n 64)) (Lsyl (lrcHolds64 ,(num-set 11) ,node-set ,zero) (iand ,nat-i ,(snd nodes-p))))
									(Lsyl (!! lrcPushItem q7 ,(num-set 13) ,zero xSetS xSetS) (iand (iand ,nat-i (Lsyl (lrcHolds0 ,(num-set 13) ,zero xSetS) (iand ,nat-i ,(fst nodes-p)))) ,state-stack))))))
							(state (runs-on held (on 'anr 'anl 'anl 'anl) (placed-up held 128 (on 'anr 'anl 'anl 'anr)) (on 'anr 'anl 'anr 'anl) (on 'anr 'anl 'anr 'anr))))
						(up-to-more
							`(Lsyl (!! lrc_elementRow ,@fresh xSetS hA) (iand
								(iand ,(given-at 0 (fits 0)) (iand ,(item-at 0) (iand (iand ,(below 0) ,(from-base (both-at 0) 'high)) ,(made-at 0))))
								(iand
									(!! iald o7 (exp (Lmpd (iand ,(fst state) (Lsyl lrcPileOf (mpbid (Lsyl lrcStackAtC (iand (Lsyl lrcTwice ,nat-i) ,same)) ,(stacked (snd state)))))
										(Lsyl (lrcGoesUse xSetS blm_addSet xSetS)(Lsyl (lrcAtGet ,(tset (node-item 11 rest))) ,(go 1))))))
									,(stops-of (both-at 0) (held-at 0) (fits 0)))))
							(next-args (both-at 0)) (both-at 0) (fits 0))))))

		# the pair of what was made and the constant before it
		(theorem F lrcPairLoad ((X wff)) #"Tb1 (Tb0 (Tb1 u1)) = Tb1 (Tb1 u2) \/ X -> X" `(eori (sylc absurd (La1i ,(ne 13 11)) Lid) Lid))
		(define F
			(rule F "Pair" '(y3 c3 d3 t3 g3 s3 z3 n3 m3)
				(next-turn (tset '((13 0 0 0 0 y . 0) . t)) (num-set 13) (num-set 0) 'xSetS
					(let ((fits (pth (prem-at 0) 'anr 'anr)))
						(up-to-more
							`(Lsyl (!! lrc_pairRow ,@fresh xSetS hA) (iand
								(iand ,(given-at 0 fits) (iand ,(item-at 0) (iand (iand (Lsyl lrcPairLoad ,(pth (rest-at 0) 'anr 'anr)) ,(made-at 0)) ,(pth (prem-at 0) 'anl))))
								(iand ,(then-of (both-at 0) (held-at 0) (pth (prem-at 0) 'anr 'anl)) ,(stops-of (both-at 0) (held-at 0) fits))))
							(next-args (both-at 0)) (both-at 0) fits)))))

		# -- In front of `wait-elements`, for a list of the kind w: INNER is in the context of `both`, the kind, the state, and what is held
		(define (loop-turn kind node items inner)
			`(Lsyl (lrcLoopPut ,kind ,node ,items) (exp (!! iald o1 (!! iald j1 (!! iald v1 (exp
				(Lmpd (Lsyl (lrcLoopHeld hA) (iand (iand ,(from-base (on 'anl 'anl) 'ready) ,(on 'anr 'anl)) ,(on 'anr 'anr))) (exp ,inner)))))))))
		(define (l-both k) (lift k (on 'anl 'anl 'anl))) (define (l-kind k) (lift k (on 'anl 'anl 'anr))) (define (l-run k) (lift k (on 'anl 'anr 'anl))) (define (l-held k) (lift k 'anr))
		(define (l-prem k) `(Lsyl anr ,(l-both k)))
		(define (loop-args both nat-x kind) `(Lsyl blr_args3 (iand ,nat-x (iand ,(from-base both 'nat-a) ,(n kind)))))
		(theorem F lrcKindC ((P L R M A X O D S class) (b set))
			"O = D -> (blp_ok P L R bln_wait_elements M (sxd_from1 (cgr_w X (cgr_w A (cgr_w O mz)))) b S <-> blp_ok P L R bln_wait_elements M (sxd_from1 (cgr_w X (cgr_w A (cgr_w D mz)))) b S)" (proof (by congr)))
		# the kind is the number of its case, the last fact
		(define (as-kind p) `(mpbird (Lsyl lrcKindC anr) ,p))
		(define F
			(rule F "End" '(w3 t3 g3 s3 z3 n3 m3)
				(loop-turn 'xSetS (num-set 0) 'xSetS
					(let* ((fits (pth (l-prem 1) 'anr)) (both (l-both 1)) (is-1 (pth (l-prem 1) 'anl 'anl)) (go (pth (l-prem 1) 'anl 'anr))
							(next `(Lmpd (iand ,(l-run 1) (Lsyl lrcPileOf ,(from-held (l-held 1) 'stack))) (Lsyl (lrcGoesUse xSetS xSetS xSetS)(mpbid (Lsyl lrcGoesC (iand ,same (iand ,same (iand ,same (iand ,is-1 ,same))))) (Lsyl (lrcAtGet xSetS) ,go)))))
							(row (λ (name kind)
								(as-kind (up-to-more `(Lsyl (!! ,name o5 y5 u5 xSetS) (iand (iand ,(from-held (l-held 1) 'ready) ,(nat-more both fits)) ,next)) (loop-args both (n 0) kind) both fits)))))
						(cases* (l-kind 0) (row 'lrc_waitEnd 3) (row 'lrc_dottedEnd 4))))))

		(theorem F lrcMadeC ((M A Z X class)) "Z = X -> (lrc_made M A Z <-> lrc_made M A X)" (proof (by congr)))
		# a node a waits as the item WHAT, K facts behind `held`; then the loop goes on from V, the slot of the next one, by GO and SLOT of the number of facts behind it. IS-V proves whether V is 0
		(define (wait-row name what kind k below slot is-v fits go)
			(let* ((k (+ k 1)) (both (l-both k)) (held (l-held k)) (o-held (l-held (+ k 1))) (nat-i (from-held o-held 'nat-i)) (zero (num-set 0)) (rec (on 'anr 'anr))
					(one (old 'anr)) (made-1 (λ (eq p) `(mpbid (Lsyl lrcMadeC ,eq) ,p)))
					(node `(iand ,(below k) ,(from-base both 'high))) (nat-x `(Lsyl anl (Lsyl lrcNodeIn (iand ,(from-held held 'ready) ,node))))
					(state (runs-on o-held (on 'anr 'anl 'anl 'anl) (placed-up o-held 64 (on 'anr 'anl 'anl 'anr)) (on 'anr 'anl 'anr 'anl) (made-1 one (on 'anr 'anl 'anr 'anr)))))
				`(!! opsUse a4 (La1i ,(num-set 1))
					,(up-to-more
						`(Lsyl (!! ,name ,@fresh xSetS hA) (iand
							(iand (iand (iand (iand ,(from-held held 'ready) ,(nat-more both (fits k))) ,(from-held held 'placed)) (iand ,(from-held held 'consts) ,(from-held held 'count)))
								(iand (iand (iand ,node ,(slot k)) ,(is-v k)) (iand ,(pth (l-run k) 'anr 'anl 'anr) (mpbird (Lsyl lrcMadeC anr) ,(pth (l-run k) 'anr 'anr)))))
							(iand
								(!! iald o7 (exp (Lmpd (iand ,(fst state) (Lsyl (!! lrcPushItem q7 ,(num-set what) ,node-set ,zero xSetS) (iand (iand ,nat-i (Lsyl (lrcHolds0 ,(num-set what) ,node-set ,zero) (iand ,nat-i ,rec))) ,(snd state))))
									(Lsyl (lrcGoesLoopUse xSetS blm_addSet xSetS)(iand (Lsyl (lrcLoopGet ,(num-set kind) xSetS ,(tset (node-item what 't))) ,(go (+ k 1))) ,(listed-as kind))))))
								,(stops-of both held (fits k)))))
						(loop-args both nat-x kind) both (fits k)))))
		(define F
			(rule F "Step" '(w3 a3 r3 t3 g3 s3 n3 m3)
				(loop-turn 'xSetS node-set 'xSetS
					(let* ((below (λ (k) (pth (l-prem k) 'anl 'anl))) (fits (λ (k) (pth (l-prem k) 'anr 'anr))) (slot (λ (k) (moved-slot (l-both k) (l-held k) (below k) 'xSetS 2 (pth (l-prem k) 'anl 'anr 'anl))))
							# D facts behind `held` is the kind
							(go (λ (d) (λ (k) `(mpbid (Lsyl lrcLoopC (iand ,(lift (- k d) 'anr) (iand ,same ,same))) ,(pth (l-prem k) 'anr 'anl)))))
							(row (λ (name kind k is-v) (wait-row name 12 kind k below slot is-v fits (go 1)))))
						(cases* (l-kind 0)
							(as-kind `(casesd (exp ,(row 'lrc_waitLast 3 2 (λ (k) (lift (- k 2) 'anr)))) (exp ,(row 'lrc_waitMore 3 2 (λ (k) (lift (- k 2) 'anr))))))
							(as-kind (row 'lrc_dottedMore 4 1 (λ (k) `(Lmpd ,(lift (- k 1) 'anr) ,(pth (l-prem k) 'anl 'anr 'anr))))))))))
		(define F
			(rule F "Last" '(a3 t3 g3 s3 n3 m3)
				(loop-turn (num-set 4) node-set 'xSetS
					(let* ((below (λ (k) (pth (l-prem k) 'anl 'anl))) (fits (λ (k) (pth (l-prem k) 'anr 'anr))) (none (λ (k) (lift (- k 1) 'anr)))
							(slot (λ (k) `(mpbird (Lsyl lrnSlotC (iand ,same (iand ,same (iand ,same (iand ,same ,(none k)))))) ,(moved-slot (l-both k) (l-held k) (below k) (num-set 0) 2 (pth (l-prem k) 'anl 'anr)))))
							(go (λ (k) `(mpbird (Lsyl lrcLoopC (iand ,same (iand ,(none k) ,same))) ,(pth (l-prem k) 'anr 'anl)))))
						`(!! opsUse r4 (La1i ,(num-set 0)) ,(wait-row 'lrc_dottedLast 11 4 1 below slot none fits go))))))

		# -- All of them
		(theorem F lrcTurnsHold ((P L R M A Q K U Y T C N E class) (b set) (hA "xSet A")) (str base " -> lrc_turns " rule-args)
			(let ((holds (λ (name) `(,(string->symbol (str "lrcTurn" name "Holds")) hA))))
				`(iand (iand (iand ,(holds "Leaf") (iand ,(holds "List") ,(holds "Octets"))) (iand ,(holds "End") (iand ,(holds "Step") ,(holds "Last"))))
					(iand (iand ,(holds "Element") ,(holds "Pair")) (Lsyl lrc_nodesBase (Lsyl lrc_readyNats ,(on 'anl 'anl 'anl)))))))

		# -- The datum that began in M, with its item alone
		(theorem F lrcStackEndC ((M B J X Z class)) "X = Z -> (lrl_stack M B J X <-> lrl_stack M B J Z)" (proof (by congr)))
		(theorem F lrcPileNone ((M B class) (j t set)) #"t = mz /\ lrc_pile M B j t -> j = B"
			(cases* 'anr `(Lsyl lrl_stackEmpty (mpbid (Lsyl lrcStackEndC ,(on 'anl 'anl)) anr))
				`(!! opsElim x1 (exp (sylc absurd (La1i (xPairNe ,(tset '(11 x 0 0 0 0 . 0)))) (mEqTrd (opsSym ,(on 'anr 'anl 'anr)) ,(on 'anl 'anl)))))))
		(theorem F lrcStepsNone ((Q N class)) (str #"pNat Q /\ pNat N -> " (steps-of "mz") " = N")
			`(mEqTrd (Lsyl Taddeq1 (Lsyl pMul0 (Lsyl lrcTurnNat anl))) (Lsyl Tadd01 anr)))
		(theorem F lrcWalkRoom ((e x n m class)) #"((pNat e /\ pNat x) /\ n = mz) /\ m = pMul (Tb1 u2) e -> (pNat n /\ pNat m) /\ ~ paLT (pAdd (pAdd m (pMul (Tb1 u2) x)) (Tb1 u1)) (pAdd n (pMul (Tb1 u2) e))" (proof (by lia)))
		(define behind-facts #"((blm_same (lrc_writes A Q U) M m /\ (lrc_consts m A Q Y T g s j /\ lrc_count m A C j)) /\ lrc_more G S g s)")
		(define next-ok "blp_ok P L R lrc_next m (sxd_from1 (cgr_w A mz)) b N")
		(def F lrc_behind ((P L R M A Q U Y T C G S D N class) (b set) (dummy m g s j z set)) wff
			(str "A. m A. g A. s A. j ((" behind-facts #" /\ (lrc_top m A U /\ E. z (lrc_made m A z /\ pr z D e. g))) -> " next-ok ")"))
		(theorem F lrcBehindAt ((P L R M A Q U Y T C G S D N class) (m g s j z b set))
			(str "lrc_behind P L R M A Q U Y T C G S D N b -> ((" behind-facts #" /\ (lrc_top m A U /\ (lrc_made m A z /\ pr z D e. g))) -> " next-ok ")")
			`(exp (Lmpd (iand ,(on 'anr 'anl) (iand ,(on 'anr 'anr 'anl) (Lsyl (!! iex z) ,(on 'anr 'anr 'anr)))) (Lsyl (!! eal j) (Lsyl (!! eal s) (Lsyl (!! eal g) (Lsyl (!! eal m) anl)))))))
		(theorem F lrcTopC ((M A U X class)) "U = X -> (lrc_top M A U <-> lrc_top M A X)" (proof (by congr)))
		(define (steps-eq eq) `(Lsyl Taddeq1 (Lsyl Tmuleq2 ,eq)))
		(define (with-steps eq p) `(mpbid ,(congr 'congr_blp_ok same same same same same same same eq) ,p))
		(theorem F lrcBehindAfter ((P L R M A Q U Y T C N G S D class) (b t n set) (bound g2 s2 z2 o1 j1 v1 set))
			(str #"((t = mz /\ n = mz) /\ (pNat Q /\ pNat N)) /\ lrc_behind P L R M A Q U Y T C G S D N b -> lrc_after " world " t G S D n")
			(let* ((g (on 'anl 'anl)) (run (on 'anr 'anl)) (more (on 'anl 'anr)))
				`(!! iald g2 (!! iald s2 (!! iald z2 (exp (Lsyl (lrcAtPut xSetS) (!! iald o1 (!! iald j1 (!! iald v1 (exp
					,(with-steps `(opsSym (mEqTrd ,(steps-eq (pth g 'anl 'anl 'anr)) (Lsyl lrcStepsNone ,(pth g 'anl 'anr))))
						`(Lmpd (iand (iand ,(pth run 'anl) ,(fst more)) (iand (mpbid (Lsyl lrcTopC (Lsyl lrcPileNone (iand ,(pth g 'anl 'anl 'anl) ,(on 'anr 'anr)))) ,(pth run 'anr 'anl 'anr)) (iand ,(pth run 'anr 'anr) ,(snd more))))
							(Lsyl lrcBehindAt ,(pth g 'anr)))))))))))))))
		(define F
			(lifted F 'lrcPileAlone '(M U) '((t set)) '((w W)) (λ (w) (str #"t = mz /\ (mem_raw_loadRel M U u8 (Tb1 (Tb1 u2)) /\ mem_raw_loadRel M (pAdd U u8) u8 " w ") -> lrc_pile M U (pAdd U u40) (lrc_item (Tb1 (Tb1 u2)) " w " mz t)"))
				`(orrd (!! iex w (iand (iand ,same (sylc xPairEq ,same anl)) anr)))))

		# `made` has some value
		(define at-made "(pAdd A blf_reader_made)")
		(theorem F lrcMadePlace ((A O class)) (str #"(pNat A /\ pNat O) /\ ~ paLT O (pAdd A blc_size_reader) -> ~ paLT " at-made #" A /\ ~ paLT O (pAdd " at-made " u8)") (proof (by lia)))
		(theorem F lrcMadeSome ((P L M A Q K class) (bound x set)) "lrc_ready P L M A Q K -> E. x lrc_made M A x"
			(let ((nats 'lrc_readyNats) (size (offset "blc_size_reader")))
				`(Lsyl (!! lrwLoadHas x) (Lsyl anr (Lsyl lrc_areaOf (iand Lid (iand (iand (sylc pAddNat ,(fst nats) ,(n (offset "blf_reader_made"))) ,(n 8))
					(Lsyl lrcMadePlace (iand (iand ,(fst nats) (Lsyl lrc_nat_out ,nats)) (Lsyl lrc_up_out (iand ,nats (La1i (iani ,(bkM-nat size) ,(le size size))))))))))))))
		(theorem F lrcNilHas ((M A Q Y T G S J class)) "lrc_consts M A Q Y T G S J -> pr u1 lm_nil e. G" `(Lsyl (lrcLessAll ,(num-set 1) ,(tset '(0 . 0))) (iand anr (La1i lrcFirst1x10))))

		(define (datum-given a u g s j x e d)
			(str "((lrc_ready P L M " a #" Q N /\ (lrc_consts M " a " Q Y T " g " " s " " j #" /\ lrc_count M " a " C " j #")) /\ ((lrn_is M (lrc_nodes " a " Q) " leafs " " x " " e " " d #" /\ ~ paLT (pAdd (pMul u2 Q) u2) " e
				#") /\ lrc_waits M " a " Q " u " (lrn_at (lrc_nodes " a " Q) " x #"))) /\ (lrc_behind P L R M " a " Q " u " Y T C " g " " s " " d #" N b /\ lrc_stops P L R M " a " Q " u " N b)"))
		(define datum-text (λ (a u g s j x e d) (str (datum-given a u g s j x e d) " -> blp_ok P L R lrc_next M (sxd_from1 (cgr_w " a " mz)) b (pAdd (lrc_steps Q " e ") N)")))
		(define g-ready (on 'anl 'anl 'anl)) (define g-consts (on 'anl 'anl 'anr 'anl)) (define g-count (on 'anl 'anl 'anr 'anr)) (define g-is (on 'anl 'anr 'anl 'anl)) (define g-high (on 'anl 'anr 'anl 'anr)) (define g-waits (on 'anl 'anr 'anr))
		(define g-ends `(Lsyl lrn_isEnds ,g-is)) (define nat-n (pth g-ready 'anl 'anl 'anl 'anr)) (define nat-s (pth `(Lsyl lrc_hasSizes ,(fst g-consts)) 'anl 'anl)) (define nat-u (pth g-waits 'anl 'anl 'anl))
		(theorem F lrcDatumSets ((P L R M Q Y T C N class) (a u g1 s1 j1 x e d b set) (bound z1 t1 n1 m1 set) (hM "xSet M")) (datum-text "a" "u" "g1" "s1" "j1" "x" "e" "d")
			(let* ((up4 (λ (p) (lift 4 p))) (nats `(Lsyl lrc_readyNats ,g-ready)) (made (on 'anl 'anl 'anl 'anr)) (t-0 (on 'anl 'anl 'anr)) (n-0 (on 'anl 'anr)) (m-is (on 'anr 'anr)) (nat-e (pth g-ends 'anl 'anr)) (nat-x (pth g-ends 'anl 'anl)) (fits (pth g-waits 'anl 'anr))
					(turns `(Lsyl (lrcTurnsHold xSetS) (iand (iand (iand ,g-ready ,nat-n) ,(on 'anr 'anr)) (iand ,nat-e ,g-high))))
					(walked `(Lsyl lrc_walk (iand (iand (iand ,(up4 turns) (iand ,(up4 nat-e) ,(up4 `(Lsyl ordIrrefl ,nat-e)))) ,(up4 g-is))
						(iand (iand (iand ,(up4 `(Lsyl lrcNilHas ,g-consts)) ,(up4 nat-s)) (Lsyl lrcBehindAfter (iand (iand (iand ,t-0 ,n-0) (iand ,(up4 (snd nats)) ,(up4 nat-n))) ,(up4 (on 'anr 'anl)))))
							(Lsyl lrcWalkRoom (iand (iand (iand ,(up4 nat-e) ,(up4 nat-x)) ,n-0) ,m-is))))))
					(placed `(iand (iand ,(pth g-waits 'anl 'anl) (Lsyl lrcWaitLia (iand (iand (Lsyl lrc_nat_consts_at ,nats) ,nat-u) ,fits)))
						(iand (Lsyl lrcFartherUp (iand (iand (iand ,nat-u ,nat-u) ,(n 64)) (Lsyl ordIrrefl ,nat-u))) ,fits)))
					(what `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl blm_zero ,nat-u) same same) ,(pth g-waits 'anr 'anr 'anl))))
				`(Lmpd (Lsyl (!! lrcMadeSome z1) ,g-ready) (!! opsElim z1 (exp (!! opsUse t1 (La1i ,(num-set 0)) (!! opsUse n1 (La1i ,(num-set 0)) (!! opsUseNat m1 (sylc pMulNat ,(n 5) ,(lift 3 nat-e))
					,(with-steps (steps-eq m-is)
						`(Lmpd (iand
								(iand (iand (La1i (ax_mp tru blm_same0)) (iand ,(up4 g-consts) ,(up4 g-count))) (iand (iand ,(up4 placed) ,(up4 (pth g-waits 'anr 'anl))) ,made))
								(Lsyl (lrcPileAlone blm_addSet) (iand ,t-0 (iand ,(up4 what) ,(up4 (pth g-waits 'anr 'anr 'anr))))))
							(Lsyl (lrcGoesUse hM blm_addSet xSetS)(Lsyl (lrcAtGet ,(tset (node-item 11 't))) ,walked))))))))))))
		(define F
			(lifted F 'lrcDatumAll '(P L R M Q Y T C N) '((b set) (hM "xSet M"))
				(list (list 'a 'A (pth g-ready '(Lsyl anl lrc_readyNats))) (list 'u 'U nat-u) '(g1 G) (list 's1 'S nat-s) (list 'j1 'J (pth g-count 'anr 'anl 'anr)) (list 'x 'X (pth g-ends 'anl 'anl)) (list 'e 'E (pth g-ends 'anl 'anr)) '(d D))
				datum-text '(lrcDatumSets hM)))
		(theorem F pub lrc_datum ((P L R M A Q U Y T C N G S J X E D class) (b set) (hM "xSet M") (hG "xSet G") (hD "xSet D")) (datum-text "A" "U" "G" "S" "J" "X" "E" "D") '(lrcDatumAll hM hG hD))
))
