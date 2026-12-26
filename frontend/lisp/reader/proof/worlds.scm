# The places from which all goes well while a datum that began in M becomes constants, as the set that `lrc_turns` speaks of
(define-library (frontend lisp reader proof worlds)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) num-set sym tr refl)
		(only (frontend sx source tac) tset meet at-of clashed)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof piles) held-text item-loads)
		(prefix (only (frontend lisp reader proof piles) F) frontend/lisp/reader/proof/piles:)
		(prefix (only (frontend lisp reader proof plainrows) F) frontend/lisp/reader/proof/plainrows:)
		(prefix (only (frontend lisp reader proof data) F) frontend/lisp/reader/proof/data:))
	(export F place-words wait-args steps-of)
	(begin
		(define F (unit "frontend/lisp/reader/proof/worlds"))
		(import-unit F frontend/lisp/reader/proof/piles:F)
		(import-unit F frontend/lisp/reader/proof/plainrows:F)
		(import-unit F frontend/lisp/reader/proof/data:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define old (λ (p) `(Lsyl ,p anl)))

		# -- From N steps on and K turns more, with the items X in front of `next-item` or, for a list of the kind O from the node W on, of `wait-elements`
		(define place-words "P L R M A Q U Y T C N")
		(define places '(P L R M A Q U Y T C N))
		(define (steps-of k) (str "(pAdd (pMul (lrc_turn Q) " k ") N)"))
		(define (wait-args w o) (str "(sxd_from1 (cgr_w " w " (cgr_w A (cgr_w " o " mz))))"))
		(define (goes-at m j v x g s z k)
			(str "(lrc_running M " m " A Q U Y T C " j " " g " " s " " z " " v #" /\ lrc_pile " m " U " j " " x ") -> blp_ok P L R lrc_next " m " (sxd_from1 (cgr_w A mz)) b " (steps-of k)))
		(define (loop-at m j v o w x g s k)
			(str "(lrc_running M " m " A Q U Y T C " j " " g " " s " u1 " v #" /\ lrl_stack " m " U " j " " x ") -> blp_ok P L R bln_wait_elements " m " " (wait-args w o) " b " (steps-of k)))
		(def F local lrc_goes ((P L R M A Q U Y T C N X G S Z K class) (b set) (dummy m j v set)) wff (str "A. m A. j A. v (" (goes-at "m" "j" "v" "X" "G" "S" "Z" "K") ")"))
		(def F local lrc_goesLoop ((P L R M A Q U Y T C N O W X G S K class) (b set) (dummy m j v set)) wff (str "lrn_listed O -> A. m A. j A. v (" (loop-at "m" "j" "v" "O" "W" "X" "G" "S" "K") ")"))
		(define goes-use (λ (m j v) (str "lrc_goes " place-words " X G S Z K b -> (" (goes-at m j v "X" "G" "S" "Z" "K") ")")))
		(define loop-use (λ (m j v) (str "lrc_goesLoop " place-words #" O W X G S K b /\ lrn_listed O -> (" (loop-at m j v "O" "W" "X" "G" "S" "K") ")")))
		(theorem F lrcGoesSets ((P L R M A Q U Y T C N X G S Z K class) (b set) (bound m j v set)) (goes-use "m" "j" "v") '(Lsyl (!! eal v) (Lsyl (!! eal j) (!! eal m))))
		(theorem F lrcGoesLoopSets ((P L R M A Q U Y T C N O W X G S K class) (b set) (bound m j v set)) (loop-use "m" "j" "v") '(Lsyl (!! eal v) (Lsyl (!! eal j) (Lsyl (!! eal m) (Lmpd anr anl)))))
		(define F (lifted F 'lrcGoesUse (append places '(X G S Z K)) '((b set)) '((m H) (j J) (v V)) goes-use '(!! lrcGoesSets m j v)))
		(define F (lifted F 'lrcGoesLoopUse (append places '(O W X G S K)) '((b set)) '((m H) (j J) (v V)) loop-use '(!! lrcGoesLoopSets m j v)))
		(theorem F lrcPileOf ((M B J T class)) "lrl_stack M B J T -> lrc_pile M B J T" (named '(orld Lid)))

		# -- Their set
		(theorem F lrcGoesC ((P L R M A Q U Y T C N X G S Z K D E H I J class) (b set))
			(str #"X = D /\ (G = E /\ (S = H /\ (Z = I /\ K = J))) -> (lrc_goes " place-words " X G S Z K b <-> lrc_goes " place-words " D E H I J b)") (proof (by congr)))
		(theorem F lrcGoesLoopC ((P L R M A Q U Y T C N O W X G S K D E H I J V class) (b set))
			(str #"O = D /\ (W = E /\ (X = H /\ (G = I /\ (S = J /\ K = V)))) -> (lrc_goesLoop " place-words " O W X G S K b <-> lrc_goesLoop " place-words " D E H I J V b)") (proof (by congr)))
		(define (at-place x g s z k) (str "pr mz (pr " x " (pr (pr " g " " s ") (pr " z " " k ")))"))
		(define (loop-place o w x g s k) (str "pr u1 (pr (pr " o " " w ") (pr " x " (pr (pr " g " " s ") " k ")))"))
		(def F local lrcAtIf ((P L R M A Q U Y T C N V X G S Z K class) (b set)) wff (str "V = " (at-place "X" "G" "S" "Z" "K") " -> lrc_goes " place-words " X G S Z K b"))
		(def F local lrcLoopIf ((P L R M A Q U Y T C N V O W X G S K class) (b set)) wff (str "V = " (loop-place "O" "W" "X" "G" "S" "K") " -> lrc_goesLoop " place-words " O W X G S K b"))
		(def F local lrcAtsIf ((P L R M A Q U Y T C N V class) (b set) (dummy x g s z k set)) wff (str "A. x A. g A. s A. z A. k lrcAtIf " place-words " V x g s z k b"))
		(def F local lrcLoopsIf ((P L R M A Q U Y T C N V class) (b set) (dummy o w x g s k set)) wff (str "A. o A. w A. x A. g A. s A. k lrcLoopIf " place-words " V o w x g s k b"))
		(def F local lrcPlaceIn ((P L R M A Q U Y T C N V class) (b set)) wff (str "lrcAtsIf " place-words #" V b /\ lrcLoopsIf " place-words " V b"))
		(def F local lrc_world ((P L R M A Q U Y T C N class) (b set) (dummy y set)) class (str "{y | lrcPlaceIn " place-words " y b}"))
		(theorem F lrcPlaceInC ((P L R M A Q U Y T C N X Y0 class) (b set)) (str "X = Y0 -> (lrcPlaceIn " place-words " X b <-> lrcPlaceIn " place-words " Y0 b)") (proof (by congr)))
		(define world (str "(lrc_world " place-words " b)"))
		(theorem F lrcWorldAt ((P L R M A Q U Y T C N class) (b y set)) (str "y ec. " world " <-> lrcPlaceIn " place-words " y b") '(!! mBeta y1 (Lsyl lrcPlaceInC (bi2i mSetEq))))
		(theorem F lrcAtIfC ((P L R M A Q U Y T C N V X G S Z K D E H I J class) (b set))
			(str #"X = D /\ (G = E /\ (S = H /\ (Z = I /\ K = J))) -> (lrcAtIf " place-words " V X G S Z K b <-> lrcAtIf " place-words " V D E H I J b)") (proof (by congr)))
		(theorem F lrcLoopIfC ((P L R M A Q U Y T C N V O W X G S K D E H I J Z class) (b set))
			(str #"O = D /\ (W = E /\ (X = H /\ (G = I /\ (S = J /\ K = Z)))) -> (lrcLoopIf " place-words " V O W X G S K b <-> lrcLoopIf " place-words " V D E H I J Z b)") (proof (by congr)))
		(theorem F lrcAtsUse ((P L R M A Q U Y T C N class) (b y x g s z k set)) (str "lrcAtsIf " place-words " y b -> lrcAtIf " place-words " y x g s z k b") (use-all '(x1 g1 s1 z1 k1) '(x g s z k) 'lrcAtIfC))
		(theorem F lrcLoopsUse ((P L R M A Q U Y T C N class) (b y o w x g s k set)) (str "lrcLoopsIf " place-words " y b -> lrcLoopIf " place-words " y o w x g s k b") (use-all '(o1 w1 x1 g1 s1 k1) '(o w x g s k) 'lrcLoopIfC))
		(define at-tree '(0 x (g . s) z . k)) (define loop-tree '(1 (o . w) x (g . s) . k))
		(define (from-world tree all part)
			`(!! opsUse y1 (La1i ,(tset tree)) (Lmpd anr (Lsyl ,all (Lsyl ,part (Lsyl (bi1i lrcWorldAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl))))))))
		(define F
			(lifted F 'lrcAtGet places '((g s z k b set)) '((x X)) (λ (x) (str "lrc_at " world " " x " g s z k -> lrc_goes " place-words " " x " g s z k b")) (from-world at-tree 'lrcAtsUse 'anl)))
		(define F
			(lifted F 'lrcLoopGet places '((g s k b set)) '((o O) (w W) (x X)) (λ (o w x) (let ((all (str o " " w " " x " g s k"))) (str "lrc_loop " world " " all " -> lrc_goesLoop " place-words " " all " b")))
				(from-world loop-tree 'lrcLoopsUse 'anr)))
		# TREE is in the set, from what it says itself: ATS and LOOPS are of a name y1 of it
		(define (into-world tree ats loops)
			`(!! opsUse y1 (La1i ,(tset tree)) (mpbid (Lsyl lnInC (iand anr ,refl)) (Lsyl sx_elOf (Lsyl (bi2i lrcWorldAt) (iand ,ats ,loops))))))
		(define (for-names names body) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,body) names))
		(define (iands ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))
		(define is-tree (tr (sym (on 'anl 'anr)) 'anr))
		(define other-at '(0 x2 (g2 . s2) z2 . k2)) (define other-loop '(1 (o2 . w2) x2 (g2 . s2) . k2))
		(define F
			(lifted F 'lrcAtPut places '((g s z k b set)) '((x X)) (λ (x) (str "lrc_goes " place-words " " x " g s z k b -> lrc_at " world " " x " g s z k"))
				(into-world at-tree
					(for-names '(x2 g2 s2 z2 k2) (let ((is (at-of (meet at-tree other-at is-tree)))) `(mpbid (Lsyl lrcGoesC ,(iands (map is '(x g s z k)))) ,(on 'anl 'anl))))
					(for-names '(o2 w2 x2 g2 s2 k2) (clashed (meet at-tree other-loop is-tree))))))
		(define F
			(lifted F 'lrcLoopPut places '((g s k b set)) '((o O) (w W) (x X)) (λ (o w x) (let ((all (str o " " w " " x " g s k"))) (str "lrc_goesLoop " place-words " " all " b -> lrc_loop " world " " all)))
				(into-world loop-tree
					(for-names '(x2 g2 s2 z2 k2) (clashed (meet loop-tree other-at is-tree)))
					(for-names '(o2 w2 x2 g2 s2 k2) (let ((is (at-of (meet loop-tree other-loop is-tree)))) `(mpbid (Lsyl lrcGoesLoopC ,(iands (map is '(o w x g s k)))) ,(on 'anl 'anl)))))))

		# -- 1 turn more is enough for the steps of a turn
		(theorem F lrcTurnSum ((T B D N class)) #"((pNat T /\ pNat B) /\ (pNat D /\ pNat N)) /\ ~ paLT D (pAdd B T) -> pNat (pAdd D N) /\ ~ paLT (pAdd D N) (pAdd T (pAdd B N))" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcNextUp ((K E class)) "lrc_fits K E -> pNat (ms K) /\\ ~ paLT E (ms K)" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcTurnMore ((Q N K E class) (bound d set)) (str #"pNat Q /\ (pNat N /\ lrc_fits K E) -> pNat " (steps-of "E") #" /\ ~ paLT " (steps-of "E") " (pAdd (lrc_turn Q) " (steps-of "K") ")")
			(let* ((turn '(Lsyl lrcTurnNat anl)) (nat-n (on 'anr 'anl)) (nat-k (on 'anr 'anr 'anl 'anl)) (nat-e (on 'anr 'anr 'anl 'anr)) (next `(Lsyl lrcNextUp ,(on 'anr 'anr))))
				`(Lsyl lrcTurnSum (iand (iand (iand ,turn (sylc pMulNat ,turn ,nat-k)) (iand (sylc pMulNat ,turn ,nat-e) ,nat-n))
					(mpbid (noteqd (Lsyl ordLtCongR (sylc pMulS ,turn ,nat-k))) (Lsyl (!! lrcMulLe d) (iand (iand ,turn (iand ,(fst next) ,nat-e)) ,(snd next))))))))
		(theorem F lrcStepsSum ((B N class)) #"pNat B /\ pNat N -> pNat (pAdd B N) /\ ~ paLT (pAdd B N) N" (proof (by lia)))
		(theorem F lrcStepsNat ((Q N K class)) (str #"pNat Q /\ (pNat N /\ pNat K) -> pNat " (steps-of "K") #" /\ ~ paLT " (steps-of "K") " N")
			`(Lsyl lrcStepsSum (iand (sylc pMulNat (Lsyl lrcTurnNat anl) ,(on 'anr 'anr)) ,(on 'anr 'anl))))
		(theorem F lrc_stopsMore ((P L R M A Q K I N X class) (b set) (bound o w t u set))
			#"(lrc_ready P L M A Q K /\ lrc_stops P L R M A Q I N b) /\ (pNat X /\ ~ paLT X N) -> lrc_stops P L R M A Q I X b"
			`(!! iald o (!! iald w (exp (Lmpd (Lsyl (!! lrcStopsSet o w) (iand ,(on 'anl 'anl 'anr) anr))
				(Lsyl (!! blr_upto t u xSetS) (iand (Lsyl blr_args2 (iand (Lsyl anl (Lsyl lrc_readyNats ,(on 'anl 'anl 'anl))) (Lsyl anl (Lsyl anr ,(on 'anr 'anr))))) ,(on 'anl 'anr))))))))

		# -- The state behind a turn
		(define popped-rest (λ (c n x) (str #"((~ paLT (lrc_consts_at A Q) (pAdd i u40) /\ lrc_top M1 A (pAdd i u40)) /\ (" (item-loads "M1" "i" c n) #" /\ (" c #" = Tb1 (Tb1 u2) \/ mem_raw_loadRel M1 (pAdd i (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u8 " x ")))")))
		(define F
			(lifted F 'lrcPopped '(P L M M1 A Q K U Y T C G S Z V) '((j t set) (bound i r set) (hA "xSet A")) '((c E) (n W) (x X))
				(λ (c n x) (str #"(lrc_ready P L M A Q K /\ lrc_running M M1 A Q U Y T C j G S Z V) /\ lrc_pile M1 U j (lrc_item " c " " n " " x " t) -> E. i ((" held-text #") /\ " (popped-rest c n x) ")"))
				'(!! lrc_popped i r hA)))
		(theorem F lrcHeldRuns ((P L M M1 O A Q K U Y T C G S V J W class) (i t set) (hA "xSet A") (hS "xSet S") (hV "xSet V"))
			(str "((" held-text #") /\ blm_same (lrc_moves A Q i) M1 O) /\ ((lrc_placed A Q U J /\ lrc_top O A J) /\ lrc_made O A W) -> lrc_running M O A Q U Y T C J G S W V /\ lrl_stack O U i t")
			`(iand (iand ,(pth `(Lsyl (lrc_heldMoves hA hS hV) anl) 'anl) anr) ,(pth `(Lsyl (lrc_heldMoves hA hS hV) anl) 'anr)))
		# what waits up to J in front of `wait-elements`: nothing is taken there
		(theorem F lrcLoopHeld ((P L M M1 A Q K U Y T C G S Z V class) (i t set) (hA "xSet A"))
			(str #"(lrc_ready P L M A Q K /\ lrc_running M M1 A Q U Y T C i G S Z V) /\ lrl_stack M1 U i t -> " held-text)
			(let* ((state (on 'anl 'anr)) (placed (pth state 'anr 'anl 'anl)))
				`(iand (iand (iand (Lsyl (lrc_writtenReady hA) (iand (iand ,(on 'anl 'anl) (Lsyl lrcPlacedSelf ,placed)) ,(pth state 'anl 'anl))) ,placed) ,(pth state 'anl)) anr)))
		(theorem F lrcFartherUp ((U I K class)) #"((pNat U /\ pNat I) /\ pNat K) /\ ~ paLT I U -> pNat (pAdd I K) /\ ~ paLT (pAdd I K) U" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcPlacedUp ((A Q U I K class)) #"lrc_placed A Q U I /\ (pNat K /\ ~ paLT (lrc_consts_at A Q) (pAdd I K)) -> lrc_placed A Q U (pAdd I K)"
			`(iand ,(on 'anl 'anl) (iand (Lsyl lrcFartherUp (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anr 'anl 'anl)) ,(on 'anr 'anl)) ,(on 'anl 'anr 'anl 'anr))) ,(on 'anr 'anr))))

		# -- 1 record more on the stack
		(theorem F lrcPushSets ((M U class) (p r s set) (bound q set)) #"(pNat p /\ lrl_holds M p r) /\ lrl_stack M U p s -> lrl_stack M U (pAdd p u40) (pr r s)"
			`(!! opsUseNat q (sylc pAddNat ,(on 'anl 'anl) ,(n 64)) (mpbid (Lsyl lrcStackAtC (iand (Lsyl anr anr) (La1i mEqId))) (Lsyl lrl_stackPush (iand (iand ,(old 'anl) (Lsyl anr anr)) ,(old 'anr))))))
		(define F
			(lifted F 'lrcPushRecord '(M U) '((bound q set)) (list (list 'p 'I (on 'anl 'anl)) '(r O) '(s X)) (λ (p r s) (str "(pNat " p #" /\ lrl_holds M " p " " r #") /\ lrl_stack M U " p " " s " -> lrl_stack M U (pAdd " p " u40) (pr " r " " s ")"))
				'(!! lrcPushSets q)))
		(theorem F lrcPushItem ((M U I E W Z X class) (bound q set) (hE "xSet E") (hW "xSet W") (hZ "xSet Z") (hX "xSet X"))
			#"(pNat I /\ lrl_holds M I (lrl_todo E W mz mz mz Z mz)) /\ lrl_stack M U I X -> lrl_stack M U (pAdd I u40) (lrc_item E W Z X)"
			(let ((z (num-set 0))) `(!! lrcPushRecord q (xSetP hE (xSetP hW (xSetP ,z (xSetP ,z (xSetP ,z (xSetP hZ ,z)))))) hX)))

		# -- What comes after, as the turns take it
		(theorem F lrcAfterOnward ((P L R M A Q U Y T C N D class) (i t g s k b set) (bound o h r v z set))
			(str "lrc_after " world " t g s D k -> lrc_onward P L R M A Q U Y T C i t g s D " (steps-of "k") " b")
			`(!! iald o (!! iald h (!! iald r (!! iald v (!! iald z (exp (Lmpd (iand ,(on 'anr 'anr 'anl) (Lsyl lrcPileOf ,(on 'anr 'anr 'anr)))
				(Lsyl (lrcGoesUse xSetS xSetS xSetS) (Lsyl (lrcAtGet xSetS) (Lmpd ,(on 'anr 'anl) (Lsyl lrcAfterUse anl))))))))))))
))
