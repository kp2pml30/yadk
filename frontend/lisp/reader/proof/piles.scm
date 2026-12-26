# What waits in the memory M1 while quoted data becomes constants, for a datum that began in M: the item on top, what is below it, and what a turn leaves of them
(define-library (frontend lisp reader proof piles)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-mul bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) open num-set sym)
		(only (frontend sx source tac) tset meet at-of)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(prefix (only (frontend lisp reader proof midst) F) frontend/lisp/reader/proof/midst:))
	(export F held-text item-loads record-text)
	(begin
		(define F (unit "frontend/lisp/reader/proof/piles"))
		(import-unit F frontend/lisp/reader/proof/midst:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define old (λ (p) `(Lsyl ,p anl)))
		(define (place p k) (if (= k 0) p (str "(pAdd " p " " (number-text k) ")")))
		(define (load m p k v) (str "mem_raw_loadRel " m " " (place p k) " u8 " v))

		# -- The words of an item: the word K of the record at P is 8 * K octets behind it
		(define (up-name d k) (string->symbol (str "lrcWordUp" (number->string d) "at" (number->string k))))
		(define (up-lemma F d k)
			(add-theorem F (up-name d k) '((I class)) (str "pNat I -> pAdd " (place "I" d) " (pMul u8 " (number-text k) ") = " (place "I" (+ d (* 8 k)))) '(:steps (by lia))))
		(define F (fold (λ (F d) (fold (λ (F k) (up-lemma F d k)) F (iota 0 1 7))) F '(0 64)))
		(define (item-loads m p c x) (str "(" (load m p 0 c) #" /\ " (load m p 8 x) ")"))
		(theorem F lrcItemWords ((M U class) (c n x set)) (str #"pNat U /\ lrl_holds M U (lrl_todo c n mz mz mz x mz) -> " (item-loads "M" "U" "c" "n") #" /\ " (load "M" "U" 40 "x"))
			(open 'anr (list '(w1 n1 g1 k1 f1 x1 y1)
				(let* ((is (at-of (meet '(c n 0 0 0 x . 0) '(w1 n1 g1 k1 f1 x1 . y1) (fst 'anr)))) (ws (snd 'anr)) (a (fst ws)) (b (snd ws))
						(at (λ (k v p) `(mpbird ,(congr 'congr_mem_raw_loadRel same (sym `(Lsyl ,(up-name 0 k) ,(on 'anl 'anl))) same (is v)) ,p))))
					`(iand (iand ,(at 0 'c (fst (fst a))) ,(at 1 'n (snd (fst a)))) ,(at 5 'x (fst (snd b))))))))
		# the record that a way leaves at D octets behind I
		(define (record-text m d c x y)
			(str "(" (load m "I" d c) #" /\ (" (load m "I" (+ d 8) x) #" /\ (" (load m "I" (+ d 16) "mz") #" /\ (" (load m "I" (+ d 24) "mz") #" /\ (" (load m "I" (+ d 32) "mz")
				#" /\ (" (load m "I" (+ d 40) y) #" /\ " (load m "I" (+ d 48) "mz") "))))))"))
		(define (holds-lemma F d)
			(let* ((cat (λ xs (string->symbol (apply str xs)))) (of (number->string d)) (names '(w1 n1 g1 k1 f1 x1 y1))
					(words (λ (vs) (foldr (λ (kv r) (let ((l (load "M" "I" (+ d (* 8 (car kv))) (cdr kv)))) (if r (str l #" /\ " (if (= (car kv) 5) r (str "(" r ")"))) l))) #false (zip cons (iota 0 1 7) vs))))
					(todo (λ (vs) (str "(lrl_todo " (foldr (λ (v r) (if r (str v " " r) v)) #false vs) ")")))
					(text (λ vs (str "R = " (todo vs) #" /\ (pNat I /\ (" (words vs) ")) -> lrl_holds M " (place "I" d) " R")))
					(word (λ (k) `(mpbird ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(up-name d k) ,(on 'anr 'anl)) same same) ,(apply on (append (map (λ (_) 'anr) (iota 0 1 (+ k 2))) (if (= k 6) '() '(anl)))))))
					(F (add-theorem F (cat "lrcHoldsNamed" of) `((M I R class) (bound ,@names set)) (apply text (map symbol->string names))
						(ex names `(iand anl (iand (iand (iand ,(word 0) ,(word 1)) (iand ,(word 2) ,(word 3))) (iand ,(word 4) (iand ,(word 5) ,(word 6))))))))
					(F (lifted F (cat "lrcHoldsAll" of) '(M I R) '() (zip (λ (s c) (list s c)) names '(W N G K E X Y)) text `(!! ,(cat "lrcHoldsNamed" of) ,@names))) (z (num-set 0)))
				(add-theorem F (cat "lrcHolds" of) '((M I C X Z class) (hC "xSet C") (hX "xSet X") (hZ "xSet Z")) (str #"pNat I /\ " (record-text "M" d "C" "X" "Z") " -> lrl_holds M " (place "I" d) " (lrl_todo C X mz mz mz Z mz)")
					`(Lsyl (,(cat "lrcHoldsAll" of) hC hX ,z ,z ,z hZ ,z) (iand ,same Lid)))))
		(define F (holds-lemma (holds-lemma F 0) 64))

		# -- What waits up to J, from B on: whole records, or only the first item of a datum, of which nothing else is known
		(def F lrc_pile ((M B J T class) (dummy x set)) wff
			(str #"lrl_stack M B J T \/ E. x ((J = pAdd B u40 /\ T = lrc_item (Tb1 (Tb1 u2)) x mz mz) /\ " (item-loads "M" "B" "(Tb1 (Tb1 u2))" "x") ")"))
		(def F local lrcTopped ((M B J C N X T class) (dummy i set)) wff
			(str "E. i ((J = pAdd i u40 /\\ lrl_stack M B i T" #") /\ (" (item-loads "M" "i" "C" "N") #" /\ (C = Tb1 (Tb1 u2) \/ " (load "M" "i" 40 "X") ")))"))
		(define (topped b) (str "lrcTopped M " b " j c n x t"))
		(theorem F lrcStackAtC ((M B P Q S T class)) #"P = Q /\ S = T -> (lrl_stack M B P S <-> lrl_stack M B Q T)" (proof (by congr)))
		(theorem F lrcHoldsAtC ((M P R S class)) "R = S -> (lrl_holds M P R <-> lrl_holds M P S)" (proof (by congr)))
		(theorem F lrcStackTop ((M B class) (j c n x t set) (bound i r set)) (str "lrl_stack M B j (lrc_item c n x t) -> " (topped "B"))
			`(!! opsUse r (La1i ,(tset '(c n 0 0 0 x . 0))) ,(open `(Lsyl lrl_stackPop (mpbird (Lsyl lrcStackAtC (iand ,same (sylc xPairEq anr ,same))) anl)) (list '(i)
				(let ((words `(Lsyl lrcItemWords (iand ,(fst (fst (snd 'anr))) (mpbid (Lsyl lrcHoldsAtC ,(on 'anl 'anr)) ,(snd (fst (snd 'anr))))))))
					(ex '(i) `(iand (iand ,(fst 'anr) ,(snd (snd 'anr))) (iand ,(fst words) (orrd ,(snd words))))))))))
		(theorem F lrcPileTop ((M B class) (j c n x t set) (bound i r set)) (str #"pNat B /\ lrc_pile M B j (lrc_item c n x t) -> " (topped "B"))
			(open 'anr (list '() '(Lsyl (!! lrcStackTop i r) anr))
				(list '(x1) `(!! opsUseNat i ,(on 'anl 'anl)
					,(let* ((h (on 'anl 'anr)) (is (at-of (meet '((c n 0 0 0 x . 0) . t) '((11 x1 0 0 0 0 . 0) . 0) (snd (fst h))))) (i-is '(Lsyl anr anr)) (w (snd h))
							(at (λ (k v p) `(mpbird ,(congr 'congr_mem_raw_loadRel same (if k `(Lsyl Taddeq1 ,i-is) i-is) same (is v)) ,p))))
						(ex '(i) `(iand (iand (mEqTrd ,(fst (fst h)) (opsSym (Lsyl Taddeq1 ,i-is))) (mpbird (Lsyl lrcStackAtC (iand ,i-is ,(is 't))) (Lsyl lrl_stackNone ,(on 'anl 'anl 'anl))))
							(iand (iand ,(at #false 'c (fst w)) ,(at #true 'n (snd w))) (orld ,(is 'c))))))))))

		# -- The state in front of a turn. The next item is in front of J, and Z is in `made`
		(def F lrc_running ((M M1 A Q U Y T C J G S Z V class)) wff
			#"(blm_same (lrc_writes A Q U) M M1 /\ (lrc_consts M1 A Q Y T G S V /\ lrc_count M1 A C V)) /\ ((lrc_placed A Q U J /\ lrc_top M1 A J) /\ lrc_made M1 A Z)")
		# the same when the item at I is taken, of which t is behind it
		(define held-text
			#"((lrc_ready P L M1 A Q K /\ lrc_placed A Q U i) /\ (blm_same (lrc_writes A Q U) M M1 /\ (lrc_consts M1 A Q Y T G S V /\ lrc_count M1 A C V))) /\ lrl_stack M1 U i t")
		(define ends "~ paLT (lrc_consts_at A Q) (pAdd i u40)")
		(theorem F lrcUnderEnd ((I J C class)) #"((pNat I /\ pNat C) /\ J = pAdd I u40) /\ ~ paLT C J -> ~ paLT C I" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lrcPileEnd ((I J C class)) #"J = I /\ ~ paLT C J -> ~ paLT C I" '(mpbid (noteqd (Lsyl ordLtCongR anl)) anr))
		(theorem F lrcPlacedSelf ((A Q U J class)) "lrc_placed A Q U J -> lrc_placed A Q U U"
			`(iand anl (iand (iand ,(on 'anl 'anl 'anl) (Lsyl ordIrrefl ,(on 'anl 'anl 'anl))) ,(on 'anl 'anr))))
		(theorem F lrc_popped ((P L M M1 A Q K U Y T C G S Z V class) (j c n x t set) (bound i r set) (hA "xSet A"))
			(str #"(lrc_ready P L M A Q K /\ lrc_running M M1 A Q U Y T C j G S Z V) /\ lrc_pile M1 U j (lrc_item c n x t) -> E. i ((" held-text #") /\ ((" ends #" /\ lrc_top M1 A (pAdd i u40)) /\ ("
				(item-loads "M1" "i" "c" "n") #" /\ (c = Tb1 (Tb1 u2) \/ " (load "M1" "i" 40 "x") "))))")
			(let* ((ready (on 'anl 'anl)) (state (on 'anl 'anr)) (placed (pth state 'anr 'anl 'anl)) (same-u (pth state 'anl 'anl)) (nat-u (pth placed 'anl 'anl 'anl)))
				`(Lmpd (Lsyl (!! lrcPileTop i r) (iand ,nat-u anr)) (!! eximd i (exp
					,(let* ((j-is (on 'anr 'anl 'anl)) (stack (on 'anr 'anl 'anr)) (from `(Lsyl lrl_stackFrom ,stack)) (nat-i (snd (fst from))) (below `(Lsyl anr ,(old (snd placed))))
							(nat-c (old `(Lsyl lrc_nat_consts_at (Lsyl lrc_readyNats ,ready)))))
						`(iand
							(iand (iand (iand ,(old `(Lsyl (lrc_writtenReady hA) (iand (iand ,ready (Lsyl lrcPlacedSelf ,placed)) ,same-u)))
									(iand ,(old (fst placed)) (iand (iand ,nat-i ,(snd from)) (Lsyl lrcUnderEnd (iand (iand (iand ,nat-i ,nat-c) ,j-is) ,below)))))
								,(old (fst state))) ,stack)
							(iand (iand (Lsyl lrcPileEnd (iand ,j-is ,below)) (mpbid ,(congr 'congr_mem_raw_loadRel same same same j-is) ,(old (pth state 'anr 'anl 'anr)))) ,(on 'anr 'anr)))))))))

		# -- What a turn leaves
		(define h-ready (on 'anl 'anl 'anl 'anl)) (define h-placed (on 'anl 'anl 'anl 'anr)) (define h-same (on 'anl 'anl 'anr 'anl)) (define h-consts (on 'anl 'anl 'anr 'anr 'anl)) (define h-count (on 'anl 'anl 'anr 'anr 'anr)) (define h-stack (on 'anl 'anr))
		(define here `(iand ,h-ready ,h-placed))
		(define (held-after p) `(Lsyl blm_sameThen (iand ,h-same (Lsyl lrc_writesSame (iand ,here ,p)))))
		(theorem F lrc_heldMoves ((P L M M1 O A Q K U Y T C G S V class) (i t set) (hA "xSet A") (hS "xSet S") (hV "xSet V"))
			(str "(" held-text #") /\ blm_same (lrc_moves A Q i) M1 O -> (blm_same (lrc_writes A Q U) M O /\ (lrc_consts O A Q Y T G S V /\ lrc_count O A C V)) /\ lrl_stack O U i t")
			(let* ((moved `(iand ,here anr)) (writes `(Lsyl lrc_movesSame ,moved)))
				`(iand (iand ,(held-after writes) (iand (Lsyl (lrc_movesConsts hA hS hV) (iand ,moved ,h-consts)) (Lsyl lrc_movesCount (iand ,moved ,h-count)))) (Lsyl lrc_writtenStack (iand (iand ,here ,writes) ,h-stack)))))
		(theorem F lrc_heldStops ((P L R M M1 A Q K U Y T C G S V N class) (i t b set) (bound o w set)) (str "(" held-text #") /\ lrc_stops P L R M A Q U N b -> lrc_stops P L R M1 A Q i N b")
			`(!! iald o (!! iald w (exp (Lsyl (!! lrcStopsSet o w) (iand ,(on 'anl 'anr) (iand
				(Lsyl blm_sameThen (iand ,(old h-same) (Lsyl lrc_writesSame (iand ,(old here) ,(on 'anr 'anl))))) ,(on 'anr 'anr))))))))
		# all goes well from where the items X wait up to J and D was made
		(define (onward-at o h r v z)
			(str #"((lrc_more G S " h " " r #" /\ pr " z " D e. " h #") /\ (lrc_running M " o " A Q U Y T C J " h " " r " " z " " v #" /\ lrl_stack " o " U J X)) -> blp_ok P L R lrc_next " o " (sxd_from1 (cgr_w A mz)) b N"))
		(def F lrc_onward ((P L R M A Q U Y T C J X G S D N class) (b set) (dummy o h r v z set)) wff (str "A. o A. h A. r A. v A. z (" (onward-at "o" "h" "r" "v" "z") ")"))
		(theorem F lrcOnwardSet ((P L R M A Q U Y T C J X G S D N class) (b set) (bound o h r v z set)) (str "lrc_onward P L R M A Q U Y T C J X G S D N b -> (" (onward-at "o" "h" "r" "v" "z") ")")
			(named '(Lsyl (!! eal z) (Lsyl (!! eal v) (Lsyl (!! eal r) (Lsyl (!! eal h) (!! eal o)))))))
		(theorem F lrc_heldThen ((P L R M M1 A Q K U Y T C G S V D N class) (i t b set) (bound o h r v z set))
			(str "(" held-text #") /\ lrc_onward P L R M A Q U Y T C i t G S D N b -> lrc_then P L R M1 A Q i Y T C G S D N b")
			(let ((changed (on 'anr 'anl 'anl)) (here (old here)))
				`(!! iald o (!! iald h (!! iald r (!! iald v (!! iald z (exp (Lmpd
					(iand ,(on 'anr 'anr 'anl) (iand
						(iand (iand ,(let ((h-same (old h-same))) `(Lsyl blm_sameThen (iand ,h-same (Lsyl lrc_writesSame (iand ,here ,changed))))) ,(on 'anr 'anl 'anr))
							(iand (iand ,(old h-placed) ,(on 'anr 'anr 'anr 'anl)) ,(on 'anr 'anr 'anr 'anr)))
						(Lsyl lrc_writtenStack (iand (iand ,here ,changed) ,(old h-stack)))))
					(Lsyl (!! lrcOnwardSet o h r v z) ,(on 'anl 'anr)))))))))))
))
