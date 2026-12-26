# A turn of quoted data from a memory M: what holds in the middle of it, what comes behind it, and what the item at I and its node give the ways
(define-library (frontend lisp reader proof midst)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset field)
		(only (backend baseline proof walk) le)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof frees) far-of slot symbol)
		(only (frontend lisp reader proof quoted) by-ends ordered gets moves)
		(prefix (only (frontend lisp reader proof copydown) F) frontend/lisp/reader/proof/copydown:)
		(prefix (only (frontend lisp reader proof quoted) F) frontend/lisp/reader/proof/quoted:))
	(export F midst-text step item-needs node-needs row-steps)
	(begin
		(define F (unit "frontend/lisp/reader/proof/midst"))
		(import-unit F frontend/lisp/reader/proof/quoted:F)
		(import-unit F frontend/lisp/reader/proof/copydown:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define size (offset "blc_size_reader"))
		(define todo '(("todo" "todos")))
		(define todo-text "(blm_span (pAdd A blf_reader_todo) (pAdd A blf_reader_todos))")
		(define args "(sxd_from1 (cgr_w A mz))")

		# -- What holds in the memory O in the middle of a turn that began in M with the constants G below S, and now has H below R
		(def F lrc_midst ((P L M O A Q K I Y T C G S H R V class)) wff
			#"((blm_same (lrc_writes A Q I) M O /\ lrc_ready P L O A Q K) /\ (lrc_consts O A Q Y T H R V /\ lrc_count O A C V)) /\ (lrc_more G S H R /\ lrc_top O A I)")
		(define (midst-text o h r v) (str "lrc_midst P L M " o " A Q K I Y T C g s " h " " r " " v))
		(def F lrc_then ((P L R M A Q I Y T C G S D N class) (b set) (dummy o h r v z set)) wff
			(str #"A. o A. h A. r A. v A. z (((blm_same (lrc_writes A Q I) M o /\ (lrc_consts o A Q Y T h r v /\ lrc_count o A C v)) /\ ((lrc_more G S h r /\ pr z D e. h) /\ (lrc_top o A I /\ lrc_made o A z))) -> blp_ok P L R lrc_next o " args " b N)"))
		(def F lrc_stops ((P L R M A Q I N class) (b set) (dummy o w set)) wff
			#"A. o A. w ((blm_same (lrc_writes A Q I) M o /\ yb_bits u40 w) -> blp_ok P L R lrc_unreadable o (lrc_two A w) b N)")
		(define (then-at h r v z)
			(str #"lrc_then P L R M A Q I Y T C G S D N b /\ ((blm_same (lrc_writes A Q I) M o /\ (lrc_consts o A Q Y T " h " " r " " v #" /\ lrc_count o A C " v #")) /\ ((lrc_more G S " h " " r #" /\ pr " z " D e. " h #") /\ (lrc_top o A I /\ lrc_made o A " z "))) -> blp_ok P L R lrc_next o " args " b N"))
		(theorem F lrcThenSet ((P L R M A Q I Y T C G S D N class) (b set) (bound o h r v z set)) (then-at "h" "r" "v" "z")
			(named '(imp (Lsyl (!! eal z) (Lsyl (!! eal v) (Lsyl (!! eal r) (Lsyl (!! eal h) (!! eal o))))))))
		(define F (lifted F 'lrc_thenAt '(P L R M A Q I Y T C G S D N) '((b set) (bound o set)) '((h H) (r J) (v V) (z Z)) then-at '(!! lrcThenSet o h r v z)))
		(theorem F lrcStopsSet ((P L R M A Q I N class) (b set) (bound o w set))
			#"lrc_stops P L R M A Q I N b /\ (blm_same (lrc_writes A Q I) M o /\ yb_bits u40 w) -> blp_ok P L R lrc_unreadable o (lrc_two A w) b N"
			(named '(imp (Lsyl (!! eal w) (!! eal o)))))
		(define F (lifted F 'lrc_stopsAt '(P L R M A Q I N) '((b set) (bound o set)) '((w W))
			(λ (w) (str #"lrc_stops P L R M A Q I N b /\ (blm_same (lrc_writes A Q I) M o /\ yb_bits u40 " w ") -> blp_ok P L R lrc_unreadable o (lrc_two A " w ") b N")) '(!! lrcStopsSet o w)))

		(define classes '(P L M A Q K U I Y T C class))
		(define placed-text "lrc_placed A Q U I")
		(theorem F lrcMovesTodo ((A Q U I Z class)) (str ordered " -> blm_far (lrc_gets A Q) " todo-text) (far-of by-ends gets (list slot symbol) todo))
		(define (order ready placed) `(Lsyl lrcPlacedOrder (iand ,ready ,placed)))
		# the word at `todo` in N, as in M, from SAME of what is FAR from it
		(define (top-stays x order same far word)
			`(Lmpd ,word (Lsyl (!! blr_wordStays ,x blm_addSet) (iand ,same (iand (Lsyl blr_fieldNat (iand ,(pth order 'anl 'anl) ,(n (offset "blf_reader_todo")))) ,((by-ends 'far-word) order (offset "blf_reader_todo") far todo))))))
		(theorem F lrc_midstFirst ((P L M O A Q K U I Y T C class) (g s j set) (hA "xSet A"))
			(str #"((lrc_ready P L M A Q K /\ " placed-text #") /\ (lrc_consts M A Q Y T g s j /\ lrc_count M A C j)) /\ (blm_same (lrc_moves A Q I) M O /\ lrc_top O A I) -> " (midst-text "O" "g" "s" "j"))
			(let ((moved `(iand ,(on 'anl 'anl) ,(on 'anr 'anl))))
				`(iand (iand (iand (Lsyl lrc_movesSame ,moved) (Lsyl (lrc_movesReady hA) ,moved)) (iand (Lsyl (lrc_movesConsts hA xSetS xSetS) (iand ,moved ,(on 'anl 'anr 'anl))) (Lsyl lrc_movesCount (iand ,moved ,(on 'anl 'anr 'anr)))))
					(iand (Lsyl lrc_moreSame (Lsyl anl (Lsyl anl (Lsyl lrc_hasSizes ,(on 'anl 'anr 'anl 'anl))))) ,(on 'anr 'anr)))))
		(define m-ready (on 'anl 'anr 'anl 'anl 'anr)) (define m-same (on 'anl 'anr 'anl 'anl 'anl)) (define m-consts (on 'anl 'anr 'anl 'anr 'anl)) (define m-more (on 'anl 'anr 'anr 'anl))
		(define during (str "(" placed-text #" /\ " (midst-text "M1" "H" "J" "V") ")"))
		(theorem F lrc_midstMoves ((P L M M1 O A Q K U I Y T C H J V class) (g s set) (hA "xSet A") (hJ "xSet J") (hV "xSet V"))
			(str during #" /\ (blm_same (lrc_moves A Q I) M1 O /\ lrc_top O A I) -> " (midst-text "O" "H" "J" "V"))
			(let ((moved `(iand (iand ,m-ready ,(on 'anl 'anl)) ,(on 'anr 'anl))))
				`(iand (iand (iand (Lsyl blm_sameThen (iand ,m-same (Lsyl lrc_movesSame ,moved))) (Lsyl (lrc_movesReady hA) ,moved))
						(iand (Lsyl (lrc_movesConsts hA hJ hV) (iand ,moved ,m-consts)) (Lsyl lrc_movesCount (iand ,moved ,(on 'anl 'anr 'anl 'anr 'anr)))))
					(iand ,m-more ,(on 'anr 'anr)))))
		(theorem F lrc_midstGets ((P L M M1 O A Q K U I Y T C H J V F S W class) (g s set) (bound x set) (hA "xSet A"))
			(str during #" /\ ((blm_same (lrc_gets A Q) M1 O /\ (lrc_has O A Q Y T F S W /\ lrc_count O A C W)) /\ lrc_more H J F S) -> " (midst-text "O" "F" "S" "W"))
			(let* ((base `(iand ,m-ready ,(on 'anl 'anl))) (same (on 'anr 'anl 'anl)) (order `(Lsyl lrcPlacedOrder ,base)))
				`(iand (iand (iand (Lsyl blm_sameThen (iand ,m-same (Lsyl lrc_getsSame (iand ,base ,same)))) (Lsyl (lrc_getsReady hA) (iand ,m-ready ,same)))
						(iand (iand ,(on 'anr 'anl 'anr 'anl) (Lsyl lrc_lessTrans (iand (Lsyl anr ,m-consts) ,(on 'anr 'anr 'anl)))) ,(on 'anr 'anl 'anr 'anr)))
					(iand (Lsyl lrc_moreTrans (iand ,m-more ,(on 'anr 'anr))) ,(top-stays 'x order same `(Lsyl lrcMovesTodo ,order) (on 'anl 'anr 'anr 'anr))))))
		# `lrc_midst` behind a change SAME of SPANS besides `todo`, from PLACED and MIDST in front of it; X is a name that isn't used, and SETS prove
		# that the number of constants and words are sets
		(define (step x sets placed midst spans same)
			(let ((order (order (pth midst 'anl 'anl 'anr) placed)))
				`(Lsyl (lrc_midstMoves hA ,@sets) (iand (iand ,placed ,midst) (iand (Lsyl blm_sameLess (iand ,((by-ends 'less) order spans moves) ,same))
					,(top-stays x order same ((by-ends 'far) order spans todo) (pth midst 'anr 'anr)))))))
		# the slot that a call gave is in `made`: that is all
		(theorem F lrc_midstMade ((P L R M M1 A Q K U I Y T C D N H J V class) (g s z b set) (bound o x set) (hA "xSet A") (hH "xSet H") (hJ "xSet J") (hV "xSet V"))
			(str "((" during #" /\ pr z D e. H) /\ lrc_then P L R M A Q I Y T C g s D N b) /\ (blm_same (blm_span (pAdd A blf_reader_made) (pAdd A blf_reader_primitives)) M1 o /\ lrc_made o A z) -> blp_ok P L R lrc_next o " args " b N")
			(let ((next (step 'x '(hJ hV) (on 'anl 'anl 'anl 'anl) (on 'anl 'anl 'anl 'anr) '(("made" "primitives")) (on 'anr 'anl))))
				`(Lmpd ,next (exp (Lsyl (!! lrc_thenAt o hH hJ hV xSetS) (iand ,(on 'anl 'anl 'anr) (iand (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anr 'anl 'anr)) (iand (iand ,(on 'anr 'anr 'anl) ,(on 'anl 'anl 'anl 'anr)) (iand ,(on 'anr 'anr 'anr) ,(on 'anl 'anr 'anr))))))))))

		# -- The item at I
		(define ends-text #"~ paLT (lrc_consts_at A Q) (pAdd I u40)")
		(theorem F lrc_readyRows ((P L M A Q K class)) "lrc_ready P L M A Q K -> lrc_rows M L A" (named (on 'anl 'anr)))
		(define (row-at F k)
			(let ((i (- k 11)))
				(add-theorem F (string->symbol (str "lrc_rowOf" (number->string k))) '((P L M A Q K class))
					(str "lrc_ready P L M A Q K -> mem_raw_loadRel M (pAdd A " (number-text (+ (field "reader_rows") (* 8 k))) ") u8 (blm_word L bln_" (list-ref '("row_datum" "row_element" "row_pair") i) ")")
					`(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(string->symbol (str "lrcRowPlace" (number->string k))) (Lsyl anl lrc_readyNats)) same same)
						,(apply pth (append (list 'lrc_readyRows) (append (map (λ (_) 'anr) (iota 0 1 k)) '(anl))))))))
		(define F
			(fold (λ (F k) (add-theorem F (string->symbol (str "lrcRowPlace" (number->string k))) '((A class))
				(str "pNat A -> pAdd (pAdd A " (number-text (field "reader_rows")) ") (pMul u8 " (number-text k) ") = pAdd A " (number-text (+ (field "reader_rows") (* 8 k)))) '(:steps (by lia)))) F '(11 12 13)))
		(define F (fold row-at F '(11 12 13)))
		(define prim (offset "blf_reader_primitives"))
		(define prim-in `(La1i (iani ,(bkM-nat prim) ,(le prim size))))
		# for `needs`, of the row K, from proofs of `lrc_ready`, `lrc_placed`, the end of the item, `lrc_has`, the word at `todo` and the words of the item
		(define (item-needs k ready placed fits has top what node)
			(let* ((here `(iand ,ready ,placed)) (order `(Lsyl lrcPlacedOrder ,here)) (nat-i (pth order 'anr 'anr 'anl 'anl 'anl)) (area `(Lsyl lrc_itemArea (iand ,here (iand ,(n 64) ,fits)))) (todos `(Lsyl lrc_hasParts ,has)))
				(let ((todos (pth todos 'anl 'anl 'anl 'anr 'anl 'anl)))
					`(((base I) . ,area) ((apart A 0 "reader_primitives" I) . (orrd (Lsyl lrcZeroBehind (iand ,nat-i (Lsyl lrc_itemBehind (iand ,here ,prim-in))))))
						((word T) . (Lsyl blm_loadBits ,todos)) ((load A "reader_todos") . ,todos) ((load A "reader_todo") . ,top)
						((fact (sub (at I 64) 64)) . (iand (La1i mEqId) (iand (Lsyl blm_loadBits ,top) (Lsyl blm_baseBits ,area)))) ((fact (ltu (at I 0) T)) . (Lsyl lrcPlacedLow ,order))
						((load A ,(+ (field "reader_rows") (* 8 k))) . (Lsyl ,(string->symbol (str "lrc_rowOf" (number->string k))) ,ready)) ((load I 0) . ,what) ((load I 8) . ,node)))))

		# -- The node X below E
		(define node-text #"((pNat X /\ paLT X E) /\ (pNat E /\ ~ paLT (pAdd (pMul u2 Q) u2) E))")
		(define node-at "(lrn_at (lrc_nodes A Q) X)")
		(theorem F lrcSlotTo0 ((M B I X class)) #"pNat (lrn_at B I) /\ lrn_slot M B I mz X -> mem_raw_loadRel M (lrn_at B I) u8 X"
			`(mpbid ,(congr 'congr_mem_raw_loadRel same `(mEqTrd (La1i (Taddeq2 ,(bkM-mul 8 0))) (opsSym (Lsyl blm_zero anl))) same same) anr))
		(define (slot-to F f)
			(add-theorem F (string->symbol (str "lrcSlotTo" (number->string f))) '((M B I X class)) (str "lrn_slot M B I " (number-text f) " X -> mem_raw_loadRel M (pAdd (lrn_at B I) " (number-text (* 8 f)) ") u8 X")
				`(mpbid ,(congr 'congr_mem_raw_loadRel same `(La1i (Taddeq2 ,(bkM-mul 8 f))) same same) Lid)))
		(define F (slot-to (slot-to (slot-to F 1) 2) 3))
		(theorem F lrcTextWord ((P L M A Q K H class)) #"lrc_ready P L M A Q K /\ lrc_field M A blf_reader_text H -> mem_raw_loadRel M A u8 H"
			`(mpbid ,(congr 'congr_mem_raw_loadRel same '(opsSym (Lsyl blm_zero (Lsyl anl (Lsyl lrc_readyNats anl)))) same same) anr))
		(define at-place (str "(pAdd " node-at " " (number-text 24) ")"))
		(define turned #"(paRem (pAdd h c) (pow2 u40) d /\ yb_bits u40 d)")
		(theorem F lrcTurned ((X class) (bound d set)) "pNat X -> E. d (paRem X (pow2 u40) d /\\ yb_bits u40 d)"
			`(Lmpd (Lmpd Lid (La1i (ax_mp ,(bkM-lt 0 (expt 2 64)) (ax_mp ,(bkM-nat (expt 2 64)) (!! word_remTotal d))))) (!! eximd d (exp (iand
				(mpbird (Lsyl congr_paRem (iand ,same (iand (La1i abp_pow64) ,same))) ,(on 'anr 'anr)) (Lsyl obl_ltBits (iand (Lsyl indNatCv ,(on 'anr 'anl)) ,(on 'anr 'anr 'anl))))))))
		(theorem F lrcLastPart ((B class)) #"pNat B -> ~ paLT (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 u1))))) B /\ ~ paLT (pAdd B u20) (pAdd (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u8)" (proof (by lia)))
		(theorem F lrcLastWord ((M B class)) "blm_area M B u20 -> mem_raw_readable M (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u8" `(Lsyl anr (Lsyl blk_part (iand Lid (iand (iand (sylc pAddNat ,(on 'anl 'anl 'anl) ,(n 24)) ,(n 8)) (Lsyl lrcLastPart ,(on 'anl 'anl 'anl)))))))
		(theorem F lrc_textField ((M A Q T class) (bound h set)) "lrc_text M A Q T -> E. h lrc_field M A blf_reader_text h"
			(named `(Lmpd Lid (!! eximd h (exp (Lsyl (!! eex y ,(on 'anl 'anl 'anl)) anr))))))
		(theorem F lrc_nodePlace ((P L M A Q K X E T class) (bound h c d w set))
			(str #"(lrc_ready P L M A Q K /\ " node-text #") /\ lrc_text M A Q T -> E. h E. c E. d ((lrc_field M A blf_reader_text h /\ mem_raw_loadRel M " at-place #" u8 c) /\ " turned ")")
			(let* ((bits-nat (λ (p) `(Lsyl anl (Lsyl anr (Lsyl blm_loadBits ,p))))))
				(named `(Lmpd (Lsyl (!! lrc_textField h) anr) (!! eximd h (exp (Lmpd (Lsyl lrwLoadHas (Lsyl lrcLastWord (Lsyl lrc_nodeArea ,(on 'anl 'anl)))) (!! eximd c (exp
					(Lmpd (Lsyl (!! lrcTurned d) (sylc pAddNat ,(bits-nat (on 'anl 'anr)) ,(bits-nat 'anr))) (!! eximd d (exp
						(iand (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr)) anr)))))))))))))
		# for `needs`, from proofs of `lrc_ready`, the node, its slots 0 and 1, the text's field, the place and the octet there
		(define (node-needs ready there kind value text place turned)
			(let* ((here `(iand ,ready ,there)) (nat-x `(Lsyl anl (Lsyl lrcNodeIn ,here))))
				(append (if kind `(((load X 0) . (Lsyl lrcSlotTo0 (iand ,nat-x ,kind))) ((load X 8) . (Lsyl lrcSlotTo1 ,value))) '())
					`(((base X) . (Lsyl lrc_nodeArea ,here)) ((fact (eq (at X 0) 0)) . (Lsyl lrc_nodeNot0 ,here)) ((word H) . (Lsyl blm_loadBits ,text)) ((word C) . (Lsyl blm_loadBits ,place)) ((word B) . ,(snd turned))
						((load A "reader_text") . (Lsyl lrcTextWord (iand ,ready ,text))) ((load X 24) . ,place) ((fact (add H C)) . ,turned)
						((apart A 0 "reader_primitives" X) . (orrd (Lsyl lrcZeroBehind (iand ,nat-x (Lsyl lrc_nodeBehind (iand ,here ,prim-in))))))))))

		# -- Each turn takes less than `lrc_turn Q`: from STEPS for N steps behind it
		(define (row-steps F name k)
			(add-theorem F name '((Q N class)) (str #"pNat Q /\ pNat N -> pNat (pAdd (pMul u1000 (ms Q)) N) /\ ~ paLT (pAdd (pMul u1000 (ms Q)) N) " k) '(:steps (by lia))))
))
