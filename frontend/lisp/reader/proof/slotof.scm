# What a call of `slot-of` does for the symbol I with the datum D: it goes on with the slot of D, an old one or that of a new constant, or it refuses
(define-library (frontend lisp reader proof slotof)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) le bits-of)
		(only (backend baseline proof ways) needs way-steps way-go)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof arena) by-parts)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof gets) frames)
		(only (frontend lisp reader proof constway) most)
		(only (frontend lisp reader proof slotways) known-way true-way false-way other-way back-way)
		(prefix (only (frontend lisp reader proof slotways) F) frontend/lisp/reader/proof/slotways:)
		(prefix (only (frontend lisp reader proof shapes) F) frontend/lisp/reader/proof/shapes:)
		(prefix (only (frontend lisp reader proof marked) F) frontend/lisp/reader/proof/marked:)
		(prefix (only (frontend lisp reader proof data) F) frontend/lisp/reader/proof/data:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/slotof"))
		(import-unit F frontend/lisp/reader/proof/slotways:F)
		(import-unit F frontend/lisp/reader/proof/shapes:F)
		(import-unit F frontend/lisp/reader/proof/marked:F)
		(import-unit F frontend/lisp/reader/proof/data:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define F (apply way-go (cons F back-way)))

		# -- What comes behind a procedure that gives a slot
		(define changed "blm_same (lrc_gets A Q) M m")
		(def F lrc_gives ((P L R M A Q Y T G S C D W N class) (b set) (dummy m g s j z set)) wff
			(str "A. m A. g A. s A. j A. z (((" changed #" /\ (lrc_has m A Q Y T g s j /\ lrc_count m A C j)) /\ (lrc_more G S g s /\ pr z D e. g)) -> blp_leads P L R W m (sxd_from1 (cgr_w A (cgr_w z mz))) b N)"))
		(def F lrc_fails ((P L R M A Q N class) (b set) (dummy m w set)) wff
			(str "A. m A. w ((" changed #" /\ yb_bits u40 w) -> blp_ok P L R lrc_unreadable m (lrc_two A w) b N)"))
		(define (given-at m g s j z)
			(str "lrc_gives P L R M A Q Y T G S C D W N b /\\ ((blm_same (lrc_gets A Q) M " m #" /\ (lrc_has " m " A Q Y T " g " " s " " j #" /\ lrc_count " m " A C " j #")) /\ (lrc_more G S " g " " s #" /\ pr " z " D e. " g ")) -> blp_leads P L R W " m
				" (sxd_from1 (cgr_w A (cgr_w " z " mz))) b N"))
		(theorem F lrcGivesSet ((P L R M A Q Y T G S C D W N class) (b set) (bound m g s j z set)) (given-at "m" "g" "s" "j" "z")
			(named '(imp (Lsyl (!! eal z) (Lsyl (!! eal j) (Lsyl (!! eal s) (Lsyl (!! eal g) (!! eal m))))))))
		(define F (lifted F 'lrc_givesAt '(P L R M A Q Y T G S C D W N) '((b set)) '((m H) (g K) (s U) (j J) (z Z)) given-at '(!! lrcGivesSet m g s j z)))
		(define (failed w) (str "lrc_fails P L R M A Q N b /\\ (" changed #" /\ yb_bits u40 " w ") -> blp_ok P L R lrc_unreadable m (lrc_two A " w ") b N"))
		(theorem F lrc_failsAt ((P L R M A Q N class) (b set) (bound m w set)) (failed "w") (named '(imp (Lsyl (!! eal w) (!! eal m)))))

		# -- Sizes
		(theorem F lrc_hasSizes ((M A Q Y T G S J class)) #"lrc_has M A Q Y T G S J -> (pNat S /\ pNat J) /\ ~ paLT J S" (named `(Lmpd ,(on 'anr 'anr) (!! opsElim u (exp ,(on 'anr 'anr 'anl))))))
		(theorem F lrcKnownSlot ((K S class)) "pNat S /\\ K = ms S -> pAdd S u1 = K" (proof (by lia :cert ((0 -1)))))
		(theorem F lrcKnownNot ((K S class)) #"pNat S /\ K = ms S -> ~ K = mz" (proof (by lia :cert (gt ((0 -1))))))
		(theorem F lrcKnownLess ((K S E class)) #"(pNat S /\ K = ms S) /\ (pNat K /\ paLT K E) -> pNat S /\ paLT S E" (proof (by lia :cert (#false ((0 -1) (1 1))))))
		(theorem F lrcMoreSlots ((S class)) "pNat S -> pNat (ms S) /\\ ~ paLT (ms S) S" (proof (by lia)))
		(define F (lifted F 'lrcLessMore '(L) '() '((n N) (x X)) (λ (n x) (str "lrc_less L (lrc_plus L " n " " x ")")) 'lrc_lessMore))
		(theorem F lrcSlotOfPut ((X K D class) (bound s set)) #"(X = ms s /\ pNat s) /\ pr s D e. K -> lrc_slotOf X K D" (named '(!! iex s)))
		(theorem F lrcOwnSlot ((L D class) (s set) (bound t set) (hD "xSet D")) "pNat s -> lrc_slotOf (pAdd u1 s) (lrc_plus L s D) D"
			`(!! opsUse t (La1i xSetS) (Lsyl (!! lrcSlotOfPut t) (iand (iand (mEqTrd (Lsyl lrcNextSlot anl) ,(congr 'congr_ms '(opsSym anr))) (mpbird (Lsyl bNatCong anr) anl))
				(mpbird (Lsyl lnInC (iand (sylc xPairEq anr ,same) ,same)) (La1i (lrc_plusIn xSetS hD)))))))

		# -- What is given
		(define base #"((lrc_ready P L M A Q K /\ pNat N) /\ (lrc_has M A Q Y T g s j /\ lrc_count M A C j))")
		(define given (str "((" base #" /\ (lrn_symbol Y i d /\ lrc_field M A blf_reader_slot_frame W)) /\ (lrc_gives P L R M A Q Y T g s C d W N b /\ lrc_fails P L R M A Q N b))"))
		(define classes '(P L R M A Q K Y T C W N O class))
		(define ready (on 'anl 'anl 'anl 'anl)) (define nat-n (on 'anl 'anl 'anl 'anr)) (define has (on 'anl 'anl 'anr 'anl)) (define count (on 'anl 'anl 'anr 'anr))
		(define a-symbol (on 'anl 'anr 'anl)) (define back (on 'anl 'anr 'anr)) (define gives (on 'anr 'anl)) (define fails (on 'anr 'anr))
		(define sizes `(Lsyl lrc_hasSizes ,has)) (define nat-s (pth sizes 'anl 'anl))
		(define nats `(Lsyl lrc_readyNats ,ready))
		(define mark "(blm_span (pAdd (lrc_symbol A Q i) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pAdd (lrc_symbol A Q i) u20))")
		(define frames-text "(blm_span (pAdd A blf_reader_const_frame) (pAdd A blf_reader_slot_frame))")
		(theorem F lrcGivenSymbol ((P L R M A Q K Y T C W N class) (g s j i d b set) (bound x set)) (str given " -> lrc_isSymbol A Q i") `(Lsyl anl (Lsyl (!! lrc_symbolThere x xSetS xSetS) (iand ,has ,a-symbol))))
		(define there `(iand ,ready (!! lrcGivenSymbol x)))
		(theorem F lrcMarkGets ((A Q class) (bound i set)) (str #"(pNat A /\ pNat Q) /\ lrc_isSymbol A Q i -> blm_less " mark " (lrc_gets A Q)")
			`(mpbid ,(congr 'congr_blm_less (congr 'congr_blm_span same `(Lsyl lrcMarkEnd (sylc pAddNat (Lsyl lrc_nat_symbols anl) (sylc pMulNat ,(n 32) ,(on 'anr 'anl))))) same)
				(Lsyl blm_lessSpan ,(foldr (λ (_ p) `(Lsyl blm_underRight ,p)) '(Lsyl anr (!! lrc_slotUnder i)) (iota 0 1 5)))))
		(define F (lifted F 'lrc_markGets '(A Q) '() '((i I)) (λ (i) (str #"(pNat A /\ pNat Q) /\ lrc_isSymbol A Q " i " -> blm_less (blm_span (pAdd (lrc_symbol A Q " i ") (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pAdd (lrc_symbol A Q " i ") u20)) (lrc_gets A Q)")) '(!! lrcMarkGets i)))

		# -- Behind `constant`: the slot is put into the symbol's struct
		(define state (λ (o) (str "((blm_same (lrc_gets A Q) M " o #" /\ lrc_ready P L " o #" A Q K) /\ (lrc_has " o #" A Q Y T (lrc_plus g s d) (ms s) (ms j) /\ lrc_count " o " A C (ms j)))")))
		(define old (λ (p) `(Lsyl ,p anl)))
		(theorem F lrcSlotDone ((P L R M A Q K Y T C W N O H class) (g s j i d b set) (bound x t set) (hA "xSet A") (hH "xSet H"))
			(str given #" /\ (" (state "O") #" /\ (blm_same " mark #" O H /\ mem_raw_loadRel H (pAdd (lrc_symbol A Q i) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u8 (pAdd u1 s))) -> blp_leads P L R W H (sxd_from1 (cgr_w A (cgr_w s mz))) b N")
			(let ((in (old '(!! lrcGivenSymbol x))) (o-ready (on 'anr 'anl 'anl 'anr)) (same-mark (on 'anr 'anr 'anl)))
				`(Lsyl (lrc_givesAt hH (lnAddSet xSetS (xSetP xSetS xSetS)) obl_msSet obl_msSet xSetS) (iand ,(old gives) (iand
					(iand (Lsyl blm_sameThen (iand ,(on 'anr 'anl 'anl 'anl) (Lsyl blm_sameLess (iand (Lsyl (lrc_markGets xSetS) (iand ,(old nats) ,in)) ,same-mark))))
						(iand (Lsyl (lrc_marked hA obl_msSet obl_msSet xSetS xSetS blm_addSet) (iand (iand ,o-ready ,(on 'anr 'anl 'anr 'anl))
								(iand ,in (iand ,(on 'anr 'anr) (iand ,(old a-symbol) (Lsyl (!! lrcOwnSlot t xSetS) ,(old nat-s)))))))
							(Lsyl (lrc_markedCount xSetS) (iand (iand ,o-ready ,in) (iand ,same-mark ,(on 'anr 'anl 'anr 'anr))))))
					(iand (iand (La1i (lrcLessMore xSetS xSetS)) (iand (iand ,(old nat-s) (Lsyl anl (Lsyl lrcMoreSlots ,(old nat-s)))) (Lsyl anr (Lsyl lrcMoreSlots ,(old nat-s))))) (La1i (lrc_plusIn xSetS xSetS))))))))

		(define back-steps (apply way-steps back-way))
		(define symbol-at "(lrc_symbol A Q i)")
		(define saved (λ (o) (str "(mem_raw_loadRel " o " (pAdd A " (number-text 3768) ") u8 " symbol-at #" /\ lrc_field " o " A blf_reader_slot_frame W)")))
		(define after (str "(pAdd " (number-text back-steps) " N)"))
		(define (items-of way) (list-ref way 2))
		(define back-word "(blm_word L bln_slot_of_20)")
		(define all-binders (λ (bound) (list classes '(g s j i d b set) (append '(bound) (append bound '(set))) '(hM "xSet M") '(hA "xSet A") '(hO "xSet O"))))
		(define F
			(add-theorem F 'lrcSlotBacked (all-binders '(x t m)) (str given #" /\ (" (state "O") #" /\ " (saved "O") ") -> blp_leads P L R " back-word " O (sxd_from1 (cgr_w A (cgr_w s mz))) b " after)
				(let* ((in (old '(!! lrcGivenSymbol x))) (o-ready (on 'anr 'anl 'anl 'anr)) (at-o `(iand ,o-ready ,in)) (area `(Lsyl anr (Lsyl lrc_symbolArea ,at-o)))
						(apart (λ (e) `(orrd (Lsyl lrcZeroBehind (iand ,(pth area 'anl 'anl 'anl) (Lsyl lrc_symbolFrom (iand ,at-o (La1i (iani ,(bkM-nat (offset e)) ,(le (offset e) (offset "blc_size_reader"))))))))))))
					(named `(Lmpd
						(Lsyl (lrw_slotBack_in hO) (iand (Lsyl lrc_readyWalk (iand ,o-ready ,(old nat-n))) (iand
							(!! iald m (exp (Lsyl (!! lrcSlotDone x t hA xSetS) (iand ,(on 'anl 'anl) (iand ,(on 'anl 'anr 'anl) anr)))))
							,(needs (items-of back-way)
								`(((below S) . (Lsyl lrcSlotBound (iand (Lsyl anr ,(old count)) (iand ,(old nat-s) (Lsyl anr ,(old sizes)))))) ((base Z) . ,area)
									((apart A 0) . ,(apart "blf_reader_primitives")) ((apart A "reader_const-frame") . ,(apart "blf_reader_bind-frame"))
									((load A 3768) . ,(on 'anr 'anr 'anl)) ((load A "reader_slot-frame") . ,(on 'anr 'anr 'anr)))))))
						(Lsyl lrw_slotBack_go ,(pth o-ready 'anl 'anl 'anl 'anl)))))))

		# -- The call of `constant` for a small word V
		(define const-frame-is (λ (o) (str "(lrc_field " o " A blf_reader_const_frame " back-word #" /\ mem_raw_loadRel " o " (pAdd A " (number-text 3768) ") u8 " symbol-at ")")))
		(define call (λ (v) (str "(sxd_from1 (cgr_w A (cgr_w " (number-text 86) " (cgr_w mz (cgr_w mz (cgr_w mz (cgr_w " v " mz)))))))")))
		(define const-then (str "(pAdd " (number-text 128) " " after ")"))
		(theorem F lrcStepsMore ((T U class)) #"pNat T /\ pNat U -> pNat (pAdd T U) /\ ~ paLT (pAdd T U) U" (proof (by lia)))
		(define callee-saved '(("slot-frame" "bind-frame")))
		(define F
			(add-theorem F 'lrcSlotCall (cons (cons 'V classes) (cdr (all-binders '(x t m q w y))))
				(str given #" /\ ((lz_small (lrc_names Y) d V /\ yb_bits u40 V) /\ (blm_same " frames-text #" M O /\ " (const-frame-is "O") ")) -> blp_ok P L R bln_constant O " (call "V") " b " const-then)
				(let* ((same-frames (on 'anr 'anr 'anl)) (at-o `(iand ,(old ready) ,same-frames)) (o-ready `(Lsyl (lrc_framesReady hA) ,at-o)) (nat-back `(sylc pAddNat ,(n back-steps) ,(old nat-n)))
						# behind `constant`, or in front of the refusal, in the memory q
						(in-q (λ (p) `(Lsyl ,p ,(on 'anl)))) (takes-same (on 'anr 'anl)) (q-nats (in-q (old nats)))
						(from-o (λ (m-is) `(Lsyl blm_sameThen (iand (Lsyl blm_sameLess (iand (Lsyl lrc_framesGets ,q-nats) ,(in-q same-frames))) (Lsyl blm_sameLess (iand (Lsyl lrc_takesGets ,q-nats) ,m-is))))))
						(stays (λ (nats old-word by c far)
							`(Lmpd ,old-word (Lsyl (!! blr_wordStays y blm_addSet) (iand ,by (iand (Lsyl blr_fieldNat (iand (Lsyl anl ,nats) ,(n c))) ,((by-parts 'far-word) nats c far (if (= c 3768) frames callee-saved))))))))
						(takes '(("count" "made") ("const" "consts") ("slots" "blocks") (consts_at out))) (far-of (λ (from to) ((by-parts 'far) q-nats from to))))
					(named `(Lsyl (lrc_constant hO hA xSetS) (iand
						(iand (iand (iand ,o-ready ,nat-back) (iand (Lsyl (lrc_framesHas hA xSetS xSetS) (iand ,at-o ,(old has))) (Lsyl lrc_framesCount (iand ,at-o ,(old count)))))
							(iand (iand (iand (La1i ,(bits-of 64 86)) (La1i ,(bits-of 64 0))) (iand (La1i ,(bits-of 64 0)) ,(on 'anr 'anl 'anr))) (iand ,(on 'anr 'anr 'anr 'anl) (Lsyl lrc_putsSmall ,(on 'anr 'anl 'anl)))))
						(iand
							(!! iald q (exp (Lsyl (!! lrcSlotBacked x t m hM hA xSetS) (iand ,(in-q 'anl) (iand
								(iand (iand ,(from-o takes-same) (Lsyl (lrc_getsReady hA) (iand ,(in-q (old ready)) ,(from-o takes-same)))) (Lsyl anr anr))
								(iand ,(stays q-nats (in-q (on 'anr 'anr 'anr 'anr)) takes-same 3768 (far-of takes frames))
									,(stays q-nats (stays q-nats (in-q (old back)) (in-q same-frames) (offset "blf_reader_slot-frame") (far-of frames callee-saved)) takes-same (offset "blf_reader_slot-frame") (far-of takes callee-saved))))))))
							(!! iald q (!! iald w (exp (Lmpd (Lsyl (!! lrc_failsAt q w) (iand ,(in-q (old fails)) (iand ,(from-o takes-same) (Lsyl anr anr))))
								(Lsyl (blr_upto xSetS) (iand (Lsyl blr_args2 (iand (Lsyl anl ,q-nats) (Lsyl anl (Lsyl anr (Lsyl anr anr))))) (Lsyl lrcStepsMore (iand ,(n back-steps) ,(in-q (old nat-n)))))))))))))))))

		# -- The ways from a memory M
		(define parts `(Lsyl lrc_hasParts ,has))
		(define symbol-needs
			`(((below I) . (Lsyl lrc_symbolLow ,there)) ((base B) . (Lsyl anl (Lsyl lrc_symbolArea ,there))) ((base Z) . (Lsyl anr (Lsyl lrc_symbolArea ,there)))
				((load A "reader_symbols") . ,(pth parts 'anl 'anl 'anl 'anl)) ((fact (add (at B 0) (lin 0 (32 I)))) . (Lsyl lrc_symbolSum ,there))))
		(define old-needs (map (λ (k) (cons (car k) (old (cdr k)))) symbol-needs))
		(define slot-field (λ (x) (str "lrc_field M " symbol-at " blf_symbol_slot " x)))
		(define goal (λ (steps) (str "blp_ok P L R bln_slot_of M (sxd_from1 (cgr_w A (cgr_w i mz))) b " steps)))
		(define binders (λ (bound) (list '(P L R M A Q K Y T C W N class) '(g s j i d b set) (append '(bound) (append bound '(set))) '(hM "xSet M") '(hA "xSet A"))))
		(define nat-then `(sylc pAddNat ,(n 128) (sylc pAddNat ,(n back-steps) ,(old nat-n))))
		(define then-steps (λ (way) (str "(pAdd " (number-text (apply way-steps way)) " " const-then ")")))
		(define small (λ (word) (str "lz_small (lrc_names Y) d " word)))
		(define is (λ (k) (str "i = " (number-text k)))) (define isnt (λ (k) (str "~ i = " (number-text k))))
		(define (new-case F name way-in way case word facts bits)
			(add-theorem F name (binders '(x t m q w y o)) (str given #" /\ (" (slot-field "mz") #" /\ (" case #" /\ " (small word) ")) -> " (goal (then-steps way)))
				(named `(Lsyl (,way-in hM) (iand (Lsyl lrc_readyWalk (iand ,(old ready) ,nat-then)) (iand
					(!! iald o (exp (Lsyl (!! lrcSlotCall x t m q w y hM hA xSetS) (iand ,(on 'anl 'anl) (iand (iand (Lsyl ,(on 'anr 'anr 'anr) anl) (Lsyl ,bits anl)) anr)))))
					,(needs (items-of way) (append old-needs (append `(((load Z 24 0) . ,(on 'anr 'anl))) facts)))))))))
		(define case-is (on 'anr 'anr 'anl))
		(define true-word (number-text 21)) (define false-word (number-text 13)) (define other-word "(pAdd u1 (pMul u8 i))")
		(define F (new-case F 'lrcSlotTrue 'lrw_slotTrue_in true-way (is 19) true-word `(((fact (eq I 19)) . ,case-is)) `(La1i ,(bits-of 64 21))))
		(theorem F lrcNotTrue ((I class)) "I = (Tb1 (Tb0 (Tb1 u2))) -> ~ I = (Tb1 (Tb1 u4))" (proof (by lia :cert (gt ((0 -1))))))
		(define F (new-case F 'lrcSlotFalse 'lrw_slotFalse_in false-way (is 21) false-word `(((fact (eq I 19)) . (Lsyl lrcNotTrue ,case-is)) ((fact (eq I 21)) . ,case-is)) `(La1i ,(bits-of 64 13))))
		(theorem F lrcOtherBits ((i set)) #"pNat i /\ paLT (pAdd (pMul u8 i) u1) u80000000 -> pNat (pAdd u1 (pMul u8 i)) /\ paLT (pAdd u1 (pMul u8 i)) u10000000000000000" (proof (by lia :cert (#false ((0 1))))))
		(define F (new-case F 'lrcSlotOther 'lrw_slotOther_in other-way (str "(" (isnt 19) #" /\ " (isnt 21) ")") other-word `(((fact (eq I 19)) . (Lsyl anl ,case-is)) ((fact (eq I 21)) . (Lsyl anr ,case-is)))
			`(Lsyl blm_bitsOf (Lsyl lrcOtherBits (iand ,(old '(Lsyl anl (!! lrcGivenSymbol x))) ,(old `(Lsyl lrc_symbolSmall ,there)))))))

		(theorem F lrcNoEl ((X class) (Q wff) (bound u set)) "X e. mz -> Q" '(Lsyl (!! eex u (sylc absurd (La1i mNoBits) anr)) (bi1i (!! df_clel u))))
		(theorem F lrcSameNone ((M N S class) (bound x y u set)) "blm_same mz M N -> blm_same S M N" (named '(Lsyl blm_sameLess (iand (!! iald x (!! iald y (La1i (!! lrcNoEl u)))) Lid))))
		(define known-steps (str "(pAdd " (number-text (apply way-steps known-way)) " N)"))
		(define F
			(add-theorem F 'lrcSlotOld (binders '(x m k u v z)) (str given #" /\ (" (slot-field "x") #" /\ lrc_slotOf x g d) -> " (goal known-steps))
				# K is 1 more than the slot k
				(let* ((up1 (λ (p) `(Lsyl ,p anl))) (g0 (λ (p) (up1 (old p)))) (field (up1 (on 'anr 'anl))) (k-is (on 'anr 'anl 'anl)) (nat-k (on 'anr 'anl 'anr)) (bits `(Lsyl blm_loadBits ,field)) (nat-ms `(iand ,nat-k ,k-is))
						(slot-bits `(iand (Lsyl anl ,bits) (Lsyl lrcKnownLess (iand ,nat-ms (Lsyl anr ,bits)))))
						(q-base (λ (p) (up1 (g0 p)))) (frames-same '(Lsyl (!! lrcSameNone u v z) anr)) (at-q `(iand ,(q-base ready) ,frames-same)))
					(named `(Lmpd ,(on 'anr 'anr) (!! opsElim k (exp (Lsyl (lrw_slotKnown_in hM) (iand (Lsyl lrc_readyWalk (iand ,(g0 ready) ,(g0 nat-n))) (iand
						(!! iald m (exp (Lsyl (lrc_givesAt xSetS xSetS xSetS xSetS xSetS) (iand ,(q-base gives) (iand
							(iand ,frames-same (iand (Lsyl (lrc_framesHas hA xSetS xSetS) (iand ,at-q ,(q-base has))) (Lsyl lrc_framesCount (iand ,at-q ,(q-base count)))))
							(iand (Lsyl lrc_moreSame,(q-base nat-s)) ,(up1 (on 'anr 'anr))))))))
						,(needs (items-of known-way)
							(append (map (λ (e) (cons (car e) (g0 (cdr e)))) symbol-needs)
								`(((word K) . ,bits) ((word S) . ,slot-bits) ((load Z 24) . ,field) ((fact (eq K 0)) . (Lsyl lrcKnownNot ,nat-ms))
									((fact (sub K 1)) . (iand (Lsyl lrcKnownSlot ,nat-ms) (iand ,bits ,slot-bits)))
									((load A "reader_slot-frame") . ,(g0 back)))))))))))))))

		# -- All of them
		(define all-steps 256)
		(define all-then (str "(pAdd " (number-text all-steps) " N)"))
		(define (more-lemma F name from) (add-theorem F name '((N class)) (str "pNat N -> pNat " all-then #" /\ ~ paLT " all-then " " from) '(:steps (by lia))))
		(define F (more-lemma F 'lrcTrueMore (then-steps true-way)))
		(define F (more-lemma F 'lrcFalseMore (then-steps false-way)))
		(define F (more-lemma F 'lrcOtherMore (then-steps other-way)))
		(define F (more-lemma F 'lrcOldMore known-steps))
		(define owns (pth parts 'anl 'anr 'anl 'anr 'anr))
		(theorem F lrcAddFlip ((i set)) "pNat i -> pAdd (pMul u8 i) u1 = pAdd u1 (pMul u8 i)" (proof (by lia)))
		(theorem F lrcSmallC ((Y D V W class)) "V = W -> (lz_small Y D V <-> lz_small Y D W)" (proof (by congr)))
		(define slot-of-text (str given " -> " (goal all-then)))
		(define F
			(add-theorem F 'lrcSlotAll (binders '(x t m q w y o k u v z)) slot-of-text
				(let* ((up1 (λ (p) `(Lsyl ,p anl))) (g2 (λ (p) (up1 (up1 p)))) (nat-i `(Lsyl anl (!! lrcGivenSymbol x)))
						# from the way of LEMMA for the case PROOF, D facts behind what is given
						(upto (λ (d lemma more proof) (let ((g (λ (p) `(Lsyl ,p ,(up d)))))
							`(Lmpd (Lsyl ,lemma (iand ,(up d) ,proof)) (Lsyl (blr_upto hM) (iand (Lsyl blr_args2 (iand (Lsyl anl ,(g nats)) ,(g nat-i))) (Lsyl ,more ,(g nat-n))))))))
						(call (λ (lemma) `(!! ,lemma x t m q w y o hM hA)))
						# the slot of the symbol is 0
						(none (λ (d) `(Lsyl (mpbid ,(congr 'congr_mem_raw_loadRel same same same 'anr) (Lsyl ,(on 'anr 'anl) anl)) ,(up (- d 2)))))
						(cases `(Lsyl lrc_smallSymbol (iand (iand ,(g2 owns) (iand ,(g2 nat-i) ,(g2 `(Lsyl lrc_symbolSmall ,there)))) ,(g2 a-symbol)))))
					(named `(Lmpd (Lsyl anr (Lsyl (!! lrc_symbolThere p1 xSetS xSetS) (iand ,has ,a-symbol))) (!! opsElim p1 (exp (Lmpd (Lsyl anr anr) (eord
						(exp (Lmpd ,cases (eord
							(exp ,(upto 3 (call 'lrcSlotTrue) 'lrcTrueMore `(iand ,(none 3) anr)))
							(exp (Lmpd anr (eord
								(exp ,(upto 4 (call 'lrcSlotFalse) 'lrcFalseMore `(iand ,(none 4) anr)))
								(exp ,(upto 4 (call 'lrcSlotOther) 'lrcOtherMore `(iand ,(none 4) (iand (Lsyl anl anr) (mpbid (Lsyl lrcSmallC (Lsyl lrcAddFlip (Lsyl ,nat-i ,(up 4)))) (Lsyl anr anr))))))))))))
						(exp ,(upto 2 '(!! lrcSlotOld p1 m k u v z hM hA) 'lrcOldMore `(iand ,(on 'anl 'anr 'anl) anr))))))))))))
		(theorem F pub lrc_slotOfRuns ((P L R M A Q K Y T C W N class) (g s j i d b set) (hM "xSet M") (hA "xSet A")) slot-of-text (named '(!! lrcSlotAll x t m q w y o k u v z hM hA)))
))
