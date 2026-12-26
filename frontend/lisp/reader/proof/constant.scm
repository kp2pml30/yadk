# What a call of `constant` for a record without words does, from any state of the arena: the slot S gets the constant X, or the reader refuses
(define-library (frontend lisp reader proof constant)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) le bits-of)
		(only (backend baseline proof ways) needs way-steps)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof adds) spans ordered by-ends)
		(only (frontend lisp reader proof constway) const-way beyond-way room-way most)
		(prefix (only (frontend lisp reader proof constway) F) frontend/lisp/reader/proof/constway:)
		(prefix (only (frontend lisp reader proof adds) F) frontend/lisp/reader/proof/adds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/constant"))
		(import-unit F frontend/lisp/reader/proof/constway:F)
		(import-unit F frontend/lisp/reader/proof/adds:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define size (offset "blc_size_reader"))

		# -- Octets of the arena up to `out`
		(theorem F lrcAreaIn ((A k z O C D class))
			#"((pNat A /\ pNat k) /\ (pNat C /\ pNat D)) /\ ((pNat z /\ pNat O) /\ ((pAdd A k = z /\ ~ paLT z O) /\ ~ paLT O (pAdd C D))) -> ~ paLT (pAdd A k) (pAdd C D)"
			(proof (by lia :cert ((2 1) (1 1) (0 -1)))))
		(theorem F lrc_areaOf ((P L M A Q K C D class))
			#"lrc_ready P L M A Q K /\ ((pNat C /\ pNat D) /\ (~ paLT C A /\ ~ paLT (lrc_out A Q) (pAdd C D))) -> blm_area M C D"
			(let* ((ready (on 'anl 'anl)) (q (on 'anl 'anr)) (area (on 'anr 'anr)) (ends (on 'anl 'anr 'anl)) (g (λ (p) `(Lsyl ,p (Lsyl anl anl)))))
				(named `(Lmpd ,(on 'anl 'anr) (!! opsElim z (exp (Lmpd (Lsyl anr anr) (!! opsElim k (exp
					(Lsyl blk_part (iand ,area (iand ,(g (on 'anr 'anl)) (iand ,(g (on 'anr 'anr 'anl)) (Lsyl lrcAreaIn (iand (iand ,(pth area 'anl 'anl) ,(g (on 'anr 'anl)))
						(iand (iand ,(pth ends 'anr 'anl) (Lsyl lrc_nat_out (Lsyl lrc_readyNats ,(g 'anl)))) (iand (iand (Lsyl anl anr) ,(pth ends 'anr 'anr)) ,(g (on 'anr 'anr 'anr)))))))))))))))))))
		(theorem F lrc_readyWalk ((P L M A Q K N class)) #"lrc_ready P L M A Q K /\ pNat N -> lrw_ready P L M A N"
			(named `(iand (iand ,(on 'anl 'anl 'anl 'anl 'anl) anr) (Lsyl lrc_areaOf (iand anl (iand (iand (Lsyl ,(fst 'lrc_readyNats) anl) ,(n size))
				(iand (Lsyl ordIrrefl (Lsyl ,(fst 'lrc_readyNats) anl)) (Lsyl lrc_up_out (iand (Lsyl lrc_readyNats anl) (La1i (iani ,(bkM-nat size) ,(le size size))))))))))))

		# -- What comes behind: from any memory that has the constant X in the slot S, or from a refusal
		(define wide '(("count" "made") ("const" "consts") ("slots" "blocks") (consts_at out)))
		(define fields-changed #"(blm_span (pAdd A blf_reader_count) (pAdd A blf_reader_made))")
		(define changed-text (λ (u e) (str "(blm_and " fields-changed " (blm_and (blm_span (pAdd A blf_reader_const) (pAdd A blf_reader_consts)) (blm_and (blm_span (pAdd A blf_reader_slots) (pAdd A blf_reader_blocks)) (blm_span " u " " e "))))")))
		(def F lrc_takes ((A Q class)) class (changed-text "(lrc_consts_at A Q)" "(lrc_out A Q)"))
		(define changed "blm_same (lrc_takes A Q) M m")
		(def F lrc_goesOn ((P L R M A Q Y T G S X J C W N class) (b set) (dummy m set)) wff
			(str "A. m ((" changed #" /\ (lrc_has m A Q Y T (lrc_plus G S X) (ms S) J /\ lrc_count m A C J)) -> blp_leads P L R W m (sxd_from1 (cgr_w A (cgr_w S mz))) b N)"))
		(def F lrc_refuses ((P L R M A Q N class) (b set) (dummy m w set)) wff
			(str "A. m A. w ((" changed #" /\ yb_bits u40 w) -> blp_ok P L R lrc_unreadable m (lrc_two A w) b N)"))
		(define (refused w) (str "lrc_refuses P L R M A Q N b /\\ (" changed #" /\ yb_bits u40 " w ") -> blp_ok P L R lrc_unreadable m (lrc_two A " w ") b N"))
		(theorem F lrcRefusesSet ((P L R M A Q N class) (b set) (bound m w set)) (refused "w") (named '(imp (Lsyl (!! eal w) (!! eal m)))))
		(define F (lifted F 'lrc_refusesAt '(P L R M A Q N) '((b set) (bound m set)) '((w W)) refused '(!! lrcRefusesSet m w)))
		(theorem F lrc_goesAt ((P L R M A Q Y T G S X J C W N class) (b set) (bound m set))
			(str "lrc_goesOn P L R M A Q Y T G S X J C W N b /\\ (" changed #" /\ (lrc_has m A Q Y T (lrc_plus G S X) (ms S) J /\ lrc_count m A C J)) -> blp_leads P L R W m (sxd_from1 (cgr_w A (cgr_w S mz))) b N")
			(named '(imp (!! eal m))))

		# -- The record from its words
		(define (word p k x) (str "mem_raw_loadRel m " (if (= k 0) p (str "(pAdd " p " " (number-text k) ")")) " u8 " x))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x #" /\ " r ")") x)) #false xs))
		(define (words p) (conj (zip (λ (k x) (word p k x)) '(0 8 16 24 32 40 48 56) '("I" "mz" "mz" "mz" "B" "S" "H" "V"))))
		(define (put p t) (str "((pNat " p #" /\ pNat " t #") /\ " (words p) ") -> blv_slot m Y G (blv_at " p " " t ") S X (blv_at (pAdd " p " u40) (ms " t "))"))
		(def F lrc_puts ((Y G S X I B H V class) (dummy m p t set)) wff (str "A. m A. p A. t (" (put "p" "t") ")"))
		(theorem F lrcPutsSet ((Y G S X I B H V class) (bound m p t set)) (str "lrc_puts Y G S X I B H V -> (" (put "p" "t") ")") (named '(Lsyl (!! eal t) (Lsyl (!! eal p) (!! eal m)))))
		(define F
			(lifted F 'lrc_putsAt '(Y G S X I B H V) '((bound m set)) `((p U ,(on 'anr 'anl 'anl)) (t J ,(on 'anr 'anl 'anr)))
				(λ (p t) (str "lrc_puts Y G S X I B H V /\\ " (put p t))) '(imp (!! lrcPutsSet m p t))))

		# -- The 3 ways from any state
		(define most-text (number-text most))
		(define given
			(str #"(((lrc_ready P L M A Q K /\ pNat N) /\ (lrc_has M A Q Y T G S J /\ lrc_count M A C J)) /\ (((yb_bits u40 I /\ yb_bits u40 B) /\ (yb_bits u40 H /\ yb_bits u40 V)) /\ "
				#"(lrc_field M A blf_reader_const_frame W /\ lrc_puts (lrc_names Y) G S X I B H V)))"))
		(define behind #"(lrc_goesOn P L R M A Q Y T G S X (ms J) C W N b /\ lrc_refuses P L R M A Q N b)")
		(define call "(sxd_from1 (cgr_w A (cgr_w I (cgr_w mz (cgr_w B (cgr_w H (cgr_w V mz)))))))")
		(define (ok steps) (str "blp_ok P L R bln_constant M " call " b (pAdd " (number-text steps) " N)"))
		(theorem F lrcCountLia ((C J class)) (str #"(pNat C /\ pNat J) /\ ~ paLT blv_most (pAdd C J) -> pNat (pAdd C J) /\ paLT (pAdd C J) " (number-text (+ most 1))) (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcSlotBound ((C J S class)) (str #"((pNat C /\ pNat J) /\ ~ paLT blv_most (pAdd C J)) /\ (pNat S /\ ~ paLT J S) -> pNat S /\ paLT S " (number-text (+ most 1))) (proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F lrcOneMoreAt ((C J class)) #"pNat C /\ pNat J -> pAdd u1 (pAdd C J) = pAdd C (ms J)" (proof (by lia)))
		(theorem F lrcNextSlot ((S class)) "pNat S -> pAdd u1 S = ms S" (proof (by lia)))
		(theorem F lrcStepLia ((S J class)) #"(pNat S /\ pNat J) /\ ~ paLT J S -> ~ paLT (ms J) (ms S)" (proof (by lia :cert ((0 1)))))
		(theorem F lrcCountMore ((C J class)) (str #"(pNat C /\ pNat J) /\ ~ paLT " most-text #" (pAdd u1 (pAdd C J)) -> (pNat C /\ pNat (ms J)) /\ ~ paLT blv_most (pAdd C (ms J))") (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcZeroBehind ((Q K class)) #"pNat Q /\ ~ paLT Q K -> ~ paLT (pAdd Q mz) K" `(mpbid (noteqd ,(congr 'congr_paLT '(Lsyl blm_zero anl) same)) anr))
		(theorem F lrcUpZero ((A Q class)) #"(pNat A /\ pNat Q) /\ ~ paLT Q (pAdd A mz) -> ~ paLT Q A" (proof (by lia :cert ((0 1)))))
		(theorem F lrcMoreSteps ((K T N class)) #"((pNat K /\ pNat T) /\ ~ paLT T K) /\ pNat N -> pNat (pAdd T N) /\ ~ paLT (pAdd T N) (pAdd K N)" (proof (by lia :cert (#false ((0 1))))))

		(define less (by-ends 'less))
		(theorem F lrcCountLess ((A Q U E Z class)) (str ordered " -> blm_less " fields-changed " (lrc_takes A Q)") (less 'Lid '(("count" "made")) wide))
		(define (const-less F name to to-spans)
			(add-theorem F name '((A Q U E Z class)) (str ordered " -> blm_less " (changed-text "(pAdd U mz)" "E") " " to)
				(let ((one (λ (s) (less 'Lid (list s) to-spans))))
					`(Lsyl blm_lessAnd (iand ,(one '("count" "made")) (Lsyl blm_lessAnd (iand ,(one '("const" "consts")) (Lsyl blm_lessAnd (iand ,(one '("slots" "blocks"))
						(mpbid ,(congr 'congr_blm_less (congr 'congr_blm_span `(Lsyl blm_zero ,((by-ends 'nat) 'Lid 'U)) same) same) ,(one '(U E))))))))))))
		(define F (const-less F 'lrcConstLess "(lrc_adds A U E)" spans))
		(define F (const-less F 'lrcConstTakes "(lrc_takes A Q)" wide))
		(theorem F lrcConstBefore ((A Q U E Z class)) (str ordered #" -> ~ paLT U (pAdd A mz) /\ (~ paLT U (pAdd A blf_reader_primitives) /\ ~ paLT U (pAdd A blf_reader_slot_frame))")
			(let ((from (λ (k) ((by-ends 'order) 'Lid k 'U)))) `(iand ,(from 0) (iand ,(from "primitives") ,(from "slot-frame")))))

		# what all 3 ways are given, as the cursor is at U
		(define here (str "((" given #" /\ " behind #") /\ lrc_field M A blf_reader_const U)"))
		(define given-at (on 'anl 'anl)) (define (in-given . steps) (apply pth (cons given-at steps)))
		(define ready (in-given 'anl 'anl 'anl)) (define has (in-given 'anl 'anr 'anl)) (define count (in-given 'anl 'anr 'anr)) (define word-back (in-given 'anr 'anr 'anl)) (define puts (in-given 'anr 'anr 'anr))
		(define goes (on 'anl 'anr 'anl)) (define refuses (on 'anl 'anr 'anr)) (define const-u 'anr)
		(define sized `(Lsyl lrc_readyNats ,ready)) (define filled `(Lsyl lrc_filledAt (iand ,has ,const-u)))
		(define u-from (pth filled 'anl 'anr 'anl)) (define nat-u (fst u-from)) (define u-to (pth filled 'anl 'anr 'anr)) (define slot-in (pth filled 'anr 'anl))
		(define nat-out `(Lsyl lrc_nat_out ,sized)) (define out-order `(iand ,nat-out (Lsyl ordIrrefl ,nat-out)))
		(define room (str "~ paLT " most-text " (pAdd u1 (pAdd C J))")) (define fits "~ paLT (lrc_out A Q) (pAdd U u40)")
		(define classes '(P L R M A Q K Y T G S X J C W U I B H V N class))
		(theorem F lrcAnyOrder ((P L R M A Q K Y T G S X J C W U I B H V N class) (b set)) (str here #" -> (pNat A /\ pNat Q) /\ ((pNat U /\ ~ paLT U (lrc_consts_at A Q)) /\ (((pNat U /\ ~ paLT U U) /\ ~ paLT (lrc_out A Q) U) /\ (pNat (lrc_out A Q) /\ ~ paLT (lrc_out A Q) (lrc_out A Q))))")
			`(iand ,sized (iand ,u-from (iand (iand (iand ,nat-u (Lsyl ordIrrefl ,nat-u)) ,u-to) ,out-order))))
		(theorem F lrcEndLia ((U class)) "pNat U -> pNat (pAdd U u40) /\\ ~ paLT (pAdd U u40) U" (proof (by lia)))
		(theorem F lrcNextOrder ((P L R M A Q K Y T G S X J C W U I B H V N class) (b set))
			(str here #" /\ " fits #" -> (pNat A /\ pNat Q) /\ ((pNat U /\ ~ paLT U (lrc_consts_at A Q)) /\ (((pNat (pAdd U u40) /\ ~ paLT (pAdd U u40) U) /\ ~ paLT (lrc_out A Q) (pAdd U u40)) /\ (pNat (lrc_out A Q) /\ ~ paLT (lrc_out A Q) (lrc_out A Q))))")
			`(iand (Lsyl ,sized anl) (iand (Lsyl ,u-from anl) (iand (iand (Lsyl lrcEndLia (Lsyl ,nat-u anl)) anr) (Lsyl ,out-order anl)))))
		(theorem F lrcConstArea ((P L R M A Q K Y T G S X J C W U I B H V N class) (b set)) (str here #" /\ " fits " -> blm_area M U u40")
			(let ((from `(Lsyl lrcConstBefore lrcNextOrder)))
				`(Lsyl lrc_areaOf (iand (Lsyl ,ready anl) (iand (iand (Lsyl ,nat-u anl) ,(n 64)) (iand (Lsyl lrcUpZero (iand (iand (Lsyl ,(fst sized) anl) (Lsyl ,nat-u anl)) ,(fst from))) anr))))))

		# -- The way where it fits
		(define nat-n (in-given 'anl 'anl 'anr))
		(define (word-of . steps) (apply in-given (cons 'anr (cons 'anl steps))))
		(define end-is `(Lsyl lrc_hasParts ,has)) (define const-end (pth end-is 'anl 'anl 'anl 'anr 'anr 'anr))
		(define before '(Lsyl lrcConstBefore lrcAnyOrder))
		(define (apart p) `(orrd (Lsyl lrcZeroBehind (iand ,nat-u ,p))))
		(define common
			`(((below C) . (Lsyl lrcCountLia ,(snd count))) ((word I) . ,(word-of 'anl 'anl)) ((word B) . ,(word-of 'anl 'anr)) ((word H) . ,(word-of 'anr 'anl)) ((word V) . ,(word-of 'anr 'anr))
				((load A "reader_count") . ,(fst count)) ((below S) . (Lsyl lrcSlotBound (iand ,(snd count) (iand ,(pth slot-in 'anl 'anl) ,(snd slot-in))))) ((word E) . (Lsyl blm_loadBits ,const-end))
				((apart A 0) . ,(apart (pth before 'anr 'anl))) ((apart A "reader_const-frame") . ,(apart (pth before 'anr 'anr)))
				((load A "reader_const") . ,const-u) ((load A "reader_const-end") . ,const-end) ((load A "reader_slots") . ,(pth filled 'anl 'anl 'anr)) ((load A "reader_const-frame") . ,word-back)))
		(define (over p) `(Lsyl ,p anl))
		(define (all-over keyed) (map (λ (k) (cons (car k) (over (cdr k)))) keyed))
		(define (items-of way) (list-ref way 2))
		(define count-fact `(fact (ltu ,most (lin 1 (1 C)))))
		(define walk-ready (over `(Lsyl lrc_readyWalk (iand ,ready ,nat-n))))
		# from the state before and what the way says of m
		(define far-up '(Lsyl anl anl))
		(define next-order `(Lsyl lrcNextOrder (iand ,far-up (Lsyl (Lsyl anr anr) anl))))
		(define (behind-walk i last?) (let loop ((i i) (p (on 'anr 'anr))) (if (= i 0) (if last? p (fst p)) (loop (- i 1) (snd p)))))
		(define eight (foldr (λ (i r) (if r `(iand ,(behind-walk i #false) ,r) (behind-walk i #false))) #false (iota 0 1 8)))
		(define little `(Lsyl blm_sameLess (iand (Lsyl lrcConstLess ,next-order) ,(on 'anr 'anl))))
		(define nat-j `(Lsyl ,(pth slot-in 'anl 'anr) ,far-up)) (define nat-s `(Lsyl ,(pth slot-in 'anl 'anl) ,far-up))
		(define new-has
			`(Lsyl (lrc_added hA hX) (iand
				(iand (iand (iand (Lsyl ,ready ,far-up) (Lsyl ,has ,far-up)) (Lsyl anr ,far-up))
					(iand ,(pth next-order 'anr 'anr 'anl) (iand (Lsyl pSuccNat ,nat-j) (Lsyl lrcStepLia (iand (iand ,nat-s ,nat-j) (Lsyl ,(snd slot-in) ,far-up))))))
				(iand (iand ,little (iand ,(behind-walk 9 #false) (mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl lrcNextSlot ,nat-s)) ,(behind-walk 10 #true))))
					(Lsyl (!! lrc_putsAt m) (iand (Lsyl ,puts ,far-up) (iand (iand (Lsyl ,nat-u ,far-up) ,nat-j) ,eight)))))))
		(define new-count
			(let ((sum `(Lsyl ,(snd count) ,far-up)))
				`(iand (mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl lrcOneMoreAt ,(fst sum))) ,(behind-walk 8 #false)) (Lsyl lrcCountMore (iand ,(fst sum) ,(on 'anl 'anr 'anl))))))
		(define hyps '((hM "xSet M") (hA "xSet A") (hX "xSet X")))
		(define const-steps (apply way-steps const-way))
		(define F
			(add-theorem F 'lrcConstFits (append (list classes '(b set) '(bound m set)) hyps) (str here #" /\ (" room #" /\ " fits ") -> " (ok const-steps))
				(named `(Lsyl (lrw_const_in hM) (iand ,walk-ready (iand
					(!! iald m (exp (Lsyl (!! lrc_goesAt m) (iand (Lsyl ,goes ,far-up) (iand (Lsyl blm_sameLess (iand (Lsyl lrcConstTakes ,next-order) ,(on 'anr 'anl))) (iand ,new-has ,new-count))))))
					,(needs (items-of const-way)
						(append (all-over common) `(((base D) . (Lsyl lrcConstArea (iand anl (Lsyl anr anr)))) (,count-fact . (Lsyl anl anr)) ((fact (ltu E (at D 64))) . (Lsyl anr anr)))))))))))

		# -- The 2 ways that refuse
		(define (refusing code)
			`(!! iald m (exp (Lsyl (!! lrc_refusesAt m ,(num code)) (iand (Lsyl ,refuses ,far-up) (iand (Lsyl blm_sameLess (iand (Lsyl lrcCountLess (Lsyl lrcAnyOrder ,far-up)) anr)) (La1i ,(bits-of 64 code))))))))
		(define beyond (str "paLT " most-text " (pAdd u1 (pAdd C J))"))
		(define beyond-steps (apply way-steps beyond-way)) (define room-steps (apply way-steps room-way))
		(define F
			(add-theorem F 'lrcConstBeyond (append (list classes '(b set) '(bound m set)) hyps) (str here #" /\ " beyond " -> " (ok beyond-steps))
				(named `(Lsyl (lrw_beyond_in hM) (iand ,walk-ready (iand ,(refusing 40) ,(needs (items-of beyond-way) (append (all-over common) `((,count-fact . anr))))))))))
		(theorem F lrcEndBits ((U class)) "pNat U /\\ ~ paLT u800000000000 (pAdd U mz) -> pNat (pAdd U u40) /\\ paLT (pAdd U u40) u10000000000000000" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcCursorArea ((P L R M A Q K Y T G S X J C W U I B H V N class) (b set)) (str here " -> blm_area M U mz")
			`(Lsyl lrc_areaOf (iand ,ready (iand (iand ,nat-u ,(n 0)) (iand (Lsyl lrcUpZero (iand (iand ,(fst sized) ,nat-u) ,(fst before)))
				(mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl blm_zero ,nat-u))) ,u-to))))))
		(define end-bits `(Lsyl lrcEndBits (iand ,nat-u (Lsyl anr (Lsyl anl lrcCursorArea)))))
		(define F
			(add-theorem F 'lrcConstNoRoom (append (list classes '(b set) '(bound m set)) hyps) (str here #" /\ (" room #" /\ ~ " fits ") -> " (ok room-steps))
				(let ((bits (over `(Lsyl blm_bitsOf ,end-bits))))
					(named `(Lsyl (lrw_noRoom_in hM) (iand ,walk-ready (iand ,(refusing 41)
						,(needs (items-of room-way)
							(append (all-over common)
								`(((word T) . ,bits) ((base D 0) . ,(over 'lrcCursorArea)) ((fact (add (at D 0) 64)) . (iand ,same ,bits))
									((fact (add T 0)) . (iand (opsSym (Lsyl blm_zero ,(over (fst end-bits)))) ,bits)) (,count-fact . (Lsyl anl anr)) ((fact (ltu E T)) . (Lsyl dne (Lsyl anr anr)))))))))))))

		# -- All of them
		(define most-steps 128)
		(define F
			(lifted F 'lrcCallSet '() '() `((a A ,(on 'anl)) (i I ,(on 'anr 'anl 'anl)) (b B ,(on 'anr 'anl 'anr)) (h H ,(on 'anr 'anr 'anl)) (v V ,(on 'anr 'anr 'anr)))
				(λ (a i b h v) (str "pNat " a #" /\ ((pNat " i #" /\ pNat " b #") /\ (pNat " h #" /\ pNat " v ")) -> xSet (sxd_from1 (cgr_w " a " (cgr_w " i " (cgr_w mz (cgr_w " b " (cgr_w " h " (cgr_w " v " mz)))))))"))
				(let ((type64 (pS (num 0) (num 64))))
					`(La1i (ax_mp ,(foldr (λ (x r) `(ax_mp ,r (ax_mp (xSetP ,type64 ,x) sxd_consSet))) (num 0) (list V V (num 0) V V V)) sxd_from1Set)))))
		(define (word-nat . steps) `(Lsyl anl (Lsyl anr ,(apply word-of steps))))
		(theorem F lrcConstArgs ((P L R M A Q K Y T G S X J C W U I B H V N class) (b set)) (str here " -> xSet " call)
			`(Lsyl lrcCallSet (iand ,(fst sized) (iand (iand ,(word-nat 'anl 'anl) ,(word-nat 'anl 'anr)) (iand ,(word-nat 'anr 'anl) ,(word-nat 'anr 'anr))))))
		# the way of LEMMA in STEPS, from what it is given, and from HERE for the rest
		(define (upto steps lemma here given)
			`(Lmpd (Lsyl (!! ,lemma m hM hA hX) ,given)
				(Lsyl (blr_upto hM) (Lsyl (iand lrcConstArgs (Lsyl lrcMoreSteps (iand (La1i (iani (iani ,(bkM-nat steps) ,(bkM-nat most-steps)) ,(le steps most-steps))) ,nat-n))) ,here))))
		(define both '(iand anll (iand anlr anr)))
		(define F
			(add-theorem F 'lrcConstCases (append (list classes '(b set)) hyps) (str here " -> " (ok most-steps))
				(named `(Lmpd (La1i em) (eord (exp ,(upto beyond-steps 'lrcConstBeyond 'anl 'Lid)) (exp (Lmpd (La1i em) (eord (exp ,(upto const-steps 'lrcConstFits 'anll both)) (exp ,(upto room-steps 'lrcConstNoRoom 'anll both))))))))))
		# the cursor of the constants is where it is
		(theorem F pub lrc_constant ((P L R M A Q K Y T G S X J C W I B H V N class) (b set) (hM "xSet M") (hA "xSet A") (hX "xSet X")) (str given #" /\ " behind " -> " (ok most-steps))
			(named `(Lmpd ,(on 'anl 'anl 'anr 'anl 'anr 'anr) (!! opsElim u (exp (Lsyl (lrcConstCases hM hA hX) (iand anl (Lsyl ,(on 'anl 'anl 'anl) anr))))))))
))
