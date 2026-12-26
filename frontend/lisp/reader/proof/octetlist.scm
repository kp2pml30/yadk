# The constant of F octets: how long its list is, which words `octets-slot` relies on while it writes the list, and the record that is there in the end
(define-library (frontend lisp reader proof octetlist)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul bkM-add)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) le)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) num-set)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof orders) between)
		(only (frontend lisp reader proof adds) spans)
		(prefix (only (backend baseline proof relate) F) backend/baseline/proof/relate:)
		(prefix (only (frontend lisp reader proof gets) F) frontend/lisp/reader/proof/gets:)
		(prefix (only (frontend lisp reader proof octetcopy) F) frontend/lisp/reader/proof/octetcopy:))
	(export F state-words list-end by-list)
	(begin
		(define F (unit "frontend/lisp/reader/proof/octetlist"))
		(import-unit F backend/baseline/proof/relate:F)
		(import-unit F frontend/lisp/reader/proof/gets:F)
		(import-unit F frontend/lisp/reader/proof/octetcopy:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define size (number-text (expt 2 29)))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x #" /\ " r ")") x)) #false xs))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))

		# -- The list has E words, B octets more than there are
		(def F lrc_pads ((F E B class)) wff (str #"((pNat E /\ paLT E " size #") /\ pNat B) /\ (pAdd F B = pMul u8 E /\ (paLT mz B /\ ~ paLT u8 B))"))
		(define divided (str #"((pNat F /\ paLT F " size #") /\ ((pNat I /\ pNat J) /\ pNat K)) /\ ((paLT J u8 /\ pAdd (pMul I u8) J = F) /\ pAdd J K = u8) -> "))
		(theorem F lrcPadNat ((I class)) "pNat I -> pNat (pAdd u1 I)" (proof (by lia)))
		# as 8 times the bound is below
		(theorem F lrcPadMany ((F I J class)) (str #"((pNat F /\ pNat I) /\ (pNat J /\ paLT F " size #")) /\ (pAdd (pMul I u8) J = F /\ ~ paLT (pAdd u1 I) " size ") -> paLT mz mz") (proof (by lia :cert ((0 1) (1 1) (2 8)))))
		(theorem F lrcPadSize ((F I J K class)) (str divided "pNat (pAdd u1 I) /\\ paLT (pAdd u1 I) " size)
			(let ((nat-i (on 'anl 'anr 'anl 'anl)))
				`(iand (Lsyl lrcPadNat ,nat-i) (Lmpd (La1i em) (eord (exp anr) (exp (sylc absurd (La1i (ordIrrefl ,(bkM-nat 0)))
					(Lsyl lrcPadMany (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) (Lsyl ,nat-i anl)) (iand ,(on 'anl 'anl 'anr 'anl 'anr) ,(on 'anl 'anl 'anl 'anr))) (iand ,(on 'anl 'anr 'anl 'anr) anr))))))))))
		(theorem F lrcPadSum ((F I J K class)) (str divided "pAdd F K = pMul u8 (pAdd u1 I)") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lrcPadSome ((F I J K class)) (str divided "paLT mz K") (proof (by lia :cert ((1 -1) (3 1)))))
		(theorem F lrcPadMost ((F I J K class)) (str divided "~ paLT u8 K") (proof (by lia :cert ((1 1)))))
		(theorem F lrcPadShift ((F I J K class)) (str divided "pAdd (pMul u8 I) J = F") (proof (by lia :cert ((0 1)))))
		(theorem F lrcPadBits ((F I J K class)) (str divided "paLT I u10000000000000000") (proof (by lia :cert ((0 1) (2 1)))))
		(theorem F lrcBelowNot ((A B class)) #"(pNat A /\ pNat B) /\ paLT A B -> ~ paLT B A" (proof (by lia :cert ((0 1)))))
		(theorem F pub lrc_padded ((F class) (bound q r k set)) (str "pNat F /\\ paLT F " size #" -> E. q E. k (cgr_shr u8 F q /\ lrc_pads F (pAdd u1 q) k)")
			(let* ((rem (on 'anl 'anl 'anr)) (quo (on 'anl 'anr)) (gap 'anr) (nat-r `(Lsyl indNatCv (Lsyl anl ,rem))) (nat-q `(Lsyl indNatCv (Lsyl anl ,quo))) (nat-k '(Lsyl indNatCv (Lsyl anl anr)))
					(all `(iand (iand ,(on 'anl 'anl 'anl) (iand (iand ,nat-q ,nat-r) ,nat-k)) (iand (iand (Lsyl anl (Lsyl anr ,rem)) (Lsyl anr ,quo)) (Lsyl anr anr)))) (of (λ (lemma) `(Lsyl ,lemma ,all))))
				(named `(Lmpd ,(mps '(!! word_remTotal r) (n 8) `(La1i ,(bkM-lt 0 8)) 'anl) (!! opsElim r (exp (Lmpd ,(on 'anr 'anr 'anr) (!! eximd q (exp
					(Lmpd (sylc (!! cgc_left k) (iand (Lsyl indNatCv ,(on 'anl 'anr 'anl)) ,(n 8)) (Lsyl lrcBelowNot (iand (iand (Lsyl indNatCv ,(on 'anl 'anr 'anl)) ,(n 8)) ,(on 'anl 'anr 'anr 'anl))))
						(!! eximd k (exp (iand
							(Lsyl (!! cgr_shrI r1 p1) (iand (iand ,nat-q (iand ,nat-r (Lsyl anl (Lsyl anr ,rem)))) (iand ,(of 'lrcPadShift) ,(of 'lrcPadBits))))
							(iand (iand ,(of 'lrcPadSize) ,nat-k) (iand ,(of 'lrcPadSum) (iand ,(of 'lrcPadSome) ,(of 'lrcPadMost)))))))))))))))))

		# -- The octets from V to W behind the cursor U, in what a constant more may change
		(define ends (between F "lrc_listing" '((U consts_at #false) (V U #false) (W V #false) (E W out) (Z out #false))))
		(define F (car ends)) (define ordered (cadr ends)) (define by-list (caddr ends))
		(define wide '(("count" "made") ("const" "consts") ("slots" "blocks") (consts_at out)))
		(define written '(("count" "made") ("const" "consts") ("slots" "blocks") (V W)))
		(define written-text "(blm_and (blm_span (pAdd A blf_reader_count) (pAdd A blf_reader_made)) (blm_and (blm_span (pAdd A blf_reader_const) (pAdd A blf_reader_consts)) (blm_and (blm_span (pAdd A blf_reader_slots) (pAdd A blf_reader_blocks)) (blm_span V W))))")
		(define less (by-list 'less))
		(define (within F name what to s t) (add-theorem F name '((A Q U V W E Z class)) (str ordered " -> blm_less " what " " to) (less 'Lid s t)))
		(define F (within F 'lrc_partAdds "(blm_span V W)" "(lrc_adds A U E)" '((V W)) spans))
		(define F (within F 'lrc_partTakes "(blm_span V W)" "(lrc_takes A Q)" '((V W)) wide))
		(define F (within F 'lrc_wroteAdds written-text "(lrc_adds A U E)" written spans))
		(define F (within F 'lrc_wroteTakes written-text "(lrc_takes A Q)" written wide))
		(define F (within F 'lrc_framesAdds "(blm_span (pAdd A blf_reader_const_frame) (pAdd A blf_reader_slot_frame))" "(lrc_adds A U E)" '(("const-frame" "slot-frame")) spans))

		# -- A source is one of another memory too, and apart from less
		(theorem F lrcOctetMoves ((M N S R H X C Y class) (hX "xSet X")) #"(blm_same S M N /\ blm_less R S) /\ lrc_octetFrom M S H X C Y -> lrc_octetFrom N R H X C Y"
			(let* ((same-mem (on 'anl 'anl 'anl)) (is (on 'anr 'anl)) (in (λ steps (apply on (cons 'anr (cons 'anr steps)))))
					(area `(Lsyl (blk_sameArea hX) (iand ,same-mem ,(in 'anl 'anl)))) (far (λ (p) `(Lsyl lrcFarFlip (Lsyl blm_farLess (iand (Lsyl lrcFarFlip ,p) ,(on 'anl 'anl 'anr)))))))
				`(Lmpd anr (eord
					(exp (orld (iand ,is (iand (iand ,area (Lsyl (lrc_loadStays hX) (iand (iand ,same-mem ,(in 'anr 'anl)) (iand ,(in 'anl 'anl) ,(in 'anl 'anr))))) (iand ,(far (in 'anr 'anl)) ,(in 'anr 'anr))))))
					(exp (orrd (iand ,is (iand (iand ,area (iand
						(Lsyl (lrcNodeLoad8 hX) (iand (iand ,same-mem ,(in 'anr)) (iand ,(in 'anl 'anl) ,(in 'anl 'anr 'anl)))) (Lsyl (lrcNodeLoad16 hX) (iand (iand ,same-mem ,(in 'anr)) (iand ,(in 'anl 'anl) ,(in 'anl 'anr 'anr))))))
						,(far (in 'anr))))))))))
		(theorem F pub lrc_sourceMoves ((M N S R E H W Z class)) #"(blm_same S M N /\ blm_less R S) /\ lrc_source M S E H W Z -> lrc_source N R E H W Z"
			(named `(!! iald i (!! iald x (exp (Lmpd (Lsyl (!! lrcSourceAt i x c y) (iand ,(on 'anl 'anr) anr))
				(!! eximd c (!! eximd y (exp (iand (Lsyl anl anr) (iand (Lsyl (lrcOctetMoves xSetS) (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anr 'anl))) ,(on 'anr 'anr 'anr))))))))))))

		# -- The words: those in the struct at A and in the frames, and the 8 of the record at U
		(define list-end "(pAdd (pAdd U u40) (pMul u8 E))")
		(define state-words
			`((A 208 ,list-end) (A 272 "(pAdd u1 S)") (A 288 "(pAdd u1 (pAdd C E))") (A 3760 "(blm_word L bln_octets_slot_33)") (A 3768 "F") (A 3776 "X") (A 3784 "H") (A 3792 "E") (A 5552 "V")
				(U 0 ,(number-text 88)) (U 8 "mz") (U 16 "E") (U 24 "mz") (U 32 "mz") (U 40 "S") (U 48 "mz") (U 56 "F")))
		(define count (length state-words))
		(define (address w) (let ((b (symbol->string (car w)))) (if (= (cadr w) 0) b (str "(pAdd " b " " (number-text (cadr w)) ")"))))
		(define (load-text w m) (str "mem_raw_loadRel " m " " (address w) " u8 " (caddr w)))
		(def F local lrc_listed ((L A U E F S C X H V M class)) wff (conj (map (λ (w) (load-text w "M")) state-words)))
		(define struct (offset "blc_size_reader"))
		(theorem F lrcStructWord ((A U K E T class)) #"((pNat A /\ pNat U) /\ ((pNat K /\ pNat T) /\ (pAdd K u8 = E /\ ~ paLT T E))) /\ ~ paLT U (pAdd A T) -> ~ paLT (pAdd U u40) (pAdd (pAdd A K) u8)" (proof (by lia :cert ((0 1) (2 1) (1 1)))))
		(theorem F lrcRecordWord ((U K E class)) #"(pNat U /\ pNat K) /\ (pAdd K u8 = E /\ ~ paLT u40 E) -> ~ paLT (pAdd U u40) (pAdd (pAdd U K) u8)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrcRecordFirst ((U class)) "pNat U -> ~ paLT (pAdd U u40) (pAdd U u8)" (proof (by lia)))
		(theorem F lrc_listedStays ((L A U E F S C X H V M N Y class) (bound x set) (hU "xSet U"))
			#"(((pNat A /\ pNat U) /\ ~ paLT U (pAdd A blc_size_reader)) /\ blm_same (blm_span (pAdd U u40) Y) M N) /\ lrc_listed L A U E F S C X H V M -> lrc_listed L A U E F S C X H V N"
			(let ((nat-a (on 'anl 'anl 'anl 'anl)) (nat-u (on 'anl 'anl 'anl 'anr)))
				(foldr (λ (p r) (if r `(iand ,p ,r) p)) #false
					(map (λ (i)
						(let* ((w (list-ref state-words i)) (k (cadr w)) (first? (and (eq? (car w) 'U) (= k 0)))
								(clear
									(cond (first? `(Lsyl lrcRecordFirst ,nat-u))
										((eq? (car w) 'U) `(Lsyl lrcRecordWord (iand (iand ,nat-u ,(n k)) (La1i (iani ,(bkM-add k 8) ,(le (+ k 8) 64))))))
										(else `(Lsyl lrcStructWord (iand (iand ,(on 'anl 'anl 'anl) (La1i (iani (iani ,(bkM-nat k) ,(bkM-nat struct)) (iani ,(bkM-add k 8) ,(le (+ k 8) struct))))) ,(on 'anl 'anl 'anr)))))))
							`(Lmpd ,(part i count 'anr) (Lsyl (!! blr_wordStays x ,(if first? 'hU 'blm_addSet)) (iand ,(on 'anl 'anr)
								(iand ,(if first? nat-u `(Lsyl blr_fieldNat (iand ,(if (eq? (car w) 'U) nat-u nat-a) ,(n k)))) (Lsyl blk_clear (orrd ,clear))))))))
						(iota 0 1 count)))))

		# -- The record is that of the constant
		(define (put-text z f e r)
			(str #"(((pNat u /\ pNat t) /\ ((D = lp_bytes " z #" /\ bytes_seq " z " " f #") /\ lrc_pads " f " " e " " r #")) /\ (lrc_listed L A u " e " " f " s C X H V M /\\ B = blv_at (pAdd (pAdd u u40) (pMul u8 " e ")) (pAdd t (ms " e #")))) /\ "
				"(bytes_slice M (pAdd u u40) " f " = " z #" /\ bytes_slice M (pAdd (pAdd u u40) " f ") " r " = seq_rep mz " r ") -> blv_slot M Y G (blv_at u t) s D B"))
		(theorem F lrcOctetsPutSet ((L A C X H V M Y G D B class) (s u t set) (bound z f e r set)) (put-text "z" "f" "e" "r")
			(let ((w (λ (i) (let ((p (part (+ i 9) count (on 'anl 'anr 'anl)))) (if (= i 0) `(Lsyl lrcPutFirst (iand ,(on 'anl 'anl 'anl 'anl) ,p)) `(Lsyl (lrcPutWord ,(bkM-mul 8 i)) ,p))))) (zero (num-set 0)))
				(named `(Lsyl (!! lrcOctetsPut z f e r) (iand
					(iand ,(on 'anl 'anl 'anr 'anl) ,(on 'anl 'anl 'anr 'anr 'anr))
					(iand (iand ,same (Lsyl lrcRecordPut (iand
							(Lsyl (!! lrcWordsPut k1 n1 a1 b1 c1 d1 v1 ,(num-set 88) ,zero ,zero ,zero xSetS ,zero xSetS)
								(iand (iand (iand ,(w 0) ,(w 1)) (iand ,(w 2) ,(w 3))) (iand (iand ,(w 4) ,(w 5)) (iand ,(w 6) ,(w 7)))))
							,(on 'anl 'anr 'anr))))
						anr))))))
		(define F (lifted F 'lrc_octetsPut '(L A C X H V M Y G D B) '((s u t set)) '((z Z) (f F) (e E) (r R)) put-text '(!! lrcOctetsPutSet z f e r)))
))
