# A valid input of rank 0 in the memory is items to come, which are the blocks of its program, and an ELF has code for them
(define-library (backend baseline proof format)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx text terms) el-ex)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend baseline proof made) with)
		(prefix (only (backend baseline proof gathered) F) backend/baseline/proof/gathered:)
		(prefix (only (backend baseline proof placed) F) backend/baseline/proof/placed:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/format"))
		(import-unit F backend/baseline/proof/gathered:F)
		(import-unit F backend/baseline/proof/placed:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define per "(Tb1 (Tb1 (Tb1 u10)))")
		(define (upto a m) (str "(pAdd " a " (pMul " per " " m "))"))
		(define V 'xSetS)

		# --Numbers: M is the most instructions, m those of the program, and t the 0 before the first block
		(theorem F ble_mostNat () "pNat blv_most" (bkM-nat 2000000))
		(theorem F ble_limitNat ((A M class)) (str #"pNat A /\ pNat M -> pNat " (upto "A" "M")) (proof (by lia)))
		(define counts #"((pNat a /\ pNat M) /\ (pNat m /\ t = mz)) /\ ~ paLT M m")
		(theorem F ble_firstLia ((a M m t class)) (str counts " -> ~ paLT " (upto (upto "a" "M") "t") " " (upto "a" "m")) (proof (by lia :cert ((1 135)))))
		(theorem F ble_lastLia ((a M m t j class)) (str "(" counts #") /\ (pNat j /\ ~ paLT " (upto "a" "m") " " (upto "j" "t") ") -> ~ paLT " (upto "a" "M") " j") (proof (by lia :cert ((2 1) (1 135)))))
		(theorem F ble_mostC ((A B class)) "A = B -> (~ paLT blv_most A <-> ~ paLT blv_most B)" (proof (by congr)))
		(theorem F ble_wordNat ((O P J X class)) "blv_word O P J X -> pNat X" '(Lsyl anrl blm_loadBits))
		(theorem F ble_underNat ((N class) (x set)) #"pNat N /\ paLT x N -> pNat x" '(Lsyl lzUnderNat (iand anl (Lsyl lzUnderNext anr))))

		# --All blocks of the records: 1 the set of their numbers, 2 the place of the first one and 3 the 0 instructions before it, 4 the end and 5 the
		# instructions up to there, 6 that no item is behind them, 7 the items, 8 the blocks, 9 the end of the code, 10 labels
		(define (goes l r x y j) (str "bly_code " l " Z Rr En (blt_is u1 s g h " r " A " x " " y " " j ") A " j))
		(define (shows first limit n r x j l) (str "((" (first r) #" /\ (pNat " j #" /\ ~ paLT " limit " " j #")) /\ ((bly_labels " l #" /\ ble_reaches " l " " n #") /\ " (goes l r x "mz" j) "))"))
		(define (shown first limit n) (str "E. r E. x E. j E. l " (shows first limit n "r" "x" "j" "l")))
		(def F ble_reaches ((L N class) (dummy b x set)) wff #"A. b ((pNat b /\ paLT b N) -> E. x blt_address L b x)")
		(theorem F ble_reachesOf ((L N class) (d set) (bound k set)) #"ble_addressed d L /\ A. k (pr k mz e. d <-> paLT k N) -> ble_reaches L N"
			(named `(imp (!! alimd k (exp (exp (Lmpd (mpbird ,(pth 'anl 'anr) ,(pth 'anr 'anr)) (Lsyl (!! eal k) ,(pth 'anl 'anl)))))))))
		(define (first-at r) (str "pr u40 " r " e. Fs"))
		(define base (str #"((pNat Z /\ pNat A) /\ paLT (pAdd Z " (upto "A" "blv_most") ") u100000000)"))
		(theorem F ble_shownAtC ((Z Rr En A Y X class) (l s g h r x j set)) (str "Y = X -> (" (goes "l" "r" "x" "Y" "j") " <-> " (goes "l" "r" "x" "X" "j") ")") (proof (by congr)))
		(theorem F ble_carried ((G wff) (bound x set) (P Q (wff x)) (h #"(G /\ T.) /\ P -> Q")) #"G /\ E. x P -> E. x Q" '(imp (!! eximd x (exp (Lsyl h (iand (iand anl (La1i tru)) anr))))))
		# As `with`, for a goal `E. x Q` whose x is the one that E proves to exist
		(define (carry x e body) (if (equal? e 'anr) `(!! ble_carried ,x ,body) `(Lmpd ,e (!! eximd ,x (exp ,body)))))
		(theorem F ble_numbersOf ((N class) (d set) (bound k set)) #"pNat N /\ A. k (pr k mz e. d <-> paLT k N) -> A. k (pr k mz e. d -> pNat k)"
			(named '(imp (!! alimd k (exp (exp (Lsyl ble_underNat (iand (Lsyl anl anl) (mpbid (Lsyl anr anl) anr)))))))))
		(theorem F ble_blocksAt ((O P N Z Rr En Fs A class) (c t s g h set) (bound r x j l set))
			(str #"((ble_gathers O P Fs /\ ble_enters En) /\ " base #") /\ (((pNat N /\ ~ paLT blv_most t) /\ pr c mz e. Fs) /\ blv_blocks O P mz N (blv_at u40 mz) (blv_at c t)) -> "
				(shown first-at (upto "A" "blv_most") "N"))
			(let* ((base-of (λ (d) (from d 'anl 'anr))) (nat-a (λ (d) (pth (base-of d) 'anl 'anr))) (most '(La1i ble_mostNat))
					(nat-m (λ (d) (from (- d 5) 'anr 'anl 'anr 'anr)))
					(ends (λ (d) `(xInjD ,V ,V ,V ,V ,(from (- d 5) 'anr 'anl 'anl))))
					(counts (λ (d) `(iand (iand (iand ,(nat-a d) ,most) (iand ,(nat-m d) ,(from (- d 3) 'anr))) (mpbid (Lsyl ble_mostC (Lsyl anr ,(ends d))) ,(from d 'anr 'anl 'anl 'anr))))))
				(named (with 'd `(Lsyl anr ,(from 0 'anr 'anr))
					`(!! opsUse p (La1i ,(num 64)) (!! opsUse t1 (La1i ,(num 0))
						,(with 'q `(Lsyl (!! ble_placedAt p t1) (iand
								(Lsyl (!! ble_allPlaced b (xSetP ,(num 64) ,(num 0)) ,V (xSetP ,V ,V)) (iand
									(iand (iand ,(from 3 'anl 'anl) (iand (iand ,(pth (base-of 3) 'anl 'anl) (Lsyl ble_limitNat (iand ,(nat-a 3) ,most))) ,(pth (base-of 3) 'anr)))
										(Lsyl (!! ble_numbersOf b) (iand ,(from 3 'anr 'anl 'anl 'anl) ,(from 2 'anr 'anl))))
									,(from 2 'anr 'anr)))
								(iand (sylc xPairEq ,(sym (from 1 'anr)) ,(sym (from 0 'anr))) (iand (mpbird (Lsyl blq_natC ,(from 1 'anr)) (La1i ,(bkM-nat 64))) (mpbird (Lsyl blq_natC ,(from 0 'anr)) (La1i pZeroNat))))))
							(with 'm 'anr `(!! opsUse y (La1i ,(num 0))
								,(carry 'r `(Lsyl (!! ble_rowFrom y1 a1 b1 r x) (iand ,(from 1 'anr 'anr) (mpbird (Lsyl ble_pairedC ,(from 0 'anr)) (mpbid (Lsyl ble_elClass (Lsyl anl ,(ends 6))) ,(from 6 'anr 'anl 'anr)))))
									(carry 'x 'anr
										(carry 'j `(Lsyl (!! ble_rowFor j ,V ,V ,V) (iand ,(from 0 'anr 'anr) (iand ,(nat-a 8) (Lsyl ble_firstLia ,(counts 8)))))
											(carry 'l `(Lsyl (!! bly_laidEnd l) ,(from 0 'anr 'anr))
												`(iand
													(iand (mpbid (Lsyl ble_elClass ,(from 8 'anr)) ,(from 2 'anr 'anl 'anl)) (iand ,(from 1 'anr 'anl 'anl) (Lsyl ble_lastLia (iand ,(counts 10) ,(from 1 'anr 'anl)))))
													(iand (iand ,(from 0 'anr 'anl) (Lsyl (!! ble_reachesOf b) (iand ,(from 0 'anr 'anr 'anr) ,(from 9 'anr 'anl))))
														(mpbid (Lsyl ble_shownAtC ,(from 4 'anr)) ,(from 0 'anr 'anr 'anl)))))))))))))))))

		# --The octets of the input spell a program
		(define spelled "blv_spells o N mz p")
		(theorem F ble_bottomOf ((M I N P class) (bound o p set) (hP "xSet P")) (str #"blv_records M I N (blv_bottom P) -> E. o ((bytes_seq o N /\ bytes_slice M I N = o) /\ E. p " spelled ")")
			(let ((other (λ (rank) `(!! eximi p (sylc absurd (La1i ,(ne 0 rank)) (Lsyl anl (xInjD ,(num 0) hP ,(num rank) ,V anl)))))))
				`(!! eximi o (iand anl (Lsyl (eori (!! eximi p anr) (eori ,(other 1) ,(other 2))) anr)))))
		(define F
			(congr-lemmas F
				'((blv_at 2 #f) (blv_put 7 #f) (blv_word 4 #t) (blv_record 5 #t) (blv_item 4 #t) (blv_row 3 #t) (blv_names 6 #t) (blv_kind 3 #t) (blv_isFew 1 #t)
					(blv_isName 1 #t) (blv_op 7 #t) (blv_do 4 #t) (blv_goes 4 #t) (blv_blockGoes 5 #t) (blv_end 7 #t) (blv_isBody 4 #f) (blv_bodyRule 3 #f)
					(blv_block 6 #t) (blv_blocksRule 3 #f) (blv_blocks 6 #t))))
		(theorem F ble_rankC ((O P K U N class) (n h c t set)) #"(h = mz /\ c = N) /\ n = K -> (blv_blocks O P mz K U (blv_at c t) <-> blv_blocks O P h n U (blv_at N t))"
			`(Lsyl congr_blv_blocks (iand ,same (iand ,same (iand ,(sym '(Lsyl anl anl)) (iand ,(sym 'anr) (iand ,same (Lsyl congr_blv_at (iand (Lsyl anr anl) ,same)))))))))

		# --The header has the number of the blocks, and all of the program are below it
		(theorem F ble_countNat () "pNat (pAdd mz (pMul u8 u1))" (proof (by lia)))
		(theorem F ble_countSum ((I class)) "pNat I -> pAdd I (pAdd mz (pMul u8 u1)) = pAdd I u8" (proof (by lia)))
		(theorem F ble_countAtC ((M A B X class)) "A = B -> (mem_raw_loadRel M A u8 X <-> mem_raw_loadRel M B u8 X)" (proof (by congr)))
		(define header-count "mem_raw_loadRel M (pAdd I u8) u8 Nb")
		(theorem F ble_countIs ((M U I N O Nb X class)) (str #"(ble_input M U I N O /\ " header-count #") /\ blv_word O mz u1 X -> X = Nb")
			`(sylc abp_loadUniq (mpbid (Lsyl ble_countAtC (Lsyl ble_countSum ,(pth 'anl 'anl 'anl 'anl))) (Lsyl anl (Lsyl ble_load (iand ,(pth 'anl 'anl) (iand (La1i ble_countNat) anr))))) ,(pth 'anl 'anr)))
		(theorem F ble_belowC ((N class) (o k set)) #"o = k -> ((pNat o /\ paLT o N) <-> (pNat k /\ paLT k N))" (proof (by congr)))
		(theorem F ble_belowOf ((N class) (o k set)) #"pNat N /\ (paLT k N /\ o = pAdd mz k) -> pNat o /\ paLT o N"
			(let ((nat-k `(Lsyl ble_underNat (iand anl ,(pth 'anr 'anl)))))
				`(mpbird (Lsyl ble_belowC ,(tr (pth 'anr 'anr) `(Dadd01 ,nat-k))) (iand ,nat-k ,(pth 'anr 'anl)))))
		(theorem F ble_rowUpto ((P N class) (bound o set)) #"pNat N /\ blv_row P mz N -> A. o (bly_has P o -> bly_has (ble_upto N) o)"
			(named `(!! ialda o ,(with 'w 'anr (with 'k `(Lmpd anr (Lsyl (!! eal w) (Lsyl (!! eal o) ,(from 1 'anl 'anr 'anl))))
				`(Lsyl (bi2i ble_uptoHas) (Lsyl ble_belowOf (iand ,(from 2 'anl 'anl) anr))))))))
		(theorem F ble_dueAt ((M T U B I N Dp P class) (r set) (hP "xSet P")) "pr P r e. ble_comings M T U B I N Dp -> ble_due M T U B (pAdd I N) Dp (pAdd I P) r"
			(named `(!! opsUse p (La1i hP) (mpbid (Lsyl ble_dueC (iand (sylc pAddEq ,same anr) ,same)) (Lsyl anr (Lsyl (bi1i ble_comingsIs) (mpbird (Lsyl ble_elClass anr) anl)))))))
		(define end "u800000000000")
		(define given
			(str #"((blv_records M I N (blv_bottom P) /\ (pNat I /\ (blm_under I (pAdd I N) U /\ ~ paLT " end #" (pAdd I N)))) /\ (" header-count #" /\ (ble_allows (ble_upto Nb) Dp mz /\ ble_enters En))) /\ " base))
		(theorem F pub ble_bottomShown ((M I N P T U B Nb Dp Z Rr En A class) (s g h set) (bound r x j l set) (hB "xSet B") (hP "xSet P"))
			(str given " -> " (shown (λ (r) (str "ble_due M T U B (pAdd I N) Dp (pAdd I u40) " r)) (upto "A" "blv_most") "Nb"))
			# 1 the octets, 2 the program, 3 the number of its blocks, 4 that of its instructions, 5 the 0 of rank 0, 6 the end of the octets
			(let* ((where (λ (d) (from d 'anl 'anl 'anr))) (octets (λ (d) (from (- d 1) 'anr 'anl))) (nat-n (λ (d) `(Lsyl ble_seqNat (Lsyl anl ,(octets d))))) (same-end '(sylc pAddEq (La1i mEqId) anr))
					(rank `(eori anr (sylc absurd (La1i ,(ne 0 1)) anl)))
						(input `(iand (iand ,(pth (where 6) 'anl) (Lsyl anl ,(octets 6))) (iand (Lsyl anr ,(octets 6)) ,(pth (where 6) 'anr)))) (count (from 6 'anl 'anr 'anl)) (nat-count `(Lsyl ble_wordNat ,(from 2 'anr 'anl 'anl 'anl 'anr 'anl)))
						(count-is `(Lsyl ble_countIs (iand (iand ,input ,count) ,(from 2 'anr 'anl 'anl 'anl 'anr 'anl)))) (nat-nb `(mpbid (Lsyl blq_natC ,count-is) ,nat-count))
						(allowed `(Lsyl (!! ble_allowsLess b9) (iand ,(from 6 'anl 'anr 'anr 'anl)
							(Lsyl (!! ble_rowUpto b9) (iand ,nat-nb (mpbid (Lsyl congr_blv_row (iand ,same (iand ,same ,count-is))) ,(from 2 'anr 'anl 'anr 'anr))))))))
				(named `(Lsyl (!! eximi r (!! eximi x (!! eximi j (!! eximi l (ax_mp (ax_mp (ble_dueAt ,(num 64)) anim1) anim1)))))
					,(with 'o `(Lsyl (!! ble_bottomOf o p hP) ,(from 0 'anl 'anl 'anl)) (with 'p '(Lsyl anr anr) (with 'n1 'anr (with 't1 'anr (with 'h1 '(Lsyl anr anr)
						`(!! opsUse c (Lsyl ble_natSet ,(nat-n 5))
							(Lsyl (!! ble_blocksAt r x j l) (iand
								(iand (iand (Lsyl (ble_gathered hB) (iand ,input ,allowed)) ,(from 6 'anl 'anr 'anr 'anr)) ,(from 6 'anr))
								(iand (iand (iand ,nat-nb ,(from 2 'anr 'anl 'anr 'anl 'anr))
										(Lsyl (ble_comingsHas ,(num 0)) (iand (mpbird (Lsyl blq_natC anr) ,(nat-n 6))
											(mpbird (Lsyl ble_dueC (iand ,same-end ,same)) (Lsyl (ble_dueNone hB blm_addSet) (sylc pAddNat ,(pth (where 6) 'anl) ,(nat-n 6)))))))
									(mpbird (Lsyl ble_rankC (iand (iand (Lsyl ,rank ,(from 1 'anr 'anl)) anr) ,count-is)) ,(from 1 'anr 'anr)))))))))))))))
	))
