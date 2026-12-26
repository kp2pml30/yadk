# The loop `clear-blocks` of `compile`: the words of all blocks are 0 behind it, and nothing else has changed
(define-library (backend baseline proof clearblocks)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps needs below-word)
		(prefix (only (backend baseline proof loops) F) backend/baseline/proof/loops:)
		(prefix (only (backend baseline proof labels) F) backend/baseline/proof/labels:))
	(export F lap-steps exit-steps)
	(begin
		(define F (unit "backend/baseline/proof/clearblocks"))
		(import-unit F backend/baseline/proof/loops:F)
		(import-unit F backend/baseline/proof/labels:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define arena (offset "blc_size_arena"))
		(define cells (str "(pAdd A " (number-text arena) ")"))
		(define most (expt 2 48))
		(define end (field "blocks-end"))

		# --1 lap, and the way behind the last one
		(define (cell i) (str "(pAdd " cells " (pMul u8 " i "))"))
		(define cell-key (list 'fact (list 'add (list 'at 'A arena) '(lin 0 (8 Iv)))))
		(define words '((word Tv) (word Ov)))
		(define lap-items
			(append (list (list 'below 'Iv most) (list 'below 'Jv most) '(load A "blocks-end" Hv) '(base Qv 8) '(fact (ltu Iv Hv) yes "paLT Iv Hv") '(fact (add Iv 1) Jv "cgr_sum Iv u1 Jv")
				(append cell-key (list '(at Qv 0) (str "cgr_sum " cells " (pAdd mz (pMul u8 Iv)) Qv")))) words))
		(define exit-items (append (list (list 'below 'Iv most) '(load A "blocks-end" Hv) '(fact (ltu Iv Hv) no "~ paLT Iv Hv")) words))
		(define params (list 'Iv '(at A 0) 'Tv (list 'at 'A arena) 'Ov))
		(define lap-way (list "blr_clearLap" "clear-blocks" lap-items params '() '(span Qv 0 8) '((load Qv 0 0)) (ok-goal "clear-blocks" (list "Jv" "A" "Tv" cells "Ov"))))
		(define exit-way (list "blr_clearExit" "clear-blocks" exit-items params '() '(still) '() (ok-goal "clear-names" '("mz" "A" "Tv" "Ov"))))
		(define lap-steps (apply way-steps lap-way))
		(define exit-steps (apply way-steps exit-way))
		(define F (apply way (cons F lap-way)))
		(define F (apply way (cons F exit-way)))

		# --The numbers
		(define q (cell "I"))
		(define room (str #"((pNat A /\ pNat K) /\ ~ paLT u800000000000 (pAdd A K)) /\ (pNat H /\ ~ paLT K (pAdd " (number-text arena) " (pMul u8 H)))"))
		(define near (str "(" room #") /\ (pNat I /\ paLT I H)"))
		(theorem F blr_cellNat ((A I class)) (str #"pNat A /\ pNat I -> pNat " q) (proof (by lia)))
		(theorem F blr_cellLow ((A K H I class)) (str near " -> ~ paLT " q " A") (proof (by lia)))
		(theorem F blr_cellHigh ((A K H I class)) (str near " -> ~ paLT (pAdd A K) (pAdd " q " u8)") (proof (by lia :cert ((1 1) (2 8)))))
		(theorem F blr_cellSmall ((A K H I class)) (str near " -> paLT " q " " (number-text most)) (proof (by lia :cert ((0 1) (1 1) (2 8)))))
		(theorem F blr_clearingSmall ((A K H class)) (str room " -> paLT H " (number-text most)) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_countNext ((A K H I class)) (str near " -> paLT (pAdd I u1) " (number-text most)) (proof (by lia :cert ((0 1) (1 1) (2 8)))))
		(theorem F blr_countAt ((A K H I class)) (str near " -> paLT I " (number-text most)) (proof (by lia :cert ((0 1) (1 1) (2 8)))))
		(theorem F blr_cellFirst ((A I class)) (str #"pNat A /\ pNat I -> ~ paLT (pAdd " q " mz) " cells) (proof (by lia)))
		(theorem F blr_cellLast ((A I H class)) (str #"((pNat A /\ pNat I) /\ pNat H) /\ paLT I H -> ~ paLT " (cell "H") " (pAdd " q " u8)") (proof (by lia :cert ((0 8)))))
		(theorem F blr_cellBehind ((A L I class)) (str #"((pNat A /\ pNat L) /\ pNat I) /\ paLT L I -> ~ paLT (pAdd " q " mz) (pAdd " (cell "L") " u8)") (proof (by lia :cert ((0 8)))))
		(theorem F blr_cellSucc ((L I class)) #"(pNat L /\ pNat I) /\ paLT L (pAdd I u1) -> paLT L (ms I)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_cellSame ((L I class)) #"(pNat L /\ pNat I) /\ ms L = ms I -> L = I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_cellUnder ((L I class)) #"(pNat L /\ pNat I) /\ paLT (ms L) (ms I) -> paLT L I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_cellThis ((L I class)) #"(pNat L /\ pNat I) /\ (paLT L (pAdd I u1) /\ ~ paLT L I) -> L = I"
			`(Lmpd (sylc ordSuccBound anll (Lsyl blr_cellSucc (iand anl ,(on 'anr 'anl)))) (eord (exp (Lsyl blr_cellSame (iand anll anr)))
				(exp (sylc absurd ,(on 'anl 'anr 'anr) (Lsyl blr_cellUnder (iand anll anr)))))))
		(theorem F blr_cellTimes ((I class)) "pNat I -> pNat (pMul u8 I)" (proof (by lia)))
		(theorem F blr_cellNever ((I class)) "pNat I -> ~ paLT I mz" (proof (by lia)))
		(theorem F blr_cellSpan ((A I class)) (str #"pNat A /\ pNat I -> pNat (pAdd " q #" mz) /\ pNat (pAdd " q " u8)") (proof (by lia)))
		(theorem F blr_cellEnds ((A H class)) (str #"pNat A /\ pNat H -> pNat " cells #" /\ pNat " (cell "H")) (proof (by lia)))

		# --What the loop has at I with the memory U: the words below I are 0, and only words of blocks have changed since M
		(define table "(pAdd A blc_size_arena)")
		(define span (str "(blm_span " table " (pAdd " table " (pMul u8 H)))"))
		(define (has i m) (str "blm_same " span " M " m #" /\ blt_clear " m " A " i))
		(def F blr_clearing ((M A H class) (dummy i m set)) class (str "relationClass i m (" (has "i" "m") ")"))
		(define (in i m) (str "pr " i " " m " e. blr_clearing M A H"))
		(theorem F blr_hasC ((M A H I J U V class)) (str #"I = J /\ U = V -> ((" (has "I" "U") ") <-> (" (has "J" "V") "))") (proof (by congr)))
		(theorem F blr_clearingIn ((M A H I U class) (bound i m set) (hI "xSet I") (hU "xSet U")) (str (has "I" "U") " -> " (in "I" "U"))
			(named `(Lsyl (!! xRelI i m hI hU) (!! xPut i hI (!! xPut m hU (iand (iand anlr anr) (mpbird (Lsyl blr_hasC (iand anlr anr)) anll)))))))
		(theorem F blr_clearingOut ((M A H I U class) (bound i m set) (hI "xSet I") (hU "xSet U")) (str (in "I" "U") " -> " (has "I" "U"))
			(named `(Lsyl (!! eex i (!! eex m (mpbid (Lsyl blr_hasC anl) anr))) (!! xRelE i m hI hU))))
		(theorem F blr_clearingNone ((U A class) (bound l set)) "T. -> blt_clear U A mz" (named '(!! iald l (exp (sylc absurd (Lsyl blr_cellNever anrl) anrr)))))
		(theorem F blr_clearAll ((U A I class) (bound l set)) (str "blt_clear U A I -> A. l ((pNat l /\\ paLT l I) -> mem_raw_loadRel U " (cell "l") " u8 mz)") (named 'Lid))

		# 1 word more
		(define stored (str "blm_same (blm_span (pAdd " q " mz) (pAdd " q #" u8)) U W /\ mem_raw_loadRel W " q " u8 mz"))
		(theorem F blr_cellInside ((A I H class)) (str #"((pNat A /\ pNat I) /\ pNat H) /\ paLT I H -> blm_less (blm_span (pAdd " q " mz) (pAdd " q " u8)) " span)
			'(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (Lsyl blr_cellSpan anll) (Lsyl blr_cellEnds (iand (Lsyl anl anll) anlr))) (iand (Lsyl blr_cellFirst anll) blr_cellLast)))))
		(theorem F blr_clearMore ((M U W A H I J class) (bound l x set))
			(str #"((((pNat A /\ pNat I) /\ pNat H) /\ paLT I H) /\ J = pAdd I u1) /\ ((" (has "I" "U") #") /\ (" stored ")) -> " (has "J" "W"))
			# in (G /\ of l) /\ whether l is below I
			(let* ((g (λ path (apply on (cons 'anl (cons 'anl path))))) (nat-a (g 'anl 'anl 'anl 'anl 'anl)) (nat-i (g 'anl 'anl 'anl 'anl 'anr)) (nat-l (on 'anl 'anr 'anl)))
				(named `(iand
					(Lsyl blm_sameThen (iand ,(on 'anr 'anl 'anl) (Lsyl blm_sameLess (iand (Lsyl blr_cellInside ,(on 'anl 'anl)) ,(on 'anr 'anr 'anl)))))
					(!! iald l (exp (casesd
						(exp (Lmpd (Lmpd (iand ,nat-l anr) (Lsyl (!! eal l) (Lsyl (!! blr_clearAll l) ,(g 'anr 'anl 'anr))))
							(Lsyl (!! blr_wordStays x blm_addSet) (iand ,(g 'anr 'anr 'anl) (iand (Lsyl blr_cellNat (iand ,nat-a ,nat-l))
								(Lsyl blk_clear (orrd (Lsyl blr_cellBehind (iand (iand (iand ,nat-a ,nat-l) ,nat-i) anr)))))))))
						(exp (mpbird ,(congr 'congr_mem_raw_loadRel same
								`(Lsyl Taddeq2 (Lsyl Tmuleq2 (Lsyl blr_cellThis (iand (iand ,nat-l ,nat-i) (iand (mpbid (Lsyl ordLtCongR ,(g 'anl 'anr)) ,(on 'anl 'anr 'anr)) anr))))) same same)
							,(g 'anr 'anr 'anr))))))))))

		# --The memory M in which the loop starts: the arena has K octets, and the words of H blocks lie in it behind the struct
		(define given #"((blm_ready P L M A N /\ blm_area M A K) /\ (pNat H /\ ~ paLT K (pAdd blc_size_arena (pMul u8 H)))) /\ (mem_raw_loadRel M (pAdd A blf_blocks_end) u8 H /\ (yb_bits u40 Tv /\ yb_bits u40 Ov))")
		(define others (str "(cgr_w A (cgr_w Tv (cgr_w " table " (cgr_w Ov mz))))"))
		(define laps (number-text lap-steps))
		# proofs from G, that of GIVEN
		(define (up1 p) `(Lsyl ,p anl))
		(define (of g . path) (pth (apply pth (cons g path))))
		(define (ready g) (of g 'anl 'anl 'anl))
		(define (nat-a g) (of g 'anl 'anl 'anr 'anl 'anl 'anl))
		(define (in-room g) `(iand ,(of g 'anl 'anl 'anr 'anl) ,(of g 'anl 'anr)))
		(define (now g same-m nat) `(iand (iand ,(of (ready g) 'anl 'anl) ,nat) (Lsyl (blm_sameArea hA ,(num arena)) (iand ,same-m ,(of (ready g) 'anr)))))
		(define (end-stays g same-m)
			`(Lmpd ,(of g 'anr 'anl) (Lsyl (!! blr_wordStays x blm_addSet) (iand ,same-m (iand (sylc pAddNat ,(nat-a g) ,(n end))
				(Lsyl (blm_clearBelow ,(bkM-nat end) ,(bkM-nat arena) ,(bkM-add end 8) ,(le (+ end 8) arena)) ,(nat-a g)))))))
		(define (keyed-words g) (list (cons '(word Tv) (of g 'anr 'anr 'anl)) (cons '(word Ov) (of g 'anr 'anr 'anr))))

		(theorem F blr_clearLaps ((P L R M A K H Tv Ov N class) (b set) (bound c d i j m k u l x set) (hA "xSet A"))
			(str given " -> blr_lap P L R bln_clear_blocks (blr_clearing M A H) " others " H " laps " b")
			# in GIVEN /\ (((of i) /\ (j = i + 1 /\ of k)) /\ (what W has /\ the rest of the run))
			(let* ((g '(Lsyl anl Lid)) (nat-i (on 'anr 'anl 'anl 'anl)) (lt (on 'anr 'anl 'anl 'anr)) (j-is (on 'anr 'anl 'anr 'anl)) (nat-k (on 'anr 'anl 'anr 'anr))
					(has-i `(Lsyl (!! blr_clearingOut c d xSetS xSetS) ,(on 'anr 'anr 'anl))) (same-m (fst has-i)) (near `(iand ,(in-room g) (iand ,nat-i ,lt)))
					(nat-q `(Lsyl blr_cellNat (iand ,(nat-a g) ,nat-i)))
					(next `(iand (mpbird (Lsyl bNatCong ,j-is) (Lsyl blr_lapNext ,nat-i)) (mpbird ,(congr 'congr_paLT j-is same) (Lsyl blr_countNext ,near)))))
				(named `(Lsyl (!! blr_lapIs i j m k) (!! iald i (!! iald j (!! iald m (!! iald k (exp
					(Lsyl (!! blr_clearLap_in u xSetS) (iand ,(now g same-m nat-k) (iand
						(!! iald u (exp (Lmpd
							(Lsyl (!! blr_clearingIn c d xSetS xSetS) (Lsyl (!! blr_clearMore l x) (iand
								(iand (iand (iand (iand ,(up1 (nat-a g)) ,(up1 nat-i)) ,(up1 (of g 'anl 'anr 'anl))) ,(up1 lt)) ,(up1 j-is))
								(iand ,(up1 has-i) anr))))
							(Lsyl (!! blr_lapsGoAt u) ,(on 'anl 'anr 'anr 'anr)))))
						,(needs lap-items
							(append (keyed-words g)
								(list
									(cons '(below Iv) `(iand ,nat-i (Lsyl blr_countAt ,near))) (cons '(below Jv) next)
									(cons '(load A "blocks-end") (end-stays g same-m))
									(cons '(base Qv) `(Lsyl (blm_sameArea blm_addSet ,(num 8)) (iand ,same-m
										(Lsyl blk_part (iand ,(of g 'anl 'anl 'anr) (iand (iand ,nat-q ,(n 8)) (iand (Lsyl blr_cellLow ,near) (Lsyl blr_cellHigh ,near))))))))
									(cons '(fact (ltu Iv Hv)) lt)
									(cons '(fact (add Iv 1)) `(iand (opsSym ,j-is) ,(below-word most next)))
									(cons cell-key `(iand (Lsyl Taddeq2 (Lsyl blr_lapZero (Lsyl blr_cellTimes ,nat-i))) ,(below-word most `(iand ,nat-q (Lsyl blr_cellSmall ,near))))))))))))))))))))

		# --The whole loop: the run goes on at `clear-names`, whatever else was in the arena
		(define behind-all (str "A. m ((" (has "H" "m") ") -> blp_ok P L R bln_clear_names m (sxd_from1 (cgr_w mz (cgr_w A (cgr_w Tv (cgr_w Ov mz))))) b N)"))
		(define behind "blr_blocksClear P L R M A H Tv Ov N b")
		(def F blr_blocksClear ((P L R M A H Tv Ov N class) (b set) (dummy m set)) wff behind-all)
		(theorem F blr_blocksClearAll ((P L R M A H Tv Ov N class) (b set) (bound m set)) (str behind " -> " behind-all) (named 'Lid))
		(define rest (str "(pAdd " (number-text exit-steps) " N)"))
		(theorem F blr_clearEnd ((P L R M A K H Tv Ov N class) (b set) (bound c d p u x set) (hA "xSet A") (hH "xSet H"))
			(str "(" given #") /\ " behind " -> blr_lapsGo P L R bln_clear_blocks (blr_clearing M A H) " others " H " rest " b")
			(let* ((g (on 'anl 'anl)) (has-h '(Lsyl (!! blr_clearingOut c d hH xSetS) anr)) (nat-h (of g 'anl 'anr 'anl)))
				(named `(Lsyl (!! blr_lapsGoIs p) (!! iald p (exp
					(Lsyl (!! blr_clearExit_in u xSetS) (iand ,(now g (fst has-h) (of (ready g) 'anl 'anr)) (iand
						(!! iald u (exp (mpbid (Lsyl blk_okM anr) (Lmpd ,(up1 has-h) (Lsyl (!! eal p) (Lsyl (!! blr_blocksClearAll p) ,(on 'anl 'anl 'anr)))))))
						,(needs exit-items
							(append (keyed-words g)
								(list (cons '(below Iv) `(iand ,nat-h (Lsyl blr_clearingSmall ,(in-room g)))) (cons '(load A "blocks-end") (end-stays g (fst has-h)))
									(cons '(fact (ltu Iv Hv)) `(Lsyl ordIrrefl ,nat-h))))))))))))))
		(theorem F pub blr_clearBlocks ((P L R M A K H Tv Ov N class) (b set) (bound c d i j m k w u l x p set) (hM "xSet M") (hA "xSet A") (hH "xSet H"))
			(str "(" given #") /\ " behind " -> blp_ok P L R bln_clear_blocks M (sxd_from1 (cgr_w mz " others ")) b (pAdd (pMul " laps " H) " rest ")")
			(named `(Lsyl (!! blr_laps c d i j m k w hM) (iand
				(iand (iand (iand ,(on 'anl 'anl 'anr 'anl) (sylc pAddNat ,(n exit-steps) ,(on 'anl 'anl 'anl 'anl 'anl 'anr))) ,(n lap-steps))
					(iand (Lsyl (!! blr_clearLaps c d i j m k u l x hA) anl) (!! blr_clearEnd c d p u x hA hH)))
				(La1i (ax_mp tru (Lsyl (!! blr_clearingIn c d ,(num 0) hM) (iand blm_same0 (!! blr_clearingNone l)))))))))
))
