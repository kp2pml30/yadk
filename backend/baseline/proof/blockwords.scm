# The words of the blocks and what they say of the 4 octets of a label: what `emit-label` needs of the state, and what it leaves
(define-library (backend baseline proof blockwords)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof relate) core-of)
		(prefix (only (backend baseline proof marks) F) backend/baseline/proof/marks:)
		(prefix (only (backend baseline proof rests) F) backend/baseline/proof/rests:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/blockwords"))
		(import-unit F backend/baseline/proof/marks:F)
		(import-unit F backend/baseline/proof/rests:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define order "bls_order A B C O S")
		(define arena (offset "blc_size_arena"))
		(define max32 (number-text (expt 2 32)))
		(define max31 (number-text (expt 2 31)))
		(define (word l) (str "(pAdd (pAdd A blc_size_arena) (pMul u8 " l "))"))
		(define (word-at l) (str "(pAdd (pAdd A " (number-text arena) ") (pMul u8 " l "))"))
		(define F (congr-lemmas F '((blt_early 2 #t) (blt_table 7 #t) (blr_rest 13 #t))))

		# --The holes, with 4 octets more
		(theorem F blr_holeEnd ((I H class)) #"((pNat I /\ pNat H) /\ ~ paLT I (pAdd H u4)) -> ~ paLT (pAdd I u4) (pAdd H u4)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_holesPut ((H K I U class) (bound h p u set)) #"blr_holes H K I /\ pNat I -> blr_holes H (yb_set K I U) (pAdd I u4)"
			(let ((hole '(Lmpd anr (Lsyl (!! eal h) anll))))
				(named `(!! iald h (exp (iand (iand ,(pth hole 'anl 'anl) (Lsyl blr_holeEnd (iand (iand anlr ,(pth hole 'anl 'anl)) ,(pth hole 'anl 'anr))))
					(!! iald p (!! iald u (exp (Lmpd (mpbid (La1i (obl_setAt ,V ,V)) anr) (eord
						(exp (orrd (mpbird (noteqd ,(congr 'congr_paLT (on 'anr 'anl) same)) (Lsyl ,(pth hole 'anl 'anr) ,(on 'anl 'anl)))))
						(exp (Lmpd ,(on 'anr 'anr) (Lsyl (!! eal u) (Lsyl (!! eal p) (Lsyl ,(snd hole) ,(on 'anl 'anl)))))))))))))))))

		# --The last place that waits is before I
		(def F blr_first ((K I X class) (dummy p d set)) wff #"blt_early K I -> E. p E. d (X = pr p d /\ (p = mz \/ ~ paLT I (pAdd p u4)))")
		(define F (congr-lemmas F '((blr_first 3 #t))))
		(def F local blr_firsts ((K I class) (dummy o set)) class "{o | blr_first K I o}")
		(theorem F blr_firstSet ((K I X class) (bound p d set)) #"X = pr p d /\ (blt_early K I -> (p = mz \/ ~ paLT I (pAdd p u4))) -> blr_first K I X"
			(named `(exp ,(ex '(p d) `(iand ,(on 'anl 'anl) (Lmpd anr ,(on 'anl 'anr)))))))
		(define (first-is p-set d-set last eq) (wits `((p1 ,p-set) (d1 ,d-set)) `(Lsyl (!! blr_firstSet p1 d1) (iand ,eq (exp ,last)))))
		(theorem F blr_firstRow ((V K B I class) (i y set) (bound p q f d a p1 d1 set) (hB "xSet B")) "blt_chainRow V K B i y -> blr_first K I y"
			(let ((is `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))))
				(named `(Lmpd Lid (eord
					(exp ,(first-is (num 0) (num 0) `(orld (Lsyl ,(at 2 1) anl)) (tr '(Lsyl anr (Lsyl anl anl)) is)))
					(!! opsElim p (!! opsElim q (!! opsElim f (!! opsElim d (exp
						,(first-is V '(yl_setSet xSetS (xSetP xSetS xSetS))
							`(orrd (mpbird (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 (Lsyl ,(at 2 1) anl))))
								(Lsyl anr (Lsyl (!! blt_earlyAt p a (xSetP hB xSetS)) (iand anr (Lsyl (Lsyl ,(on 'anr 'anl 'anr 'anr) ,(up 2)) anl))))))
							(tr `(Lsyl ,(on 'anr 'anr) ,(up 2)) is))))))))))))
		(theorem F blr_firstC ((K I X class) (o set)) "o = X -> (blr_first K I o <-> blr_first K I X)" (proof (by congr)))
		(theorem F blr_firstAll ((V K B I X class) (bound i y o v set) (hB "xSet B")) "sx_ind (blt_chainRule V K B) X -> X e. blr_firsts K I"
			(named '(!! sx_indInd2 i y o (La1i (Lsyl (Lsyl sx_elAt (Lsyl (ax_mp xSetS (!! sx_abI o v blr_firstC)) (blr_firstRow hB))) (bi1i blt_chainAt))))))
		(theorem F blr_chainFirst ((V K B I class) (p d set) (bound i y o v p1 d1 set) (hB "xSet B")) #"blt_early K I /\ blt_chain V K B p d -> p = mz \/ ~ paLT I (pAdd p u4)"
			(let ((p-is `(Lsyl anl (xInjD ,V ,V ,V ,V ,(on 'anr 'anl)))))
				(named `(Lmpd (Lmpd anl (Lsyl (Lsyl (!! sx_abE o v blr_firstC) (!! blr_firstAll i y o v hB)) anr)) (!! opsElim p1 (!! opsElim d1 (exp
					(mpbird (oreqd (Teqeqd ,p-is ,same) (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 ,p-is)))) ,(on 'anr 'anr)))))))))

		(theorem F blr_entryCases ((V Ls Z K B E class) (bound x p d set))
			#"blt_entry V Ls Z K B E -> E. x (blt_address Ls B x /\ E = pAdd u1 (pMul u2 x)) \/ E. p E. d ((pNat p /\ E = pMul u2 p) /\ blt_chain V K B p d)"
			(named '(eori (Lsyl orl anl) (Lsyl orr (!! eximi p (!! eximi d anl))))))

		# --The words of the other blocks
		(define near (str #"((pNat A /\ pNat B) /\ (pNat Nb /\ pNat Bl)) /\ (~ paLT B " (word "Nb") #" /\ paLT Bl Nb)"))
		(theorem F blr_wordStruct ((A L K class)) (str #"((pNat A /\ pNat L) /\ pNat K) /\ ~ paLT " (number-text arena) " K -> ~ paLT " (word-at "L") " (pAdd A K)") (proof (by lia :cert ((0 1)))))
		(theorem F blr_wordOut ((B O I E class)) #"((pNat B /\ pNat O) /\ (pNat I /\ pNat E)) /\ (~ paLT O B /\ ~ paLT B E) -> ~ paLT (pAdd (pAdd O I) mz) E" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_wordAfter ((A L N class)) (str #"((pNat A /\ pNat L) /\ pNat N) /\ paLT N L -> ~ paLT " (word-at "L") " (pAdd " (word-at "N") " u8)") (proof (by lia :cert ((0 8)))))
		(theorem F blr_wordBefore ((A L N class)) (str #"((pNat A /\ pNat L) /\ pNat N) /\ paLT L N -> ~ paLT (pAdd " (word-at "N") " mz) (pAdd " (word-at "L") " u8)") (proof (by lia :cert ((0 8)))))
		(theorem F blr_upTo2 ((L N class)) #"(pNat L /\ pNat N) /\ ~ paLT L N -> paLT N (ms L)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_upSame ((L N class)) #"((pNat L /\ pNat N) /\ ~ paLT L N) /\ ms N = ms L -> L = N" (proof (by lia :cert ((0 -1)))))
		(theorem F blr_upLess ((L N class)) #"((pNat L /\ pNat N) /\ ~ paLT L N) /\ paLT (ms N) (ms L) -> paLT N L" (proof (by lia :cert ((1 1)))))
		(theorem F blr_orOver ((L N class)) #"(pNat L /\ pNat N) /\ ~ paLT L N -> L = N \/ paLT N L"
			`(Lmpd (sylc ordSuccBound ,(on 'anl 'anr) blr_upTo2) (eord (exp (orld blr_upSame)) (exp (orrd blr_upLess)))))
		(define waiting (str "(blm_and (blo_out A (pAdd O I) u10) (blm_span (pAdd " (word "Bl") " mz) (pAdd " (word "Bl") " u8)))"))
		(theorem F blr_wordClear ((A B C O S I Nb Bl L class))
			(str "((" order #" /\ pNat I) /\ (" near #")) /\ ((pNat L /\ paLT L Nb) /\ ~ L = Bl) -> pNat " (word "L") #" /\ blm_clear " (word "L") " " waiting)
			(let* ((ord (on 'anl 'anl 'anl)) (a `(Lsyl bls_natA ,ord)) (nL (on 'anr 'anl 'anl)) (nBl (on 'anl 'anr 'anl 'anr 'anr)) (two `(iand (iand ,a ,nL) ,nBl))
					(near-l `(iand (iand ,(on 'anl 'anr 'anl 'anl) (iand ,(on 'anl 'anr 'anl 'anr 'anl) ,nL)) (iand ,(on 'anl 'anr 'anr 'anl) ,(on 'anr 'anl 'anr)))) (nat-l `(Lsyl blt_wordNat ,near-l)))
				`(iand ,nat-l (Lsyl blh_clearBoth (iand
					(Lsyl blh_clearBoth (iand
						(Lsyl blk_clear (orld (Lsyl blr_wordStruct (iand (iand (iand ,a ,nL) ,(n (field "out-end"))) (La1i ,(le (field "out-end") arena))))))
						(Lsyl blk_clear (orrd (Lsyl blr_wordOut (iand (iand (iand (Lsyl bls_natB ,ord) (Lsyl bls_natO ,ord)) (iand ,(on 'anl 'anl 'anr) (sylc pAddNat ,nat-l ,(n 8))))
							(iand (Lsyl blr_upBlocks ,ord) (Lsyl blr_wordTo ,near-l))))))))
					(Lsyl blk_clear (casesd (exp (orrd (Lsyl blr_wordBefore (iand (Lsyl ,two anl) anr))))
						(exp (Lmpd (Lsyl blr_orOver (iand (Lsyl (iand ,nL ,nBl) anl) anr)) (eord (exp (sylc absurd (Lsyl ,(on 'anr 'anr) ,(up 2)) anr))
							(exp (orld (Lsyl blr_wordAfter (iand (Lsyl ,two ,(up 2)) anr))))))))))))))
		(theorem F blr_othersOf ((M N A B C O S I Nb Bl class) (bound l e set)) (str "((" order #" /\ pNat I) /\ (" near #")) /\ blm_same " waiting " M N -> blt_others M N A Nb Bl")
			(named `(!! iald l (!! iald e (exp (Lsyl (blm_sameLoad blm_addSet ,V) (iand ,(on 'anl 'anr) (Lsyl blr_wordClear (iand ,(on 'anl 'anl) anr)))))))))

		# --Block Bl waits before and behind the store
		(theorem F blr_twoOdd ((E Q class) (bound x set)) #"pNat Q /\ E = pMul u2 Q -> ~ blr_odd E"
			(named `(mtand (La1i (ordIrrefl ,(bkM-nat 0))) (Lmpd anr (!! opsElim x (exp (Lsyl blt_notOdd (iand (iand ,(on 'anr 'anl) ,(on 'anl 'anl 'anl)) ,(tr (sym (on 'anl 'anl 'anr)) (on 'anr 'anr))))))))))
		(theorem F blr_bothNot ((a b wff)) #"~ a /\ ~ b -> (a <-> b)" '(ibid (exp (sylc absurd anll anr)) (exp (sylc absurd anlr anr))))
		(theorem F blr_blockNew ((N Q P class) (e set) (bound f x set)) #"(pNat P /\ mem_raw_loadRel N Q u8 (pMul u2 P)) /\ ~ blr_odd e -> E. f (mem_raw_loadRel N Q u8 f /\ (blr_odd e <-> blr_odd f))"
			`(Lmpd (Lsyl abl_natSet (sylc pMulNat ,(n 2) ,(on 'anl 'anl))) (!! eximd f (exp (iand (mpbird ,(congr 'congr_mem_raw_loadRel same same same 'anr) ,(on 'anl 'anl 'anr))
				(Lsyl blr_bothNot (iand ,(on 'anl 'anr) (Lsyl (!! blr_twoOdd x) (iand ,(on 'anl 'anl 'anl) anr)))))))))
		(theorem F blr_blocksPut ((M N A Nb Bl Q P class) (bound l e f x set))
			(str "(blt_others M N A Nb Bl /\\ (mem_raw_loadRel M " (word "Bl") #" u8 (pMul u2 Q) /\ mem_raw_loadRel N " (word "Bl") #" u8 (pMul u2 P))) /\ (pNat Q /\ pNat P) -> blr_blocks M N A Nb")
			(let ((there `(Lsyl Taddeq2 (Lsyl Tmuleq2 anr))) (load (λ (p) `(mpbid ,(congr 'congr_mem_raw_loadRel same '(Lsyl Taddeq2 (Lsyl Tmuleq2 anr)) same same) ,p))))
				(named `(!! iald l (!! iald e (exp (casesd
					(exp (Lsyl (!! blr_blockNew f x) (iand (iand ,(on 'anl 'anl 'anr 'anr) (mpbird ,(congr 'congr_mem_raw_loadRel same there same same) ,(on 'anl 'anl 'anl 'anr 'anr)))
						(Lsyl (!! blr_twoOdd x) (iand ,(on 'anl 'anl 'anr 'anl) (sylc abp_loadUniq ,(load (on 'anl 'anr 'anr)) ,(on 'anl 'anl 'anl 'anr 'anl)))))))
					(exp (Lsyl (!! blr_blockSet f) (Lmpd ,(on 'anl 'anr 'anr) (Lmpd (iand ,(on 'anl 'anr 'anl) anr) (Lsyl (!! eal e) (Lsyl (!! eal l) ,(on 'anl 'anl 'anl 'anl))))))))))))))
		(define (put-text p q f)
			(str "((((blt_patch V W " p " (pAdd " f " (pMul u2 " q #")) /\ (blt_early K " p #" /\ pNat " p #")) /\ ((pNat " q #" /\ (~ " p #" = mz /\ ~ paLT " p " (pAdd " q #" u4))) /\ (" f #" = mz \/ " f #" = u1))) /\ blt_others M N A Nb B) /\ (mem_raw_loadRel M " (word "B")
				" u8 (pMul u2 " q #") /\ mem_raw_loadRel N " (word "B") " u8 (pMul u2 " p "))) -> blt_table M A Nb V Ls Z K -> blt_table N A Nb W Ls Z (yb_set K " p " (pr B " f "))"))
		(theorem F blr_tableC ((M N A Nb V W K Ls Z B I Q D class) (p q f set)) (str #"(p = I /\ q = Q) /\ f = D -> ((" (put-text "p" "q" "f") ") <-> (" (put-text "I" "Q" "D") "))") '(:steps (by congr)))
		(theorem F blr_tablePut ((M N A Nb V W K Ls Z B I Q D class) (bound p q f set) (hB "xSet B") (hD "xSet D")) (str #"pNat I /\ pNat Q -> " (put-text "I" "Q" "D"))
			`(!! opsUse p (Lsyl abl_natSet anl) (!! opsUse q (Lsyl abl_natSet ,(on 'anl 'anr)) (!! opsUse f (La1i hD)
				(mpbid (Lsyl blr_tableC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (La1i (blt_tablePut hB)))))))

		# --The ground of the blocks
		(define size-of (str #"(blm_area M A S /\ " order #") /\ (" near ")"))
		(define near-at (str #"((((pNat A /\ pNat S) /\ ~ paLT u800000000000 (pAdd A S)) /\ (pNat B /\ pNat O)) /\ ((pNat Nb /\ pNat Bl) /\ (~ paLT B " (word-at "Nb") #" /\ paLT Bl Nb))) /\ (~ paLT O B /\ ~ paLT (pAdd A S) O)"))
		(theorem F blr_wordOver ((A B O S Nb Bl class)) (str near-at " -> ~ paLT " (word-at "Bl") " A") (proof (by lia)))
		(theorem F blr_wordIn ((A B O S Nb Bl class)) (str near-at " -> ~ paLT (pAdd A S) (pAdd " (word-at "Bl") " u8)") (proof (by lia :cert ((2 8) (1 1) (3 1) (4 1)))))
		(theorem F blr_blockOver ((A B O S Nb Bl class)) (str near-at #" /\ ~ paLT Bl " (number-text (expt 2 44)) " -> paLT u800000000000 (pAdd A S)") (proof (by lia :cert ((5 8) (2 8) (1 1) (3 1) (4 1)))))
		(theorem F blr_blockLess ((A B O S Nb Bl class)) (str near-at " -> pNat Bl /\\ paLT Bl " (number-text (expt 2 44)))
			`(iand ,(on 'anl 'anr 'anl 'anr) (casesd (exp anr) (exp (sylc absurd ,(on 'anl 'anl 'anl 'anl 'anr) blr_blockOver)))))
		(theorem F bls_downO ((A B C O S class)) (str order " -> ~ paLT (pAdd A S) O") (on 'anr 'anr 'anr))
		(define wide
			(let ((ord (on 'anl 'anr)) (area (on 'anl 'anl 'anl)))
				`(iand (iand (iand ,area (iand (Lsyl bls_natB ,ord) (Lsyl bls_natO ,ord))) (iand ,(on 'anr 'anl 'anr) ,(on 'anr 'anr))) (iand (Lsyl blr_upBlocks ,ord) (Lsyl bls_downO ,ord)))))
		(theorem F blr_wordArea ((M A B C O S Nb Bl class)) (str size-of " -> blm_area M " (word "Bl") " u8")
			`(Lsyl blk_part (iand ,(on 'anl 'anl) (iand (iand (Lsyl blt_wordNat anr) ,(n 8)) (iand (Lsyl blr_wordOver ,wide) (Lsyl blr_wordIn ,wide))))))
		(theorem F blr_wordBelow ((M A B C O S Nb Bl class)) (str size-of " -> pNat Bl /\\ paLT Bl " (number-text (expt 2 44))) `(Lsyl blr_blockLess ,wide))
		(theorem F blr_zeroMore ((X K class)) "pNat (pMul K X) -> pAdd mz (pMul K X) = pMul K X" '(Dadd01 Lid))
		(theorem F blr_wordSum ((M A B C O S Nb Bl class)) (str size-of " -> cgr_sum (pAdd A blc_size_arena) (pAdd mz (pMul u8 Bl)) " (word "Bl"))
			`(iand (sylc pAddEq ,same (Lsyl blr_zeroMore (sylc pMulNat ,(n 8) ,(on 'anr 'anl 'anr 'anr)))) (Lsyl blm_baseBits blr_wordArea)))

		# --The ELF is below 2^31 and so are its places
		(theorem F blr_linkedBlocks ((J Vf A O Ad class) (bound w set)) "blr_linked J Vf A O Ad -> mem_raw_loadRel J (pAdd A blf_blocks) u8 (pAdd A blc_size_arena)"
			(named `(Lmpd ,(on 'anl 'anl) (La1i (!! eex w ,(on 'anl 'anl))))))
		(theorem F blr_linkedBias ((J Vf A O Ad class) (bound w set)) #"blr_linked J Vf A O Ad -> E. w (mem_raw_loadRel J (pAdd A blf_bias) u8 w /\ paRem (pAdd O w) (pow2 u40) Ad)"
			(named `(Lsyl (!! eximi w (iand ,(on 'anl 'anr) anr)) ,(on 'anl 'anl))))
		(define ends #"((pNat I /\ (pNat L /\ pNat Ad)) /\ (~ paLT L (pAdd I u4) /\ (~ paLT u80000000 L /\ paLT (pAdd Ad L) u100000000)))")
		(theorem F blr_placeLess ((I L Ad class)) (str ends " -> paLT I " max31) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_hereLess ((I L Ad class)) (str ends " -> pNat (pAdd Ad I) /\\ paLT (pAdd Ad I) " max32) (proof (by lia :cert (#false ((0 1) (2 1))))))
		(theorem F blr_elfPlace ((J Vf A O Ad I Y class) (bound a c d e f w set))
			(str #"blr_linked J Vf A O Ad /\ (blt_four Vf I Y /\ pNat I) -> (pNat Ad /\ paLT I " max31 #") /\ (pNat (pAdd Ad I) /\ paLT (pAdd Ad I) " max32 ")")
			(let* ((in '(Lsyl (!! blt_fourIn a c d e f) anr)) (nZ (on 'anl 'anl 'anr 'anl))
					(all `(iand (iand ,(on 'anr 'anr) (iand (Lsyl bytes_nat (Lsyl anl ,in)) ,nZ)) (iand (Lsyl anr ,in) ,(on 'anl 'anl 'anr 'anr)))))
				(named `(iand (iand ,nZ (Lsyl blr_placeLess ,all)) (Lsyl blr_hereLess ,all)))))
		(theorem F blr_waitBelow ((P I class)) (str #"((pNat P /\ pNat I) /\ paLT I " max31 #") /\ ~ paLT I (pAdd P u4) -> paLT P " max31) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_waitLast ((P I class)) (str #"((pNat P /\ pNat I) /\ paLT I " max31 #") /\ (P = mz \/ ~ paLT I (pAdd P u4)) -> pNat P /\ paLT P " max31)
			`(iand ,(on 'anl 'anl 'anl) (Lmpd anr (eord (exp (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 0 (expt 2 31))))) (exp (Lsyl blr_waitBelow (iand ,(on 'anl 'anl) anr)))))))
		(theorem F blr_startBefore ((I class)) (str #"pNat I /\ ~ paLT I " (number-text (offset "blc_head-size")) " -> ~ paLT I (pAdd mz u4)") (proof (by lia :cert ((0 1)))))
		(theorem F blr_beforeWait ((P I class)) #"((pNat P /\ pNat I) /\ ~ paLT I blc_head_size) /\ (P = mz \/ ~ paLT I (pAdd P u4)) -> ~ paLT I (pAdd P u4)"
			`(Lmpd anr (eord (exp (mpbird (noteqd ,(congr 'congr_paLT same '(Lsyl Taddeq1 anr))) (Lsyl blr_startBefore (iand ,(on 'anl 'anl 'anl 'anr) ,(on 'anl 'anl 'anr))))) (La1i Lid))))

		# --What the 4 octets are
		(define four-names '(a c d j e p u f g))
		(theorem F blr_numberFour ((V P X class) (bound a c d e set)) (str "blt_four V P X -> pNat X /\\ paLT X " max32)
			(let* ((ob (λ path (fst (snd (apply on (cons 'anr path)))))) (bytes (on 'anl 'anr))
					(nats `(iand (iand ,(ob 'anl 'anl) ,(ob 'anl 'anr)) (iand ,(ob 'anr 'anl) ,(ob 'anr 'anr)))) (is (on 'anl 'anl)))
				(named `(!! eex a (!! eex c (!! eex d (!! eex e (iand (mpbird (Lsyl bNatCong ,is) (Lsyl blt_someFour ,nats)) (mpbird (Lsyl word_ltCongL ,is) (Lsyl blt_fourLess (iand ,nats ,bytes)))))))))))
		(theorem F blr_zeroOne () "~ mz = u1" (ne 0 1))
		(theorem F blr_oneZero () "~ u1 = mz" (ne 1 0))
		(define (means-of k) (str "blt_means Vf Ls Ad I Bl " (number-text k)))
		(theorem F blr_meansAt ((Vf Ls Ad I Bl class) (bound x w set)) (str (means-of 0) #" -> E. x (blt_address Ls Bl x /\ blt_four Vf I x)")
			(named `(!! eximi x (!! eex w (iand ,(on 'anl 'anl) (Lmpd anr (eord (exp (mpbid ,(congr 'congr_blt_four same same (on 'anr 'anr)) ,(on 'anl 'anl 'anr)))
				(exp (sylc absurd (La1i blr_zeroOne) ,(on 'anr 'anl))))))))))
		(define (far w x) (str "(pAdd " w " (pAdd (pAdd Ad I) u4) = " x #" \/ pAdd " w " (pAdd (pAdd Ad I) u4) = pAdd " x " " max32 ")"))
		(theorem F blr_meansFar ((Vf Ls Ad I Bl class) (bound x w set)) (str (means-of 1) #" -> E. x E. w ((blt_address Ls Bl x /\ blt_four Vf I w) /\ " (far "w" "x") ")")
			(named `(!! eximi x (!! eximi w (iand anl (Lmpd anr (eord (exp (sylc absurd (La1i blr_oneZero) ,(on 'anr 'anl))) (exp ,(on 'anr 'anr)))))))))
		(theorem F blr_meansIn ((Vf Ls Ad I Bl D class) (bound x w set)) "blt_means Vf Ls Ad I Bl D -> E. w blt_four Vf I w" (named `(!! eex x (!! eximi w ,(on 'anl 'anr)))))
		(define given-means (λ (k) (str #"(blt_owed V Vf Ls Ad K I /\ pNat I) /\ (" (means-of k) #" /\ blt_address Ls Bl X)")))
		(define back `(!! blt_fourBack ,@four-names))
		(define at-end (λ (p) (let ((i (pth p 'anr))) `(iand ,(fst p) (iand (iand ,i ,i) (Lsyl ordIrrefl ,i))))))
		(define same-x (λ (own given) `(Lsyl (!! blr_addressSame m n m1 n1) (iand ,own ,given))))
		(theorem F blr_fourAt ((V Vf Ls Ad K I Bl X class) (bound a c d j e p u f g x w m n m1 n1 set)) (str (given-means 0) " -> blt_four V I X")
			`(Lmpd (Lsyl (!! blr_meansAt x w) ,(on 'anr 'anl)) (!! opsElim x (exp (Lmpd (mpbid ,(congr 'congr_blt_four same same (same-x (on 'anr 'anl) (on 'anl 'anr 'anr))) ,(on 'anr 'anr))
				(Lsyl ,back ,(at-end (on 'anl 'anl))))))))
		(theorem F blr_fourFar ((V Vf Ls Ad K I Bl X class) (bound a c d j e p u f g x w m n m1 n1 set))
			(str (given-means 1) #" -> E. w ((blt_four V I w /\ (pNat w /\ paLT w " max32 #")) /\ " (far "w" "X") ")")
			(let ((x-is (same-x (on 'anr 'anl 'anl) (on 'anl 'anr 'anr))))
				`(Lmpd (Lsyl (!! blr_meansFar x w) ,(on 'anr 'anl)) (!! opsElim x (!! eximd w (exp (iand
					(iand (Lmpd ,(on 'anr 'anl 'anr) (Lsyl ,back ,(at-end (on 'anl 'anl)))) (Lsyl (!! blr_numberFour a c d e) ,(on 'anr 'anl 'anr)))
					(mpbid (oreqd (Teqeqd ,same ,x-is) (Teqeqd ,same (Lsyl Taddeq1 ,x-is))) ,(on 'anr 'anr)))))))))

		# --The address of what is written
		(theorem F blr_hereRem ((O I W Ad class) (bound q set))
			#"((pNat O /\ pNat I) /\ (pNat W /\ pNat Ad)) /\ (paRem (pAdd O W) (pow2 u40) Ad /\ yb_bits u40 (pAdd Ad I)) -> paRem (pAdd (pAdd O I) W) (pow2 u40) (pAdd Ad I)"
			(let* ((g '(Lsyl anl anl)) (nq '(Lsyl indNatCv (Lsyl anl anr))) (z (pth g 'anr 'anr 'anr)))
				(named `(Lmpd ,(on 'anr 'anl 'anr) (!! opsElim q (exp (Lsyl blm_rem (iand (iand (iand (Lsyl indNatCv ,(on 'anr 'anl)) ,(on 'anl 'anr 'anr 'anr 'anl)) ,(on 'anl 'anr 'anr 'anr 'anr))
					(Lsyl blt_hereSum (iand (iand (iand (sylc pMulNat (Lsyl indNatCv ,(on 'anr 'anl)) (La1i word_powNat)) ,(on 'anl 'anl 'anl 'anl)) (iand ,(on 'anl 'anl 'anl 'anr) ,(on 'anl 'anl 'anr))) ,(on 'anr 'anr)))))))))))
))
