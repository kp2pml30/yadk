# What the loops of a collection leave as it was, and which places can be read all the time
(define-library (backend collector proof outside)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof spans) F) backend/collector/proof/spans:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/outside"))
		(import-unit F backend/collector/proof/spans:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define zero `(La1i ,(bkM-nat 0)))
		(define alike '(La1i Lbiid))
		(define (uses names p body) `(Lmpd ,p ,(elim names body)))

		# --Outside of the halves and the window
		(define kept #"cgm_kept W V O P T E D N")
		(theorem F cgu_keptAt ((W V O P T E D N class) (bound i b set))
			(str kept #" -> cgm_out O P T E i /\ ~ seq_win D N i -> (bytes_at V i b <-> bytes_at W i b)") (named (inst '(i b))))
		(theorem F pub cgu_keptSelf ((W O P T E D N class)) #"cgm_kept W W O P T E D N" (named `(!! ax_gen i (!! ax_gen b ,alike))))
		(theorem F pub cgu_keptThen ((W V U O P T E D N class)) (str kept #" /\ cgm_kept V U O P T E D N -> cgm_kept W U O P T E D N")
			(named (all '(i b) `(exp (bitrd ,(mps '(!! cgu_keptAt i b) 'anlr 'anr) ,(mps '(!! cgu_keptAt i b) 'anll 'anr))))))
		(theorem F cgu_noWin_ ((I class)) #"pNat I -> ~ paLT I (pAdd mz mz)" (proof (by lia)))
		(theorem F cgu_noWin ((i set)) #"T. -> ~ seq_win mz mz i"
			(let ((at-i `(Lsyl cgr_winNat (iand ,zero anr)))) `(casesda (sylc absurd (Lsyl cgu_noWin_ ,(fst at-i)) ,(pth at-i 'anr 'anr)) anr)))
		(theorem F pub cgu_keptWide ((W V O P T E D N class)) (str "cgm_kept W V O P T E mz mz -> " kept)
			(named (all '(i b) `(exp ,(mps '(!! cgu_keptAt i b) 'anl '(iand anrl (La1i (ax_mp tru cgu_noWin))))))))
		(theorem F pub cgu_keptStores ((W V O P T E D N Q K X W2 V2 class))
			(str kept #" /\ (mem_raw_storeRel W Q K X W2 /\ mem_raw_storeRel V Q K X V2) -> cgm_kept W2 V2 O P T E D N")
			(let ((as (λ (st) `(bitrd (Lsyl cgc_atC ,(pth 'anl 'anr st 'anr 'anr)) (La1i (!! seq_writeAt j))))))
				(named (all '(i b) `(exp (bitrd (bitrd ,(as 'anr) (oreqd ,alike (aneqd ,alike ,(mps '(!! cgu_keptAt i b) 'anll 'anr)))) (Lsyl bicom ,(as 'anl))))))))

		# --Windows with the same octets
		(def F local cgu_same ((V W Q K class) (dummy i b set)) wff #"A. i A. b (seq_win Q K i -> (bytes_at V i b <-> bytes_at W i b))")
		(theorem F cgu_sameAt ((V W Q K class) (bound i b set)) #"cgu_same V W Q K -> seq_win Q K i -> (bytes_at V i b <-> bytes_at W i b)" (named (inst '(i b))))
		(theorem F cgu_sameSym ((V W Q K class)) #"cgu_same V W Q K -> cgu_same W V Q K" (named (all '(i b) `(exp (Lsyl bicom ,(mps '(!! cgu_sameAt i b) 'anl 'anr))))))
		(theorem F cgu_winIn ((Q K class) (bound i j set)) #"word_below K i /\ pAdd Q i = j -> seq_win Q K j" (named '(!! iex i)))
		(theorem F cgu_sameIn ((V W Q K class) (bound i j b set))
			#"cgu_same V W Q K /\ word_below K i -> E. j (pAdd Q i = j /\ bytes_at V j b) -> E. j (pAdd Q i = j /\ bytes_at W j b)"
			`(!! eximd j (exp (iand anrl (mpbid ,(mps '(!! cgu_sameAt j b) 'anll '(Lsyl (!! cgu_winIn i j) (iand anlr anrl))) anrr)))))
		(theorem F cgu_sameTo ((V W Q K class) (bound i j b set))
			#"cgu_same V W Q K -> word_below K i /\ E. j (pAdd Q i = j /\ bytes_at V j b) -> word_below K i /\ E. j (pAdd Q i = j /\ bytes_at W j b)"
			'(exp (iand anrl (Lmpd anrr (Lsyl (!! cgu_sameIn i j b) (iand anl anrl))))))
		(theorem F cgu_sliceSame ((V W Q K class)) #"cgu_same V W Q K -> bytes_slice V Q K = bytes_slice W Q K"
			(named `(!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (ibid (!! cgu_sameTo i j b) (Lsyl (!! cgu_sameTo i j b) cgu_sameSym))))))))
		(define slices #"bytes_slice V Q K = bytes_slice W Q K -> ")
		(theorem F cgu_readC ((V W Q K class)) (str slices "(mem_raw_readable V Q K <-> mem_raw_readable W Q K)") (named (congr 'congr_bytes_seq 'Lid same)))
		(theorem F cgu_loadC ((V W Q K X class)) (str slices "(mem_raw_loadRel V Q K X <-> mem_raw_loadRel W Q K X)")
			(named `(aneqd (aneqd ,alike cgu_readC) (aneqd ,alike (Lsyl Teqeq1 Lid)))))

		# --A window next to a half, or to another window
		(define at-i #"(pNat I /\ (~ paLT I Q /\ paLT I (pAdd Q K)))")
		(theorem F cgu_apart ((Q K A B I class))
			(str #"(((pNat Q /\ pNat K) /\ (pNat A /\ pNat B)) /\ (~ paLT Q B \/ ~ paLT A (pAdd Q K))) /\ " at-i #" -> ~ (~ paLT I A /\ paLT I B)")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (nats (λ (d . path) (apply g (append (list d 'anl 'anl) path)))) (i (λ (d . path) (apply g (append (list d 'anr) path)))))
				`(casesda (Lmpd ,(g 1 'anl 'anr) (eord
						(exp (sylc absurd (Lsyl cgm_le (iand (iand (iand ,(nats 2 'anr 'anr) ,(nats 2 'anl 'anl)) ,(i 2 'anl)) (iand anr ,(i 2 'anr 'anl)))) ,(snd (at 2 1))))
						(exp (sylc absurd (Lsyl cgm_le (iand (iand (iand (sylc pAddNat ,(nats 2 'anl 'anl) ,(nats 2 'anl 'anr)) ,(nats 2 'anr 'anl)) ,(i 2 'anl)) (iand anr ,(fst (at 2 1))))) ,(i 2 'anr 'anr)))))
					anr)))
		(define halves #"((pNat O /\ pNat P) /\ (pNat T /\ pNat E))")
		(define far (str #"((" halves #" /\ (pNat D /\ pNat N)) /\ (pNat Q /\ pNat K)) /\ ((cgc_off Q K O P /\ cgc_off Q K T E) /\ obl_clear D N Q K)"))
		(theorem F cgu_outOf ((O P T E D N Q K class) (i set)) (str "(" far #") /\ seq_win Q K i -> cgm_out O P T E i /\ ~ seq_win D N i")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (q (λ (d) (g d 'anl 'anr))) (in (λ (d) `(Lsyl cgr_winNat (iand ,(fst (q d)) ,(if (= d 1) 'anr '(Lsyl anr anl))))))
					(half (λ (n o) `(Lsyl cgu_apart (iand (iand (iand ,(q 1) ,(g 1 'anl 'anl 'anl n)) ,(g 1 'anr 'anl o)) ,(in 1)))))
					(window (λ (d) (g d 'anl 'anl 'anr))))
				`(iand (iand ,(half 'anl 'anl) ,(half 'anr 'anr))
					(casesda (sylc absurd
						(Lsyl cgu_apart (iand (iand (iand ,(q 2) (iand ,(fst (window 2)) (sylc pAddNat ,(fst (window 2)) ,(snd (window 2))))) ,(g 2 'anr 'anr)) ,(in 2)))
						(Lsyl anr (Lsyl cgr_winNat (iand ,(fst (window 2)) anr)))) anr))))
		(theorem F cgu_keptSame ((W V O P T E D N Q K class)) (str kept #" /\ (" far ") -> cgu_same V W Q K")
			(named (all '(i b) `(exp ,(mps '(!! cgu_keptAt i b) 'anll '(Lsyl cgu_outOf (iand anlr anr)))))))
		(theorem F pub cgu_keptWord ((W V O P T E D N Q X class))
			(str "(" kept #" /\ (" halves #" /\ (pNat D /\ pNat N))) /\ (pNat Q /\ ((cgc_off Q u8 O P /\ cgc_off Q u8 T E) /\ obl_clear D N Q u8)) -> cgc_word W Q X -> cgc_word V Q X")
			`(bi2d (Lsyl cgu_loadC (Lsyl cgu_sliceSame (Lsyl cgu_keptSame (iand anll (iand (iand anlr (iand anrl ,eight)) anrr)))))))

		# --The roots
		(theorem F cgu_clear0_ ((Q class)) #"pNat Q -> ~ paLT Q (pAdd mz mz)" (proof (by lia)))
		(define roots #"((pNat R /\ cgc_fills Z R) /\ obl_within D (pAdd (pMul u8 R) u8) B u10000)")
		(theorem F pub cgu_keptSent ((W V L F B O P T E D Z R class))
			(str #"(cgm_kept W V O P T E mz mz /\ cgm_sides B O P T E) /\ " roots " -> cgc_sent W L F D Z R -> cgc_sent V L F D Z R")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (sides (λ path (apply g (append '(2 anl anr) path)))) (n-r (g 2 'anr 'anl 'anl))
					(page `(Lsyl cgm_slotPage (iand (iand ,(g 2 'anr 'anr) (iand ,n-r ,(sides 'anl 'anl 'anl))) ,(mps '(!! cgs_fillsBelow i x) (g 2 'anr 'anl 'anr) 'anrl)))) (nq `(Lsyl anl (Lsyl anl ,page))))
				(named `(exp ,(all '(i x) `(exp (Lmpd ,(mps (inst '(i x)) 'anlr 'anr) (!! eximd y (anim2d ,(mps 'cgu_keptWord
					`(iand (iand ,(g 2 'anl 'anl) (iand (iand ,(sides 'anl 'anl 'anr) ,(sides 'anl 'anr)) (iand ,zero ,zero)))
						(iand ,nq (iand ,(mps 'cgm_pageOff (sides) page) (orld (Lsyl cgu_clear0_ ,nq)))))))))))))))

		# --Places that can be read
		(def F cgu_held ((T G U class) (dummy m set)) wff #"E. m (mem_raw_readable U T m /\ pAdd T m = G)")
		(theorem F cgu_heldE ((T G U class) (bound m set)) #"cgu_held T G U -> E. m (mem_raw_readable U T m /\ pAdd T m = G)" 'Lid)
		(theorem F pub cgu_heldKeep ((T G U X K Y W class)) #"cgu_held T G U /\ (pNat X /\ mem_raw_storeRel U X K Y W) -> cgu_held T G W"
			(named `(Lmpd anl (!! eximd m (anim1d ,(mps 'abp_readKeep 'anrl 'anrr))))))
		(theorem F cgu_apartSame ((V M X Q K class)) #"obl_split V M X /\ obl_apart M Q K -> cgu_same V X Q K"
			(named (all '(i b) `(exp (bitrd (Lsyl anl (Lsyl (!! obl_at i b) anll)) (ibid
				(eord (exp (sylc absurd (Lsyl ,(mps '(!! obl_apartAt i b) 'anlr 'anr) anl) (Lsyl (!! iex b) anr))) (exp anr)) (La1i orr)))))))
		(theorem F cgu_notSelf ((T class)) #"pNat T -> ~ paLT T T" (proof (by lia)))
		(theorem F cgu_heldEnd1 ((T G N M U W V X class) (bound m set))
			#"((obl_split U M W /\ mem_raw_readable W T N) /\ (pNat T /\ ~ paLT (pAdd T N) G)) /\ (obl_split V M X /\ cgu_held T G V) -> cgu_held T G X"
			(let* ((g (λ path (apply pth (cons (up 1) path)))) (n-t (g 'anl 'anr 'anl)) (n-m `(Lsyl bytes_nat ,(fst (at 1 1))))
					(old (mps 'abp_winRead n-t n-t n-m `(Lsyl cgu_notSelf ,n-t) `(mpbird (noteqd (Lsyl ordLtCongR ,(snd (at 1 1)))) ,(g 'anl 'anr 'anr)) (g 'anl 'anl 'anr)))
					(apart (mps 'obl_winIn `(iand (Lsyl obl_splitSym ,(g 'anl 'anl 'anl)) ,n-t) old)))
				(uses '(m) '(Lsyl (!! cgu_heldE m) (Lsyl anr anr)) `(Lsyl (!! iex m) (iand
					(mpbid (Lsyl cgu_readC (Lsyl cgu_sliceSame (Lsyl cgu_apartSame (iand ,(g 'anr 'anl) ,apart)))) ,(fst (at 1 1))) ,(snd (at 1 1)))))))
		(theorem F pub cgu_heldEnd ((T G N M U W V X class))
			#"((obl_split U M W /\ mem_raw_readable W T N) /\ (pNat T /\ ~ paLT (pAdd T N) G)) /\ (obl_split V M X /\ cgu_held T G V) -> cgu_held T G X" (named 'cgu_heldEnd1))

		(theorem F pub cgu_heldStart ((T G N U M W K class))
			#"((obl_split U M W /\ mem_raw_readable W T N) /\ (pNat T /\ ~ paLT (pAdd T N) G)) /\ (pNat K /\ pAdd T K = G) -> cgu_held T G U"
			(let ((n-t (pth 'anl 'anr 'anl)))
				(named `(!! opsUseNat m (Lsyl anl anr) ,(let* ((g (λ path (apply pth (cons 'anl path)))) (is `(mEqTrd (Lsyl Taddeq2 (Lsyl anr anr)) ,(g 'anr 'anr))))
					`(Lsyl (!! iex m) (iand ,(mps 'obl_readable `(iand (Lsyl obl_splitSym ,(g 'anl 'anl 'anl)) ,(g 'anl 'anr 'anl))
						(mps 'abp_winRead (g 'anl 'anr 'anl) (g 'anl 'anr 'anl) '(Lsyl indNatCv (Lsyl anl anr)) `(Lsyl cgu_notSelf ,(g 'anl 'anr 'anl))
							`(mpbird (noteqd (Lsyl ordLtCongR ,is)) ,(g 'anl 'anr 'anr)) (g 'anl 'anl 'anr))) ,is)))))))
		(theorem F pub cgu_heldWord ((T G U Q class)) #"cgu_held T G U /\ (pNat T /\ ((pNat Q /\ ~ paLT Q T) /\ ~ paLT G (pAdd Q u8))) -> mem_raw_readable U Q u8"
			(named `(Lmpd anl (!! opsElim m (exp ,(mps 'abp_winRead (pth 'anl 'anr 'anl) (pth 'anl 'anr 'anr 'anl 'anl) eight (pth 'anl 'anr 'anr 'anl 'anr)
				`(mpbird (noteqd (Lsyl word_ltCongL (Lsyl anr anr))) ,(pth 'anl 'anr 'anr 'anr)) '(Lsyl anl anr)))))))

		# --The page
		(define page-size `(La1i ,(bkM-nat #x10000)))
		(theorem F pub cgu_heldPage ((B U class)) #"cgu_held B (pAdd B u10000) U /\ pNat B -> mem_raw_readable U B u10000"
			(named `(Lmpd anl (!! opsElim m (exp ,(mps 'abp_winRead 'anlr 'anlr page-size '(Lsyl cgu_notSelf anlr)
				`(mpbird (noteqd (Lsyl word_ltCongL (Lsyl anr anr))) (Lsyl cgu_notSelf (sylc pAddNat anlr ,page-size))) '(Lsyl anl anr)))))))
		(theorem F pub cgu_keptPage ((W V B O P T E class)) #"cgm_kept W V O P T E mz mz /\ cgm_sides B O P T E -> mem_raw_readable W B u10000 -> mem_raw_readable V B u10000"
			(let* ((nats (λ path (apply pth (append '(anr anl) path)))) (b-nat (nats 'anl 'anl)) (next (λ (s) (pth 'anr 'anr 'anl 'anr s))))
				`(bi2d (Lsyl cgu_readC (Lsyl cgu_sliceSame (Lsyl cgu_keptSame (iand anl (iand
					(iand (iand (iand ,(nats 'anl 'anr) ,(nats 'anr)) (iand ,zero ,zero)) (iand ,b-nat ,page-size))
					(iand (iand (orrd ,(next 'anl)) (orrd ,(next 'anr))) (orld (Lsyl cgu_clear0_ ,b-nat)))))))))))

		# --Tuples whose output has such places
		(def F cgu_tuples ((V T G class) (dummy u r set)) class #"relationClass u r (pr u r e. V /\ cgu_held T G u)")
		(define F (congr-lemmas F '((cgu_held 3 #t))))
		(define of-v #"(pr U K e. V /\ cgu_held T G U)")
		(theorem F cgu_tupleC ((V T G U K class) (a r set)) (str #"a = U /\ r = K -> ((pr a r e. V /\ cgu_held T G a) <-> " of-v ")") (proof (by congr)))
		(theorem F cgu_tupleE1 ((V T G U K class) (bound a r set) (hU #"xSet U") (hK #"xSet K")) (str "pr U K e. cgu_tuples V T G -> " of-v)
			'(Lsyl (!! eex a (!! eex r (mpbid (Lsyl cgu_tupleC anl) anr))) (!! xRelE a r hU hK)))
		(theorem F pub cgu_tupleE ((V T G U K class) (hU #"xSet U") (hK #"xSet K")) (str "pr U K e. cgu_tuples V T G -> " of-v) (named '(!! cgu_tupleE1 a r hU hK)))
		(theorem F cgu_tupleI1 ((V T G U K class) (bound a r set) (hU #"xSet U") (hK #"xSet K")) (str of-v " -> pr U K e. cgu_tuples V T G")
			'(Lsyl (!! xRelI a r hU hK) (!! xPut a hU (!! xPut r hK (iand (iand anlr anr) (mpbird (Lsyl cgu_tupleC (iand anlr anr)) anll))))))
		(theorem F pub cgu_tupleI ((V T G U K class) (hU #"xSet U") (hK #"xSet K")) (str of-v " -> pr U K e. cgu_tuples V T G") (named '(!! cgu_tupleI1 a r hU hK)))
		(define (exims names p) (foldr (λ (x p) `(!! eximd ,x ,p)) `(exp ,p) names))

		# --The loop that clears
		(define clearing "cgm_clearing M W L C A I O P T G E")
		(theorem F cgu_blankE ((O P w x n class) (bound j l set))
			#"cgm_blank O P w x n -> E. j (obl_space w O j /\ pAdd O j = x) /\ (pAdd x (pMul u8 n) = P /\ E. l (mem_raw_readable w O l /\ pAdd O l = P))" 'Lid)
		(theorem F cgu_clearAtNat1 ((M W L C A I O P T G E u x n class) (bound w j l k set)) "cgm_clearAt M W L C A I O P T G E u x n -> pNat x"
			`(!! eex w (Lsyl (!! eex j (mpbid (Lsyl obl_natC anr) (sylc pAddNat ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)))) (Lsyl anl (Lsyl (!! cgu_blankE j l) anr)))))
		(theorem F cgu_clearAtNat ((M W L C A I O P T G E u x n class)) "cgm_clearAt M W L C A I O P T G E u x n -> pNat x" (named 'cgu_clearAtNat1))
		(theorem F cgu_clearNat ((M W L C A I O P T G E K class) (u x set) (bound n set) (hK #"xSet K")) (str "pr u (pr x K) e. " clearing " -> pNat x")
			(named '(Lsyl (!! eex n (Lsyl cgu_clearAtNat anr)) (bi1i (!! cgm_clearIn n hK)))))
		(theorem F pub cgu_clearTurns ((M W L C A I O P E T G H J X1 class)) (str "cgr_clearTurns X1 (" clearing ") -> cgr_clearTurns X1 (cgu_tuples (" clearing ") H J)")
			(let* ((tuple `(Lsyl (cgu_tupleE ,V (xSetP ,V (obl_msSetC ,V))) anrr)) (turn (mps (inst '(u x n)) 'anl `(iand anrl ,(fst tuple))))
					(nx `(Lsyl (cgu_clearNat (obl_msSetC ,V)) ,(fst tuple))))
				(named (all '(u x n) `(exp (iand ,(fst turn) (Lmpd ,(snd turn) ,(exims '(v z) `(iand anrl (Lsyl (cgu_tupleI ,V ,(pS V V))
					(iand anrr (Lsyl cgu_heldKeep (iand (Lsyl ,(snd tuple) anl) (iand (Lsyl ,nx anl) ,(pth 'anr 'anl 'anl)))))))))))))))

		# --The loop over the slots: each case of a round, with the numbers `s` and `y`
		(define sweeping "cgm_sweeping M W L C2 A I B O P T E X Y S J V N H Q D R K Z")
		(theorem F cgu_sweepAtNat ((M W L C A I B O P T E X Y S J V N H Q D R K Z u s x y n class) (bound w f j k set))
			#"pNat D /\ cgm_sweepAt M W L C A I B O P T E X Y S J V N H Q D R K Z u s x y n -> pNat s /\ pNat y"
			(uses '(w f j) 'anr `(iand (Lsyl anl (Lsyl anl (Lsyl (!! cgm_free k) (Lsyl (!! cgi_free k) ,(pth 'anr 'anl 'anl 'anr 'anl)))))
				(mpbid (Lsyl obl_natC ,(pth 'anr 'anr 'anr 'anl 'anr)) (sylc pAddNat anll (sylc pMulNat ,eight ,(pth 'anr 'anr 'anl 'anr)))))))
		(theorem F cgu_sweepAtNats ((M W L C A I B O P T E X Y S J V N H Q D R K Z u s x y n class))
			#"pNat D /\ cgm_sweepAt M W L C A I B O P T E X Y S J V N H Q D R K Z u s x y n -> pNat s /\ pNat y" (named 'cgu_sweepAtNat))
		(theorem F cgu_sweepNat ((M W L C2 A I B O P T E X Y S J V N H Q D R U Z K class) (u s x y set) (bound n set) (hK #"xSet K"))
			#"pNat D /\ pr u (pr s (pr x (pr y K))) e. cgm_sweeping M W L C2 A I B O P T E X Y S J V N H Q D R U Z -> pNat s /\ pNat y"
			`(Lmpd (Lsyl (bi1i (!! cgm_sweepIn n hK)) anr) (!! opsElim n (exp (Lsyl cgu_sweepAtNats (iand anll anrr))))))
		(define given #" /\ (cgu_held T G u /\ (pNat s /\ pNat y))")
		(define (n-s d) (pth (up d) 'anr 'anr 'anl))
		(define (n-y d) (pth (up d) 'anr 'anr 'anr))
		(define fact (λ path (apply pth (cons 'anrl path))))
		# a case NAME of the names NAMES. STORES has the stores of a round, each as the proofs that its place is a number and of it
		(define (keeps into out names stores)
			`(Lsyl (!! ,into ,@names) (Lmpd (Lsyl (!! ,out ,@names) anl) ,(exims names `(iand anrl (Lsyl (cgu_tupleI ,V ,(pS V V V V))
				(iand anrr ,(fold (λ (h st) `(Lsyl cgu_heldKeep (iand ,h (iand ,(car st) ,(cdr st))))) (pth (up 1) 'anr 'anl) stores))))))))
		(define (low v) (str #"E. w E. v E. z E. t ((mem_raw_loadRel u x u8 w /\ (paLT w (natv C) /\ cgr_put u x y w v z t)) /\ pr v (pr s (pr z (pr t n))) e. " v ")"))
		(theorem F cgu_lowE ((V C class) (u s x y n set) (bound w v z t set)) (str "cgr_low V C u s x y n -> " (low "V")) 'Lid)
		(theorem F cgu_lowI ((V C class) (u s x y n set) (bound w v z t set)) (str (low "V") " -> cgr_low V C u s x y n") 'Lid)
		(theorem F cgu_low ((V C T G class) (u s x y n set) (bound w v z t set)) (str "cgr_low V C u s x y n" given " -> cgr_low (cgu_tuples V T G) C u s x y n")
			(keeps 'cgu_lowI 'cgu_lowE '(w v z t) (list (cons (n-y 1) (fact 'anr 'anr 'anl)))))
		(define (old v) (str #"E. w E. q E. h E. v E. z E. t ((mem_raw_loadRel u x u8 w /\ ((~ paLT w (natv C) /\ (cgr_diff w u8 q /\ mem_raw_loadRel u q u8 h)) /\ "
			#"(paLT h u8000000000000000 /\ cgr_put u x y h v z t))) /\ pr v (pr s (pr z (pr t n))) e. " v ")"))
		(theorem F cgu_oldE ((V C class) (u s x y n set) (bound w q h v z t set)) (str "cgr_old V C u s x y n -> " (old "V")) 'Lid)
		(theorem F cgu_oldI ((V C class) (u s x y n set) (bound w q h v z t set)) (str (old "V") " -> cgr_old V C u s x y n") 'Lid)
		(theorem F cgu_old ((V C T G class) (u s x y n set) (bound w q h v z t set)) (str "cgr_old V C u s x y n" given " -> cgr_old (cgu_tuples V T G) C u s x y n")
			(keeps 'cgu_oldI 'cgu_oldE '(w q h v z t) (list (cons (n-y 1) (fact 'anr 'anr 'anr 'anl)))))
		(define (new v) (str #"E. w E. q E. h E. a E. b E. c E. d E. e E. f E. g E. i E. j E. k E. l E. m E. o E. r E. v E. z E. t ((mem_raw_loadRel u x u8 w /\ "
			#"((~ paLT w (natv C) /\ (cgr_diff w u8 q /\ mem_raw_loadRel u q u8 h)) /\ (~ paLT h u8000000000000000 /\ "
			#"(((mem_raw_storeRel u s u8 w m /\ (cgr_sum s u8 a /\ mem_raw_storeRel m a u8 h o)) /\ cgr_counts h b c d e f g i j) /\ "
			#"(((cgr_sum a d k /\ mem_raw_storeRel o q u8 k r) /\ cgr_sum k j l) /\ cgr_put r x y k v z t))))) /\ pr v (pr l (pr z (pr t n))) e. " v ")"))
		(define new-names '(w q h a b c d e f g i j k l m o r v z t))
		(theorem F cgu_newE ((V C class) (u s x y n set) (bound w q h a b c d e f g i j k l m o r v z t set)) (str "cgr_new V C u s x y n -> " (new "V")) 'Lid)
		(theorem F cgu_newI ((V C class) (u s x y n set) (bound w q h a b c d e f g i j k l m o r v z t set)) (str (new "V") " -> cgr_new V C u s x y n") 'Lid)
		(theorem F cgu_new ((V C T G class) (u s x y n set) (bound w q h a b c d e f g i j k l m o r v z t set))
			(str "cgr_new V C u s x y n" given " -> cgr_new (cgu_tuples V T G) C u s x y n")
			(let ((part (λ path (apply fact (append '(anr anr anr) path)))) (bits-nat (λ (p) (pth p 'anr 'anl))))
				(keeps 'cgu_newI 'cgu_newE new-names (list
					(cons (n-s 1) (part 'anl 'anl 'anl))
					(cons (bits-nat (part 'anl 'anl 'anr 'anl 'anr)) (part 'anl 'anl 'anr 'anr))
					(cons (bits-nat (fact 'anr 'anl 'anr 'anl 'anr 'anr)) (part 'anr 'anl 'anl 'anr))
					(cons (n-y 1) (part 'anr 'anr 'anl))))))
		(define turns #"~ x = X7 /\ (cgr_low W0 C u s x y n \/ (cgr_old W0 C u s x y n \/ cgr_new W0 C u s x y n))")
		(theorem F cgu_turnsAt ((C X7 W0 class) (bound u s x y n set)) (str #"cgr_slotsTurns C X7 W0 -> pNat n /\ pr u (pr s (pr x (pr y (ms n)))) e. W0 -> " turns)
			(named (inst '(u s x y n))))
		(define slots-given (str #"pNat D /\ cgr_slotsTurns C X7 (" sweeping ")"))
		(define slots-goal (str "cgr_slotsTurns C X7 (cgu_tuples (" sweeping ") G1 G2)"))
		(theorem F cgu_turnsOf ((C X7 W0 class) (bound u s x y n set))
			(str #"A. u A. s A. x A. y A. n (pNat n /\ pr u (pr s (pr x (pr y (ms n)))) e. W0 -> " turns ") -> cgr_slotsTurns C X7 W0") 'Lid)
		(theorem F cgu_slotsTurns1 ((M W L C2 A I B O P T E X Y S J V N H Q D R K Z C X7 G1 G2 class)
				(bound u s x y n n1 w q h a b c d e f g i j k l m o r v z t set)) (str slots-given " -> " slots-goal)
			(let* ((set-k (pS V V V `(obl_msSetC ,V))) (tuple `(Lsyl (cgu_tupleE ,V ,set-k) anrr)) (turn (mps '(!! cgu_turnsAt u s x y n) 'anlr `(iand anrl ,(fst tuple))))
					(facts `(iand ,(snd tuple) (Lsyl (!! cgu_sweepNat n1 (obl_msSetC ,V)) (iand anll ,(fst tuple)))))
					(kind (λ (lemma d) `(Lsyl ,lemma (iand anr (Lsyl ,facts ,(up d)))))))
				`(Lsyl (!! cgu_turnsOf u s x y n) ,(all '(u s x y n) `(exp (iand ,(fst turn) (Lmpd ,(snd turn) (eord
					(exp (orld ,(kind '(!! cgu_low w v z t) 1)))
					(exp (orrd (Lmpd anr (eord
						(exp (orld ,(kind '(!! cgu_old w q h v z t) 2)))
						(exp (orrd ,(kind `(!! cgu_new ,@new-names) 2)))))))))))))))
		(theorem F pub cgu_slotsTurns ((M W L C2 A I B O P T E X Y S J V N H Q D R K Z C X7 G1 G2 class)) (str slots-given " -> " slots-goal)
			`(!! cgu_slotsTurns1 u s x y n n1 ,@new-names))
		))
