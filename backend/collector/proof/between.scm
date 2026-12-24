# A round of the scan between its loops, and the end of the scan: what is as before the collection, and what a store there keeps
(define-library (backend collector proof between)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof spans) F) backend/collector/proof/spans:)
		(prefix (only (backend collector proof scan) F) backend/collector/proof/scan:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/between"))
		(import-unit F backend/collector/proof/spans:F)
		(import-unit F backend/collector/proof/scan:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define page `(La1i ,(bkM-nat 65536)))

		# --A window outside of both halves
		(theorem F cgy_behind_ ((Q L P J class) (i set)) #"((pNat Q /\ pNat P) /\ (word_below L i /\ pAdd Q i = J)) /\ ~ paLT Q P -> ~ paLT J P" (proof (by lia :cert ((2 1) (0 1)))))
		(theorem F cgy_before_ ((Q L O J class) (i set)) #"(((pNat Q /\ pNat L) /\ pNat O) /\ (word_below L i /\ pAdd Q i = J)) /\ ~ paLT O (pAdd Q L) -> paLT J O" (proof (by lia :cert ((0 -1) (2 1) (1 1)))))
		(theorem F cgy_outOf ((Q L O P J class) (i set))
			#"(((pNat Q /\ pNat L) /\ (pNat O /\ pNat P)) /\ cgc_off Q L O P) /\ (word_below L i /\ pAdd Q i = J) -> ~ (~ paLT J O /\ paLT J P)"
			(let ((nats (λ path (apply pth (append '(anl anl anl) path)))))
				`(Lmpd (Lsyl anr anl) (eord
					(exp (Lsyl (con3 anr) (Lsyl cgy_behind_ (iand (iand (iand ,(nats 'anl 'anl) ,(nats 'anr 'anr)) (Lsyl anr anl)) anr))))
					(exp (Lsyl (con3 anl) (Lsyl notnot1 (Lsyl cgy_before_ (iand (iand (iand ,(nats 'anl) ,(nats 'anr 'anl)) (Lsyl anr anl)) anr)))))))))
		(theorem F cgy_noWin ((A class) (i set)) #"~ seq_win A mz i" (named '(!! nexi j (mt anl bytes_noZeroIndex))))
		(define half-nats #"((pNat O /\ pNat P) /\ (pNat T /\ pNat E))")
		(define clear-of (str "((pNat Q /\\ pNat L) /\\ " half-nats #") /\ (cgc_off Q L O P /\ cgc_off Q L T E)"))
		(theorem F cgy_farOut ((Q L O P T E class) (i j set)) (str "(" clear-of #") /\ (word_below L i /\ pAdd Q i = j) -> cgm_out O P T E j /\ ~ seq_win mz mz j")
			(let ((half (λ (s) `(Lsyl cgy_outOf (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr s)) ,(pth 'anl 'anr s)) anr)))))
				(named `(iand (iand ,(half 'anl) ,(half 'anr)) (La1i cgy_noWin)))))
		(theorem F cgy_keptAt ((W U O P T E D N class) (bound j b set))
			#"cgm_kept W U O P T E D N -> cgm_out O P T E j /\ ~ seq_win D N j -> (bytes_at U j b <-> bytes_at W j b)" (named (inst '(j b))))
		(define kept #"cgm_kept W U O P T E mz mz")
		(theorem F cgy_sliceAt ((W U O P T E Q L class) (i set) (bound b q j set))
			(str "(" kept " /\\ (" clear-of #")) -> (bytes_at (bytes_slice U Q L) i b <-> bytes_at (bytes_slice W Q L) i b)")
			`(seq_guardIff (La1i (Lsyl anl (bi1i (!! bytes_sliceAt q)))) (La1i (Lsyl anl (bi1i (!! bytes_sliceAt q))))
				(exp (!! opsUseNat j (sylc pAddNat ,(pth 'anl 'anr 'anl 'anl 'anl) (word_belowNat anr))
					(bitrd (abp_ix anlr (opsSym anrr)) (bitrd
						,(mps '(!! cgy_keptAt j b) (pth 'anl 'anl 'anl) `(Lsyl cgy_farOut (iand ,(pth 'anl 'anl 'anr) (iand anlr (opsSym anrr)))))
						(Lsyl bicom (abp_ix anlr (opsSym anrr)))))))))
		(theorem F cgy_slice ((W U O P T E Q L class)) (str kept " /\\ (" clear-of ") -> bytes_slice U Q L = bytes_slice W Q L")
			(named '(!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (bitrd (La1i (bicom (!! bytes_sliceAt j))) (bitrd (!! cgy_sliceAt b q k) (La1i (!! bytes_sliceAt j))))))))))
		(theorem F cgy_word ((W U O P T E Q X class))
			(str kept #" /\ ((pNat Q /\ " half-nats #") /\ (cgc_off Q u8 O P /\ cgc_off Q u8 T E)) -> cgc_word W Q X -> cgc_word U Q X")
			(let ((slice `(Lsyl (Lsyl cgy_slice (iand anl (iand (iand (iand ,(pth 'anr 'anl 'anl) ,eight) ,(pth 'anr 'anl 'anr)) (Lsyl anr anr)))) anl)))
				(named `(exp (iand (iand ,(pth 'anr 'anl 'anl) (mpbird ,(congr 'congr_bytes_seq slice same) ,(pth 'anr 'anl 'anr)))
					(iand ,(pth 'anr 'anr 'anl) (mEqTrd ,slice ,(pth 'anr 'anr 'anr))))))))

		# --The same store to both
		(theorem F cgy_writeBoth ((U W A X K class) (i b set))
			#"(bytes_at U i b <-> bytes_at W i b) -> (bytes_at (seq_write U A X K) i b <-> bytes_at (seq_write W A X K) i b)"
			(named '(bitrd (La1i (!! seq_writeAt j)) (bitrd (oreq2d (aneq2d Lid)) (La1i (bicom (!! seq_writeAt j)))))))
		(theorem F cgy_keptBoth ((W U O P T E D N Q X W2 U2 class))
			#"cgm_kept W U O P T E D N /\ (mem_raw_storeRel W Q u8 X W2 /\ mem_raw_storeRel U Q u8 X U2) -> cgm_kept W2 U2 O P T E D N"
			(named (all '(i b) `(exp (bitrd (Lsyl cgc_atC ,(pth 'anl 'anr 'anr 'anr 'anr)) (bitrd
				(Lsyl cgy_writeBoth ,(mps '(!! cgy_keptAt i b) 'anll 'anr)) (Lsyl bicom (Lsyl cgc_atC ,(pth 'anl 'anr 'anl 'anr 'anr)))))))))

		# --The end of the scan
		(define rooted #"(cgm_sides B O P T E /\ ((pNat N /\ cgc_fills V N) /\ obl_within J (pMul u8 N) B u10000))")
		(define spot #"((cgc_word W B O /\ cgc_word W Q B) /\ ((pNat Q /\ ~ paLT Q P) /\ (cgc_off Q u8 T E /\ mem_raw_storeRel W Q u8 mz W2)))")
		(define going #"cgm_going M W L C A I F O P T E X Y S G J V N u w")
		(theorem F cgy_goingE ((M W L C A I F O P T E X Y S G J V N u w class))
			(str going #" -> (obl_split u M w /\ cgm_kept W w O P T E mz mz) /\ (cgc_inv w L C A I F O P T E X Y S G /\ cgc_sent w L F J V N)") 'Lid)
		(theorem F cgy_goingI ((M W L C A I F O P T E X Y S G J V N u w class))
			(str #"(obl_split u M w /\ cgm_kept W w O P T E mz mz) /\ (cgc_inv w L C A I F O P T E X Y S G /\ cgc_sent w L F J V N) -> " going) 'Lid)
		(theorem F cgy_first_ ((B class)) #"pNat B -> (pNat B /\ pNat u8) /\ (~ paLT B B /\ ~ paLT (pAdd B u10000) (pAdd B u8))" (proof (by lia)))
		(theorem F cgy_first ((B class)) #"pNat B -> obl_within B u8 B u10000" 'cgy_first_)
		(theorem F cgy_past_ ((B O P Q J K class))
			#"(((pNat B /\ (pNat O /\ pNat P)) /\ (pNat Q /\ (pNat J /\ pNat K))) /\ (~ paLT O (pAdd B u10000) /\ ~ paLT P O)) /\ (~ paLT Q P /\ ~ paLT (pAdd B u10000) (pAdd J K)) -> ~ paLT Q (pAdd J K)"
			(proof (by lia :cert ((3 1) (0 1) (1 1) (2 1)))))
		(theorem F pub cgy_stops ((M W W2 L C A I F B O P T E X Y S G J V N Q class) (u w set) (bound v k set))
			(str "(" rooted #" /\ " spot #") /\ " going #" -> E. v E. k ((mem_raw_loadRel u Q u8 B /\ (mem_raw_loadRel u B u8 O /\ mem_raw_storeRel u Q u8 mz v)) /\ "
				#"cgm_going M W2 L C A I F O P T E X Y S G J V N v k)")
			(let* ((at-root (λ (d . path) (apply pth (append (list (up d) 'anl 'anl) path)))) (at-spot (λ (d . path) (apply pth (append (list (up d) 'anl 'anr) path)))) (go (λ (d . path) (apply pth (append (list `(Lsyl cgy_goingE (Lsyl anr ,(up d)))) path))))
					(sides (λ (d . path) (apply at-root (append (list d 'anl) path)))) (nat-b (λ (d) (sides d 'anl 'anl 'anl)))
					(halves (λ (d) `(iand ,(sides d 'anl 'anl 'anr) ,(sides d 'anl 'anr)))) (nat-q (λ (d) (at-spot d 'anr 'anl 'anl)))
					(off-q (λ (d) `(iand (orld ,(at-spot d 'anr 'anl 'anr)) ,(at-spot d 'anr 'anr 'anl))))
					(word (λ (nat off w) (mps 'cgy_word `(iand ,(go 0 'anl 'anr) (iand (iand ,nat ,(halves 0)) ,off)) w)))
					(word-q (word (nat-q 0) (off-q 0) (at-spot 0 'anl 'anr)))
					(word-b (word (nat-b 0) (mps 'cgm_pageOff (sides 0) `(Lsyl cgy_first ,(nat-b 0))) (at-spot 0 'anl 'anl)))
					(load (λ (nat w) (mps 'obl_loaded (go 0 'anl 'anl) `(iand ,nat ,w))))
					(store (at-spot 0 'anr 'anr 'anr)) (frame `(Lsyl (cgm_frameOf) (iand ,(sides 2) ,(go 2 'anr 'anl))))
					(within (λ path (apply at-root (append '(2 anr anr) path)))) (new (λ (s) (pth (at 2 2) 'anl s))))
				(named `(Lmpd (iand ,(load (nat-q 0) word-q) ,(load (nat-b 0) word-b))
					(exp (Lmpd (Lsyl ,(mps '(!! obl_stored v k) (go 0 'anl 'anl) `(iand ,(nat-q 0) ,(pth word-q 'anl 'anr)) `(iand ,(pth store 'anl 'anl) ,(pth store 'anr 'anl))) anl)
						(!! eximd v (!! eximd k (exp (iand (iand (Lsyl anl anlr) (iand (Lsyl anr anlr) ,(new 'anl)))
							(Lsyl cgy_goingI (iand (iand (Lsyl anr anr) (Lsyl cgy_keptBoth (iand ,(go 2 'anl 'anr) (iand ,(at-spot 2 'anr 'anr 'anr) ,(new 'anr))))) (iand
								,(mps 'cgc_invStore (go 2 'anr 'anl) `(iand ,(nat-q 2) (orrd ,(off-q 2))) (new 'anr))
								,(mps 'cgm_sentStore `(iand ,(go 2 'anr 'anr) ,(at-root 2 'anr 'anl 'anr))
									`(iand (iand (iand ,(within 'anl 'anl) ,(at-root 2 'anr 'anl 'anl)) ,(nat-q 2)) (orld (Lsyl cgy_past_ (iand
										(iand (iand ,(sides 2 'anl 'anl) (iand ,(nat-q 2) ,(within 'anl))) (iand ,(sides 2 'anr 'anl 'anr 'anl) ,(pth frame 'anr 'anl 'anl 'anr 'anl)))
										(iand ,(at-spot 2 'anr 'anl 'anr) ,(within 'anr 'anr))))))
									(new 'anr)))))))))))))))

		# --The run from there
		(define after "(natv (nat_add N0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))")
		(define (run-from v s) (str "cgr_ok P0 L0 R0 " after " " v " (sxd_from1 (cgr_w P (cgr_w B (cgr_w " s " (cgr_w O mz))))) b"))
		(define then (str #"A. u A. s (E. w E. f (cgm_going M W2 L C A I f O P T E s mz s s J V N u w /\ cgm_words T s) -> " (run-from "u" "s") ")"))
		# folded, so that its names can be those of the proof
		(def F local cgy_then ((P0 L0 R0 N0 M W2 L C A I B O P T E J V N b class) (dummy u s w f set)) wff then)
		(define then-is "cgy_then P0 L0 R0 N0 M W2 L C A I B O P T E J V N b")
		(theorem F cgy_thenAt ((P0 L0 R0 N0 M W2 L C A I B O P T E J V N b class) (bound u s w f set))
			(str then-is #" -> E. w E. f (cgm_going M W2 L C A I f O P T E s mz s s J V N u w /\ cgm_words T s) -> " (run-from "u" "s")) (inst '(u s)))
		(theorem F cgy_scanAtE ((M W L C A I O P T E J V N u x s n class) (bound w f set))
			#"cgm_scanAt M W L C A I O P T E J V N u x s n -> E. w E. f (cgm_going M W L C A I f O P T E x mz x s J V N u w /\ ((pNat n /\ cgm_words T s) /\ ~ paLT (pAdd x (pMul u8 n)) E))" 'Lid)
		(theorem F cgy_goingC ((M W L C A I F O P T E J V N u w X S class)) #"X = S -> (cgm_going M W L C A I F O P T E X mz X S J V N u w <-> cgm_going M W L C A I F O P T E S mz S S J V N u w)" (proof (by congr)))
		(define (stopped w h v) (str "(mem_raw_loadRel u Q u8 " w #" /\ (mem_raw_loadRel u " w " u8 " h #" /\ mem_raw_storeRel u Q u8 mz " v #")) /\ "
			"cgr_ok P0 L0 R0 " after " " v " (sxd_from1 (cgr_w P (cgr_w " w " (cgr_w s (cgr_w " h " mz))))) b"))
		(theorem F cgy_stoppedB ((P0 L0 R0 N0 P Q B H V s b class) (u p set)) (str "p = B -> (" (stopped "p" "H" "V") " <-> " (stopped "B" "H" "V") ")") (proof (by congr)))
		(theorem F cgy_stoppedO ((P0 L0 R0 N0 P Q B O V s b class) (u q set)) (str "q = O -> (" (stopped "B" "q" "V") " <-> " (stopped "B" "O" "V") ")") (proof (by congr)))
		(def F local cgy_stopped ((P0 L0 R0 N0 P Q b u s w h v class)) wff (stopped "w" "h" "v"))
		(define F (congr-lemmas F '((cgy_stopped 12 #t))))
		(theorem F cgy_stoppedPut ((P0 L0 R0 N0 P Q s b class) (u p q z set) (bound w h v set)) "cgy_stopped P0 L0 R0 N0 P Q b u s p q z -> E. w E. h E. v cgy_stopped P0 L0 R0 N0 P Q b u s w h v"
			(put-names '() `((w ,V) (h ,V) (v ,V)) (λ (lf eq) (lf '(cgy_stopped P0 L0 R0 N0 P Q b u s w h v) 'Lid))))
		(theorem F cgy_stoppedAt ((P0 L0 R0 N0 P Q s b class) (u p q z set) (bound w h v set)) (str (stopped "p" "q" "z") " -> E. w E. h E. v (" (stopped "w" "h" "v") ")") 'cgy_stoppedPut)
		(define scanned "cgm_scanAt M W L C A I O P T E J V N u x s n")
		(theorem F cgy_stopRun ((P0 L0 R0 N0 M W W2 L C A I B O P T E J V N Q class) (u x n b set) (bound s w h v f k z y p q set))
			(str "((" rooted #" /\ " spot #") /\ " then-is #") /\ " scanned " -> x = s -> E. w E. h E. v (" (stopped "w" "h" "v") ")")
			(let* ((nats (λ (d) (pth (up d) 'anl 'anl 'anl 'anl 'anl 'anl 'anl))) (last (λ (s) (pth (at 4 2) s))))
				`(exp (Lmpd (Lsyl (!! cgy_scanAtE k f) anlr) ,(elim '(k f)
					`(Lmpd ,(mps '(!! cgy_stops z y) `(iand ,(pth (up 1) 'anl 'anl 'anl) anrl)) ,(elim '(z y)
						`(!! opsUseNat p ,(pth (nats 2) 'anl) (!! opsUseNat q ,(pth (nats 3) 'anr 'anl) (Lsyl (!! cgy_stoppedAt w h v)
							(mpbird (Lsyl cgy_stoppedB ,(snd (at 4 3))) (mpbird (Lsyl cgy_stoppedO ,(snd (at 4 4))) (iand ,(last 'anl)
								,(mps '(!! cgy_thenAt z s y f) (pth (up 4) 'anl 'anl 'anr) (ex '(y f)
									`(iand (mpbid (Lsyl cgy_goingC ,(snd (up 4))) ,(last 'anr)) ,(pth (at 4 1) 'anr 'anl 'anr)))))))))))))))))
		(theorem F cgy_stopTuple ((P0 L0 R0 N0 M W W2 L C A I B O P T E J V N Q class) (b set) (bound u x s n m w h v f k z y p q set))
			(str "(" rooted #" /\ " spot #") /\ " then-is " -> A. u A. x A. s A. n (pr u (pr x (pr s n)) e. cgm_scanning M W L C A I O P T E J V N -> x = s -> E. w E. h E. v (" (stopped "w" "h" "v") "))")
			(all '(u x s n) `(exp (Lmpd (Lsyl (bi1i (!! cgm_scanIn m ,V)) anr) (!! opsElim m (exp (Lsyl (!! cgy_stopRun s w h v f k z y p q) (iand anll anrr))))))))
		(theorem F pub cgy_scanStops ((P0 L0 R0 N0 M W W2 L C A I B O P T E J V N Q class) (b set) (bound u s w f set))
			(str "(" rooted #" /\ " spot #") /\ " then " -> cgr_scanStops P0 L0 R0 N0 P Q (cgm_scanning M W L C A I O P T E J V N) b")
			(named 'cgy_stopTuple))

		# --Before the slots
		(define zero `(La1i ,(bkM-nat 0)))
		(theorem F cgy_keptMore ((W U O P T E D N class) (bound i b set)) (str kept " -> cgm_kept W U O P T E D N")
			(named (all '(i b) '(exp (Lmpd (Lsyl (anim2 (La1i cgy_noWin)) anr) (Lsyl (!! cgy_keptAt i b) anl))))))
		(define (swept j) (str "(cgc_sweep w L A F Q D Z " j " /\\ pNat " j #") /\ ((pAdd Q (pMul u8 " j ") = Q /\\ pAdd D (pMul u8 " j #") = D) /\ (pAdd " j #" R = R /\ cgm_words T G))"))
		(theorem F cgy_sweptC ((L A F Q D Z T G R w class) (j set)) (str "j = mz -> (" (swept "j") " <-> " (swept "mz") ")") (proof (by congr)))
		(theorem F cgy_atFirst ((A class)) #"pNat A -> pAdd A (pMul u8 mz) = A" (proof (by lia)))
		(theorem F cgy_noneYet ((A class)) #"pNat A -> pAdd mz A = A" (proof (by lia)))
		(theorem F cgy_swept0 ((L A F Q D Z T G R w class)) (str #"((pNat Q /\ pNat D) /\ pNat R) /\ (cgc_sweep w L A F Q D Z mz /\ cgm_words T G) -> " (swept "mz"))
			`(iand (iand anrl ,zero) (iand (iand (Lsyl cgy_atFirst (Lsyl anl anll)) (Lsyl cgy_atFirst (Lsyl anr anll))) (iand (Lsyl cgy_noneYet anlr) anrr))))
		(theorem F cgy_bothE ((M W O P T E D N u w class)) #"cgm_both M W O P T E D N u w -> obl_split u M w /\ cgm_kept W w O P T E D N" 'Lid)
		(theorem F cgy_bothI ((M W O P T E D N u w class)) #"obl_split u M w /\ cgm_kept W w O P T E D N -> cgm_both M W O P T E D N u w" 'Lid)
		(theorem F cgy_placeOf ((I F B X Y H Q R K Z class)) #"cgc_hole I F X Y H Q R K Z /\ cgc_fills Z R -> cgm_place I F B X Y H Q X R K Z" `(iand anr (orld (iand anl ,same))))
		(define start (str #"(cgm_both M W O P T E mz mz u w /\ (cgc_inv w L C A I f O P T E X Y S G /\ cgc_sent w L f J V N)) /\ "
			#"((cgc_hole I f X Y H Q R K Z /\ cgc_fills Z R) /\ (cgc_sweep w L A f Q X Z mz /\ cgm_words T G)) -> cgm_sweepAt M W L C A I B O P T E X Y S J V N H Q X R K Z u G Q X R"))
		(theorem F cgy_sweepStart1 ((M W L C A I B O P T E X Y S G J V N H Q R K Z u class) (bound w f j v n b s d i k set)) start
			(let ((nats `(Lsyl (!! cgs_holeNat v n b s d) ,(pth 'anr 'anl 'anl))))
				(ex '(w f) `(!! xPut j ,(num 0) (iand
					(Lsyl (iand (iand (Lsyl cgy_bothI (Lsyl (anim2 (!! cgy_keptMore i k)) (Lsyl cgy_bothE anll))) anlr) (Lsyl cgy_placeOf anrl)) anl)
					(mpbird (Lsyl cgy_sweptC anr) (Lsyl (Lsyl cgy_swept0 (iand (iand (iand (Lsyl anrl ,nats) (Lsyl anl (Lsyl anl (Lsyl cgi_places (Lsyl anl anlr))))) (Lsyl anll ,nats)) anrr)) anl)))))))
		(theorem F pub cgy_sweepStart ((M W L C A I B O P T E X Y S G J V N H Q R K Z u class) (bound w f set)) start (named '(!! cgy_sweepStart1 w f)))

		# --Between the loops
		(define numbers (str #"((pNat X /\ pNat Y) /\ (pNat R /\ pNat K)) /\ (pAdd (pAdd (pMul u8 R) u8) K = Y /\ (((pNat G /\ pNat E) /\ (pNat T /\ pAdd X Y = S)) /\ ((~ paLT X T /\ ~ paLT G S) /\ ~ paLT E G)))"))
		(define last "(pAdd X (pMul u8 R))")
		(theorem F cgy_lastNear ((X Y R K S G T E class))
			(str numbers " -> (~ paLT " last #" X /\ ~ paLT (pAdd X Y) (pAdd " last #" u8)) /\ ~ paLT (pAdd X (pAdd (pMul u8 R) u8)) (pAdd " last " u8)")
			(proof (by lia :cert ((#false ((0 1))) #false))))
		(theorem F cgy_lastHalf ((X Y R K S G T E class))
			(str numbers " -> (~ paLT " last #" T /\ ~ paLT E (pAdd " last #" u8)) /\ ~ paLT E (pAdd X (pAdd (pMul u8 R) u8))")
			(proof (by lia :cert ((((2 1)) ((1 1) (0 1) (3 1) (4 1))) ((1 1) (0 1) (3 1) (4 1))))))
		(theorem F cgy_lastPage ((A T B J K class))
			#"((pNat A /\ pNat T) /\ (pNat B /\ (pNat J /\ pNat K))) /\ (~ paLT A T /\ (~ paLT T (pAdd B u10000) /\ ~ paLT (pAdd B u10000) (pAdd J K))) -> ~ paLT A (pAdd J K)"
			(proof (by lia :cert ((2 1) (1 1) (0 1)))))
		(theorem F cgy_inHalf_ ((D K T E class) (i set)) #"((pNat D /\ pNat K) /\ ((pNat T /\ pNat E) /\ pNat i)) /\ ((~ paLT D T /\ ~ paLT E (pAdd D K)) /\ (~ paLT i D /\ paLT i (pAdd D K))) -> ~ paLT i T /\ paLT i E"
			(proof (by lia :cert (((0 1) (2 1)) ((3 1) (1 1))))))
		(theorem F cgy_keptIn ((W U O P T E D N class) (bound i b set))
			#"cgm_kept W U O P T E D N /\ (((pNat D /\ pNat N) /\ (pNat T /\ pNat E)) /\ (~ paLT D T /\ ~ paLT E (pAdd D N))) -> cgm_kept W U O P T E mz mz"
			(named (all '(i b) `(exp (Lmpd (iand (Lsyl anl anr) (mtd (Lsyl anr (Lsyl anl anr))
					(exp ,(let ((win `(Lsyl cgr_winNat (iand ,(pth 'anl 'anl 'anr 'anl 'anl 'anl) anr))))
						`(Lsyl cgy_inHalf_ (iand (iand ,(pth 'anl 'anl 'anr 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anl 'anr) (Lsyl anl ,win))) (iand ,(pth 'anl 'anl 'anr 'anr) (Lsyl anr ,win))))))))
				(Lsyl (!! cgy_keptAt i b) (Lsyl anl anl)))))))

		# no octet is copied yet
		(theorem F cgy_noSlice ((U Q D class)) #"bytes_slice U Q mz = bytes_slice U D mz"
			(named '(ax_mp tru (!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (bitrd (La1i (bicom (!! bytes_sliceAt j))) (bitrd
				(seq_guardIff (La1i (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (La1i (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (exp (sylc absurd (La1i bytes_noZeroIndex) anr))) (La1i (!! bytes_sliceAt j)))))))))))
		(define copied (λ (j) (str "(pNat " j " /\\ bytes_slice w Q " j " = bytes_slice w D " j #") /\ ((pAdd Q " j #" = Q /\ pAdd D " j #" = D) /\ pAdd " j " (pMul u8 n) = K)")))
		(theorem F cgy_copiedC ((Q D K w n class) (j set)) (str "j = mz -> (" (copied "j") " <-> " (copied "mz") ")") (proof (by congr)))
		(theorem F cgy_octets0 ((Q D K w n class) (bound j set)) #"(pNat Q /\ pNat D) /\ (pNat n /\ pMul u8 n = K) -> cgm_octets Q D K w Q D n"
			`(!! xPut j ,(num 0) (mpbird (Lsyl cgy_copiedC anr) (Lsyl (iand (iand ,zero (La1i cgy_noSlice))
				(iand (iand (Lsyl pAdd0 anll) (Lsyl pAdd0 anlr)) (mEqTrd (Lsyl cgy_noneYet (sylc pMulNat ,eight anrl)) anrr))) anl))))
		(define wide "(pAdd (pMul u8 R) u8)")
		(define filled (str "((cgm_both M W O P T E X " wide #" u w /\ (cgc_inv w L C A I F O P T E X Y S G /\ cgc_sent w L F J V N)) /\ cgc_hole I F X Y H Q R K Z) /\ (cgc_fills Z R /\ cgc_sent w L F X Z R)"))
		(theorem F cgy_numbers ((U L C A I F O P T E X Y S G H Q R K Z class) (bound k n m set))
			(str #"cgc_inv U L C A I F O P T E X Y S G /\ cgc_hole I F X Y H Q R K Z -> (" numbers ") /\\ pNat Q")
			(let ((at-hole (λ path (apply pth (cons 'cgc_holeAt path)))) (places `(Lsyl cgi_places anl)) (free '(Lsyl (!! cgm_free k) (Lsyl (!! cgi_free k) anl))))
				`(iand (iand (iand ,(pth places 'anl) (iand ,(at-hole 'anl 'anl 'anl 'anr) ,(at-hole 'anl 'anl 'anr 'anl)))
					(iand ,(at-hole 'anl 'anl 'anr 'anr) (iand (iand (Lsyl anl ,free) (iand (Lsyl (Lsyl anl anr) (Lsyl (!! cgk_ends n m) (Lsyl cgi_halves anl))) ,(pth places 'anr 'anl))) (iand ,(pth places 'anr 'anr) (Lsyl anr ,free)))))
					,(at-hole 'anl 'anl 'anl 'anl))))
		(theorem F cgy_copyAtI ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n class) (bound w set))
			(str #"E. w ((cgm_going M W L C A I F O P T E X Y S G J V N u w /\ cgc_hole I F X Y H Q R K Z) /\ ((cgc_sent w L F X Z R /\ cgc_word w " last #" H) /\ "
				"cgm_octets (cgm_behind Q R) (cgm_behind X R) K w x y n)) -> cgm_copyAt M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n")
			'Lid)
		(theorem F cgy_between1 ((M W L C A I F B O P T E X Y S G J V N H Q R K Z n class) (u w set) (bound v t k n1 m i b set))
			(str "(" rooted #" /\ (yb_bits u40 H /\ (pNat n /\ pMul u8 n = K))) /\ (" filled ") -> E. v (mem_raw_storeRel u " last " u8 H v /\\ "
				"cgm_copyAt M W L C A I F O P T E X Y S G J V N H Q R K Z v (cgm_behind Q R) (cgm_behind X R) n)")
			(let* ((given (λ (d . path) (apply pth (append (list (up d) 'anl) path)))) (state (λ (d . path) (apply pth (append (list (up d) 'anr) path))))
					(inv (λ (d) (state d 'anl 'anl 'anr 'anl))) (hole (λ (d) (state d 'anl 'anr))) (nums (λ (d . path) (apply pth (append (list (at d 1) 'anl) path)))) (sides (λ (d) (given d 'anl 'anl)))
					(nat-x (λ (d) (nums d 'anl 'anl 'anl))) (nat-r (λ (d) (nums d 'anl 'anr 'anl))) (words (λ (d) `(sylc pMulNat ,eight ,(nat-r d)))) (nat-w (λ (d) `(sylc pAddNat ,(words d) ,eight))) (nat-l (λ (d) `(sylc pAddNat ,(nat-x d) ,(words d))))
					(near (λ (d s) (pth `(Lsyl cgy_lastNear ,(nums d)) s))) (half (λ (d s) (pth `(Lsyl cgy_lastHalf ,(nums d)) s)))
					(ends (λ (d) `(iand ,(nums d 'anr 'anr 'anl 'anr 'anl) ,(nums d 'anr 'anr 'anl 'anl 'anr))))
					(in (λ (d) `(iand (iand ,(nat-l d) ,eight) ,(near d 'anl))))
					(roots (λ (d . path) (apply given (append (list d 'anl 'anr) path)))))
				`(Lmpd (Lsyl (!! cgy_numbers k n1 m) (iand ,(pth 'anr 'anl 'anl 'anr 'anl) ,(pth 'anr 'anl 'anr))) (exp
					(Lmpd ,(mps '(!! cgm_storeSome t) `(iand ,(nat-l 1) ,(mps 'cgm_readIn `(iand (Lsyl (Lsyl anr anr) (Lsyl cgc_holeAt (iand ,(inv 1) ,(hole 1)))) ,(nums 1 'anl 'anl)) (in 1))) (given 1 'anr 'anl)) ,(elim '(t)
						`(Lmpd ,(mps '(!! cgm_bothStore v) (state 2 'anl 'anl 'anl) `(iand (iand (iand ,(pth (sides 2) 'anl 'anl 'anr) ,(pth (sides 2) 'anl 'anr)) (iand ,(nat-x 2) ,(nat-w 2)))
								(iand ,(nat-l 2) (orld (iand (iand ,(nat-l 2) ,eight) (iand ,(pth (near 2 'anl) 'anl) ,(near 2 'anr)))))) 'anr)
							(!! eximd v (exp (iand anrl (Lsyl (!! cgy_copyAtI t) (Lsyl (!! iex t) (iand (iand
								(Lsyl cgy_goingI (iand (iand (Lsyl anl (Lsyl cgy_bothE anrr)) (Lsyl (!! cgy_keptIn i b) (iand (Lsyl anr (Lsyl cgy_bothE anrr)) (iand (iand (iand ,(nat-x 3) ,(nat-w 3)) ,(ends 3)) (iand ,(nums 3 'anr 'anr 'anr 'anl 'anl) ,(half 3 'anr))))))
									(iand ,(mps 'cgc_invStore (inv 3) `(iand ,(nat-l 3) (orld ,(in 3))) (at 3 2))
										,(mps 'cgm_sentStore `(iand ,(state 3 'anl 'anl 'anr 'anr) ,(roots 3 'anl 'anr)) `(iand (iand (iand ,(roots 3 'anr 'anl 'anl) ,(roots 3 'anl 'anl)) ,(nat-l 3)) (orld (Lsyl cgy_lastPage
											(iand (iand (iand ,(nat-l 3) ,(nums 3 'anr 'anr 'anl 'anr 'anl)) (iand ,(pth (sides 3) 'anl 'anl 'anl) ,(roots 3 'anr 'anl))) (iand ,(pth (half 3 'anl) 'anl) (iand ,(pth (sides 3) 'anr 'anl 'anr 'anr) ,(roots 3 'anr 'anr 'anr))))))) (at 3 2)))))
								,(hole 3)) (iand (iand
									,(mps 'cgm_sentStore `(iand ,(state 3 'anr 'anr) ,(state 3 'anr 'anl)) `(iand (iand (iand ,(nat-x 3) ,(nat-r 3)) ,(nat-l 3)) (orld (Lsyl ordIrrefl ,(nat-l 3)))) (at 3 2))
									,(mps 'mem_raw_storeLoad (nat-l 3) (at 3 2)))
									(Lsyl (!! cgy_octets0 k) (iand (iand (sylc pAddNat (sylc pAddNat ,(snd (at 3 1)) ,(words 3)) ,eight) (sylc pAddNat ,(nat-l 3) ,eight)) ,(given 3 'anr 'anr)))))))))))))))))
		(theorem F pub cgy_between ((M W L C A I F B O P T E X Y S G J V N H Q R K Z n class) (u w set) (bound v set))
			(str "(" rooted #" /\ (yb_bits u40 H /\ (pNat n /\ pMul u8 n = K))) /\ (" filled ") -> E. v (mem_raw_storeRel u " last " u8 H v /\\ "
				"cgm_copyAt M W L C A I F O P T E X Y S G J V N H Q R K Z v (cgm_behind Q R) (cgm_behind X R) n)")
			(named '(!! cgy_between1 v)))

		# --Behind the octets
		(define scan-at-n "((pNat n /\\ cgm_words T s) /\\ ~ paLT (pAdd x (pMul u8 n)) E)")
		(theorem F cgy_scanAtI ((M W L C A I O P T E J V N u x s n class) (bound w f set))
			(str "E. w E. f (cgm_going M W L C A I f O P T E x mz x s J V N u w /\\ " scan-at-n ") -> cgm_scanAt M W L C A I O P T E J V N u x s n") 'Lid)
		(theorem F cgy_scanC ((M W L C A I O P T E J V N K class) (u x s n set)) "n = K -> (cgm_scanAt M W L C A I O P T E J V N u x s n <-> cgm_scanAt M W L C A I O P T E J V N u x s K)" (proof (by congr)))
		(theorem F cgy_scanBack ((M W L C A I O P T E J V N class) (u x s n set) (bound m set)) "cgm_scanAt M W L C A I O P T E J V N u x s n -> pr u (pr x (pr s n)) e. cgm_scanning M W L C A I O P T E J V N"
			`(Lsyl (bi2i (!! cgm_scanIn m ,V)) (!! xPut m ,V (iand anr (mpbird (Lsyl cgy_scanC anr) anl)))))
		(theorem F cgy_scanAllAt ((P0 L0 R0 N0 P Q D K class) (b set) (bound u x s set))
			"cgr_scanAll P0 L0 R0 N0 P Q D b K -> pr u (pr x (pr s K)) e. D -> cgr_ok P0 L0 R0 (natv (nat_add N0 (sx_B1 (sx_B1 sx_Z)))) u (sxd_from1 (cgr_w P (cgr_w Q (cgr_w x (cgr_w s mz))))) b"
			(inst '(u x s)))
		(define scan-rest (str "cgr_scanAll P0 L0 R0 N0 P Q (cgm_scanning M W L C A I O P T E J V N) b n /\\ ((pNat n /\\ cgm_words T s) /\\ ~ paLT (pAdd y (pMul u8 n)) E)"))
		(theorem F cgy_octetsStops1 ((P0 L0 R0 N0 M W L C A I O P T E J V N Q X7 D class) (b n set) (bound y s u x t w f m set)
				(od #"pr u (pr x (pr t mz)) e. D -> x = X7 /\ E. w cgm_going M W L C A I f O P T E y mz y s J V N u w"))
			(str scan-rest " -> A. u A. x A. t (pr u (pr x (pr t mz)) e. D -> x = X7 /\\ "
				"cgr_ok P0 L0 R0 (natv (nat_add N0 (sx_B1 (sx_B1 sx_Z)))) u (sxd_from1 (cgr_w P (cgr_w Q (cgr_w y (cgr_w s mz))))) b)")
			(all '(u x t) `(exp (iand (Lsyl anl (Lsyl od anr)) (Lmpd
				(Lsyl (!! cgy_scanBack m) (Lsyl (!! cgy_scanAtI w f) (Lmpd (Lsyl anr (Lsyl od anr)) (!! eximd w (exp (Lsyl (!! iex f) (iand anr ,(pth 'anl 'anl 'anr))))))))
				(Lsyl (!! cgy_scanAllAt u y s) (Lsyl anl anl)))))))
		(theorem F pub cgy_octetsStops ((P0 L0 R0 N0 M W L C A I O P T E J V N Q X7 D class) (b n set) (bound y s u x t w f set)
				(od #"pr u (pr x (pr t mz)) e. D -> x = X7 /\ E. w cgm_going M W L C A I f O P T E y mz y s J V N u w"))
			(str scan-rest " -> cgr_octetsStops P0 L0 R0 N0 P Q y s X7 D b") '(!! cgy_octetsStops1 y s u x t w f m od))
	))
