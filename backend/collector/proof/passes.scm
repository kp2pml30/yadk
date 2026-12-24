# The loops over the slots of an object and over the copies, by induction on the rounds that are left
(define-library (backend collector proof passes)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps)
		(only (backend collector proof rounds) all-of all elims loop)
		(prefix (only (backend collector proof rounds) F) backend/collector/proof/rounds:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/passes"))
		(import-unit F backend/collector/proof/rounds:F)
		(define str string-append)
		(define (sets n) (map (λ (_) V) (iota 0 1 n)))
		(define (exists names body) (foldr (λ (x s) (str "E. " x " " s)) body names))

		# --Slots
		(define low-names '("w" "v" "z" "t"))
		(define old-names '("w" "q" "h" "v" "z" "t"))
		(define new-names '("w" "q" "h" "a" "b" "c" "d" "e" "f" "g" "i" "j" "k" "l" "m" "o" "r" "v" "z" "t"))
		(define object #"(~ paLT w (natv C) /\ (cgr_diff w u8 q /\ mem_raw_loadRel u q u8 h))")
		(define low-is (exists low-names #"((mem_raw_loadRel u x u8 w /\ (paLT w (natv C) /\ cgr_put u x y w v z t)) /\ pr v (pr s (pr z (pr t n))) e. V)"))
		(define old-is (exists old-names (str #"((mem_raw_loadRel u x u8 w /\ (" object
			#" /\ (paLT h u8000000000000000 /\ cgr_put u x y h v z t))) /\ pr v (pr s (pr z (pr t n))) e. V)")))
		(define new-is (exists new-names (str #"((mem_raw_loadRel u x u8 w /\ (" object #" /\ (~ paLT h u8000000000000000 /\ "
			#"(((mem_raw_storeRel u s u8 w m /\ (cgr_sum s u8 a /\ mem_raw_storeRel m a u8 h o)) /\ cgr_counts h b c d e f g i j) /\ "
			#"(((cgr_sum a d k /\ mem_raw_storeRel o q u8 k r) /\ cgr_sum k j l) /\ cgr_put r x y k v z t))))) /\ pr v (pr l (pr z (pr t n))) e. V)")))
		(def F cgr_low ((V C class) (u s x y n set) (dummy w v z t set)) wff low-is)
		(def F cgr_old ((V C class) (u s x y n set) (dummy w q h v z t set)) wff old-is)
		(def F cgr_new ((V C class) (u s x y n set) (dummy w q h a b c d e f g i j k l m o r v z t set)) wff new-is)
		(define slots-block "(natv (nat_add N (sx_B1 sx_Z)))")
		(define (slots-run u s x y b)
			(str "cgr_ok P L R " slots-block " " u " (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w X3 (cgr_w " s " (cgr_w " x " (cgr_w " y " (cgr_w X7 (cgr_w X8 (cgr_w X9 mz)))))))))) " b))
		(def F cgr_slotsAll ((P L R N C X1 X2 X3 X7 X8 X9 V B A class) (dummy u s x y set)) wff
			(str "A. u A. s A. x A. y (pr u (pr s (pr x (pr y A))) e. V -> " (slots-run "u" "s" "x" "y" "B") ")"))
		(def F cgr_slotsStops ((P L R N X1 X2 X3 X7 X8 X9 V B class) (dummy u s x y v z t w set)) wff
			(str #"A. u A. s A. x A. y (pr u (pr s (pr x (pr y mz))) e. V -> x = X7 /\ E. v E. z E. t E. w ((cgr_put u x y X8 v z t /\ cgr_sum z X9 w) /\ "
				"cgr_ok P L R (natv (nat_add N (sx_B0 (sx_B1 sx_Z)))) v (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w X3 (cgr_w s (cgr_w z (cgr_w t (cgr_w w mz)))))))) B))"))
		(def F cgr_slotsTurns ((C X7 V class) (dummy u s x y n set)) wff
			(str #"A. u A. s A. x A. y A. n (pNat n /\ pr u (pr s (pr x (pr y (ms n)))) e. V -> "
				#"~ x = X7 /\ (cgr_low V C u s x y n \/ (cgr_old V C u s x y n \/ cgr_new V C u s x y n)))"))
		(define F (congr-lemmas F '((cgr_slotsAll 14 #t))))
		(define slots-given
			(str "((cgr_has P L N " slots-block #" (cg_slots C N) /\ sx_isNat C) /\ yb_bits u40 (natv C)) /\ "
				#"(cgr_slotsStops P L R N X1 X2 X3 X7 X8 X9 V b /\ cgr_slotsTurns C X7 V)"))
		(define slots-all "cgr_slotsAll P L R N C X1 X2 X3 X7 X8 X9 V b ")
		(theorem F cgr_slotsBase ((P L R N C X1 X2 X3 X7 X8 X9 V class) (b set) (bound u s x y v z t w set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h7 #"xSet X7") (h8 #"xSet X8") (h9 #"xSet X9"))
			(str slots-given " -> " slots-all "mz")
			(all '(u s x y) `(exp (Lmpd (Lmpd anr ,(all-of '(u s x y) (pth 'anl 'anr 'anl))) (impd (exp ,(elims '(v z t w)
				(mps `(cgr_slotsEnd ,V ,V h1 h2 h3 ,V ,V ,V h7 h8 h9 ,V ,V ,V) `(iand ,(pth 'anl 'anl 'anl 'anl 'anl) (iand anlr (Lsyl anl anr))) '(Lsyl anr anr)))))))))

		# A round of each kind: NAMES are those of its definition, NEXT the state after it
		(define round (str "(((" slots-given #") /\ pNat n) /\ " slots-all #"n) /\ ~ x = X7 -> "))
		(define (kind lemma next)
			(λ (names) (elims names
				(mps lemma `(iand ,(pth 'anl 'anl 'anl 'anl 'anl 'anl)
						(iand (iand (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl 'anl)) ,(pth 'anl 'anl 'anl 'anl 'anl 'anr)) ,(pth 'anr 'anl 'anr)))
					`(Lmpd (Lsyl anr anr) ,(all-of next (pth 'anl 'anl 'anr)))))))
		(define (of-kind n) `(,(append '(cgr_slotsNew) (sets 5)) h1 h2 h3 ,V ,V ,V h7 h8 h9 ,@(sets n)))
		(theorem F cgr_slotsLowOk ((P L R N C X1 X2 X3 X7 X8 X9 V class) (b set) (bound n u s x y w v z t set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h7 #"xSet X7") (h8 #"xSet X8") (h9 #"xSet X9"))
			(str round "cgr_low V C u s x y n -> " (slots-run "u" "s" "x" "y" "b"))
			((kind `(cgr_slotsLow ,V ,V h1 h2 h3 ,V ,V ,V h7 h8 h9 ,V ,V ,V) '(v s z t)) '(w v z t)))
		(theorem F cgr_slotsOldOk ((P L R N C X1 X2 X3 X7 X8 X9 V class) (b set) (bound n u s x y w q h v z t set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h7 #"xSet X7") (h8 #"xSet X8") (h9 #"xSet X9"))
			(str round "cgr_old V C u s x y n -> " (slots-run "u" "s" "x" "y" "b"))
			((kind `(cgr_slotsOld ,V ,V h1 h2 h3 ,V ,V ,V h7 h8 h9 ,V ,V ,V ,V ,V) '(v s z t)) '(w q h v z t)))
		(theorem F cgr_slotsNewOk ((P L R N C X1 X2 X3 X7 X8 X9 V class) (b set) (bound n u s x y w q h a b1 c d e f g i j k l m1 o r v z t set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h7 #"xSet X7") (h8 #"xSet X8") (h9 #"xSet X9"))
			(str round "cgr_new V C u s x y n -> " (slots-run "u" "s" "x" "y" "b"))
			((kind `(cgr_slotsNew ,@(sets 5) h1 h2 h3 ,V ,V ,V h7 h8 h9 ,@(sets 16)) '(v l z t)) '(w q h a b1 c d e f g i j k l m1 o r v z t)))
		(define hyps '(h1 h2 h3 h7 h8 h9))
		(theorem F cgr_slotsStep ((P L R N C X1 X2 X3 X7 X8 X9 V class) (b set) (bound n u s x y w q h a b1 c d e f g i j k l m1 o r v z t set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h7 #"xSet X7") (h8 #"xSet X8") (h9 #"xSet X9"))
			(str "((" slots-given #") /\ pNat n) /\ " slots-all "n -> " slots-all "(ms n)")
			(let ((by (λ (lemma names) `(Lsyl (!! ,lemma n u s x y ,@names ,@hyps) (iand (Lsyl anl anl) anr)))))
				(all '(u s x y) `(exp (Lmpd (Lmpd (iand (Lsyl anlr anl) anr) ,(all-of '(u s x y n) (pth 'anl 'anl 'anl 'anr 'anr))) (impd (exp
					(eord ,(by 'cgr_slotsLowOk '(w v z t)) (eord ,(by 'cgr_slotsOldOk '(w q h v z t))
						,(by 'cgr_slotsNewOk '(w q h a b1 c d e f g i j k l m1 o r v z t)))))))))))
		(theorem F cgr_slotsLoop1 ((P L R N C X1 X2 X3 X7 X8 X9 V A class) (b set) (bound m n u s x y w q h a b1 c d e f g i j k l m1 o r v z t set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h7 #"xSet X7") (h8 #"xSet X8") (h9 #"xSet X9"))
			(str slots-given " -> pNat A -> " slots-all "A")
			(loop 'congr_cgr_slotsAll (iota 0 1 13) `(!! cgr_slotsBase u s x y v z t w ,@hyps)
				`(!! cgr_slotsStep n u s x y w q h a b1 c d e f g i j k l m1 o r v z t ,@hyps)))
		(theorem F pub cgr_slotsLoop ((P L R N C X1 X2 X3 X7 X8 X9 V A class) (b set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h7 #"xSet X7") (h8 #"xSet X8") (h9 #"xSet X9"))
			(str slots-given " -> pNat A -> " slots-all "A")
			(named `(!! cgr_slotsLoop1 m n u s x y w q h a b1 c d e f g i j k l m1 o r v z t ,@hyps)))

		# --Copies
		(define scan-block "(natv (nat_add N (sx_B1 (sx_B1 sx_Z))))")
		(define (scan-run b) (str "cgr_ok P L R " scan-block " u (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w x (cgr_w s mz))))) " b))
		(def F cgr_scanAll ((P L R N X1 X2 V B A class) (dummy u x s set)) wff (str "A. u A. x A. s (pr u (pr x (pr s A)) e. V -> " (scan-run "B") ")"))
		(def F cgr_scanEmpty ((V class) (dummy u x s set)) wff "A. u A. x A. s (pr u (pr x (pr s mz)) e. V -> x = s)")
		(def F cgr_scanStops ((P L R N X1 X2 V B class) (dummy u x s n w h v set)) wff
			(str "A. u A. x A. s A. n (pr u (pr x (pr s n)) e. V -> x = s -> E. w E. h E. v ("
				#"(mem_raw_loadRel u X2 u8 w /\ (mem_raw_loadRel u w u8 h /\ mem_raw_storeRel u X2 u8 mz v)) /\ "
				"cgr_ok P L R (natv (nat_add N (sx_B0 (sx_B0 (sx_B1 sx_Z))))) v (sxd_from1 (cgr_w X1 (cgr_w w (cgr_w s (cgr_w h mz))))) B))"))
		(def F cgr_scanRound ((P L R N X1 X2 B class) (u x s set) (dummy o h a r q k y b c d e f g i j set)) wff
			(str "E. o E. h E. a E. r E. q E. k E. y E. b E. c E. d E. e E. f E. g E. i E. j ("
				#"((mem_raw_loadRel u x u8 o /\ (cgr_sum x u8 a /\ mem_raw_loadRel u a u8 h)) /\ "
				#"(cgr_counts h b c d e f g i j /\ ((cgr_diff o u8 r /\ cgr_diff r d q) /\ (cgr_sum a d k /\ cgr_sum k j y)))) /\ "
				"cgr_ok P L R " slots-block " u (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w y (cgr_w s (cgr_w q (cgr_w x (cgr_w r (cgr_w h (cgr_w j mz)))))))))) B)"))
		(def F cgr_scanTurns ((P L R N X1 X2 V B class) (dummy u x s n set)) wff
			(str #"A. u A. x A. s A. n ((pNat n /\ pr u (pr x (pr s (ms n))) e. V) /\ cgr_scanAll P L R N X1 X2 V B n -> ~ x = s -> "
				"cgr_scanRound P L R N X1 X2 B u x s)"))
		(define F (congr-lemmas F '((cgr_scanAll 9 #t))))
		(define scan-given
			(str "cgr_has P L N " scan-block #" (cg_scan N) /\ (cgr_scanEmpty V /\ (cgr_scanStops P L R N X1 X2 V b /\ cgr_scanTurns P L R N X1 X2 V b))"))
		(define scan-all "cgr_scanAll P L R N X1 X2 V b ")
		# with any bound K
		(theorem F cgr_scanAt ((P L R N X1 X2 V K class) (b set) (bound u x s n w h v set) (h1 #"xSet X1") (h2 #"xSet X2") (hK #"xSet K"))
			(str "(" scan-given #") /\ pr u (pr x (pr s K)) e. V -> x = s -> " (scan-run "b"))
			`(exp (Lmpd (La1i hK) (!! opsElim n (exp
				(Lmpd (Lmpd anlr (Lmpd (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (Lsyl Teqcom anr)))) ,(pth 'anl 'anl 'anr))
						,(all-of '(u x s n) (pth 'anl 'anl 'anl 'anr 'anr 'anl))))
					,(elims '(w h v)
						(mps `(cgr_scanEnd ,V ,V h1 h2 ,V ,V ,V ,V) `(iand ,(pth 'anl 'anl 'anl 'anl 'anl)
								(iand (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)))
							'(Lsyl anr anr)))))))))
		(theorem F cgr_scanBase ((P L R N X1 X2 V class) (b set) (bound u x s n w h v set) (h1 #"xSet X1") (h2 #"xSet X2"))
			(str scan-given " -> " scan-all "mz")
			(all '(u x s) `(exp (Lmpd (Lmpd anr ,(all-of '(u x s) (pth 'anl 'anr 'anl))) (!! cgr_scanAt u x s n w h v h1 h2 ,(num 0))))))
		(theorem F cgr_scanNextOk ((P L R N X1 X2 V class) (b set) (bound n u x s o h a r q k y b1 c d e f g i j set) (h1 #"xSet X1") (h2 #"xSet X2"))
			(str "(((" scan-given #") /\ pNat n) /\ " scan-all #"n) /\ pr u (pr x (pr s (ms n))) e. V -> ~ x = s -> " (scan-run "b"))
			`(exp (Lmpd
				(Lmpd anr (Lmpd (iand (iand ,(pth 'anl 'anl 'anl 'anr) anlr) ,(pth 'anl 'anl 'anr)) ,(all-of '(u x s n) (pth 'anl 'anl 'anl 'anl 'anr 'anr 'anr))))
				,(elims '(o h a r q k y b1 c d e f g i j)
					(mps `(cgr_scanNext ,V h1 h2 ,@(sets 17)) `(iand ,(pth 'anl 'anl 'anl 'anl 'anl 'anl)
							(iand (iand (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anl 'anr)) ,(pth 'anr 'anl 'anr)))
						'(Lsyl anr anr))))))
		(theorem F cgr_scanStep ((P L R N X1 X2 V class) (b set) (bound n u x s n2 w v o h a r q k y b1 c d e f g i j set) (h1 #"xSet X1") (h2 #"xSet X2"))
			(str "((" scan-given #") /\ pNat n) /\ " scan-all "n -> " scan-all "(ms n)")
			(all '(u x s) `(exp (casesd (Lsyl (!! cgr_scanAt u x s n2 w h v h1 h2 (obl_msSetC ,V)) (iand (Lsyl anl (Lsyl anl anl)) anr))
				(!! cgr_scanNextOk n u x s o h a r q k y b1 c d e f g i j h1 h2)))))
		(theorem F cgr_scanLoop1 ((P L R N X1 X2 V A class) (b set) (bound m n u x s n2 w v o h a r q k y b1 c d e f g i j set) (h1 #"xSet X1") (h2 #"xSet X2"))
			(str scan-given " -> pNat A -> " scan-all "A")
			(loop 'congr_cgr_scanAll (iota 0 1 8) '(!! cgr_scanBase u x s n2 w h v h1 h2) '(!! cgr_scanStep n u x s n2 w v o h a r q k y b1 c d e f g i j h1 h2)))
		(theorem F pub cgr_scanLoop ((P L R N X1 X2 V A class) (b set) (h1 #"xSet X1") (h2 #"xSet X2"))
			(str scan-given " -> pNat A -> " scan-all "A")
			(named '(!! cgr_scanLoop1 m n u x s n2 w v o h a r q k y b1 c d e f g i j h1 h2)))
		))
