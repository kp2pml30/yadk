# The loops of the collector, by induction on the rounds that are left
(define-library (backend collector proof rounds)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps)
		(prefix (only (backend collector proof sweeps) F) backend/collector/proof/sweeps:))
	(export F all-of all elims loop)
	(begin
		(define F (unit "backend/collector/proof/rounds"))
		(import-unit F backend/collector/proof/sweeps:F)
		(define str string-append)
		(define (all-of names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))

		# In the context HAS /\ (STOPS /\ TURNS): no round is left, for the state NAMES. END has all but its last fact and the run
		(define (base names end)
			(let ((stop `(Lmpd anr ,(all-of names (pth 'anl 'anr 'anl)))))
				(all names `(exp ,(mps end `(iand (Lsyl anl anl) (Lsyl anl ,stop)) `(Lsyl anr ,stop))))))
		# In ((HAS /\ (STOPS /\ TURNS)) /\ pNat n) /\ ALL n: MORE are the names that TURNS gives, NEXT the state after the round.
		# FACTS makes those of STEP from proofs of ~ X = END and of what TURNS says of MORE
		(define (step names more next step facts)
			(let ((turn `(Lmpd (iand (Lsyl anr (Lsyl anl anl)) anr) ,(all-of (append names '(n)) (pth 'anl 'anl 'anl 'anr 'anr)))) (out (λ steps (apply pth (append '(anl anl) steps)))))
				(all names `(exp (Lmpd ,turn (impd (exp ,(elims more
					(mps step `(iand ,(out 'anl 'anl 'anl 'anl) ,(facts 'anlr '(Lsyl anl anr)))
						`(Lmpd (Lsyl anr anr) ,(all-of next (out 'anl 'anr))))))))))))
		(define (loop all-congr args base step)
			(let ((at (λ (last) `(Lsyl ,all-congr ,(foldr (λ (x p) `(iand ,same ,p)) last args)))))
				`(!! interpIndD m n ,(at 'Lid) ,(at 'Lid) ,(at 'Lid) ,(at 'Lid) ,base (exp ,step))))

		# --The old half becomes 0
		(define clear-block "(natv (nat_add N (sx_B0 (sx_B0 (sx_B1 sx_Z)))))")
		(def F cgr_clearAll ((P L R N X1 X2 X3 V B A class) (dummy u x set)) wff
			(str #"A. u A. x (pr u (pr x A) e. V -> cgr_ok P L R " clear-block #" u (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w X3 (cgr_w x mz))))) B)"))
		(def F cgr_clearStops ((P L R N X1 X2 X3 V B class) (dummy u x set)) wff
			#"A. u A. x (pr u (pr x mz) e. V -> x = X1 /\ cgr_ok P L R (natv (nat_add N (sx_B1 (sx_B0 (sx_B1 sx_Z))))) u (sxd_from1 (cgr_w X2 (cgr_w X3 mz))) B)")
		(def F cgr_clearTurns ((X1 V class) (dummy u x n v z set)) wff
			#"A. u A. x A. n (pNat n /\ pr u (pr x (ms n)) e. V -> ~ x = X1 /\ E. v E. z ((mem_raw_storeRel u x u8 mz v /\ cgr_sum x u8 z) /\ pr v (pr z n) e. V))")
		(define F (congr-lemmas F '((cgr_clearAll 10 #t))))
		(define clear-given (str #"cgr_has P L N " clear-block #" (cg_clear N) /\ (cgr_clearStops P L R N X1 X2 X3 V b /\ cgr_clearTurns X1 V)"))
		(theorem F cgr_clearBase ((P L R N X1 X2 X3 V class) (b set) (bound u x set) (h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3"))
			(str clear-given #" -> cgr_clearAll P L R N X1 X2 X3 V b mz")
			(base '(u x) `(cgr_clearEnd ,V h1 h2 h3 ,V)))
		(theorem F cgr_clearStep ((P L R N X1 X2 X3 V class) (b set) (bound n u x v z set) (h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3"))
			(str "((" clear-given #") /\ pNat n) /\ cgr_clearAll P L R N X1 X2 X3 V b n -> cgr_clearAll P L R N X1 X2 X3 V b (ms n)")
			(step '(u x) '(v z) '(v z) `(cgr_clearNext ,V ,V h1 h2 h3 ,V ,V) (λ (ne f) `(iand (iand ,ne (Lsyl anl ,f)) (Lsyl anr ,f)))))
		(theorem F cgr_clearLoop1 ((P L R N X1 X2 X3 V A class) (b set) (bound m n u x v z set) (h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3"))
			(str clear-given #" -> pNat A -> cgr_clearAll P L R N X1 X2 X3 V b A")
			(loop 'congr_cgr_clearAll (iota 0 1 9) '(!! cgr_clearBase u x h1 h2 h3) '(!! cgr_clearStep n u x v z h1 h2 h3)))
		(theorem F pub cgr_clearLoop ((P L R N X1 X2 X3 V A class) (b set) (h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3"))
			(str clear-given #" -> pNat A -> cgr_clearAll P L R N X1 X2 X3 V b A")
			(named '(!! cgr_clearLoop1 m n u x v z h1 h2 h3)))

		# --Octets
		(define octets-block "(natv (nat_add N (sx_B0 (sx_B1 sx_Z))))")
		(def F cgr_octetsAll ((P L R N X1 X2 X3 X4 X7 V B A class) (dummy u x y set)) wff
			(str #"A. u A. x A. y (pr u (pr x (pr y A)) e. V -> cgr_ok P L R " octets-block
				#" u (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w X3 (cgr_w X4 (cgr_w x (cgr_w y (cgr_w X7 mz)))))))) B)"))
		(def F cgr_octetsStops ((P L R N X1 X2 X3 X4 X7 V B class) (dummy u x y set)) wff
			#"A. u A. x A. y (pr u (pr x (pr y mz)) e. V -> x = X7 /\ cgr_ok P L R (natv (nat_add N (sx_B1 (sx_B1 sx_Z)))) u (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w X3 (cgr_w X4 mz))))) B)")
		(def F cgr_octetsTurns ((X7 V class) (dummy u x y n w v z t set)) wff
			(str #"A. u A. x A. y A. n (pNat n /\ pr u (pr x (pr y (ms n))) e. V -> ~ x = X7 /\ E. w E. v E. z E. t ("
				#"((mem_raw_loadRel u x u8 w /\ mem_raw_storeRel u y u8 w v) /\ (cgr_sum x u8 z /\ cgr_sum y u8 t)) /\ pr v (pr z (pr t n)) e. V))"))
		(define F (congr-lemmas F '((cgr_octetsAll 12 #t))))
		(define octets-given
			(str #"cgr_has P L N " octets-block #" (cg_octets N) /\ (cgr_octetsStops P L R N X1 X2 X3 X4 X7 V b /\ cgr_octetsTurns X7 V)"))
		(define octets-all "cgr_octetsAll P L R N X1 X2 X3 X4 X7 V b ")
		(theorem F cgr_octetsBase ((P L R N X1 X2 X3 X4 X7 V class) (b set) (bound u x y set) (h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h4 #"xSet X4") (h7 #"xSet X7"))
			(str octets-given " -> " octets-all "mz")
			(base '(u x y) `(cgr_octetsEnd ,V h1 h2 h3 h4 ,V ,V h7)))
		(theorem F cgr_octetsStep ((P L R N X1 X2 X3 X4 X7 V class) (b set) (bound n u x y w v z t set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h4 #"xSet X4") (h7 #"xSet X7"))
			(str "((" octets-given #") /\ pNat n) /\ " octets-all "n -> " octets-all "(ms n)")
			(step '(u x y) '(w v z t) '(v z t) `(cgr_octetsNext ,V ,V h1 h2 h3 h4 ,V ,V h7 ,V ,V ,V)
				(λ (ne f) `(iand (iand ,ne (Lsyl anl ,f)) (Lsyl anr ,f)))))
		(theorem F cgr_octetsLoop1 ((P L R N X1 X2 X3 X4 X7 V A class) (b set) (bound m n u x y w v z t set)
				(h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h4 #"xSet X4") (h7 #"xSet X7"))
			(str octets-given " -> pNat A -> " octets-all "A")
			(loop 'congr_cgr_octetsAll (iota 0 1 11) '(!! cgr_octetsBase u x y h1 h2 h3 h4 h7) '(!! cgr_octetsStep n u x y w v z t h1 h2 h3 h4 h7)))
		(theorem F pub cgr_octetsLoop ((P L R N X1 X2 X3 X4 X7 V A class) (b set) (h1 #"xSet X1") (h2 #"xSet X2") (h3 #"xSet X3") (h4 #"xSet X4") (h7 #"xSet X7"))
			(str octets-given " -> pNat A -> " octets-all "A")
			(named '(!! cgr_octetsLoop1 m n u x y w v z t h1 h2 h3 h4 h7)))
		))
