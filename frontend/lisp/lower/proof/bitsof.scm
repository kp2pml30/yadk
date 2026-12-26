# The block `bits-of`: the number with more digits goes first, and the result has a new object with as many
(define-library (frontend lisp lower proof bitsof)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof digitloop) object number rows part goes env-of any word)
		(only (frontend lisp lower proof digitnew) to-size new-digits)
		(only (frontend lisp lower proof lets) const below branch after seen then else-of)
		(prefix (only (frontend lisp lower proof bitsmade) F) frontend/lisp/lower/proof/bitsmade:)
		(prefix (only (frontend lisp lower proof shifted) F) frontend/lisp/lower/proof/shifted:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bitsof"))
		(import-unit F frontend/lisp/lower/proof/bitsmade:F)
		(import-unit F frontend/lisp/lower/proof/shifted:F)
		(define V 'xSetS)

		# -- The ops give the same for 2 numbers in turn

		(define F
			(fold
				(λ (u op)
					(let ((rule (λ (s) (string->symbol (str "lbiRow" (caddr op) s)))))
						(add-theorem u (string->symbol (str "lobTurn" (car op))) '((X Y V class) (bound i set)) (str "lp_bits " (cadr op) " X Y V -> lp_bits " (cadr op) " Y X V")
							(note `(Lsyl ,(rule "E") (iand (bi1i lbiRowsOf) ,refl))
								`(Lsyl (bi2i lbiRowsOf) (Lsyl ,(rule "I") (iand ,refl
									(iand (iand (iand ,(pth 'anr 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anr))
										(!! iald i (exp (bitrd (Lmpd anr (Lsyl (!! eal i) ,(snd 'anlr))) (La1i ,(cadddr op)))))))))))))
				F '(("And" "lp_band" 2 ancomb) ("Or" "lp_bior" 3 orcomb) ("Xor" "lp_bxor" 4 (noteq bicomb)))))
		(define (row op x y) (str "Q = " op #" /\ lp_bits " op " " x " " y " I3"))
		(define (rows-text x y) (str "(((" (row "lp_band" x y) #") \/ (" (row "lp_bior" x y) #")) \/ (" (row "lp_bxor" x y) "))"))
		(theorem F lobTurn ((Q I1 I2 I3 class) (bound i set)) (str (rows-text "I1" "I2") " -> " (rows-text "I2" "I1"))
			(let ((side (λ (rule) `(iand ,(fst 'anr) (Lsyl (!! ,rule i) ,(snd 'anr))))))
				(split 'Lid `(orld ,(split 'anr `(orld ,(side 'lobTurnAnd)) `(orrd ,(side 'lobTurnOr)))) `(orrd ,(side 'lobTurnXor)))))

		# -- `bits-of`

		(theorem F lobLow ((N class)) #"pNat N /\ paLT N u8000000 -> paLT N u20000000 /\ paLT N u100000000" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lobLess ((N G class)) #"(pNat N /\ pNat G) /\ paLT N G -> ~ paLT G N" (proof (by lia :cert ((0 1)))))
		(define (operand a d n x i p) (str "(((lz_hasOctets H " a " " d #" /\ lz_digits " d " " n " " x #") /\ (paLT " n #" u8000000 /\ ~ " n #" = mz)) /\ (pNat " x #" /\ lz_signs " i " " x " " p "))"))
		(define given
			(str #"((((lz_hasRuntime P /\ lz_stops U I T P Y C L S) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ (" (operand "A" "a" "N" "X1" "I1" "P1") #" /\ " (operand "B" "b" "G" "X2" "I2" "P2") #")) /\ "
				#"((pNat W /\ lz_signs I3 W R) /\ " (rows-text "I1" "I2") #")) /\ lz_trimsNew U I T P Y C L H M S F Z R W"))
		(define (fact what)
			(let ((g (λ path (apply part (cons 'anl path)))))
				(case what
					((runtime) (g 'anl 'anl 'anl 'anl)) ((stops) (g 'anl 'anl 'anl 'anr)) ((store) (g 'anl 'anl 'anr)) ((a) (g 'anl 'anr 'anl)) ((b) (g 'anl 'anr 'anr))
					((result) (g 'anr 'anl)) ((rows) (g 'anr 'anr)) (else (part 'anr)))))
		(define classes '(U I T P Y C L H M S Q A N B G F Z R W X1 X2 P1 P2 I1 I2 I3 class))
		(define set-hyps
			'((hQ #"xSet Q") (hA #"xSet A") (hN #"xSet N") (hP1 #"xSet P1") (hB #"xSet B") (hG #"xSet G") (hP2 #"xSet P2") (hF #"xSet F") (hZ #"xSet Z") (hR #"xSet R")))
		(define env (env-of (word "Q") (any "A") (word "N") (word "P1") (any "B") (word "G") (word "P2") (any "F") (any "Z")))
		(define vals (list (number 'hQ) (object 'hA) (number 'hN) (number 'hP1) (object 'hB) (number 'hG) (number 'hP2) (object 'hF) (object 'hZ)))
		(define k128 (body-of 128))
		# the parts of the context GIVEN and a last fact
		(define (of what . path) (λ (d) (apply pth (cons `(Lsyl ,((fact what) 0) ,((part 'anl) d)) path))))
		(define (nat-of what) (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,((of what 'anl 'anl 'anr) d)))))
		(define F (add-theorem F 'lobOrdered `(,classes (a b set) (bound g w o j e p n set) ,@set-hyps) (str "(" given #") /\ ~ paLT N G -> " (goes "H" env 128))
			(let*
				((nat-n (nat-of 'a)) (low (λ (d) `(Lsyl lobLow (iand ,(nat-n d) ,((of 'a 'anl 'anr 'anl) d))))) (is-w (λ (d) (snd (at d 2)))))
				`(!! iald g (skr_sets (!! opsUseNat w (Lsyl lnwRoomNat ,(nat-n 1))
					,((below 0 nat-n (nat-of 'b) (part 'anr)) k128 2 (rows vals) (λ (env)
						(let ((k (after 1 k128)))
							(branch k 2 env 0 (let ((k (else-of k)))
								((const 64 0) k 2 env (λ (env) ((const 64 1) (after 1 k) 2 env (λ (env)
									((to-size nat-n (λ (d) (snd (low d))) is-w) (after 2 k) 2 env (λ (env)
										(new-digits 'o 'j 'e (after 4 k) 2 env vals (of 'runtime) (of 'stops) (of 'store) nat-n is-w
											(λ (d) `(Lsyl (lz_bitsMade (xSetP ,(num 1) ,V) hQ hA hN hB hG hF hZ hR hP1 hP2) (iand
												(iand
													(iand (iand ,((of 'runtime) d) (iand ,((of 'a 'anl 'anl) d) ,((of 'b 'anl 'anl) d))) (iand ,((part 'anr) d) ,(fst (low d))))
													(iand (iand (iand (iand ,((of 'a 'anr) d) ,((of 'b 'anr) d)) ,((of 'result) d)) ,((of 'rows) d))
														(Lsyl (!! lnsTrimsAt p n) (iand ,((of 'trims) d) (iand ,(nat-n d) (iand ,((of 'a 'anl 'anr 'anr) d) ,(snd (low d))))))))
												,(fst (at d 4)))))))))))))))))))))))
		(define F (add-theorem F 'lobSwapped `(,classes (a b set) (bound g g1 w o j e p n i set) ,@set-hyps) (str "(" given #") /\ paLT N G -> " (goes "H" env 128))
			`(!! iald g (skr_sets ,((below 1 (nat-of 'a) (nat-of 'b) (part 'anr)) k128 1 (rows vals) (λ (env)
				(let* ((k (after 1 k128)) (yes (then k)) (names (caddr yes)))
					(branch k 1 env 1
						(run-to 128 (map num names) (map (λ (x) ((seen env x) 1)) names)
							(list (number 'hQ) (object 'hB) (number 'hG) (number 'hP2) (object 'hA) (number 'hN) (number 'hP1) (object 'hF) (object 'hZ)) ((of 'runtime) 1)
							(all-of '(g) `(Lsyl (!! lobOrdered g1 w o j e p n hQ hB hG hP2 hA hN hP1 hF hZ hR) (iand
								(iand
									(iand (iand (iand (iand ,((of 'runtime) 1) ,((of 'stops) 1)) ,((of 'store) 1)) (iand ,((of 'b) 1) ,((of 'a) 1)))
										(iand ,((of 'result) 1) (Lsyl (!! lobTurn i) ,((of 'rows) 1))))
									,((of 'trims) 1))
								(Lsyl lobLess (iand (iand ,((nat-of 'a) 1) ,((nat-of 'b) 1)) ,((part 'anr) 1)))))))))))))))
		(define F (add-theorem F 'lobBits `(,classes (a b set) (bound g g1 w o j e p n i set) ,@set-hyps) (str given " -> " (goes "H" env 128))
			`(casesda (!! lobSwapped g g1 w o j e p n i ,@(map car set-hyps)) (!! lobOrdered g w o j e p n ,@(map car set-hyps)))))
))
