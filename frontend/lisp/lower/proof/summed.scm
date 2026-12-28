# The blocks `sum` and `added`: 2 integers by their digits and signs, from the new object to `return`
(define-library (frontend lisp lower proof summed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64)
		(only (frontend lisp lower proof slots) entered)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof lets) const below branch after seen then else-of lit difference and64 xor64)
		(only (frontend lisp lower proof digitloop) env-of any word far-digit)
		(only (frontend lisp lower proof digitnew) to-size new-digits)
		(prefix (only (frontend lisp lower proof digitnew) F) frontend/lisp/lower/proof/digitnew:)
		(prefix (only (frontend lisp lower proof signed) F) frontend/lisp/lower/proof/signed:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/summed"))
		(import-unit F frontend/lisp/lower/proof/digitnew:F)
		(import-unit F frontend/lisp/lower/proof/signed:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define mask 4294967295)
		(define (object h) (cons ANY `(La1i ,h)))
		(define (word-at nat d) (cons BV64 `(Lsyl abpD_natSet ,(nat d))))
		(define (part . path) (λ (d) (apply pth (cons (up d) path))))
		(define (part-of p . path) (λ (d) (apply pth (cons (p d) path))))
		(define (env0 vals) (map (λ (n) (list n (λ (d) (cadr (list-ref (entered (vals d)) (- n 1)))) #f)) (iota 1 1 (+ 1 (length (vals 1))))))
		(define (jump n names d env vals rt goal) (run-to n (map num names) (map (λ (x) ((seen env x) d)) names) vals rt (all-of '(g) goal)))

		# -- Bits

		(def F lz_bit ((F class)) wff #"F = mz \/ F = u1")
		(define (bit-case p body) (split p (body 0) (body 1)))
		(theorem F lzBitWord ((F class)) #"lz_bit F -> pNat F /\ paLT F u2"
			(bit-case 'Lid (λ (n) `(iand (mpbird (Lsyl bNatCong anr) ,(nat n)) (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt n 2)))))))
		(theorem F lzOnesSome ((F class) (bound u set)) #"lz_bit F -> E. u lz_ones F u"
			(split 'Lid (put-as 'u (num 0) '(orld (iand anlr anr))) (put-as 'u (num mask) '(orrd (iand anlr anr)))))
		(theorem F lzDiffersSome ((F Q class) (bound r set)) #"lz_bit F /\ lz_bit Q -> E. r lz_differs F Q r"
			(let ((row (λ (side in) `(,side (,in (iand (iand ,(snd (up 2)) ,(snd (up 1))) anr))))))
				(split 'anl
					(split (pth 'anl 'anr) (put-as 'r (num 0) (row 'orld 'orld)) (put-as 'r (num 1) (row 'orrd 'orld)))
					(split (pth 'anl 'anr) (put-as 'r (num 1) (row 'orrd 'orrd)) (put-as 'r (num 0) (row 'orld 'orrd))))))
		(theorem F lzDiffersBit ((F Q R class)) "lz_differs F Q R -> lz_bit R"
			(split 'Lid (split 'anr '(orld (Lsyl anr anr)) '(orld (Lsyl anr anr))) (split 'anr '(orrd (Lsyl anr anr)) '(orrd (Lsyl anr anr)))))

		# -- The ends of a sum, from `trim`

		(theorem F lzSumEndsI ((U I T P Y C L H M S X O Z N R F A B J class) (bound m a v set))
			(str "A. m A. a A. v (lz_sumIs N R F A B J m a v -> lz_trimsTo U I T P Y C L H M S X O Z m a v) -> lz_sumEnds U I T P Y C L H M S X O Z N R F A B J") 'Lid)
		(theorem F lzNoNumber ((U I T P Y C L H M X E A Z V G O N class) (bound h d set)) "~ pNat V -> lz_trimsTo U I T P Y C L H M (lm_rt (lm_one X) E) O A Z N G V"
			`(Lsyl (!! lzTrimsI h d) (!! iald h (!! iald d (exp (sylc absurd anl (Lsyl anl (Lsyl anr (Lsyl lz_digitsNat (Lsyl anr anr))))))))))
		(define low-n #"(pNat N /\ paLT N u8000000) /\ paLT mz N")
		(theorem F lzCountOne ((N class)) (str low-n #" -> ~ N = mz /\ paLT N u100000000") (proof (by lia :cert ((gt ((1 1))) ((0 1))))))
		(theorem F lzCountNext ((N class)) (str low-n #" -> ~ ms N = mz /\ paLT (ms N) u100000000") (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzCountEnds((M N class)) #"M = N -> (~ M = mz /\ paLT M u100000000 <-> ~ N = mz /\ paLT N u100000000)" (proof (by congr)))
		(theorem F lzEndCount ((N R F A Y J M G V class)) (str "(" low-n #") /\ lz_sumIs N R F A Y J M G V -> ~ M = mz /\ paLT M u100000000")
			(split 'anr `(mpbird (Lsyl lzCountEnds ,(pth 'anr 'anr 'anl 'anl)) (Lsyl lzCountNext ,(fst (up 1)))) `(mpbird (Lsyl lzCountEnds ,(pth 'anr 'anr 'anl)) (Lsyl lzCountOne ,(fst (up 1))))))
		(define runs "(lz_hasRuntime P /\\ lz_stops U I T P Y C L (lm_rt (lm_one X) E))")
		(define state "(lz_world U Y C L H M Z /\\ lz_cont Y C H K E)")
		(define ends-given (str "((" runs #" /\ " state #") /\ (" low-n #")) /\ (((pNat NA /\ pNat NB) /\ (lz_differs F Q R /\ lz_differs F D J)) /\ lz_total X NA F NB Q D)"))
		(theorem F lzSumEndsOf ((U I T P Y C L H M X E K Z O N R F Q D J NA NB class) (bound m a v h d set)
				(hX #"xSet X") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z") (hO #"xSet O"))
			(str ends-given " -> lz_sumEnds U I T P Y C L H M (lm_rt (lm_one X) E) O K Z N R F NA NB J")
			(let ((g (part 'anl 'anl 'anl)) (count (part 'anl 'anl 'anr)) (sums (part 'anl 'anr)))
				`(Lsyl (!! lzSumEndsI m a v) (!! iald m (!! iald a (!! iald v (exp ,(split '(La1i em)
					`(Lsyl (lz_toTrim hX hE hK hZ hO) (iand
						(iand ,(fst (g 1)) (iand ,(snd (g 1))
							(Lsyl lz_sumSigns (iand (iand (iand (iand ,(pth (sums 1) 'anl 'anl) anr) ,(pth (sums 1) 'anl 'anr)) ,(snd (sums 1))) ,(snd (up 1))))))
						(Lsyl lzEndCount (iand ,(count 1) ,(snd (up 1))))))
					'(Lsyl (!! lzNoNumber h d) anr)))))))))

		# -- The block `added`

		(theorem F lzAddingStart ((H G N E F R J X D class) (bound o y set)) #"lz_madeAt H G (ms N) D X /\ (pNat J /\ lz_bit R) -> lz_adding H G N E F R J X mz mz D J"
			`(!! opsUseNat y ,(nat 0) (Lsyl (!! lzAddingI o y) ,(map-ex '(o) `(Lsyl (!! ldlMadeE o) ,(fst (up 1)))
				(ex '(y) `(iand ,(fst 'anr) (iand ,(snd 'anr) (iand
					(mpbird (Lsyl lzDigitsC (iand ,refl ,(snd (at 2 1)))) (La1i lz_digitsNone))
					(mpbird (Lsyl lzSummedY ,(snd (at 2 1))) (Lsyl lz_summedNone ,(snd (up 2))))))))))))
		(define loop-given (str #"(lz_hasRuntime P /\ (lz_hasOctets H A p /\ lz_hasOctets H B q)) /\ ((lz_digits p N NA /\ lz_digits q W NB) /\ "
			#"(((paLT N u8000000 /\ ~ paLT N W) /\ lz_ones R Q) /\ lzAddRestAll U I T P Y C L H M S A N p q R J F O Z X Q W))"))
		(theorem F lzAddHas ((U I T P Y C L H M S A B N W R J F O Z X Q NA NB class) (p q set) (K class)
				(hA #"xSet A") (hB #"xSet B") (hR #"xSet R") (hF #"xSet F") (hO #"xSet O") (hZ #"xSet Z") (hX #"xSet X"))
			(str loop-given " -> pNat K -> lzAddLoopAll U I T P Y C L H M S A B N W p q R J F O Z X Q K")
			(with-dummies (c1 c2 c3 c4 c5 c6 c7 c8 c9 d1 d2 d3 d4 d5 d6 d7 d8 d9 e1 e2 e3 e4 e5) '(lzAddLoopOf hA hB hR hF hO hZ hX)))
		(define (goes store env n) (str "lz_goes U I T P Y C L " store " M " env " lzb_" (number->string n) " S"))
		(define env86 (env-of (any "X") (any "A") (word "N") (any "B") (word "W") (word "J") (word "R") (word "F") (any "O") (any "Z")))
		(define added-given (str #"((((lz_hasRuntime P /\ (lz_hasOctets H A p /\ lz_hasOctets H B q)) /\ ((lz_digits p N NA /\ lz_digits q W NB) /\ (paLT N u8000000 /\ ~ paLT N W))) /\ "
			#"(lz_bit R /\ (lz_bit F /\ lz_bit J))) /\ lz_sumEnds U I T P Y C L H M S X O Z N R F NA NB J) /\ lz_madeAt H r (ms N) s X"))
		(define k86 (body-of 86))
		(theorem F lzAdded ((U I T P Y C L H M S A B N W R J F O Z X NA NB class) (p q r s set) (bound g o y u v w t d i c k t1 d1 i1 c1 set)
				(hA #"xSet A") (hB #"xSet B") (hR #"xSet R") (hF #"xSet F") (hO #"xSet O") (hZ #"xSet Z") (hX #"xSet X") (hJ #"xSet J"))
			(str added-given " -> " (goes "r" env86 86))
			(let*
				((base (part 'anl 'anl 'anl)) (runtime (part-of base 'anl 'anl)) (octets (part-of base 'anl 'anr)) (digits (part-of base 'anr 'anl)) (sizes (part-of base 'anr 'anr))
					(bits (part 'anl 'anl 'anr)) (bit-r (part-of bits 'anl)) (bit-f (part-of bits 'anr 'anl)) (bit-j (part-of bits 'anr 'anr)) (ends (part 'anl 'anr)) (made (part 'anr))
					(nat-n (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,((part-of digits 'anl) d))))) (nat-w (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,((part-of digits 'anr) d)))))
					(word-of (λ (bit) (λ (d) `(Lsyl lzBitWord ,(bit d))))) (nat-r (part-of (word-of bit-r) 'anl)) (nat-f (part-of (word-of bit-f) 'anl)) (nat-j (part-of (word-of bit-j) 'anl))
					(ones (λ (d) (at d 2))) (nat-q (λ (d) `(Lsyl lzOnesNat ,(ones d)))) (low-q (λ (d) `(Lsyl lzDigitWide (Lsyl lzOnesWord ,(ones d)))))
					(minus (λ (d) (at d 3))) (nat-v (part-of minus 'anl 'anl 'anl))
					(numbers (λ (d) (list (object 'hX) (object 'hA) (word-at nat-n d) (object 'hB) (word-at nat-w d))))
					(rest (λ (d) `(Lsyl (!! ldrRestAll t d i c k t1 d1 i1 c1 hA hO hZ hX) (iand
						(iand (iand (iand ,(runtime d) ,(fst (octets d))) (iand ,(digits d) (iand ,(fst (sizes d)) (iand ,(ones d) ,(bit-f d))))) ,(ends d)) ,(snd (sizes d)))))))
				`(!! iald g (skr_sets ,(uses '(u) `(Lsyl (!! lzOnesSome u) ,(bit-r 1)) (uses '(v) `(Lsyl (!! lzSignMask v i w) ,(ones 2))
					((const 64 0) k86 3 (env0 (λ (d) (append (numbers d) (list (word-at nat-j d) (word-at nat-r d) (word-at nat-f d) (object 'hO) (object 'hZ))))) (λ (env)
						((difference (lit 0) nat-r nat-v (part-of minus 'anl 'anl 'anr) (part-of minus 'anl 'anr)) (after 1 k86) 3 env (λ (env)
							((const 64 mask) (after 2 k86) 3 env (λ (env)
								((and64 nat-v (lit mask) nat-q low-q (part-of minus 'anr)) (after 3 k86) 3 env (λ (env)
									(jump 87 '(11 6 1 2 3 4 5 7 8 9 10 14) 3 env
										(append (list (word-at (lit 0) 3) (word-at nat-j 3)) (numbers 3) (list (word-at nat-r 3) (word-at nat-f 3) (object 'hO) (object 'hZ) (word-at nat-q 3))) (runtime 3)
										`(Lmpd (iand (iand (iand ,(nat 0) (Dadd02 ,(nat-w 3))) (Lsyl lzBitWord ,(bit-j 3))) (Lsyl (!! lzAddingStart o y) (iand ,(made 3) (iand ,(nat-j 3) ,(bit-r 3)))))
											(Lsyl (!! lzAddLoopAt t1 d1 i1 c1 ,V ,V ,(num 0) hJ) (Lmpd ,(nat-w 3) (Lsyl (lzAddHas hA hB hR hF hO hZ hX)
												(iand (iand ,(runtime 3) ,(octets 3)) (iand ,(digits 3) (iand (iand ,(sizes 3) ,(ones 3)) ,(rest 3)))))))))))))))))))))))

		# -- The block `sum`

		(define env85 (env-of (any "A") (word "N") (word "F") (any "B") (word "W") (word "Q") (word "D") (any "K") (any "Z")))
		(define goes85 (str "lz_goes U I T P Y C L H M " env85 " lzb_85 (lm_rt (lm_one X) E)"))
		(define sum-given (str "((" runs #" /\ (" state #" /\ (lz_hasOctets H A p /\ lz_hasOctets H B q))) /\ ((lz_digits p N NA /\ lz_digits q W NB) /\ "
			#"((paLT N u8000000 /\ paLT W u8000000) /\ (paLT mz N /\ paLT mz W)))) /\ (lz_total X NA F NB Q D /\ (lz_bit F /\ (lz_bit Q /\ lz_bit D)))"))
		(define hyps '(hA hB hF hQ hD hX hE hK hZ))
		(define k85 (body-of 85))
		(theorem F lzMoreRoom ((N class)) #"pNat N /\ paLT N u8000000 -> paLT N u100000000 /\ paLT (ms N) u100000000" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lzBitWide ((F class)) #"lz_bit F -> paLT F word_mod64" '(Lsyl lzCarryWide lzBitWord))
		# the parts of GIVEN from its place G, and the arguments of the block
		(define (sum-parts g)
			(let*
				((digits (part-of g 'anl 'anr 'anl)) (sizes (part-of g 'anl 'anr 'anr)) (bits (part-of g 'anr 'anr)) (nat-of (λ (side) (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,((part-of digits side) d))))))
					(nat-bit (λ path (λ (d) `(Lsyl anl (Lsyl lzBitWord ,(apply pth (cons (bits d) path))))))))
				(list (part-of g 'anl 'anl 'anl) (part-of g 'anl 'anl 'anr 'anl) (part-of g 'anl 'anl 'anr 'anr) digits sizes (part-of g 'anr 'anl) bits (nat-of 'anl) (nat-of 'anr)
					(nat-bit 'anl) (nat-bit 'anr 'anl) (nat-bit 'anr 'anr))))
		(define (sum-vals nat-n nat-w nat-f nat-q nat-d)
			(λ (d) (list (object 'hA) (word-at nat-n d) (word-at nat-f d) (object 'hB) (word-at nat-w d) (word-at nat-q d) (word-at nat-d d) (object 'hK) (object 'hZ))))
		# the 1st number has as many digits as the 2nd one, or more
		(theorem F lzSumMore ((U I T P Y C L H M A B N W F Q D X E K Z NA NB class) (p q set) (bound g j r s e w o x y u v i t d c k t1 d1 i1 c1 m a h b set)
				(hA #"xSet A") (hB #"xSet B") (hF #"xSet F") (hQ #"xSet Q") (hD #"xSet D") (hX #"xSet X") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(str "(" sum-given #") /\ ~ paLT N W -> " goes85)
			(let*
				((g (part 'anl)) (parts (sum-parts g)) (get (λ (i) (list-ref parts i))) (runs (get 0)) (runtime (part-of runs 'anl)) (state (get 1)) (octets (get 2)) (digits (get 3)) (sizes (get 4)) (total (get 5)) (bits (get 6))
					(nat-n (get 7)) (nat-w (get 8)) (nat-f (get 9)) (nat-q (get 10)) (nat-d (get 11))
					(room (λ (d) `(Lsyl lzMoreRoom (iand ,(nat-n d) ,(pth (sizes d) 'anl 'anl))))) (next-n (λ (d) `(Lsyl pSuccNat ,(nat-n d))))
					# 2 and 3 have the bits, 4 the octets
					(carry (λ (d) (at d 2))) (turned (λ (d) (at d 3))) (bit-of (λ (differ) (λ (d) `(Lsyl lzDiffersBit ,(differ d)))))
					(nat-of (λ (differ) (λ (d) `(Lsyl anl (Lsyl lzBitWord ,((bit-of differ) d)))))) (wide-of (λ (differ) (λ (d) `(Lsyl lzBitWide ,((bit-of differ) d)))))
					(xor (λ (a b differ) (xor64 a b (nat-of differ) (wide-of differ) (λ (d) `(Lsyl lz_differsXor ,(differ d))))))
					(is-w (λ (d) (snd (at d 4)))) (nat-room (λ (d) `(Lsyl indNatCv ,(fst (at d 4))))) (object-o `(xSetP ,(num 1) ,V))
					(numbers (λ (d) `(iand (Lsyl anl (Lsyl anr (Lsyl lz_digitsNat ,(fst (digits d))))) (Lsyl anl (Lsyl anr (Lsyl lz_digitsNat ,(snd (digits d)))))))))
				`(!! iald g (skr_sets ,(uses '(j) `(Lsyl (!! lzDiffersSome j) (iand ,(fst (bits 1)) ,(pth (bits 1) 'anr 'anr)))
					(uses '(r) `(Lsyl (!! lzDiffersSome r) (iand ,(fst (bits 2)) ,(pth (bits 2) 'anr 'anl))) `(!! opsUseNat w (Lsyl lz_digitPlaceNat ,(next-n 3))
						,((below 0 nat-n nat-w (part 'anr)) k85 4 (env0 (sum-vals nat-n nat-w nat-f nat-q nat-d)) (λ (env)
							(let ((k (else-of (after 1 k85)))) (branch (after 1 k85) 4 env 0
								((const 64 0) k 4 env (λ (env) ((const 64 1) (after 1 k) 4 env (λ (env)
									((far-digit nat-n (part-of room 'anl)) (after 2 k) 4 env (λ (env)
										((to-size next-n (part-of room 'anr) is-w) (after 3 k) 4 env (λ (env)
											((xor nat-f nat-d carry) (after 5 k) 4 env (λ (env) ((xor nat-f nat-q turned) (after 6 k) 4 env (λ (env)
												(new-digits 'o 's 'e (after 7 k) 4 env
													(list (object 'hA) (word-at nat-n 4) (object 'hB) (word-at nat-w 4) (word-at (nat-of carry) 4) (word-at (nat-of turned) 4) (word-at nat-f 4) (object 'hK) (object 'hZ))
													runtime (part-of runs 'anr) (λ (d) `(Lsyl anl (Lsyl lzWorldE ,(fst (state d))))) next-n is-w
													(λ (d)
														`(Lsyl (!! lzAdded b x y u v h t d i c k t1 d1 i1 c1 hA hB ,V hF hK hZ ,object-o ,V) (iand (iand
															(iand (iand (iand ,(runtime d) ,(octets d)) (iand ,(digits d) (iand ,(pth (sizes d) 'anl 'anl) ,(snd (up d)))))
																(iand ,((bit-of turned) d) (iand ,(fst (bits d)) ,((bit-of carry) d))))
															(Lsyl (!! lzSumEndsOf m a v h d hX hE hK hZ ,object-o) (iand (iand (iand ,(runs d) ,(state d)) (iand (iand ,(nat-n d) ,(pth (sizes d) 'anl 'anl)) ,(pth (sizes d) 'anr 'anl)))
																(iand (iand ,(numbers d) (iand ,(turned d) ,(carry d))) ,(total d)))))
															,(fst 'anr))))))))))))))))))))))))))))

		# -- The numbers in the other order

		(define (total-row a b c d p f q r) (str "((lz_parts " p " " f " " a " " b #" /\ lz_parts " q " " r " " c " " d #") /\ lp_diff X (pAdd (pAdd " a " " c ") T) (pAdd " b " " d "))"))
		(define (flipped a b c d) (total-row a b c d "B" "Q" "A" "F"))
		(theorem F lzTotalI ((X A F B Q T class) (bound e f h k set)) (str "E. e E. f E. h E. k " (flipped "e" "f" "h" "k") " -> lz_total X B Q A F T") 'Lid)
		(theorem F lzTotalRowC ((X A F B Q T class) (a b c d e f h k set)) (str #"(e = c /\ f = d) /\ (h = a /\ k = b) -> (" (flipped "e" "f" "h" "k") " <-> " (flipped "c" "d" "a" "b") ")") (proof (by congr)))
		(theorem F lzPartsNat ((N P A B class)) #"pNat N /\ lz_parts N P A B -> pNat A /\ pNat B"
			(let ((row (λ (a b) `(iand (mpbird (Lsyl bNatCong ,(pth 'anr 'anr 'anl)) ,a) (mpbird (Lsyl bNatCong ,(pth 'anr 'anr 'anr)) ,b)))) (n (pth 'anl 'anl)))
				(split 'anr (row n (nat 0)) (row (nat 0) `(Lsyl pSuccNat ,n)))))
		(theorem F lzOtherFirst((A C T class)) #"pNat A /\ pNat C -> pAdd (pAdd A C) T = pAdd (pAdd C A) T" '(Lsyl Taddeq1 (Daddcom anl anr)))
		(theorem F lzTotalTurn ((X A F B Q T class) (bound a b c d e f h k set)) #"(pNat A /\ pNat B) /\ lz_total X A F B Q T -> lz_total X B Q A F T"
			(uses '(a b c d) '(Lsyl (!! lzTotalE a b c d) anr)
				(let*
					((parts (pth 'anr 'anl)) (first `(Lsyl lzPartsNat (iand ,(pth (up 1) 'anl 'anl) ,(fst parts)))) (last `(Lsyl lzPartsNat (iand ,(pth (up 1) 'anl 'anr) ,(snd parts))))
						(turned `(iand (iand ,(snd parts) ,(fst parts)) (mpbid (Lsyl lzDiffC (iand (Lsyl lzOtherFirst (iand ,(fst first) ,(fst last))) (Daddcom ,(snd first) ,(snd last)))) ,(snd 'anr)))))
					`(Lsyl (!! lzTotalI e f h k) ,(put-as 'e V (put-as 'f V (put-as 'h V (put-as 'k V
						`(mpbird (Lsyl lzTotalRowC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (Lsyl ,turned ,(up 4)))))))))))
		(theorem F lzOtherLess ((N W class)) #"(pNat N /\ pNat W) /\ paLT N W -> ~ paLT W N" (proof (by lia :cert ((0 1)))))

		(define more-names '(j r s e w o x y u v i t d c k t1 d1 i1 c1 m a h b))
		(theorem F lzToSum ((U I T P Y C L H M A B N W F Q D X E K Z NA NB class) (p q set) (bound g j r s e w o x y u v i t d c k t1 d1 i1 c1 m a h b set)
				(hA #"xSet A") (hB #"xSet B") (hF #"xSet F") (hQ #"xSet Q") (hD #"xSet D") (hX #"xSet X") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (str sum-given " -> " goes85)
			(let*
				((g (part 'anl)) (parts (sum-parts g)) (get (λ (i) (list-ref parts i))) (runs (get 0)) (state (get 1)) (octets (get 2)) (digits (get 3)) (sizes (get 4)) (total (get 5)) (bits (get 6))
					(nat-n (get 7)) (nat-w (get 8)) (nat-f (get 9)) (nat-q (get 10)) (nat-d (get 11)) (turn (λ (p) `(iand ,(snd p) ,(fst p))))
					(number (λ (side) `(Lsyl anl (Lsyl anr (Lsyl lz_digitsNat ,((part-of digits side) 1)))))))
				(split '(La1i em)
					`(!! iald g (skr_sets ,((below 1 nat-n nat-w (part 'anr)) k85 1 (env0 (sum-vals nat-n nat-w nat-f nat-q nat-d)) (λ (env)
						(branch (after 1 k85) 1 env 1
							(jump 85 '(4 5 6 1 2 3 7 8 9) 1 env
								(list (object 'hB) (word-at nat-w 1) (word-at nat-q 1) (object 'hA) (word-at nat-n 1) (word-at nat-f 1) (word-at nat-d 1) (object 'hK) (object 'hZ)) (fst (runs 1))
								`(Lsyl (!! lzSumMore g ,@more-names hB hA hQ hF hD hX hE hK hZ) (iand
									(iand
										(iand (iand ,(runs 1) (iand ,(state 1) ,(turn (octets 1)))) (iand ,(turn (digits 1)) (iand ,(turn (fst (sizes 1))) ,(turn (snd (sizes 1))))))
										(iand (Lsyl (!! lzTotalTurn a b c d e x h k) (iand (iand ,(number 'anl) ,(number 'anr)) ,(total 1)))
											(iand ,(pth (bits 1) 'anr 'anl) (iand ,(fst (bits 1)) ,(pth (bits 1) 'anr 'anr)))))
									(Lsyl lzOtherLess (iand (iand ,(nat-n 1) ,(nat-w 1)) ,(snd (up 1))))))))))))
					`(!! lzSumMore g ,@more-names ,@hyps))))
		(theorem F pub lz_toSum ((U I T P Y C L H M A B N W F Q D X E K Z NA NB class) (p q set)
				(hA #"xSet A") (hB #"xSet B") (hF #"xSet F") (hQ #"xSet Q") (hD #"xSet D") (hX #"xSet X") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (str sum-given " -> " goes85)
			(with-dummies (b1 b2 b3 b4 b5 b6 b7 b8 b9 c1 c2 c3 c4 c5 c6 c7 c8 c9 d1 d2 d3 d4 d5 d6) `(lzToSum ,@hyps)))
))
