# The loop `each-digit`: a new object gets the digits of `band`, `bior` or `bxor` of 2 integers, each round turns the digits of the
# negative ones
(define-library (frontend lisp lower proof eachdigit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 run-do)
		(only (frontend lisp lower proof slots) entered)
		(only (frontend lisp dialect every) every induct)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof digitops) read-digit write-digit)
		(only (frontend lisp lower proof digitloop) object number part goes env-of any word far-digit far-place made-env shifted)
		(only (frontend lisp lower proof lets) const equal below split-at branch after seen then else-of lit and64 or64 xor64)
		(prefix (only (frontend lisp lower proof digitbits) F) frontend/lisp/lower/proof/digitbits:)
		(prefix (only (frontend lisp lower proof digitturn) F) frontend/lisp/lower/proof/digitturn:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/eachdigit"))
		(import-unit F frontend/lisp/lower/proof/digitbits:F)
		(import-unit F frontend/lisp/lower/proof/digitturn:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (natv p) `(Lsyl indNatCv ,p))
		(define (part-of p . path) (λ (d) (apply pth (cons (p d) path))))
		(define (word-at nat d) (cons BV64 `(Lsyl abpD_natSet ,(nat d))))

		(theorem F lbeIndex ((J K N class)) #"((pNat J /\ pNat K) /\ pAdd J (ms K) = N) /\ paLT N u20000000 -> (paLT J N /\ paLT J u100000000) /\ pAdd (ms J) K = N" (proof (by lia :cert ((((0 1)) ((0 1) (1 1))) ((0 1))))))
		(theorem F lbeMsC ((A B class)) #"A = B -> (xSet (ms A) <-> xSet (ms B))" (proof (by congr)))
		(theorem F lbeMsSet ((N class) (hn #"xSet N")) #"xSet (ms N)" '(ax_mp tru (!! opsUse n1 (La1i hn) (mpbid (Lsyl lbeMsC anr) (La1i obl_msSet)))))
		(theorem F lbeLowC ((D I J O class)) "I = J -> (lz_lowDigits D I O <-> lz_lowDigits D J O)" (proof (by congr)))

		# -- The state between 2 rounds

		(define fixed '(U I T P Y C L H M S O Q A N B G F Z R D1 D2 D3 W))
		(define tail (list (any "O") (word "Q") (any "A") (word "N") (any "B") (word "G") (any "F") (any "Z") (word "R") (word "D1") (word "D2") (word "D3")))
		(define (env132 j) (apply env-of (cons (word j) tail)))
		(define (env133 b j) (apply env-of (cons (word b) (append tail (list (word j))))))
		(define (body k h d j) (str "(lz_madeAt H " h " N " d #" O /\ lz_lowDigits " d " " j #" W) /\ (pNat " j #" /\ pAdd " j " " k " = N) -> " (goes h (env132 j) 132)))
		(define F (every F 'lbeLoop fixed '(h d f) body))
		(define all-args " U I T P Y C L H M S O Q A N B G F Z R D1 D2 D3 W ")
		(define set-hyps
			'((hO #"xSet O") (hQ #"xSet Q") (hA #"xSet A") (hN #"xSet N") (hB #"xSet B") (hG #"xSet G") (hF #"xSet F") (hZ #"xSet Z") (hR #"xSet R")
				(hD1 #"xSet D1") (hD2 #"xSet D2") (hD3 #"xSet D3")))
		(define hyps (map car set-hyps))
		(define tail-vals
			(list (object 'hO) (number 'hQ) (object 'hA) (number 'hN) (object 'hB) (number 'hG) (object 'hF) (object 'hZ) (number 'hR) (number 'hD1) (number 'hD2) (number 'hD3)))
		# the arguments of a block, whose types and sets are (VALS D) at depth D
		(define (args-of vals) (map (λ (n) (list n (λ (d) (cadr (list-ref (entered (vals d)) (- n 1)))) #f)) (iota 1 1 (+ 1 (length (vals 0))))))
		# the jump K to block N, whose first depth is D
		(define (jump n k d env vals rt goal)
			(let ((names (caddr k))) (run-to n (map num names) (map (λ (x) ((seen env x) d)) names) vals rt (all-of '(g) goal))))
		(define set-j '((hJ #"xSet J")))

		# -- The end of a round: the digit C1 of the result is what the op gives, turned by R

		(define given-end
			(str #"((lz_hasRuntime P /\ lbeLoopAll" all-args #"k) /\ ((lz_madeAt H h N d O /\ lz_lowNext d J W C1) /\ (((pNat J /\ pNat k) /\ pAdd J (ms k) = N) /\ paLT N u20000000))) /\ "
				#"((lz_inverse R U1 lz_base C1 /\ (pNat U1 /\ paLT U1 lz_base)) /\ lz_ones R D3)"))
		(define end-classes '(U I T P Y C L H M S O Q A N B G F Z R D1 D2 D3 W J U1 C1 class))
		(define (vals133 nat-b j d) (append (cons (word-at nat-b d) tail-vals) (list (number j))))
		(define F (add-theorem F 'lbeEnd `(,end-classes (h d k set) (bound g o e m x y z h1 d1 f1 set) ,@set-hyps ,@set-j) (str given-end " -> " (goes "h" (env133 "U1" "J") 135))
			(let*
				((g (λ path (apply part (cons 'anl path)))) (loop (g 'anl 'anr)) (made (λ (d) (at d 2))) (next (g 'anr 'anl 'anr)) (sum (g 'anr 'anr)) (nat-j (g 'anr 'anr 'anl 'anl 'anl))
					(index (λ (d) `(Lsyl lbeIndex ,(sum d)))) (low-j (part-of index 'anl 'anr)) (turned (part 'anr 'anl)) (ones (part 'anr 'anr)) (nat-u (part-of turned 'anr 'anl))
					(digit (λ (d) `(Lsyl anl (Lsyl (!! ldbNextE x y) ,(next d))))) (k (body-of 135)) (off 3))
				`(!! iald g (skr_sets ,(uses '(o) `(Lsyl (!! ldlMadeE o) ,((g 'anr 'anl 'anl) 1))
					((const 64 1) k 2 (args-of (λ (d) (vals133 nat-u 'hJ d))) (λ (env)
						((far-place nat-j low-j) (after 1 k) 2 env (λ (env)
							((xor64 nat-u (λ (d) `(Lsyl lzOnesNat ,(ones d))) (part-of digit 'anl) (λ (d) `(Lsyl lzDigitWide ,(digit d)))
									(λ (d) `(Lsyl lz_maskXor (iand ,((part-of turned 'anr) d) (iand ,((part-of turned 'anl) d) ,(ones d)))))) (after 3 k) 2 env (λ (env)
								(uses '(e m) (write-digit 'e 'm (after 4 k) 2 (made-env env 2 (λ (d) (fst (made d)))) (λ (d) (snd (made d))) (λ (d) `(iand ,(nat-j d) ,((part-of index 'anl 'anl) d))) digit)
									(run-do (after 4 k) (fst 'anr) `(skr_sets ,(let ((abs (λ (f) (λ (d) (f (+ d off))))) (wrote (λ (d) (snd (at d 3)))))
										((far-digit (abs nat-j) (abs low-j)) (after 5 k) 1 (shifted env off) (λ (env)
											(jump 132 (after 6 k) 1 env (cons (number '(lbeMsSet hJ)) tail-vals) ((g 'anl 'anl) 4)
												`(Lmpd
													(iand
														(iand (Lsyl (!! ldlMadeI o) ,(ex '(o) `(iand ,(fst (made 4)) ,(fst (wrote 4)))))
															(Lsyl (!! ldbPut x y z) (iand ,(next 4) (iand ,(snd (snd (wrote 4))) ,(fst (snd (wrote 4)))))))
														(iand (Lsyl pSuccNat ,(nat-j 4)) ,(snd (index 4))))
													(Lsyl (!! lbeLoopAt h1 d1 f1 ,V ,V (lbeMsSet hJ)) ,(loop 4))))))))))))))))))))))
		(define F (add-theorem F 'lbeEndOn `(,end-classes (h d k set) (bound g g1 o e m x y z h1 d1 f1 set) ,@set-hyps ,@set-j) (str given-end " -> " (goes "h" (env133 "U1" "J") 134))
			(let ((vals (λ (d) (vals133 (part 'anr 'anl 'anr 'anl) 'hJ d))))
				`(!! iald g (skr_sets ,(jump 135 (body-of 134) 1 (args-of vals) (vals 1) ((part 'anl 'anl 'anl) 1) `(Lsyl (!! lbeEnd g1 o e m x y z h1 d1 f1 ,@hyps hJ) anl)))))))

		# -- The op on 1 digit of each number, B1 is 0 behind the last one of the 2nd

		(define op-text #"((Q = lp_band /\ abp_isAnd u40 S1 S2 U1) \/ (Q = lp_bior /\ abp_isOr u40 S1 S2 U1)) \/ (Q = lp_bxor /\ abp_isXor u40 S1 S2 U1)")
		(define given-digit
			(str "((" given-end #") /\ ((lz_hasOctets h A a /\ lz_digitAt a J A1) /\ ((lz_inverse P1 A1 lz_base S1 /\ paLT S1 lz_base) /\ lz_ones P1 D1))) /\ "
				#"(((pNat B1 /\ paLT B1 lz_base) /\ ((lz_inverse P2 B1 lz_base S2 /\ paLT S2 lz_base) /\ lz_ones P2 D2)) /\ (" op-text "))"))
		(define digit-classes (append (reverse (cdr (reverse end-classes))) '(A1 B1 S1 S2 P1 P2 class)))
		(define end-names '(o e m x y z h1 d1 f1))
		(define F (add-theorem F 'lbeDigit `(,digit-classes (a h d k set) (bound g g1 g2 ,@end-names set) ,@set-hyps ,@set-j) (str given-digit " -> " (goes "h" (env133 "B1" "J") 133))
			(let*
				((end (part 'anl 'anl)) (nat-j (part-of end 'anl 'anr 'anr 'anl 'anl 'anl)) (low-j (λ (d) (pth `(Lsyl lbeIndex ,((part-of end 'anl 'anr 'anr) d)) 'anl 'anr)))
					(made (λ (d) (at d 2))) (store (λ (d) `(Lsyl lz_countingStore ,(snd (made d))))) (a (part 'anl 'anr 'anl)) (word-a (part-of a 'anr 'anl 'anr)) (word-b (part 'anr 'anl 'anl))
					(turned-a (part 'anl 'anr 'anr)) (turned-b (part 'anr 'anl 'anr))
					(nat-s (λ (t) (part-of t 'anl 'anl 'anl)))
					(turn (λ (w t) (xor64 (part-of w 'anl) (λ (d) `(Lsyl lzOnesNat ,((part-of t 'anr) d))) (nat-s t) (λ (d) `(Lsyl lzDigitWide (iand ,((nat-s t) d) ,((part-of t 'anl 'anr) d))))
						(λ (d) `(Lsyl lz_maskXor (iand ,(w d) (iand ,((part-of t 'anl 'anl) d) ,((part-of t 'anr) d))))))))
					(word-u (part-of end 'anr 'anl 'anr)) (nat-u (part-of word-u 'anl)) (k (body-of 133)))
				# the op KIND, whose number is N, in a context of depth D that ends with what it says; TESTS are the numbers before it
				(define (by kind n d tests to end-by)
					(let* ((fact (λ (e) 'anr)) (is (λ (e) (fst (fact e)))) (nat-q (λ (e) `(mpbird (Lsyl bNatCong ,(is e)) ,(nat n)))))
						(λ (k env)
							(let loop ((k k) (env env) (tests tests) (first #true))
								(define (test k env)
									((equal 64 (if (= (car tests) n) 1 0) nat-q (lit (car tests)) (if (= (car tests) n) is (λ (e) `(mpbird (noteqd (Lsyl Teqeq1 ,(is e))) (La1i ,(ne n (car tests))))))) k d env (λ (env)
										(let ((k (after 1 k))) (branch k d env (if (= (car tests) n) 1 0)
											(if (= (car tests) n) (last (then k) env) (loop (else-of k) env (cdr tests) #false)))))))
								(define (last k env)
									((kind (nat-s turned-a) (nat-s turned-b) nat-u (λ (e) `(Lsyl lzDigitWide ,(word-u e))) (λ (e) (snd (fact e)))) k d env (λ (env)
										(jump to (after 1 k) d env (vals133 nat-u 'hJ d) ((part-of end 'anl 'anl 'anl) d) `(Lsyl (!! ,@end-by ,@end-names ,@hyps hJ) ,(end d))))))
								(cond ((null? tests) (last k env)) (first (test k env)) (else ((const 64 (car tests)) k d env (λ (env) (test (after 1 k) env)))))))))
				`(!! iald g (skr_sets ,(uses '(o) `(Lsyl (!! ldlMadeE o) ,((part-of end 'anl 'anr 'anl 'anl) 1))
					((const 64 28) k 2 (args-of (λ (d) (vals133 (part-of word-b 'anl) 'hJ d))) (λ (env) ((const 64 1) (after 1 k) 2 env (λ (env)
						((far-place nat-j low-j) (after 2 k) 2 env (λ (env)
							((read-digit (λ (d) (pth (store d) 'anl 'anl)) (part-of a 'anl) (part-of a 'anr)) (after 4 k) 2 env (λ (env)
								((turn word-a turned-a) (after 5 k) 2 env (λ (env)
									((turn word-b turned-b) (after 6 k) 2 env (λ (env)
										(let ((k (after 7 k)))
											(split ((part 'anr 'anr) 2)
												(split 'anr ((by and64 28 4 '(28) 135 '(lbeEnd g1)) k env) ((by or64 29 4 '(28 29) 134 '(lbeEndOn g1 g2)) k env))
												((by xor64 30 3 '(28 29) 134 '(lbeEndOn g1 g2)) k env)))))))))))))))))))))

		# -- The loop

		(define (row op) (str "Q = " op #" /\ lp_bits " op " I1 I2 I3"))
		(define rows-text (str "((" (row "lp_band") #") \/ (" (row "lp_bior") #")) \/ (" (row "lp_bxor") ")"))
		(define given
			(str #"(((lz_hasRuntime P /\ ((lz_hasOctets H A a /\ lz_digits a N X1) /\ (lz_hasOctets H B b /\ lz_digits b G X2))) /\ (~ paLT N G /\ paLT N u20000000)) /\ "
				#"((((lz_ones P1 D1 /\ lz_ones P2 D2) /\ lz_ones R D3) /\ ((((pNat X1 /\ lz_signs I1 X1 P1) /\ (pNat X2 /\ lz_signs I2 X2 P2)) /\ (pNat W /\ lz_signs I3 W R)) /\ (" rows-text "))) /\\ "
				#"(paLT W (lz_weight N) /\ lz_trimsTo U I T P Y C L H M S O F Z N R W)))"))
		(define loop-classes '(U I T P Y C L H M S O Q A N B G F Z R D1 D2 D3 W X1 X2 P1 P2 I1 I2 I3 class))
		(define (state k h d j) (str "((lz_madeAt H " h " N " d #" O /\ lz_lowDigits " d " " j #" W) /\ (pNat " j #" /\ pAdd " j " " k " = N))"))
		(define given-step (str "((" given #" /\ pNat k) /\ lbeLoopAll" all-args "k)"))
		# what GIVEN has, by the path to it
		(define (facts base)
			(let ((g (λ path (apply part (append base path)))))
				(λ (what)
					(case what
						((runtime) (g 'anl 'anl 'anl)) ((a) (g 'anl 'anl 'anr 'anl)) ((b) (g 'anl 'anl 'anr 'anr)) ((most) (g 'anl 'anr 'anl)) ((low) (g 'anl 'anr 'anr))
						((ones1) (g 'anr 'anl 'anl 'anl 'anl)) ((ones2) (g 'anr 'anl 'anl 'anl 'anr)) ((ones3) (g 'anr 'anl 'anl 'anr))
						((int1) (g 'anr 'anl 'anr 'anl 'anl 'anl)) ((int2) (g 'anr 'anl 'anr 'anl 'anl 'anr)) ((int3) (g 'anr 'anl 'anr 'anl 'anr)) ((rows) (g 'anr 'anl 'anr 'anr))
						((less) (g 'anr 'anr 'anl)) (else (g 'anr 'anr 'anr))))))
		(define round-names '(p q e1 e2 u i l x3 y3 c3))
		(define F (add-theorem F 'lbeRound `(,(append (reverse (cdr (reverse loop-classes))) '(J B1 class)) (a b h d k set) (bound g g1 g2 ,@end-names ,@round-names set) ,@set-hyps ,@set-j)
			(str "(" given-step #" /\ " (state "(ms k)" "h" "d" "J") #") /\ lz_digitIs X2 J B1 -> " (goes "h" (env133 "B1" "J") 133))
			(let*
				((f (facts '(anl anl anl anl))) (nat-k (part 'anl 'anl 'anl 'anr)) (loop (part 'anl 'anl 'anr)) (made (part 'anl 'anr 'anl 'anl)) (written (part 'anl 'anr 'anl 'anr)) (at-j (part 'anl 'anr 'anr)) (nat-j (part-of at-j 'anl)) (digit-b (part 'anr))
					(sum (λ (d) `(iand (iand (iand ,(nat-j d) ,(nat-k d)) ,((part-of at-j 'anr) d)) ,((f 'low) d)))) (in-n (λ (d) (pth `(Lsyl lbeIndex ,(sum d)) 'anl 'anl)))
					(word-b (λ (d) `(Lsyl ,(pth 'anl 'anr) (Lsyl (!! ldbDigitE l c3) ,(digit-b d)))))
					(read (λ (d) (at d 2))) (next (λ (d) (at d 3))) (word-c (λ (d) `(Lsyl anl (Lsyl (!! ldbNextE l c3) ,(next d)))))
					(turned (λ (n) (λ (d) (at d n)))) (some (λ (ones word d) `(Lsyl (!! lzInverseSome i) (iand ,((f ones) d) ,(word d)))))
					(side (λ (int n digit) `(iand (iand ,((f int) 6) ,(fst ((turned n) 6))) ,digit)))
					(sides `(iand (iand
							,(side 'int1 4 `(Lsyl (!! ldbRead l c3 x3 y3) (iand ,(snd ((f 'a) 6)) (iand ,(in-n 6) ,(read 6)))))
							,(side 'int2 5 (digit-b 6))) ,(side 'int3 6 `(Lsyl (!! ldbNextIs l c3) ,(next 6))))))
				(uses '(o) `(Lsyl (!! ldlMadeE o) ,(made 0))
					(uses '(p) `(Lsyl (!! lz_digitsRead p) (iand ,(snd ((f 'a) 1)) (iand ,(nat-j 1) ,(in-n 1))))
						(uses '(q) `(Lsyl (!! ldbLowNext q l c3 i x3 y3 u) ,(written 2))
							(uses '(e1) `(Lsyl (!! lzTurnedE e1) ,(some 'ones1 (λ (d) (pth (read d) 'anl 'anr)) 3))
								(uses '(e2) `(Lsyl (!! lzTurnedE e2) ,(some 'ones2 word-b 4))
									(uses '(u) `(Lsyl (!! lzTurnedE u) ,(some 'ones3 word-c 5))
										(note sides
											(let*
												((turned-by (λ (ones n) `(iand ,((turned n) 7) ,((f ones) 7)))) (word-u ((turned 6) 7))
													(op (λ (rule) `(iand (Lsyl anl anr) (Lsyl (!! ,rule i l c3) (iand ,(at 9 7) (Lsyl anr anr))))))
													(op1 (λ (rule) `(iand (Lsyl anl anr) (Lsyl (!! ,rule i l c3) (iand ,(at 8 7) (Lsyl anr anr)))))))
												`(Lsyl (!! lbeDigit g g1 g2 ,@end-names ,@hyps hJ) (iand
													(iand
														(iand
															(iand (iand ,((f 'runtime) 7) ,(loop 7)) (iand (iand ,(made 7) ,(next 7)) ,(sum 7)))
															(iand (iand (Lsyl ldbTurnBack (iand ,(fst (word-c 7)) ,(fst word-u))) (iand ,(pth word-u 'anl 'anl) ,(snd word-u))) ,((f 'ones3) 7)))
														(iand (iand (Lsyl lz_hasOctetsKeep (iand ,(fst ((f 'a) 7)) (Lsyl anr (Lsyl lz_countingStore ,(snd (at 7 1)))))) ,(read 7)) ,(turned-by 'ones1 4)))
													(iand (iand ,(word-b 7) ,(turned-by 'ones2 5))
														,(split ((f 'rows) 7)
															`(orld ,(split 'anr `(orld ,(op 'ldbDigitand)) `(orrd ,(op 'ldbDigitor))))
															`(orrd ,(op1 'ldbDigitxor)))))))))))))))))

		(define loop-names (append '(g g1 g2) end-names round-names '(o1 p1)))
		(define F (add-theorem F 'lbeLoop0 `(,loop-classes (a b h d f set) (bound ,@loop-names set) ,@set-hyps) (str given " -> " (state "mz" "h" "d" "f") " -> " (goes "h" (env132 "f") 132))
			(let*
				((k (body-of 132)) (of (facts '(anl))) (nat-f (part 'anr 'anr 'anl)) (total (part 'anr 'anr 'anr)) (nat-n (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,(snd ((of 'a) d))))))
					(vals (λ (d) (cons (word-at nat-f d) tail-vals))))
				`(exp (!! iald g (skr_sets ,(note `(mEqTrd (opsSym (Dadd02 ,(nat-f 1))) ,(total 1))
					((const 64 0) k 2 (args-of vals) (λ (env)
						((equal 64 1 nat-f nat-n (λ (d) (at d 2))) (after 1 k) 2 env (λ (env)
							(let ((k (after 2 k)))
								(branch k 2 env 1 (jump 71 (then k) 2 env (list (object 'hO) (number 'hN) (number 'hR) (object 'hF) (object 'hZ)) ((of 'runtime) 2)
									`(Lsyl (!! lzTrimsAt h1 d1) (iand ,((of 'trims) 2) (iand ,((part 'anr 'anl 'anl) 2)
										(Lsyl (!! ldbEnd l x y) (iand (mpbid (Lsyl lbeLowC ,(at 2 2)) ,((part 'anr 'anl 'anr) 2)) ,((of 'less) 2))))))))))))))))))))
		(define F (add-theorem F 'lbeLoopS `(,loop-classes (a b h d f k set) (bound ,@loop-names set) ,@set-hyps) (str given-step " -> " (state "(ms k)" "h" "d" "f") " -> " (goes "h" (env132 "f") 132))
			(let*
				((k (body-of 132)) (of (facts '(anl anl anl))) (nat-k (part 'anl 'anl 'anr)) (nat-f (part 'anr 'anr 'anl)) (total (part 'anr 'anr 'anr)) (made (part 'anr 'anl 'anl)) (whole (λ (d) `(iand ,((part 'anl) d) ,((part 'anr) d))))
					(nat-of (λ (what) (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,(snd ((of what) d))))))) (index (λ (d) (at d 2)))
					(vals (λ (d) (cons (word-at nat-f d) tail-vals)))
					(round (λ (nat-b k d env digit)
						(jump 133 k d env (vals133 nat-b V d) ((of 'runtime) d)
							`(Lsyl (!! lbeRound g g1 g2 ,@end-names ,@round-names ,@hyps ,V) (iand ,(whole d) ,digit))))))
				`(exp (!! iald g (skr_sets ,(note `(Lsyl lbeIndex (iand (iand (iand ,(nat-f 1) ,(nat-k 1)) ,(total 1)) ,((of 'low) 1)))
					((const 64 0) k 2 (args-of vals) (λ (env)
						((equal 64 0 nat-f (nat-of 'a) (λ (d) `(Lsyl lzLessNot (iand ,(nat-f d) ,(pth (index d) 'anl 'anl))))) (after 1 k) 2 env (λ (env)
							(let ((k (after 2 k)))
								(branch k 2 env 0
									(split-at below (else-of k) 2 env nat-f (nat-of 'b)
										(λ (k d env)
											(uses '(o1) `(Lsyl (!! ldlMadeE o1) ,(made d))
												(uses '(p1) `(Lsyl (!! lz_digitsRead p1) (iand ,(snd ((of 'b) (+ d 1))) (iand ,(nat-f (+ d 1)) ,(at (+ d 1) 3))))
													(let ((d (+ d 2)) (store (λ (d) `(Lsyl lz_countingStore ,(snd (at d 4))))) (digit (λ (d) (at d 5))))
														((const 64 1) k d env (λ (env)
															((far-place nat-f (λ (d) (pth (index d) 'anl 'anr))) (after 1 k) d env (λ (env)
																((read-digit (λ (d) (pth (store d) 'anl 'anl)) (λ (d) `(Lsyl lz_hasOctetsKeep (iand ,(fst ((of 'b) d)) ,(snd (store d))))) digit) (after 3 k) d env (λ (env)
																	(round (λ (d) (pth (digit d) 'anl 'anr 'anl)) (after 4 k) d env
																		`(Lsyl (!! ldbRead l c3 x3 y3) (iand ,(snd ((of 'b) d)) (iand ,(at d 3) ,(digit d)))))))))))))))
										(λ (k d env)
											(round (λ (_) (nat 0)) k d env `(Lsyl (!! ldbNone l h1 e1 x3) (iand ,(snd ((of 'b) d)) (iand ,(nat-f d) ,(at d 3))))))))))))))))))))

		(define step-names '(t1 d2 i1))
		(define F (induct F 'lbeLoop `(,loop-classes (a b set) ,@set-hyps) fixed '(h d f) `(,@loop-names ,@step-names) given `(!! lbeLoop0 ,@loop-names ,@hyps) `(!! lbeLoopS ,@loop-names ,@hyps)))
		(define dummies '(z1 z2 z3 z4 z5 z6 z7 z8 z9 y1 y2 y4 y5 y6 y7 y8 y9 x1 x2 x4 x5 x6 x7 x8 x9 w1 w2 w3 w4 w5 w6 w7))
		(define F (add-theorem F 'lbeHas `(,loop-classes (K class) (a b set) ,@set-hyps) (str given " -> pNat K -> lbeLoopAll" all-args "K")
			(with-dummies ,dummies `(lbeLoopOf ,@hyps))))
		(define F (add-theorem F 'lbeEach `(,loop-classes (a b h d set) (bound h1 d1 f1 l x set) ,@set-hyps) (str given #" /\ lz_madeAt H h N d O -> " (goes "h" (env132 "mz") 132))
			(let* ((of (facts '(anl))) (nat-n `(Lsyl anl (Lsyl lz_digitsNat ,(snd ((of 'a) 0))))))
				`(Lmpd
					(iand (iand anr (Lsyl (!! ldbLowNone l h1 x) ,(fst ((of 'int3) 0)))) (iand ,(nat 0) (Dadd01 ,nat-n)))
					(Lsyl (!! lbeLoopAt h1 d1 f1 ,V ,V ,(num 0)) (Lmpd ,nat-n (Lsyl (lbeHas ,@hyps) anl)))))))
))
