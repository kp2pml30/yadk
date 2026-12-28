# The block `normal`: the shift that gives the last digit of the divisor its highest bit
(define-library (frontend lisp lower proof normalized)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp dialect every) every induct)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof lets) const below split-at branch sum shl pow after then else-of lit)
		(only (frontend lisp lower proof digitloop) object number part env-of any word plain)
		(only (frontend lisp lower proof rounds) nat mul tr sym part-of count word-at env-by jump)
		(only (frontend lisp lower proof polys) same-poly)
		(only (frontend lisp lower proof offloop) closed)
		(only (frontend lisp lower proof restmade) runs-text answers-text goes-to given-hyps given-names)
		(prefix (only (frontend lisp lower proof restmade) F) frontend/lisp/lower/proof/restmade:))
	(export F normal-hyps normal-given normal-names)
	(begin
		(define F (unit "frontend/lisp/lower/proof/normalized"))
		(import-unit F frontend/lisp/lower/proof/restmade:F)
		(define V 'xSetS)
		(define half (expt 2 31))
		(define power '(La1i word_powNat))
		(define thirty-one (number-text 31))

		(theorem F lnmTwice ((A S class)) #"pNat A /\ pNat S -> pMul (pMul A (pow2 S)) u2 = pMul A (pow2 (ms S))"
			(let ((two (nat 2)))
				(tr (same-poly `((a . anl) (w . ,power) (t . ,two)) '(* (* a w) t) '(* a (* t w)))
					`(Lsyl Tmuleq2 ,(tr `(Lsyl Tmuleq1 (La1i (Teqcom abp_pow1))) (sym `(Lsyl lbdPowSum (iand anr ,(nat 1)))) '(Lsyl ldvPowC (Lsyl lzPlaceNumber anr)))))))
		(theorem F lnmLess1 ((X Y class)) #"(pNat X /\ paLT X u80000000) /\ pMul X u2 = Y -> paLT Y u100000000 /\ paLT Y word_mod64" (proof (by lia :cert (((0 -1) (1 2)) ((0 -1) (1 2))))))
		(theorem F lnmLess ((X Y class)) #"(pNat X /\ paLT X u80000000) /\ pMul X u2 = Y -> paLT Y lz_base /\ paLT Y word_mod64" 'lnmLess1)
		(theorem F lnmLow ((K S class)) (str #"(pNat K /\ pNat S) /\ pAdd K S = " thirty-one #" -> (pAdd S (ms K) = u20 /\ paLT mz (ms K)) /\ paLT (ms S) word_mod64") (proof (by lia :cert ((((0 1)) #false) ((0 1))))))
		(theorem F lnmShift ((K S class)) (str #"(pNat K /\ pNat S) /\ pAdd (ms K) S = " thirty-one " -> pAdd K (ms S) = " thirty-one) (proof (by lia :cert ((0 1)))))
		(theorem F lnmFull ((A S X class)) (str #"((pNat A /\ paLT mz A) /\ pNat S) /\ (pAdd mz S = " thirty-one #" /\ X = pMul A (pow2 S)) -> ~ paLT X u80000000")
			(let ((a (pth 'anl 'anl 'anl)))
				`(mpbird (noteqd (Lsyl lguLeC (iand
						,(tr '(Lsyl anr anr) `(Dmulcom ,a ,power))
						,(tr `(La1i (Teqcom ,(pow 31))) `(Lsyl ldvPowC ,(tr (sym '(Lsyl anl anr)) '(Dadd01 (Lsyl anr anl))))))))
					(Lsyl lguTimesOver (iand (iand ,power ,a) ,(pth 'anl 'anl 'anr))))))

		(define normal-names '(U I T P Y C L H M XV XE A WA NN B JP VG F Z AA NB QQ RR))
		(define normal-hyps
			'((hV #"xSet XV") (hE #"xSet XE") (hI #"xSet A") (hA #"xSet WA") (hN #"xSet NN") (hB #"xSet B") (hJ #"xSet JP") (hG #"xSet VG") (hF #"xSet F") (hZ #"xSet Z")))
		(define hyps (map car normal-hyps))
		(define normal-given
			(str "(" runs-text #" /\ ((((lz_hasOctets H WA p /\ lz_hasOctets H B q) /\ (lz_digits p NN v /\ lz_digits q (ms JP) NB)) /\ ((~ paLT u8000000 NN /\ ~ paLT u8000000 (ms JP)) /\ pNat JP)) /\ "
				#"((lz_digitAt q JP AA /\ paLT mz AA) /\ (~ paLT NB (lz_weight JP) /\ (pNat A /\ " answers-text ")))))"))
		(define (env96 s x) (env-of (word s) (word x) (word "A") (any "WA") (word "NN") (any "B") (word "(ms JP)") (any "F") (any "Z") (word "VG")))
		(define (state k s x) (str #"((pNat " s #" /\ pAdd " k " " s " = " thirty-one #") /\ (" x " = pMul AA (pow2 " s #") /\ paLT " x " lz_base))"))
		(define (body k s x) (str (state k s x) " -> " (goes-to "H" (env96 s x) 96)))
		(define k96 (body-of 96))
		(define (value-j nat-jp) (λ (d) `(Lsyl pSuccNat ,(nat-jp d))))
		# the values of the block, with the givens on the path G and the state on ST
		(define (row-of nat-s nat-x nat-m) (λ (d) (list (word-at nat-s d) (word-at nat-x d) (number 'hI) (object 'hA) (number 'hN) (object 'hB) (word-at nat-m d) (object 'hF) (object 'hZ) (number 'hG))))
		(define (nat-a g) (part-of g 'anr 'anr 'anl 'anl 'anl 'anr 'anl))
		(define (nat-x g st) (λ (d) `(mpbird (Lsyl bNatCong ,((part-of st 'anr 'anl) d)) ,(mul ((nat-a g) d) power))))
		(define (vals g st) (row-of (part-of st 'anl 'anl) (nat-x g st) (value-j (part-of g 'anr 'anl 'anr 'anr))))

		# from a word with its highest bit on, the program goes on with the larger count of digits
		(define F (add-theorem F 'lnmEnd `((,@normal-names K class) (p q v s x set) (bound g set) ,@normal-hyps)
			(str "((" normal-given #" /\ pNat K) /\ " (state "K" "s" "x") #") /\ ~ paLT x u80000000 -> " (goes-to "H" (env96 "s" "x") 96))
			(let*
				((g (part 'anl 'anl 'anl)) (nat-k (part 'anl 'anl 'anr)) (st (part 'anl 'anr)) (over (part 'anr)) (nat-s (part-of st 'anl 'anl)) (nat-n (count (part-of g 'anr 'anl 'anl 'anr 'anl))) (nat-jp (part-of g 'anr 'anl 'anr 'anr))
					(nat-m (value-j nat-jp)) (row (part-of g 'anr)) (lows (λ (d) `(Lsyl lnmLow (iand (iand ,(nat-k d) ,(nat-s d)) ,((part-of st 'anl 'anr) d))))) (k (else-of (after 3 k96)))
					# the jump K with the count that NAT says, of which NOT-N and NOT-M say that it is not below the 2 counts, and LOW that it is small
					(to (λ (from he nat-e not-n not-m low) (λ (k d env)
						(jump 97 (cons from '(3 4 5 6 7 8 9 10 1)) d env
							(λ (d) (list (word-at nat-e d) (number 'hI) (object 'hA) (number 'hN) (object 'hB) (word-at nat-m d) (object 'hF) (object 'hZ) (number 'hG) (word-at nat-s d)))
							(part-of g 'anl 'anl 'anl)
							`(Lsyl (lcyBegin hV hE hI hA hN hB hG ,V ,he hF hZ) (iand ,((part-of g 'anl) d) (iand
								(iand ,((part-of row 'anl 'anl) d) (iand (iand ,(not-n d) ,(not-m d)) (iand (iand ,(nat-e d) ,(low d)) ,(nat-jp d))))
								(iand
									(iand
										(iand (iand (iand ,(nat-s d) (Lsyl pSuccNat ,(nat-k d))) ,(pth (lows d) 'anl 'anl)) ,(pth (lows d) 'anl 'anr))
										(iand ,((part-of row 'anr 'anl 'anl) d) (mpbid (Lsyl word_ltCongL ,((part-of st 'anr 'anl) d)) ,((part-of st 'anr 'anr) d))))
									,((part-of row 'anr 'anr) d)))))))))
					(not-self (λ (nat) (λ (d) `(Lsyl ordIrrefl ,(nat d))))))
				`(!! iald g (skr_sets ,((const 64 1) k96 1 (env-by 10 (vals g st)) (λ (env) ((const 64 half) (after 1 k96) 1 env (λ (env)
					((below 0 (nat-x g st) (lit half) over) (after 2 k96) 1 env (λ (env) (branch (after 3 k96) 1 env 0
						(split-at below k 1 env nat-n nat-m
							(to 7 '(ax_mp hJ skvSucSet) nat-m (λ (d) `(Lsyl lplNext (iand (iand ,(nat-n d) ,(nat-m d)) ,(at d 2)))) (not-self nat-m) (part-of row 'anl 'anr 'anl 'anr))
							(to 5 'hN nat-n (not-self nat-n) (λ (d) (at d 2)) (part-of row 'anl 'anr 'anl 'anl)))))))))))))))

		# -- The loop

		(define F (every F 'lnmTurn (filter (λ (n) (not (memq n '(NB QQ RR)))) normal-names) '(s x) body))
		(define turns "lnmTurnAll U I T P Y C L H M XV XE A WA NN B JP VG F Z AA k")
		(define F (add-theorem F 'lnmTurn0 `((,@normal-names class) (p q v s x set) (bound g set) ,@normal-hyps) (str normal-given " -> (" (body "mz" "s" "x") ")")
			(let ((digit (part 'anl 'anr 'anr 'anl)) (st (part 'anr)))
				`(exp (Lsyl (!! lnmEnd g ,@hyps) (iand (iand (iand anl ,(nat 0)) anr)
					(Lsyl lnmFull (iand (iand (iand ,((part-of digit 'anl 'anl 'anr 'anl) 0) ,((part-of digit 'anr) 0)) ,((part-of st 'anl 'anl) 0)) (iand ,((part-of st 'anl 'anr) 0) ,((part-of st 'anr 'anl) 0))))))))))
		(define F (add-theorem F 'lnmTurnS `((,@normal-names class) (p q v s x k set) (bound g y t1 x1 set) ,@normal-hyps)
			(str "((" normal-given #" /\ pNat k) /\ " turns ") -> (" (body "(ms k)" "s" "x") ")")
			(let*
				((g (part 'anl 'anl 'anl 'anl)) (nat-k (part 'anl 'anl 'anl 'anr)) (loop (part 'anl 'anl 'anr)) (st (part 'anl 'anr)) (less (part 'anr)) (nat-s (part-of st 'anl 'anl)) (nat-t (λ (d) `(Lsyl pSuccNat ,(nat-s d)))) (nat-x (nat-x g st))
					(is-y (λ (d) (snd (at d 2)))) (nat-y (λ (d) `(Lsyl indNatCv ,(fst (at d 2))))) (nat-m (value-j (part-of g 'anr 'anl 'anr 'anr)))
					(twice (λ (d) (tr `(Lsyl Tmuleq1 ,((part-of st 'anr 'anl) d)) `(Lsyl lnmTwice (iand ,((nat-a g) d) ,(nat-s d))) (sym (is-y d)))))
					(low-y (λ (d) `(Lsyl lnmLess (iand (iand ,(nat-x d) ,(less d)) ,(twice d)))))
					(low-t (λ (d) (snd `(Lsyl lnmLow (iand (iand (Lsyl pSuccNat ,(nat-k d)) ,(nat-s d)) ,((part-of st 'anl 'anr) d))))))
					(k (then (after 3 k96))))
				`(exp (casesd
					(exp (!! iald g (skr_sets (!! opsUseNat y ,(mul ((nat-a g) 1) power)
						,((const 64 1) k96 2 (env-by 10 (vals g st)) (λ (env) ((const 64 half) (after 1 k96) 2 env (λ (env)
							((below 1 nat-x (lit half) less) (after 2 k96) 2 env (λ (env) (branch (after 3 k96) 2 env 1
								((sum 64 nat-s (lit 1) nat-t low-t (λ (d) `(mpbird (Lsyl skxRemC (Lsyl lzPlaceNumber ,(nat-s d))) ,((plain nat-t low-t) d)))) k 2 env (λ (env)
									((shl nat-x nat-y (part-of low-y 'anr) twice) (after 1 k) 2 env (λ (env)
										(jump 96 '(14 15 3 4 5 6 7 8 9 10) 2 env (row-of nat-t nat-y nat-m) (part-of g 'anl 'anl 'anl)
											`(Lmpd
												(iand
													(iand ,(nat-t 2) (Lsyl lnmShift (iand (iand ,(nat-k 2) ,(nat-s 2)) ,((part-of st 'anl 'anr) 2))))
													(iand ,(is-y 2) ,(fst (low-y 2))))
												(Lsyl (!! lnmTurnAt t1 x1 (ax_mp ,V skvSucSet) ,V) ,(loop 2)))))))))))))))))))
					(exp (Lsyl (!! lnmEnd g ,@hyps) (iand (iand (iand ,(g 0) (Lsyl pSuccNat ,(nat-k 0))) ,(st 0)) ,(less 0)))))))))
		(define F (induct F 'lnmTurn `((,@normal-names class) (p q v set) ,@normal-hyps) '(U I T P Y C L H M XV XE A WA NN B JP VG F Z AA) '(s x) '(g g1 y t1 x1) normal-given
			`(!! lnmTurn0 g1 ,@hyps) `(!! lnmTurnS g1 y t1 x1 ,@hyps)))
		(define F (add-theorem F 'lnmBegin1 `((,@normal-names class) (p q v x set) (bound k2 j2 s2 x2 g g1 y t1 x1 s3 x3 set) ,@normal-hyps)
			(str normal-given #" /\ x = AA -> " (goes-to "H" (env96 "mz" "x") 96))
			(let ((nat-a ((nat-a (part 'anl)) 0)) (digit ((part 'anl 'anr 'anr 'anl 'anl) 0)))
				`(Lmpd
					(iand (iand ,(nat 0) (Dadd02 ,(nat 31))) (iand
						,(tr 'anr (sym `(Dmul12 ,nat-a)) `(Lsyl Tmuleq2 (La1i (Teqcom (ax_mp ,(bkM-nat 2) word_powZero)))))
						(mpbird (Lsyl word_ltCongL anr) ,(pth digit 'anl 'anr 'anr))))
					(Lsyl (!! lnmTurnAt s3 x3 ,(num 0) ,V) (Lmpd ,(nat 31) (Lsyl (!! lnmTurnOf k2 j2 s2 x2 g g1 y t1 x1 ,@hyps) anl)))))))
		(define F (add-theorem F 'lnmBegin `((,@normal-names class) (p q v x set) ,@normal-hyps) (str normal-given #" /\ x = AA -> " (goes-to "H" (env96 "mz" "x") 96))
			(named `(!! lnmBegin1 ,@(closed '(k2 j2 s2 x2 g g1 y t1 x1 s3 x3)) ,@hyps))))
))
