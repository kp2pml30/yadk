# The blocks `strings` and `operate` for `quotient` and `remainder`, up to the division
(define-library (frontend lisp lower proof quotients)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof lets) const equal64 xor64 difference split-at branch seen after else-of lit)
		(only (frontend lisp lower proof digitloop) object number env-of any word plain far-place)
		(only (frontend lisp lower proof digitops) read-digit)
		(only (frontend lisp lower proof sumset) sums-in arith-by)
		(only (frontend lisp lower proof rounds) nat add tr sym part-of count value word-at word-low env-by jump)
		(only (frontend lisp lower proof roundloop) steps)
		(only (frontend lisp lower proof restmade) goes-to)
		(only (frontend lisp lower proof products) strings-goal strings-names strings-hyps s-ready s-state s-op s-sign s-numbers s-signed to-magnitudes s-magnitudes)
		(prefix (only (frontend lisp lower proof same) F) frontend/lisp/lower/proof/same:)
		(prefix (only (frontend lisp lower proof products) F) frontend/lisp/lower/proof/products:)
		(only (frontend lisp lower proof normalized) normal-hyps normal-given normal-names)
		(prefix (only (frontend lisp lower proof normalized) F) frontend/lisp/lower/proof/normalized:))
	(export F no-sum)
	(begin
		(define F (unit "frontend/lisp/lower/proof/quotients"))
		(import-unit F frontend/lisp/lower/proof/same:F)
		(import-unit F frontend/lisp/lower/proof/products:F)
		(import-unit F frontend/lisp/lower/proof/normalized:F)
		(define V 'xSetS)
		(define nine (number-text 9))
		(define ops #"(i = lp_quotient \/ i = lp_remainder)")

		# -- The highest digit of the divisor

		(theorem F lqoSome ((V class)) #"pNat V /\ ~ V = mz -> ~ paLT V (ms mz)" '(mtd anr (exp (sylc ordLtOne (Lsyl anl anl) anr))))
		(theorem F lqoOne ((K class)) #"pNat K /\ ms K = u1 -> K = mz" (proof (by lia :cert ((0 1)))))
		(theorem F lqoWeightC ((K M class)) "K = M -> lz_weight K = lz_weight M" (proof (by congr)))
		(theorem F lqoBaseSome () "paLT mz lz_base" (bkM-lt 0 (expt 2 32)))
		(theorem F lqoTop ((K V class)) #"((pNat K /\ pNat V) /\ ~ V = mz) /\ lz_tight (ms K) V -> ~ paLT V (lz_weight K)"
			(let*
				((g (λ (d . path) (apply pth (cons (up d) path)))) (nat-k (λ (d) (g d 'anl 'anl 'anl))) (nat-v (λ (d) (g d 'anl 'anl 'anr))) (weight '(La1i lzWeightNat)) (base '(La1i lzBaseNat)))
				(split `(Lsyl lmgTightE ,(g 0 'anr))
					`(mpbird (noteqd (Lsyl ordLtCongR ,(tr `(Lsyl lqoWeightC (Lsyl lqoOne (iand ,(nat-k 1) anr))) '(La1i lzWeightNone)))) (Lsyl lqoSome (iand ,(nat-v 1) ,(g 1 'anl 'anr))))
					`(mtd (mpbid (noteqd (Lsyl ordLtCongR (Lsyl lzWeightNext ,(nat-k 1)))) anr)
						(exp (Lsyl lz_timesLess (iand (iand (iand (iand ,(nat-v 2) ,weight) ,base) (La1i lqoBaseSome)) anr)))))))
		(theorem F lqoTopSome ((D K V C class) (z set)) #"((lz_digits D K z /\ lz_digitAt D K C) /\ V = pAdd z (pMul C (lz_weight K))) /\ ~ paLT V (lz_weight K) -> ~ C = mz"
			(let ((g (λ (d . path) (apply pth (cons (up d) path)))))
				`(mtd anr (exp (mpbird (Lsyl word_ltCongL ,(tr (g 1 'anl 'anr) `(Lsyl Taddeq2 ,(tr '(Lsyl Tmuleq1 anr) '(Dmul01 (La1i lzWeightNat)))) `(Dadd02 (Lsyl anl (Lsyl anr (Lsyl lz_digitsNat ,(g 1 'anl 'anl 'anl)))))))
					(Lsyl anr (Lsyl anr (Lsyl lz_digitsNat ,(g 1 'anl 'anl 'anl)))))))))
		(theorem F lqoTopNone ((D K V C class)) #"((pNat K /\ lz_digits D (ms K) V) /\ V = mz) /\ lz_digitAt D K C -> C = mz"
			(let ((nat-k '(Lsyl anl (Lsyl anl anl))))
				`(Lsyl lcyZero (iand (iand (iand (Lsyl anr (Lsyl anl anl)) (mpbird (Lsyl word_ltCongL (Lsyl anr anl)) (Lsyl lzWeightSome ,nat-k))) (iand ,nat-k (Lsyl ordLtSuccSelf ,nat-k))) anr))))
		(theorem F lqoLow ((K class)) #"pNat K /\ ~ paLT u8000000 (ms K) -> paLT K u100000000" (proof (by lia :cert ((0 1)))))

		# -- The primitives

		(theorem F lqoOpNat ((i set)) (str ops " -> pNat i") `(eori (mpbird (Lsyl bNatCong Lid) ,(nat 9)) (mpbird (Lsyl bNatCong Lid) ,(nat 10))))
		(define F
			(fold (λ (u n) (add-theorem u (string->symbol (str "lqoNot" n)) '((i set)) (str ops " -> ~ i = " (number-text n))
					`(eori (mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i ,(ne 9 n))) (mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i ,(ne 10 n))))))
				F '(6 7 8)))
		(theorem F lqoPast9 ((i set)) (str "i = " nine " -> ~ paLT " (number-text 27) " i") (proof (by lia :cert ((0 1)))))
		(theorem F lqoPast10 ((i set)) (str "i = " (number-text 10) " -> ~ paLT " (number-text 27) " i") (proof (by lia :cert ((0 1)))))
		(theorem F lqoPast ((i set)) (str ops " -> ~ paLT " (number-text 27) " i") '(eori lqoPast9 lqoPast10))
		(theorem F lqoOther ((i set)) (str "i = " (number-text 10) " -> ~ i = " nine) `(mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i ,(ne 10 9))))
		(theorem F lqoCutE ((X M Q R class)) #"lz_cut X M Q R -> X = pAdd (pMul M Q) R /\ paLT R M" 'Lid)
		(theorem F lqoDiffer ((F Q R class)) "lz_differs F Q R -> lz_differ F Q R"
			(split 'Lid
				(split 'anr `(orld (iand ,(fst (fst 'anr)) ,(tr (snd 'anr) (sym (snd (fst 'anr)))))) `(orrd (iand ,(fst (fst 'anr)) (orrd (iand ,(snd (fst 'anr)) ,(snd 'anr))))))
				(split 'anr `(orld (iand ,(fst (fst 'anr)) ,(tr (snd 'anr) (sym (snd (fst 'anr)))))) `(orrd (iand ,(fst (fst 'anr)) (orld (iand ,(snd (fst 'anr)) ,(snd 'anr))))))))

		# -- No quotient by 0

		(define (no-sum arith bits) `(mtd (La1i ,(ne 0 1)) (com12 (!! eex v (com12 (exp ,(split '(Lsyl lzSumsE anr) arith bits)))))))
		(define (from26 n) (string->symbol (str "lzFrom26At" n)))
		(theorem F lqoBits ((i set) (A B V class)) (str #"lp_bits i A B V -> ~ paLT i " (number-text 26) #" /\ paLT i " (number-text 31))
			`(Lsyl ,(fold (λ (p n) `(eori ,p ,(from26 n))) (from26 26) (iota 27 1 31)) lbiBitsIs))
		(theorem F lzSumZero ((B A class) (i set) (bound v set)) (str ops #" /\ lp_diff B u20000000 u20000000 -> ~ E. v v e. lz_sums i A B")
			(no-sum '(sylc absurd (Lsyl lz_zeroNone (Lsyl anl anl)) anr)
				`(sylc absurd (Lsyl anl (Lsyl lqoBits anr)) ,(split (pth (up 2) 'anl) '(Lsyl lzIsBelow26At9 anr) '(Lsyl lzIsBelow26At10 anr)))))
		(theorem F lqoZeroDiff ((F V U class)) #"lz_signed F V U /\ U = mz -> lp_diff V u20000000 u20000000"
			(let*
				((half (nat (expt 2 29))) (to (λ (row eq) `(Lsyl lz_diffShift (iand ,row (iand (iand ,half ,half) ,eq))))) (is-0 (λ (d) (pth (up d) 'anr))))
				(split 'anl
					(to (snd 'anr) (tr `(Lsyl Taddeq1 ,(is-0 1)) `(Dadd01 ,half) (sym `(Dadd02 ,half))))
					(to (snd 'anr) (tr `(Dadd01 ,half) (sym `(Dadd02 ,half)) (sym `(Lsyl Taddeq2 ,(is-0 1))))))))

		# -- `operate`

		(define env95 (env-of (word "VG") (word "A") (any "WA") (word "NN") (any "B") (word "(ms JP)") (any "F") (any "Z") (word "AA")))
		(define F (add-theorem F 'lqoSigned `((,@(filter (λ (n) (not (eq? n 'AA))) normal-names) class) (p q v AA set) (bound g set) ,@normal-hyps)
			(str normal-given " -> " (goes-to "H" env95 95))
			(let*
				((g (part-of up 'anr)) (nat-jp (part-of g 'anl 'anr 'anr)) (nat-m (λ (d) `(Lsyl pSuccNat ,(nat-jp d)))))
				`(!! iald g (skr_sets
					,((const 64 0) (body-of 95) 1 (env-by 9 (λ (d) (list (number 'hG) (number 'hI) (object 'hA) (number 'hN) (object 'hB) (word-at nat-m d) (object 'hF) (object 'hZ) (number V)))) (λ (env)
						(jump 96 '(10 9 2 3 4 5 6 7 8 1) 1 env
							(λ (d) (list (word-at (lit 0) d) (number V) (number 'hI) (object 'hA) (number 'hN) (object 'hB) (word-at nat-m d) (object 'hF) (object 'hZ) (number 'hG)))
							(part-of up 'anl 'anl 'anl)
							`(Lsyl (lnmBegin ,@(map car normal-hyps)) (iand ,(up 1) ,refl))))))))))

		(define base-sets '(i r v h x n d y k e))
		(define (more m) (str #"((pNat n /\ pNat " m #") /\ (lz_later H h /\ (lz_operand h x n v d /\ lz_operand h y " m " V e)))"))
		(define (env94 m) (env-of (word "i") (any "x") (word "n") (word "F") (any "y") (word m) (word "Q") (any "K") (any "Z")))
		(define k94 (body-of 94))
		# the block with GO for the 2 ends behind the test of the highest digit, where BIT says whether it is 0 by CASE; the object B has its digits
		# as those of Z and C, at the depth 2; DIFFERS is the sign and IS-OP the primitive
		(define (to-top rt differs is-op more bit case go)
			(let*
				((nat-n (part-of more 'anl 'anl)) (nat-m (part-of more 'anl 'anr)) (nat-k (λ (d) `(Lsyl lzPredNat ,(nat-m d)))) (last (λ (d) `(Lsyl lmgOperandE ,((part-of more 'anr 'anr 'anr) d))))
					(once (part-of (λ (d) `(Lsyl lmgLaterE ,((part-of more 'anr 'anl) d))) 'anl 'anl)) (low-m (part-of last 'anr 'anl 'anr)) (word-m (λ (d) `(Lsyl lmgWide (iand ,(nat-m d) ,(low-m d)))))
					(low-k (λ (d) `(Lsyl lqoLow (iand ,(nat-k d) ,(low-m d))))) (word-k (word-low nat-k low-k)) (digit (λ (d) (pth (at d 2) 'anl 'anr))) (nat-c (λ (d) `(Lsyl anl (Lsyl anr (Lsyl lguDigitNat ,(digit d))))))
					(nats (λ (d) `(Lsyl lzDiffersNat ,(differs d)))) (nat-i (λ (d) `(Lsyl lqoOpNat ,(is-op d)))))
				(uses '(z c) `(Lsyl (!! lz_digitsLast z c) (iand ,(nat-k 1) ,((part-of last 'anl 'anr) 1)))
					((xor64 (part-of nats 'anl 'anl) (part-of nats 'anl 'anr) (part-of nats 'anr) (λ (d) `(Lsyl lzBitWide (Lsyl lzDiffersBit ,(differs d)))) (λ (d) `(Lsyl lz_differsXor ,(differs d)))) k94 2
						(env-by 9 (λ (d) (list (word-at nat-i d) (object V) (word-at nat-n d) (number 'hF) (object V) (word-at nat-m d) (number 'hQ) (object 'hK) (object 'hZ)))) (λ (env)
						((const 64 8) (after 1 k94) 2 env (λ (env) ((equal64 0 nat-i (lit 8) (λ (d) `(Lsyl lqoNot8 ,(is-op d)))) (after 2 k94) 2 env (λ (env) (branch (after 3 k94) 2 env 0
							(steps
								(list
									(cons 1 (const 64 1))
									(cons 1 (difference nat-m (lit 1) nat-k word-k (λ (d) `(mpbird (Lsyl skxRemC (Lsyl lzPlaceNumber ,(nat-k d))) ,((plain nat-m word-m) d)))))
									(cons 2 (far-place nat-k low-k))
									(cons 1 (read-digit once (part-of last 'anl 'anl) digit))
									(cons 1 (const 64 0))
									(cons 1 (equal64 bit nat-c (lit 0) case)))
								(else-of (after 3 k94)) 2 env
								(λ (k d env) (branch k d env bit (go k d env))))))))))))))

		(define answer "(lm_rt (lm_one X) E)")
		(define answers (str #"(((pNat QQ /\ pNat RR) /\ lz_cut v V QQ RR) /\ ((i = " nine #" -> lz_signed r X QQ) /\ (~ i = " nine " -> lz_signed F X RR)))"))
		(define base (str #"(((lz_hasRuntime P /\ lz_stops U I T P Y C L " answer #") /\ (lz_world U Y C L H M Z /\ lz_cont Y C H K E)) /\ ((lz_differs F Q r /\ " ops #") /\ (~ V = mz /\ " answers ")))"))
		(define names '(U I T P Y C L H M X E F Q K Z V QQ RR))
		(define hyps '((hX #"xSet X") (hE #"xSet E") (hF #"xSet F") (hQ #"xSet Q") (hK #"xSet K") (hZ #"xSet Z")))
		(define (row base state m) (str "(" base #" /\ " (more m) ") -> lz_goes U I T P Y C L h M " (env94 m) " lzb_94 " state))
		(define F (add-theorem F 'lqoOperate `((,@names class) (,@base-sets set) (bound z c g g1 set) ,@hyps) (row base answer "(ms k)")
			(let*
				((base (part-of up 'anl)) (more (part-of up 'anr)) (runs (part-of base 'anl 'anl)) (state (part-of base 'anl 'anr)) (differs (part-of base 'anr 'anl 'anl)) (is-op (part-of base 'anr 'anl 'anr))
					(some-v (part-of base 'anr 'anr 'anl)) (cuts (part-of base 'anr 'anr 'anr 'anl)) (signed (part-of base 'anr 'anr 'anr 'anr)) (nat-k (λ (d) `(Lsyl lzPredNat ,((part-of more 'anl 'anr) d)))) (nat-n (part-of more 'anl 'anl)) (nat-m (part-of more 'anl 'anr))
					(later (λ (d) `(Lsyl lmgLaterE ,((part-of more 'anr 'anl) d)))) (first (λ (d) `(Lsyl lmgOperandE ,((part-of more 'anr 'anr 'anl) d)))) (last (λ (d) `(Lsyl lmgOperandE ,((part-of more 'anr 'anr 'anr) d))))
					(kept (λ (d) `(iand (Lsyl lz_worldKeep (iand (iand ,(fst (state d)) ,(snd (later d))) ,(fst (later d)))) (Lmpd ,(snd (state d)) (Lsyl lz_contKeep ,(snd (later d)))))))
					(digit (λ (d) (pth (at d 2) 'anl 'anr))) (nat-i (λ (d) `(Lsyl lqoOpNat ,(is-op d)))) (nat-c (λ (d) `(Lsyl anl (Lsyl anr (Lsyl lguDigitNat ,(digit d))))))
					(over (λ (d) `(Lsyl lqoTop (iand (iand (iand ,(nat-k d) ,((value (part-of last 'anl 'anr)) d)) ,(some-v d)) ,(pth (last d) 'anr 'anr)))))
					(not-0 (λ (d) `(Lsyl lqoTopSome (iand ,(at d 2) ,(over d)))))
					# the jump with the sign at the place FROM, a set by HG and typed by SIGN, which gives the 2 rows by ANSWERS
					(normal (λ (from hg answers) (λ (k d env)
						(jump 95 (cons from '(1 2 3 5 6 8 9 17)) d env
							(λ (d) (list (number hg) (word-at nat-i d) (object V) (word-at nat-n d) (object V) (word-at nat-m d) (object 'hK) (object 'hZ) (word-at nat-c d)))
							(part-of runs 'anl)
							`(Lsyl (!! lqoSigned g1 hX hE ,V ,V ,V ,V ,V ,hg hK hZ) (iand (iand ,(runs d) ,(kept d)) (iand
								(iand (iand (iand ,(pth (first d) 'anl 'anl) ,(pth (last d) 'anl 'anl)) (iand ,(pth (first d) 'anl 'anr) ,(pth (last d) 'anl 'anr)))
									(iand (iand ,(pth (first d) 'anr 'anl 'anr) ,(pth (last d) 'anr 'anl 'anr)) ,(nat-k d)))
								(iand (iand ,(digit d) (sylc ordNonzero ,(nat-c d) ,(not-0 d))) (iand ,(over d) (iand ,(nat-i d) (iand ,(cuts d) ,(answers d))))))))))))
					(ends (λ (k d env)
						((const 64 9) k d env (λ (env) (split-at equal64 (after 1 k) d env nat-i (lit 9)
							(normal 10 V (λ (d) `(iand ,(fst (signed d)) (exp (sylc absurd anr ,(at (+ d 1) d))))))
							(normal 4 'hF (λ (d) `(iand (exp (sylc absurd ,(at (+ d 1) d) anr)) ,(snd (signed d)))))))))))
				`(!! iald g (skr_sets ,(to-top (part-of runs 'anl) differs is-op more 0 not-0 (λ (k d env) (ends (else-of k) d env))))))))

		(define failing (str #"((lz_ready U I T P Y C L W /\ (lz_mayFail W S /\ lz_world U Y C L H M Z)) /\ ((lz_differs F Q r /\ " ops #") /\ V = mz))"))
		(define failing-names '(U I T P Y C L H M F Q K Z V W S))
		(define failing-hyps '((hF #"xSet F") (hQ #"xSet Q") (hK #"xSet K") (hZ #"xSet Z") (hS #"xSet S")))
		(define F (add-theorem F 'lqoFails `((,@failing-names class) (,@base-sets set) (bound z c g set) ,@failing-hyps) (row failing "S" "(ms k)")
			(let*
				((base (part-of up 'anl)) (more (part-of up 'anr)) (ready (part-of base 'anl 'anl)) (later (λ (d) `(Lsyl lmgLaterE ,((part-of more 'anr 'anl) d)))) (rt (λ (d) `(Lsyl anr (Lsyl lz_readyHas ,(ready d)))))
					(zero (λ (d) `(Lsyl lqoTopNone (iand (iand (iand (Lsyl lzPredNat ,((part-of more 'anl 'anr) d)) ,(pth `(Lsyl lmgOperandE ,((part-of more 'anr 'anr 'anr) d)) 'anl 'anr)) ,((part-of base 'anr 'anr) d)) ,(pth (at d 2) 'anl 'anr))))))
				`(!! iald g (skr_sets ,(to-top rt (part-of base 'anr 'anl 'anl) (part-of base 'anr 'anl 'anr) more 1 zero (λ (k d env)
					(all-of '(g) `(Lsyl (lz_toWrongArgument hS ,(num 9) hZ) (iand
							(iand ,(ready d) (iand ,((part-of base 'anl 'anr 'anl) d) (Lsyl lz_worldKeep (iand (iand ,((part-of base 'anl 'anr 'anr) d) ,(snd (later d))) ,(fst (later d))))))
							,((seen env 9) d)))))))))))

		# from the 2 theorems for M = K + 1 those for any M, and so what `lz_toMagnitudes` asks for
		(define sets-m '(i r v h x n d y m e))
		(define (for-any u name names hyps bounds given state)
			(lets
				((of (λ (end) (string->symbol (str name end)))) (row-of (λ (m) (row given state m)))
					(u (add-theorem u (of "C") `((,@names class) (,@base-sets m set)) (str "m = ms k -> ((" (row-of "m") ") <-> (" (row-of "(ms k)") "))") '(:steps (by congr))))
					(u (add-theorem u (of "Any") `((,@names class) (,@sets-m set) (bound a b k ,@bounds set) ,@hyps) (row-of "m")
						(uses '(k) `(sylc (!! rec_pdNz a b k) ,(pth 'anr 'anl 'anr) (Lsyl anl (Lsyl anl (Lsyl anr (Lsyl lmgOperandE ,(pth 'anr 'anr 'anr 'anr))))))
							`(Lmpd anl (mpbird (Lsyl ,(of "C") ,(snd 'anr)) (La1i (!! ,name ,@bounds ,@(map car hyps)))))))))
				(add-theorem u (of "s") `((,@names class) (i r v set) (bound h x n d y m e a b k ,@bounds set) ,@hyps)
					(str given " -> lz_operatesTo U I T P Y C L H M " state " i F Q K Z v V")
					`(Lsyl (!! lmgOperatesI h x n d y m e) (!! iald h (!! iald x (!! iald n (!! iald d (!! iald y (!! iald m (!! iald e (exp (!! ,(of "Any") a b k ,@bounds ,@(map car hyps))))))))))))))
		(define F (for-any F 'lqoOperate names hyps '(z c g g1) base answer))
		(define F (for-any F 'lqoFails failing-names failing-hyps '(z c g) failing "S"))

		# -- `strings`

		(define goal (strings-goal ops))
		(define F (add-theorem F 'lqoStrings `((,@strings-names class) (p q i set) (bound g g1 g2 r s u v a b x z h x1 n d y m e k c z1 b1 set) ,@strings-hyps) goal
			(let*
				((nat-i (λ (d) `(Lsyl lqoOpNat ,(s-op d)))) (past (λ (d) `(Lsyl lqoPast ,(s-op d)))) (not (λ (n) (λ (d) `(Lsyl ,(string->symbol (str "lqoNot" n)) ,(s-op d))))) (nat-u (λ (d) (fst (at d 4))))
					(ready (part-of s-ready 'anl)) (asks (part-of s-ready 'anr)) (differs (λ (d) (at d 2))) (to (λ (d rt goal) (to-magnitudes d nat-i past not rt goal)))
					# without a row
					(zero
						(let
							((runs `(Lsyl (!! lzReadyStop g2 hS) (iand ,(ready 5) (Lsyl anl (Lsyl (!! lzAsksStops v) ,(asks 5))))))
								(none `(Lsyl (!! lzSumZero v) (iand ,(s-op 5) (Lsyl lqoZeroDiff (iand ,(s-signed 'anr 5 4) ,(at 5 5)))))))
							(to 5 (λ (_) (fst runs)) (s-magnitudes 5 3 4 runs
								`(Lsyl (!! lqoFailss h x1 n d y m e b1 b k z1 c g1 hF hQ hK hZ hS) (iand
									(iand ,(ready 5) (iand (Lsyl (!! lz_asksFail v) (iand ,(asks 5) ,none)) ,(fst (s-state 5))))
									(iand (iand ,(differs 5) ,(s-op 5)) ,(at 5 5))))))))
					(cut (λ (d) (snd (at d 6)))) (nat-q (λ (d) `(Lsyl indNatCv ,(pth (at d 6) 'anl 'anl)))) (nat-r (λ (d) `(Lsyl indNatCv ,(pth (at d 6) 'anl 'anr))))
					(rows `(Lsyl (lz_divideRow ,V ,V) (iand
						(iand (iand ,(s-signed 'anl 9 3) ,(s-signed 'anr 9 4)) (iand (Lsyl lqoDiffer ,(differs 9)) (iand ,(at 9 7) ,(at 9 8))))
						(iand (iand ,(nat-u 9) (iand ,(nat-q 9) ,(nat-r 9))) (Lsyl lqoCutE ,(cut 9))))))
					# the primitive that is at the last depth, whose row SIDE is and which gives the 2 answers
					(some (λ (side answers)
						(let*
							((in `(iand ,(s-ready 9) ,(sums-in V (arith-by (at 9 9) `(Lsyl ,side ,rows))))) (runs `(Lsyl (lz_asksStop ,V hE) ,in)))
							(to 9 (λ (_) (fst runs)) `(Lsyl (lz_asksGoes hS ,V hE) (iand ,in ,(s-magnitudes 9 3 4 runs
								`(Lsyl (!! lqoOperates h x1 n d y m e b1 v k z1 c g1 g2 ,V hE hF hQ hK hZ) (iand (iand ,runs ,(s-state 9))
									(iand (iand ,(differs 9) ,(s-op 9)) (iand ,(at 9 5) (iand (iand (iand ,(nat-q 9) ,(nat-r 9)) ,(cut 9)) ,answers))))))))))))
					(more
						(uses '(b a) `(Lsyl (!! lz_cutSome a b) (iand ,(fst (at 5 3)) (iand ,(nat-u 5) (sylc ordNonzero ,(nat-u 5) ,(at 5 5)))))
							(uses '(x) `(Lsyl (!! lz_signedSome x) (iand (Lsyl lzDiffersBit ,(differs 6)) ,(nat-q 6)))
								(uses '(z) `(Lsyl (!! lz_signedSome z) (iand (Lsyl lzSignIsBit ,((s-sign 'anl) 7)) ,(nat-r 7)))
									(split (s-op 8)
										(some 'anl `(iand (exp ,(at 10 7)) (exp (sylc absurd anr ,(at 10 9)))))
										(some 'anr `(iand (exp (sylc absurd (Lsyl lqoOther ,(at 10 9)) anr)) (exp ,(at 10 8))))))))))
				`(!! iald g (skr_sets ,(s-numbers 1 'r 's 'u (split '(La1i em) zero more)))))))
		(theorem F pub lz_stringsDivide ((U I T P Y C L H M A B N J F Q E K Z NA NB W S V1 V2 class) (p q i set)
				(hA #"xSet A") (hB #"xSet B") (hJ #"xSet J") (hF #"xSet F") (hQ #"xSet Q") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) goal
			(named `(!! lqoStrings ,@(map (λ (i) (string->symbol (str "q" i))) (iota 1 1 23)) hA hB hJ hF hQ hS hE hK hZ)))
))
