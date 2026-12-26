# The blocks `strings` and `operate` for `*`: the product of 2 integers in objects
(define-library (frontend lisp lower proof products)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof slots) entered)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof lets) const below equal64 sum xor64 branch after then else-of lit given)
		(only (frontend lisp lower proof digitloop) object number env-of any word plain)
		(only (frontend lisp lower proof digitnew) to-size new-digits)
		(only (frontend lisp lower proof sumset) sums-in arith-by)
		(only (frontend lisp lower proof rounds) nat mul add tr part-of count value word-at word-low env-by jump)
		(prefix (only (frontend lisp lower proof sumset) F) frontend/lisp/lower/proof/sumset:)
		(prefix (only (frontend lisp lower proof totals) F) frontend/lisp/lower/proof/totals:)
		(prefix (only (frontend lisp lower proof signless) F) frontend/lisp/lower/proof/signless:)
		(prefix (only (frontend lisp lower proof magnitudes) F) frontend/lisp/lower/proof/magnitudes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/products"))
		(import-unit F frontend/lisp/lower/proof/sumset:F)
		(import-unit F frontend/lisp/lower/proof/totals:F)
		(import-unit F frontend/lisp/lower/proof/signless:F)
		(import-unit F frontend/lisp/lower/proof/magnitudes:F)
		(define V 'xSetS)
		(define OBJ `(xSetP ,(num 1) ,V))

		# -- The integers

		(theorem F lzSignIsBit ((X N P class)) "lz_signs X N P -> lz_bit P" (split 'Lid '(orld (Lsyl anl anr)) '(orrd (Lsyl anl anr))))
		(theorem F lprRaisedSome ((N P class) (bound s n set)) #"pNat N /\ lz_bit P -> E. s (pNat s /\ lz_raised P N s)"
			(let ((case (λ (side nat) `(!! opsUseNat n ,nat ,(put-as 's V `(iand (mpbird (Lsyl bNatCong anr) (Lsyl indNatCv ,(fst (at 2 1)))) (,side (iand ,(pth (up 2) 'anr) (mEqTrd anr ,(snd (at 2 1)))))))))))
				(split 'anr (case 'orld '(Lsyl anl anl)) (case 'orrd '(Lsyl pSuccNat (Lsyl anl anl))))))
		(theorem F lprSigned ((X N P R class) (bound n set)) #"(pNat N /\ lz_signs X N P) /\ lz_raised P N R -> lz_signed P X R"
			(let ((diff (λ (parts) `(Lsyl (!! lzSignsDiff n) (iand (Lsyl anl anl) ,parts)))))
				(split '(Lsyl lmgRaisedE anr)
					`(orld (iand ,(fst 'anr) ,(diff `(orld (iand ,(fst 'anr) (iand ,(snd 'anr) ,refl))))))
					`(orrd (iand ,(fst 'anr) ,(diff `(orrd (iand ,(fst 'anr) (iand ,refl ,(snd 'anr))))))))))
		(theorem F lprMulIs ((A B V P Q R S class) (bound a b c d set))
			#"((pNat P /\ pNat Q) /\ (pNat R /\ pNat S)) /\ ((lp_diff A P Q /\ lp_diff B R S) /\ lp_diff V (pAdd (pMul P R) (pMul Q S)) (pAdd (pMul P S) (pMul Q R))) -> lp_arith lp_mul A B V"
			`(!! opsUseNat a ,(pth 'anl 'anl 'anl) (!! opsUseNat b ,(pth (up 1) 'anl 'anl 'anr) (!! opsUseNat c ,(pth (up 2) 'anl 'anr 'anl) (!! opsUseNat d ,(pth (up 3) 'anl 'anr 'anr)
				(Lsyl (!! lzArithI a b c d) (mpbird (Lsyl lzArithInC (iand ,(snd (at 4 1)) (iand ,(snd (at 4 2)) (iand ,(snd (at 4 3)) ,(snd (at 4 4))))))
					(iand ,(pth (up 4) 'anr 'anl) ,(dis 2 5 `(iand ,refl ,(pth (up 4) 'anr 'anr)))))))))))
		# each of the 2 numbers is before the `-` or behind it, by its sign, and so is the product
		(theorem F lprTimes ((X Y V R U F Q G class)) #"(lz_signed F X R /\ lz_signed Q Y U) /\ (lz_differs F Q G /\ lz_signed G V (pMul R U)) -> lp_arith lp_mul X Y V"
			(let*
				((g (λ path (apply pth (cons (up 2) path)))) (signs (λ (path) (pth (snd (up 0)) path))) (none (nat 0))
					(diff (λ (bit signed is) `(Lsyl ,(if (= bit 1) 'lzSigned1 'lzSigned0) (iand ,signed ,is))))
					(case (λ (f q)
						(let*
							((r (if (= f q) 0 1)) (first (diff f (g 'anl 'anl) (pth 'anr 'anl 'anl))) (last (diff q (g 'anl 'anr) (pth 'anr 'anl 'anr))) (whole (diff r (g 'anr 'anr) (snd 'anr)))
								(nats (λ (d) `(Lsyl lzDiffNats ,d))) (side (λ (p bit) ((if (= bit 0) fst snd) (nats p)))) (nat-r (side first f)) (nat-u (side last q)) (both (mul nat-r nat-u))
								(times (λ (left right)
									(cond ((and left right) refl) (left `(Dmul02 ,nat-r)) (else `(Dmul01 ,(if right nat-u none))))))
								(total (λ (one two one-is two-is)
									(tr `(sylc pAddEq ,one ,two) (cond (one-is `(Dadd02 ,both)) (two-is `(Dadd01 ,both)) (else `(Dadd02 ,none)))))) (p (= f 0)) (q- (= q 0)))
							`(Lsyl (!! lprMulIs a b c d) (iand (iand ,(nats first) ,(nats last)) (iand (iand ,first ,last)
								(mpbird (Lsyl lzDiffC (iand
										,(total (times p q-) (times (not p) (not q-)) (and p q-) (and (not p) (not q-)))
										,(total (times p (not q-)) (times (not p) q-) (and p (not q-)) (and (not p) q-))))
									,whole))))))))
				(split '(Lsyl Lid (Lsyl anl anr)) (split 'anr (case 0 0) (case 1 1)) (split 'anr (case 0 1) (case 1 0)))))

		# -- `operate`

		(theorem F lprLow ((N M class)) #"(pNat N /\ pNat M) /\ (~ paLT u8000000 N /\ ~ paLT u8000000 M) -> paLT (pAdd N M) u100000000" (proof (by lia :cert ((0 1) (1 1)))))
		(define S "(lm_rt (lm_one X) E)")
		(define base-names '(U I T P Y C L H M X E F Q K Z R V))
		(define set-hyps '((hX #"xSet X") (hE #"xSet E") (hF #"xSet F") (hQ #"xSet Q") (hK #"xSet K") (hZ #"xSet Z")))
		(define hyps (map car set-hyps))
		(define base-given (str #"(((lz_hasRuntime P /\ lz_stops U I T P Y C L " S #") /\ (lz_world U Y C L H M Z /\ lz_cont Y C H K E)) /\ ((lz_differs F Q r /\ i = lp_mul) /\ lz_signed r X (pMul R V)))"))
		(define env94 (env-of (word "i") (any "x") (word "n") (word "F") (any "y") (word "m") (word "Q") (any "K") (any "Z")))
		(define k94 (body-of 94))
		(define F (add-theorem F 'lprOperate `((,@base-names class) (i r h x n d y m e set) (bound g w o j s set) ,@set-hyps)
			(str "(" base-given #" /\ ((pNat n /\ pNat m) /\ (lz_later H h /\ (lz_operand h x n R d /\ lz_operand h y m V e)))) -> lz_goes U I T P Y C L h M " env94 " lzb_94 " S)
			(let*
				((base (part-of up 'anl)) (more (part-of up 'anr)) (runs (part-of base 'anl 'anl)) (rt (part-of runs 'anl)) (stops (part-of runs 'anr)) (state (part-of base 'anl 'anr))
					(differs (part-of base 'anr 'anl 'anl)) (is-op (part-of base 'anr 'anl 'anr)) (signed (part-of base 'anr 'anr)) (nat-n (part-of more 'anl 'anl)) (nat-m (part-of more 'anl 'anr))
					(later (λ (d) `(Lsyl lmgLaterE ,((part-of more 'anr 'anl) d)))) (store (part-of later 'anl)) (first (λ (d) `(Lsyl lmgOperandE ,((part-of more 'anr 'anr 'anl) d)))) (last (λ (d) `(Lsyl lmgOperandE ,((part-of more 'anr 'anr 'anr) d))))
					(nats (λ (d) `(Lsyl lzDiffersNat ,(differs d)))) (nat-f (part-of nats 'anl 'anl)) (nat-q (part-of nats 'anl 'anr)) (nat-r (part-of nats 'anr)) (nat-i (λ (d) `(mpbird (Lsyl bNatCong ,(is-op d)) ,(nat 8))))
					(nat-s (λ (d) (add (nat-n d) (nat-m d)))) (low-s (λ (d) `(Lsyl lprLow (iand (iand ,(nat-n d) ,(nat-m d)) (iand ,(pth (first d) 'anr 'anr) ,(pth (last d) 'anr 'anr))))))
					(wide-s (word-low nat-s low-s)) (is-w (λ (d) (at d 2))) (k (then (after 3 k94)))
					(kept (λ (d) `(iand (Lsyl lz_worldKeep (iand (iand ,(fst (state d)) ,(snd (later d))) ,(store d))) (Lmpd ,(snd (state d)) (Lsyl lz_contKeep ,(snd (later d))))))))
				`(!! iald g (skr_sets (!! opsUse w (Lsyl abpD_natSet (Lsyl lnwRoomNat ,(nat-s 1)))
					,((xor64 nat-f nat-q nat-r (λ (d) `(Lsyl lzBitWide (Lsyl lzDiffersBit ,(differs d)))) (λ (d) `(Lsyl lz_differsXor ,(differs d)))) k94 2
						(env-by 9 (λ (d) (list (word-at nat-i d) (object V) (word-at nat-n d) (number 'hF) (object V) (word-at nat-m d) (number 'hQ) (object 'hK) (object 'hZ)))) (λ (env)
						((const 64 8) (after 1 k94) 2 env (λ (env) ((equal64 1 nat-i (lit 8) is-op) (after 2 k94) 2 env (λ (env) (branch (after 3 k94) 2 env 1
							((const 64 0) k 2 env (λ (env) ((sum 64 nat-n nat-m nat-s wide-s (plain nat-s wide-s)) (after 1 k) 2 env (λ (env) ((const 64 1) (after 2 k) 2 env (λ (env)
								((to-size nat-s low-s is-w) (after 3 k) 2 env (λ (env)
									(new-digits 'o 'j 's (after 5 k) 2 env (list (object V) (word-at nat-n 2) (object V) (word-at nat-m 2) (number V) (object 'hK) (object 'hZ)) rt stops store nat-s is-w
										(λ (d) `(Lsyl (lz_productDigits ,V ,V ,V hK hZ ,OBJ) (iand
											(iand (iand ,(rt d) (iand ,(pth (first d) 'anl 'anl) ,(pth (last d) 'anl 'anl))) (iand (iand ,(pth (first d) 'anl 'anr) ,(pth (last d) 'anl 'anr))
												(iand (iand ,refl ,(low-s d)) (Lsyl (lz_toSigned hX hE hK hZ ,OBJ) (iand (iand ,(runs d) (iand ,(kept d) ,(signed d)))
													(iand (Lsyl lmgSome (iand (iand ,(nat-n d) ,(pth (first d) 'anr 'anl)) ,(nat-m d))) ,(low-s d)))))))
											(Lsyl lz_newDigitsMade (iand (iand ,(store d) ,(at d 3)) (iand ,(nat-s d) ,(is-w d)))))))))))))))))))))))))))))
		(define F (add-theorem F 'lprOperates `((,@base-names class) (i r set) (bound h x n d y m e g w o j s set) ,@set-hyps)
			(str base-given " -> lz_operatesTo U I T P Y C L H M " S " i F Q K Z R V")
			`(Lsyl (!! lmgOperatesI h x n d y m e) (!! iald h (!! iald x (!! iald n (!! iald d (!! iald y (!! iald m (!! iald e (exp (!! lprOperate g w o j s ,@hyps))))))))))))

		# -- `strings`

		(theorem F lprPositive ((N class)) #"paLT mz N -> ~ N = mz" '(mtd (Lsyl ordIrrefl (La1i pZeroNat)) (exp (mpbid (Lsyl ordLtCongR anr) anl))))
		(theorem F lprNotUnder ((i set)) (str "i = " (number-text 8) " -> ~ paLT " (number-text 27) " i") (proof (by lia :cert ((0 1)))))
		(define goal
			(str (given "(lz_sums i V1 V2)" (str #"(((lz_hasOctets H A p /\ lz_hasOctets H B q) /\ ((lz_digits p N NA /\ lz_digits q J NB) /\ ((paLT N u8000000 /\ paLT J u8000000) /\ (paLT mz N /\ paLT mz J)))) /\ "
					#"(lz_signs V1 NA F /\ lz_signs V2 NB Q)) /\ i = lp_mul"))
				" -> lz_goes U I T P Y C L H M " (env-of (word "i") (any "A") (word "N") (word "F") (any "B") (word "J") (word "Q") (any "K") (any "Z")) " lzb_84 S"))
		(define k84 (body-of 84))
		(theorem F lprStrings ((U I T P Y C L H M A B N J F Q E K Z NA NB W S V1 V2 class) (p q i set) (bound g r s u x h x1 n d y m e g1 w o j s1 set)
				(hA #"xSet A") (hB #"xSet B") (hJ #"xSet J") (hF #"xSet F") (hQ #"xSet Q") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) goal
			(let*
				((ready (part-of up 'anl)) (state (part-of up 'anr 'anl)) (fact (part-of up 'anr 'anr)) (octets (part-of fact 'anl 'anl 'anl)) (digits (part-of fact 'anl 'anl 'anr 'anl)) (sizes (part-of fact 'anl 'anl 'anr 'anr))
					(signs (part-of fact 'anl 'anr)) (is-op (part-of fact 'anr)) (nat-n (count (part-of digits 'anl))) (nat-a (value (part-of digits 'anl))) (nat-b (value (part-of digits 'anr)))
					(bit (λ (side) (λ (d) `(Lsyl lzSignIsBit ,((part-of signs side) d))))) (nat-i (λ (d) `(mpbird (Lsyl bNatCong ,(is-op d)) ,(nat 8))))
					(differs (λ (d) (at d 2))) (first (λ (d) (at d 3))) (last (λ (d) (at d 4))) (is-x (λ (d) (at d 5))) (not (λ (n) (λ (d) `(mpbird (noteqd (Lsyl Teqeq1 ,(is-op d))) (La1i ,(ne 8 n))))))
					(signed (λ (side row) `(Lsyl (!! lprSigned n) (iand (iand ,((value (part-of digits side)) 5) ,((part-of signs side) 5)) ,(snd (row 5))))))
					(in `(iand ,(ready 5) ,(sums-in V (arith-by (is-op 5) `(Lsyl lprTimes (iand (iand ,(signed 'anl first) ,(signed 'anr last)) (iand ,(differs 5) ,(is-x 5))))))))
					(runs `(Lsyl (lz_asksStop ,V hE) ,in))
					(operand (λ (side) `(iand
						(Lsyl lmgOperandI (iand (iand ,((part-of octets side) 5) ,((part-of digits side) 5))
							(iand (Lsyl lprPositive ,((part-of sizes 'anr side) 5)) (Lsyl lmgLess (iand ,((count (part-of digits side)) 5) ,((part-of sizes 'anl side) 5))))))
						,((part-of sizes 'anl side) 5))))
					(skip (λ (n k env go)
						((const 64 n) k 5 env (λ (env) ((equal64 0 nat-i (lit n) (not n)) (after 1 k) 5 env (λ (env) (branch (after 2 k) 5 env 0 (go (else-of (after 2 k)) env)))))))))
				`(!! iald g (skr_sets
					,(uses '(r) `(Lsyl (!! lzDiffersSome r) (iand ,((bit 'anl) 1) ,((bit 'anr) 1)))
						(uses '(s) `(Lsyl (!! lprRaisedSome s n) (iand ,(nat-a 2) ,((bit 'anl) 2)))
							(uses '(u) `(Lsyl (!! lprRaisedSome u n) (iand ,(nat-b 3) ,((bit 'anr) 3)))
								(uses '(x) `(Lsyl (!! lz_signedSome x) (iand (Lsyl lzDiffersBit ,(differs 4)) ,(mul (fst (first 4)) (fst (last 4)))))
									((const 64 27) k84 5 (env-by 9 (λ (d) (list (word-at nat-i d) (object 'hA) (word-at nat-n d) (number 'hF) (object 'hB) (number 'hJ) (number 'hQ) (object 'hK) (object 'hZ)))) (λ (env)
										((below 0 (lit 27) nat-i (λ (d) `(Lsyl lprNotUnder ,(is-op d)))) (after 1 k84) 5 env (λ (env) (branch (after 2 k84) 5 env 0
											(skip 6 (else-of (after 2 k84)) env (λ (k env) (skip 7 k env (λ (k env)
												((const 64 0) k 5 env (λ (env)
													(jump 90 '(1 2 3 4 5 6 7 16 8 9) 5 env
														(λ (d) (list (word-at nat-i d) (object 'hA) (word-at nat-n d) (number 'hF) (object 'hB) (number 'hJ) (number 'hQ) (word-at (lit 0) d) (object 'hK) (object 'hZ)))
														(λ (_) (fst runs))
														`(Lsyl (lz_asksGoes hS ,V hE) (iand ,in (Lsyl (lz_toMagnitudes ,V hA hF hB hJ hQ hK hZ) (iand
															(iand (iand ,runs (Lsyl anl (Lsyl lzWorldE ,(fst (state 5))))) (iand (iand ,(operand 'anl) ,(operand 'anr)) (iand ,(snd (first 5)) ,(snd (last 5)))))
															(Lsyl (!! lprOperates h x1 n d y m e g1 w o j s1 ,V hE hF hQ hK hZ) (iand (iand ,runs ,(state 5)) (iand (iand ,(differs 5) ,(is-op 5)) ,(is-x 5))))))))))))))))))))))))))))
		(theorem F pub lz_stringsTimes ((U I T P Y C L H M A B N J F Q E K Z NA NB W S V1 V2 class) (p q i set)
				(hA #"xSet A") (hB #"xSet B") (hJ #"xSet J") (hF #"xSet F") (hQ #"xSet Q") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) goal
			(named `(!! lprStrings ,@(map (λ (i) (string->symbol (str "q" i))) (iota 1 1 18)) hA hB hJ hF hQ hS hE hK hZ)))
))
