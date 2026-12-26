# The block `strings`: 2 integers by their digits and signs go to the block of the primitive
(define-library (frontend lisp lower proof strings)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp lower proof slots) entered)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof lets) const below equal64 branch after seen then else-of lit xor64 given)
		(only (frontend lisp lower proof digitloop) env-of any word)
		(only (frontend lisp lower proof sumset) sums-in arith-by)
		(prefix (only (frontend lisp lower proof totals) F) frontend/lisp/lower/proof/totals:)
		(prefix (only (frontend lisp lower proof sumset) F) frontend/lisp/lower/proof/sumset:))
	(export F object word-at env0 part-of ready state fact nat-of is-or-not)
	(begin
		(define F (unit "frontend/lisp/lower/proof/strings"))
		(import-unit F frontend/lisp/lower/proof/totals:F)
		(import-unit F frontend/lisp/lower/proof/sumset:F)
		(define V 'xSetS)
		(define (object h) (cons ANY `(La1i ,h)))
		(define (word-at nat d) (cons BV64 `(Lsyl abpD_natSet ,(nat d))))
		(define (env0 vals) (map (λ (n) (list n (λ (d) (cadr (list-ref (entered (vals d)) (- n 1)))) #f)) (iota 1 1 (+ 1 (length (vals 9))))))
		(define (part-of p . path) (λ (d) (apply pth (cons (p d) path))))
		# the parts of `given`, by the depth
		(define ready (part-of up 'anl))
		(define state (part-of up 'anr 'anl))
		(define (fact . path) (apply part-of (append (list up 'anr 'anr) path)))

		(theorem F lzSignIsBit ((X N P class)) "lz_signs X N P -> lz_bit P" (split 'Lid '(orld (Lsyl anl anr)) '(orrd (Lsyl anl anr))))
		(theorem F lzAddNoBits ((i set)) (str "i = " (number-text 6) " -> ~ paLT " (number-text 27) " i") (proof (by lia :cert ((0 1)))))
		(theorem F lzSubNoBits ((i set)) (str "i = " (number-text 7) " -> ~ paLT " (number-text 27) " i") (proof (by lia :cert ((0 1)))))

		(define env84 (env-of (word "i") (any "A") (word "N") (word "F") (any "B") (word "J") (word "Q") (any "K") (any "Z")))
		(define facts (str #"(((lz_hasOctets H A p /\ lz_hasOctets H B q) /\ ((lz_digits p N NA /\ lz_digits q J NB) /\ ((paLT N u8000000 /\ paLT J u8000000) /\ (paLT mz N /\ paLT mz J)))) /\ "
			#"(lz_signs V1 NA F /\ lz_signs V2 NB Q)) /\ (i = lp_add \/ i = lp_sub)"))
		(define goal (str "((lz_ready U I T P Y C L W /\\ lz_asks W S E (lz_sums i V1 V2)) /\\ ((lz_world U Y C L H M Z /\\ lz_cont Y C H K E) /\\ (" facts "))) -> "
			"lz_goes U I T P Y C L H M " env84 " lzb_84 S"))
		(define octets (fact 'anl 'anl 'anl))
		(define numbers (fact 'anl 'anl 'anr))
		(define signs (fact 'anl 'anr))
		(define (sizes-of side) (λ (d) `(Lsyl lz_digitsNat ,(pth (numbers d) 'anl side))))
		(define nat-n (part-of (sizes-of 'anl) 'anl))
		(define nat-j (part-of (sizes-of 'anr) 'anl))
		(define (two-nats d) `(iand ,(pth ((sizes-of 'anl) d) 'anr 'anl) ,(pth ((sizes-of 'anr) d) 'anr 'anl)))
		(define (bit-of side) (λ (d) `(Lsyl lzSignIsBit ,(pth (signs d) side))))
		(define (nat-bit bit) (λ (d) `(Lsyl anl (Lsyl lzBitWord ,(bit d)))))
		(define nat-f (nat-bit (bit-of 'anl)))
		(define nat-q (nat-bit (bit-of 'anr)))
		(define (nat-of known) (λ (d) `(mpbird (Lsyl bNatCong ,(at d 2)) (La1i ,(bkM-nat known)))))
		(define (is-or-not n known bit) (λ (d) (if (= bit 1) (at d 2) `(mpbird (noteqd (Lsyl Teqeq1 ,(at d 2))) (La1i ,(ne known n))))))
		(define (vals known) (λ (d)
			(list (word-at (nat-of known) d) (object 'hA) (word-at nat-n d) (word-at nat-f d) (object 'hB) (word-at nat-j d) (word-at nat-q d) (object 'hK) (object 'hZ))))
		# the jump K to `sum`, where the 2nd number has the sign that BIT says, a set by HQ, and the total at depth D is ONE more; ROW proves
		# that it is a value
		(define (to-sum k d env hq bit one row)
			(let ((ns (caddr k)) (in `(iand ,(ready d) ,(sums-in V row))) (numeral `(,(if (= one 1) 'orrd 'orld) ,refl)))
				(run-to 85 (map num ns) (map (λ (n) ((seen env n) d)) ns)
					(list (object 'hA) (word-at nat-n d) (word-at nat-f d) (object 'hB) (word-at nat-j d) (word-at (nat-bit bit) d) (word-at (lit one) d) (object 'hK) (object 'hZ))
					`(Lsyl anr (Lsyl lz_readyHas ,(fst (ready d))))
					(all-of '(g) `(Lsyl (lz_asksGoes hS ,V hE) (iand ,in (Lsyl (lz_toSum hA hB hF ,hq ,(num one) ,V hE hK hZ) (iand
						(iand (iand (Lsyl (lz_asksStop ,V hE) ,in) (iand ,(state d) ,(octets d))) ,(numbers d))
						(iand ,(at d d) (iand ,((bit-of 'anl) d) (iand ,(bit d) ,numeral)))))))))))
		(define (total-some bit one d)
			`(Lsyl (!! lz_totalSome x) (iand ,(two-nats d) (iand ,((bit-of 'anl) d) (iand ,(bit d) (,(if (= one 1) 'orrd 'orld) ,refl))))))
		(define (signed d) `(iand ,(two-nats d) ,(signs d)))
		(define k84 (body-of 84))
		(define add
			(let ((k (else-of (after 2 k84))) (env (env0 (vals 6))))
				(uses '(x) (total-some (bit-of 'anr) 0 2)
					((const 64 27) k84 3 env (λ (env) ((below 0 (lit 27) (nat-of 6) (λ (d) `(Lsyl lzAddNoBits ,(at d 2)))) (after 1 k84) 3 env (λ (env) (branch (after 2 k84) 3 env 0
						((const 64 6) k 3 env (λ (env) ((equal64 1 (nat-of 6) (lit 6) (is-or-not 6 6 1)) (after 1 k) 3 env (λ (env) (branch (after 2 k) 3 env 1
							((const 64 0) (then (after 2 k)) 3 env (λ (env)
								(to-sum (after 1 (then (after 2 k))) 3 env 'hQ (bit-of 'anr) 0 (arith-by (at 3 2) `(Lsyl lz_totalAdd (iand ,(signed 3) ,(at 3 3))))))))))))))))))))
		(define subtract
			(let*
				((k (else-of (after 2 k84))) (k2 (else-of (after 2 k))) (k3 (then (after 2 k2))) (env (env0 (vals 7)))
					(differs (λ (d) (at d 3))) (bit (λ (d) `(Lsyl lzDiffersBit ,(differs d)))))
				(uses '(r) `(Lsyl (!! lzDiffersSome r) (iand ,((bit-of 'anr) 2) (orrd ,refl))) (uses '(x) (total-some bit 1 3)
					((const 64 27) k84 4 env (λ (env) ((below 0 (lit 27) (nat-of 7) (λ (d) `(Lsyl lzSubNoBits ,(at d 2)))) (after 1 k84) 4 env (λ (env) (branch (after 2 k84) 4 env 0
						((const 64 6) k 4 env (λ (env) ((equal64 0 (nat-of 7) (lit 6) (is-or-not 6 7 0)) (after 1 k) 4 env (λ (env) (branch (after 2 k) 4 env 0
							((const 64 7) k2 4 env (λ (env) ((equal64 1 (nat-of 7) (lit 7) (is-or-not 7 7 1)) (after 1 k2) 4 env (λ (env) (branch (after 2 k2) 4 env 1
								((const 64 1) k3 4 env (λ (env)
									((xor64 nat-q (lit 1) (nat-bit bit) (λ (d) `(Lsyl lzBitWide ,(bit d))) (λ (d) `(Lsyl lz_differsXor ,(differs d)))) (after 1 k3) 4 env (λ (env)
										(to-sum (after 2 k3) 4 env V bit 1 (arith-by (at 4 2) `(Lsyl lz_totalSub (iand (iand ,(signed 4) ,(differs 4)) ,(at 4 4))))))))))))))))))))))))))))
		(theorem F lzToStrings ((U I T P Y C L H M A B N J F Q E K Z NA NB W S V1 V2 class) (p q i set) (bound g x r set)
				(hA #"xSet A") (hB #"xSet B") (hF #"xSet F") (hQ #"xSet Q") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) goal
			`(!! iald g (skr_sets ,(split ((fact 'anr) 1) add subtract))))
		(theorem F pub lz_toStrings ((U I T P Y C L H M A B N J F Q E K Z NA NB W S V1 V2 class) (p q i set)
				(hA #"xSet A") (hB #"xSet B") (hF #"xSet F") (hQ #"xSet Q") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) goal
			(named '(!! lzToStrings q1 q2 q3 hA hB hF hQ hS hE hK hZ)))
))
