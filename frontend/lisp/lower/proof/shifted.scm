# The blocks `shifted-left` and `shifted-right`: a count of bits is one of digits and the rest, and the result has a new object
(define-library (frontend lisp lower proof shifted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to pow)
		(only (frontend lisp lower proof digitloop) object number rows part goes env-of any word far-digit)
		(only (frontend lisp lower proof digitnew) to-size new-digits)
		(only (frontend lisp lower proof lets) const difference and64 shr shl sum below split-at after seen lit lit-below)
		(prefix (only (frontend lisp lower proof rows) lit) text-)
		(prefix (only (frontend lisp lower proof leftmade) F) frontend/lisp/lower/proof/leftmade:)
		(prefix (only (frontend lisp lower proof rightmade) F) frontend/lisp/lower/proof/rightmade:)
		(prefix (only (frontend lisp lower proof digitbits) F) frontend/lisp/lower/proof/digitbits:)
		(prefix (only (frontend lisp lower proof digitnew) F) frontend/lisp/lower/proof/digitnew:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/shifted"))
		(import-unit F frontend/lisp/lower/proof/leftmade:F)
		(import-unit F frontend/lisp/lower/proof/rightmade:F)
		(import-unit F frontend/lisp/lower/proof/digitbits:F)
		(import-unit F frontend/lisp/lower/proof/digitnew:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (natv p) `(Lsyl indNatCv ,p))

		# -- The end, for any new object

		(define new-text #"pNat n /\ (~ n = mz /\ paLT n u100000000) -> lz_trimsTo U I T P Y C L H M S (yo_ofObj o) F Z n G V")
		(def F lz_trimsNew ((U I T P Y C L H M S F Z G V class) (dummy o n set)) wff (str "A. o A. n (" new-text ")"))
		(theorem F lnsTrimsE ((U I T P Y C L H M S F Z G V class) (bound o n set)) (str "lz_trimsNew U I T P Y C L H M S F Z G V -> A. o A. n (" new-text ")") 'Lid)
		(define (new-at n o) (str "(pNat " n #" /\ (~ " n #" = mz /\ paLT " n " u100000000) -> lz_trimsTo U I T P Y C L H M S (yo_ofObj " o ") F Z " n " G V)"))
		(theorem F lnsTrimsC ((U I T P Y C L H M S F Z G V N class) (p o n set)) (str #"p = o /\ n = N -> (" (new-at "n" "p") " <-> " (new-at "N" "o") ")") (proof (by congr)))
		(theorem F lnsTrimsAt ((U I T P Y C L H M S F Z G V N class) (o set) (bound p n set))
			(str #"lz_trimsNew U I T P Y C L H M S F Z G V /\ (pNat N /\ (~ N = mz /\ paLT N u100000000)) -> lz_trimsTo U I T P Y C L H M S (yo_ofObj o) F Z N G V")
			`(Lmpd anr (!! opsUse p (La1i ,V) (!! opsUse n (Lsyl abpD_natSet ,(pth 'anl 'anr 'anl))
				(mpbid (Lsyl lnsTrimsC (iand anlr anr)) (Lsyl (!! eal n) (Lsyl (!! eal p) (Lsyl (!! lnsTrimsE p n) ,(fst (up 2))))))))))

		# -- The lowest K bits, by a mask M that has them all

		(theorem F lnsMaskLess ((M P class)) #"pNat M /\ pAdd (ms mz) M = P -> paLT M P" (proof (by lia :cert ((0 1)))))
		(theorem F lnsMask ((X Q R M K class) (bound i set)) #"((pNat Q /\ pNat R) /\ (pNat M /\ pNat K)) /\ (lz_cut X (pow2 K) Q R /\ pAdd (ms mz) M = pow2 K) -> abp_isAnd u40 X M R"
			(let*
				((g (λ path (apply pth (cons (up 2) path)))) (q (g 'anl 'anl 'anl)) (r (g 'anl 'anl 'anr)) (m (g 'anl 'anr 'anl)) (k (g 'anl 'anr 'anr)) (full (g 'anr 'anr)) (i (natv (pth (up 1) 'anr 'anl)))
					(high (λ (n less) `(Lsyl lboHigh (iand (iand (iand ,n ,k) ,i) (iand ,less anr))))))
				`(!! ialda i (casesda
					(Lsyl lzAndOne (iand
						(bicomd (bitrd (Lsyl lzBitSame (Lsyl lzCutTurn (iand (iand (La1i word_powNat) (iand ,q ,r)) ,(g 'anr 'anl 'anl)))) (Lsyl lbdBitLow (iand (iand (iand ,r ,q) (iand ,k ,i)) anr))))
						(mpbird (Lsyl con2b (Lsyl lboFlip (iand (iand (iand ,(nat 0) ,m) ,i) (iand anr ,full)))) (Lsyl lbiNoBit ,i))))
					(Lsyl lzAndNone (iand ,(high r (g 'anr 'anl 'anr)) ,(high m `(Lsyl lnsMaskLess (iand ,m ,full)))))))))
		(define d5 (text-lit 5))
		(define d31 (text-lit 31))
		(define m30 (- (expt 2 30) 1))
		(define max64 (- (expt 2 64) 1))
		(theorem F lnsCutM ((X P K Q R class)) "P = K -> (lz_cut X P Q R <-> lz_cut X K Q R)" (proof (by congr)))
		(theorem F lnsAnd31((W Q B class) (bound i set)) (str #"(pNat Q /\ pNat B) /\ lz_cut W u20 Q B -> abp_isAnd u40 W " d31 " B")
			`(Lsyl (!! lnsMask i) (iand (iand anl (La1i (iani ,(bkM-nat 31) ,(bkM-nat 5)))) (iand (mpbird (La1i (ax_mp ,(pow 5) lnsCutM)) anr) (La1i (Teqtr (Teqtr (ax_mp (Teqcom Tb10) Taddeq1) ,(bkM-add 1 31)) (Teqcom ,(pow 5))))))))

		# -- The count

		(define count-given #"W = pAdd (pMul u20 Q) B /\ paLT B u20")
		(define nats #"(pNat Q /\ pNat B) /\ pNat N")
		(theorem F lnsPow ((W Q B class)) #"(pNat Q /\ pNat B) /\ W = pAdd (pMul u20 Q) B -> pow2 W = pMul (lz_weight Q) (pow2 B)"
			`(mEqTrd (Lsyl word_powIdx anr) (mEqTrd (Lmpd ,(snd 'anl) (Lmpd (sylc pMulNat ,(nat 32) ,(fst 'anl)) (La1i (ax_mp ,(bkM-nat 2) word_powAdd))))
				(Lsyl Tmuleq1 (opsSym (Lsyl ldbWeight ,(fst 'anl)))))))
		(theorem F lnsPowTurned ((W Q B class)) #"(pNat Q /\ pNat B) /\ W = pAdd (pMul u20 Q) B -> pow2 W = pMul (pow2 B) (lz_weight Q)"
			'(mEqTrd lnsPow (La1i (ax_mp tru (Dmulcom (La1i lzWeightNat) (La1i word_powNat))))))
		(define left-low (str "(" nats #") /\ ((" count-given #") /\ (paLT N u8000000 /\ ~ paLT u100000000 W))"))
		(define q-low (str "paLT Q " (text-lit (+ (expt 2 27) 1))))
		(theorem F lnsCountLow1 ((W Q B N class)) (str "(" left-low #") /\ ~ " q-low " -> " q-low) (proof (by lia :cert ((0 -1) (3 1) (4 31)))))
		(theorem F lnsLeftLow1 ((W Q B N class)) (str "(" left-low #") /\ " q-low " -> "
				#"((paLT Q word_mod64 /\ paLT (pAdd Q N) u20000000) /\ (paLT (pAdd Q N) u100000000 /\ paLT (ms (pAdd Q N)) u100000000)) /\ (paLT (pAdd Q N) word_mod64 /\ paLT B word_mod64)")
			(proof (by lia :cert (((((0 -1) (3 1)) ((4 1) (2 1))) (((4 1) (2 1)) ((4 1) (2 1)))) (((0 -1) (2 1) (3 1)) ((0 -1) (3 1)))))))
		(theorem F lnsLeftLow ((W Q B N class)) (str left-low " -> "
				#"((paLT Q word_mod64 /\ paLT (pAdd Q N) u20000000) /\ (paLT (pAdd Q N) u100000000 /\ paLT (ms (pAdd Q N)) u100000000)) /\ (paLT (pAdd Q N) word_mod64 /\ paLT B word_mod64)")
			'(casesda lnsLeftLow1 (Lsyl lnsLeftLow1 (iand anl lnsCountLow1))))

		# -- `shifted-left`

		(define operand #"((lz_hasRuntime P /\ lz_stops U I T P Y C L S) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ ((lz_hasOctets H A b /\ lz_digits b N X) /\ (paLT N u8000000 /\ (pNat W /\ ~ paLT u100000000 W)))")
		(define env (env-of (any "A") (word "N") (word "G") (word "W") (any "F") (any "Z")))
		(define vals (list (object 'hA) (number 'hN) (number 'hG) (number 'hW) (object 'hF) (object 'hZ)))
		(define (fact what)
			(let ((g (λ path (apply part (cons 'anl path)))))
				(case what
					((runtime) (g 'anl 'anl 'anl)) ((stops) (g 'anl 'anl 'anr)) ((store) (g 'anl 'anr)) ((octets) (g 'anr 'anl)) ((low-n) (g 'anr 'anr 'anl)) ((nat-w) (g 'anr 'anr 'anr 'anl)) (else (g 'anr 'anr 'anr 'anr)))))
		(define (nat-n d) `(Lsyl anl (Lsyl lz_digitsNat ,(snd ((fact 'octets) d)))))
		# the count at depth 2: Q digits and B bits
		(define (cut d) (at d 2))
		(define (nat-q d) (natv (pth (cut d) 'anl 'anl)))
		(define (nat-b d) (natv (pth (cut d) 'anl 'anr)))
		(define (count d) `(iand (iand ,(nat-q d) ,(nat-b d)) ,(pth (cut d) 'anr 'anl)))
		(define (count-cut body) (uses '(r q) `(Lsyl (!! lz_cutSome q r) (iand ,((fact 'nat-w) 1) (La1i (iani ,(bkM-nat 32) ,(bkM-lt 0 32))))) body))
		(define (quotient-let low)
			(shr (fact 'nat-w) nat-q low (λ (d) `(Lsyl lz_cutDiv (iand (iand ,(nat 32) (iand ,(nat-q d) ,(pth (cut d) 'anl 'anr))) ,(snd (cut d)))))))
		(define (rest-lets low)
			(λ (k d env go)
				((const 64 31) k d env (λ (env)
					((and64 (fact 'nat-w) (lit 31) nat-b low (λ (d) `(Lsyl (!! lnsAnd31 i) (iand (iand ,(nat-q d) ,(nat-b d)) ,(snd (cut d)))))) (after 1 k) d env go)))))
		(define new-object `(xSetP ,(num 1) ,V))
		(define classes '(U I T P Y C L H M S A N X G W F Z))
		(define set-hyps '((hA #"xSet A") (hN #"xSet N") (hG #"xSet G") (hW #"xSet W") (hF #"xSet F") (hZ #"xSet Z")))

		(define left-given (str "(" operand #") /\ (((G = mz \/ G = u1) /\ lz_inverse G mz (pow2 W) J) /\ lz_trimsNew U I T P Y C L H M S F Z G (pAdd (pMul X (pow2 W)) J))"))
		(define k121 (body-of 121))
		(theorem F lnsLeft ((U I T P Y C L H M S A N X G W F Z J class) (b set) (bound g q r w o j e p n i set)
				(hA #"xSet A") (hN #"xSet N") (hG #"xSet G") (hW #"xSet W") (hF #"xSet F") (hZ #"xSet Z"))
			(str left-given " -> " (goes "H" env 121))
			(let*
				((low (λ path (λ (d) (apply pth (cons (at d 3) path))))) (low-sum (low 'anl 'anr 'anl)) (sum-nat (λ (d) `(sylc pAddNat ,(nat-q d) ,(nat-n d)))) (next (λ (d) `(Lsyl pSuccNat ,(sum-nat d)))) (is-w (λ (d) (snd (at d 4))))
					(d 4))
				`(!! iald g (skr_sets ,(count-cut
					(note `(Lsyl lnsLeftLow (iand (iand (iand ,(nat-q 2) ,(nat-b 2)) ,(nat-n 2)) (iand ,(snd (cut 2)) (iand ,((fact 'low-n) 2) ,((fact 'low-w) 2)))))
						`(!! opsUseNat w (Lsyl lnwRoomNat ,(next 3))
							,((quotient-let (low 'anl 'anl 'anl)) k121 d (rows vals) (λ (env) ((const 64 0) (after 1 k121) d env (λ (env)
								((sum 64 nat-n nat-q sum-nat (low 'anr 'anl) (λ (d) `(mpbird (Lsyl skxRemC (Daddcom ,(nat-n d) ,(nat-q d))) (Lsyl skxRemSelf (iand ,(sum-nat d) ,((low 'anr 'anl) d)))))) (after 2 k121) d env (λ (env)
									((const 64 1) (after 3 k121) d env (λ (env) ((far-digit sum-nat low-sum) (after 4 k121) d env (λ (env)
										((to-size next (low 'anl 'anr 'anr) is-w) (after 5 k121) d env (λ (env) ((rest-lets (low 'anr 'anr)) (after 7 k121) d env (λ (env)
											(new-digits 'o 'j 'e (after 9 k121) d env
												(list (object 'hA) (number 'hN) (number 'hG) (number V) (number V) (object 'hF) (object 'hZ)) (fact 'runtime) (fact 'stops) (fact 'store) next is-w
												(λ (d) `(Lsyl (lz_leftMade hA hN hG ,V ,V ,new-object hF hZ)
													(iand
														(iand
															(iand (iand ,((fact 'runtime) d) ,((fact 'octets) d))
																(iand (iand ,(nat-q d) ,(nat-n d)) (iand ,((low 'anl 'anl 'anr) d) (iand ,(nat-b d) ,(pth (cut d) 'anr 'anr)))))
															(iand (iand ,((part 'anr 'anl 'anl) d) (mpbid (Lsyl lzInverseP (Lsyl lnsPow ,(count d))) ,((part 'anr 'anl 'anr) d)))
																(iand (Lsyl Taddeq1 (Lsyl Tmuleq2 (Lsyl lnsPowTurned ,(count d))))
																	(Lsyl (!! lnsTrimsAt p n) (iand ,((part 'anr 'anr) d) (iand ,(next d) (iand (Lsyl pPeano1 ,(sum-nat d)),((low 'anl 'anr 'anr) d))))))))
														,(fst (at d 6)))))))))))))))))))))))))))

		# -- `shifted-right`

		(theorem F lnsRightLow ((Q B N T class)) (str "((" nats #") /\ pNat T) /\ (pAdd (ms Q) T = N /\ paLT N u8000000) -> "
				#"((pAdd Q (ms T) = N /\ paLT mz (ms T)) /\ (pAdd (ms T) Q = N /\ paLT (ms T) u100000000)) /\ ((paLT N u20000000 /\ paLT N word_mod64) /\ paLT (ms T) word_mod64)")
			(proof (by lia :cert (((((0 1)) #false) (((0 1)) ((0 1) (1 1)))) ((((1 1)) ((1 1))) ((0 1) (1 1)))))))
		(theorem F lnsNotLess ((W Q B N class)) (str "((" nats #") /\ (" count-given #")) /\ ~ paLT Q N -> ~ paLT W (pMul u20 N)") (proof (by lia :cert ((2 32) (0 -1)))))
		(theorem F lnsDivC ((X P K Q class)) "P = K -> (word_div X P Q <-> word_div X K Q)" (proof (by congr)))
		(define d30 (text-lit 30))
		(define (cut-text x q r) (str (text-lit x) " = pAdd (pMul u40000000 " (text-lit q) ") " (text-lit r) #" /\ paLT " (text-lit r) " u40000000"))
		(theorem F lnsCut0 () (cut-text 0 0 0) (proof (by lia)))
		(theorem F lnsCut1 () (cut-text max64 (- (expt 2 34) 1) m30) (proof (by lia)))
		# X has the lowest 30 bits R, by its cut CUT
		(define (and30 q r cut)
			`(ax_mp (iani (iani (iani ,(bkM-nat q) ,(bkM-nat r)) (iani ,(bkM-nat m30) ,(bkM-nat 30)))
				(iani (mpbir (ax_mp ,(pow 30) lnsCutM) ,cut) (Teqtr (Teqtr (ax_mp (Teqcom Tb10) Taddeq1) ,(bkM-add 1 m30)) (Teqcom ,(pow 30))))) (!! lnsMask i)))
		(define (env24 x) (env-of (word x) (any "F") (any "Z")))
		(theorem F lnsSmallC ((U I T P Y C L H M S F Z K Q class)) (str "K = Q -> (" (goes "H" (env24 "K") 24) " <-> " (goes "H" (env24 "Q") 24) ")") (proof (by congr)))

		(define word-1 (* 2 m30))
		(define right-given
			(str "(" operand #") /\ (((pNat V /\ word_div X (pow2 W) V) /\ lz_trimsNew U I T P Y C L H M S F Z G V) /\ ((G = mz /\ K = mz \/ G = u1 /\ K = " (text-lit word-1) #") /\ "
				"(~ paLT W (pMul u20 N) -> " (goes "H" (env24 "K") 24) ")))"))
		(define k125 (body-of 125))
		(theorem F lnsRight ((U I T P Y C L H M S A N X G W F Z K V class) (b set) (bound g q r t w o j e p n i h set)
				(hA #"xSet A") (hN #"xSet N") (hG #"xSet G") (hW #"xSet W") (hF #"xSet F") (hZ #"xSet Z"))
			(str right-given " -> " (goes "H" env 125))
			(let*
				((low (λ path (λ (d) (apply pth (cons (at d 3) path))))) (nat-t (λ (d) (natv (fst (at d 5))))) (nat-r (λ (d) `(Lsyl pSuccNat ,(nat-t d)))) (rest (λ path (λ (d) (apply pth (cons (at d 6) path)))))
					(is-w (λ (d) (snd (at d 7)))) (nats (λ (d) `(iand (iand ,(nat-q d) ,(nat-b d)) ,(nat-n d))))
					(new
						(λ (k d env)
							(uses '(t) `(Lsyl (!! lzLtE t) ,(at 4 4))
								(note `(Lsyl lnsRightLow (iand (iand ,(nats 5) ,(nat-t 5)) (iand ,(snd (at 5 5)) ,((fact 'low-n) 5))))
									`(!! opsUseNat w (Lsyl lnwRoomNat ,(nat-r 6))
										,(let ((d 7))
											((const 64 0) k d env (λ (env)
												((difference nat-n nat-q nat-r (rest 'anr 'anr) (λ (d) `(mpbird (Lsyl skxRemC ,((rest 'anl 'anr 'anl) d)) (Lsyl skxRemSelf (iand ,(nat-n d) ,((rest 'anr 'anl 'anr) d)))))) (after 1 k) d env (λ (env)
													((const 64 1) (after 2 k) d env (λ (env) ((to-size nat-r (rest 'anl 'anr 'anr) is-w) (after 3 k) d env (λ (env) ((rest-lets (low 'anr 'anr)) (after 5 k) d env (λ (env)
														(new-digits 'o 'j 'e (after 7 k) d env
															(list (object 'hA) (number 'hN) (number 'hG) (number V) (number V) (object 'hF) (object 'hZ)) (fact 'runtime) (fact 'stops) (fact 'store) nat-r is-w
															(λ (d) `(Lsyl (lz_rightMade hA hN hG ,V ,V obl_msSet ,new-object hF hZ)
																(iand
																	(iand
																		(iand
																			(iand (iand ,((fact 'runtime) d) ,((fact 'octets) d))
																				(iand (iand (iand ,(nat-q d) ,(nat-r d)) (iand ,((rest 'anl 'anl 'anl) d) ,((rest 'anr 'anl 'anl) d))) (iand ,(nat-b d) ,(pth (cut d) 'anr 'anr))))
																			,((rest 'anl 'anl 'anr) d))
																		(iand
																			(iand ,((part 'anr 'anl 'anl 'anl) d) (mpbid (Lsyl lnsDivC (Lsyl lnsPowTurned ,(count d))) ,((part 'anr 'anl 'anl 'anr) d)))
																			(Lsyl (!! lnsTrimsAt p n) (iand ,((part 'anr 'anl 'anr) d) (iand ,(nat-r d) (iand (Lsyl pPeano1 ,(nat-t d)) ,((rest 'anl 'anr 'anr) d)))))))
																	,(fst (at d 9))))))))))))))))))))))
					(small
						(λ (k d env)
							(let*
								((side (λ (z q m g rem is-cut)
									(let ((d (+ d 1)))
										((const 64 0) k d env (λ (env)
											((difference (lit 0) (λ (d) `(mpbird (Lsyl bNatCong ,(fst 'anr)) ,(nat g))) (lit z) (lit-below z (expt 2 64)) (λ (_) rem)) (after 1 k) d env (λ (env)
												((const 64 m30) (after 2 k) d env (λ (env)
													((and64 (lit z) (lit m30) (lit m) (lit-below m (expt 2 64)) (λ (_) `(La1i ,(and30 q m is-cut)))) (after 3 k) d env (λ (env)
														((shl (lit m) (lit (* 2 m)) (lit-below (* 2 m) (expt 2 64)) (λ (_) `(La1i ,(bkM-mul m 2)))) (after 4 k) d env (λ (env)
															(let* ((k (after 5 k)) (names (caddr k)))
																(run-to 24 (map num names) (map (λ (x) ((seen env x) d)) names) (list (number (num (* 2 m))) (object 'hF) (object 'hZ)) ((fact 'runtime) d)
																	(all-of '(g) `(mpbid (Lsyl lnsSmallC ,(snd 'anr))
																		(Lmpd (Lsyl lnsNotLess (iand (iand ,(nats d) ,(snd (cut d))) ,(at d 4))) ,((part 'anr 'anr 'anr) d))))))))))))))))))))
								(split ((part 'anr 'anr 'anl) d)
									(side 0 0 0 0 `(mpbird (Lsyl skxRemC (mEqTrd (Lsyl Taddeq2 ,(fst 'anr)) (Dadd02 ,(nat 0)))) (Lsyl skxRemSelf (iand ,(nat 0) (La1i ,(bkM-lt 0 (expt 2 64)))))) 'lnsCut0)
									(side max64 (- (expt 2 34) 1) m30 1 `(Lsyl (!! llmWrap h) ,(fst 'anr)) 'lnsCut1))))))
				`(!! iald g (skr_sets ,(count-cut
					(note `(Lsyl lnsLeftLow (iand (iand (iand ,(nat-q 2) ,(nat-b 2)) ,(nat-n 2)) (iand ,(snd (cut 2)) (iand ,((fact 'low-n) 2) ,((fact 'low-w) 2)))))
						((quotient-let (low 'anl 'anl 'anl)) k125 3 (rows vals) (λ (env) (split-at below (after 1 k125) 3 env nat-q nat-n new small)))))))))
))
