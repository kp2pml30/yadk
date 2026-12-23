# Block 6: the bits of an octet become a number, from the highest one
(define-library (frontend sx baseline proof bits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-mul)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of after)
		(only (frontend sx baseline proof list) MZ BV8 BIT set-content)
		(prefix (only (frontend sx baseline proof list) F) frontend/sx/baseline/proof/list:)
		(prefix (only (frontend sx baseline proof nums) F) frontend/sx/baseline/proof/nums:))
	(export F code-at)
	(begin
		(define F (unit "frontend/sx/baseline/proof/bits"))
		(import-unit F frontend/sx/baseline/proof/list:F)
		(import-unit F frontend/sx/baseline/proof/nums:F)
		(define V 'xSetS)
		(def F skl_code ((P B T class)) wff
			#"(((skv_is P u1 (pr (sxd_from1 mz) skb_1) /\ pr B (pr (linux_amd64_exitEvent u2) mz) e. T) /\ skv_is P (Tb1 u2) (pr (sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))) skb_5)) /\ skv_is P (Tb0 (Tb1 u1)) (pr (sxd_from1 (sxd_cons yo_any (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u8) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u1) mz)))))))) skb_6)) /\ (skv_is P (Tb1 (Tb1 u1)) (pr (sxd_from1 (sxd_cons yo_any (sxd_cons yo_any (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u8) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))))))))) skb_7) /\ skv_is P u8 (pr (sxd_from1 (sxd_cons yo_any (sxd_cons yo_any (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))))) skb_8))")
		(define (code-at p n)
			(case n
				((1) (pth p 'anl 'anl 'anl 'anl)) ((exit) (pth p 'anl 'anl 'anl 'anr)) ((5) (pth p 'anl 'anl 'anr)) ((6) (pth p 'anl 'anr))
				((7) (pth p 'anr 'anl)) ((8) (pth p 'anr 'anr))))
		(define (inv z h x v n y g)
			(string-append "((skt_is " h " " x " " v " /\\ sxm_nat " n " " v ") /\\ skt_is " h " " z " L) /\\ (((pNat " n " /\\ pNat " y ") /\\ paLT " y " u100) /\\ (X = pAdd (pMul u100 " n ") " y
				" /\\ (~ " n " = mz /\\ " g " = u1 \\/ " n " = mz /\\ " g " = mz)))"))
		(define (bits-body h x v n y g)
			(string-append (inv "Z" h x v n y g) " -> skr_run I T P R " h " M (skl_env6 " x " Z U E " y " C " g ") skb_6 B"))
		(def F skl_list ((I T P R M U E B S class) (dummy h z v set)) wff
			#"A. h A. z A. v (skt_is h z v /\ sxm_nats S v -> skr_run I T P R h M (skl_env3 z U E) skb_5 B)")
		(def F skl_bits ((I T P R M U E B Z L C X class) (dummy h x v n y g set)) wff
			(string-append "A. h A. x A. v A. n A. y A. g (" (bits-body "h" "x" "v" "n" "y" "g") ")"))
		(theorem F sklBitsIs ((I T P R M U E B Z L C X class) (bound h x v n y g set))
			(string-append "skl_bits I T P R M U E B Z L C X <-> A. h A. x A. v A. n A. y A. g (" (bits-body "h" "x" "v" "n" "y" "g") ")") (named '(ibii Lid Lid)))
		(define F (congr-lemmas F '((skl_env6 7 #f) (sxm_nats 2 #t) (skl_bits 12 #t))))

		# Its use for terms
		(define bits-specs `((q1 ,(pth 'anr 'anl 'anl 'anl)) (q2 ,(pth 'anr 'anl 'anl 'anr)) (q3 ,(pth 'anr 'anl 'anr 'anl)) (q4 ,(pth 'anr 'anl 'anr 'anr)) (q5 ,(pth 'anr 'anr 'anl)) (q6 ,(pth 'anr 'anr 'anr))))
		(theorem F sklBitsAt ((I T P R M U E B Z L C X H W A N Y G class))
			(string-append "(" (inv "Z" "H" "W" "A" "N" "Y" "G") " /\\ skl_bits I T P R M U E B Z L C X) /\\ (((xSet H /\\ xSet W) /\\ (xSet A /\\ xSet N)) /\\ (xSet Y /\\ xSet G)) -> skr_run I T P R H M (skl_env6 W Z U E Y C G) skb_6 B")
			(named (with-sets bits-specs (λ (d lf rl eq)
				(lf '(skr_run I T P R q1 M (skl_env6 q2 Z U E q5 C q6) skb_6 B)
					`(Lmpd ,(rl '(and (and (and (skt_is q1 q2 q3) (sxm_nat q4 q3)) (skt_is q1 Z L)) (and (and (and (pNat q4) (pNat q5)) (paLT q5 u100)) (and (= X (pAdd (pMul u100 q4) q5)) (or (and (not (= q4 mz)) (= q6 u1)) (and (= q4 mz) (= q6 mz))))))
							`(Lsyl ,(pth 'anl 'anl) ,(up d)))
						,(all-of '(q1 q2 q3 q4 q5 q6) `(Lsyl (bi1i (!! sklBitsIs q1 q2 q3 q4 q5 q6)) (Lsyl ,(pth 'anl 'anr) ,(up d))))))))))

		# What a shift of Y does: D is the high bit, K is the rest and Z the new octet
		(define (half d k z)
			(string-append "((pNat " k " /\\ paLT " k " u80) /\\ pAdd (pMul " d " u80) " k " = y) /\\ ((pNat " z " /\\ paLT " z " u100) /\\ pAdd (pMul " d " u100) " z " = pMul y u2)"))
		(theorem F sklHalf1 ((Y K class)) #"(pNat K /\ pAdd u80 K = Y) /\ paLT Y u100 -> ((pNat K /\ paLT K u80) /\ pAdd (pMul u1 u80) K = Y) /\ ((pNat (pAdd K K) /\ paLT (pAdd K K) u100) /\ pAdd (pMul u1 u100) (pAdd K K) = pMul Y u2)" (proof (by lia :cert (((#false ((0 1) (1 1))) ((0 1))) ((#false ((0 2) (1 2))) ((0 2)))))))
		(theorem F sklHalf0 ((Y class)) #"pNat Y /\ paLT Y u80 -> ((pNat Y /\ paLT Y u80) /\ pAdd (pMul mz u80) Y = Y) /\ ((pNat (pAdd Y Y) /\ paLT (pAdd Y Y) u100) /\ pAdd (pMul mz u100) (pAdd Y Y) = pMul Y u2)" (proof (by lia :cert (((#false ((0 1))) #false) ((#false ((0 2))) #false)))))
		(theorem F sklDouble1 ((X N Y K class)) #"((pNat N /\ pNat K) /\ pAdd u80 K = Y) /\ X = pAdd (pMul u100 N) Y -> pAdd X X = pAdd (pMul u100 (Tb1 N)) (pAdd K K)" (proof (by lia :cert ((1 2) (0 -2)))))
		(theorem F sklDouble0 ((X N Y class)) #"(pNat N /\ pNat Y) /\ X = pAdd (pMul u100 N) Y -> pAdd X X = pAdd (pMul u100 (Tb0 N)) (pAdd Y Y)" (proof (by lia :cert ((0 2)))))
		(theorem F sklDoubleZ ((X N Y class)) #"((pNat N /\ pNat Y) /\ X = pAdd (pMul u100 N) Y) /\ N = mz -> pAdd X X = pAdd (pMul u100 N) (pAdd Y Y)" (proof (by lia :cert ((0 2) (1 256)))))
		(theorem F sklOddPos ((N class)) #"pNat N -> paLT mz (Tb1 N)" (proof (by lia)))
		(theorem F sklEvenPos ((N class)) #"pNat N /\ paLT mz N -> paLT mz (Tb0 N)" (proof (by lia :cert ((0 1)))))
		(define (not-zero lt) `(Lsyl (con3 (opsSym Lid)) (la_ltNe (La1i pZeroNat) ,lt)))
		(theorem F sklOddNe ((N class)) #"pNat N -> ~ Tb1 N = mz" (not-zero 'sklOddPos))
		(theorem F sklEvenNe ((N class)) #"pNat N /\ ~ N = mz -> ~ Tb0 N = mz" (not-zero '(Lsyl sklEvenPos (iand anl sklPos))))

		# The ops on the octet
		# the power 2 N + 1 of 2 from P of the power N
		(define (pow-odd n p)
			(let ((q (expt 2 n)))
				`(Teqtr (word_powSucc ,(bkM-nat 2) ,(bkM-nat (* 2 n))) (Teqtr (Tmuleq1 (Teqtr (word_powAdd ,(bkM-nat 2) ,(bkM-nat n) ,(bkM-nat n))
					(Teqtr (Tmuleq1 ,p) (Teqtr (Tmuleq2 ,p) ,(bkM-mul q q))))) ,(bkM-mul (* q q) 2)))))
		(theorem F sklPow7 () #"pow2 (Tb1 (Tb1 u1)) = u80" (pow-odd 3 (pow-odd 1 'abp_pow1)))
		(theorem F sklDiv ((X K Q R class)) #"pNat R -> paLT R K -> pAdd (pMul Q K) R = X -> word_div X K Q"
			(named `(exp @ exp @ !! opsUseNat q1 ,(fst 'anl) @ Lsyl (!! iex q1) @
				iand (iand ,(fst 'anr) (mpbid (Lsyl word_ltCongL (opsSym ,(snd 'anr))) ,(snd (fst 'anl)))) (mEqTrd (sylc pAddEq ,refl ,(snd 'anr)) ,(snd 'anl)))))
		(theorem F sklDivI ((D K Y class)) #"(pNat K /\ paLT K u80) /\ pAdd (pMul D u80) K = Y -> word_div Y (pow2 (Tb1 (Tb1 u1))) D"
			`(mpbird (La1i (ax_mp sklPow7 xDivK)) (Lmpd anr (Lmpd ,(snd 'anl) (Lsyl sklDiv ,(fst 'anl))))))
		(theorem F sklRemC ((A B M N S class)) #"A = B /\ M = N -> (paRem A M S <-> paRem B N S)" (proof (by congr)))
		(theorem F sklRemShl ((D Y Z class)) #"pNat D /\ ((pNat Z /\ paLT Z u100) /\ pAdd (pMul D u100) Z = pMul Y u2) -> paRem (pMul Y (pow2 u1)) (pow2 u8) Z"
			`(mpbird (La1i (ax_mp (iani (Tmuleq2 abp_pow1) skn_pow8) sklRemC)) (iand ,(pth 'anr 'anl 'anr) (word_quoI anl (Lsyl anr anr)))))
		(theorem F sklRemBitC ((A M N S class)) #"M = N -> (paRem A M S <-> paRem A N S)" (proof (by congr)))
		(theorem F sklRemBit ((X class)) #"pNat X /\ paLT X u2 -> paRem X (pow2 u1) X"
			`(mpbird (La1i (ax_mp abp_pow1 sklRemBitC)) (Lmpd anr (Lmpd anl (La1i (ax_mp ,(bkM-nat 2) word_remSmall))))))
		(theorem F sklIsC ((G N T X Y class)) #"X = Y -> (skv_is G N (pr T X) <-> skv_is G N (pr T Y))" (proof (by congr)))
		(theorem F sklOctet ((X class)) #"pNat X -> xSet (pr (yb_bv u8) X)" (named `(Lsyl abpD_prSetS (iand (La1i ,BV8) abpD_natSet))))
		(theorem F sklWide ()#"~ paLT u8 u1" (proof (by lia)))

		(define k6 (cadr (block-of 6)))
		(define BVS (set-of-types (list ANY ANY BV64 BV64 BV8 BV64 BIT)))
		(define (closed nat lt rule) `(La1i (ax_mp (iani ,nat ,lt) ,rule)))
		(define (one-bit b) (closed (bkM-nat b) (bkM-lt b 2) 'skvBit))
		# Block 6 with bits left, from the environment ENV: B is the high bit, HALF says what the shift does, and the numbers are of
		# the names in the context: Y, C and C - 1. TAIL gets the environment at the last branches
		(define (to-bit b env stores half ny nc nk dec tail)
			(let* ((at (λ (n) (after n k6))) (one `(La1i ,(bkM-nat 1))) (nb `(La1i ,(bkM-nat b)))
						(nz (pth half 'anr 'anl 'anl)) (b8 `(xSetP ,BV8 ,(num b)))
						(e1 (put-word 8 `(La1i ,(bkM-nat 8)) env)) (e2 (put-word 9 '(La1i pZeroNat) e1)) (e3 (put-test 9 0 e2))
						(e4 (put-word 9 one e3)) (e5 (put-word 6 nk e4)) (e6 (cons (list 10 `(La1i ,b8) #t) e5)) (e7 (put-test 10 b e6))
						(e8 (cons (list 5 `(Lsyl sklOctet ,nz) #t) e7)))
				(run-let (at 0) BV64 (const-op stores 8) (run-let (at 1) BV64 (const-op stores 0)
					(run-let (at 2) BIT (test-op 'skv_opEq stores (look e2 6) (look e2 9) nc '(La1i pZeroNat) `(orrd (iand ,(cadr dec) ,refl)))
						`(skr_branch0 ,(num 9) ,(set-of-body (caddr (at 3))) ,(set-of-body (cadddr (at 3))) ,(look e3 9)
							,(run-let (at 4) BV64 (const-op stores 1)
								(run-let (at 5) BV64 (word-op 'skv_opSub stores (look e4 6) (look e4 9) nc one nk (caddr dec) (car dec))
									(run-let (at 6) BV8 `(Lsyl (skv_opLshr ,(num 7) ,(num 8)) (iand ,stores (iand (iand ,(look e5 5) ,ny)
											(iand ,(closed (bkM-nat b) (bkM-lt b 256) 'skn_bits8) (Lsyl sklDivI ,(fst half))))))
										(run-let (at 7) BIT `(Lsyl (skv_opTrunc ,(num 1) ,(num 8)) (iand ,stores (iand (iand ,(look e6 10) (iand ,nb (La1i sklWide)))
												(iand ,(one-bit b) ,(closed (bkM-nat b) (bkM-lt b 2) 'sklRemBit)))))
											(run-let (at 8) BV8 `(Lsyl (skv_opShl ,(num 1) ,(num 8)) (iand ,stores (iand (iand ,(look e7 5) ,ny)
													(iand (Lsyl skn_bits8 ,(pth half 'anr 'anl)) (Lsyl sklRemShl (iand ,nb ,(snd half)))))))
												(tail e8))))))))))))

		(theorem F sklRemCount ((K C class)) #"pAdd K u1 = C /\ (pNat C /\ paLT C word_mod64) -> paRem (pAdd K u1) (pow2 u40) C"
			'(mpbird (Lsyl skxRemC anl) (Lsyl skxRemSelf anr)))
		(theorem F sklLtCount ((K C class)) #"(pAdd K u1 = C /\ (pNat K /\ pNat C)) /\ paLT C word_mod64 -> paLT K word_mod64" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F sklWord1 () #"Tb1 u100 = pAdd (pMul u100 u2) u1" (proof (by lia)))
		(theorem F sklWord0 () #"Tb1 u80 = pAdd (pMul u100 u1) u1" (proof (by lia)))
		(define (step-case hyp)
			(string-append
				"((skl_code P B T /\\ ((pNat U /\\ pNat E) /\\ xSet L)) /\\ (((pNat C /\\ pNat K) /\\ (pAdd K u1 = C /\\ paLT C word_mod64)) /\\ ~ C = mz)) /\\ skl_bits I T P R M U E B z L K (pAdd X X) /\\ ("
				(inv "z" "h" "x" "v" "n" "y" "g") ")" hyp " -> skr_run I T P R h M (skl_env6 x z U E y C g) skb_6 B"))
		# the parts of that context, by a proof P of it, or C of it without HYP
		(define (old c x)
			(let ((base (pth c 'anl 'anl)) (inv (pth c 'anr)))
				(case x
					((nu) (pth base 'anl 'anr 'anl 'anl)) ((ne) (pth base 'anl 'anr 'anl 'anr)) ((ls) (pth base 'anl 'anr 'anr)) ((cn) (pth base 'anr 'anr))
					((nc) (pth base 'anr 'anl 'anl 'anl)) ((nk) (pth base 'anr 'anl 'anl 'anr)) ((sum) (pth base 'anr 'anl 'anr 'anl)) ((lt) (pth base 'anr 'anl 'anr 'anr))
					((next) (pth c 'anl 'anr)) ((case) (pth inv 'anr 'anr 'anr))
					((is) (pth inv 'anl 'anl 'anl)) ((num) (pth inv 'anl 'anl 'anr)) ((list) (pth inv 'anl 'anr))
					((nn) (pth inv 'anr 'anl 'anl 'anl)) ((ny) (pth inv 'anr 'anl 'anl 'anr)) ((ly) (pth inv 'anr 'anl 'anr)) ((eq) (pth inv 'anr 'anr 'anl))
					(else (code-at (pth base 'anl 'anl) x)))))
		(define (given p x)
			(case x
				((half) (pth p 'anr 'anl)) ((sum2) (pth p 'anr 'anr 'anl)) ((seen) (pth p 'anr 'anr 'anr))
				((nz) (pth p 'anr 'anl 'anr 'anl 'anl)) ((lz) (pth p 'anr 'anl 'anr 'anl 'anr))
				(else (old `(Lsyl anl ,p) x))))
		(define (step-vals p y c)
			(let ((ov (object-of `(La1i ,V)))) (list ov ov (word-of (given p 'nu)) (word-of (given p 'ne)) (set-content BV8 y) (word-of c) (cons BIT `(La1i ,V)))))
		# The case with the high bit B; TAIL gets the environment at the last branches
		(define (run-case b tail)
			(let* ((g (λ (x) (given 'anl x))) (nc (g 'nc)) (nk (g 'nk)) (sum (g 'sum)) (lt (g 'lt)))
				`(skr_sets ,(to-bit b (enter (step-vals 'anl (g 'ny) nc)) 'anr (g 'half) (g 'ny) nc nk
					(list `(Lsyl sklRemCount (iand ,sum (iand ,nc ,lt))) (g 'cn) `(Lsyl sklLtCount (iand (iand ,sum (iand ,nk ,nc)) ,lt)))
					tail))))
		# the rest runs by the hypothesis for C - 1, in the context of P: IS is of the new number, NN that it is one, LIST of the list
		(define (run-next p is list nn case v-set g-set)
			`(Lsyl sklBitsAt (iand (iand (iand (iand ,is ,list) (iand (iand (iand ,nn ,(given p 'nz)) ,(given p 'lz)) (iand ,(given p 'sum2) ,case))) ,(given p 'next))
				(iand (iand (La1i (iani ,V ,V)) (iand ,v-set (Lsyl abpD_natSet ,nn))) (iand (Lsyl abpD_natSet ,(given p 'nz)) ,g-set)))))
		# a new cell for the word W = 256 * T + 1 by the branch K; T-WORD proves that, IS and NN are of the number, NZ that it is not 0
		(define (run-cell k env w t t-word is nn nz v-set)
			(let* ((g (λ (x) (given 'anl x))) (nw (bkM-nat w)) (h (λ (x) (given '(Lsyl anl anl) x))) (p `(Lsyl anl ,(up 2))))
				(run-let k BV64 (const-op 'anr w)
					(run-new 'o 'j (cadddr k) (put-word 11 `(La1i ,nw) env) 1 8 (append (take (step-vals 'anl (g 'nz) (g 'nk)) 6) (list (word-of `(La1i ,nw))))
						(set-of-body (cadr (block-of 7))) (g 7) (g 1) (g 'exit)
						`(!! sklBit d f anr ,(h 'nu) ,(h 'ne) ,(h 'nz) ,(h 'nk) (La1i ,(bkM-nat t)) (La1i (iani ,nw ,(bkM-lt w (expt 2 64)))) (La1i ,t-word)
							(La1i ,V) ,(h 'is) ,(h 6)
							,(run-next p `(iand ,(snd 'anr) ,(is p)) `(Lsyl skt_isKeep (iand ,(fst 'anr) ,(given p 'list))) (nn p)
								`(orld (iand ,(nz p) ,refl)) v-set `(La1i ,(num 1))))))))
		(define kb (after 9 k6))
		(define (branch rule k env go)
			`(,rule ,(num (cadr k)) ,(set-of-body (caddr k)) ,(set-of-body (cadddr k)) ,(look env (cadr k)) ,go))
		(define (num-by rule) (λ (p) `(Lsyl ,rule ,(given p 'nn))))
		(define (case-hyp d k n seen)
			(let ((z (string-append "(pAdd " k " " k ")")))
				(step-case (string-append " /\\ ((" (half d k z) ") /\\ (pAdd X X = pAdd (pMul u100 " n ") " z " /\\ " seen "))"))))
		# a bit 1
		(theorem F sklStep1 ((I T P R M U E B L C K X class) (z h x v n y g k set) (bound o j d f set)) (case-hyp "u1" "k" "(Tb1 n)" "~ Tb1 n = mz")
			(run-case 1 (λ (env)
				(branch 'skr_branch1 kb env (run-cell (caddr kb) env 513 2 'sklWord1
					(λ (p) `(Lsyl skn_one (iand ,(given p 'nn) ,(given p 'num)))) (num-by 'sknOdd) (λ (p) (given p 'seen)) '(La1i (! sknB1Set v)))))))
		# the environment with the name 7 as the bit that G-IS says
		(define (put-seen g-is env) (cons (list 7 `(mpbid (Lsyl sklIsC ,g-is) ,(look env 7)) #f) (remove (λ (e) (= (car e) 7)) env)))
		(define k0 (cadddr kb))
		(define (zero-run rule go)
			(run-case 0 (λ (env) (branch 'skr_branch0 kb env (branch rule k0 (put-seen (snd (given 'anl 'seen)) env) (go env))))))
		# a bit 0 after a bit 1
		(theorem F sklStep0 ((I T P R M U E B L C K X class) (z h x v n y g set) (bound o j d f set)) (case-hyp "mz" "y" "(Tb0 n)" "(~ n = mz /\\ g = u1)")
			(zero-run 'skr_branch1 (λ (env)
				(let ((nz (λ (p) (fst (given p 'seen)))))
					(run-cell (caddr k0) env 257 1 'sklWord0
						(λ (p) `(Lsyl skn_two (iand (iand ,(given p 'nn) ,(nz p)) ,(given p 'num)))) (num-by 'sknEven)
						(λ (p) `(Lsyl sklEvenNe (iand ,(given p 'nn) ,(nz p)))) '(La1i (! sknB0Set v)))))))
		# a leading 0
		(theorem F sklStepZ ((I T P R M U E B L C K X class) (z h x v n y g set)) (case-hyp "mz" "y" "n" "(n = mz /\\ g = mz)")
			(zero-run 'skr_branch0 (λ (env)
				(let* ((g (λ (x) (given 'anl x))) (vals (step-vals 'anl (g 'nz) (g 'nk))))
					(run-jump 6 env '(1 2 3 4 5 6 7) vals (set-of-types (map car vals)) (set-of-body k6) (g 6)
						(run-next 'anl `(iand ,(g 'is) ,(g 'num)) (g 'list) (g 'nn) `(orrd ,(g 'seen)) `(La1i ,V) `(La1i ,V)))))))
		(define step-base "((skl_code P B T /\\ ((pNat U /\\ pNat E) /\\ xSet L)) /\\ (((pNat C /\\ pNat K) /\\ (pAdd K u1 = C /\\ paLT C word_mod64)) /\\ ~ C = mz)) /\\ skl_bits I T P R M U E B z L K (pAdd X X)")
		(theorem F sklStepAll ((I T P R M U E B L C K X class) (z set) (bound h x v n y g k o j d f set)) (string-append step-base " -> skl_bits I T P R M U E B z L C X")
			`(Lsyl (bi2i (!! sklBitsIs h x v n y g)) (!! iald h @ !! iald x @ !! iald v @ !! iald n @ !! iald y @ !! iald g @ exp @ casesd
				(exp ,(el2 (old 'anl 'case)
					`(exp (Lsyl (!! sklStep0 o j d f) (iand ,(up 2) (iand (Lsyl sklHalf0 (iand ,(old (up 2) 'ny) ,(snd (up 1))))
						(iand (Lsyl sklDouble0 (iand (iand ,(old (up 2) 'nn) ,(old (up 2) 'ny)) ,(old (up 2) 'eq))) anr)))))
					`(exp (Lsyl sklStepZ (iand ,(up 2) (iand (Lsyl sklHalf0 (iand ,(old (up 2) 'ny) ,(snd (up 1))))
						(iand (Lsyl sklDoubleZ (iand (iand (iand ,(old (up 2) 'nn) ,(old (up 2) 'ny)) ,(old (up 2) 'eq)) ,(fst 'anr))) anr)))))))
				(exp ,(uses '(k) `(Lsyl (!! skmGap k) (iand (iand (La1i ,(bkM-nat 128)) ,(old 'anl 'ny)) anr))
					(let ((k-nat `(Lsyl indNatCv ,(fst 'anr))) (o (λ (x) (old (up 2) x))))
						`(Lsyl (!! sklStep1 o j d f) (iand ,(up 2) (iand (Lsyl sklHalf1 (iand (iand ,k-nat ,(snd 'anr)) ,(o 'ly)))
							(iand (Lsyl sklDouble1 (iand (iand (iand ,(o 'nn) ,k-nat) ,(snd 'anr)) ,(o 'eq))) (Lsyl sklOddNe ,(o 'nn))))))))))))
		(theorem F sklStep ((I T P R M U E B L C K X class) (z set)) (string-append step-base " -> skl_bits I T P R M U E B z L C X") (named 'sklStepAll))

		# No bits left: the number goes to the front of the list
		(theorem F sklListIs ((I T P R M U E B S class) (bound h z v set)) #"skl_list I T P R M U E B S <-> A. h A. z A. v (skt_is h z v /\ sxm_nats S v -> skr_run I T P R h M (skl_env3 z U E) skb_5 B)" (named '(ibii Lid Lid)))
		(theorem F skl_listAt ((I T P R M U E B S H Z W class))
			#"skl_list I T P R M U E B S /\ ((xSet H /\ (xSet Z /\ xSet W)) /\ (skt_is H Z W /\ sxm_nats S W)) -> skr_run I T P R H M (skl_env3 Z U E) skb_5 B"
			(named (with-sets `((q1 ,(pth 'anr 'anl 'anl)) (q2 ,(pth 'anr 'anl 'anr 'anl)) (q3 ,(pth 'anr 'anl 'anr 'anr))) (λ (d lf rl eq)
				(lf '(skr_run I T P R q1 M (skl_env3 q2 U E) skb_5 B)
					`(Lmpd ,(rl '(and (skt_is q1 q2 q3) (sxm_nats S q3)) `(Lsyl ,(pth 'anr 'anr) ,(up d)))
						,(all-of '(q1 q2 q3) `(Lsyl (bi1i (!! sklListIs q1 q2 q3)) (Lsyl anl ,(up d))))))))))
		(define same-num #"((pNat A /\ (pNat N /\ pNat Y)) /\ (paLT Y u100 /\ pMul u100 A = pAdd (pMul u100 N) Y))")
		(theorem F sklSame1 ((A N Y class)) (string-append same-num #" /\ paLT A N -> paLT mz mz") (proof (by lia :cert ((0 -1) (2 256)))))
		(theorem F sklSame2 ((A N Y class)) (string-append same-num #" /\ paLT N A -> paLT mz mz") (proof (by lia :cert ((0 1) (1 1) (2 256)))))
		(theorem F sklNo10 () #"~ paLT mz mz" (proof (by lia)))
		(theorem F sklSameNum ((A N Y class)) (string-append same-num #" -> ~ paLT A N /\ ~ paLT N A")
			'(iand (mtd (La1i sklNo10) (exp sklSame1)) (mtd (La1i sklNo10) (exp sklSame2))))
		(theorem F sklTri ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT B A /\ ~ paLT A B) -> A = B"
			`(Lmpd (sylc word_compare ,(fst 'anl) ,(snd 'anl)) (eord
				(exp (Lmpd (bytes_leCases (Lsyl ,(snd 'anl) anl) anr) (eord (exp (opsSym anr)) (exp (sylc absurd ,(fst (snd (up 2))) anr)))))
				(exp (sylc absurd (Lsyl ,(snd 'anr) anl) anr)))))
		(theorem F sklNatNumC ((N A V class)) #"N = A -> (sxm_nat N V <-> sxm_nat A V)" (proof (by congr)))
		(define done-text #"((skl_code P B T /\ (pNat U /\ pNat E)) /\ ((skl_list I T P R M U E B S /\ (S = seq_cons a s /\ xSet S)) /\ sxm_nats s l)) /\ (finiteNat a /\ X = pMul u100 a)")
		(theorem F sklDoneAll ((I T P R M U E B S X class) (z a s l set) (bound h x v n y g o j d f set)) (string-append done-text " -> skl_bits I T P R M U E B z l mz X")
			(let* ((at (λ (n) (after n k6))) (zero '(La1i pZeroNat)) (ov (object-of `(La1i ,V))) (base (λ (p) `(Lsyl ,p ,(up 2)))) (inv (λ path `(Lsyl ,(apply pth (cons 'anr path)) anl)))
						(nu (base (pth 'anl 'anl 'anr 'anl))) (ne* (base (pth 'anl 'anl 'anr 'anr))) (ny (inv 'anr 'anl 'anl 'anr)) (cd (λ (x) (base (code-at (pth 'anl 'anl 'anl) x))))
						(e2 (put-word 9 zero (put-word 8 `(La1i ,(bkM-nat 8)) (enter (list ov ov (word-of nu) (word-of ne*) (set-content BV8 ny) (word-of zero) (cons BIT `(La1i ,V)))))))
						(e3 (put-test 9 1 e2)) (t (caddr (at 3))) (e4 (put-word 9 `(La1i ,(bkM-nat 2)) e3))
						(in (λ (p) `(Lsyl ,p anl))) (b2 (λ (p) `(Lsyl ,p ,(up 4)))) (i2 (λ path `(Lsyl ,(apply pth (cons 'anr path)) (Lsyl anl ,(up 2))))))
				`(Lsyl (bi2i (!! sklBitsIs h x v n y g)) (!! iald h @ !! iald x @ !! iald v @ !! iald n @ !! iald y @ !! iald g @ exp @ skr_sets
					,(run-let (at 0) BV64 (const-op 'anr 8) (run-let (at 1) BV64 (const-op 'anr 0)
						(run-let (at 2) BIT (test-op 'skv_opEq 'anr (look e2 6) (look e2 9) zero zero `(orld (iand ,refl ,refl)))
							(branch 'skr_branch1 (at 3) e3 (run-let t BV64 (const-op 'anr 2)
								(run-new 'o 'j (cadddr t) e4 2 8 (list ov ov (word-of nu) (word-of ne*)) (set-of-body (cadr (block-of 8))) (cd 8) (cd 1) (cd 'exit)
									`(!! sklCons d f anr ,(in nu) ,(in ne*) (La1i ,V) (La1i ,V) ,(in (inv 'anl 'anl 'anl)) ,(in (inv 'anl 'anr)) ,(in (cd 5))
										(Lsyl skl_listAt (iand ,(b2 (pth 'anl 'anr 'anl 'anl)) (iand (La1i (iani ,V (iani ,V (! sknConsSet l v))))
											(iand ,(snd 'anr) (Lsyl skn_cons (iand (iand ,(b2 (pth 'anl 'anr 'anl 'anr 'anl)) (iand ,(b2 (pth 'anl 'anr 'anr))
												(mpbid (Lsyl sklNatNumC (Lsyl sklTri (iand (iand ,(i2 'anr 'anl 'anl 'anl) (Lsyl indNatCv ,(b2 (pth 'anr 'anl))))
														(Lsyl sklSameNum (iand (iand (Lsyl indNatCv ,(b2 (pth 'anr 'anl))) (iand ,(i2 'anr 'anl 'anl 'anl) ,(i2 'anr 'anl 'anl 'anr)))
															(iand ,(i2 'anr 'anl 'anr) (mEqTrd (opsSym ,(b2 (pth 'anr 'anr))) ,(i2 'anr 'anr 'anl)))))))) ,(i2 'anl 'anl 'anr))))
												,(b2 (pth 'anl 'anr 'anl 'anr 'anr)))))))))))))))))))
		(theorem F sklDone ((I T P R M U E B S X class) (z a s l set)) (string-append done-text " -> skl_bits I T P R M U E B z l mz X") (named 'sklDoneAll))

		# All 8 bits: with C bits left the number is over 2^(8 - C) octets
		(theorem F sklBitsC ((I T P R M U E B Z L C X Y class)) #"X = Y -> (skl_bits I T P R M U E B Z L C X <-> skl_bits I T P R M U E B Z L C Y)" (proof (by congr)))
		(theorem F sklAddSelf ((V class)) #"pNat V -> pAdd V V = Tb0 V" (proof (by lia)))
		(theorem F sklTwice ((V A class)) #"pNat V /\ pNat A -> pAdd (pMul V A) (pMul V A) = pMul (Tb0 V) A"
			'(mEqTrd (la_mono anl anl anr) (Lsyl Tmuleq1 (Lsyl sklAddSelf anl))))
		(theorem F sklFirst ((A class)) #"pNat A -> pMul u1 A = pAdd (pMul u100 mz) A" (proof (by lia)))
		(define octet-a (pth 'anl 'anl 'anr 'anr))
		(define octet-nat `(Lsyl indNatCv ,(fst octet-a)))
		(define octet-rest (λ path (apply pth (append '(anl anr) path))))
		(define (bits-of c)
			(if (= c 0) `(Lsyl sklDone (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anl)) (iand ,(octet-rest 'anl) ,(octet-rest 'anr 'anl))) (iand ,(fst octet-a) ,refl)))
				`(Lsyl sklStep (iand (iand (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anl) (La1i ,V)))
						(La1i (iani (iani (iani ,(bkM-nat c) ,(bkM-nat (- c 1))) (iani ,(bkM-add (- c 1) 1) ,(bkM-lt c (expt 2 64)))) ,(ne c 0))))
					(mpbird (Lsyl sklBitsC (Lsyl sklTwice (iand (La1i ,(bkM-nat (expt 2 (- 8 c)))) ,octet-nat))) ,(bits-of (- c 1)))))))
		(theorem F pub skl_octet ((I T P R M U E B S class) (a s l z o h set))
			#"(skl_code P B T /\ ((pNat U /\ pNat E) /\ (finiteNat a /\ paLT a u100))) /\ ((skl_list I T P R M U E B S /\ (S = seq_cons a s /\ xSet S)) /\ (sxm_nats s l /\ skt_is h z l)) /\ skt_is h o sxm_Z -> skr_run I T P R h M (skl_env6 o z U E a u8 mz) skb_6 B"
			`(Lsyl sklBitsAt (iand (iand
				(iand (iand (iand anr (La1i skn_zero)) ,(octet-rest 'anr 'anr)) (iand (iand (iand (La1i pZeroNat) ,octet-nat) ,(snd octet-a)) (iand (Lsyl sklFirst ,octet-nat) (orrd (iand ,refl ,refl)))))
				,(bits-of 8)) (La1i (iani (iani (iani ,V ,V) (iani ,(pS MZ MZ) ,MZ)) (iani ,V ,MZ))))))
))
