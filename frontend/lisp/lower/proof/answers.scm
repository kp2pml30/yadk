# The jumps by which a primitive ends: to `no-memory`, `small` and `answer`
(define-library (frontend lisp lower proof answers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let enter const-op test-op set-of-body set-of-types types-are from1 word-of)
		(only (frontend lisp lower proof makes) body-of has)
		(prefix (only (frontend lisp lower proof makes) F) frontend/lisp/lower/proof/makes:)
		(prefix (only (frontend lisp lower proof ints) F) frontend/lisp/lower/proof/ints:))
	(export F run-to BIT pow statement runtime state condition names to-small)
	(begin
		(define F (unit "frontend/lisp/lower/proof/answers"))
		(import-unit F frontend/lisp/lower/proof/makes:F)
		(import-unit F frontend/lisp/lower/proof/ints:F)
		(define V 'xSetS)
		(define BIT (pS (num 0) (num 1)))
		(define BV30 (pS (num 0) (num 30)))
		(define (known n) (cons ANY `(La1i ,n)))

		# To block N, by RT of lz_hasRuntime, with the arguments at names that HS prove to be sets, and their VALS by ATS
		(define (run-to n hs ats vals rt go)
			`(skr_jump ,(num n) (skxFromSet ,(foldr (λ (h r) `(skxConsSet ,h ,r)) (num 0) hs)) ,(set-of-types (map car vals)) ,(set-of-body (body-of n))
				(Lsyl skv_okFrom ,(foldr (λ (x r) `(Lsyl skv_okCons (iand ,x ,r))) '(La1i skv_okNil) ats))
				,(from1 'skv_argsFrom (foldr (λ (x r) `(mEqTrd (Lsyl skv_argsCons ,x) (sylc sxd_consEq ,refl ,r))) '(La1i skv_argsNil) ats))
				,(from1 'skv_typesFrom (types-are vals)) ,(has n rt) ,go))

		(define goes "lz_goes U I T P Y C L H M G ")
		(define at-end "(lm_rt (lm_one V) E)")
		(define (runs s) (str "lz_hasRuntime P /\\ lz_stops U I T P Y C L " s))
		(theorem F lzToStop ((U I T P Y C L H M G S class) (bound g set)) (str (runs "S") " -> " goes "(yb_jump u1 (sxd_from1 mz)) S")
			`(!! iald g ,(run-to 1 '() '() '() 'anl (all-of '(g) '(Lsyl lz_stopsAt anr)))))
		(theorem F pub lz_toStop ((U I T P Y C L H M G S class)) (str (runs "S") " -> " goes "(yb_jump u1 (sxd_from1 mz)) S") (named 'lzToStop))

		# where X, of the type TYPE at N, makes COND hold and GIVEN is so, a jump to the block TO
		(define (statement-in given cond type x to)
			(str "(" given ") /\\ (((lz_world U Y C L H M Z /\\ lz_cont Y C H K E) /\\ (" cond ")) /\\ "
				"((skv_is G N (pr (yb_bv " type ") " x ") /\\ skv_is G A (pr yo_any K)) /\\ skv_is G B (pr yo_any Z))) -> "
				goes "(yb_jump " to " (sxd_from1 (sxd_cons N (sxd_cons A (sxd_cons B mz))))) " at-end))
		(define (statement cond type x to) (statement-in (runs at-end) cond type x to))
		# their parts at depth D
		(define (runtime d) (fst (up d)))
		(define (state d) (pth (up d) 'anr 'anl 'anl))
		(define (condition d) (pth (up d) 'anr 'anl 'anr))
		(define (names d) (let ((p (pth (up d) 'anr 'anr))) (list (pth p 'anl 'anl) (pth p 'anl 'anr) (pth p 'anr))))
		# a jump to `small` from ENV with the word at N, by COND at depth D
		(define (to-small n env d cond)
			(all-of '(g) `(Lsyl (lz_toSmall ,(num n) ,(num 2) ,(num 3) hK hZ hV hE)
				(iand ,(runtime d) (iand (iand ,(state d) ,cond) (iand (iand ,(look env n) ,(look env 2)) ,(look env 3)))))))

		# -- `small`

		(define word-text "lz_small Y V W /\\ (pNat W /\\ paLT W word_mod64)")
		(define small-text (statement word-text "u40" "W" "(Tb0 (Tb0 (Tb0 (Tb1 u1))))"))
		(theorem F lzToSmall ((U I T P Y C L H M G N A B W K Z V E class) (bound g set) (hN #"xSet N") (hA #"xSet A") (hB #"xSet B") (hW #"xSet W")
				(hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			small-text
			(let* ((vals (list (word-of (pth (condition 0) 'anr 'anl)) (known 'hK) (known 'hZ))) (env (enter vals)))
				`(!! iald g ,(run-to 24 '(hN hA hB) (names 0) vals (fst (runtime 0))
					(all-of '(g) `(Lsyl (lz_makesSmall hW hK hZ hV hE)
						(iand ,(runtime 0) (iand ,(pth 'anr 'anl) (iand (iand ,(look env 1) ,(look env 2)) ,(look env 3))))))))))
		(theorem F pub lz_toSmall ((U I T P Y C L H M G N A B W K Z V E class) (hN #"xSet N") (hA #"xSet A") (hB #"xSet B")
				(hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			small-text
			(named (with-sets `((q1 (Lsyl abpD_natSet ,(pth (condition 0) 'anr 'anl))))
				(λ (d lf rl eq)
					`(Lsyl (!! lzToSmall q2 hN hA hB ,V hK hZ hV hE)
						(iand ,(runtime d) (iand (iand ,(state d) ,(rl '(and (lz_small Y V q1) (and (pNat q1) (paLT q1 word_mod64))) (condition d)))
							(iand (iand ,(rl '(skv_is G N (pr (yb_bv u40) q1)) (car (names d))) ,(cadr (names d))) ,(caddr (names d))))))))))

		# -- `answer`

		(theorem F lzInPart ((Y C H X K V class) (bound a set)) #"lz_repIn Y C H X K V -> E. a (lz_slot H X K a /\ lz_rep Y C H a V)" 'Lid)
		(theorem F lzConstantC ((L N V X class)) #"V = X -> (pr N V e. L <-> pr N X e. L)" (proof (by congr)))
		(define truths "lz_hasRuntime P /\\ lz_truthsOf L")
		(define to-answer "(Tb1 (Tb1 (Tb1 u2)))")
		(define k23 (body-of 23))
		# the arm K for the bit, whose constant is in the slot N of `rt`, by PART of lz_truthsOf
		(define (answer rule bit k n part)
			(let* ((vals (list (cons BIT `(La1i ,(num bit))) (known 'hK) (known 'hZ))) (env (put-word 4 `(La1i ,(bkM-nat n)) (enter vals)))
					(world (λ (d) (fst (state d)))) (there `(mpbird (Lsyl lzConstantC ,(condition 1)) ,(part (snd (runtime 1))))))
				`(!! iald g (skr_sets ,(run-to 23 '(hN hA hB) (names 1) vals (fst (runtime 1))
					`(,rule ,(num 1) ,(set-of-body (caddr k23)) ,(set-of-body (cadddr k23)) ,(look (enter vals) 1)
						,(run-let k BV64 (const-op 'anr n)
							(uses '(a) `(Lsyl (!! lzInPart a) (Lsyl (lzConstantAt ,(num n) hV) (iand ,(world 1) ,there)))
								(run-let (cadddr k) ANY
									`(Lsyl (lz_opSlot ,(num 3) ,(num 4) ,(num n)) (iand (iand ,(at 2 1) (Lsyl anl (Lsyl lzWorldE ,(world 2))))
										(iand (iand ,(look env 3) ,(look env 4)) ,(fst 'anr))))
									(let ((env (cons `(5 (La1i ,(pS ANY V)) #t) env)))
										(all-of '(g) `(Lsyl (lz_toReturn ,(num 5) ,(num 2) ,(num 3) ,V hK hZ hV hE)
											(iand ,(fst (runtime 2)) (iand (iand ,(world 2) (iand ,(snd 'anr) ,(snd (state 2))))
												(iand (iand ,(look env 5) ,(look env 2)) ,(look env 3))))))))))))))))
		(theorem F lzAnswerYes ((U I T P Y C L H M G N A B K Z V E class) (bound g a set) (hN #"xSet N") (hA #"xSet A") (hB #"xSet B")
				(hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			(statement-in truths "V = lp_true" "u1" "u1" to-answer) (answer 'skr_branch1 1 (caddr k23) 8 fst))
		(theorem F lzAnswerNo ((U I T P Y C L H M G N A B K Z V E class) (bound g a set) (hN #"xSet N") (hA #"xSet A") (hB #"xSet B")
				(hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			(statement-in truths "V = lm_false" "u1" "mz" to-answer) (answer 'skr_branch0 0 (cadddr k23) 9 snd))
		(theorem F pub lz_saysBit ((V B class) (A wff)) #"lp_says V A /\ (A /\ B = u1 \/ ~ A /\ B = mz) -> B = u1 /\ V = lp_true \/ B = mz /\ V = lm_false"
			(split 'anr
				(split '(Lsyl anl anl) `(orld (iand ,(snd 'anlr) ,(fst 'anr))) `(sylc absurd ,(snd 'anr) ,(fst 'anlr)))
				(split '(Lsyl anl anl) `(sylc absurd ,(fst 'anlr) ,(snd 'anr)) `(orrd (iand ,(snd 'anlr) ,(fst 'anr))))))
		(define (by-bit rule)
			`(Lsyl (!! ,rule q1 q2 hN hA hB hK hZ hV hE) (iand ,(runtime 1) (iand (iand ,(state 1) ,(snd 'anr))
				(iand (iand (mpbid (Lsyl sklIsC ,(fst 'anr)) ,(car (names 1))) ,(cadr (names 1))) ,(caddr (names 1)))))))
		(theorem F pub lz_toAnswer ((U I T P Y C L H M G N A B X K Z V E class) (hN #"xSet N") (hA #"xSet A") (hB #"xSet B")
				(hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			(statement-in truths "X = u1 /\\ V = lp_true \\/ X = mz /\\ V = lm_false" "u1" "X" to-answer)
			(named (split (condition 0) (by-bit 'lzAnswerYes) (by-bit 'lzAnswerNo))))

		# -- Words of 30 bits

		(define (pow n)
			(if (= n 1) 'abp_pow1
				(let* ((a (quotient n 2)) (b (- n a)))
					`(Teqtr (Teqtr (ax_mp (Teqcom ,(bkM-add a b)) word_powIdx) (word_powAdd ,(bkM-nat 2) ,(bkM-nat a) ,(bkM-nat b)))
						(Teqtr (Tmuleq1 ,(pow a)) (Teqtr (Tmuleq2 ,(pow b)) ,(bkM-mul (expt 2 a) (expt 2 b))))))))
		(theorem F lzPow30 () #"pow2 (Tb0 (Tb1 (Tb1 (Tb1 u1)))) = u40000000" (pow 30))
		(theorem F lzWidth30 () #"(pNat (Tb0 (Tb1 (Tb1 (Tb1 u1)))) /\ paLT mz (Tb0 (Tb1 (Tb1 (Tb1 u1))))) /\ ~ paLT u40 (Tb0 (Tb1 (Tb1 (Tb1 u1))))" (proof (by lia)))
		(theorem F lzNarrow30 () #"~ paLT u40 (Tb0 (Tb1 (Tb1 (Tb1 u1))))" '(ax_mp lzWidth30 anr))
		(theorem F lzBits30 ((X class)) #"pNat X /\ paLT X u40000000 -> yb_bits (Tb0 (Tb1 (Tb1 (Tb1 u1)))) X"
			'(iand (La1i lzWidth30) (iand anl (mpbird (La1i (ordLtCongR lzPow30)) anr))))
		(theorem F lzWide1 ((X class)) #"pNat X /\ paLT X u40000000 -> paLT X word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lzWide2 ((X class)) #"pNat X /\ paLT X u40000000 -> paLT (pMul u2 X) word_mod64" (proof (by lia :cert ((0 2)))))
		(theorem F lzTimes2 ((X class)) #"pNat X -> pMul X u2 = pMul u2 X" (proof (by lia)))
		(theorem F lzShl1 ((X class)) #"pNat X -> pMul X (pow2 u1) = pMul u2 X" '(mEqTrd (La1i (Tmuleq2 abp_pow1)) lzTimes2))
))
