# The last steps of a call into the block of a closure, and the block `rest-done`
(define-library (frontend lisp lower proof into)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let enter const-op word-op set-of-body set-of-args set-of-types args-ok args-are types-are from1)
		(only (frontend sx source tac) meet at-of tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) pow)
		(prefix (only (frontend lisp lower proof called) F) frontend/lisp/lower/proof/called:))
	(export F tail callee-text)
	(begin
		(define F (unit "frontend/lisp/lower/proof/into"))
		(import-unit F frontend/lisp/lower/proof/called:F)
		(define V 'xSetS)
		(define REF (pS (num 1) V))
		(define nil (tset '(0 . 0)))

		# -- What a store and a frame have

		(theorem F lzWholeOf ((R B S D class)) #"lzFull S R /\ bytes_seq D B -> lz_whole R B S D" 'Lid)
		(theorem F lzWholeSame ((r b s d r1 b1 s1 d1 set)) #"(r = r1 /\ b = b1) /\ (s = s1 /\ d = d1) -> (lz_whole r b s d <-> lz_whole r1 b1 s1 d1)" (proof (by congr)))
		(define object '(7 r b s . d))
		(theorem F lzObjectFull ((G class) (o r b s d set) (bound v q c t e set)) #"lz_storeOk G /\ skv_obj G o r b s d -> lz_whole r b s d /\ pNat o"
			`(!! opsUse v (La1i ,(tset object))
				,(uses '(q c t e) `(Lsyl (!! lzKeptE q c t e) (Lsyl lzKeptAt (iand ,(fst 'anl) (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl skv_val ,(snd (snd 'anl)))))))
					(let ((same (at-of (meet object '(7 q c t . e) (to `(opsSym ,(at 2 1)) `(opsSym ,(snd (fst 'anr))))))))
						`(iand (mpbird (Lsyl lzWholeSame (iand (iand ,(same 'r) ,(same 'b)) (iand ,(same 's) ,(same 'd)))) (Lsyl lzWholeOf ,(snd 'anr))) ,(pth 'anr 'anl 'anl))))))
		(theorem F lzObjectWhole ((G R B S D class) (o set)) #"lz_storeOk G /\ skv_obj G o R B S D -> lz_whole R B S D /\ pNat o"
			(let ((s (λ path (apply pth `((Lsyl anl anr) ,@path)))))
				(named (with-sets `((q1 ,(s 'anr 'anl 'anl)) (q2 ,(s 'anr 'anl 'anr)) (q3 ,(s 'anr 'anr 'anl)) (q4 ,(s 'anr 'anr 'anr)))
					(λ (d lf rl eq) (lf '(and (lz_whole q1 q2 q3 q4) (pNat o))
						`(Lsyl (!! lzObjectFull q5 q6 q7 q8 q9) (iand ,(fst (up d)) ,(rl '(skv_obj G o q1 q2 q3 q4) (snd (up d)))))))))))
		(theorem F lzWholeOther ((R B S D E class)) #"lz_whole R B S D /\ bytes_seq E B -> lz_whole R B S E"
			(named `(Lsyl (!! lzWholeI q1 q2) (iand ,(fst '(Lsyl (!! lzWholeE q1 q2) anl)) anr))))
		(theorem F lzWholeSeq ((R B S D class)) #"lz_whole R B S D -> bytes_seq D B" (named '(Lsyl anr (!! lzWholeE q1 q2))))

		(define set-in `(Lsyl (bi2i (smSetAt smMsSet ,V))))
		(define pair (tset '(2 v . t)))
		(theorem F lzArgsPastOf ((Y C K S X class) (c set) (bound i v t z i1 v1 t1 set)) #"lz_argsIn Y C K S c -> lz_argsIn Y C K (yb_set S mz X) c"
			`(!! iald i (!! iald v (!! iald t (exp
				,(map-ex '(z) `(Lmpd anr (Lsyl (!! lzArgAt z i1 v1 t1 ,V) anl))
					`(iand (,@set-in (orrd (iand (Lsyl pPeano1 (Lsyl (ltkNatAt ,V ,V ,pair) ,(snd 'anl))) ,(fst 'anr)))) ,(snd 'anr))))))))
		(theorem F lzArgsPast ((Y C K S X class) (c set)) #"lz_argsIn Y C K S c -> lz_argsIn Y C K (yb_set S mz X) c" (named 'lzArgsPastOf))
		(theorem F lzSucNot ((I M class)) #"(pNat I /\ pNat M) /\ paLT I M -> ~ ms I = ms M" (proof (by lia :cert (lt ((0 1))))))
		(theorem F lzSucC ((I M class)) #"I = M -> ms I = ms M" (proof (by congr)))
		(theorem F lzRepSame ((Y C K class) (z l v r set)) #"z = l /\ v = r -> (lz_rep Y C K z v <-> lz_rep Y C K l r)" (proof (by congr)))
		(define rest-text (str "((pNat m /\\ lz_argsIn Y C B S a) /\\ (lz_grows B K /\\ lz_rep Y C K l r)) /\\ ll_restFrame a m r c -> lz_argsIn Y C K (yb_set S (ms m) l) c"))
		(theorem F lzRestArgsOf ((Y C B K S class) (a m r c l set) (bound i v t z s i1 v1 t1 set)) rest-text
			`(!! iald i (!! iald v (!! iald t (exp
				,(split-ex `(Lsyl (!! ltkItemE s) (Lmpd anr (Lsyl ll_restAt ,(snd 'anl))))
					(put-as 'z V `(iand
						(,@set-in (orld (iand (Lsyl lzSucC ,(fst (at 2 1))) anr)))
						(mpbird (Lsyl lzRepSame (iand anr ,(snd (at 2 1)))) ,(pth (up 3) 'anl 'anr 'anr))))
					'(s) (map-ex '(z) `(Lmpd ,(snd 'anr) (Lsyl (!! lzArgAt z i1 v1 t1 ,V) ,(pth (up 2) 'anl 'anl 'anr)))
						`(iand
							(,@set-in (orrd (iand (Lsyl lzSucNot (iand (iand (Lsyl (ltkNatAt ,V ,V ,pair) ,(at 3 1)) ,(pth (up 3) 'anl 'anl 'anl)) ,(fst (at 3 2)))) ,(fst 'anr))))
							(Lmpd ,(snd 'anr) (Lsyl lz_repKeep ,(pth (up 3) 'anl 'anr 'anl)))))))))))
		(theorem F lzRestArgs ((Y C B K S class) (a m r c l set)) rest-text (named 'lzRestArgsOf))

		# -- A closure at `F`, which a call with the arguments `A` enters

		(define after (λ (x k c)
			(str "(ll_takes A N " c " /\\ (lz_world U Y C L " x " M Z /\\ (lz_env Y C " x " " k " (lm_pair (ll_args " c ") h) /\\ lz_cont Y C " x " W E)) -> "
				"lz_goes U I T P Y C L " x " M (lz_anys3 W Z " k ") j K)")))
		(define callee-text
			(str "E. z E. y E. q E. j E. h (((lz_slot B F u1 z /\\ lz_env Y C B z h) /\\ ((lz_slot B F mz y /\\ y = yo_ofCode lz_sig q) /\\ skv_is P q (pr lz_sig j))) /\\ "
				"A. x A. k A. c " (after "x" "k" "c") ")"))
		(def F lz_callee ((U I T P Y C L B M F W Z E K A N class) (dummy z y q j h x k c set)) wff callee-text)
		(def F local lzLands ((U I T P Y C L M W Z E K A N class) (j h set) (dummy x k c set)) wff (str "A. x A. k A. c " (after "x" "k" "c")))
		(define lands "lzLands U I T P Y C L M W Z E K A N j h")
		(theorem F lzCalleeE ((U I T P Y C L B M F W Z E K A N class) (bound z y q j h set))
			(str "lz_callee U I T P Y C L B M F W Z E K A N -> E. z E. y E. q E. j E. h (((lz_slot B F u1 z /\\ lz_env Y C B z h) /\\ "
				"((lz_slot B F mz y /\\ y = yo_ofCode lz_sig q) /\\ skv_is P q (pr lz_sig j))) /\\ " lands ")") 'Lid)
		(theorem F lzCalleeC ((U I T P Y C L M W Z E K A N X class) (j h x k c y d set)) (str "x = y /\\ (k = X /\\ c = d) -> (" (after "x" "k" "c") " <-> " (after "y" "X" "d") ")")
			(proof (by congr)))
		(theorem F lzCalleeAt ((U I T P Y C L M W Z E K A N X class) (j h y d set) (bound x k c set) (hX #"xSet X"))
			(str lands " -> " (after "y" "X" "d"))
			(wits `((x ,V) (k hX) (c ,V)) `(mpbid ,(at-all 3 'lzCalleeC 1 2 3) ,(all-of '(x k c) (up 3)))))

		# -- The steps

		(define SIG (set-of-types (list ANY ANY ANY)))
		(define CODE (pS (num 1) SIG))
		(define (after-let k) (cadddr k))
		(define (after-do k) (caddr k))
		(define (known n set env) (cons (list n `(La1i ,set) #t) env))
		# K puts the environment of the closure, at F, into slot 0 of the frame at O and jumps to its code. The names ZERO and ONE have
		# these numbers. GIVEN proves, for a store K that the frame is not in and that has all of B,
		# `(((world B /\ cont B) /\ (store K /\ grows B K)) /\ (making K /\ (whole /\ word N))) /\
		#   (((drop c N lm_nil /\ (pNat R /\ paLT N R)) /\ argsIn K) /\ (lz_callee /\ ll_takes))`; HN, HW and HZ that these are sets
		(define (tail k env f o zero one hN hW hZ given)
			(let*
				((k2 (after-let k)) (k3 (after-do k2)) (k4 (after-let k3)) (k5 (after-let k4)) (args (caddr k5))
					(e1 (known (cadr k) (pS ANY V) env)) (e2 (known (cadr k3) (pS ANY V) e1)) (e3 (known (cadr k4) (pS CODE V) e2))
					(of (λ (d . path) (apply pth (cons (at d 1) path)))) (clo (λ (d . path) (apply pth (cons (at d 2) path))))
					(making (λ (d) (of d 'anl 'anr 'anl))) (grows (λ (d) (of d 'anl 'anl 'anr 'anr))) (keep (λ (slot grown) `(Lmpd ,slot (Lsyl lzSlotKeep ,grown)))))
				(note given
					(uses '(z1 y1 q1 j1 h1) `(Lsyl (!! lzCalleeE z1 y1 q1 j1 h1) ,(pth 'anr 'anr 'anr 'anl))
						(note `(iand (Lsyl lz_newStore (iand (iand ,(of 2 'anl 'anl 'anr 'anl) ,(fst (making 2))) (iand ,(snd (making 2)) ,(of 2 'anl 'anr 'anr 'anl))))
								(Lsyl lz_growsThen (iand ,(grows 2) (Lsyl lzGrowsNew ,(fst (fst (making 2)))))))
							`(skr_sets ,(run-let k ANY
								`(Lsyl (lz_opSlot ,(num f) ,(num one) ,(num 1)) (iand (iand anr ,(fst (at 4 3)))
									(iand (iand ,(look env f) ,(look env one)) ,(keep (clo 4 'anl 'anl 'anl) (snd (at 4 3))))))
								`(!! lz_putSlot h4 ,(num o) ,(num zero) ,(num (cadr k)) ,(num 0) ,V ,(set-of-body k3)
									(iand (iand ,(look e1 o) ,(making 4))
										(iand (iand ,(look e1 zero) (Lsyl lzFirstIn (iand (Lsyl (ltkNatAt ,V ,hN ,nil) ,(of 4 'anr 'anl 'anl 'anl)) ,(of 4 'anr 'anl 'anl 'anr)))) ,(look e1 (cadr k))))
									(skr_sets ,(note
										`(Lsyl (lz_called ,hN) (iand ,(of 6 'anl 'anl)
											(iand (iand ,(at 6 5) (iand (Lsyl (lz_wholeSet ,(num 0) ,V) ,(of 6 'anl 'anr 'anr 'anl)) ,(of 6 'anl 'anr 'anr 'anr)))
												(iand ,(of 6 'anr 'anl 'anl) (iand (Lsyl lzArgsPast ,(of 6 'anr 'anl 'anr))
													(iand (Lsyl (bi2i (smSetAt ,(num 0) ,V)) (orld (iand ,refl ,refl))) ,(clo 6 'anl 'anl 'anr)))))))
										(run-let k3 ANY
											`(Lsyl (lz_opSlot ,(num f) ,(num zero) ,(num 0)) (iand (iand ,(at 7 6) (Lsyl anl (Lsyl lzWorldE ,(fst 'anr))))
												(iand (iand ,(look e1 f) ,(look e1 zero))
													,(keep (clo 7 'anl 'anr 'anl 'anl) `(Lsyl lz_growsThen (iand ,(grows 7) (Lsyl lzGrowsNew ,(fst (fst (at 7 5))))))))))
											(run-let k4 CODE
												`(Lsyl (skv_opCast ,(num (cadr k3)) ,SIG) (iand ,(at 7 6) (iand (La1i ,V) (mpbid (Lsyl lzAtObject ,(clo 7 'anl 'anr 'anl 'anr)) ,(look e2 (cadr k3))))))
												`(skr_jumpInd ,V ,(num (cadr k5)) ,(set-of-args args) ,SIG ,V (Lsyl skv_okFrom ,(args-ok e3 args)) ,(from1 'skv_argsFrom (args-are e3 args))
													,(from1 'skv_typesFrom (types-are (list (cons ANY `(La1i ,hW)) (cons ANY `(La1i ,hZ)) (cons ANY `(La1i ,REF)))))
													,(look e3 (cadr k5)) ,(clo 7 'anl 'anr 'anr)
													,(all-of '(g) `(Lmpd (iand ,(of 7 'anr 'anr 'anr) anr) (Lsyl (!! lzCalleeAt x2 k2 c2 ,REF) ,(clo 7 'anr)))))))))))))))))

		# -- `rest-done`

		(theorem F lzDoneNums ((M N class))
			(flat #"(pNat M /\ pNat N) /\ (~ paLT N M /\ paLT N u8000000) -> ((pNat (ms M) /\ paLT (ms M) word_mod64) /\ (pAdd M u1 = ms M /\ paLT (ms M) (Tb1 u4000000))) /\
				(pNat (ms (ms N)) /\ paLT (ms M) (ms (ms N)))") (proof (by lia :cert (((#false ((0 1) (1 1))) (#false ((0 1) (1 1)))) (#false ((0 1)))))))
		(define (word w) (str "pNat N /\\ paLT N (Tb1 u4000000) -> ((pNat (pAdd mz (pMul u10 N)) /\\ paLT (pAdd mz (pMul u10 N)) word_mod64) /\\ pMul N u10 = pAdd mz (pMul u10 N)) /\\ "
			"((pNat " w " /\\ paLT " w " word_mod64) /\\ pAdd (Tb1 (Tb0 (Tb0 (Tb1 u8000000)))) (pAdd mz (pMul u10 N)) = " w ")"))
		(theorem F lzDoneWordOf ((N class)) (word "(pAdd u80000000 (pAdd (pMul u10 N) (Tb1 u4)))") (proof (by lia :cert (((#false ((0 16))) #false) ((#false ((0 16))) #false)))))
		(theorem F lzDoneWord ((N class)) (word "(lz_isArgs N)") 'lzDoneWordOf)
		(theorem F lzShift4 ((N class)) #"pMul N (pow2 u4) = pMul N u10" `(ax_mp ,(pow 4) Tmuleq2))
		(define vals65 (map (λ (s) (cons (car s) `(La1i ,(cdr s)))) `((,ANY . ,V) (,BV64 . ,V) (,ANY . hF) (,ANY . ,REF) (,ANY . hW) (,ANY . hZ))))
		(define kind (+ (expt 2 31) 9))
		(define SUM (pS BV64 'ldrAddSet))
		(define done-text (flat #"((lz_world U Y C L B J Z /\ lz_cont Y C B W E) /\ lz_argsIn Y C B S a) /\
			(((pNat m /\ pNat n) /\ (~ paLT n m /\ paLT n u8000000)) /\ lz_callee U I T P Y C L B J F W Z E K a (ll_count u1 m)) ->
				lz_restDone U I T P Y C L B a n S D m F W Z J K o"))
		(theorem F lzRestDone ((U I T P Y C L B S D F W Z J E K class) (a n m o set) (bound g1 l t c1 g z1 y1 q1 j1 h1 x2 k2 c2 h4 h2 h3 d3 e3 d4 set)
				(hF #"xSet F") (hW #"xSet W") (hZ #"xSet Z"))
			done-text
			(let*
				((k7 (body-of 65)) (k8 (after-let k7)) (k9 (after-let k8)) (kw (after-let k9)) (k10 (after-do kw)) (k11 (after-let k10)) (k12 (after-let k11)) (ko (after-let k12))
					(nat1 `(La1i ,(bkM-nat 1))) (kind-nat `(La1i ,(bkM-nat kind)))
					(e8 (put-word 8 nat1 (put-word 7 `(La1i ,(bkM-nat 0)) (enter vals65)))) (e9 (known 9 (pS BV64 'smMsSet) e8))
					(e10 (known 10 (pS BV64 (num kind)) e9)) (e11 (known 11 SUM e10)) (e12 (known 12 SUM e11))
					(base (λ (d . path) (apply pth (append (list (up d) 'anl) path)))) (spread (λ (d . path) (apply pth (append (list (up d) 'anr 'anl) path))))
					(nums (λ (d . path) (apply pth (cons (at d 2) path)))) (word (λ (d . path) (apply pth (cons (at d 3) path)))) (made (λ (d . path) (apply pth (cons (at d 4) path))))
					(rem (λ (eq pair) `(mpbird (Lsyl skxRemC ,eq) (Lsyl skxRemSelf ,pair)))))
				`(!! iald g1 (!! iald l (!! iald t (exp
					,(uses '(c1) `(Lsyl (!! ll_takesRest c1) ,(snd 'anr))
						(note `(Lsyl lzDoneNums ,(base 1 'anr 'anl))
							(note `(Lsyl lzDoneWord (iand ,(pth 'anr 'anl 'anl 'anl) ,(pth 'anr 'anl 'anr 'anr)))
								(note
									(let ((whole `(Lsyl lzObjectWhole (iand ,(spread 3 'anl 'anl 'anr) ,(spread 3 'anr 'anl)))))
										`(iand (iand (Lsyl lz_lessStore ,(spread 3 'anl 'anl)) ,(spread 3 'anl 'anr))
											(iand (iand (iand (La1i lz_lessNew) ,(snd whole)) ,(spread 3 'anr 'anl)) ,(fst whole))))
									`(!! iald g (skr_sets ,(run-let k7 BV64 (const-op 'anr 0) (run-let k8 BV64 (const-op 'anr 1)
										(run-let k9 BV64
											(word-op 'skv_opAdd 'anr (look e8 2) (look e8 8) (base 5 'anr 'anl 'anl 'anl) nat1 (nums 5 'anl 'anl 'anl) (nums 5 'anl 'anl 'anr)
												(rem (nums 5 'anl 'anr 'anl) (nums 5 'anl 'anl)))
											`(!! lz_putSlot h2 ,(num 4) ,(num 9) ,(num 1) smMsSet ,V ,(set-of-body k10)
												(iand (iand ,(look e9 4) ,(made 5 'anr 'anl)) (iand (iand ,(look e9 9) ,(nums 5 'anr 'anr)) ,(look e9 1)))
												(skr_sets ,(run-let k10 BV64 (const-op 'anr kind)
													(run-let k11 BV64
														`(Lsyl (skv_opShl ,(num 4) ,(num 64)) (iand anr (iand (iand ,(look e10 9) ,(nums 7 'anl 'anl 'anl))
															(iand (Lsyl skxBits ,(word 7 'anl 'anl)) ,(rem `(mEqTrd (La1i lzShift4) ,(word 7 'anl 'anr)) (word 7 'anl 'anl))))))
														(run-let k12 BV64
															(word-op 'skv_opAdd 'anr (look e11 10) (look e11 11) kind-nat (word 7 'anl 'anl 'anl) (word 7 'anr 'anl 'anl) (word 7 'anr 'anl 'anr)
																(rem (word 7 'anr 'anr) (word 7 'anr 'anl)))
															`(!! lz_putWord h3 d3 e3 d4 ,(num 4) ,(num 7) ,(num 12) ,(set-of-body (after-do ko))
																(iand (iand ,(look e12 4) ,(at 7 6))
																	(iand (iand ,(look e12 7) ,(look e12 12)) (iand (Lsyl lzWholeSeq ,(made 7 'anr 'anr)) ,(word 7 'anr 'anl))))
																,(tail (after-do ko) e12 3 4 7 8 'smMsSet 'hW 'hZ
																	`(iand
																		(iand (iand ,(base 8 'anl 'anl) ,(made 8 'anl))
																			(iand ,(pth 'anr 'anl 'anl)
																				(iand (Lsyl lzWholeOther (iand (Lsyl (lz_wholeSet smMsSet ,V) ,(made 8 'anr 'anr)) ,(snd 'anr))) ,(pth 'anr 'anl 'anr))))
																		(iand
																			(iand (iand (Lsyl ll_restLength ,(snd (at 8 1))) ,(nums 8 'anr))
																				(Lsyl lzRestArgs (iand
																					(iand (iand ,(base 8 'anr 'anl 'anl 'anl) ,(base 8 'anl 'anr)) (iand ,(made 8 'anl 'anr) ,(spread 8 'anr 'anr)))
																					,(snd (at 8 1)))))
																			(iand ,(base 8 'anr 'anr) ,(fst (at 8 1)))))))))))))))))))))))))))
		(theorem F pub lz_restDoneRuns ((U I T P Y C L B S D F W Z J E K class) (a n m o set) (hF #"xSet F") (hW #"xSet W") (hZ #"xSet Z")) done-text
			(named '(lzRestDone hF hW hZ)))
))
