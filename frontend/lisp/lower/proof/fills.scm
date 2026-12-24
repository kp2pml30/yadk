# The steps that fill a new object
(define-library (frontend lisp lower proof fills)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY const-op)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof cut) F) frontend/lisp/lower/proof/cut:)
		(prefix (only (frontend lisp lower proof filled) F) frontend/lisp/lower/proof/filled:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/fills"))
		(import-unit F frontend/lisp/lower/proof/cut:F)
		(import-unit F frontend/lisp/lower/proof/filled:F)
		(define V 'xSetS)
		(define next '(ax_mp ldrAddSet skvSucSet))
		(define after `(ax_mp ,next skvSucSet))
		(define (set-of env n v) `(ax_mp (iani ,env (iani ,n ,v)) skvSetSet))
		(define nat0 (bkM-nat 0))
		(define (number n) (pS (num 0) (num 0) (num 64) n))

		# -- What the environment keeps
		(def F lz_carries ((G E N class) (dummy v set)) wff
			#"lz_keeps G E N /\ (A. v (skv_is G u1 v -> skv_is E u1 v) /\ A. v (skv_is G u2 v -> skv_is E u2 v))")
		(theorem F lzCarriesI ((G E N class) (bound v set))
			#"lz_keeps G E N /\ (A. v (skv_is G u1 v -> skv_is E u1 v) /\ A. v (skv_is G u2 v -> skv_is E u2 v)) -> lz_carries G E N" 'Lid)
		(theorem F lzCarriesE ((G E N class) (bound v set))
			#"lz_carries G E N -> lz_keeps G E N /\ (A. v (skv_is G u1 v -> skv_is E u1 v) /\ A. v (skv_is G u2 v -> skv_is E u2 v))" 'Lid)
		(theorem F lzOneUnder ((N class)) #"pNat N -> paLT u1 (lz_free N)" (proof (by lia)))
		(theorem F lzTwoUnder ((N class)) #"pNat N -> paLT u2 (lz_free N)" (proof (by lia)))
		(define (apart under) `(Lsyl inot (exp (sylc absurd ,(snd 'anl) (mpbid (Lsyl lzLessLeft anr) (Lsyl ,under ,(fst 'anl)))))))
		(theorem F lzOneNot ((N K class)) #"pNat N /\ ~ paLT K (lz_free N) -> ~ u1 = K" (apart 'lzOneUnder))
		(theorem F lzTwoNot ((N K class)) #"pNat N /\ ~ paLT K (lz_free N) -> ~ u2 = K" (apart 'lzTwoUnder))
		(theorem F pub lz_carriesSet ((G N K W class)) #"pNat N /\ ~ paLT K (lz_free N) -> lz_carries G (yb_set G K W) N"
			(let ((stays (λ (apart) `(!! iald v (exp (Lsyl skv_there (iand (Lsyl ,apart anl) anr)))))))
				`(Lsyl (!! lzCarriesI v) (iand (Lsyl lz_keepsSet (iand Lid (La1i lz_keepsAll))) (iand ,(stays 'lzOneNot) ,(stays 'lzTwoNot))))))
		(theorem F pub lz_carriesTrans ((G E F N class)) #"lz_carries G E N /\ lz_carries E F N -> lz_carries G F N"
			(let* ((of (λ (p) `(Lsyl (!! lzCarriesE v) ,p)))
					(both (λ (side) `(!! iald v (syld (Lsyl (!! eal v) ,(pth (of 'anl) 'anr side)) (Lsyl (!! eal v) ,(pth (of 'anr) 'anr side)))))))
				`(Lsyl (!! lzCarriesI v) (iand
					(Lsyl lzKeepsTrans (iand ,(fst (of 'anl)) ,(fst (of 'anr))))
					(iand ,(both 'anl) ,(both 'anr))))))
		(theorem F lzCarriesKeeps ((G E N class)) #"lz_carries G E N -> lz_keeps G E N" (named (fst '(!! lzCarriesE v))))
		(theorem F lzCarriesMore((G E N K W class)) #"(pNat N /\ ~ paLT K (lz_free N)) /\ lz_carries G E N -> lz_carries G (yb_set E K W) N"
			'(Lsyl lz_carriesTrans (iand anr (Lsyl lz_carriesSet anl))))
		(theorem F lzIsW ((E K W class) (w set)) #"w = W -> (skv_is E K w <-> skv_is E K W)" (proof (by congr)))
		(theorem F lzCarriesOne ((G E N W class) (hW #"xSet W")) #"lz_carries G E N /\ skv_is G u1 W -> skv_is E u1 W"
			`(!! opsUse w (La1i hW) (mpbid (Lsyl lzIsW anr) (Lmpd (mpbird (Lsyl lzIsW anr) ,(snd 'anl)) (Lsyl (!! eal w) ,(pth '(Lsyl (!! lzCarriesE w) (Lsyl anl anl)) 'anr 'anl))))))
		(theorem F lzCarriesTwo ((G E N W class) (hW #"xSet W")) #"lz_carries G E N /\ skv_is G u2 W -> skv_is E u2 W"
			`(!! opsUse w (La1i hW) (mpbid (Lsyl lzIsW anr) (Lmpd (mpbird (Lsyl lzIsW anr) ,(snd 'anl)) (Lsyl (!! eal w) ,(pth '(Lsyl (!! lzCarriesE w) (Lsyl anl anl)) 'anr 'anr))))))

		# -- The new object so far
		(def F lz_making ((K H R S D class) (o set)) wff #"(lz_newIn K H o /\ pNat o) /\ skv_obj H o R u8 S D")
		(theorem F lzMakingSet ((K H R S D U E class) (o set)) (str "lz_making K H R S D o /\\ (xSet U /\\ xSet E) -> lz_making K (yb_set H o (yo_object yo_refKind R u8 U E)) R U E o")
			(let ((o-set `(Lsyl abpD_natSet ,(pth 'anl 'anl 'anr))))
				`(iand (iand (Lsyl lz_newSet ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr))
					(iand (iand ,o-set (iand ,(pth 'anl 'anr 'anl 'anr 'anl) anr)) (Lsyl skv_here (iand ,o-set (Lsyl lzObjectSet ,(pth 'anr 'anr))))))))

		(theorem F lzRunSame ((I T P X H M G J B H2 G2 class)) #"H = H2 /\ G = G2 -> (skr_run I T P X H M G J B <-> skr_run I T P X H2 M G2 J B)" (proof (by congr)))
		(theorem F lzMakingC ((K H G R S D class) (o set)) #"H = G -> (lz_making K H R S D o <-> lz_making K G R S D o)" (proof (by congr)))
		(theorem F lzCarriesC ((G E F N class)) #"E = F -> (lz_carries G E N <-> lz_carries G F N)" (proof (by congr)))
		(theorem F lzIsC1 ((E F K W class)) #"E = F -> (skv_is E K W <-> skv_is F K W)" (proof (by congr)))
		(define object (pS ANY (pS (num 1) V)))
		(define obj #"(skv_is G u1 (pr yo_any (yo_ofObj o)) /\ lz_making K H R S D o) /\ ")
		(define goes " -> skr_run I T P X h M f J B")
		(define set-of-slots '(anr anl anr anr anl))
		# the store with the new octets and slots as the name h, and the environment as f. H-SET is that the store until now is a set; NEW
		# says of the store h, 1 fact after CTX, by a proof about the class what GO needs
		(define (as-h h-set go) `(!! opsUse h (Lsyl skvSetSet (iand ,h-set (La1i (iani ,V (ax_mp ,V lzObjectSet))))) ,go))
		(define (as-f f-set go) `(!! opsUse f (La1i ,f-set) ,go))
		(define (made p) `(mpbird (Lsyl lzMakingC ,(at 2 1)) (Lsyl lzMakingSet ,p)))
		(define (carried p) `(mpbird (Lsyl lzCarriesC anr) ,p))
		(define (run p) `(mpbird (Lsyl lzRunSame (iand (opsSym ,(at 2 1)) (opsSym anr))) ,p))
		(define word0 (pS BV64 (num 0)))
		(define (free-ok nat) `(iand ,nat (Lsyl lzFreeOk ,nat)))
		(define (next-ok nat) `(iand ,nat (Lsyl lzNextOk ,nat)))
		(define (two nat) `(Lsyl lzCarriesMore (iand ,(next-ok nat) (Lsyl lz_carriesSet ,(free-ok nat)))))

		(theorem F pub lz_tagRun ((Q wff) (I T P X K H M G N R S W J B class) (o set) (bound h d f set)
				(hG #"xSet G") (hN #"xSet N") (hW #"xSet W") (hJ #"xSet J")
				(is #"Q -> (skv_is G u1 (pr yo_any (yo_ofObj o)) /\ lz_making K H R S (seq_rep mz u8) o) /\ (pNat N /\ (pNat W /\ paLT W word_mod64))")
				(go #"Q /\ ((lz_making K h R S d o /\ mem_raw_loadRel d mz u8 W) /\ (bytes_seq d u8 /\ lz_carries G f N)) -> skr_run I T P X h M f J B"))
			(flat #"Q -> skr_run I T P X H M G (yb_let (lz_free N) (yb_const u40 mz) (yb_let (ms (lz_free N)) (yb_const u40 W)
				(yb_do (yo_writeOctets u8 u1 (lz_free N) (ms (lz_free N))) J))) B")
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (nat (λ (d) (base d 'anr 'anl))) (word (pS BV64 'hW))
					(store (pS (num 10) (num 9) (num 8) (num 1) 'ldrAddSet next)) (do (pS (num 6) store 'hJ))
					(env (set-of (set-of 'hG 'ldrAddSet word0) next word))
					(worded (λ (p) `(Lsyl lz_worded (iand (La1i (iani lzZeros (iani ,nat0 lzEight0))) ,p)))))
				`(skr_sets
					(skr_let ldrAddSet ,(number (num 0)) ,(pS (num 5) next (number 'hW) do)
						(iand ,(const-op 'anr 0) (La1i (xPairNe ,BV64)))
						(skr_let ,next ,(number 'hW) ,do
							(iand (Lsyl (skv_opConst ,(num 64)) (iand anr (Lsyl skxBits ,(base 1 'anr 'anr)))) (La1i (xPairNe ,BV64)))
							,(uses '(d) `(Lsyl (!! skv_wordStored d) ,(base 1 'anr 'anr))
								`(skr_do ,store hJ
									(Lsyl (skv_opWriteOctets ,(num 1) ldrAddSet ,next ,(num 8) ,(num 64) lzEight8)
										(iand ,(at 2 1) (iand
											(iand
												(iand (Lsyl (lzCarriesOne ,object) (iand ,(two (nat 2)) ,(base 2 'anl 'anl))) ,(base 2 'anl 'anr 'anr))
												(iand (iand (Lsyl skv_there (iand (Lsyl lzFreeNext ,(nat 2)) (La1i (ax_mp (iani ldrAddSet ,word0) skv_here))))
													(La1i (ax_mp (iani ,next ,word) skv_here))) anr))
											(La1i (iani (iani ,(num 0) hW) ,V)))))
									,(as-h (fst (at 2 1)) (as-f env (run
										`(Lsyl go (iand ,(up 4) (iand
											(iand ,(made `(iand ,(base 4 'anl 'anr) (iand ,(apply base (cons 4 (append '(anl anr) set-of-slots))) (La1i ,V))))
												,(snd (worded (at 3 1))))
											(iand ,(fst (worded (at 3 1))) ,(carried (two (nat 4)))))))))))))))))

		(theorem F pub lz_slotRun ((Q wff) (I T P X K H M G N R S D C V Y Z J B class) (o set) (bound h f set)
				(hG #"xSet G") (hC #"xSet C") (hV #"xSet V") (hY #"xSet Y") (hZ #"xSet Z") (hJ #"xSet J")
				(is #"Q -> (skv_is G u1 (pr yo_any (yo_ofObj o)) /\ lz_making K H R S D o) /\ ((pNat N /\ ~ paLT C (lz_free N)) /\ ((yb_bits u40 V /\ paLT V R) /\ (skv_is G Y (pr yo_any Z) /\ ~ Y = C)))")
				(go #"Q /\ (lz_making K h R (yb_set S V Z) D o /\ lz_carries G f N) -> skr_run I T P X h M f J B"))
			#"Q -> skr_run I T P X H M G (yb_let C (yb_const u40 V) (yb_do (yo_writeSlot u1 C Y) J)) B"
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (store (pS (num 10) (num 7) (num 1) 'hC 'hY)) (word (pS BV64 'hV))
					(set-of-obj (λ (d side) (apply base (cons d (append '(anl anr anr anl anr anr) (list side)))))))
				`(skr_sets
					(skr_let hC ,(number 'hV) ,(pS (num 6) store 'hJ)
						(iand (Lsyl (skv_opConst ,(num 64)) (iand anr ,(base 1 'anr 'anr 'anl 'anl))) (La1i (xPairNe ,BV64)))
						(skr_do ,store hJ
							(Lsyl (skv_opWriteSlot ,(num 1) hC hY)
								(iand anr (iand
									(iand
										(iand (Lsyl (lzCarriesOne ,object) (iand (Lsyl lz_carriesSet ,(base 1 'anr 'anl)) ,(base 1 'anl 'anl))) ,(base 1 'anl 'anr 'anr))
										(iand (iand (La1i (ax_mp (iani hC ,word) skv_here)) ,(base 1 'anr 'anr 'anl 'anr))
											(Lsyl skv_there (iand ,(base 1 'anr 'anr 'anr 'anr) ,(base 1 'anr 'anr 'anr 'anl)))))
									(La1i (iani hV hZ)))))
							(!! opsUse h (Lsyl skvSetSet (iand ,(fst 'anr) (iand (La1i ,V) (Lsyl lzObjectSet ,(set-of-obj 1 'anr)))))
								,(as-f (set-of 'hG 'hC word) (run
									`(Lsyl go (iand ,(up 3) (iand
										,(made `(iand ,(base 3 'anl 'anr) (iand (Lsyl skvSetSet (iand ,(set-of-obj 3 'anl) (La1i (iani hV hZ)))) ,(set-of-obj 3 'anr))))
										,(carried `(Lsyl lz_carriesSet ,(base 3 'anr 'anl))))))))))))))

		(theorem F lzAfterOk ((N class)) #"pNat N -> ~ paLT (ms (ms (lz_free N))) (lz_free N)" (proof (by lia)))
		(theorem F lzNextAfter ((N class)) #"pNat N -> ~ ms (lz_free N) = ms (ms (lz_free N))" (proof (by lia :cert (lt ()))))
		(theorem F lzCodeSet ((A L class) (hA #"xSet A") (hL #"xSet L")) #"xSet (yo_ofCode A L)" (pS (num 0) 'hA 'hL))
		(theorem F pub lz_codeRun ((Q wff) (I T P X K H M G N R S D L A E J B class) (o set) (bound h f set)
				(hG #"xSet G") (hN #"xSet N") (hL #"xSet L") (hA #"xSet A") (hE #"xSet E") (hJ #"xSet J")
				(is #"Q -> (skv_is G u1 (pr yo_any (yo_ofObj o)) /\ lz_making K H R S D o) /\ (pNat N /\ (skv_is P L (pr A E) /\ paLT mz R))")
				(go #"Q /\ (lz_making K h R (yb_set S mz (yo_ofCode A L)) D o /\ lz_carries G f N) -> skr_run I T P X h M f J B"))
			(flat #"Q -> skr_run I T P X H M G (yb_let (lz_free N) (yb_addr L) (yb_let (ms (lz_free N)) (yo_toAny (lz_free N))
				(yb_let (ms (ms (lz_free N))) (yb_const u40 mz) (yb_do (yo_writeSlot u1 (ms (ms (lz_free N))) (ms (lz_free N))) J)))) B")
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (nat (λ (d) (base d 'anr 'anl)))
					(addr (pS (num 0) (num 1) 'hL)) (cast (pS (num 10) (num 0) 'ldrAddSet)) (CODE (pS (num 1) 'hA)) (code '(lzCodeSet hA hL))
					(rest (pS (num 5) after (number (num 0)) (pS (num 6) (pS (num 10) (num 7) (num 1) after next) 'hJ)))
					(env (set-of (set-of 'hG 'ldrAddSet (pS CODE 'hL)) next (pS ANY code))))
				`(skr_sets
					(skr_let ldrAddSet ,addr ,(pS (num 5) next cast rest)
						(iand (Lsyl (skv_opAddr hL hA hE) (iand anr ,(base 1 'anr 'anr 'anl))) (La1i (xPairNe ,CODE)))
						(skr_let ,next ,cast ,rest
							(iand (Lsyl (skv_opOfCode ldrAddSet hA) (iand anr (La1i (iani hL (ax_mp (iani ldrAddSet ,(pS CODE 'hL)) skv_here))))) (La1i (xPairNe ,ANY)))
							(!! lz_slotRun h f ,env ,after ,(num 0) ,next ,code hJ
								(iand
									(iand (Lsyl (lzCarriesOne ,object) (iand ,(two (nat 1)) ,(base 1 'anl 'anl))) ,(base 1 'anl 'anr))
									(iand (iand ,(nat 1) (Lsyl lzAfterOk ,(nat 1)))
										(iand
											(iand (La1i (ax_mp (iani ,nat0 ,(bkM-lt 0 (expt 2 64))) skxBits)) ,(base 1 'anr 'anr 'anr))
											(iand (La1i (ax_mp (iani ,next ,(pS ANY code)) skv_here)) (Lsyl lzNextAfter ,(nat 1))))))
								(Lsyl go (iand ,(up 2) (iand ,(fst 'anr) (Lsyl lz_carriesTrans (iand ,(two (nat 2)) ,(snd 'anr))))))))))))

		(define (inj a b c d e) `(xInjD ,a ,b ,c ,d ,e))
		(theorem F lzOfAny ((P H M G class) (a x set) (bound v i n e x1 s1 b1 set))
			#"(xSet H /\ xSet M) /\ skv_is G a (pr yo_any x) -> skv_op P (yo_toAny a) H M G (pr yo_any x) H M"
			(let ((inv `(Lsyl (!! obp_opToAnyE x1 s1 b1) anr)) (CODE (pS (num 1) V)))
				`(!! skvOpI v i n e (iand (La1i ,(pS ANY V)) anl) (Lsyl (obp_opToAny ,V ,V) (Lsyl skv_val anr))
					(iand
						(iand
							,(el2 (fst inv)
								(case-ex '(x1) `(mEqTrd ,(snd 'anr) (sylc xPairEq ,refl
									,(snd `(Lsyl (skvTyped ,ANY ,V ,ANY ,V) (iand ,(snd (up 2)) ,(fst 'anr)))))))
								(case-ex '(s1 b1)
									`(sylc absurd (La1i ,(ne 1 2)) ,(fst (inj (num 1) V (num 2) (num 0) (fst `(Lsyl (skvTyped ,ANY ,V ,CODE ,V) (iand ,(snd (up 2)) ,(fst 'anr)))))))))
							,(fst (snd inv)))
						,(snd (snd inv))))))
		(theorem F skv_opOfAny ((P H M G A Z class) (hA #"xSet A") (hZ #"xSet Z"))
			#"(xSet H /\ xSet M) /\ skv_is G A (pr yo_any Z) -> skv_op P (yo_toAny A) H M G (pr yo_any Z) H M"
			(with-sets '((a (La1i hA)) (x (La1i hZ)))
				(λ (d lf rl eq) (lf '(skv_op P (yo_toAny a) H M G (pr yo_any x) H M)
					`(Lsyl (!! lzOfAny v i n e x1 s1 b1) (iand ,(fst (up d)) ,(rl '(skv_is G a (pr yo_any x)) (snd (up d)))))))))
		(theorem F pub lz_nameRun ((Q wff) (I T P X H M G N V J B class) (bound f set) (hG #"xSet G") (hN #"xSet N") (hV #"xSet V") (hJ #"xSet J")
				(is #"Q -> skv_is G u1 (pr yo_any V) /\ pNat N")
				(go #"Q /\ (lz_carries G f N /\ skv_is f (lz_free N) (pr yo_any V)) -> skr_run I T P X H M f J B"))
			#"Q -> skr_run I T P X H M G (yb_let (lz_free N) (yo_toAny u1) J) B"
			`(skr_sets (skr_let ldrAddSet ,(pS (num 10) (num 0) (num 1)) hJ
				(iand (Lsyl (skv_opOfAny ,(num 1) hV) (iand anr ,(fst '(Lsyl is anl)))) (La1i (xPairNe ,ANY)))
				,(as-f (set-of 'hG 'ldrAddSet (pS ANY 'hV))
					`(mpbird (Lsyl lzRunSame (iand ,refl (opsSym anr))) (Lsyl go (iand ,(up 2) (iand
						,(carried `(Lsyl lz_carriesSet ,(free-ok (snd `(Lsyl is ,(up 2))))))
						(mpbird (Lsyl lzIsC1 anr) (La1i (ax_mp (iani ldrAddSet ,(pS ANY 'hV)) skv_here)))))))))))
		))
