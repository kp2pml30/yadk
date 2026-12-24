# The writes of the runtime to a new object
(define-library (frontend lisp lower proof strokes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 set-of-types)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:)
		(prefix (only (frontend lisp lower proof waits) F) frontend/lisp/lower/proof/waits:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/strokes"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(import-unit F frontend/lisp/lower/proof/waits:F)
		(define V 'xSetS)
		(define set-of-slots '(anr anl anr anr anl))
		(define (base d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))
		# the store with the new object as the name h: H = h is the last fact
		(define (as-h h-set d-set go) `(!! opsUse h (Lsyl skvSetSet (iand ,h-set (iand (La1i ,V) (Lsyl lzObjectSet ,d-set)))) ,go))
		(define (made p) `(mpbird (Lsyl lzMakingC anr) (Lsyl lzMakingSet ,p)))
		(define (run p) `(mpbird (Lsyl lzRunSame (iand (opsSym anr) ,refl)) ,p))

		(theorem F pub lz_doTag ((Q wff) (I T P X K H M G N A V R S W J B class) (o set) (bound h d set)
				(hN #"xSet N") (hA #"xSet A") (hV #"xSet V") (hW #"xSet W") (hJ #"xSet J")
				(is #"Q -> (skv_is G N (pr yo_any (yo_ofObj o)) /\ lz_making K H R S (seq_rep mz u8) o) /\ ((skv_is G A (pr (yb_bv u40) mz) /\ skv_is G V (pr (yb_bv u40) W)) /\ (pNat W /\ paLT W word_mod64))")
				(go #"Q /\ ((lz_making K h R S d o /\ mem_raw_loadRel d mz u8 W) /\ bytes_seq d u8) -> skr_run I T P X h M G J B"))
			#"Q -> skr_run I T P X H M G (yb_do (yo_writeOctets u8 N A V) J) B"
			(let ((worded (λ (p) `(Lsyl lz_worded (iand (La1i (iani lzZeros (iani pZeroNat lzEight0))) ,p)))))
				`(skr_sets ,(uses '(d) `(Lsyl (!! skv_wordStored d) ,(base 1 'anr 'anr))
					`(skr_do ,(pS (num 10) (num 9) (num 8) 'hN 'hA 'hV) hJ
						(Lsyl (skv_opWriteOctets hN hA hV ,(num 8) ,(num 64) lzEight8)
							(iand ,(at 2 1) (iand
								(iand (iand ,(base 2 'anl 'anl) ,(base 2 'anl 'anr 'anr)) (iand ,(base 2 'anr 'anl) anr))
								(La1i (iani (iani ,(num 0) hW) ,V)))))
						,(as-h (fst (at 2 1)) `(La1i ,V) (run
							`(Lsyl go (iand ,(up 3) (iand
								(iand ,(made `(iand ,(base 3 'anl 'anr) (iand ,(apply base (ilist 3 'anl 'anr set-of-slots)) (La1i ,V)))) ,(snd (worded (at 3 2))))
								,(fst (worded (at 3 2)))))))))))))
		(theorem F pub lz_doSlot ((Q wff) (I T P X K H M G N A V Y Z R S D J B class) (o set) (bound h set)
				(hN #"xSet N") (hA #"xSet A") (hV #"xSet V") (hY #"xSet Y") (hZ #"xSet Z") (hJ #"xSet J")
				(is #"Q -> (skv_is G N (pr yo_any (yo_ofObj o)) /\ lz_making K H R S D o) /\ ((skv_is G A (pr (yb_bv u40) V) /\ paLT V R) /\ skv_is G Y (pr yo_any Z))")
				(go #"Q /\ lz_making K h R (yb_set S V Z) D o -> skr_run I T P X h M G J B"))
			#"Q -> skr_run I T P X H M G (yb_do (yo_writeSlot N A Y) J) B"
			(let ((octets (λ (d side) (apply base (append (list d 'anl 'anr 'anr 'anl 'anr 'anr) (list side))))))
				`(skr_sets
					(skr_do ,(pS (num 10) (num 7) 'hN 'hA 'hY) hJ
						(Lsyl (skv_opWriteSlot hN hA hY)
							(iand anr (iand (iand (iand ,(base 1 'anl 'anl) ,(base 1 'anl 'anr 'anr)) ,(base 1 'anr)) (La1i (iani hV hZ)))))
						,(as-h (fst 'anr) (octets 1 'anr) (run
							`(Lsyl go (iand ,(up 2)
								,(made `(iand ,(base 2 'anl 'anr) (iand (Lsyl skvSetSet (iand ,(octets 2 'anl) (La1i (iani hV hZ)))) ,(octets 2 'anr))))))))))))

		# -- The code of a continuation of the runner
		(theorem F lzRunCode ((C class) (bound q set)) #"lz_codesOf C -> (pr lz_atRun q e. C <-> q = lz_runBlock)" '(Lsyl (Lsyl anl anr) (!! eal q)))
		(theorem F lzThenCode ((C class) (bound q set)) #"lz_codesOf C -> (pr lz_atThen q e. C <-> q = lz_thenBlock)" '(Lsyl (Lsyl anr anr) (!! eal q)))
		(define (here n rule)
			`(Lsyl (!! lzCodeAt q ,(num n)) (!! opsUse q (La1i ,(num n)) (mpbid (Lsyl lzElCodeC anr) (mpbird (Lsyl (!! ,rule q) anl) anr)))))
		(theorem F lzRunHere ((C class) (bound q set)) #"lz_codesOf C -> lz_code C lz_atRun (yo_ofCode lz_types3 lz_runBlock)" (here 31 'lzRunCode))
		(theorem F lzThenHere ((C class) (bound q set)) #"lz_codesOf C -> lz_code C lz_atThen (yo_ofCode lz_types3 lz_thenBlock)" (here 35 'lzThenCode))
		(theorem F pub lz_runHere ((C class)) #"lz_codesOf C -> lz_code C lz_atRun (yo_ofCode lz_types3 lz_runBlock)" '(!! lzRunHere q))
		(theorem F pub lz_thenHere ((C class)) #"lz_codesOf C -> lz_code C lz_atThen (yo_ofCode lz_types3 lz_thenBlock)" '(!! lzThenHere q))
		))
