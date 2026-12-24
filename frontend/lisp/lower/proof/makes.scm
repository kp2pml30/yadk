# A new object in the runtime, or it gives up; the blocks `small` and `made-small`
(define-library (frontend lisp lower proof makes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let run-do enter const-op set-of-body set-of-args set-of-types args-ok args-are types-are from1 word-of)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof blocks) block-of)
		(prefix (only (frontend lisp lower proof gives) F) frontend/lisp/lower/proof/gives:)
		(prefix (only (frontend lisp lower proof filled) F) frontend/lisp/lower/proof/filled:))
	(export F run-make body-of has not-empty)
	(begin
		(define F (unit "frontend/lisp/lower/proof/makes"))
		(import-unit F frontend/lisp/lower/proof/gives:F)
		(import-unit F frontend/lisp/lower/proof/filled:F)
		(define V 'xSetS)
		(define (body-of n) (cadr (block-of n)))
		# that the program has block N, from P of lz_hasRuntime
		(define (has n p) `(Lsyl ,(string->symbol (str "lzHas_" n)) ,p))

		# -- No memory

		(def F lz_stops ((U I T P Y C L S class) (dummy h m e set)) wff #"A. h A. m A. e lz_goes U I T P Y C L h m e lzb_1 S")
		(define (stop h m e) (str "skr_run I T P (lz_sim U P Y C L) " h " " m " " e " lzb_1 (pr S (pr g g))"))
		(theorem F lzStopC ((U I T P Y C L H M G S class) (h m e g set)) (str "h = H /\\ (m = M /\\ e = G) -> (" (stop "h" "m" "e") " <-> " (stop "H" "M" "G") ")") (proof (by congr)))
		(theorem F lzStopsAt ((U I T P Y C L H M G S class) (bound h m e g set)) #"lz_stops U I T P Y C L S -> lz_goes U I T P Y C L H M G lzb_1 S"
			`(!! iald g (exp (!! opsUse h ,(pth 'anr 'anl 'anl) (!! opsUse m ,(pth 'anlr 'anl 'anr) (!! opsUse e ,(pth (up 2) 'anr 'anr 'anl)
				(Lmpd ,(snd (up 3)) (mpbid ,(at-all 3 'lzStopC 1 2 3) ,(all-of '(h m e g) (fst (up 3)))))))))))
		(theorem F pub lz_stopsAt ((U I T P Y C L H M G S class)) #"lz_stops U I T P Y C L S -> lz_goes U I T P Y C L H M G lzb_1 S" (named 'lzStopsAt))

		# The ref_new K of X slots and Y octets: a new object O, by its making J, goes before the values VALS to a block that is there by
		# AT and whose body is a set by J-SET. GO has yo_makes at the end of its context. No object: block 1, by ONE and NO
		(define not-empty `(mt anr ,(ne 8 0)))
		(define (new-args env xs) `(mEqTrd (La1i skv_newArgs) (Lsyl sxd_from1Eq (sylc sxd_consEq ,refl ,(args-are env xs)))))
		(define (run-make o j k env x y vals j-set at one no go)
			(if (not (eq? (car k) 'oNew)) (error "makes: this is no ref_new:" k))
			(let ((none (set-of-args '())) (slots (list-ref k 1)) (octets (list-ref k 2)) (xs (list-ref k 4)))
				`(!! skr_new ,o ,j ,(num slots) ,(num octets) ,(num (list-ref k 3)) (skxFromSet ,(set-of-args xs)) ,(num (list-ref k 5)) ,none ,x ,y
					,(set-of-types (cons ANY (map car vals))) ,j-set ,none ,(set-of-body (body-of 1))
					(iand ,(look env slots) ,(look env octets))
					(iand (Lsyl skv_okFrom (Lsyl skv_okFrom ,(args-ok env xs))) (La1i (!! skv_noOne ,o)))
					(mEqTrd (Lsyl skxTypesC ,(new-args env xs))
						,(from1 'skv_typesFrom (types-are (cons (cons ANY `(La1i (xSetP ,(num 1) ,(num 0)))) vals))))
					,at (La1i (ax_mp skv_okNil skv_okFrom)) (La1i (Teqtr (skxTypesI skxNoArgs) skxNoTypes)) ,one
					(mpbird (Lsyl skxEnvC (Lsyl ,(new-args env xs) anl)) ,go)
					(Lsyl ,no anl))))

		# -- A small value

		(define nat0 `(La1i ,(bkM-nat 0)))
		(define nat8 `(La1i ,(bkM-nat 8)))
		(define object `(xSetP ,(num 1) ,V))
		(define small-text #"(lz_world U Y C L H M Z /\ lz_cont Y C H K E) /\ (lz_small Y V W /\ (pNat W /\ paLT W word_mod64))")
		(define goes "lz_goes U I T P Y C L ")
		(define at-end " (lm_rt (lm_one V) E)")
		(define env25 "(sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) W) (sxd_cons (pr yo_any K) (sxd_cons (pr yo_any Z) mz)))))")
		(define k25 (body-of 25))
		(theorem F lzMadeSmall ((U I T P Y C L H M W K Z V E class) (o j set) (bound g d set) (hW #"xSet W") (hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			(str "(lz_hasRuntime P /\\ yo_makes H mz u8 o j) /\\ (" small-text ") -> " goes "j M " env25 " lzb_25" at-end)
			(let*
				((world (λ (n) (pth (up n) 'anr 'anl 'anl))) (small (λ (n) (pth (up n) 'anr 'anr 'anl))) (word (λ (n) (pth (up n) 'anr 'anr 'anr)))
					(makes (λ (n) (pth (up n) 'anl 'anr)))
					(env (λ (n) (put-word 5 nat0 (enter (list (cons ANY `(La1i ,object)) (word-of (fst (word n))) (cons ANY '(La1i hK)) (cons ANY '(La1i hZ))))))))
				`(!! iald g (skr_sets ,(run-let k25 BV64 (const-op 'anr 0)
					(uses '(d) `(Lsyl (!! skv_wordStored d) ,(word 1))
						(run-do (cadddr k25)
							`(Lsyl (skv_opWriteOctets ,(num 1) ,(num 5) ,(num 2) ,(num 8) ,(num 64) lzEight8)
								(iand anlr (iand
									(iand (iand ,(look (env 2) 1) (Lsyl skv_made (iand ,(makes 2) (La1i (iani ,not-empty (iani ,(bkM-nat 0) ,(bkM-nat 8)))))))
										(iand (iand ,(look (env 2) 5) ,(look (env 2) 2)) anr))
									(iand (iand (La1i ,(num 0)) (La1i hW)) (La1i ,V)))))
							(note `(Lsyl (lz_newSmall hV hW) (iand (iand (Lsyl anl (Lsyl lzWorldE ,(world 2))) ,(makes 2)) (iand (iand anr (La1i ,V)) ,(small 2))))
								(all-of '(g) `(Lsyl (lz_toReturn ,(num 1) ,(num 3) ,(num 4) ,object hK hZ hV hE)
									(iand ,(pth (up 3) 'anl 'anl)
										(iand
											(iand (Lsyl lz_worldKeep (iand (iand ,(world 3) ,(pth 'anr 'anl 'anr)) ,(pth 'anr 'anl 'anl)))
												(iand ,(snd 'anr) (Lmpd ,(pth (up 3) 'anr 'anl 'anr) (Lsyl lz_contKeep ,(pth 'anr 'anl 'anr)))))
											(iand (iand ,(look (env 3) 1) ,(look (env 3) 3)) ,(look (env 3) 4))))))))))))))

		(define k24 (body-of 24))
		(define given24 (str "(lz_hasRuntime P /\\ lz_stops U I T P Y C L" at-end ") /\\ ((" small-text ") /\\ "
			"((skv_is G u1 (pr (yb_bv u40) W) /\\ skv_is G u2 (pr yo_any K)) /\\ skv_is G (Tb1 u1) (pr yo_any Z))) -> " goes "H M G lzb_24" at-end))
		(theorem F lzMakesSmall ((U I T P Y C L H M G W K Z V E class) (bound g o j g1 d set) (hW #"xSet W") (hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			given24
			(let*
				((q (λ path (apply pth (cons 'anl path))))
					(env (put-word 5 nat8 (put-word 4 nat0 `((1 ,(q 'anr 'anr 'anl 'anl) #f) (2 ,(q 'anr 'anr 'anl 'anr) #f) (3 ,(q 'anr 'anr 'anr) #f)))))
					(vals (list (word-of (q 'anr 'anl 'anr 'anr 'anl)) (cons ANY '(La1i hK)) (cons ANY '(La1i hZ)))))
				`(!! iald g (skr_sets ,(run-let k24 BV64 (const-op 'anr 0) (run-let (cadddr k24) BV64 (const-op 'anr 8)
					(run-make 'o 'j (cadddr (cadddr k24)) env (num 0) (num 8) vals (set-of-body k25) (has 25 (q 'anl 'anl)) (has 1 (q 'anl 'anl))
						(all-of '(g) `(Lsyl lz_stopsAt ,(q 'anl 'anr)))
						(all-of '(g) `(Lsyl (!! lzMadeSmall g1 d hW hK hZ hV hE) (iand (iand ,(pth (up 2) 'anl 'anl) anr) ,(pth (up 2) 'anr 'anl)))))))))))
		(theorem F pub lz_makesSmall ((U I T P Y C L H M G W K Z V E class) (hW #"xSet W") (hK #"xSet K") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			given24 (named '(lzMakesSmall hW hK hZ hV hE)))
))
