# The blocks of `bind`: 2 new continuations
(define-library (frontend lisp lower proof bound)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let enter const-op set-of-body set-of-types)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:)
		(prefix (only (frontend lisp lower proof pokes) F) frontend/lisp/lower/proof/pokes:)
		(prefix (only (frontend lisp lower proof waits) F) frontend/lisp/lower/proof/waits:))
	(export F OBJ any lit do-tag do-slot code-lets run-consts in-order is-code)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bound"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(import-unit F frontend/lisp/lower/proof/pokes:F)
		(import-unit F frontend/lisp/lower/proof/waits:F)
		(define V 'xSetS)
		(define OBJ (pS (num 1) V))
		(define any (cons ANY `(La1i ,V)))
		(define (lit n) `(La1i ,(bkM-nat n)))
		(define THREE (set-of-types (list ANY ANY ANY)))
		(define CODE (pS (num 1) THREE))
		(define (code-set n) (pS (num 0) THREE (num n)))

		# -- The writes, by the names' numbers

		# K from the word W in the name V-NAME, by MAKING in this context; GO is in the context with what was made
		(define (do-tag k env n a v w making go)
			`(!! lz_putWord h1 d e d1 ,(num n) ,(num a) ,(num v) ,(set-of-body (caddr k))
				(iand (iand ,(look env n) ,making) (iand (iand ,(look env a) ,(look env v)) (La1i (iani lzZeros (iani ,(bkM-nat w) ,(bkM-lt w (expt 2 64)))))))
				,(go (caddr k))))
		# K from the name Y, a set by Z-SET, in the slot I of R, whose number is the name A; the store after it is the name H
		(define (do-slot h k env n a i r y z-set making go)
			`(!! lz_putSlot ,h ,(num n) ,(num a) ,(num y) ,(num i) ,z-set ,(set-of-body (caddr k))
				(iand (iand ,(look env n) ,making) (iand (iand ,(look env a) (La1i ,(bkM-lt i r))) ,(look env y)))
				,(go (caddr k))))
		# the address of block N as an `any`; ST says that the store and the memory are sets, RT is the runtime
		(define (code-lets n k env st rt go)
			(let* ((a (cadr k)) (k2 (cadddr k)) (b (cadr k2))
					(env1 (cons (list a `(La1i ,(pS CODE (num n))) #t) env)) (env2 (cons (list b `(La1i ,(pS ANY (code-set n))) #t) env1)))
				(run-let k CODE `(Lsyl (skv_opAddr ,(num n) ,THREE ,(set-of-body (body-of n))) (iand ,st ,(has n rt)))
					(run-let k2 ANY `(Lsyl (skv_opOfCode ,(num a) ,THREE) (iand ,st (iand (La1i ,(num n)) ,(look env1 a))))
						(go env2 (cadddr k2))))))
		# the lets of the constants NS, in a context where ST holds
		(define (run-consts ns k env st go)
			(if (null? ns)
				(go env k)
				(run-let k BV64 (const-op st (car ns)) (run-consts (cdr ns) (cadddr k) (put-word (cadr k) (lit (car ns)) env) st go))))

		# -- What the finished object says

		(theorem F lzContInI ((Y C H X P E class) (k set) (bound a set)) #"lz_slot H X P k /\ lz_cont Y C H k E -> lz_contIn Y C H X P E"
			(put-as 'a V (renamed '((a . anr)) (λ (lf rl eq) (rl '(and (lz_slot H X P a) (lz_cont Y C H a E)) 'anl)))))
		(theorem F lzHasValueI ((Y C H X P W class) (k set) (bound a set)) #"lz_slot H X P k /\ lz_rep Y C H k W -> lz_repIn Y C H X P W"
			(put-as 'a V (renamed '((a . anr)) (λ (lf rl eq) (rl '(and (lz_slot H X P a) (lz_rep Y C H a W)) 'anl)))))
		(theorem F lzContInX ((Y C H X P E Z class) (bound k a set) (hZ #"xSet Z")) #"lz_slot H X P Z /\ lz_cont Y C H Z E -> lz_contIn Y C H X P E"
			`(!! opsUse k (La1i hZ) ,(renamed '((k . anr)) (λ (lf rl eq) `(Lsyl (!! lzContInI a) ,(rl '(and (lz_slot H X P k) (lz_cont Y C H k E)) 'anl))))))
		(theorem F lzContNum () #"Tb1 (Tb0 (Tb1 (Tb1 u8000000))) = pAdd u80000000 (pAdd (pMul u10 mz) (Tb1 (Tb0 (Tb1 u1))))" (proof (by lia)))
		(theorem F lzLoadV ((D N M class)) #"N = M -> (mem_raw_loadRel D mz u8 N <-> mem_raw_loadRel D mz u8 M)" (proof (by congr)))
		(theorem F lzRunnerWord ((K H R S D class) (o set))
			#"lz_making K H R S D o /\ mem_raw_loadRel D mz u8 (Tb1 (Tb0 (Tb1 (Tb1 u8000000)))) -> lz_word H (yo_ofObj o) lz_isCont"
			`(Lsyl lz_objectWord (iand (Lsyl anr anl) (mpbid (La1i (ax_mp lzContNum lzLoadV)) anr))))
		# the store is in order with the new object of R slots, those in SLOTS written, from its WORLD before, MAKING and OCTETS
		(define (in-order r slots world making octets)
			`(Lsyl lz_madeWorld (iand (iand ,world ,making)
				,(fold (λ (p z) `(Lsyl (lz_wholeSet ,(num (car z)) ,(cdr z)) ,p)) `(Lsyl lz_wholeNew (iand ,(lit r) ,octets)) slots))))
		# slot I of R of the object of MAKING has what IS says
		(define (slot i r making is) `(Lsyl lz_objectSlot (iand (Lsyl anr ,making) (iand (La1i ,(bkM-lt i r)) ,is))))
		(define (is-code n r making is rule codes) `(Lsyl (!! lzWaitCodeI e ,(code-set n)) (iand ,(slot 0 r making is) (Lsyl ,rule ,codes))))
		(define here (λ (i set) `(La1i (ax_mp (iani ,(num i) ,set) skv_here))))
		(define (there i j p) `(Lsyl skv_there (iand (La1i ,(ne i j)) ,p)))

		# -- `bind-run`

		(define RUN-W #x8000000d)
		(define (env-text names) (str "(sxd_from1 " (foldr (λ (n r) (str "(sxd_cons (pr yo_any " n ") " r ")")) "mz" names) ")"))
		(define frame34
			(str "(lz_hasRuntime P /\\ lz_codesOf C) /\\ ((lz_world U Y C L K M z /\\ yo_makes K u2 u8 o j) /\\ (lz_cont Y C K X E /\\ lz_rep Y C K m v)) -> "
				"lz_goes U I T P Y C L j M " (env-text '("(yo_ofObj o)" "X" "m" "z")) " lzb_34 (lm_rt (lm_one v) (pr lm_kRun E))"))
		(theorem F lzRunFrame ((U I T P Y C L K M X E class) (j o m z v set) (bound g h1 h2 h3 d d1 k e set) (hX #"xSet X") (hE #"xSet E")) frame34
			(let*
				((k34 (body-of 34)) (rt (λ (d) (pth (up d) 'anl 'anl))) (codes (λ (d) (pth (up d) 'anl 'anr))) (world (λ (d) (pth (up d) 'anr 'anl 'anl)))
					(st (λ (d) `(iand (La1i ,V) ,(snd (at d 1)))))
					(env (enter (list (cons ANY `(La1i ,OBJ)) (cons ANY '(La1i hX)) any any))) (code (code-set 31)))
				`(!! iald g (skr_sets ,(run-consts (list 0 1 RUN-W) k34 env 'anr (λ (env k)
					(do-tag k env 1 5 7 RUN-W `(Lsyl lzMakingNew (iand ,(pth 'anl 'anr 'anl 'anr) ,(lit 2))) (λ (k)
						(code-lets 31 k env (st 2) (rt 2) (λ (env k)
							(do-slot 'h2 k env 1 5 0 2 9 code (fst (fst (at 2 2))) (λ (k)
								(do-slot 'h3 k env 1 6 1 2 2 'hX (at 3 3) (λ (k)
									(let*
										((made (at 4 4)) (first (there 0 1 (here 0 code))) (second (here 1 'hX))
											(order (in-order 2 (list (cons 0 code) (cons 1 'hX)) (world 4) made (snd (at 4 2)))) (grows (snd 'anr)))
										(note order
											(all-of '(g) `(Lsyl (lz_toReturn ,(num 3) ,(num 1) ,(num 4) ,V ,OBJ ,V ,V ,(pS (pS (num 6) (num 0)) 'hE))
												(iand ,(rt 5) (iand
													(iand ,(fst 'anr) (iand
														(Lmpd ,(pth (up 5) 'anr 'anr 'anr) (Lsyl lz_repKeep ,grows))
														(Lsyl (lz_runIs ,OBJ hE) (iand
															(iand (Lsyl lzRunnerWord (iand ,(at 5 4) ,(snd (fst (at 5 2)))))
																,(is-code 31 2 (at 5 4) first 'lz_runHere (codes 5)))
															(Lsyl (!! lzContInX k e hX) (iand ,(slot 1 2 (at 5 4) second) (Lmpd ,(pth (up 5) 'anr 'anr 'anl) (Lsyl lz_contKeep ,grows))))))))
													(iand (iand ,(look env 3) ,(look env 1)) ,(look env 4))))))))))))))))))))))
		(theorem F pub lz_runFrame ((U I T P Y C L K M X E class) (j o m z v set) (hX #"xSet X") (hE #"xSet E")) frame34 '(!! lzRunFrame g h1 h2 h3 d d1 k e hX hE))

		# -- `made-then`

		(define frame33
			(let ((state "(lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) c)))"))
				(str "((lz_hasRuntime P /\\ lz_codesOf C) /\\ lz_stops U I T P Y C L " state ") /\\ "
					"((lz_world U Y C L K M z /\\ yo_makes K (Tb1 u1) u8 o j) /\\ (lz_cont Y C K k c /\\ (lz_rep Y C K a m /\\ lz_rep Y C K b f))) -> "
					"lz_goes U I T P Y C L j M " (env-text '("(yo_ofObj o)" "a" "b" "k" "z")) " lzb_33 " state)))
		(theorem F lzThenFrame ((U I T P Y C L K M class) (j o a b k z m f c set) (bound g h1 h2 h3 h4 d d1 e o1 j1 set)) frame33
			(let*
				((k33 (body-of 33)) (rt (λ (d) (pth (up d) 'anl 'anl 'anl))) (codes (λ (d) (pth (up d) 'anl 'anl 'anr)))
					(world (λ (d) (pth (up d) 'anr 'anl 'anl))) (st (λ (d) `(iand (La1i ,V) ,(snd (at d 1)))))
					(env (enter (list (cons ANY `(La1i ,OBJ)) any any any any))) (code (code-set 35)))
				`(!! iald g (skr_sets ,(run-consts (list 0 1 2 8 RUN-W) k33 env 'anr (λ (env k)
					(do-tag k env 1 6 10 RUN-W `(Lsyl lzMakingNew (iand ,(pth 'anl 'anr 'anl 'anr) ,(lit 3))) (λ (k)
						(code-lets 35 k env (st 2) (rt 2) (λ (env k)
							(do-slot 'h2 k env 1 6 0 3 12 code (fst (fst (at 2 2))) (λ (k)
								(do-slot 'h3 k env 1 7 1 3 3 V (at 3 3) (λ (k)
									(do-slot 'h4 k env 1 8 2 3 4 V (at 4 4) (λ (k)
										(let*
											((made (at 6 5)) (word (at 6 2)) (grows (snd 'anr))
												(is (λ (d) (pth (up d) 'anr 'anr)))
												(first (there 0 2 (there 0 1 (here 0 code)))) (second (there 1 2 (here 1 V))) (third (here 2 V)))
											(note (in-order 3 (list (cons 0 code) (cons 1 V) (cons 2 V)) (world 5) (at 5 5) (snd (at 5 2)))
												(note
													`(Lsyl (lz_thenIs ,OBJ ,V ,V) (iand
														(iand (Lsyl lzRunnerWord (iand ,made ,(snd (fst word)))) ,(is-code 35 3 made first 'lz_thenHere (codes 6)))
														(iand
															(Lsyl (!! lzHasValueI e) (iand ,(slot 1 3 made second) (Lmpd ,(snd (snd (is 6))) (Lsyl lz_repKeep ,grows))))
															(Lsyl (!! lzContInI e) (iand ,(slot 2 3 made third) (Lmpd ,(fst (is 6)) (Lsyl lz_contKeep ,grows)))))))
													(run-make 'o1 'j1 k env (num 2) (num 8) (list (cons ANY `(La1i ,OBJ)) any any) (set-of-body (body-of 34))
														(has 34 (rt 7)) (has 1 (rt 7))
														(all-of '(g) `(Lsyl lz_stopsAt ,(pth (up 7) 'anl 'anr)))
														(all-of '(g) `(Lsyl (lz_runFrame ,OBJ ,(pS (pS (num 7) V) V))
															(iand (iand ,(rt 8) ,(codes 8)) (iand
																(iand ,(fst (at 8 6)) anr)
																(iand ,(at 8 7) (Lmpd ,(fst (snd (is 8))) (Lsyl lz_repKeep ,(snd (at 8 6)))))))))))))))))))))))))))))
		(theorem F pub lz_thenFrame ((U I T P Y C L K M class) (j o a b k z m f c set)) frame33 '(!! lzThenFrame g h1 h2 h3 h4 d d1 e o1 j1))
		))
