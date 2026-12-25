# What the runtime asks of a platform: the ops of the blocks `put` and `get`, whatever the platform is
(define-library (frontend lisp lower proof platform)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64)
		(only (frontend lisp lower proof blocks) block-of types body-text)
		(prefix (only (frontend lisp lower proof within) F) frontend/lisp/lower/proof/within:)
		(prefix (only (frontend lisp lower proof blocks) F) frontend/lisp/lower/proof/blocks:))
	(export F put-write get-read)
	(begin
		(define F (unit "frontend/lisp/lower/proof/platform"))
		(import-unit F frontend/lisp/lower/proof/within:F)
		(import-unit F frontend/lisp/lower/proof/blocks:F)

		(def F lz_outcome ((V F B N R E class)) wff
			(flat #"pr (pr F (pr B N)) (pr R E) e. V /\
				(pNat R /\ (io_moved N R /\ E = linux_amd64_writeEvent F B R \/ ~ io_moved N R /\ (R = mz \/ paLT N R)))"))
		(define (places g f a n)
			(str "((skv_is " g " u1 (pr (yb_bv u40) " f ") /\\ skv_is " g " u2 (pr (yb_bv u40) " a ")) /\\ skv_is " g " (Tb1 u1) (pr (yb_bv u40) " n "))"))
		(define (limits m f a n)
			(str "(((pNat " f " /\\ paLT " f " u4) /\\ pNat " a ") /\\ ((pNat " n " /\\ ~ paLT u10000 " n ") /\\ mem_raw_readable " m " " a " " n "))"))
		(define each "E. r (((v = pr (yb_bv u40) r /\\ i = H) /\\ q = M) /\\ lz_outcome V F (bytes_slice M A N) N r e)")
		(define does
			(str "E. v E. i E. q E. e yo_op P O H M G v i q e /\\ A. v A. i A. q A. e (yo_op P O H M G v i q e -> " each ")"))
		(def F lz_writeDoes ((O V P H M G F A N class) (dummy v i q e r set)) wff
			(str (places "G" "F" "A" "N") " /\\ " (limits "M" "F" "A" "N") " -> " does))
		(def F lz_writeOp ((O V P class) (dummy h m g f a n set)) wff #"A. h A. m A. g A. f A. a A. n lz_writeDoes O V P h m g f a n")

		# the let of the op in `put`, which is its body from there on
		(define put-write (let ((rest (λ (k) (cadddr k)))) (rest (rest (rest (cadr (block-of 49)))))))
		(def F lz_putBlock ((O class)) class
			(body-text 49 (cadr (block-of 49)) (cons put-write (str "(yb_let (Tb0 (Tb1 u2)) O " (body-text 49 (cadddr put-write) #false) ")"))))
		(def F lz_isPut ((O V P class)) wff
			(str "skv_is P (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pr " (types 49) " (lz_putBlock O)) /\\ lz_writeOp O V P"))
		(def F lz_canPut ((V P class) (dummy o set)) wff "E. o lz_isPut o V P")
		(theorem F lzCanPutE ((V P class) (bound o set)) "lz_canPut V P -> E. o lz_isPut o V P" 'Lid)

		(theorem F lzWriteDoesC ((O V P H M G F A N class) (h m g f a n set))
			#"((h = H /\ m = M) /\ g = G) /\ ((f = F /\ a = A) /\ n = N) -> (lz_writeDoes O V P h m g f a n <-> lz_writeDoes O V P H M G F A N)" (proof (by congr)))
		(theorem F lzWriteAsk ((O V P H M G F A N class) (bound h m g f a n v i q e r set))
			(str "(lz_writeOp O V P /\\ ((xSet H /\\ xSet M) /\\ xSet G)) /\\ (" (places "G" "F" "A" "N") " /\\ " (limits "M" "F" "A" "N") ") -> " does)
			(let ((sets (λ (d . steps) (apply pth (cons (up d) (append '(anl anr) steps))))) (nums (λ (d . steps) `(Lsyl abpD_natSet ,(apply pth (cons (up d) (append '(anr anr) steps)))))))
				`(Lmpd anr
					(!! opsUse h ,(sets 0 'anl 'anl) (!! opsUse m ,(sets 1 'anl 'anr) (!! opsUse g ,(sets 2 'anr)
						(!! opsUse f ,(nums 3 'anl 'anl 'anl) (!! opsUse a ,(nums 4 'anl 'anr) (!! opsUse n ,(nums 5 'anr 'anl 'anl)
							(mpbid (Lsyl lzWriteDoesC (iand (iand (iand ,(at 6 1) ,(at 6 2)) ,(at 6 3)) (iand (iand ,(at 6 4) ,(at 6 5)) ,(at 6 6))))
								,(all-of '(h m g f a n) (pth (up 6) 'anl 'anl))))))))))))
		(theorem F pub lz_letWrite ((Q wff) (I T P R H M G B X O V F A N J class) (bound r v i q e d set) (hX #"xSet X") (hO #"xSet O") (hJ #"xSet J")
				(op #"Q -> lz_writeOp O V P")
				(at #"Q -> ((skv_is G u1 (pr (yb_bv u40) F) /\ skv_is G u2 (pr (yb_bv u40) A)) /\ skv_is G (Tb1 u1) (pr (yb_bv u40) N)) /\ (((pNat F /\ paLT F u4) /\ pNat A) /\ ((pNat N /\ ~ paLT u10000 N) /\ mem_raw_readable M A N))")
				(go #"Q /\ lz_outcome V F (bytes_slice M A N) N r e -> e = mz /\ skr_run I T P R H M (yb_set G X (pr (yb_bv u40) r)) J B \/ E. d (pr B (pr e d) e. T /\ skr_run I T P R H M (yb_set G X (pr (yb_bv u40) r)) J d)"))
			#"Q -> skr_run I T P R H M G (yb_let X O J) B"
			(with-dummies ()
				(let ((known `(Lsyl (!! lzWriteAsk h1 m1 g1 f1 a1 n1 v i q e r) (iand (iand (Lsyl op anl) (iand ,(fst 'anr) ,(pth 'anr 'anr 'anl))) (Lsyl at anl)))))
					`(exp (Lmpd anr (!! skr_letAny v i q e d hX hO hJ (Lsyl anl ,known)
						,(uses '(r) `(Lmpd anr ,(all-of '(v i q e) `(Lsyl anr (Lsyl ,known anl))))
							(renamed `((v . ,(pth 'anr 'anl 'anl 'anl)))
								(λ (lf rl eq)
									`(iand ,(rl '(not (= v mz)) `(La1i (xPairNe ,BV64)))
										,(let ((is (λ (p) `((v . ,(pth p 'anl 'anl 'anl)) (i . ,(pth p 'anl 'anl 'anr)) (q . ,(pth p 'anl 'anr)))))
												(run (λ (to) (list 'skr_run 'I 'T 'P 'R 'i 'q '(yb_set G X v) 'J to))))
											`(Lmpd (Lsyl go (iand (Lsyl anl (Lsyl anl anl)) ,(snd 'anr))) (orimd
												(exp ,(renamed (is '(Lsyl anr anl)) (λ (lf rl eq) `(iand ,(fst 'anr) ,(rl (run 'B) (snd 'anr))))))
												,(im-ex '(d)
													(renamed (is '(Lsyl anr anl)) (λ (lf rl eq) `(iand ,(fst 'anr) ,(rl (run 'd) (snd 'anr)))))))))))))))))))

		# -- Reads
		(define taken "bytes_seq w N /\\ Q = seq_write M A w N")
		(def F lz_tookIn ((E M A N R Q D class) (dummy w g h set)) wff
			(str "pNat R /\\ (~ paLT N R /\\ E. w ((" taken ") /\\ (~ D = mz /\\ A. g pr (lm_in (bytes_slice w mz R)) (pr g (pr D g)) e. E)) \\/ "
				"paLT N R /\\ ((Q = M \\/ E. w (" taken ")) /\\ A. g A. h (D = mz /\\ h = g \\/ ~ D = mz /\\ h = pr D g -> pr lm_inFailed (pr g h) e. E)))"))
		(define (read-places g a n)
			(str "((skv_is " g " u4 (pr (yb_bv u40) mz) /\\ skv_is " g " (Tb1 u2) (pr (yb_bv u40) " a ")) /\\ skv_is " g " u1 (pr (yb_bv u40) " n "))"))
		(define (read-limits m a n) (str "((pNat " a " /\\ (pNat " n " /\\ paLT mz " n ")) /\\ (~ paLT u10000 " n " /\\ mem_raw_writable " m " " a " " n "))"))
		(define took "E. r ((v = pr (yb_bv u40) r /\\ i = H) /\\ lz_tookIn E M A N r q e)")
		(define reads (str "E. v E. i E. q E. e yo_op P O H M G v i q e /\\ A. v A. i A. q A. e (yo_op P O H M G v i q e -> " took ")"))
		(def F lz_readDoes ((O E P H M G A N class) (dummy v i q e r set)) wff (str (read-places "G" "A" "N") " /\\ " (read-limits "M" "A" "N") " -> " reads))
		(def F lz_readOp ((O E P class) (dummy h m g a n set)) wff #"A. h A. m A. g A. a A. n lz_readDoes O E P h m g a n")
		# the let of the op in `get`, which is its body from there on
		(define get-read (let ((rest (λ (k) (cadddr k)))) (rest (rest (cadr (block-of 45))))))
		(def F lz_getBlock ((O class)) class
			(body-text 45 (cadr (block-of 45)) (cons get-read (str "(yb_let (Tb0 (Tb1 u1)) O " (body-text 45 (cadddr get-read) #false) ")"))))
		(def F lz_isGet ((O E P class)) wff
			(str "skv_is P (Tb1 (Tb0 (Tb1 (Tb1 u2)))) (pr " (types 45) " (lz_getBlock O)) /\\ lz_readOp O E P"))
		(def F lz_canGet ((E P class) (dummy o set)) wff "E. o lz_isGet o E P")
		(theorem F lzCanGetE ((E P class) (bound o set)) "lz_canGet E P -> E. o lz_isGet o E P" 'Lid)

		(theorem F lzReadDoesC ((O E P H M G A N class) (h m g a n set))
			#"((h = H /\ m = M) /\ g = G) /\ (a = A /\ n = N) -> (lz_readDoes O E P h m g a n <-> lz_readDoes O E P H M G A N)" (proof (by congr)))
		(theorem F lzReadAsk ((O E P H M G A N class) (bound h m g a n v i q e r set))
			(str "(lz_readOp O E P /\\ ((xSet H /\\ xSet M) /\\ xSet G)) /\\ (" (read-places "G" "A" "N") " /\\ " (read-limits "M" "A" "N") ") -> " reads)
			(let ((sets (λ (d . steps) (apply pth (cons (up d) (append '(anl anr) steps))))) (nums (λ (d . steps) `(Lsyl abpD_natSet ,(apply pth (cons (up d) (append '(anr anr) steps)))))))
				`(Lmpd anr
					(!! opsUse h ,(sets 0 'anl 'anl) (!! opsUse m ,(sets 1 'anl 'anr) (!! opsUse g ,(sets 2 'anr)
						(!! opsUse a ,(nums 3 'anl 'anl) (!! opsUse n ,(nums 4 'anl 'anr 'anl)
							(mpbid (Lsyl lzReadDoesC (iand (iand (iand ,(at 5 1) ,(at 5 2)) ,(at 5 3)) (iand ,(at 5 4) ,(at 5 5))))
								,(all-of '(h m g a n) (pth (up 5) 'anl 'anl)))))))))))
		(theorem F pub lz_letGet ((Q wff) (I T P R H M G B X O E A N J class) (bound r v i q e d set) (hX #"xSet X") (hO #"xSet O") (hJ #"xSet J")
				(op #"Q -> lz_readOp O E P")
				(at #"Q -> ((skv_is G u4 (pr (yb_bv u40) mz) /\ skv_is G (Tb1 u2) (pr (yb_bv u40) A)) /\ skv_is G u1 (pr (yb_bv u40) N)) /\ ((pNat A /\ (pNat N /\ paLT mz N)) /\ (~ paLT u10000 N /\ mem_raw_writable M A N))")
				(go #"Q /\ lz_tookIn E M A N r q e -> e = mz /\ skr_run I T P R H q (yb_set G X (pr (yb_bv u40) r)) J B \/ E. d (pr B (pr e d) e. T /\ skr_run I T P R H q (yb_set G X (pr (yb_bv u40) r)) J d)"))
			#"Q -> skr_run I T P R H M G (yb_let X O J) B"
			(with-dummies ()
				(let ((known `(Lsyl (!! lzReadAsk h1 m1 g1 a1 n1 v i q e r) (iand (iand (Lsyl op anl) (iand ,(fst 'anr) ,(pth 'anr 'anr 'anl))) (Lsyl at anl)))))
					`(exp (Lmpd anr (!! skr_letAny v i q e d hX hO hJ (Lsyl anl ,known)
						,(uses '(r) `(Lmpd anr ,(all-of '(v i q e) `(Lsyl anr (Lsyl ,known anl))))
							(renamed `((v . ,(pth 'anr 'anl 'anl)))
								(λ (lf rl eq)
									`(iand ,(rl '(not (= v mz)) `(La1i (xPairNe ,BV64)))
										,(let ((is (λ (p) `((v . ,(pth p 'anl 'anl)) (i . ,(pth p 'anl 'anr)))))
												(run (λ (to) (list 'skr_run 'I 'T 'P 'R 'i 'q '(yb_set G X v) 'J to))))
											`(Lmpd (Lsyl go (iand (Lsyl anl (Lsyl anl anl)) ,(snd 'anr))) (orimd
												(exp ,(renamed (is '(Lsyl anr anl)) (λ (lf rl eq) `(iand ,(fst 'anr) ,(rl (run 'B) (snd 'anr))))))
												,(im-ex '(d)
													(renamed (is '(Lsyl anr anl)) (λ (lf rl eq) `(iand ,(fst 'anr) ,(rl (run 'd) (snd 'anr)))))))))))))))))))
))
