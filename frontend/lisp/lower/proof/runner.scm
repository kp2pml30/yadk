# The runner on a platform, from the block `run` through every operation
(define-library (frontend lisp lower proof runner)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY enter look word-of)
		(prefix (only (frontend lisp lower proof carry) F) frontend/lisp/lower/proof/carry:)
		(prefix (only (frontend lisp lower proof operate) F) frontend/lisp/lower/proof/operate:)
		(prefix (only (frontend lisp lower proof hostready) F) frontend/lisp/lower/proof/hostready:)
		(prefix (only (frontend lisp lower proof reads) F) frontend/lisp/lower/proof/reads:)
		(prefix (only (frontend lisp lower proof text) F) frontend/lisp/lower/proof/text:)
		(prefix (only (frontend lisp lower proof unary) F) frontend/lisp/lower/proof/unary:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/runner"))
		(import-unit F frontend/lisp/lower/proof/carry:F)
		(import-unit F frontend/lisp/lower/proof/operate:F)
		(import-unit F frontend/lisp/lower/proof/hostready:F)
		(import-unit F frontend/lisp/lower/proof/reads:F)
		(import-unit F frontend/lisp/lower/proof/text:F)
		(import-unit F frontend/lisp/lower/proof/unary:F)
		(define any (cons ANY '(La1i xSetS)))
		(define fixed "((lz_hasRuntime P /\\ lz_hosts E0 V0 P) /\\ lz_linked Y C L)")
		(define world "lz_world lz_linuxBuffer Y C L h m z")
		(define (goes h env n)
			(str "lz_goes lz_linuxBuffer I (lz_callStep E0 (ll_step A lp_operations W)) P Y C L " h " m " env " lzb_" n " s"))

		(theorem F lzRunnerOpC ((N U class) (n u set)) #"n = N /\ u = U -> la_op n (lm_one u) = la_op N (lm_one U)" (proof (by congr)))
		(theorem F pub lz_runnerGoes ((I P Y C L A W E0 V0 class) (bound s v c z r x h m k n u o p y w b i j e g set)
				(write #"(((lz_hasRuntime P /\ lz_hosts E0 V0 P) /\ lz_linked Y C L) /\ (lz_running s v c /\ v = la_op ln_write (lm_one (lp_bytes b)))) /\ ((lz_world lz_linuxBuffer Y C L h m z /\ lz_cont Y C h k c) /\ (lz_rep Y C h y (lp_bytes b) /\ yo_makes h u2 u8 i j)) -> lz_goes lz_linuxBuffer I (lz_callStep E0 (ll_step A lp_operations W)) P Y C L j m (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj i)) (sxd_cons (pr yo_any y) (sxd_cons (pr yo_any k) (sxd_cons (pr yo_any z) mz))))) lzb_39 s"))
			(str "(" fixed " /\\ lz_running s v c) /\\ ((" world " /\\ lz_cont Y C h r (pr lm_kRun c)) /\\ lz_rep Y C h x v) -> " (goes "h" "(lz_anys3 r z x)" 31))
			(let*
				# the facts of the runner and those of the operation, at a depth
				((all (λ path (λ (d) (apply pth (cons (up d) path))))) (op (λ path (λ (d) (apply pth (cons (at d 1) path)))))
					(platform (all 'anl 'anl 'anl)) (linked (all 'anl 'anl 'anr)) (running (all 'anl 'anr)) (world (all 'anr 'anl 'anl))
					(cont (op 'anl 'anl)) (is-op (op 'anl 'anr)) (name (op 'anr 'anl)) (value (op 'anr 'anr)) (ready (λ (d) `(Lsyl lz_hostReady (iand ,(platform d) ,(linked d)))))
					(asks (λ (same) `(mEqTrd ,(is-op 2) (Lsyl lzRunnerOpC ,same))))
					(env (enter (list (word-of `(Lsyl lz_wordNat (Lsyl anr ,(value 2)))) any any))) (texts (enter (list any any))))
				`(!! lz_runGoes k n u o p y w
					(iand
						(iand (iand (Lsyl lz_hostReady ,(pth 'anl 'anl)) (iand ,(pth 'anl 'anl 'anr) (La1i lz_operationsOfOne))) ,(snd 'anl))
						anr)
					(!! lz_operate b i j
						(iand
							(iand (iand ,(ready 1) ,(linked 1)) (iand ,(running 1) ,(is-op 1)))
							(iand (iand (iand ,(world 1) ,(cont 1)) ,(name 1)) ,(value 1)))
						(Lsyl write
							(iand
								(iand (iand ,(platform 2) ,(linked 2)) (iand ,(running 2) ,(asks (fst 'anr))))
								(iand (iand ,(world 2) ,(cont 2)) (iand (mpbid (Lsyl lzValueSame ,(pth 'anr 'anl 'anr)) (Lsyl anl ,(value 2))) ,(snd 'anr)))))
						(Lsyl lz_readGoes
							(iand
								(iand (iand ,(ready 2) (iand ,(linked 2) (Lsyl anr ,(platform 2)))) (iand ,(running 2) ,(asks '(iand anr (La1i mEqId)))))
								(iand (iand (iand ,(world 2) ,(cont 2)) ,(value 2)) (iand (iand ,(look env 1) ,(look env 2)) ,(look env 3)))))
						(Lsyl (!! lzSayingAt e g) (iand
							(!! iald e (exp (Lsyl (!! lz_sayText s u y z h m)
								(iand
									(iand (iand ,(platform 3) ,(linked 3)) ,(pth 'anl 'anr 'anr))
									(iand (iand ,(world 3) (Lsyl anl ,(value 3))) anr)))))
							(iand ,(look texts 1) ,(look texts 2))))))))
		))
