# The main theorem of R3.1.3 for a compiler whose result decodes to `ws_if H (bk_okv El) bk_error`: `H` says it
# accepted, `El` is its ELF. Instantiated at the SX compiler by `bootstrap/sx-compiler/top/final`
(define-library (bootstrap sx-compiler top e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e r34) F) e2e/r34:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/e2e"))
		(import-unit F e2e/r34:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define L "(r34_blocks M)")
		(define D "(r34_data M Args B K)")
		(define (s . l) (apply string-append l))
		(define img (s "(p4c_image " L " " D ")"))
		(define ext (s "paLT (x_addr (p4_extent (p4c_total " L ") " D ")) u80000000"))
		(define old (s "ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> "))
		(define out (s "ws_if H (bk_okv El) bk_error = p4c_compile " L " " D " -> "))
		(theorem F sxtop_runCong ((A B class) (p r tr bit set))
			#"A = B -> (p4c_run A p r tr bit <-> p4c_run B p r tr bit)"
			'(!! exeqd n @ !! exeqd w @ !! exeqd q @ !! exeqd s @ !! exeqd m @ !! exeqd t @ aneq1d @ aneq1d @
				!! exeqd m2 @ !! exeqd c @ aneq1d @ aneq1d Teqeq2))
		# Under the old premises but the extent bound, the compiler accepts exactly within the bound, and then its ELF is
		# the old image
		(theorem F pub sxtop_accept ((H wff) (El M Args B K class))
			(s out old "(H <-> " ext ") /\\ (H -> El = " img ")")
			(let* ((p (λ (i) (hyp 5 i))) (q (λ (i) (list 'Lsyl (p i) 'anl)))
					(okv `(mEqTrd (Lsyl Teqcom ,(q 1)) (Lsyl ws_ifT anr)))
					(ok `(Lsyl (bi1i p4c_okIff) ,okv))
					(r (λ (i) (list 'Lsyl (q i) 'anl)))
					(acc (list 'Lsyl 'anl (list 'Lsyl (app 'r34_acceptR (q 2) (q 3) (q 4) (q 5) 'anr) 'anl)))
					(err `(mEqTrd (Lsyl Teqcom ,acc) (mEqTrd (Lsyl Teqcom ,(r 1)) (Lsyl ws_ifF anr))))
					(no `(sylc absurd (La1i bkM_okNe) ,err)))
				(curry 5
					`(iand (ibid (exp (Lsyl anl (Lsyl anr (Lsyl anl ,ok)))) (exp (casesda anr ,no)))
						(exp (Lsyl anr ,ok))))))
		# The main theorem: every exiting run of the accepted ELF emits nothing and exits 0 only when WASM returns, 1 only
		# when it traps
		(theorem F pub sxtop_e2e ((H wff) (El M Args B K class) (p r tr bit set) (bound k set))
			(s out old "H -> a64_start El p -> x_state El p r -> p4c_run El p r tr bit -> "
				"zEmpty tr /\\ ((bit = mz /\\ E. k fe_wRet M B Args k) \\/ (bit = u1 /\\ fe_wTrap M B Args))")
			(let* ((p (λ (i) (hyp 9 i)))
					(acc (app 'sxtop_accept (p 1) (p 2) (p 3) (p 4) (p 5)))
					(ext `(mpbid (Lsyl anl ,acc) ,(p 6)))
					(eq `(Lmpd ,(p 6) (Lsyl anr ,acc)))
					(ra (app 'r34_acceptR (p 2) (p 3) (p 4) (p 5) ext))
					(elf `(Lsyl anl (Lsyl anr ,ra)))
					(start `(iand ,elf (Lsyl anr ,(p 7))))
					(state `(iand (iand (Lsyl anl (Lsyl anl (Lsyl anl ,elf))) (Lsyl anr (Lsyl anl ,(p 8)))) (Lsyl anr ,(p 8))))
					(run `(mpbid (Lsyl sxtop_runCong ,eq) ,(p 9))))
				(with-dummies (j j2) (curry 9 (app 'r34_e2e (p 2) (p 3) (p 4) (p 5) ext start state run)))))))
