# The shape of the end-to-end corollary of `ya-prove sx` on the compiler: the command's theorem C (`c_r34_compile
# m a b k = OUT`), the composite bridge from C to the image (`IMG = p4c_image ..`, IMG the octets of OUT in the old
# encoding, M Args B K the decoded inputs) and the premises of the main theorem for M give R3.1.3's `r34_e2e` for IMG
(define-library (SX cmd e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-cong bkLc-lemma)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepK) F bkLc-tab) stepK:)
		(prefix (only (R3.1.3 top r34) F) R3.1.3/top/r34:))
	(export F)
	(begin
		(define F (unit "SX/cmd/e2e"))
		(import-unit F R3.1.3/top/r34:F)
		(import-unit F stepK:F)
		# Congruences in the image, 1 definition each to stay below mm0-c's 55 bound variables
		(define (cong tab f . n)
			(let ((names (map (λ (i) (string->symbol (string-append "aux" (number->string i)))) (iota 1 1 (+ 1 (if (null? n) 0 (car n)))))))
				(mm1-proof (mm1-with-dummies (,@names) (bkLc-cong tab f 0)))))
		(define tab stepK:bkLc-tab)
		(theorem F sxc_k_x_elfRange ((Xc Yc class)) #"Xc = Yc -> (x_elfRange Xc <-> x_elfRange Yc)" (cong tab 'x_elfRange 3))
		(define tab (bkLc-lemma tab 'x_elfRange 'sxc_k_x_elfRange))
		(theorem F sxc_k_x_elfMain ((Xc Yc class)) #"Xc = Yc -> (x_elfMain Xc <-> x_elfMain Yc)" (cong tab 'x_elfMain))
		(define tab (bkLc-lemma tab 'x_elfMain 'sxc_k_x_elfMain))
		(theorem F sxc_k_x_elfTable ((Xc Yc class)) #"Xc = Yc -> (x_elfTable Xc <-> x_elfTable Yc)" (cong tab 'x_elfTable))
		(define tab (bkLc-lemma tab 'x_elfTable 'sxc_k_x_elfTable))
		(theorem F sxc_k_a64_segment ((Xc Yc class)) #"Xc = Yc -> (a64_segment Xc <-> a64_segment Yc)" (cong tab 'a64_segment))
		(define tab (bkLc-lemma tab 'a64_segment 'sxc_k_a64_segment))
		(theorem F sxc_k_x_elfExtent ((Xc Yc class)) #"Xc = Yc -> (x_elfExtent Xc <-> x_elfExtent Yc)" (cong tab 'x_elfExtent))
		(define tab (bkLc-lemma tab 'x_elfExtent 'sxc_k_x_elfExtent))
		(theorem F sxc_k_a64_elf ((Xc Yc class)) #"Xc = Yc -> (a64_elf Xc <-> a64_elf Yc)" (cong tab 'a64_elf))
		(define tab (bkLc-lemma tab 'a64_elf 'sxc_k_a64_elf))
		(theorem F sxc_startCong ((P Xc Yc class)) #"Xc = Yc -> (a64_start Xc P <-> a64_start Yc P)" (cong tab 'a64_start))
		# The image is only in the reach's `m = M`
		(theorem F sxc_reachCong ((Xc Yc class) (p r tr n w set)) #"Xc = Yc -> (p4c_reach Xc p r tr n w <-> p4c_reach Yc p r tr n w)"
			(with-dummies (aux1 aux2) '(exeqd (exeqd (aneqd (aneqd (sem_ceqd sem_ceqidd Lid) biidd) biidd)))))
		(theorem F sxc_runCong ((Xc Yc class) (p r tr bit set)) #"Xc = Yc -> (p4c_run Xc p r tr bit <-> p4c_run Yc p r tr bit)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) '(exeqd (exeqd (exeqd (exeqd (exeqd (exeqd (aneqd (aneqd sxc_reachCong biidd) biidd)))))))))
		(theorem F pub sxc_e2e ((C wff) (IMG M Args B K class) (p r tr bit set) (bound k set)
				(hc #"C") (hb #"C -> IMG = p4c_image (r34_blocks M) (r34_data M Args B K)")
				(hp #"(ws_valid M /\ fg_room M B (r34_depth M)) /\ (fg_stk (ws_params (fe_fn M mz)) Args /\ (paLT K u20 /\ paLT (x_addr (p4_extent (p4c_total (r34_blocks M)) (r34_data M Args B K))) u80000000))"))
			#"a64_start IMG p -> x_state IMG p r -> p4c_run IMG p r tr bit -> zEmpty tr /\ ((bit = mz /\ E. k fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args))"
			(let ((e '(ax_mp hc hb))
					(main '(ax_mp (ax_mp hp (Lsyl anr (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl (Lsyl anr anr))) (ax_mp (ax_mp hp (Lsyl anl anr))
						(ax_mp (ax_mp hp (Lsyl anr anl)) (ax_mp (ax_mp hp (Lsyl anl anl)) (!! r34_e2e k))))))))
				`(exp (exp (bkS_Tsyl3 ,main
					(mpbid (La1i (ax_mp ,e sxc_startCong)) anll) (mpbid (La1i (ax_mp ,e bkK_k_x_state_0)) anlr) (mpbid (La1i (ax_mp ,e sxc_runCong)) anr))))))))
