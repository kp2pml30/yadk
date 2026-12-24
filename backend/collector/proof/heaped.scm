# The places that are held are the heap of the objects
(define-library (backend collector proof heaped)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof housed) F) backend/collector/proof/housed:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/heaped"))
		(import-unit F backend/collector/proof/housed:F)
		(define str string-append)
		(def F cgd_void ((I class) (dummy o k r b s d set)) wff #"A. o A. k A. r A. b A. s A. d (yo_has I o k r b s d -> o = mz -> d = mz)")
		(theorem F cgd_voidAt ((I class) (bound o k r b s d set)) #"cgd_void I -> yo_has I o k r b s d -> o = mz -> d = mz" (inst '(o k r b s d)))

		# --What each part needs
		(define kept #"((cgc_olds Y L A I cgc_none /\ cgc_apart I T G) /\ (pNat T /\ pNat G))")
		(define base #"((cgc_rest Y L C A I T G /\ obl_space Y G N) /\ (cgd_void I /\ pNat T))")
		(define part "(cgd_part Y (cgd_held I G N))")
		(define facts '(Lsyl anl anll))
		(theorem F cgd_keptOf ((Y L C A I T G N class)) (str base " -> " kept)
			(named `(iand (iand ,(pth 'anl 'anl 'anr) (Lsyl cgi_apart ,facts)) (iand (Lsyl anr anr) ,(pth 'anl 'anr 'anl 'anl)))))
		(theorem F cgd_soundOf ((Y L C A I T G N class)) (str base " -> cgc_sound I") (named `(Lsyl cgi_sound ,facts)))
		(theorem F cgd_addrsOf ((Y L C A I T G N class)) (str base " -> cgc_addrs I A") (named `(Lsyl cgi_addrs ,facts)))
		(define (olds d) `(Lsyl anl (Lsyl anl (Lsyl cgd_keptOf ,(up d)))))

		# --1 object
		(theorem F cgd_bodyIn ((Y L A I G N class) (bound v r b s d u n i x q y j set))
			(str "cgc_obj I v r b s d -> obl_body Y L A v r b s d -> obl_body " part " L A v r b s d")
			(let* ((reg (λ (d) (fst (at (+ d 1) 1)))) (holds (λ (d) (snd (at (+ d 1) 1)))) (body (λ (d) `(Lsyl anr ,(up (+ d 1)))))
					(own (λ (d) `(iand (Lsyl anl ,(up (+ d 1))) ,(reg d)))) (slots (λ (d) `(Lsyl (!! cgd_slotsHeld v r b s d u n j) ,(own d))))
					(octets (λ (d) `(Lsyl (!! cgd_octetsHeld v r b s d u n j) ,(own d)))) (slice (λ (in) `(Lsyl cgd_partSlice ,in))))
				`(exp (Lmpd (Lsyl anl anr) ,(elim '(u n) `(iand
					,(put-names '() `((u1 ,V) (n1 ,V)) (λ (lf eq) (lf '(and (obl_region v r b u1 n1) (obl_holds (cgd_part Y (cgd_held I G N)) v r b u1))
						`(iand ,(reg 0) (iand ,(mps 'cga_sameRead (slice (slots 0)) (fst (holds 0))) ,(mps 'cga_sameRead (slice (octets 0)) (snd (holds 0))))))))
					(iand
						,(all '(i x q) `(exp (exp (exp (Lmpd
							,(mps '(!! obl_slotsAt i x q y) (pth (body 3) 'anr 'anl) (at 4 2) (at 4 3) 'anr)
							(!! eximd y (anim2d ,(mps 'cga_sameWord (slice `(Lsyl (!! cgd_withinIn j) (iand ,(slots 3)
								(iand ,(mps 'cga_slotIn_ (reg 3) `(iand anr ,(at 4 2))) (Lsyl cga_slotsNat ,(reg 3))))))))))))))
						(mEqTrd ,(slice (octets 0)) ,(pth (body 0) 'anr 'anr)))))))))
		(theorem F cgd_offFree ((Y L A I T G N class) (bound v r b s d set)) (str kept #" /\ cgc_obj I v r b s d -> obl_off v r b G N")
			(named (all '(u n) `(exp (orld (Lsyl anr (Lsyl (!! cgd_objIn v r b s d u n q m h j) (iand ,(fst (up 1)) (iand ,(snd (up 1)) anr)))))))))
		(theorem F cgd_placedI ((W L A P N R B S D class) (o set) (bound v set))
			#"E. v (pr o v e. A /\ (obl_body W L A v R B S D /\ obl_off v R B P N)) -> obl_placed W L A P N o R B S D" 'Lid)
		(theorem F cgd_addrI ((I A class) (bound o w e set)) #"cgc_addrs I A -> o = w /\ E. e pr o e e. I -> pr o w e. A"
			(named `(Lsyl Lbi2 (Lsyl ,(inst '(o w)) anr))))
		(theorem F cgd_cellIn ((Y L C A I T G N class) (bound o k r b s d v e set)) (str base #" /\ yo_has I o k r b s d -> obl_cell " part " L A G N o r b s d")
			(let ((has '(Lsyl anr anl)) (obj '(Lsyl cgs_objI (iand anr (Lsyl anr anl)))))
				(named `(casesd
					(exp (orld (iand anr (iand
						(Lmpd anr (Lsyl Lbi1 (Lsyl anr ,(mps '(!! cgc_soundAt o) `(Lsyl cgd_soundOf ,(up 2)) has))))
						,(mps '(!! cgd_voidAt o k r b s d) `(Lsyl anl (Lsyl anr ,(up 2))) has 'anr)))))
					(exp (orrd (iand anr (Lsyl (!! cgd_placedI v) ,(put-names '() `((v ,V)) (λ (lf eq) `(iand
						,(mps '(!! cgd_addrI o v e) `(Lsyl cgd_addrsOf ,(up 3)) `(iand (opsSym ,(eq 'v #f))
							(!! xPut e ,(pS V V V V V) (sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl ,has ,(up 2))))))
						,(lf '(and (obl_body (cgd_part Y (cgd_held I G N)) L A v r b s d) (obl_off v r b G N)) `(iand
							,(mps '(!! cgd_bodyIn o r b s d u n i x q y j) obj (fst (mps '(!! cgi_oldAt o r b s d h n) (olds 2) obj)))
							(Lsyl (!! cgd_offFree o r b s d) (iand (Lsyl cgd_keptOf ,(up 2)) ,obj)))))))))))))))

		# --All of them
		(theorem F cgd_nameLow_ ((V R B U N G class)) #"(obl_region V R B U N /\ pNat G) /\ ~ paLT G (pAdd U N) -> ~ paLT G V" (proof (by lia :cert ((2 1) (1 -1)))))
		(theorem F cgd_freshIn ((Y L C A I T G N class) (bound o e r b s d u n q m h j set)) (str base " -> obl_fresh I G")
			(let ((nat-g (λ (d) `(Lsyl anr (Lsyl anr (Lsyl cgd_keptOf ,(up d)))))))
				(all '(o e) `(exp (casesd
					(exp (mpbird (noteqd (Lsyl ordLtCongR anr)) (Lsyl ordZeroLeast ,(nat-g 2))))
					(exp (Lmpd ,(mps '(!! cgs_objOf o e r b s d) `(Lsyl cgd_soundOf ,(up 2)) `(iand ,(at 2 1) anr)) ,(elim '(r b s d)
						`(Lmpd (Lsyl (!! cgi_bodyRegion u n) (Lsyl anl ,(mps '(!! cgi_oldAt o r b s d h j) (olds 3) 'anr))) ,(elim '(u n)
							`(Lsyl cgd_nameLow_ (iand (iand anr ,(nat-g 4))
								(Lsyl anr (Lsyl (!! cgd_objIn o r b s d u n q m h j) (iand (Lsyl cgd_keptOf ,(up 4)) (iand ,(at 4 3) anr))))))))))))))))
		(theorem F cgd_zoneObj ((I class) (v r b set) (bound k s d set)) #"obl_sized I v r b -> ~ v = mz -> E. s E. d cgc_obj I v r b s d"
			'(!! eex k (Lcom12 (!! eximd s (!! eximd d (exp cgs_objI))))))
		(theorem F cgd_clearAt ((Y L A I T G class) (bound v r b s d u n w c f t e p l set))
			(str "((" kept #" /\ (cgc_obj I v r b s d /\ obl_region v r b u n)) /\ (cgc_obj I w c f t e /\ obl_region w c f p l)) /\ ~ v = w -> obl_clear u n p l")
			(named '(!! cgd_objsClear v r b s d u n w c f t e p l)))
		(theorem F cgd_zonesIn ((Y L A I T G class) (bound o v r b e w c f u n p m k s d t g x set)) (str kept #" /\ cgc_addrs I A -> obl_zones I A")
			(let* ((zone (λ (d i . path) (apply pth (cons (at d i) path)))) (sized (λ (d i names) (mps `(!! cgd_zoneObj ,@names) (zone d i 'anr 'anr) (zone d i 'anl))))
					(region (λ (i j o v) `(mpbird ,(congr 'congr_obl_region (fst (mps `(!! cga_addrSame ,o ,v x) `(Lsyl anr ,(up 7)) (zone 7 i 'anr 'anl))) same same same same) ,(at 7 j)))))
				(all '(o v r b e w c f) `(exp (exp (exp ,(all '(u n) `(exp ,(all '(p m) `(exp
					(Lmpd ,(sized 5 1 '(k s d)) ,(elim '(s d) `(Lmpd ,(sized 6 2 '(k t g)) ,(elim '(t g)
						`(Lsyl (!! cgd_clearAt o r b s d p m e c f t g u n)
							(iand (iand (iand (Lsyl anl ,(up 7)) (iand ,(at 7 6) ,(region 1 5 'o 'v))) (iand ,(at 7 7) ,(region 2 4 'e 'w))) ,(at 7 3)))))))))))))))))
		(theorem F cgd_addrNull ((I A class) (bound o w e set)) #"cgc_addrs I A -> pr mz mz e. A"
			(named `(!! opsUse o (La1i ,(num 0)) (!! opsUse w (La1i ,(num 0)) (sylc xElL (Lsyl congr_pr (iand ,(at 2 1) anr))
				,(mps '(!! cgd_addrI o w e) (up 2) `(iand (mEqTrd ,(at 2 1) (opsSym anr))
					(Lmpd ,(fst (up 2)) (!! eximd e (exp (sylc xElL (Lsyl xEq1 (opsSym ,(at 3 1))) anr)))))))))))
		(theorem F cgd_addrsIn ((I A class) (bound o v w e set)) #"cgc_addrs I A -> obl_addrs I A"
			(let ((own (λ (d v p) (mps `(!! cga_addrSame o ,v e) (up d) p))))
				`(iand (!! cgd_addrNull o w e) (iand
					,(all '(o v w) `(exp (exp (mEqTrd (opsSym ,(fst (own 2 'v (at 2 1)))) ,(fst (own 2 'w 'anr))))))
					,(all '(o v) `(exp ,(snd (own 1 'v 'anr))))))))
		(theorem F pub cgd_heapOf ((Y L C A I T G N class)) (str base " -> obl_heap " part " L A I G N")
			(named `(iand
				(iand ,(mps 'cga_sameSpace '(Lsyl cgd_partSlice (Lsyl (!! cgd_freeHeld o) (Lsyl anr (Lsyl anr cgd_keptOf)))) 'anlr)
					(iand (!! cgd_freshIn o e r b s d u n q m h j) ,(all '(o k r b s d) '(exp (!! cgd_cellIn o k r b s d v e)))))
				(iand (Lsyl (!! cgd_zonesIn o v r b e w c f u n p m k s d t g x) (iand cgd_keptOf cgd_addrsOf)) (Lsyl (!! cgd_addrsIn o v w e) cgd_addrsOf)))))
	))
