# The numbers of the start and the words of blocks
(define-library (backend collector proof roomy)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof output) both)
		(prefix (only (backend collector proof program) F) backend/collector/proof/program:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/roomy"))
		(import-unit F backend/collector/proof/program:F)
		(define str string-append)
		(define Z (num 0))
		(define (lit n) `(La1i ,(sxb-isnat n)))
		(define (room . path) (apply pth (cons 'sx_isRoomInv (cons 'anr path))))
		(define c-ty (room 'anl))
		(define s-ty (room 'anr 'anl))
		(define grow-ty (room 'anr 'anr 'anl))
		(define eight "(sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))")

		# -- The room

		(theorem F pub cgp_roomC ((R class)) "cgm_roomed R -> pNat (natv (sx_arg1 R)) /\\ paLT (natv (sx_arg1 R)) u800000000000"
			`(iand (Lsyl (Lsyl natvNat ,c-ty) anl) cgp_saneC))
		(theorem F cgp_ltL ((A B M class)) "A = B -> (paLT A M <-> paLT B M)" '(:steps (by congr)))
		(theorem F cgp_noEights ((S Q class)) "pNat S /\\ pNat Q -> pAdd (pMul Q u8) mz = S /\\ Q = mz -> ~ paLT mz S" (proof (by lia :cert ((0 -1) (1 8)))))
		(theorem F cgp_someEights ((S Q class)) "(pNat S /\\ pNat Q) /\\ (pAdd (pMul Q u8) mz = S /\\ paLT mz Q) -> ~ paLT S u8" (proof (by lia :cert ((1 8) (0 1)))))
		(theorem F cgp_sevenNo ((S Q class)) "(pNat S /\\ pNat Q) /\\ (pAdd (pMul Q u8) mz = S /\\ paLT mz S) -> ~ paLT S u8"
			`(casesd
				(exp (sylc absurd ,(mps 'cgp_noEights '(Lsyl anl anl) `(iand ,(pth (up 1) 'anr 'anl) anr)) ,(pth (up 1) 'anr 'anr)))
				(exp (Lsyl cgp_someEights (iand (Lsyl anl anl) (iand ,(pth (up 1) 'anr 'anl) (sylc ordNonzero ,(pth (up 1) 'anl 'anr) anr)))))))
		(theorem F cgp_remCg ((S M N A B class)) "M = N /\\ A = B -> (paRem S M A <-> paRem S N B)" '(:steps (by congr)))
		(theorem F cgp_eights ((S class) (bound q set)) "pNat S /\\ (paRem S u8 mz /\\ paLT mz S) -> ~ paLT S u8"
			`(Lmpd (Lsyl anr anrl) (!! opsElim q (exp (Lsyl cgp_sevenNo (iand (iand (Lsyl anl anl) (Lsyl indNatCv ,(fst 'anr))) (iand ,(snd 'anr) ,(pth 'anl 'anr 'anr))))))))
		(theorem F pub cgp_roomS ((R class)) (str "cgm_roomed R -> (pNat (natv (sx_arg2 R)) /\\ ~ paLT (natv (sx_arg2 R)) u8) /\\ paLT (natv (sx_arg2 R)) u400000000000")
			(let* ((c-ty `(Lsyl ,c-ty anl)) (s-ty `(Lsyl ,s-ty anl)) (lt (λ (x y) `(sylc nat_ltTy ,x ,y))) (s-nat `(Lsyl natvNat ,s-ty))
					(c-lt (lt c-ty (lit #x800000000000))) (s-gt (lt (lit 0) s-ty)) (s-lt (lt s-ty (lit #x400000000000)))
					(all (both `(sylc bool_andTy ,c-lt (sylc bool_andTy ,s-gt ,s-lt)) '(mEqTrd (opsSym (La1i cgp_saneIs)) anr)))
					(sizes (both s-gt (snd (both c-lt (fst all)))))
					(rest `(sylc nat_mod2kTy ,s-ty ,(lit 3)))
					(even `(mpbid (sylc sxa_eqV ,rest ,(lit 0)) ,(fst (both `(sylc nat_eqTy ,rest ,(lit 0)) (snd all)))))
					(rem `(mpbid (Lsyl cgp_remCg (iand (La1i (ax_mp tru obl_pow2of3)) (mEqTrd (Lsyl natvEq ,even) (La1i natv_Z)))) (sylc sxa_modV ,s-ty ,(lit 3))))
					(some `(mpbid (La1i (ax_mp natv_Z cgp_ltL)) (mpbid (sylc sxa_ltV ,(lit 0) ,s-ty) ,(fst sizes)))))
				(named `(iand (iand ,s-nat (Lsyl (!! cgp_eights q) (iand ,s-nat (iand ,rem ,some))))
					(mpbid (Lsyl cgp_ltR ,(sxb-natv #x400000000000)) (mpbid (sylc sxa_ltV ,s-ty ,(lit #x400000000000)) ,(snd sizes)))))))
		(theorem F cgp_double ((S class)) "pNat S -> Tb0 S = pMul u2 S" (proof (by lia)))
		(theorem F pub cgp_sizeIs ((R class)) "sx_isRoom R -> natv (nat_add cg_halves (nat_dbl (sx_arg2 R))) = pAdd u10000 (pMul u2 (natv (sx_arg2 R)))"
			`(mEqTrd (sylc sxa_addV (La1i cg_halvesTy) (Lsyl nat_dblTy ,s-ty)) (sylc pAddEq ,(sxb-natv 65536)
				(mEqTrd (Lsyl sxa_dblV ,s-ty) (Lsyl cgp_double (Lsyl natvNat ,s-ty))))))

		# -- The first free part

		(theorem F cgp_restIs ((A B D class)) "(pNat A /\\ pNat D) /\\ pAdd (ms A) D = B -> pAdd A (ms D) = B" (proof (by lia :cert ((0 1)))))
		(theorem F cgp_restOf ((A B class) (bound k d set)) "pNat A /\\ paLT A B -> E. k (pNat k /\\ pAdd A k = B)"
			`(Lmpd anr (!! opsElim d (exp (!! xPut k (obl_msSetC ,V) (iand (mpbird (Lsyl obl_natC anr) (Lsyl pSuccNat (Lsyl indNatCv ,(fst 'anlr))))
				(mEqTrd (Lsyl Taddeq2 anr) (Lsyl cgp_restIs (iand (iand ,(pth 'anl 'anl 'anl) (Lsyl indNatCv ,(fst 'anlr))) ,(snd 'anlr))))))))))
		(theorem F pub cgp_partGrow ((R class) (bound k set))
			(str "sx_isRoom R /\\ nat_lt (nat_add (sx_arg3 R) " eight ") (sx_arg2 R) = sx_True -> E. k (pNat k /\\ pAdd (pAdd (natv (sx_arg3 R)) u8) k = natv (sx_arg2 R))")
			(let* ((g-ty `(Lsyl ,grow-ty anl)) (s-ty `(Lsyl ,s-ty anl)) (sum `(mEqTrd (sylc sxa_addV ,g-ty ,(lit 8)) (sylc pAddEq ,same ,(sxb-natv 8)))))
				(named `(Lsyl (!! cgp_restOf k d1) (iand (sylc pAddNat (Lsyl natvNat ,g-ty) (La1i ,(bkM-nat 8)))
					(mpbid (Lsyl cgp_ltL ,sum) (mpbid (sylc sxa_ltV (sylc nat_addTy ,g-ty ,(lit 8)) ,s-ty) anr)))))))
		(theorem F cgp_noMore ((S B class)) "(pNat S /\\ pNat B) /\\ pAdd u8 B = S -> pAdd (pAdd B u8) mz = S" (proof (by lia :cert ((0 1)))))
		(theorem F pub cgp_partAll ((R class) (bound k set))
			(str "cgm_roomed R -> E. k (pNat k /\\ pAdd (pAdd (natv (nat_sub (sx_arg2 R) " eight ")) u8) k = natv (sx_arg2 R))")
			(let* ((s-ty `(Lsyl ,s-ty anl)) (v8 (sxb-natv 8)))
				(named `(!! xPut k ,Z (iand (mpbird (Lsyl obl_natC anr) (La1i pZeroNat)) (mEqTrd (Lsyl Taddeq2 anr) (Lsyl
					(Lsyl cgp_noMore (iand (iand (Lsyl natvNat ,s-ty) (Lsyl natvNat (sylc nat_subTy ,s-ty ,(lit 8))))
						(mEqTrd (sylc pAddEq (opsSym ,v8) ,same) ,(mps 'sxa_subV s-ty (lit 8) `(mpbird (noteqd (Lsyl cgp_ltR ,v8)) ,(pth 'cgp_roomS 'anl 'anr))))))
					anl)))))))

		# -- An error of `mmap`

		(define error-is
			"(((pNat R /\\ pNat E) /\\ (pNat D /\\ pNat Q)) /\\ pNat K) /\\ (((paLT E u1000 /\\ pAdd R E = u10000000000000000) /\\ (pAdd (ms E) D = K /\\ Q = ms D)) /\\ paLT K u1000000000000) -> ")
		(theorem F cgp_wrapSum ((R E D Q K class)) (str error-is "pAdd R K = pAdd u10000000000000000 Q") (proof (by lia :cert ((2 -1) (0 1) (1 -1)))))
		(theorem F cgp_wrapWord ((R E D Q K class)) (str error-is "paLT Q u10000000000000000") (proof (by lia :cert ((2 1) (1 1) (4 1)))))
		(theorem F cgp_wrapLess ((R E D Q K class)) (str error-is "paLT Q R") (proof (by lia :cert ((2 1) (1 1) (4 1) (0 -1)))))
		(theorem F cgp_belowSize ((E K class)) "pNat E /\\ pNat K -> paLT E u1000 -> ~ paLT K u10000 -> paLT E K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub cgp_errorWraps ((R K class) (bound q set))
			"linux_amd64_error R /\\ ((pNat K /\\ ~ paLT K u10000) /\\ paLT K u1000000000000) -> E. q ((pAdd R K = pAdd (pow2 u40) q /\\ yb_bits u40 q) /\\ paLT q R)"
			(let ((k-nat (λ (d) (pth (up d) 'anr 'anl 'anl))))
				(named `(Lmpd (Lsyl anr anl) (!! opsElim e (exp (Lmpd
					,(mps 'cgp_belowSize `(iand (word_belowNat (Lsyl anl anrl)) ,(k-nat 1)) '(Lsyl anr (Lsyl anl anrl)) (pth (up 1) 'anr 'anl 'anr))
					(!! opsElim d (exp (!! xPut q obl_msSet
						,(let* ((q-nat `(mpbird (Lsyl bNatCong anr) (Lsyl pSuccNat (Lsyl indNatCv ,(fst (at 3 2))))))
								(facts `(iand
									(iand (iand (iand ,(pth (up 3) 'anl 'anl) (word_belowNat ,(pth (at 3 1) 'anl 'anl))) (iand (Lsyl indNatCv ,(fst (at 3 2))) ,q-nat)) ,(k-nat 3))
									(iand (iand (iand ,(pth (at 3 1) 'anl 'anl 'anr) ,(snd (at 3 1))) (iand ,(snd (at 3 2)) anr)) ,(pth (up 3) 'anr 'anr)))))
							`(iand (iand (mEqTrd (Lsyl cgp_wrapSum ,facts) (La1i (ax_mp (ax_mp abp_pow64 Teqcom) Taddeq1)))
								(Lsyl obl_ltBits (iand ,q-nat (Lsyl cgp_wrapWord ,facts)))) (Lsyl cgp_wrapLess ,facts)))))))))))))

		# -- The words of blocks

		(define low "(yb_layout Z D /\\ yb_low C D) /\\ (pr mz k e. Z /\\ pNat C) -> ")
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(theorem F cgp_someC ((C W class)) "pNat W /\\ pNat C -> paLT W C -> paLT mz C" (proof (by lia :cert ((0 1)))))
		(theorem F cgp_lowAt ((C D class) (bound b w set)) "yb_low C D -> pr b w e. D -> ~ w = mz /\\ paLT w C" (inst '(b w)))
		(theorem F cgp_lowOf ((C D B W class) (hB "xSet B") (hW "xSet W")) "yb_low C D -> pr B W e. D -> ~ W = mz /\\ paLT W C"
			(named (of-names '((b hB) (w hW)) '(imp L (imp (wcel (pr b w) D) (and (not (= w (mz))) (paLT w C)))) '(!! cgp_lowAt b w))))
		(theorem F cgp_wordAt ((Z D class) (bound b d w set)) "yb_layout Z D -> pr b d e. Z -> E. w (pr b w e. D /\\ word_below word_mod64 w)"
			(named `(Lsyl ,(inst '(b d)) (Lsyl anl anl))))
		(theorem F cgp_wordOf ((Z D class) (d set) (bound w set)) "yb_layout Z D -> pr mz d e. Z -> E. w (pr mz w e. D /\\ word_below word_mod64 w)"
			(named (of-names `((b ,Z) (d1 ,V)) '(imp L (imp (wcel (pr b d1) P) (ex w (and (wcel (pr b w) D) WORD)))) '(!! cgp_wordAt b d1 w))))
		(theorem F cgp_someWord ((X D class) (p u set) (bound s b j set))
			(str "E. s E. b E. j ((sx_isList__OTy s /\\ p = pr (sxd_from1 (yod_ty s)) b) /\\ (pr b (pr (sxd_from1 (yod_ty s)) j) e. yod_prog X /\\ pr (ms b) u e. D))"
				" -> E. b pr (ms b) u e. D")
			'(!! eex s (!! eximi b (!! eex j anrr))))
		(theorem F cgp_wordCg ((D class) (u w set) (bound b set)) "u = w -> (E. b pr (ms b) u e. D <-> E. b pr (ms b) w e. D)" '(:steps (by congr)))
		(theorem F cgp_wordIn ((X D class) (k w set) (bound b set)) "pr k w e. obl_words X D -> E. b pr (ms b) w e. D"
			(named `(Lsyl (!! eex p (!! eex u (mpbid (Lsyl (!! cgp_wordCg b) anlr) (Lsyl (!! cgp_someWord s b j) anr)))) (!! xRelE p u ,V ,V))))
		(theorem F cgp_wordLow ((X C D class) (k w set)) "yb_low C D -> pr k w e. obl_words X D -> paLT w C"
			(named `(exp (Lmpd (Lsyl (!! cgp_wordIn b) anr) (!! opsElim b (exp ,(snd (mps `(cgp_lowOf obl_msSet ,V) 'anll 'anr))))))))
		(theorem F cgp_lowWords1 ((X Z C D class) (k set) (bound w set)) (str low "cgc_low (obl_words X D) obl_void C")
			(named `(iand
				(Lmpd ,(mps '(!! cgp_wordOf w) (pth 'anl 'anl) (pth 'anr 'anl)) (!! opsElim w (exp
					(sylc cgp_someC (iand (word_belowNat anrr) ,(pth (up 1) 'anr 'anr)) ,(snd (mps `(cgp_lowOf ,Z ,V) (pth (up 1) 'anl 'anr) 'anrl))))))
				(iand ,(all '(k1 w1) `(exp ,(mps 'cgp_wordLow(pth (up 1) 'anl 'anr) 'anr)))
					,(all '(o1 w1) `(exp (orld (Lsyl anl (Lsyl (obl_soleAt ,V ,V) anr)))))))))
		(theorem F pub cgp_lowWords ((X Z C D K class) (hK "xSet K")) "(yb_layout Z D /\\ yb_low C D) /\\ (pr mz K e. Z /\\ pNat C) -> cgc_low (obl_words X D) obl_void C"
			(named (of-names '((k hK)) '(imp (and L (and (wcel (pr (mz) k) P) N)) LOW) '(!! cgp_lowWords1 w))))
		))
