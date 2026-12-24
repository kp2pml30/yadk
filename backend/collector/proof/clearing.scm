# The loop that clears the old half keeps its invariant
(define-library (backend collector proof clearing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all)
		(prefix (only (backend collector proof both) F) backend/collector/proof/both:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/clearing"))
		(import-unit F backend/collector/proof/both:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define zero `(La1i ,(bkM-nat 0)))
		(define (note p body) `(Lmpd ,p (exp ,body)))
		(define (uses names p body) `(Lmpd ,p ,(elim names body)))

		# --Tuples
		(define clearing #"cgm_clearing M W L C A I O P T G E")
		(theorem F cgv_clearC ((M W L C A I O P T G E K class) (u x n set)) #"n = K -> (cgm_clearAt M W L C A I O P T G E u x n <-> cgm_clearAt M W L C A I O P T G E u x K)" (proof (by congr)))
		(theorem F cgv_clearTuple ((M W L C A I O P T G E K class) (u x set) (bound n set) (hK #"xSet K")) (str "pr u (pr x K) e. " clearing #" -> cgm_clearAt M W L C A I O P T G E u x K")
			`(Lsyl (!! eex n (imp (bi1d cgv_clearC))) (bi1i (!! cgm_clearIn n hK))))
		(theorem F cgv_clearBack ((M W L C A I O P T G E class) (u x n set) (bound m set)) (str "cgm_clearAt M W L C A I O P T G E u x n -> pr u (pr x n) e. " clearing)
			`(Lsyl (bi2i (!! cgm_clearIn m ,V)) (!! xPut m ,V (iand anr (mpbird (Lsyl cgv_clearC anr) anl)))))
		(theorem F cgv_movedE ((M W L C A I O P T G E u w class) (bound k set))
			#"cgm_moved M W L C A I O P T G E u w -> cgm_both M W O P T E mz mz u w /\ (cgc_rest w L C A I T G /\ E. k (obl_space w G k /\ pAdd G k = E))" 'Lid)
		(theorem F cgv_blankE ((O P w x n class) (bound j l set))
			#"cgm_blank O P w x n -> E. j (obl_space w O j /\ pAdd O j = x) /\ (pAdd x (pMul u8 n) = P /\ E. l (mem_raw_readable w O l /\ pAdd O l = P))" 'Lid)
		(theorem F cgv_blankI ((O P w x n class) (bound j l set))
			#"E. j (obl_space w O j /\ pAdd O j = x) /\ (pAdd x (pMul u8 n) = P /\ E. l (mem_raw_readable w O l /\ pAdd O l = P)) -> cgm_blank O P w x n" 'Lid)

		# --The addresses
		(theorem F cgv_clearNum ((O J N X P class))
			#"(((pNat O /\ pNat J) /\ pNat N) /\ (pNat X /\ pNat P)) /\ ((pAdd O J = X /\ pAdd X (pMul u8 (ms N)) = P) /\ ~ paLT u800000000000 P) -> ((~ X = P /\ (~ paLT X O /\ ~ paLT P (pAdd X u8))) /\ (pAdd (pAdd X u8) (pMul u8 N) = P /\ (pAdd O (pAdd J u8) = pAdd X u8 /\ paLT (pAdd X u8) u1000000000000)))"
			(proof (by lia :cert (((lt ((1 1))) (((0 1)) ((1 1)))) (((1 1)) (((0 1)) ((1 1) (2 1))))))))
		(theorem F cgv_past ((X O E G class)) #"((pNat X /\ pNat O) /\ (pNat E /\ pNat G)) /\ ((~ paLT X O /\ ~ paLT O E) /\ ~ paLT E G) -> ~ paLT X G /\ ~ paLT X E" (proof (by lia :cert (((2 1) (1 1) (0 1)) ((1 1) (0 1))))))
		(theorem F cgv_under ((X P T G class)) #"((pNat X /\ pNat P) /\ (pNat T /\ pNat G)) /\ ((~ paLT P (pAdd X u8) /\ ~ paLT T P) /\ ~ paLT G T) -> ~ paLT T (pAdd X u8) /\ ~ paLT G (pAdd X u8)" (proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1) (2 1))))))
		# a word of the old half is outside of the objects and of what is free behind them
		(theorem F cgv_apart ((X O P T E G class))
			(str #"((pNat X /\ (pNat O /\ pNat P)) /\ ((pNat T /\ pNat E) /\ pNat G)) /\ (((~ paLT O E \/ ~ paLT T P) /\ (~ paLT X O /\ ~ paLT P (pAdd X u8))) /\ (~ paLT G T /\ ~ paLT E G)) -> "
				#"cgc_off X u8 T G /\ cgc_off X u8 G E")
			(let* ((nat (λ path (apply pth (append '(anl anl) path)))) (at-x (λ (s) (pth '(Lsyl anr anl) 'anl 'anr s))) (at-g (λ (s) (pth '(Lsyl anr anl) 'anr s))))
				`(Lmpd (Lsyl anl (Lsyl anl anr)) (eord
					(exp (Lsyl (anim orl orl) (Lsyl cgv_past (iand (iand (iand ,(nat 'anl 'anl) ,(nat 'anl 'anr 'anl)) (iand ,(nat 'anr 'anl 'anr) ,(nat 'anr 'anr))) (iand (iand ,(at-x 'anl) anr) ,(at-g 'anr))))))
					(exp (Lsyl (anim orr orr) (Lsyl cgv_under (iand (iand (iand ,(nat 'anl 'anl) ,(nat 'anl 'anr 'anr)) (iand ,(nat 'anr 'anl 'anl) ,(nat 'anr 'anr))) (iand (iand ,(at-x 'anr) anr) ,(at-g 'anl))))))))))

		# --A round
		(theorem F cgv_spaceC ((U Q J K class)) #"J = K -> (obl_space U Q J <-> obl_space U Q K)" (proof (by congr)))
		(theorem F cgv_storeC ((U Q R K X U2 class)) #"Q = R -> (mem_raw_storeRel U Q K X U2 <-> mem_raw_storeRel U R K X U2)" (proof (by congr)))
		(theorem F cgv_bits0 () #"yb_bits u40 mz" `(ax_mp (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 48))) obl_bits48))
		(define given #"(cgm_sides B O P T E /\ (pNat G /\ ~ paLT G T)) /\ (pNat n /\ cgm_clearAt M W L C A I O P T G E u x (ms n))")
		(define steps #"E. v E. z ((mem_raw_storeRel u x u8 mz v /\ cgr_sum x u8 z) /\ cgm_clearAt M W L C A I O P T G E v z n)")
		# folded, so that its names can be those of the proof
		(def F local cgv_clearNext ((M W L C A I O P T G E u x n class) (dummy v z set)) wff steps)
		(theorem F cgv_clearNextE ((M W L C A I O P T G E u x n class) (bound v z set)) (str "cgv_clearNext M W L C A I O P T G E u x n -> " steps) 'Lid)
		(theorem F cgv_clearNextI ((M W L C A I O P T G E u x n class) (bound v z set)) (str steps " -> cgv_clearNext M W L C A I O P T G E u x n") 'Lid)
		(define next #"~ x = P /\ cgv_clearNext M W L C A I O P T G E u x n")
		# 1 has the store w, 2 what is 0 in it up to x, 3 what can be read, 4 the numbers, 5 and 6 the 2 stores, 7 the next address z and 8 the length q
		(theorem F cgv_clearRound ((M W L C A I B O P T G E class) (u x n set) (bound w j l k t v z q set)) (str given " -> " next)
			(let*
				((side (λ (d . path) (apply pth (append (list (up d) 'anl 'anl) path)))) (nat-o (λ (d) (side d 'anl 'anl 'anr 'anl))) (nat-p (λ (d) (side d 'anl 'anl 'anr 'anr)))
					(nat-g (λ (d) (pth (up d) 'anl 'anr 'anl))) (moved (λ (d) `(Lsyl (!! cgv_movedE k) ,(fst (at d 1))))) (blank (λ (d) `(Lsyl (!! cgv_blankE j l) ,(snd (at d 1)))))
					(eq (λ (d) (snd (at d 2)))) (nat-j (λ (d) (pth (at d 2) 'anl 'anl 'anr))) (nat-x (λ (d) `(mpbid (Lsyl obl_natC ,(eq d)) (sylc pAddNat ,(nat-o d) ,(nat-j d)))))
					(num (λ (d . path) (apply pth (cons (at d 4) path)))) (free (λ (d) (pth (moved d) 'anr 'anr))) (z-is (snd (at 8 7))) (q-is (snd (at 8 8)))
					(read (λ (d) (mps 'cgm_readIn `(iand ,(fst (at d 3)) (iand ,(nat-o d) (Lsyl bytes_nat ,(fst (at d 3)))))
						`(iand (iand ,(nat-x d) ,eight) (iand ,(num d 'anl 'anr 'anl) (mpbird (noteqd ,(congr 'congr_paLT (snd (at d 3)) same)) ,(num d 'anl 'anr 'anr)))))))
					(off (λ (d) `(Lsyl cgv_apart (iand (iand (iand ,(nat-x d) ,(side d 'anl 'anl 'anr)) (iand ,(side d 'anl 'anr) ,(nat-g d)))
						(iand (iand ,(side d 'anr 'anl 'anl) ,(num d 'anl 'anr)) (iand ,(pth (up d) 'anl 'anr 'anr) (Lsyl anr (Lsyl (!! cgm_free k) ,(free d))))))))))
				(uses '(w) '(Lsyl anr anr) (uses '(j) (fst (blank 1)) (uses '(l) (pth (blank 2) 'anr 'anr)
					(note `(Lsyl cgv_clearNum (iand (iand (iand (iand ,(nat-o 3) ,(nat-j 3)) ,(pth (up 3) 'anr 'anl)) (iand ,(nat-x 3) ,(nat-p 3))) (iand (iand ,(eq 3) ,(pth (blank 3) 'anr 'anl)) ,(side 3 'anr 'anr 'anl))))
						(uses '(t) (mps '(!! cgm_storeSome t) `(iand ,(nat-x 4) ,(read 4)) '(La1i cgv_bits0))
							(uses '(v) (mps '(!! cgm_bothStore v) (fst (moved 5))
									`(iand (iand (iand ,(side 5 'anl 'anl 'anr) ,(side 5 'anl 'anr)) (iand ,zero ,zero)) (iand ,(nat-x 5) (orrd (orld ,(num 5 'anl 'anr))))) 'anr)
								`(iand ,(num 6 'anl 'anl) (!! opsUseNat z (sylc pAddNat ,(nat-x 6) ,eight) (!! opsUseNat q (sylc pAddNat ,(nat-j 7) ,eight) (Lsyl (!! cgv_clearNextI v z) ,(ex '(v z)
									`(iand
										(iand ,(fst (at 8 6)) (iand (opsSym ,z-is) (Lsyl obl_bits48 (iand (mpbird (Lsyl obl_natC ,z-is) (sylc pAddNat ,(nat-x 8) ,eight))
											(mpbird ,(congr 'congr_paLT z-is same) ,(num 8 'anr 'anr 'anr))))))
										(Lsyl (!! iex t) (iand
											(iand ,(snd (at 8 6)) (iand ,(mps 'cgc_restStore (pth (moved 8) 'anr 'anl) `(iand (iand ,(nat-x 8) (iand ,(side 8 'anl 'anr 'anl) ,(nat-g 8))) ,(fst (off 8))) (at 8 5))
												,(mps '(!! cgw_freeKeep k) `(iand ,(nat-x 8) (iand ,(at 8 5) (orrd ,(snd (off 8))))) (free 8))))
											(Lsyl (!! cgv_blankI q l) (iand
												(Lsyl (!! iex q) (iand
													(mpbird (Lsyl cgv_spaceC ,q-is) ,(mps 'cgc_zeroNext (fst (at 8 2)) `(mpbird (Lsyl cgv_storeC ,(eq 8)) ,(at 8 5))))
													(mEqTrd ,(congr 'congr_pAdd same q-is) (mEqTrd ,(num 8 'anr 'anr 'anl) (opsSym ,z-is)))))
												(iand (mEqTrd ,(congr 'congr_pAdd z-is same) ,(num 8 'anr 'anl))
													(Lsyl (!! iex l) (iand ,(mps 'abp_readKeep (nat-x 8) (at 8 5) (fst (at 8 3))) ,(snd (at 8 3)))))))))))))))))))))))
		(theorem F cgv_clearTurns ((M W L C A I B O P T G E class) (bound u x n v z w j l k t q m set)) (str #"cgm_sides B O P T E /\ (pNat G /\ ~ paLT G T) -> A. u A. x A. n (pNat n /\ pr u (pr x (ms n)) e. " clearing
				#" -> ~ x = P /\ E. v E. z ((mem_raw_storeRel u x u8 mz v /\ cgr_sum x u8 z) /\ pr v (pr z n) e. " clearing "))")
			(all '(u x n) `(exp (Lsyl (anim2 (Lsyl (!! eximi v (!! eximi z (anim2 (!! cgv_clearBack m)))) (!! cgv_clearNextE v z))) (Lsyl (!! cgv_clearRound w j l k t v z q) (iand anl (iand (Lsyl anl anr) (Lsyl (!! cgv_clearTuple m (obl_msSetC ,V)) (Lsyl anr anr)))))))))
		(theorem F pub cgm_clearTurns ((M W L C A I B O P T G E class))
			#"cgm_sides B O P T E /\ (pNat G /\ ~ paLT G T) -> cgr_clearTurns P (cgm_clearing M W L C A I O P T G E)" (named 'cgv_clearTurns))

		# --No word is left
		(theorem F cgv_clearEnd ((X P class)) #"pNat X /\ pAdd X (pMul u8 mz) = P -> X = P" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_blankNat ((O P w x n class) (bound j l set)) #"cgm_blank O P w x n -> pNat x"
			(uses '(j) '(Lsyl anl (!! cgv_blankE j l)) `(mpbid (Lsyl obl_natC ,(snd (at 1 1))) (sylc pAddNat ,(pth (at 1 1) 'anl 'anl 'anl) ,(pth (at 1 1) 'anl 'anl 'anr)))))
		(theorem F cgv_blankDone ((O P w x class) (bound j l set)) #"cgm_blank O P w x mz -> x = P /\ E. l (obl_space w O l /\ pAdd O l = P)"
			(note `(Lsyl cgv_clearEnd (iand (!! cgv_blankNat j l) ,(pth '(!! cgv_blankE j l) 'anr 'anl)))
				`(iand anr (Lmpd (Lsyl anl (Lsyl (!! cgv_blankE l j) anl)) (!! eximd l (exp (iand (Lsyl anl anr) (mEqTrd (Lsyl anr anr) (Lsyl anr anl)))))))))
		(theorem F cgv_clearDone ((M W L C A I O P T G E u x class) (bound w j l set))
			#"cgm_clearAt M W L C A I O P T G E u x mz -> x = P /\ E. w (cgm_moved M W L C A I O P T G E u w /\ E. l (obl_space w O l /\ pAdd O l = P))"
			'(iand (!! eex w (Lsyl anl (Lsyl (!! cgv_blankDone j l) anr))) (!! eximi w (anim2 (Lsyl anr (!! cgv_blankDone j l))))))
		(theorem F pub cgm_clearDone ((M W L C A I O P T G E class) (u x set) (bound w l set))
			#"pr u (pr x mz) e. cgm_clearing M W L C A I O P T G E -> x = P /\ E. w (cgm_moved M W L C A I O P T G E u w /\ E. l (obl_space w O l /\ pAdd O l = P))"
			(named `(Lsyl cgv_clearDone (cgv_clearTuple ,(num 0)))))
))
