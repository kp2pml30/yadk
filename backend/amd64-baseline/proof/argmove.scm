# The arguments for registers that are in one: `bl_moves` has the moves for them
(define-library (backend amd64-baseline proof argmove)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof argzip) F) backend/amd64-baseline/proof/argzip:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/argmove"))
		(import-unit F backend/amd64-baseline/proof/argzip:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))

		# -- An argument that is in a register, and the register for it

		(define in-reg #"sx_head (bl_place Q x) = sym_pReg")
		(def F abj_regs ((L Q R K S class) (dummy x d u set)) class (s "relationClass x d (" in-reg " -> A. u (abl_has L Q R K x u -> x_reg S d = u))"))
		(theorem F abj_regsCg ((L Q R K S X Y D C class) (bound u set))
			#"X = Y /\ D = C -> ((sx_head (bl_place Q X) = sym_pReg -> A. u (abl_has L Q R K X u -> x_reg S D = u)) <-> (sx_head (bl_place Q Y) = sym_pReg -> A. u (abl_has L Q R K Y u -> x_reg S C = u)))"
			'(:steps (by congr)))
		(theorem F pub abj_regsIs ((L Q R K S class) (x d set) (bound u set)) (s "pr x d e. abj_regs L Q R K S <-> (" in-reg " -> A. u (abl_has L Q R K x u -> x_reg S d = u))")
			'(bitr3 xEdge (!! relationAt a b (exp (Lsyl (!! abj_regsCg u) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F abj_regsAt ((L Q R K S D class) (x set) (bound u set)) (s "(xSet D /\\ pr x D e. abj_regs L Q R K S) /\\ " in-reg " -> A. u (abl_has L Q R K x u -> x_reg S D = u)")
			`(Lmpd anr (!! opsUse d ,(pth 'anl 'anl) (mpbid (Lsyl (!! abj_regsCg u) (iand ,same anr))
				(Lsyl (bi1i (!! abj_regsIs u)) (mpbird (Lsyl abj_edge (iand ,same anr)) ,(pth 'anl 'anl 'anr)))))))
		(theorem F abj_regsI ((G wff) (L Q R K S D class) (x set) (bound u set) (hd #"G -> xSet D")
				(h #"(G /\ sx_head (bl_place Q x) = sym_pReg) /\ abl_has L Q R K x u -> x_reg S D = u")) #"G -> pr x D e. abj_regs L Q R K S"
			`(!! opsUse d hd (mpbid (Lsyl abj_edge (iand ,same anr)) (Lsyl (bi2i (!! abj_regsIs u)) (mpbird (Lsyl (!! abj_regsCg u) (iand ,same anr))
				(Lsyl (exp (!! ialda u h)) anl))))))

		# -- What the moves M for the arguments X to the registers D are: a parallel move from R to Z that touches nothing else

		(define (moved z m x d) (s "((abl_par R " z " " m " /\\ ~ paLT (natv (list_len " d ")) (natv (list_len " m "))) /\\ (A. n (abj_out n " d " -> sx_isList (abl_noTo n) " m ") /\\ abj_zip " x " " d " (abj_regs L Q R K " z ")))"))
		(def F abj_moved ((L Q R K Z M X D class) (dummy n set)) wff (moved "Z" "M" "X" "D"))
		(theorem F pub abj_movedIs ((L Q R K Z M X D class) (bound n set)) (s "abj_moved L Q R K Z M X D <-> " (moved "Z" "M" "X" "D")) 'biid)
		(theorem F abj_movedCg ((L Q R K Z M X D N Y E class)) #"(M = N /\ X = Y) /\ D = E -> (abj_moved L Q R K Z M X D <-> abj_moved L Q R K Z N Y E)" '(:steps (by congr)))
		(theorem F abj_movedOf ((L Q R K Z M X D Y N class)) #"Z = Y /\ M = N -> (abj_moved L Q R K Z M X D <-> abj_moved L Q R K Y N X D)" '(:steps (by congr)))
		(def F abj_movedAll ((L Q R K X class) (dummy d z set)) wff #"A. d (abj_frees d -> E. z abj_moved L Q R K z (bl_moves Q X d) X d)")
		(theorem F abj_movedAllCg ((L Q R K X Y class)) #"X = Y -> (abj_movedAll L Q R K X <-> abj_movedAll L Q R K Y)" '(:steps (by congr)))
		(theorem F abj_movedAllIs ((L Q R K X class) (bound d z set)) #"abj_movedAll L Q R K X <-> A. d (abj_frees d -> E. z abj_moved L Q R K z (bl_moves Q X d) X d)" 'biid)
		(theorem F abj_movedExCg ((L Q R K X D E class) (bound z set))
			#"D = E -> ((abj_frees D -> E. z abj_moved L Q R K z (bl_moves Q X D) X D) <-> (abj_frees E -> E. z abj_moved L Q R K z (bl_moves Q X E) X E))" '(:steps (by congr)))
		(theorem F pub abj_movedAt ((L Q R K X D class) (bound z set)) #"abj_movedAll L Q R K X /\ abj_frees D -> E. z abj_moved L Q R K z (bl_moves Q X D) X D"
			'(Lmpd anr (!! opsUse d (Lsyl sx_indSet (Lsyl anl anr)) (mpbid (Lsyl (!! abj_movedExCg z) anr) (Lsyl (!! eal d) (Lsyl (bi1i (!! abj_movedAllIs d z)) (Lsyl anl anl)))))))

		# no moves
		(theorem F abj_parNone ((R class)) #"abl_par R R sx_Nil" '(iani sx_isList_Nil (!! ax_gen i (La1i mEqId))))
		(theorem F abj_neverLess ((A B class)) #"pNat A /\ B = mz -> ~ paLT A B" (proof (by lia :cert ((0 1)))))
		(theorem F abj_movedNone ((L Q R K X D class)) #"(sx_isList sxt_Nat D /\ abj_zip X D (abj_regs L Q R K R)) -> abj_moved L Q R K R sx_Nil X D"
			`(Lsyl (bi2i (!! abj_movedIs n)) (iand
				(iand (La1i abj_parNone) (Lsyl abj_neverLess (iand (Lsyl natvNat (sylc list_lenTy anl (La1i sxt_NatSized))) ,(tr '(Lsyl natvEq (La1i (ax_mp sx_isList_Nil abl_lenNil))) '(La1i natv_Z)))))
				(iand (!! iald n (a1d (La1i sx_isList_Nil))) anr))))

		# -- 1 more argument x with the register d

		(define both #"((sx_isNat x /\ sx_isList sxt_Nat l) /\ (sx_isNat d /\ sx_isList sxt_Nat t))")
		(define full "(sx_Cons x l) (sx_Cons d t)")
		(theorem F abj_lenMs ((H T class)) #"sx_isNat H /\ sx_isList sxt_Nat T -> pNat (natv (list_len T)) /\ natv (list_len (sx_Cons H T)) = ms (natv (list_len T))"
			(let ((lT '(sylc list_lenTy anr (La1i sxt_NatSized))))
				`(iand (Lsyl natvNat ,lT) ,(tr '(Lsyl natvEq (Lsyl abj_lenCons (sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr))) `(Lsyl sxa_incV ,lT)))))
		(theorem F abj_lessLate ((A B C class)) #"((pNat A /\ C = ms A) /\ pNat B) /\ ~ paLT A B -> ~ paLT C B" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F abj_lessBoth ((A B C D class)) #"((pNat A /\ C = ms A) /\ (pNat B /\ D = ms B)) /\ ~ paLT A B -> ~ paLT C D" (proof (by lia :cert ((1 1) (2 1) (0 -1)))))
		(define (parts p) `(Lsyl (bi1i (!! abj_movedIs n)) ,p))
		(define moves-len '(Lsyl natvNat (sylc list_lenTy (Lsyl abl_moverTy (Lsyl abl_parList Lid)) (La1i sxt_MoveSized))))
		# no move for it
		(theorem F abj_moveSkip ((L Q R K Z M class) (x l d t set) (bound n set))
			(s "(" both " /\\ abj_moved L Q R K Z M l t) /\\ pr x (natv d) e. abj_regs L Q R K Z -> abj_moved L Q R K Z M " full)
			(let* ((old (parts (pth 'anl 'anr))) (typed (pth 'anl 'anl)))
				`(Lsyl (bi2i (!! abj_movedIs n)) (iand
					(iand ,(pth old 'anl 'anl) (Lsyl abj_lessLate (iand (iand (Lsyl abj_lenMs ,(snd typed)) (Lsyl ,moves-len ,(pth old 'anl 'anl))) ,(pth old 'anl 'anr))))
					(iand
						(!! iald n (exp (Lmpd (Lsyl anr (Lsyl abj_outCons (iand (iand (Lsyl ,(snd typed) anl) (La1i xSetS)) anr))) (Lsyl (!! eal n) (Lsyl ,(pth old 'anr 'anl) anl)))))
						(Lsyl abj_zipCons (iand ,typed (iand anr ,(pth old 'anr 'anr)))))))))
		(theorem F abj_outMoves ((L Q R K Z M X D class) (bound n set)) #"abj_moved L Q R K Z M X D /\ abj_out n D -> sx_isList (abl_noTo n) M /\ x_reg Z n = x_reg R n"
			(let ((no `(Lmpd anr (Lsyl (!! eal n) (Lsyl ,(pth (parts 'Lid) 'anr 'anl) anl)))))
				`(iand ,no (Lmpd ,no (Lsyl (!! eal n) (Lsyl anr (Lsyl ,(pth (parts 'Lid) 'anl 'anl) anl)))))))
		(theorem F abj_outMovesOf ((R Z M D A B class)) #"A = B -> ((abj_out A D -> sx_isList (abl_noTo A) M /\ x_reg Z A = x_reg R A) <-> (abj_out B D -> sx_isList (abl_noTo B) M /\ x_reg Z B = x_reg R B))" '(:steps (by congr)))
		(theorem F abj_outMovesAt ((L Q R K Z M X D N class)) #"abj_moved L Q R K Z M X D /\ (xSet N /\ abj_out N D) -> sx_isList (abl_noTo N) M /\ x_reg Z N = x_reg R N"
			`(Lmpd (Lsyl anr anr) (!! opsUse n (Lsyl anl anr) (mpbid (Lsyl abj_outMovesOf anr) (exp (Lsyl (!! abj_outMoves n)(iand ,(pth 'anl 'anl 'anl) anr)))))))
		# a move from the register b
		(theorem F abj_moveIs ((D B class)) #"sx_arg1 (sx_move D B) = D /\ sx_arg2 (sx_move D B) = B" '(iani sx_arg1Node sx_arg2Node))
		(theorem F abj_okOf ((R Z X A B D E class))
			#"A = D /\ B = E -> (((X e. sxt_Move /\ ((abl_num A /\ abl_num B) /\ (~ natv A = mz /\ ~ natv B = mz))) /\ (x_reg Z (natv A) = x_reg R (natv B) /\ x_word (x_reg R (natv B)))) <-> ((X e. sxt_Move /\ ((abl_num D /\ abl_num E) /\ (~ natv D = mz /\ ~ natv E = mz))) /\ (x_reg Z (natv D) = x_reg R (natv E) /\ x_word (x_reg R (natv E)))))"
			'(:steps (by congr)))
		(theorem F abj_moveOk ((R Z D B class)) #"(abl_home D /\ abl_home B) /\ (x_reg Z (natv D) = x_reg R (natv B) /\ x_word (x_reg R (natv B))) -> abl_moveOk R Z (sx_move D B)"
			(let ((d (pth 'anl 'anl)) (b (pth 'anl 'anr)))
				`(mpbird (La1i (ax_mp abj_moveIs abj_okOf)) (iand (iand (Lsyl sx_isMove_el (sylc sx_isMove_move ,(pth d 'anl 'anl) ,(pth b 'anl 'anl)))
					(iand (iand ,(pth d 'anl) ,(pth b 'anl)) (iand ,(pth d 'anr 'anl 'anl) ,(pth b 'anr 'anl 'anl)))) anr))))
		(theorem F abj_moverLate ((R Z S J V class) (x set)) #"x_movEffect S Z J V /\ (x e. abl_mover R S /\ x e. abl_noTo J) -> x e. abl_mover R Z"
			(let ((m '(Lsyl abl_moverIs (Lsyl anl anr))))
				`(sylc abl_moverI (Lsyl sx_elSet (Lsyl anl anr)) (iand ,(fst m) (iand
					,(tr `(Lsyl abl_movKeep (iand anl (iand (Lsyl natvNat ,(pth m 'anl 'anr 'anl 'anl 'anl)) (Lsyl abl_noToIs (Lsyl anr anr))))) (pth m 'anr 'anl)) ,(pth m 'anr 'anr))))))
		(theorem F abj_homeReg ((R D B U class)) #"D = B -> (abl_home D /\ x_reg R (natv D) = U <-> abl_home B /\ x_reg R (natv B) = U)" '(:steps (by congr)))
		(theorem F abj_regWord ((L Q R K X U B class)) #"abl_has L Q R K X U /\ bl_place Q X = sx_pReg B -> abl_home B /\ x_reg R (natv B) = U"
			`(mpbid (Lsyl abj_homeReg ,(tr '(Lsyl sxx_arg1Eq anr) '(La1i sx_arg1Node)))
				(Lsyl abl_heldReg (iand (Lsyl anr anl) ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))))))
		(theorem F abj_moveOne ((L Q R K Z S M B class) (x l d t set) (bound n u set))
			(s "((" both " /\\ (abj_moved L Q R K S M l t /\\ (abl_home d /\\ abj_out (natv d) t))) /\\ (x_movEffect S Z (natv d) (x_reg R (natv B)) /\\ (abl_home B /\\ x_word (x_reg R (natv B))))) /\\ bl_place Q x = sx_pReg B -> abj_moved L Q R K Z (sx_Cons (sx_move d B) M) " full)
			(let* ((g (up 1)) (typed (pth g 'anl 'anl)) (was (pth g 'anl 'anr 'anl)) (old (parts was)) (home (pth g 'anl 'anr 'anr 'anl)) (free (pth g 'anl 'anr 'anr 'anr)) (eff (pth g 'anr 'anl))
					(homeB (pth g 'anr 'anr 'anl)) (has `(Lsyl abl_movHas ,eff)) (clear `(Lsyl abj_outMovesAt (iand ,was (iand (La1i sxd_natvSet) ,free))))
					(list `(sylc sx_isList_Cons (sylc abl_moverI (sylc sx_move_set (La1i xSetS) (Lsyl sx_indSet ,(pth homeB 'anl 'anl))) (Lsyl abj_moveOk (iand (iand ,home ,homeB) (iand ,has ,(pth g 'anr 'anr 'anr)))))
						(Lmpd (iand (Lsyl abl_parList ,(pth old 'anl 'anl)) ,(fst clear)) (Lsyl (!! abl_listBoth m abj_moverLate) ,eff))))
					(kept (λ (ne) `(Lmpd ,ne (Lsyl (!! eal n) (Lsyl anr (Lsyl ,eff anl))))))
					(in (λ (p) `(Lsyl ,p anl))) (no '(Lsyl abl_listCons anr))
					(out `(Lsyl abj_outCons (iand (iand ,(in (snd typed)) (La1i xSetS)) anr))) (sides `(Lsyl (!! abj_outMoves n)(iand ,(in was) ,(snd out)))))
				`(Lsyl (bi2i (!! abj_movedIs n)) (iand
					(iand
						(iand ,list (!! ialda n ,(tr (kept `(mtd (mpbid (noteqd (Lsyl Teqeq1 (Lsyl natvEq (La1i sx_arg1Node)))) (Lsyl abl_noToIs ,(fst no))) (exp (opsSym anr))))
							`(Lmpd ,(snd no) (Lsyl (!! eal n) (Lsyl anr ,(in (pth old 'anl 'anl))))))))
						(Lsyl abj_lessBoth (iand (iand (Lsyl abj_lenMs ,(snd typed)) (Lsyl abl_lenMs (Lsyl abl_moverTy ,list))) ,(pth old 'anl 'anr))))
					(iand
						(!! ialda n (sylc sx_isList_Cons (sylc abl_noToI (sylc sx_move_set (La1i xSetS) (Lsyl sx_indSet ,(in (pth homeB 'anl 'anl))))
							(mpbird (noteqd (Lsyl Teqeq1 (Lsyl natvEq (La1i sx_arg1Node)))) (mtd ,(fst out) (exp (opsSym anr))))) ,(fst sides)))
						(Lsyl abj_zipCons (iand ,typed (iand
							(!! abj_regsI u (La1i sxd_natvSet) ,(tr `(Lsyl ,has ,(up 2)) `(Lsyl anr (Lsyl abj_regWord (iand anr (Lsyl anr ,(up 2)))))))
							(Lmpd ,(pth old 'anr 'anr) (!! abj_zipTo j y e (!! abj_regsI u (La1i xSetS)
								,(tr `(Lmpd (mtd (Lsyl abj_outNo (iand (Lsyl ,free ,(up 3)) ,(pth (up 2) 'anr 'anl 'anl 'anl)))
											(exp (mpbid (Lsyl abj_edge (iand ,same anr)) ,(pth (up 3) 'anr 'anl 'anr 'anr))))
										(Lsyl (!! eal e) (Lsyl anr (Lsyl ,eff ,(up 3)))))
									`(Lmpd anr (Lsyl (!! eal u) (Lmpd (Lsyl anr anl) (Lsyl (bi1i (!! abj_regsIs u)) ,(pth (up 2) 'anr 'anr)))))))))))))))))

		# -- All arguments

		(define step (s "((((sx_isPlaces Q /\\ x ec. abj_arg L Q r K) /\\ sx_isList (abj_arg L Q r K) l) /\\ abj_frees (sx_Cons d t)) /\\ abj_moved L Q r K i (bl_moves Q l t) l t)"))
		(define ends (s "E. w abj_moved L Q r K w (bl_moves Q (sx_Cons x l) (sx_Cons d t)) " full))
		# the parts of the step, K layers below
		(define (c k . path) (apply pth (cons (up k) path)))
		(define (places-of k) (c k 'anl 'anl 'anl 'anl 'anl))
		(define (arg-of k) `(Lsyl (!! abj_argIs u) (Lsyl sx_elOf ,(c k 'anl 'anl 'anl 'anl 'anr))))
		(define (frees-of k) `(Lsyl abj_freesCons ,(c k 'anl 'anl 'anr)))
		(define (typed-of k) `(iand (iand ,(fst (fst (arg-of k))) (Lsyl abj_argsTy ,(c k 'anl 'anl 'anl 'anr))) (iand ,(pth (frees-of k) 'anl 'anl 'anl) ,(pth (frees-of k) 'anr 'anl))))
		(define (as-list p) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(fst p)) ,(snd p)))
		(define (code k eq . more) (apply mp* (append (list eq (as-list (fst (typed-of k))) (as-list (snd (typed-of k))) `(Lsyl sx_indSet ,(places-of k))) more)))
		(theorem F abj_exMoved ((L Q R K M X D N class) (i set) (bound z set)) #"M = N /\ abj_moved L Q R K i N X D -> E. z abj_moved L Q R K z M X D"
			'(!! xPut z xSetS (mpbird (Lsyl abj_movedOf (iand anr (Lsyl anl anl))) (Lsyl anr anl))))
		(define (skipped eq word)
			`(Lsyl (!! abj_exMoved w) (iand ,eq (Lsyl (!! abj_moveSkip n)(iand (iand ,(typed-of 0) (Lsyl anr anl)) (!! abj_regsI u (La1i sxd_natvSet) ,word))))))
		(theorem F abj_moveNot ((L Q K class) (r x l d t i set) (bound w u set)) (s step " /\\ ~ " in-reg " -> " ends)
			(skipped (code 0 'abj_movesNot 'anr) `(sylc absurd (Lsyl anr ,(up 2)) (Lsyl anr anl))))
		(define (is-same k) `(sylc sxa_eqV ,(c k 'anr 'anl 'anl) ,(pth (frees-of k) 'anl 'anl 'anl)))
		(theorem F abj_moveSame ((L Q K B class) (r x l d t i set) (bound w u set)) (s step " /\\ ((sx_isNat B /\\ bl_place Q x = sx_pReg B) /\\ nat_eq B d = sx_True) -> " ends)
			(skipped (code 0 'abj_movesSame (c 0 'anr 'anl 'anr) (c 0 'anr 'anr))
				(tr `(Lsyl anr (Lsyl abj_outMovesAt (iand ,(c 2 'anl 'anr) (iand (La1i sxd_natvSet) ,(pth (frees-of 2) 'anl 'anr)))))
					(sym `(Lsyl abl_regNo (mpbid ,(is-same 2) ,(c 2 'anr 'anr)))) `(Lsyl anr (Lsyl abj_regWord (iand anr ,(c 2 'anr 'anl 'anr)))))))
		(theorem F abj_moveReg ((L Q K B class) (r x l d t i set) (bound w u q set)) (s step " /\\ ((sx_isNat B /\\ bl_place Q x = sx_pReg B) /\\ nat_eq B d = sx_False) -> " ends)
			`(Lmpd (La1i (!! abp_movSet q xSetS sxd_natvSet abl_regSet)) (!! opsElim q (exp
				(Lmpd ,(snd (arg-of 1)) (!! opsElim u (exp ,(let ((reg `(Lsyl abj_regWord (iand anr ,(c 2 'anr 'anl 'anr)))))
					`(Lsyl (!! abj_exMoved w) (iand ,(code 2 'abj_movesReg (c 2 'anr 'anl 'anr) (c 2 'anr 'anr))
						(Lsyl (!! abj_moveOne n u) (iand (iand (iand ,(typed-of 2) (iand ,(c 2 'anl 'anr) (iand ,(pth (frees-of 2) 'anl 'anl 'anr) ,(pth (frees-of 2) 'anl 'anr))))
								(iand ,(at 2 1) (iand ,(fst reg) (mpbird (Lsyl abl_wordAt ,(snd reg)) (Lsyl anl anr)))))
							,(c 2 'anr 'anl 'anr)))))))))))))
		(theorem F abj_moveStep ((L Q K class) (r x l d t i set) (bound w u q set)) (s step " -> " ends)
			(let* ((nd (pth (frees-of 0) 'anl 'anl 'anl)) (eta `(Lsyl abl_regEta (iand (sylc bl_placeTy ,(places-of 0) ,(fst (fst (arg-of 0)))) anr)))
					(by (λ (thm) `(exp (Lsyl ,thm (iand ,(up 2) (iand (iand (Lsyl ,(snd eta) anl) (Lsyl ,(fst eta) anl)) anr)))))))
				`(casesd (exp (Lmpd (Lsyl sx_isBoolInv (sylc nat_eqTy ,(snd eta) ,nd)) (eord ,(by '(!! abj_moveSame w u)) ,(by '(!! abj_moveReg w u q))))) (exp (!! abj_moveNot w u)))))
		(theorem F abj_freesOf ((D E class)) #"D = E -> (abj_frees D <-> abj_frees E)" '(:steps (by congr)))
		(theorem F abj_movedOn ((L Q R K X D E class) (bound z set))
			#"D = E -> (E. z abj_moved L Q R K z (bl_moves Q X D) X D <-> E. z abj_moved L Q R K z (bl_moves Q X E) X E)" '(:steps (by congr)))
		(theorem F pub abj_movesDo((L Q K X class) (r set)) #"sx_isPlaces Q -> sx_isList (abj_arg L Q r K) X -> abj_movedAll L Q r K X"
			(let* ((args `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at 5 1)) ,(at 5 2))) (free `(mpbid (Lsyl abj_freesOf (Lsyl anr anr)) ,(at 5 4))))
				(by-list 'abj_movedAllCg
					`(Lsyl (bi2i (!! abj_movedAllIs d z)) (!! ialda d (Lsyl (!! abj_exMoved z) (iand
						,(mp* 'abj_movesNil '(La1i sx_isList_Nil) '(Lsyl sx_indSet anl) '(La1i xSetS)) (Lsyl abj_movedNone (iand (Lsyl anl anr) (La1i abj_zipNil)))))))
					`(Lsyl (bi2i (!! abj_movedAllIs d w)) (!! ialda d (Lmpd (Lsyl (!! abl_listCase a t) (Lsyl anl anr)) (eord
						(exp (mpbird (Lsyl (!! abj_movedOn w) anr) (Lsyl (!! abj_exMoved w) (iand
							(sylc abj_movesNone (Lsyl abj_argsTy ,args) (Lsyl sx_indSet ,(up 5)))
							(Lsyl abj_movedNone (iand (La1i sx_isList_Nil) (La1i abj_zipNone)))))))
						(!! opsElim a (!! opsElim t (exp (mpbird (Lsyl (!! abj_movedOn w) (Lsyl anr anr))
							(Lmpd (Lsyl (!! abj_movedAt z) (iand ,(ih 'abj_movedAllCg 5) (Lsyl anr (Lsyl abj_freesCons ,free))))
								(!! opsElim z (exp (Lsyl (!! abj_moveStep w u q) (iand (iand ,(up 4) (Lsyl ,free anl)) anr))))))))))))))))
))
