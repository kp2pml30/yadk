# The arguments for registers that are in none: `bl_loads`, behind the parallel move
(define-library (backend amd64-baseline proof argload)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof argmove) F) backend/amd64-baseline/proof/argmove:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/argload"))
		(import-unit F backend/amd64-baseline/proof/argmove:F)
		(define same '(La1i mEqId))
		(define new '(bi2i mSetEq))
		(define (s . xs) (string-concatenate xs))

		# -- The registers S and P are the same but for those of the list D

		(def F abj_kept ((D S P class) (dummy n set)) wff #"A. n (abj_out n D -> x_reg P n = x_reg S n)")
		(theorem F abj_keptIs ((D S P class) (bound n set)) "abj_kept D S P <-> A. n (abj_out n D -> x_reg P n = x_reg S n)" 'biid)
		(theorem F abj_keptOf ((D S P A B class)) "A = B -> ((abj_out A D -> x_reg P A = x_reg S A) <-> (abj_out B D -> x_reg P B = x_reg S B))" '(:steps (by congr)))
		(theorem F pub abj_keptAt ((D S P N class)) #"abj_kept D S P /\ (xSet N /\ abj_out N D) -> x_reg P N = x_reg S N"
			`(Lmpd (Lsyl anr anr) (!! opsUse n (Lsyl anl anr) (mpbid (Lsyl abj_keptOf anr) (Lsyl (!! eal n) (Lsyl (bi1i (!! abj_keptIs n)) ,(pth 'anl 'anl)))))))
		(theorem F pub abj_keptSame ((D S class)) "abj_kept D S S" '(!! ax_gen n (La1i mEqId)))

		# -- What the code J behind the loads may count on, from the registers S and the memory H

		(define ps "N C V E L T J Q R K")
		(define (ended x d a h q) (s "(abj_kept " d " " a " " q " /\\ abj_zip " x " " d " (abj_puts L Q R K " q ") -> abl_does N C V E L T J " q " " h ")"))
		(def F abj_loadEnd ((N C V E L T J Q R K X D S H class) (dummy q set)) wff (s "A. q " (ended "X" "D" "S" "H" "q")))
		(theorem F abj_loadEndIs ((N C V E L T J Q R K X D S H class) (bound q set)) (s "abj_loadEnd " ps " X D S H <-> A. q " (ended "X" "D" "S" "H" "q")) 'biid)
		(theorem F abj_loadEndCg ((N C V E L T J Q R K X D S H A B class)) (s "A = B -> (" (ended "X" "D" "S" "H" "A") " <-> " (ended "X" "D" "S" "H" "B") ")") '(:steps (by congr)))
		(theorem F abj_loadEndAt ((N C V E L T J Q R K X D S H class) (q set)) (s "abj_loadEnd " ps " X D S H -> " (ended "X" "D" "S" "H" "q"))
			`(!! get a (bi1d (Lsyl abj_loadEndCg ,new))))
		(define (run x d a h) (s "((abl_cells u1000 K " h " /\\ abj_frees " d ") /\\ (abj_zip " x " " d " (abj_regs L Q R K " a ") /\\ abj_loadEnd " ps " " x " " d " " a " " h ")"
			" -> abl_does N C V E L T (bl_loads Q " x " " d " J) " a " " h ")"))
		(def F abj_loadAll ((N C V E L T J Q R K X H class) (dummy d s set)) wff (s "A. d A. s " (run "X" "d" "s" "H")))
		(theorem F abj_loadAllCg ((N C V E L T J Q R K X Y H class)) (s "X = Y -> (abj_loadAll " ps " X H <-> abj_loadAll " ps " Y H)") '(:steps (by congr)))
		(theorem F abj_loadRunCg ((N C V E L T J Q R K X H D I A B class)) (s "D = I /\\ A = B -> (" (run "X" "D" "A" "H") " <-> " (run "X" "I" "B" "H") ")") '(:steps (by congr)))
		(theorem F pub abj_loadsAt ((N C V E L T J Q R K X H D class) (s set)) (s "abj_loadAll " ps " X H /\\ ws_isSet D -> " (run "X" "D" "s" "H"))
			(let ((cg (λ (d a) `(Lsyl abj_loadRunCg (iand ,d ,a)))))
				`(!! opsUse j anr (mpbid ,(cg 'anr same) (Lsyl (Lsyl (!! get b (bi1d ,(cg same new))) (!! get i (bi1d (!! aleqd b ,(cg new same))))) ,(pth 'anl 'anl))))))

		(theorem F abj_putOf ((L Q R K S X D C U W class)) "D = C /\\ U = W -> ((abl_has L Q R K X U -> x_reg S D = U) <-> (abl_has L Q R K X W -> x_reg S C = W))" '(:steps (by congr)))
		(theorem F abj_sideEq ((S P A B class)) "A = B -> (x_reg P A = x_reg S A <-> x_reg P B = x_reg S B)" '(:steps (by congr)))
		(theorem F abj_putsAt ((L Q R K S D U class) (x set)) #"(xSet D /\ pr x D e. abj_puts L Q R K S) /\ abl_has L Q R K x U -> x_reg S D = U"
			`(Lmpd anr (!! opsUse d ,(pth 'anl 'anl) (!! opsUse u (Lsyl abl_natSet (Lsyl ,(pth 'anr 'anl 'anl) anl))
				(mpbid (Lsyl abj_putOf (iand ,(at 2 1) anr)) (Lsyl (!! eal u) (Lsyl (bi1i (!! abj_putsIs u))
					(mpbird (Lsyl abj_edge (iand ,same ,(at 2 1))) ,(pth (up 2) 'anl 'anr)))))))))
		(theorem F abj_putsI ((G wff) (L Q R K S D class) (x set) (bound u set) (hd #"G -> xSet D") (h #"G /\ abl_has L Q R K x u -> x_reg S D = u"))
			#"G -> pr x D e. abj_puts L Q R K S"
			`(!! opsUse d hd (mpbid (Lsyl abj_edge (iand ,same anr)) (Lsyl (bi2i (!! abj_putsIs u)) (mpbird (Lsyl (!! abj_putsCg u) (iand ,same anr))
				(Lsyl (!! ialda u h) anl))))))

		# -- The registers S and P are the same but for that of the value N

		(def F local abj_one ((N S P class) (dummy n set)) wff #"A. n (~ n = N -> x_reg P n = x_reg S n)")
		(theorem F abj_oneIs ((N S P class) (bound n set)) "abj_one N S P <-> A. n (~ n = N -> x_reg P n = x_reg S n)" 'biid)
		(theorem F abj_oneAt ((N S P class) (n set)) "abj_one N S P -> ~ n = N -> x_reg P n = x_reg S n"
			'(!! get a (bi1d (imeqd (noteqd (Lsyl Teqeq1 (bi2i mSetEq))) (Lsyl abj_sideEq (bi2i mSetEq))))))
		(theorem F abj_oneSame ((N S class)) "abj_one N S S" '(!! ax_gen n (La1i mEqId)))

		# -- The argument x for the register d, and those behind it

		(define both #"((sx_isNat x /\ sx_isList sxt_Nat l) /\ (sx_isNat d /\ sx_isList sxt_Nat t))")
		(define full "(sx_Cons x l) (sx_Cons d t)")
		(define in-reg #"sx_head (bl_place Q x) = sym_pReg")
		(theorem F abj_notIn ((D T class) (j e set)) #"abj_out D T /\ (pNat j /\ pr j e e. sxd_nats T) -> ~ e = D"
			`(mtd (Lsyl abj_outNo (iand anl (Lsyl anl anr))) (exp (mpbid (Lsyl abj_edge (iand ,same anr)) ,(pth 'anl 'anr 'anr)))))
		(theorem F abj_regsLate ((L Q R K X T D S P class)) #"(abj_out D T /\ abj_one D S P) /\ abj_zip X T (abj_regs L Q R K S) -> abj_zip X T (abj_regs L Q R K P)"
			`(Lmpd anr (!! abj_zipTo j y e (!! abj_regsI u (La1i xSetS) ,(tr
				`(Lmpd (Lsyl abj_notIn (iand ,(pth (up 3) 'anl 'anl) (iand ,(pth (up 2) 'anr 'anl 'anl 'anl) ,(pth (up 2) 'anr 'anl 'anr 'anr)))) (Lsyl abj_oneAt ,(pth (up 3) 'anl 'anr)))
				`(Lmpd anr (Lsyl (!! eal u) (Lmpd (Lsyl anr anl) (Lsyl (bi1i (!! abj_regsIs u)) ,(pth (up 2) 'anr 'anr))))))))))
		(theorem F abj_loadNext ((N C V E L T J Q R K H class) (x l d t s p set) (bound q n u set))
			(s "((" both " /\\ abj_loadEnd " ps " " full " s H) /\\ (abj_out (natv d) t /\\ abj_one (natv d) s p)) /\\ pr x (natv d) e. abj_puts L Q R K p -> abj_loadEnd " ps " l t p H")
			(let* ((g (up 1)) (typed (pth g 'anl 'anl 'anl)) (free (pth g 'anl 'anr 'anl)) (out `(Lsyl abj_outCons (iand (iand (Lsyl ,(snd typed) anl) (La1i xSetS)) anr))))
				`(Lsyl (bi2i (!! abj_loadEndIs q)) (!! ialda q (Lmpd (iand
						(Lsyl (bi2i (!! abj_keptIs n)) (!! ialda n ,(tr `(Lsyl abj_keptAt (iand ,(pth 'anl 'anr 'anl) (iand (La1i xSetS) ,(snd out))))
							`(Lmpd ,(fst out) (Lsyl abj_oneAt (Lsyl ,(pth g 'anl 'anr 'anr) anl))))))
						(Lsyl abj_zipCons (iand ,typed (iand
							(!! abj_putsI u (La1i sxd_natvSet) ,(tr `(Lsyl abj_keptAt (iand ,(pth 'anl 'anr 'anl) (iand (La1i sxd_natvSet) (Lsyl ,free anl))))
								`(Lsyl abj_putsAt (iand (iand (La1i sxd_natvSet) (Lsyl ,(pth g 'anr) anl)) anr))))
							,(pth 'anr 'anr)))))
					(Lsyl abj_loadEndAt ,(pth g 'anl 'anl 'anr)))))))

		# -- The loads

		(theorem F abj_hasMem ((L Q R S K H X U class))
			#"((abl_has L Q R K X U /\ ~ sx_head (bl_place Q X) = sym_pReg) /\ abl_cells u1000 K H) /\ (sx_isNat X /\ paLT (natv X) u1000) -> abl_has L Q S H X U"
			(let ((held (pth 'anl 'anl 'anl 'anr)))
				`(iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl abl_heldMem (iand
					(a1d (exp (Lsyl abl_cellsAt (iand (Lsyl ,(pth 'anl 'anr) anl) (iand (Lsyl (iand (Lsyl natvNat (Lsyl anl anr)) (Lsyl anr anr)) anl)
						(iand (Lsyl abl_natSet (Lsyl ,(pth 'anl 'anl 'anl 'anl 'anl) anl)) anr))))))
					(Lsyl abj_heldRegs (iand (exp (sylc absurd (Lsyl ,(pth 'anl 'anl 'anr) anl) anr)) ,held)))))))
		(define run-of (s "((abl_cells u1000 K h /\\ abj_frees (sx_Cons d t)) /\\ (abj_zip " full " (abj_regs L Q R K s) /\\ abj_loadEnd " ps " " full " s h))"))
		(define step (s "(((((sx_isPlaces Q /\\ ws_isSet J) /\\ x ec. abj_arg L Q R K) /\\ sx_isList (abj_arg L Q R K) l) /\\ abj_loadAll " ps " l h) /\\ " run-of ")"))
		# the parts of the step, K layers below
		(define (c k . path) (apply pth (cons (up k) path)))
		(define (places-of k) (c k 'anl 'anl 'anl 'anl 'anl 'anl))
		(define (arg-of k) `(Lsyl (!! abj_argIs u) (Lsyl sx_elOf ,(c k 'anl 'anl 'anl 'anl 'anr))))
		(define (frees-of k) `(Lsyl abj_freesCons ,(c k 'anl 'anr 'anl 'anr)))
		(define (typed-of k) `(iand (iand ,(fst (fst (arg-of k))) (Lsyl abj_argsTy ,(c k 'anl 'anl 'anl 'anr))) (iand ,(pth (frees-of k) 'anl 'anl 'anl) ,(pth (frees-of k) 'anr 'anl))))
		(define (as-list p) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(fst p)) ,(snd p)))
		(define (zip-of k) (c k 'anl 'anr 'anr 'anl))
		(define (code k eq) (tr (mp* 'abj_loadsCons (as-list (fst (typed-of k))) (as-list (snd (typed-of k))) `(Lsyl sx_indSet ,(places-of k)) (c k 'anl 'anl 'anl 'anl 'anl 'anr)) eq))
		# the loads behind, from registers that are the same by ONE and have the word of x by PUT
		(define (go-on k one put)
			`(Lmpd (iand (iand ,(c k 'anl 'anr 'anl 'anl) ,(snd (frees-of k)))
					(iand (Lsyl abj_regsLate (iand (iand ,(pth (frees-of k) 'anl 'anr) ,one) (Lsyl abj_zipTail (iand ,(typed-of k) ,(zip-of k)))))
						(Lsyl (!! abj_loadNext q n u) (iand (iand (iand ,(typed-of k) ,(c k 'anl 'anr 'anr 'anr)) (iand ,(pth (frees-of k) 'anl 'anr) ,one)) ,put))))
				(Lsyl abj_loadsAt (iand ,(c k 'anl 'anl 'anr) (La1i xSetS)))))
		(define does (s "abl_does N C V E L T (bl_loads Q " full " J) s h"))
		(theorem F abj_loadHere ((N C V E L T J Q R K class) (x l d t s h set) (bound q n u set)) (s step " /\\ " in-reg " -> " does)
			`(mpbird (Lsyl abl_doesOf ,(code 0 '(Lsyl ws_ifT anr)))
				,(go-on 0 '(La1i abj_oneSame) `(!! abj_putsI u (La1i sxd_natvSet) (Lmpd anr (Lsyl (!! eal u) (Lsyl (!! abj_regsAt u)
					(Lsyl (iand (iand (La1i sxd_natvSet) (Lsyl abj_zipHead (iand ,(typed-of 0) ,(zip-of 0)))) anr) anl))))))))
		(theorem F abj_loadGo ((N C V E L T J Q R K class) (x l d t s h set) (bound q n u p v set)) (s step " /\\ ~ " in-reg " -> " does)
			`(mpbird (Lsyl abl_doesOf ,(code 0 '(Lsyl ws_ifF anr)))
				(Lmpd ,(snd (arg-of 0)) (!! opsElim u (exp
					(!! abl_doOpMov p (iand ,(pth (frees-of 1) 'anl 'anl 'anr 'anl) (Lsyl abj_hasMem (iand (iand (iand anr (Lsyl anr anl)) ,(c 1 'anl 'anr 'anl 'anl)) ,(fst (arg-of 1)))))
						,(go-on 2 '(Lsyl (bi2i (!! abj_oneIs n)) (Lsyl anr anr))
							`(!! abj_putsI v (La1i sxd_natvSet) ,(tr '(Lsyl abl_movHas (Lsyl anr anl)) `(Lsyl abj_hasOne (iand ,(at 3 1) anr)))))))))))
		(theorem F abj_loadStep ((N C V E L T J Q R K class) (x l d t s h set) (bound q n u p v set)) (s step " -> " does)
			'(casesd (exp (!! abj_loadHere q n u)) (exp (!! abj_loadGo q n u p v))))
		(theorem F pub abj_loadsDo ((N C V E L T J Q R K X class) (h set)) (s "(sx_isPlaces Q /\\ ws_isSet J) -> sx_isList (abj_arg L Q R K) X -> abj_loadAll " ps " X h")
			(let* ((all (λ (p) `(!! iald d (!! iald s (exp ,p))))) (by (λ (eq p) `(mpbird (Lsyl abj_loadRunCg (iand ,eq ,same)) ,p)))
					(done (λ (zip) `(Lmpd (iand (La1i abj_keptSame) (La1i ,zip)) (Lsyl abj_loadEndAt ,(pth 'anr 'anr 'anr)))))
					(args (λ (k) `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at k 1)) ,(at k 2)))))
				(by-list 'abj_loadAllCg
					(all `(mpbird (Lsyl abl_doesOf ,(mp* 'abj_loadsNil '(La1i sx_isList_Nil) `(Lsyl sx_indSet ,(pth 'anl 'anl)) '(La1i xSetS) (pth 'anl 'anr))) ,(done 'abj_zipNil)))
					(all `(Lmpd anr (Lmpd (Lsyl (!! abl_listCase a t) ,(pth 'anr 'anl 'anr 'anl)) (eord
						(exp ,(by 'anr `(exp (mpbird (Lsyl abl_doesOf ,(mp* 'abj_loadsNone `(Lsyl abj_argsTy ,(args 6)) `(Lsyl sx_indSet ,(pth (up 6) 'anl)) (pth (up 6) 'anr)))
							,(done 'abj_zipNone)))))
						(!! opsElim a (!! opsElim t (exp ,(by '(Lsyl anr anr) `(exp (Lsyl (!! abj_loadStep q n u p v) (iand (iand ,(up 4) ,(ih 'abj_loadAllCg 6)) anr))))))))))))))
))
