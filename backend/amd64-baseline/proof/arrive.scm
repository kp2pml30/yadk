# The arguments of a jump are the parameters of the block that it goes to
(define-library (backend amd64-baseline proof arrive)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof natlists) F) backend/amd64-baseline/proof/natlists:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/arrive"))
		(import-unit F backend/amd64-baseline/proof/natlists:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define (g1 p) `(Lsyl ,p anl))

		# -- A value of the new block is that of an argument

		(theorem F abl_argsCg ((A G I J V W class) (bound x set)) #"I = J /\ V = W -> (E. x (pr I x e. A /\ pr x V e. G) <-> E. x (pr J x e. A /\ pr x W e. G))" '(:steps (by congr)))
		(theorem F abl_argsAt ((G A W class) (i set) (bound x set) (hw #"xSet W")) #"pr i W e. yb_args G A -> E. x (pr i x e. A /\ pr x W e. G)"
			'(Lsyl (!! eex i1 (!! eex w1 (mpbid (Lsyl (!! abl_argsCg x) anl) anr))) (!! xRelE i1 w1 xSetS hw)))
		(theorem F abl_typesCg ((G I J T S class) (bound x set)) #"I = J /\ T = S -> (E. x yb_at G I T x <-> E. x yb_at G J S x)" '(:steps (by congr)))
		(theorem F abl_typesAt ((G class) (i t set) (bound x set)) #"pr i t e. yb_types G -> E. x yb_at G i t x"
			'(Lsyl (!! eex i1 (!! eex t1 (mpbid (Lsyl (!! abl_typesCg x) anl) anr))) (!! xRelE i1 t1 xSetS xSetS)))
		(theorem F abl_posLt ((J N class)) #"(pNat J /\ pNat N) /\ (paLT J N /\ paLT N u1000) -> paLT (ms J) u1000" (proof (by lia :cert ((0 1) (1 1)))))
		(define args "(yb_args G (sxd_from1 (sxd_nats X)))")
		(define before #"(abl_known Ls Q R K G /\ (sx_isList sxt_Nat X /\ paLT (natv (list_len X)) u1000))")
		(define has #"(pr j (natv z) e. sxd_nats X /\ abl_has Ls Q R K z v)")
		(theorem F abl_argHas ((Ls Q R K G X class) (y t v set) (bound j z set))
			(s before " /\\ yb_at " args " y t v -> E. j E. z (((pNat j /\\ y = ms j) /\\ (sx_isNat z /\\ paLT y u1000)) /\\ " has ")")
			(let* ((there `(Lsyl (!! abl_natsAt z) (iand ,(pth (up 2) 'anl 'anr 'anl) (iand (La1i xSetS) (Lsyl anr anr)))))
					(nJ (g1 (pth there 'anl 'anl))) (y (g1 '(Lsyl anl anr))) (x '(Lsyl anr anr)))
				`(Lmpd (Lsyl (!! abl_argsAt x (xSetP xSetS xSetS)) anr) (!! opsElim x (exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) (Lsyl anl anr)) (!! eximd j (exp
					(Lmpd ,(snd there) (!! eximd z (exp (iand
						(iand (iand ,nJ ,y) (iand (Lsyl anl anr) (mpbird (Lsyl abl_ltCg (iand ,y ,same)) (Lsyl abl_posLt (iand
							(iand ,nJ (Lsyl natvNat (sylc list_lenTy ,(pth (up 3) 'anl 'anr 'anl) (La1i sxt_NatSized)))) (iand ,(g1 (pth there 'anl 'anr)) ,(pth (up 3) 'anl 'anr 'anr)))))))
						(iand (mpbid (Lsyl abj_edge (iand ,same ,x)) ,(g1 '(Lsyl anr anr)))
							(Lsyl anr (Lsyl abl_knownAt (iand ,(pth (up 3) 'anl 'anl) (iand (iand (Lsyl anl anr) (La1i (iani xSetS xSetS)))
								(mpbid (Lsyl abj_edge (iand ,x ,same)) ,(pth (up 2) 'anr 'anr)))))))))))))))))))
		(theorem F abl_nameNat ((Ls Q R K G X class) (y t v set)) (s before " /\\ yb_at " args " y t v -> pNat y")
			`(Lmpd (!! abl_argHas j z) (!! opsElim j (!! opsElim z (exp (mpbird (Lsyl abj_natCg ,(pth 'anr 'anl 'anl 'anr)) (Lsyl pSuccNat ,(pth 'anr 'anl 'anl 'anl))))))))

		# -- It is where the block has the name

		(theorem F abl_orderHome ((A class) (j set)) #"sx_isNat A /\ pr j (natv A) e. sxd_nats bl_order -> abl_home A"
			'(Lmpd (sylc abj_memberAt (sylc abj_memberAll anl (La1i bl_orderTy)) anr) (Lsyl abj_slotHome (iand (La1i abl_orderQueue) (iand (Lsyl sx_indSet anl) (La1i (ax_mp sx_isNat_Z sx_indSet)))))))
		(theorem F abl_wordAtReg ((S D C U class)) "D = C -> (x_reg S D = U <-> x_reg S C = U)" '(:steps (by congr)))
		(theorem F abl_putsHas ((L Q R K S D class) (z set) (bound v set)) #"(xSet D /\ pr z D e. abj_puts L Q R K S) /\ abl_has L Q R K z v -> x_reg S D = v"
			`(!! opsUse d ,(pth 'anl 'anl) (mpbid (Lsyl abl_wordAtReg anr) (Lmpd (Lsyl anr anl)
				(Lsyl (!! eal v) (Lsyl (bi1i (!! abj_putsIs v)) (mpbird (Lsyl abj_edge (iand ,same anr)) ,(pth (up 2) 'anr))))))))
		(theorem F abl_fromOne ((I class)) "pNat I -> pAdd (natv (sx_B1 sx_Z)) I = ms I" (tr `(sylc pAddEq ,(sxb-natv 1) ,same) (sym '(Lsyl abj_first Lid))))
		(theorem F abl_sameNo ((N I J class)) #"(pNat I /\ pNat J) /\ (N = pAdd (natv (sx_B1 sx_Z)) I /\ N = ms J) -> I = J"
			`(mpbid (sylc pPeano2 ,(pth 'anl 'anl) ,(pth 'anl 'anr)) ,(tr (sym `(Lsyl abl_fromOne ,(pth 'anl 'anl))) (sym (pth 'anr 'anl)) (pth 'anr 'anr))))
		(define puts #"(abj_zip X bl_order (abj_puts L Q R K S) /\ abj_all (bl_past X bl_order) (natv (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (abj_saves L Q R K H))")
		(theorem F abl_landedIs ((L Q R K X S H class) (bound n set))
			(s #"abj_landed L Q R K X S H <-> ((pNat (x_reg R x_rax) -> pNat (x_reg S x_rax)) /\ A. n ((pNat n /\ ~ n = mz) /\ abj_out n bl_order -> x_reg S n = x_reg R n)) /\ " puts) 'biid)
		(theorem F abl_landedOf ((L Q R K X S H class)) (s "abj_landed L Q R K X S H -> " puts) '(Lsyl anr (bi1i (!! abl_landedIs n))))
		(define place "(bl_place (sx_arg1 (bl_enter T)) n)")
		(define (no-reg i) (s "pNat " i " /\\ natv n = pAdd (natv (sx_B1 sx_Z)) " i " -> abl_pos (sxd_ty T) " i " -> ~ abl_pos (sxd_nats bl_order) " i))
		(theorem F abl_noRegCg ((T I J class) (n set)) (s "I = J -> ((" (no-reg "I") ") <-> (" (no-reg "J") "))") '(:steps (by congr)))
		(theorem F abl_noRegAt ((T class) (n j set) (bound i set)) (s "A. i (" (no-reg "i") ") -> " (no-reg "j"))
			'(!! opsUse i1 (La1i xSetS) (mpbid (Lsyl abl_noRegCg anr) (Lsyl (!! get i (bi1d (Lsyl abl_noRegCg (bi2i mSetEq)))) anl))))
		(theorem F abl_argHeld ((Ls Q R K X S H T class) (j n z set) (bound v set))
			(s #"((sx_isList sxt_Nat X /\ abj_landed Ls Q R K X S H) /\ (sx_isList sxt_BTy T /\ abl_pos (sxd_ty T) j)) /\ "
				#"(((pNat j /\ (sx_isNat n /\ natv n = ms j)) /\ (sx_isNat z /\ paLT (natv n) u1000)) /\ " has ") -> abl_held " place " Ls S H n v")
			(let* ((g (up 1)) (nJ (pth g 'anr 'anl 'anl 'anl)) (nN (pth g 'anr 'anl 'anl 'anr 'anl)) (n (pth g 'anr 'anl 'anl 'anr 'anr)) (nZ (pth g 'anr 'anl 'anr 'anl))
					(arg (pth g 'anr 'anr 'anl)) (has (pth g 'anr 'anr 'anr)) (landed `(Lsyl abl_landedOf ,(pth g 'anl 'anl 'anr)))
					(in-order `(mpbid (Lsyl abj_edge (iand (Lsyl abl_sameNo (iand (iand ,(pth 'anr 'anl 'anl 'anl) ,nJ) (iand ,(pth 'anr 'anl 'anr) ,n))) ,same)) ,(pth 'anr 'anr 'anl 'anr)))
					(no `(Lmpd ,(pth g 'anl 'anr 'anr) (Lmpd (iand ,nJ ,(tr n (sym `(Lsyl abl_fromOne ,nJ)))) (Lsyl (!! abl_noRegAt i) (Lsyl anr anr)))))
					(cell (pth 'anr 'anl 'anr)))
				`(Lmpd (Lsyl (!! abl_enterAt i a) (iand ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anl 'anl 'anr 'anl))) (eord
					(!! opsElim i (!! opsElim a (exp (mpbird (Lsyl abl_heldTo ,(pth 'anr 'anr 'anr)) (Lsyl abl_heldInReg (iand
						(Lsyl abl_orderHome (iand ,(pth 'anr 'anl 'anl 'anr) ,in-order))
						(Lsyl abl_putsHas (iand (iand (La1i sxd_natvSet) (Lsyl abj_zipAt (iand (iand ,(fst landed) (La1i sxd_natvSet)) (iand (iand ,nJ ,nZ) (iand ,arg ,in-order))))) ,has))))))))
					(exp (mpbird (Lsyl abl_heldTo (Lsyl anl anr)) (Lmpd
						(Lsyl (!! abl_pastOrder k) (iand (iand (iand ,(pth g 'anl 'anl 'anl) ,nJ) (La1i sxd_natvSet)) (iand ,arg ,no)))
						(!! opsElim k (exp (Lsyl abl_heldCell (iand
							(iand ,(g1 nN) (Lsyl abl_ltFar (iand (Lsyl natvNat ,(g1 nN)) ,(g1 (pth g 'anr 'anl 'anr 'anr)))))
							(mpbird (Lsyl abl_loadOf (Lsyl abl_cellEq ,(tr (g1 n) cell))) (Lsyl (!! abj_savesAt v) (iand
								(iand (Lsyl abl_natSet (mpbid (Lsyl abj_natCg ,cell) (Lsyl pSuccNat ,(g1 nJ))))
									(Lsyl abj_allAt (iand (iand ,(g1 (snd landed)) (La1i (ax_mp ,(sxb-isnat 13) natvNat))) (iand (iand ,(pth 'anr 'anl 'anl) ,(g1 nZ)) (Lsyl anr anr)))))
								,(g1 has)))))))))))))))

		# -- So it is for each name of the new block

		(define (types e) (s "sxd_from1 (sxd_ty T) = yb_types " e))
		(theorem F abl_posOf1 ((M class) (y j set) (bound t set)) #"(pNat j /\ y = ms j) /\ pr y t e. sxd_from1 M -> abl_pos M j"
			(let* ((nJ (pth (up 1) 'anl 'anl)) (y (pth (up 1) 'anl 'anr)) (yi '(Lsyl anl anr)) (nI `(Lsyl (!! abp_msNat i n m) (mpbid (Lsyl abj_natCg ,(tr (sym y) yi)) (Lsyl pSuccNat ,nJ)))))
				`(Lmpd (Lsyl (bi1i (!! sxd_from1At i)) anr) (!! opsElim i (exp (mpbid (Lsyl abl_posOf (iand ,same (mpbid (sylc pPeano2 ,nI ,nJ) ,(tr (sym yi) y))))
					(Lsyl (bi2i (!! abl_posIs t)) (Lsyl (!! iex t) (Lsyl anr anr)))))))))
		(theorem F abl_posArg ((T E class) (y set) (bound i t v set)) (s "((pNat i /\\ y = ms i) /\\ abl_pos (sxd_ty T) i) /\\ " (types "E") " -> E. t E. v yb_at E y t v")
			`(Lmpd (Lsyl (bi1i (!! abl_posIs t)) ,(pth 'anl 'anr)) (!! eximd t (exp (Lsyl (!! abl_typesAt v)
				(Lmpd (Lsyl (bi2i (!! sxd_from1At i)) (Lsyl (!! iex i) (iand ,(pth (up 1) 'anl 'anl 'anr) anr))) (Lsyl xElR ,(pth (up 1) 'anr))))))))
		(define big (s "((" before " /\\ abj_landed Ls Q R K X S H) /\\ (sx_isList sxt_BTy T /\\ " (types args) "))"))
		(theorem F abl_argIn ((Ls Q R K G X S H T class) (n y set) (bound t v set))
			(s big " /\\ ((sx_isNat n /\\ natv n = y) /\\ yb_at " args " y t v) -> paLT y u1000 /\\ (x_word v /\\ abl_held " place " Ls S H n v)")
			(let* ((g (up 1)) (n (pth g 'anr 'anl 'anr)) (nJ (pth 'anr 'anl 'anl)) (nZ (pth 'anr 'anl 'anr 'anl)) (lt (pth 'anr 'anl 'anr 'anr)))
				`(Lmpd (Lsyl (!! abl_argHas j z) (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anr))) (!! opsElim j (!! opsElim z (exp (iand ,lt (iand ,(pth 'anr 'anr 'anr 'anl)
					(Lsyl abl_argHeld (iand
						(iand (iand ,(pth g 'anl 'anl 'anl 'anr 'anl) ,(pth g 'anl 'anl 'anr)) (iand ,(pth g 'anl 'anr 'anl)
							(Lsyl abl_posOf1 (iand ,nJ (Lmpd (Lsyl (!! abj_typeOf v) ,(pth g 'anr 'anr)) (Lsyl xElR ,(sym (pth g 'anl 'anr 'anr))))))))
						(iand (iand (iand ,(fst nJ) (iand ,(pth g 'anr 'anl 'anl) ,(tr n (snd nJ)))) (iand ,nZ (mpbird (Lsyl abl_ltOf ,n) ,lt))) (Lsyl anr anr))))))))))))
		(theorem F abl_landedNames ((Ls Q R K G X S H T class)) (s big " -> abl_known Ls (sx_arg1 (bl_enter T)) S H " args)
			`(Lsyl (bi2i (!! abl_knownIs y t v n)) (!! iald y (!! iald t (!! ialda v (Lmpd (Lsyl (!! abl_natOf n) (Lsyl abl_nameNat (iand ,(pth 'anl 'anl 'anl) anr)))
				(!! eximd n (exp ,(let ((in `(Lsyl abl_argIn (iand ,(up 2) (iand anr (Lsyl anr anl)))))) `(iand (iand anr ,(fst in)) ,(snd in)))))))))))
		(theorem F abl_landedWords ((Ls Q R K G X S H T class)) (s big " -> abl_words (sx_arg1 (bl_enter T)) S")
			(let* ((g (up 3)) (nI (pth (up 1) 'anr 'anl 'anl 'anl)) (in `(Lsyl abl_argIn (iand ,(pth g 'anl) (iand (iand ,(pth g 'anr 'anl) ,(sym (pth 'anl 'anr))) anr))))
					(held `(mpbid (La1i (ax_mp sx_arg1Node abl_homeHas)) (Lsyl abl_heldReg (iand (mpbid (Lsyl abl_heldTo ,(pth g 'anr 'anr)) ,(pth in 'anr 'anr)) (La1i sx_headNode))))))
				`(!! abl_wordsI n d (Lmpd (Lsyl (!! abl_enterAt i a) (iand ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anl))) (eord
					(!! opsElim i (!! opsElim a (exp (!! opsUse y (La1i sxd_natvSet) (Lmpd
						(Lsyl (!! abl_posArg i t v) (iand (iand (iand ,nI ,(tr 'anr (pth (up 1) 'anr 'anl 'anr) `(Lsyl abl_fromOne ,nI))) ,(pth (up 1) 'anr 'anr 'anl 'anl)) ,(pth (up 2) 'anl 'anr 'anr)))
						(!! opsElim t (!! opsElim v (exp (iand
							(iand ,(fst held) (mpbid (Lsyl abl_ltOf ,(pth 'anl 'anr)) ,(fst in)))
							(mpbird (Lsyl abl_wordIs ,(snd held)) ,(pth in 'anr 'anl)))))))))))
					(exp (sylc absurd (La1i (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne 'pReg 'pCell))) ,(tr (sym '(Lsyl sx_headEq (Lsyl (Lsyl anr anr) anl))) '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)))))))))
		(theorem F abl_placedIs ((Ls R K G class) (bound s set))
			#"abl_placed Ls R K G <-> A. s (sx_isList sxt_BTy s /\ sxd_from1 (sxd_ty s) = yb_types G -> abl_names Ls (bl_enter s) R K G /\ abl_words (sx_arg1 (bl_enter s)) R)" 'biid)
		(theorem F pub abl_landedPlaced ((Ls Q R K G X S H class)) (s before " /\\ abj_landed Ls Q R K X S H -> abl_placed Ls S H " args)
			'(Lsyl (bi2i (!! abl_placedIs s)) (!! ialda s (iand (Lsyl (bi2i abl_knownNames) abl_landedNames) abl_landedWords))))
))
