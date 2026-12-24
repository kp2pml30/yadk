# The words of a jump's arguments, and what holds of all of them by their positions
(define-library (backend amd64-baseline proof argvals)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof after) F) backend/amd64-baseline/proof/after:)
		(prefix (only (backend amd64-baseline proof aluop) F) backend/amd64-baseline/proof/aluop:)
		(prefix (only (backend amd64-baseline proof moveall) F) backend/amd64-baseline/proof/moveall:)
		(prefix (only (backend amd64-baseline proof words) F) backend/amd64-baseline/proof/words:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/argvals"))
		(import-unit F backend/amd64-baseline/proof/after:F)
		(import-unit F backend/amd64-baseline/proof/aluop:F)
		(import-unit F backend/amd64-baseline/proof/moveall:F)
		(import-unit F backend/amd64-baseline/proof/words:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))

		# -- A place has 1 word

		(theorem F abj_fourIs ((L I D class) (bound n l set))
			#"abl_fourI L I D <-> E. n (((sx_isNat n /\ paLT (natv n) u100000000) /\ natv n = D) /\ (I = sx_iQuad n \/ E. l (I = sx_iLab l /\ ab_quad_at L l = ab_quad n)))" 'biid)
		(define (head-of p) (tr `(Lsyl sx_headEq ,p) '(La1i sx_headNode)))
		(define (apart a p b q) `(sylc absurd (La1i ,(sx-sym-ne a b)) ,(tr (sym (head-of p)) (head-of q))))
		(define (address-of p) `(Lsyl natvEq (Lsyl bl_addressEq ,p)))
		(theorem F abj_fourLab ((L M U class)) #"abl_fourI L (sx_iLab M) U -> U = natv (bl_address (ab_quad_at L M))"
			`(Lsyl (!! eex n (imp (eord
					(exp ,(apart 'iLab same 'iQuad 'anr))
					(!! opsElim l (exp ,(tr (sym (pth 'anl 'anr)) (sym `(Lsyl abg_addressIs ,(pth 'anl 'anl))) (address-of (sym '(Lsyl anr anr)))
						(address-of `(sylc ab_quad_atEq ,same (Lsyl sx_iLab_inj1 ,(sym '(Lsyl anl anr)))))))))))
				(bi1i (!! abj_fourIs n l))))
		(define first (pth 'anl 'anr 'anl))
		(define second '(Lsyl anl anr))
		(define (same-of c) `(Lsyl ,c ,(tr (sym first) second)))
		(define known-1 (pth 'anl 'anr 'anr))
		(define known-2 '(Lsyl anr anr))
		(theorem F abj_heldOne ((P L R K Y U V class)) #"abl_held P L R K Y U /\ abl_held P L R K Y V -> U = V"
			(let* ((cases (λ (d p own)
							(let ((of (λ (c) (cadr (assq c own))))) `(Lmpd (Lsyl (bi1i (!! abl_heldIs ,d)) ,p) (eord (eord (!! opsElim ,d (exp ,(of 'pReg))) (exp ,(of 'pCell)))
								(eord (!! opsElim ,d (exp ,(of 'pConst))) (!! opsElim ,d (exp ,(of 'pLab)))))))))
					(inner (λ (c p) (list c (cases 'e '(Lsyl anr anl) (map (λ (k) (list k (if (eq? k c) p (apart c first k second)))) '(pReg pCell pConst pLab)))))))
				(cases 'd 'anl (list
					(inner 'pReg (tr (sym (snd known-1)) `(Lsyl abl_regNo ,(same-of 'sx_pReg_inj1)) (snd known-2)))
					(inner 'pCell (mp* 'abp_loadUniq (snd known-1) (snd known-2)))
					(inner 'pConst (tr (sym (snd known-1)) `(Lsyl natvEq ,(same-of 'sx_pConst_inj1)) (snd known-2)))
					(inner 'pLab (tr `(Lsyl abj_fourLab ,(fst known-1)) (address-of `(sylc ab_quad_atEq ,same ,(same-of 'sx_pLab_inj1))) (sym `(Lsyl abj_fourLab ,(fst known-2)))))))))
		(theorem F pub abj_hasOne ((Ls E R K X U V class)) #"abl_has Ls E R K X U /\ abl_has Ls E R K X V -> U = V"
			'(Lsyl abj_heldOne (iand (Lsyl anr anl) (Lsyl anr anr))))

		# -- Registers but for rax, and cells below a bound

		(theorem F abj_butIs2 ((Z S class) (bound i set)) #"abl_butRax Z S <-> A. i (~ i = mz -> x_reg S i = x_reg Z i) /\ (pNat (x_reg Z x_rax) -> pNat (x_reg S x_rax))" 'biid)
		(theorem F abj_atReg ((Z S I J class)) #"I = J -> ((~ I = mz -> x_reg S I = x_reg Z I) <-> (~ J = mz -> x_reg S J = x_reg Z J))" '(:steps (by congr)))
		(theorem F pub abj_butAll ((Z S I class)) #"abl_butRax Z S /\ (xSet I /\ ~ I = mz) -> x_reg S I = x_reg Z I"
			'(Lmpd (Lsyl anr anr) (!! opsUse i (Lsyl anl anr) (mpbid (Lsyl abj_atReg anr) (Lsyl (!! eal i) (Lsyl anl (Lsyl (bi1i (!! abj_butIs2 i)) (Lsyl anl anl))))))))
		(theorem F abj_butNum ((Z S class)) #"abl_butRax Z S -> pNat (x_reg Z x_rax) -> pNat (x_reg S x_rax)" '(Lsyl anr (bi1i (!! abj_butIs2 i))))
		(theorem F pub abj_butRefl ((Z class)) #"abl_butRax Z Z" '(ax_mp tru (!! abl_butSame i (La1i mEqId))))
		(theorem F pub abj_butTrans ((R S T class)) #"abl_butRax R S /\ abl_butRax S T -> abl_butRax R T"
			(let ((at-i (λ (p) `(Lsyl abj_butAll (iand (Lsyl ,p anl) (iand (La1i xSetS) anr))))))
				`(Lsyl (bi2i (!! abj_butIs2 i)) (iand (!! ialda i ,(tr (at-i 'anr) (at-i 'anl))) (exp (Lmpd (Lmpd anr (Lsyl abj_butNum (Lsyl anl anl))) (Lsyl abj_butNum (Lsyl anr anl))))))))

		(theorem F abj_farCell ((I Y Z class)) #"((pNat I /\ pNat Y) /\ ~ paLT Y I) /\ (pNat Z /\ paLT Z I) -> ~ Z = Y" (proof (by lia :cert (lt ((1 1) (0 1))))))
		(theorem F abj_lessCell ((I J Y class)) #"((pNat I /\ pNat J) /\ ~ paLT I J) /\ (pNat Y /\ paLT Y J) -> paLT Y I" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub abj_cellsWrite ((I Y K U H class)) #"((pNat I /\ pNat Y) /\ ~ paLT Y I) /\ mem_raw_storeRel K (abp_cell Y) u8 U H -> abl_cells I K H"
			`(!! iald y (!! ialda x (Lmpd (Lsyl anr anr) (Lsyl abl_cellKeep (iand
				(iand (iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl)) (Lsyl abj_farCell (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl)))) (Lsyl anr anl)))))))
		(define (cell-at p nat) `(Lsyl abl_cellsAt (iand ,p (iand ,nat (iand (La1i xSetS) ,(pth 'anr 'anr))))))
		(theorem F pub abj_cellsLess ((I J K M class)) #"((pNat I /\ pNat J) /\ ~ paLT I J) /\ abl_cells I K M -> abl_cells J K M"
			`(!! iald y (!! ialda x ,(cell-at '(Lsyl anr anl) `(iand ,(pth 'anr 'anl 'anl) (Lsyl abj_lessCell (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl))))))))
		(theorem F pub abj_cellsTrans ((I K M N class)) #"abl_cells I K M /\ abl_cells I M N -> abl_cells I K N"
			`(!! iald y (!! ialda x (Lsyl abl_cellsAt (iand (Lsyl anr anl) (iand ,(pth 'anr 'anl) (iand (La1i xSetS) ,(cell-at '(Lsyl anl anl) (pth 'anr 'anl)))))))))

		(theorem F pub abj_hasTo ((Ls E R S K H X U class))
			#"(abl_has Ls E R K X U /\ (abl_butRax R S /\ abl_cells u1000 K H)) /\ (sx_isNat X /\ paLT (natv X) u1000) -> abl_has Ls E S H X U"
			(let ((held (pth 'anl 'anl 'anr)))
				`(iand ,(pth 'anl 'anl 'anl) (Lsyl abl_heldMem (iand
					(a1d (exp (Lsyl abl_cellsAt (iand (Lsyl ,(pth 'anl 'anr 'anr) anl) (iand (Lsyl (iand (Lsyl natvNat (Lsyl anl anr)) (Lsyl anr anr)) anl)
						(iand (Lsyl abl_natSet (Lsyl ,(pth 'anl 'anl 'anl 'anl) anl)) anr))))))
					(Lsyl abj_heldRegs (iand
						(exp (Lsyl abj_butAll (iand (Lsyl ,(pth 'anl 'anr 'anl) anl) (iand (La1i sxd_natvSet)
							(Lsyl ,(pth 'anl 'anr 'anl 'anl) (Lsyl abl_heldReg (iand (Lsyl ,held anl) anr)))))))
						,held)))))))

		# -- All arguments, the first of them at the position I

		(def F abj_all ((X I Q class) (dummy i j x set)) wff #"A. i A. j A. x (((pNat j /\ sx_isNat x) /\ i = pAdd I j) /\ pr j (natv x) e. sxd_nats X -> pr i x e. Q)")
		(theorem F abj_allIs ((X I Q class) (bound i j x set))
			#"abj_all X I Q <-> A. i A. j A. x (((pNat j /\ sx_isNat x) /\ i = pAdd I j) /\ pr j (natv x) e. sxd_nats X -> pr i x e. Q)" 'biid)
		(theorem F abj_allCg ((X I Q M J A N L B class))
			#"(M = N /\ J = L) /\ A = B -> ((((pNat J /\ sx_isNat A) /\ M = pAdd I J) /\ pr J (natv A) e. sxd_nats X -> pr M A e. Q) <-> (((pNat L /\ sx_isNat B) /\ N = pAdd I L) /\ pr L (natv B) e. sxd_nats X -> pr N B e. Q))"
			'(:steps (by congr)))
		(theorem F pub abj_allAt ((X I Q J A class)) #"(abj_all X I Q /\ pNat I) /\ ((pNat J /\ sx_isNat A) /\ pr J (natv A) e. sxd_nats X) -> pr (pAdd I J) A e. Q"
			`(Lmpd (iand (iand (Lsyl anl anr) ,same) (Lsyl anr anr)) (!! opsUse i (Lsyl abl_natSet (sylc pAddNat (Lsyl anr anl) ,(pth 'anr 'anl 'anl)))
				(!! opsUse j (Lsyl abl_natSet ,(pth 'anl 'anr 'anl 'anl)) (!! opsUse x (Lsyl sx_indSet ,(pth (up 2) 'anr 'anl 'anr))
					(mpbid (Lsyl abj_allCg (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
						(Lsyl (!! eal x) (Lsyl (!! eal j) (Lsyl (!! eal i) (Lsyl (bi1i (!! abj_allIs i j x)) ,(pth (up 3) 'anl 'anl)))))))))))
		(theorem F pub abj_allI ((G wff) (X I Q class) (bound i j x set)
				(h #"G /\ (((pNat j /\ sx_isNat x) /\ i = pAdd I j) /\ pr j (natv x) e. sxd_nats X) -> pr i x e. Q")) #"G -> abj_all X I Q"
			'(Lsyl (bi2i (!! abj_allIs i j x)) (!! iald i (!! iald j (!! ialda x h)))))
		(theorem F pub abj_allNil ((I Q class)) #"abj_all sx_Nil I Q"
			'(ax_mp tru (!! abj_allI i j x (Lsyl xNone (iand (La1i sxd_natsNil) (Lsyl anr anr))))))
		(theorem F abj_farther ((A I J class)) #"(pNat I /\ pNat J) /\ A = pAdd I J -> pNat A /\ ~ paLT A I" (proof (by lia :cert (#false ((0 -1))))))
		(theorem F pub abj_allTo ((G wff) (X I P Q class) (bound i x set) (hi #"G -> pNat I")
				(h #"G /\ (((pNat i /\ sx_isNat x) /\ ~ paLT i I) /\ pr i x e. P) -> pr i x e. Q")) #"G -> abj_all X I P -> abj_all X I Q"
			(let* ((g '(Lsyl anl anl)) (nat `(Lsyl hi ,g)) (far `(Lsyl abj_farther (iand (iand ,nat ,(pth 'anr 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anr)))))
				`(exp (!! abj_allI i j x (Lsyl h (iand ,g (iand (iand (iand ,(fst far) ,(pth 'anr 'anl 'anl 'anr)) ,(snd far))
					(mpbird (Lsyl abj_posCg ,(pth 'anr 'anl 'anr)) (Lsyl abj_allAt (iand (iand (Lsyl anr anl) ,nat) (iand ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anr))))))))))))

		# -- The first argument, and the others

		(theorem F abj_consCg ((V M A W I X class) (bound j set))
			#"A = I /\ W = X -> ((pr A W e. sxd_cons V M <-> A = mz /\ W = V \/ E. j (A = ms j /\ pr j W e. M)) <-> (pr I X e. sxd_cons V M <-> I = mz /\ X = V \/ E. j (I = ms j /\ pr j X e. M)))"
			'(:steps (by congr)))
		(theorem F abj_consAt ((V M I W class) (bound j set)) #"xSet I /\ xSet W -> (pr I W e. sxd_cons V M <-> I = mz /\ W = V \/ E. j (I = ms j /\ pr j W e. M))"
			'(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (mpbid (Lsyl (!! abj_consCg j) (iand anlr anr)) (La1i (!! sxd_consAt j))))))
		(define typed #"((sx_isNat H /\ sx_isList sxt_Nat T) /\ pNat I)")
		(define full "(sx_Cons H T)")
		(define (s . xs) (string-concatenate xs))
		(define (cons-eq p) `(sylc sxd_natsCons ,(fst p) ,(snd p)))
		(theorem F pub abj_natsHead ((H T class)) (s #"sx_isNat H /\ sx_isList sxt_Nat T -> pr mz (natv H) e. sxd_nats " full)
			`(Lmpd (mpbird (Lsyl (!! abj_consAt j) (La1i (iani (xSetN pZeroNat) sxd_natvSet))) (orld (iand ,same ,same))) (Lsyl xElR ,(sym (cons-eq 'Lid)))))
		(theorem F pub abj_natsNext ((H T J W class)) (s #"((sx_isNat H /\ sx_isList sxt_Nat T) /\ (pNat J /\ xSet W)) /\ pr J W e. sxd_nats T -> pr (ms J) W e. sxd_nats " full)
			`(!! opsUse m (Lsyl abl_natSet ,(pth 'anl 'anr 'anl))
				(Lmpd (mpbird (Lsyl (!! abj_consAt m) (iand (Lsyl abl_natSet (Lsyl pSuccNat ,(pth 'anl 'anl 'anr 'anl))) ,(pth 'anl 'anl 'anr 'anr)))
						(orrd (Lsyl (!! iex m) (iand (Lsyl Tsuceq (opsSym anr)) (mpbird (Lsyl abj_posCg anr) (Lsyl anr anl))))))
					(Lsyl xElR ,(sym (cons-eq (pth 'anl 'anl 'anl)))))))
		(theorem F pub abj_allHead ((H T I Q class)) (s typed " /\\ abj_all " full " I Q -> pr I H e. Q")
			`(mpbid (Lsyl abj_posCg (Lsyl pAdd0 ,(pth 'anl 'anr)))
				(Lsyl abj_allAt (iand (iand anr ,(pth 'anl 'anr)) (iand (iand (La1i pZeroNat) ,(pth 'anl 'anl 'anl)) (Lsyl abj_natsHead ,(pth 'anl 'anl)))))))
		(theorem F pub abj_allTail ((H T I Q class)) (s typed " /\\ abj_all " full " I Q -> abj_all T (ms I) Q")
			(let ((nat-i (pth 'anl 'anl 'anr)) (nat-j (pth 'anr 'anl 'anl 'anl)))
				`(!! abj_allI i j x (mpbird (Lsyl abj_posCg ,(tr (pth 'anr 'anl 'anr) (sym `(Lsyl abj_shift (iand ,nat-i ,nat-j)))))
					(Lsyl abj_allAt (iand (iand (Lsyl anr anl) ,nat-i) (iand (iand (Lsyl pSuccNat ,nat-j) ,(pth 'anr 'anl 'anl 'anr))
						(Lsyl abj_natsNext (iand (iand ,(pth 'anl 'anl 'anl) (iand ,nat-j (La1i sxd_natvSet))) ,(pth 'anr 'anr))))))))))
		(theorem F abj_plusEq ((A B C class)) #"B = C -> pAdd A B = pAdd A C" '(:steps (by congr)))
		(theorem F pub abj_allCons ((H T I Q class)) (s typed " /\\ (pr I H e. Q /\\ abj_all T (ms I) Q) -> abj_all " full " I Q")
			(let* ((g (up 1)) (nats (pth g 'anl 'anl 'anl)) (nat-i (pth g 'anl 'anl 'anr)) (nat-x (pth g 'anr 'anl 'anl 'anr))
					(to (λ (p) (tr (pth g 'anr 'anl 'anr) `(Lsyl abj_plusEq ,p))))
					(nat-m `(Lsyl (!! abp_msNat m n i2) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) ,(pth g 'anr 'anl 'anl 'anl)))))
				`(!! abj_allI i j x (Lmpd
					(mpbid (La1i (ax_mp (iani xSetS sxd_natvSet) (!! abj_consAt m))) (Lmpd (Lsyl anr anr) (Lsyl xElR ,(cons-eq (pth 'anl 'anl 'anl)))))
					(eord
						(exp (mpbird (Lsyl abj_edge (iand ,(tr (to '(Lsyl anl anr)) `(Lsyl pAdd0 ,nat-i)) ,(mp* 'natvInj nat-x (fst nats) '(Lsyl anr anr)))) ,(pth g 'anl 'anr 'anl)))
						(!! opsElim m (exp (mpbird
							(Lsyl abj_posCg ,(tr (to '(Lsyl anl anr)) `(Lsyl abj_shift (iand ,nat-i ,nat-m))))
							(Lsyl abj_allAt (iand (iand ,(pth g 'anl 'anr 'anr) (Lsyl pSuccNat ,nat-i)) (iand (iand ,nat-m ,nat-x) (Lsyl anr anr))))))))))))
))
