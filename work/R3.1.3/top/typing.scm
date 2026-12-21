(define-library (R3.1.3 top typing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top main) F) R3.1.3/top/main:)
		(prefix (only (backend amd64 step table) F) backend/amd64/step/table:)
		(prefix (only (backend amd64 step sNode) F) backend/amd64/step/sNode:)
		(prefix (only (backend amd64 step flow) F) backend/amd64/step/flow:)
		(prefix (only (backend amd64 step unfold) F) backend/amd64/step/unfold:)
		(only (backend amd64 block sNode) bkA bkE bkS_nHeS bkS_nHeK))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/typing"))
		(import-unit F R3.1.3/top/main:F)
		(import-unit F backend/amd64/step/table:F)
		(import-unit F backend/amd64/step/sNode:F)
		(import-unit F backend/amd64/step/flow:F)
		(import-unit F backend/amd64/step/unfold:F)
		(theorem F tm_exI ((G wff) (A class) (bound x set) (P (wff x)) (hA #"G -> ir_isSet A") (h #"G /\ x = A -> P")) #"G -> E. x P"
			'(Lmpd hA (!! eximd x (exp h))))
		# Index `N` at node `(M, T)` is the result of the operation node `O`
		(def F local tm_def ((L J M T N O class) (dummy i set)) wff
			#"E. i ((word_below M i /\ bk_isOp (bk_node L J i mz)) /\ (pAdd (pAdd (bk_en L J i mz) N) u1 = bk_en L J M T /\ O = bk_node L J i mz)) \/ E. i ((word_below T i /\ bk_isOp (bk_node L J M i)) /\ (pAdd (pAdd (bk_en L J M i) N) u1 = bk_en L J M T /\ O = bk_node L J M i))")
		(theorem F tm_none ((bound t set) (A B Q (wff t))) #"E. t ((word_below mz t /\ A) /\ B) -> Q"
			'(Lsyl (absurdr mEqId) @ ! bkS_nGr0 t A B #"~ mz = mz")) 
		(theorem F tm_defS
			((G wff) (L J M M2 T T2 N N2 O class) (bound i set) (hb #"G -> word_below M i -> word_below M2 i")
				(he #"G -> pAdd (pAdd (bk_en L J i mz) N) u1 = bk_en L J M T -> pAdd (pAdd (bk_en L J i mz) N2) u1 = bk_en L J M2 T2"))
			#"G -> E. i ((word_below M i /\ bk_isOp (bk_node L J i mz)) /\ (pAdd (pAdd (bk_en L J i mz) N) u1 = bk_en L J M T /\ O = bk_node L J i mz)) -> E. i ((word_below M2 i /\ bk_isOp (bk_node L J i mz)) /\ (pAdd (pAdd (bk_en L J i mz) N2) u1 = bk_en L J M2 T2 /\ O = bk_node L J i mz))"
			'(!! eximd i @ exp @ iand (iand (sylc hb anl (Lsyl anll anr)) (Lsyl anlr anr)) (iand (sylc he anl (Lsyl anrl anr)) (Lsyl anrr anr))))
		(theorem F tm_defT
			((G wff) (L J M T T2 N N2 O class) (bound t set) (hb #"G -> word_below T t -> word_below T2 t")
				(he #"G -> pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T -> pAdd (pAdd (bk_en L J M t) N2) u1 = bk_en L J M T2"))
			#"G -> E. t ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ O = bk_node L J M t)) -> E. t ((word_below T2 t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N2) u1 = bk_en L J M T2 /\ O = bk_node L J M t))"
			'(!! eximd t @ exp @ iand (iand (sylc hb anl (Lsyl anll anr)) (Lsyl anlr anr)) (iand (sylc he anl (Lsyl anrl anr)) (Lsyl anrr anr))))
		(define en-op-s '(sylc bkS_enOpS anll anlr))
		(define en-op-t '(bkS_Tsyl3 bkS_enOpT an3l anllr anlr))
		(define en-keep-s '(sylc bkS_enKeepS anll anlr))
		(define en-keep-t '(bkS_Tsyl3 bkS_enKeepT an3l anllr anlr))
		(define (def-s he) `(exp @ exp @ orimd (tm_defS (bkS_nwbS anll) ,he) (La1i tm_none)))
		(define (def-t he) `(exp @ exp @ exp @ orimd (tm_defS (La1i Lid) ,he) (tm_defT (bkS_nwbS anllr) ,he)))
		(theorem F tm_defOpS ((L J M N O class))
			#"pNat M -> bk_isOp (bk_node L J M mz) -> pNat N -> tm_def L J M mz N O -> tm_def L J (ms M) mz (ms N) O"
			(with-dummies (aux1) (def-s (bkS_nHeS 'anr en-op-s))))
		(theorem F tm_defOpT ((L J M T N O class))
			#"pNat M -> pNat T -> bk_isOp (bk_node L J M T) -> pNat N -> tm_def L J M T N O -> tm_def L J M (ms T) (ms N) O"
			(with-dummies (aux1) (def-t (bkS_nHeS 'anr en-op-t))))
		(theorem F tm_defKeepS ((L J M N O class))
			#"pNat M -> ~ bk_isOp (bk_node L J M mz) -> pNat N -> tm_def L J M mz N O -> tm_def L J (ms M) mz N O"
			(with-dummies (aux1) (def-s (bkS_nHeK en-keep-s))))
		(theorem F tm_defKeepT ((L J M T N O class))
			#"pNat M -> pNat T -> ~ bk_isOp (bk_node L J M T) -> pNat N -> tm_def L J M T N O -> tm_def L J M (ms T) N O"
			(with-dummies (aux1) (def-t (bkS_nHeK en-keep-t))))
		(theorem F tm_defResS ((L J M class)) #"pNat M -> bk_isOp (bk_node L J M mz) -> tm_def L J (ms M) mz mz (bk_node L J M mz)"
			(let ((ne '(Lsyl bkS_nCongM anrr)))
				(with-dummies () `(exp @ !! opsUseNat i anl @ Lsyl orl @ Lsyl (!! iex i) @ iand
					(iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl ordLtSuccSelf anll))) (mpbird (Lsyl bkS_nisOpCong ,ne) anlr))
					(iand (mEqTrd (Lsyl Taddeq1 (mEqTrd (Dadd02 (La1i bkS_enNat)) (bkS_nenCongM anrr))) @ mEqTrd (bkS_nadd1 (La1i bkS_enNat)) @ opsSym @ anwl @ imp bkS_enOpS)
						(opsSym ,ne))))))
		(theorem F tm_defResT ((L J M T class))
			#"pNat M -> pNat T -> bk_isOp (bk_node L J M T) -> tm_def L J M (ms T) mz (bk_node L J M T)"
			(let ((ne '(Lsyl bkS_nCongT anrr)))
				(with-dummies () `(exp @ exp @ !! opsUseNat t anlr @ Lsyl orr @ Lsyl (!! iex t) @ iand
					(iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl ordLtSuccSelf (Lsyl anr anll)))) (mpbird (Lsyl bkS_nisOpCong ,ne) anlr))
					(iand (mEqTrd (Lsyl Taddeq1 (mEqTrd (Dadd02 (La1i bkS_enNat)) (bkS_nenCongT anrr))) @ mEqTrd (bkS_nadd1 (La1i bkS_enNat)) @ opsSym @ anwl @ bkS_Tsyl3 bkS_enOpT anll anlr anr)
						(opsSym ,ne))))))
		(theorem F tm_defCongO ((L J M T N O O2 class)) #"O = O2 -> (tm_def L J M T N O <-> tm_def L J M T N O2)"
			(proof (by cong)))
		(theorem F tm_defCongN ((L J M T N N2 O class)) #"N = N2 -> (tm_def L J M T N O <-> tm_def L J M T N2 O)"
			(proof (by cong)))
		# `O` is the operation of the handle of a declared heap
		(def F local tm_mem ((D O class) (dummy h k r set)) wff
			#"E. r E. h E. k ((word_below (p4_nh D) r /\ h = p4_handle D r) /\ O = ir_op (ir_fMem h) cz k)")
		# Index `N` has the static type `Y` at node `(M, T)`; a heap handle comes from its operation
		(def F local tm_ty ((L D J M T N Y class) (dummy h k r set)) wff
			#"(paLT N (bk_en L J M T) /\ p4c_ty L J M T N Y) /\ (Y = ir_tMem ir_w64 -> E. r E. h E. k ((word_below (p4_nh D) r /\ h = p4_handle D r) /\ tm_def L J M T N (ir_op (ir_fMem h) cz k)))")
		(define (ty-next n lt ty df)
			(let ((h (bkA n n)))
				(bkE (- n 1)
					`(exp @ iand (iand ,(lt `(Lsyl anll ,h)) (Lmpd (Lsyl anlr ,h) ,ty))
						(exp @ Lmpd (Lmpd anr (anwl (Lsyl anr ,h))) (!! eximd r @ !! eximd h @ !! eximd k @ anim2d (anwl ,df)))))))
		(define (en-lt e p) `(mpbird (Lsyl ordLtCongR ,e) ,p))
		(define (next-op n e na ty df)
			(ty-next n (lambda (p) (en-lt e `(mpbird (sylc ordSucc ,na (La1i bkS_enNat)) ,p))) ty df))
		(define (use-s lem) `(bkS_Tsyl3 ,lem ,(bkA 4 1) ,(bkA 4 2) ,(bkA 4 3)))
		(define (use-t lem) `(Lmpd ,(bkA 5 4) (bkS_Tsyl3 ,lem ,(bkA 5 1) ,(bkA 5 2) ,(bkA 5 3))))
		(define (en-s lem) `(sylc ,lem ,(bkA 4 1) ,(bkA 4 2)))
		(define (en-t lem) `(bkS_Tsyl3 ,lem ,(bkA 5 1) ,(bkA 5 2) ,(bkA 5 3)))
		(theorem F tm_tyOpS ((L D J M N Y class))
			#"pNat M -> bk_isOp (bk_node L J M mz) -> pNat N -> tm_ty L D J M mz N Y -> tm_ty L D J (ms M) mz (ms N) Y"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (next-op 4 (en-s 'bkS_enOpS) (bkA 4 3) (use-s 'p4cS_tyOpS) (use-s 'tm_defOpS))))
		(theorem F tm_tyOpT ((L D J M T N Y class))
			#"pNat M -> pNat T -> bk_isOp (bk_node L J M T) -> pNat N -> tm_ty L D J M T N Y -> tm_ty L D J M (ms T) (ms N) Y"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (next-op 5 (en-t 'bkS_enOpT) (bkA 5 4) (use-t 'p4cS_tyOpT) (use-t 'tm_defOpT))))
		(theorem F tm_tyKeepS ((L D J M N Y class))
			#"pNat M -> ~ bk_isOp (bk_node L J M mz) -> pNat N -> tm_ty L D J M mz N Y -> tm_ty L D J (ms M) mz N Y"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ty-next 4 (lambda (p) (en-lt (en-s 'bkS_enKeepS) p)) (use-s 'p4cS_tyKeepS) (use-s 'tm_defKeepS))))
		(theorem F tm_tyKeepT ((L D J M T N Y class))
			#"pNat M -> pNat T -> ~ bk_isOp (bk_node L J M T) -> pNat N -> tm_ty L D J M T N Y -> tm_ty L D J M (ms T) N Y"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ty-next 5 (lambda (p) (en-lt (en-t 'bkS_enKeepT) p)) (use-t 'p4cS_tyKeepT) (use-t 'tm_defKeepT))))
		(define (ty-res n e ty df)
			(bkE (- n 1)
				`(exp @ iand (iand ,(en-lt e '(La1i @ fgt_zeroLt bkS_enNat)) ,ty)
					(exp @ Lmpd (Lmpd anr (anwl anr))
						(!! eximd r @ !! eximd h @ !! eximd k @ anim2d @ exp @ mpbid (Lsyl tm_defCongO anr) (anwll ,df))))))
		(theorem F tm_tyResS ((L D J M Y class))
			#"pNat M -> p4c_resTy (bk_node L J M mz) Y -> (Y = ir_tMem ir_w64 -> tm_mem D (bk_node L J M mz)) -> tm_ty L D J (ms M) mz mz Y"
			(let ((op '(Lsyl p4cS_nresOp anlr)))
				(ty-res 3 `(sylc bkS_enOpS anll ,op) '(sylc p4cS_tyResS anll anlr) `(sylc tm_defResS anll ,op))))
		(theorem F tm_tyResT ((L D J M T Y class))
			#"pNat M -> pNat T -> p4c_resTy (bk_node L J M T) Y -> (Y = ir_tMem ir_w64 -> tm_mem D (bk_node L J M T)) -> tm_ty L D J M (ms T) mz Y"
			(let ((op '(Lsyl p4cS_nresOp anlr)))
				(ty-res 4 `(bkS_Tsyl3 bkS_enOpT an3l anllr ,op) '(bkS_Tsyl3 p4cS_tyResT an3l anllr anlr) `(bkS_Tsyl3 tm_defResT an3l anllr ,op))))
		(def F local tm_ext ((L J M T N Y class) (dummy o set)) wff #"E. o (tm_def L J M T N o /\ p4c_extraTy o Y)")
		# A typed index is an argument of its type, and a heap handle is direct
		(theorem F tm_setCong ((X Y class)) #"X = Y -> (ir_isSet X <-> ir_isSet Y)" (proof (by cong)))
		(theorem F tm_opSet ((X class)) #"bk_isOp X -> ir_isSet X"
			'(!! eex f @ !! eex a @ !! eex k @ mpbird tm_setCong (La1i (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))))
		(theorem F tm_tySplit ((L J M T N Y class))
			#"p4c_ty L J M T N Y -> bk_ty L J M T N Y \/ tm_ext L J M T N Y"
			(let
				((side
						(lambda (x inj)
							(let ((put (lambda (h e) `(Lsyl ,inj @ Lsyl (!! iex ,x) @ iand (Lsyl anl ,h) (iand (Lsyl anrl ,h) ,e)))))
								`(!! eex ,x @ Lmpd anrr @ eord (exp @ Lsyl orl @ Lsyl orl ,(put 'anl 'anr))
									(exp @ Lsyl orr @ !! opsUse o (Lsyl tm_opSet (Lsyl anlr anl)) @ Lsyl (!! iex o) @
										iand ,(put 'anll 'anr) (mpbird (Lsyl p4cS_nexCong anr) anlr)))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) `(eori (eori ,(side 'm 'orl) ,(side 't 'orr)) (Lsyl orl orr)))))
		(theorem F tm_tyArg ((L D J M T N Y class)) #"pNat N -> tm_ty L D J M T N Y -> p4c_arg L J M T (bk_num N) Y"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (let ((num '(Lsyl bkS_NnumCong (Lsyl Teqcom anrr))) (lt '(mpbird (Lsyl word_ltCongL anrr) (Lsyl anll (Lsyl anr anll)))))
				`(exp @ Lmpd (Lsyl tm_tySplit (Lsyl anlr anr)) @ eord
					(exp @ Lsyl orl @ !! opsUseNat n anll @ Lsyl (!! iex n) @ iand ,num (iand ,lt (mpbird (Lsyl bkS_ftyCongN anrr) anlr)))
					(exp @ Lsyl orr @ Lmpd anr @ !! eximd o @ anim1d @ exp @ !! opsUseNat n (Lsyl anl anll) @ Lsyl (!! iex n) @ iand ,num
						(iand (mpbird (Lsyl word_ltCongL anrr) (Lsyl anll (Lsyl anr (Lsyl anl anll)))) (mpbird (Lsyl tm_defCongN anrr) anlr)))))))
		(theorem F tm_tyDirect ((L D J M T N class) (bound r set))
			#"pNat N -> tm_ty L D J M T N (ir_tMem ir_w64) -> E. r p4c_direct L D J M T (bk_num N) r"
			(with-dummies (aux1 aux2 aux3 aux4) '(exp @ !! opsUseNat n anl @ Lmpd (Lmpd (La1i mEqId) (Lsyl anr anlr)) @ !! eximd r @ !! sem_eexd h @ !! sem_eexd k @ exp @
				iand (Lsyl anll anr) @ Lsyl (!! iex h) @ Lsyl (!! iex k) @ iand (Lsyl anlr anr) @ Lsyl (!! iex n) @
				iand (Lsyl bkS_NnumCong (Lsyl Teqcom (Lsyl anrr anl)))
					(iand (mpbird (Lsyl word_ltCongL (Lsyl anrr anl)) (Lsyl anll (Lsyl anlr anl))) (mpbird (Lsyl tm_defCongN (Lsyl anrr anl)) (Lsyl anr anr)))))))
)
