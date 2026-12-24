# The names of the arguments of a call, as the dialect lists them
(define-library (frontend lisp lower proof counted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend amd64-baseline proof tac) by-list ih)
		(only (frontend sx text terms) refl sym tr fst snd)
		(only (frontend lisp push letters) mp*)
		(only (frontend sx baseline proof tac) at up pS num)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof numbered) F) frontend/lisp/lower/proof/numbered:)
		(prefix (only (frontend lisp lower proof argnames) F) frontend/lisp/lower/proof/argnames:)
		(prefix (only (frontend lisp push dec) F) frontend/lisp/push/dec:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/counted"))
		(import-unit F frontend/lisp/lower/proof/numbered:F)
		(import-unit F frontend/lisp/lower/proof/argnames:F)
		(import-unit F frontend/lisp/push/dec:F)
		(define V 'xSetS)
		(define more-set `(ax_mp ,V skvSucSet))

		# -- 1 name in front of the others
		(def F local lzkArgOne ((A N Y class) (dummy q set)) wff #"A. q (pr N q e. A <-> q = Y)")
		(theorem F lzkArgOneI ((A N Y class) (bound x set)) #"lzOnly A N Y -> lzkArgOne A N Y" 'Lid)
		(define (row n y l) (str "((T = pr " n " (pr " y " " l ") /\\ lzkArgOne A " n " " y ") /\\ pr (ms " n ") " l " e. I)"))
		(define row-text (str "E. n ((T = pr n mz /\\ n = R) \\/ E. x E. l " (row "n" "x" "l") ")"))
		(theorem F lzkArgRowI ((A R I T class) (bound n x l set)) (str row-text " -> lz_argRow A R I T") 'Lid)
		(theorem F lzkArgNamesI ((A R I J class)) #"sx_ind (lz_argRule A R) (pr I J) -> lz_argNames A R I J" 'Lid)
		(theorem F lzkArgRowC ((A I T N Y K M Z L class)) (str #"N = M /\ (Y = Z /\ K = L) -> (" (row "N" "Y" "K") " <-> " (row "M" "Z" "L") ")") (proof (by congr)))
		(theorem F lzkArgSlot ((A R I T N Y K class) (hN #"xSet N") (hY #"xSet Y") (hK #"xSet K")) (str (row "N" "Y" "K") " -> lz_argRow A R I T")
			`(!! opsUse n (La1i hN) (!! opsUse x (La1i hY) (!! opsUse l (La1i hK)
				(Lsyl (!! lzkArgRowI n x l) (Lsyl (!! iex n) (orrd (Lsyl (!! iex x) (Lsyl (!! iex l)
					(mpbird (Lsyl lzkArgRowC (iand ,(at 3 1) (iand ,(at 3 2) anr))) ,(up 3)))))))))))
		(theorem F lzkArgMore ((A R N Y K class) (hN #"xSet N") (hY #"xSet Y") (hK #"xSet K"))
			#"lzOnly A N Y /\ lz_argNames A R (ms N) K -> lz_argNames A R N (pr Y K)"
			`(Lsyl lzkArgNamesI (Lmpd (La1i ,(pS 'hN 'hY 'hK)) (Lmpd anr (!! sx_indI1c x1 y1 (exp (exp (!! iald i (exp
				(Lsyl (bi2i lzArgEdge) (Lsyl (lzkArgSlot hN hY hK) (iand (iand ,(at 3 2) (Lsyl (!! lzkArgOneI x) ,(fst (up 3)))) (Lsyl sktMem (iand ,(at 3 1) anr))))))))))))))
		(theorem F lzkArgEndC ((T N M R class)) #"N = M -> ((T = pr N mz /\ N = R) <-> (T = pr M mz /\ M = R))" (proof (by congr)))
		(theorem F lzkArgEnd ((A R N class) (hN #"xSet N")) #"N = R -> lz_argNames A R N mz"
			`(Lsyl lzkArgNamesI (Lmpd (La1i ,(pS 'hN (num 0))) (!! sx_indI0c y1 (exp (!! iald i (Lsyl (bi2i lzArgEdge)
				(!! opsUse n (La1i hN) (Lsyl (!! lzkArgRowI n x l) (Lsyl (!! iex n) (orld (mpbird (Lsyl lzkArgEndC anr) (iand ,(at 2 1) ,(up 2))))))))))))))

		# -- The induction over the list
		(define (naming i l) (str "pNat " i " /\\ (lzkRest A " i " (sxd_nats " l ") /\\ pAdd " i " (natv (list_len " l ")) = R) -> lz_argNames A R " i " (lpd_list " l ")"))
		(def F local lzkNaming ((A R L class) (dummy i set)) wff (str "A. i (" (naming "i" "L") ")"))
		(theorem F lzkNamingI ((A R L class) (bound i set)) (str "A. i (" (naming "i" "L") ") -> lzkNaming A R L") 'Lid)
		(theorem F lzkNamingE ((A R L class) (bound i set)) (str "lzkNaming A R L -> (" (naming "i" "L") ")") '(!! eal i))
		(theorem F lzkNamingC ((A R L M class)) #"L = M -> (lzkNaming A R L <-> lzkNaming A R M)" (proof (by congr)))
		(theorem F lzkNamingAtC ((A R L I J class)) (str "I = J -> ((" (naming "I" "L") ") <-> (" (naming "J" "L") "))") (proof (by congr)))
		(theorem F lzkNamingAt ((A R L I class) (hI #"xSet I")) (str "lzkNaming A R L -> (" (naming "I" "L") ")")
			`(!! opsUse i (La1i hI) (mpbid (Lsyl lzkNamingAtC anr) (Lsyl (!! lzkNamingE i) anl))))
		(theorem F lzkArgNamesC ((A R N J K class)) #"J = K -> (lz_argNames A R N J <-> lz_argNames A R N K)" (proof (by congr)))
		(theorem F lzkLenNone () #"natv (list_len sx_Nil) = mz"
			(list 'ax_mp 'tru (tr `(Lsyl natvEq ,(mp* 'lzkLenNil `(Lsyl ,(mp* 'sx_isListSized '(La1i sxt_NatSized) 'Lid) (La1i sx_isList_Nil)))) '(La1i natv_Z))))
		(theorem F lzkLenMore ((H L class)) #"sx_isNat H /\ sx_isList sxt_Nat L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			(tr `(Lsyl natvEq ,(mp* 'lzkLenCons '(Lsyl sx_indSet anl) '(Lsyl sx_indSet anr)
					`(Lsyl ,(mp* 'sx_isListSized '(La1i sxt_NatSized) 'Lid) (sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr))))
				'(Lsyl sxa_incV (Lsyl lzkLenTy anr))))
		(theorem F lzkNamingAll ((A R L class)) #"sx_isList sxt_Nat L -> lzkNaming A R L"
			(let* ((x-nat `(Lsyl sx_isNat_elE (Lsyl sx_elOf ,(at 4 1)))) (l-list (at 4 2)) (i-nat (fst 'anr))
					(rest `(mpbid (Lsyl lzkRestC (iand ,refl ,(mp* 'sxd_natsCons x-nat l-list))) ,(fst (snd 'anr)))))
				(list 'ax_mp 'tru (by-list 'lzkNamingC
					`(Lsyl (!! lzkNamingI i) (!! iald i (exp (mpbird (Lsyl lzkArgNamesC (La1i lpd_listNil)) (Lsyl (lzkArgEnd ,V)
						,(tr (sym `(Lsyl pAdd0 ,i-nat)) (tr '(Lsyl lzkAddC2 (La1i (ax_mp lzkLenNone Teqcom))) (snd (snd 'anr)))))))))
					`(Lsyl (!! lzkNamingI i) (!! iald i (exp (mpbird (Lsyl lzkArgNamesC ,(mp* 'lpd_listCons x-nat l-list))
						(Lsyl (lzkArgMore ,V sxd_natvSet sxd_spSet) (iand (Lsyl lzkHere (iand ,i-nat ,rest))
							(Lmpd (iand (Lsyl pSuccNat ,i-nat) (iand (Lsyl lzkNext (iand ,i-nat ,rest))
									,(tr `(Lsyl lzkAddUp (iand ,i-nat (Lsyl natvNat (Lsyl lzkLenTy ,l-list))))
										(tr `(Lsyl lzkAddC2 ,(sym `(Lsyl lzkLenMore (iand ,x-nat ,l-list)))) (snd (snd 'anr))))))
								(Lsyl (lzkNamingAt ,more-set) ,(ih 'lzkNamingC 4)))))))))))))

		(theorem F lzkCallI ((A L N class) (bound p x set)) (flat #"(pNat N /\ paLT N u8000000) /\
			(A. p A. x (pr p x e. A -> (pNat p /\ ~ p = mz) /\ paLT p (ms N)) /\ lz_argNames A (ms N) u1 L) -> lz_callArgs A L N") 'Lid)
		(define len-nat '(Lsyl natvNat (Lsyl lzkLenTy anl)))
		(theorem F pub lz_listedArgs ((L class))
			#"sx_isList sxt_Nat L /\ paLT (natv (list_len L)) u8000000 -> lz_callArgs (sxd_from1 (sxd_nats L)) (lpd_list L) (natv (list_len L))"
			`(Lsyl (!! lzkCallI p x) (iand (iand ,len-nat anr) (iand (Lsyl (!! lz_listedKeys p x) anl)
				(Lmpd (iand (La1i ,(bkM-nat 1)) (iand (La1i lzkFirst) (Lsyl lzkOneAdd ,len-nat)))
					(Lsyl (lzkNamingAt ,(num 1)) (Lsyl lzkNamingAll anl)))))))))
