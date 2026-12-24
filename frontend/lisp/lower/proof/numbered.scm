# The names of a list from the number 1 on, and the slots that the pass writes for them
(define-library (frontend lisp lower proof numbered)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend amd64-baseline proof tac) by-list ih)
		(only (frontend sx text terms) refl sym tr fst snd)
		(only (frontend lisp push letters) mp* is-nat value)
		(only (frontend sx baseline proof tac) at up pth note uses case-ex map-ex pS num)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof cells) set-slot-set)
		(prefix (only (bootstrap sx rec lind) F) bootstrap/sx/rec/lind:)
		(prefix (only (frontend lisp lower proof written) F) frontend/lisp/lower/proof/written:)
		(prefix (only (frontend lisp lower proof fill) F) frontend/lisp/lower/proof/fill:)
		(prefix (only (frontend lisp lower proof saved) F) frontend/lisp/lower/proof/saved:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/numbered"))
		(import-unit F frontend/lisp/lower/proof/written:F)
		(import-unit F bootstrap/sx/rec/lind:F)
		(import-unit F frontend/lisp/lower/proof/fill:F)
		(import-unit F frontend/lisp/lower/proof/saved:F)
		(define V 'xSetS)
		(define (all . ps) (foldr (λ (p q) (if q `(iand ,p ,q) p)) #false ps))
		(define cell '(La1i (!! sxd_consAt j)))
		(define first '(La1i (!! sxd_from1At j)))
		(define nats-set '(La1i sxd_natvSet))
		(define (elem p) `(Lsyl sx_isNat_elE (Lsyl sx_elOf ,p)))

		# -- The numbers below K have a name in D, and no others
		(def F local lzkCount ((D K class) (dummy p x set)) wff #"A. p (E. x pr p x e. D <-> pNat p /\ paLT p K)")
		(theorem F lzkCountI ((D K class) (bound p x set)) #"A. p (E. x pr p x e. D <-> pNat p /\ paLT p K) -> lzkCount D K" 'Lid)
		(theorem F lzkCountAt ((D K class) (bound p x set)) #"lzkCount D K -> (E. x pr p x e. D <-> pNat p /\ paLT p K)" '(!! eal p))
		(theorem F lzkCountC ((D E K L class)) #"D = E /\ K = L -> (lzkCount D K <-> lzkCount E L)" (proof (by congr)))
		(theorem F lzkCountNone () #"lzkCount mz mz"
			`(ax_mp (!! ax_gen p (ax_mp tru (ibid (La1i (!! eex x lzkNone)) (La1i (Lsyl lzNoLess anr))))) (!! lzkCountI p x)))
		(theorem F lzkCountMore ((H D K class) (hH #"ws_isSet H")) #"pNat K /\ lzkCount D K -> lzkCount (sxd_cons H D) (ms K)"
			(let ((has (λ (k q) `(Lsyl (!! lzkCountAt ,q x) ,(snd (up k))))))
				`(Lsyl (!! lzkCountI p x) (!! iald p (ibid
					(!! opsElim x (exp
						(Lmpd (mpbid ,cell anr) (eord
							(exp (iand (mpbird (Lsyl bNatCong ,(fst 'anr)) (La1i pZeroNat)) (mpbird (Lsyl lzkUnderC ,(fst 'anr)) (Lsyl lzkZeroUnder ,(fst (up 2))))))
							,(case-ex '(j)
								(note `(mpbid ,(has 2 'j) (Lsyl (!! iex x) ,(snd 'anr)))
									`(iand (mpbird (Lsyl bNatCong ,(fst (at 3 2))) (Lsyl pSuccNat ,(fst 'anr)))
										(mpbird (Lsyl lzkUnderC ,(fst (at 3 2))) (Lsyl lzkUnderMore (iand (iand ,(fst 'anr) ,(fst (up 3))) ,(snd 'anr)))))))))))
					(exp (Lmpd (Lsyl (!! lzkNumberE j) (Lsyl lzkNumberAll ,(fst 'anr))) (eord
						(exp (!! xPut x hH (mpbird ,cell (orld (iand ,(at 3 2) anr)))))
						,(case-ex '(j)
							(map-ex '(x) `(mpbird ,(has 2 'j) (iand ,(fst 'anr)
									(Lsyl lzkUnderLess (iand (iand ,(fst 'anr) ,(fst (up 2))) (mpbid (Lsyl lzkUnderC ,(snd 'anr)) ,(snd (at 2 1)))))))
								`(mpbird ,cell (orrd (Lsyl (!! iex j) (iand ,(snd (at 3 2)) anr))))))))))))))
		(generate F (λ (env mutation)
			(list
				(equation env '(lzkLenNil () ((sx_sized (sx_Nil))) (list_len (sx_Nil))))
				(equation env '(lzkLenCons (H L) ((ws_isSet H) (ws_isSet L) (sx_sized (sx_Cons H L))) (list_len (sx_Cons H L))) 'nat_inc)
				(equation env '(lzkFillNil (I X K) ((ws_isSet I) (ws_isSet X) (ws_isSet K) (sx_sized (sx_Nil))) (s_lz_fill (sx_Nil) I X K)))
				(equation env '(lzkFillCons (H L I X K) ((ws_isSet H) (ws_isSet L) (ws_isSet I) (ws_isSet X) (ws_isSet K) (sx_sized (sx_Cons H L)))
					(s_lz_fill (sx_Cons H L) I X K)) 's_lz_set 's_lz_to 'nat_inc))))
		(define (sized p) `(Lsyl ,(mp* 'sx_isListSized '(La1i sxt_NatSized) 'Lid) ,p))
		(theorem F lzkLenTy ((L class)) #"sx_isList sxt_Nat L -> sx_isNat (list_len L)" (mp* 'list_lenTy 'Lid '(La1i sxt_NatSized)))
		(theorem F lzkNamedC ((L M class)) #"L = M -> (lzkCount (sxd_nats L) (natv (list_len L)) <-> lzkCount (sxd_nats M) (natv (list_len M)))" (proof (by congr)))
		(define x-nat (elem (at 3 1)))
		(define l-list (at 3 2))
		(define cell-list `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at 3 1)) ,l-list))
		(theorem F lzkNamed ((L class)) #"sx_isList sxt_Nat L -> lzkCount (sxd_nats L) (natv (list_len L))"
			(list 'ax_mp 'tru (by-list 'lzkNamedC
				`(mpbird (Lsyl lzkCountC (iand (La1i sxd_natsNil) ,(tr `(Lsyl natvEq ,(mp* 'lzkLenNil (sized '(La1i sx_isList_Nil)))) '(La1i natv_Z)))) (La1i lzkCountNone))
				`(mpbird (Lsyl lzkCountC (iand ,(mp* 'sxd_natsCons x-nat l-list)
						,(tr `(Lsyl natvEq ,(mp* 'lzkLenCons `(Lsyl sx_indSet ,x-nat) `(Lsyl sx_indSet ,l-list) (sized cell-list)))
							`(Lsyl sxa_incV (Lsyl lzkLenTy ,l-list)))))
					(Lsyl (lzkCountMore sxd_natvSet) (iand (Lsyl natvNat (Lsyl lzkLenTy ,l-list)) ,(ih 'lzkNamedC 3)))))))

		# -- From 1 on
		(theorem F lzkAbove ((D K class) (p set) (bound x set)) #"pNat K /\ lzkCount D K -> pr p x e. sxd_from1 D -> (pNat p /\ ~ p = mz) /\ paLT p (ms K)"
			`(exp (Lmpd (mpbid ,first anr) ,(case-ex '(j)
				(note `(mpbid (Lsyl (!! lzkCountAt j x) ,(snd (up 2))) (Lsyl (!! iex x) ,(snd 'anr)))
					`(iand (iand (mpbird (Lsyl bNatCong ,(fst (at 3 2))) (Lsyl pSuccNat ,(fst 'anr))) (mpbird (Lsyl (noteqd Teqeq1) ,(fst (at 3 2))) (Lsyl pPeano1 ,(fst 'anr))))
						(mpbird (Lsyl lzkUnderC ,(fst (at 3 2))) (Lsyl lzkUnderMore (iand (iand ,(fst 'anr) ,(fst (up 3))) ,(snd 'anr))))))))))
		(theorem F lzkBelow ((D K class) (p set) (bound x set)) #"pNat K /\ lzkCount D K -> (pNat p /\ ~ p = mz) /\ paLT p (ms K) -> E. x pr p x e. sxd_from1 D"
			`(exp (Lmpd (Lsyl (!! lzkNumberE j) (Lsyl lzkNumberAll ,(pth 'anr 'anl 'anl))) (eord
				(exp (sylc absurd ,(pth (at 2 1) 'anl 'anr) anr))
				,(case-ex '(j)
					(map-ex '(x) `(mpbird (Lsyl (!! lzkCountAt j x) ,(snd (up 2))) (iand ,(fst 'anr)
							(Lsyl lzkUnderLess (iand (iand ,(fst 'anr) ,(fst (up 2))) (mpbid (Lsyl lzkUnderC ,(snd 'anr)) ,(snd (at 2 1)))))))
						`(mpbird ,first (Lsyl (!! iex j) (iand ,(snd (at 3 2)) anr)))))))))
		(define len-nat '(Lsyl natvNat lzkLenTy))
		(theorem F pub lz_listedKeys ((L class) (bound p x set))
			#"sx_isList sxt_Nat L -> A. p A. x (pr p x e. sxd_from1 (sxd_nats L) -> (pNat p /\ ~ p = mz) /\ paLT p (ms (natv (list_len L))))"
			`(!! iald p (!! iald x (Lsyl (!! lzkAbove x) (iand ,len-nat lzkNamed)))))
		(theorem F lzkTakesI ((A R class) (bound p x set)) (flat #"((pNat R /\ paLT R word_mod64) /\ ~ R = mz) /\
			(A. p A. x (pr p x e. A -> (pNat p /\ ~ p = mz) /\ paLT p R) /\ A. p ((pNat p /\ ~ p = mz) /\ paLT p R -> E. x pr p x e. A)) -> lz_savesAll A R") 'Lid)
		(theorem F pub lz_listedTakes ((L class))
			#"sx_isList sxt_Nat L /\ paLT (ms (natv (list_len L))) word_mod64 -> lz_savesAll (sxd_from1 (sxd_nats L)) (ms (natv (list_len L)))"
			`(Lsyl (!! lzkTakesI p x) (iand (iand (iand (Lsyl pSuccNat (Lsyl ,len-nat anl)) anr) (Lsyl pPeano1 (Lsyl ,len-nat anl)))
				(iand (Lsyl (!! lz_listedKeys p x) anl) (!! iald p (Lsyl (!! lzkBelow x) (iand (Lsyl ,len-nat anl) (Lsyl lzkNamed anl))))))))

		# -- The names D of A from the number N on
		(def F local lzkRest ((A N D class) (dummy j x set)) wff #"A. j A. x (pNat j -> (pr (pAdd N j) x e. A <-> pr j x e. D))")
		(theorem F lzkRestI ((A N D class) (bound j x set)) #"A. j A. x (pNat j -> (pr (pAdd N j) x e. A <-> pr j x e. D)) -> lzkRest A N D" 'Lid)
		(theorem F lzkRestE ((A N D class) (bound j x set)) #"lzkRest A N D -> pNat j -> (pr (pAdd N j) x e. A <-> pr j x e. D)" '(Lsyl (!! eal x) (!! eal j)))
		(theorem F lzkRestC ((A N M D E class)) #"N = M /\ D = E -> (lzkRest A N D <-> lzkRest A M E)" (proof (by congr)))
		(theorem F lzkMemC ((A P Q X class)) #"P = Q -> (pr P X e. A <-> pr Q X e. A)" (proof (by congr)))
		(theorem F lzkRestAtC ((A N D I J class) (x set)) #"I = J -> ((pr (pAdd N I) x e. A <-> pr I x e. D) <-> (pr (pAdd N J) x e. A <-> pr J x e. D))" (proof (by congr)))
		(theorem F lzkRestAt ((A N D J class) (bound x set) (hJ #"xSet J")) #"lzkRest A N D /\ pNat J -> (pr (pAdd N J) x e. A <-> pr J x e. D)"
			`(!! opsUse j (La1i hJ) (mpbid (Lsyl lzkRestAtC anr)
				(Lmpd (mpbird (Lsyl bNatCong anr) ,(snd 'anl)) (Lsyl (!! lzkRestE j x) ,(fst 'anl))))))
		(theorem F lzkSame ((i j set)) #"pNat i /\ ms i = ms j -> i = j"
			`(mpbid ,(mp* 'pPeano2 'anl `(Lsyl lzPredNat (mpbid (Lsyl bNatCong anr) (Lsyl pSuccNat anl)))) anr))
		(theorem F lzkShift ((D class) (j x set) (bound k set)) #"pNat j -> (E. k (ms j = ms k /\ pr k x e. D) <-> pr j x e. D)"
			`(ibid (!! opsElim k (exp (mpbird (Lsyl lzkMemC (Lsyl lzkSame (iand anl ,(fst 'anr)))) ,(snd 'anr))))
				(exp (!! xPut k ,V (iand (Lsyl Tsuceq ,(sym 'anr)) (mpbird (Lsyl lzkMemC anr) ,(at 2 1)))))))
		(theorem F lzkOneAdd ((J class)) #"pNat J -> pAdd u1 J = ms J" (proof (by lia)))
		(define (at-number set side) (str "pr I x e. " set " D <-> " side))
		(define from-row (at-number "sxd_from1" #"E. k (I = ms k /\ pr k x e. D)"))
		(define cons-row (at-number "sxd_cons H" #"I = mz /\ x = H \/ E. k (I = ms k /\ pr k x e. D)"))
		(define from-row2 #"pr J x e. sxd_from1 D <-> E. k (J = ms k /\ pr k x e. D)")
		(define cons-row2 #"pr J x e. sxd_cons H D <-> J = mz /\ x = H \/ E. k (J = ms k /\ pr k x e. D)")
		(theorem F lzkFromC ((D I J class) (x set) (bound k set)) (str "I = J -> ((" from-row ") <-> (" from-row2 "))") (proof (by congr)))
		(theorem F lzkConsC ((H D I J class) (x set) (bound k set)) (str "I = J -> ((" cons-row ") <-> (" cons-row2 "))") (proof (by congr)))
		(define (row-at cong row) `(ax_mp tru (!! opsUse i (La1i hI) (mpbid (Lsyl (!! ,cong k) anr) (La1i (!! ,row k))))))
		(theorem F lzkFromIs ((D I class) (x set) (bound k set) (hI #"xSet I")) from-row (row-at 'lzkFromC 'sxd_from1At))
		(theorem F lzkConsIs ((H D I class) (x set) (bound k set) (hI #"xSet I")) cons-row (row-at 'lzkConsC 'sxd_consAt))
		(define more-set `(ax_mp ,V skvSucSet))
		(define none-set (num 0))
		(theorem F lzkFirst ((D class)) #"lzkRest (sxd_from1 D) u1 D"
			`(ax_mp (!! ax_gen j (!! ax_gen x (bitrd (Lsyl lzkMemC lzkOneAdd) (bitrd (La1i (!! lzkFromIs k ,more-set)) (!! lzkShift k))))) (!! lzkRestI j x)))
		(theorem F lzkConsDown ((H D class) (j x set)) #"pNat j -> (pr (ms j) x e. sxd_cons H D <-> pr j x e. D)"
			`(bitrd (La1i (!! lzkConsIs k ,more-set)) (bitrd
				(ibid (exp (Lmpd anr (eord (exp (sylc absurd (Lsyl pPeano1 ,(up 2)) ,(fst 'anr))) (exp anr)))) (exp (orrd anr)))
				(!! lzkShift k))))
		(theorem F lzkConsHead ((H D class) (q set)) #"pr mz q e. sxd_cons H D <-> q = H"
			(list 'ax_mp 'tru `(ibid
				(exp (Lmpd (mpbid (La1i (!! lzkConsIs k ,none-set)) anr) (eord (exp ,(snd 'anr)) ,(case-ex '(k)
					`(sylc absurd (Lsyl pPeano1 (Lsyl lzPredNat (mpbid (Lsyl bNatCong ,(fst 'anr)) (La1i pZeroNat)))) ,(sym (fst 'anr)))))))
				(exp (mpbird (La1i (!! lzkConsIs k ,none-set)) (orld (iand ,refl anr)))))))
		(theorem F lzkNext ((A N H D class)) #"pNat N /\ lzkRest A N (sxd_cons H D) -> lzkRest A (ms N) D"
			`(Lsyl (!! lzkRestI j x) (!! iald j (!! iald x (exp
				(bitrd (Lsyl lzkMemC (Lsyl lzkAddUp (iand ,(fst 'anl) anr)))
					(bitrd (Lsyl (!! lzkRestAt x ,more-set) (iand ,(snd 'anl) (Lsyl pSuccNat anr))) (Lsyl lzkConsDown anr))))))))
		(theorem F lzkOnlyI ((A I Y class) (bound x set)) #"A. x (pr I x e. A <-> x = Y) -> lzOnly A I Y" 'Lid)
		(theorem F lzkHere ((A N H D class)) #"pNat N /\ lzkRest A N (sxd_cons H D) -> lzOnly A N H"
			`(Lsyl (!! lzkOnlyI q) (!! iald q
				(bitrd (Lsyl lzkMemC ,(sym '(Lsyl pAdd0 anl))) (bitrd (Lsyl (!! lzkRestAt q ,none-set) (iand anr (La1i pZeroNat))) (La1i lzkConsHead))))))

		# -- 1 slot in front of the others
		(def F local lzkKeys ((A class) (dummy p x set)) wff #"A. p A. x (pr p x e. A -> pNat p)")
		(theorem F lzkKeysI ((A class) (bound p x set)) #"A. p A. x (pr p x e. A -> pNat p) -> lzkKeys A" 'Lid)
		(theorem F lzkKeysE ((A class) (bound p x set)) #"lzkKeys A -> pr p x e. A -> pNat p" '(Lsyl (!! eal x) (!! eal p)))
		(def F local lzkLeft ((A I class) (dummy p x set)) wff #"E. p E. x (pr p x e. A /\ ~ paLT p I)")
		(theorem F lzkLeftE ((A I class) (bound p x set)) #"lzkLeft A I -> E. p E. x (pr p x e. A /\ ~ paLT p I)" 'Lid)
		(theorem F lzkDoneI ((A I class) (bound p x set)) #"~ E. p E. x (pr p x e. A /\ ~ paLT p I) -> lzDone A I" 'Lid)
		(theorem F lzkLeftIs ((A I class) (bound p x set)) #"lzkLeft A I <-> E. p E. x (pr p x e. A /\ ~ paLT p I)" 'biid)
		(theorem F lzkNoneLeft ((A N class)) #"(pNat N /\ lzkKeys A) /\ lzkRest A N mz -> lzDone A N"
			`(Lsyl (!! lzkDoneI p x) (Lsyl (bi1i (ax_mp (!! lzkLeftIs p x) noteq)) (casesd
				(exp ,(uses '(p x) '(Lsyl (!! lzkLeftE p x) anr)
					(uses '(j) `(Lsyl (!! skmGap j) (iand (iand ,(pth (up 2) 'anl 'anl) (Lmpd ,(fst 'anr) (Lsyl (!! lzkKeysE p x) ,(pth (up 2) 'anl 'anr)))) ,(snd 'anr)))
						`(Lsyl lzkNone (mpbid (Lsyl (!! lzkRestAt x ,V) (iand ,(snd (up 3)) (Lsyl indNatCv ,(fst 'anr))))
							(mpbird (Lsyl lzkMemC ,(snd 'anr)) ,(fst (at 3 2))))))))
				(exp anr)))))
		(theorem F lzkRowI ((F2 A E I T class) (bound n set)) #"E. n ((T = pr n E /\ lzDone A n) \/ lzFillStep F2 A I T n) -> lz_fillRow F2 A E I T" 'Lid)
		(define step-text #"E. x E. k ((T = pr J (lz_setSlot F2 J (lz_free x) k) /\ lzOnly A J x) /\ pr (ms J) k e. I)")
		(theorem F lzkStepI ((F2 A I T J class) (bound x k set)) (str step-text " -> lzFillStep F2 A I T J") 'Lid)
		(theorem F lzkFillsI ((F2 A E I J class)) #"sx_ind (lz_fillRule F2 A E) (pr I J) -> lz_fills F2 A E I J" 'Lid)
		(theorem F lzkEndC ((A E T N M class)) #"N = M -> ((T = pr N E /\ lzDone A N) <-> (T = pr M E /\ lzDone A M))" (proof (by congr)))
		(theorem F lzkFillsEnd ((F2 A E N class) (hN #"xSet N") (hE #"xSet E")) #"lzDone A N -> lz_fills F2 A E N E"
			`(Lsyl lzkFillsI (Lmpd (La1i ,(pS 'hN 'hE)) (!! sx_indI0c y1 (exp (!! iald i (Lsyl (bi2i lzFillEdge)
				(!! opsUse n (La1i hN) (Lsyl (!! lzkRowI n) (Lsyl (!! iex n) (orld (mpbird (Lsyl lzkEndC anr) (iand ,(at 2 1) ,(up 2))))))))))))))
		(define (slot-row n x k t i) (str "(" t " = pr " n " (lz_setSlot F2 " n " (lz_free " x ") " k #") /\ lzOnly A " n " " x #") /\ pr (ms " n ") " k " e. " i))
		(theorem F lzkSlotC ((F2 A I T N Y K M Z L class)) (str #"N = M /\ (Y = Z /\ K = L) -> ((" (slot-row "N" "Y" "K" "T" "I") ") <-> (" (slot-row "M" "Z" "L" "T" "I") "))") (proof (by congr)))
		(theorem F lzkSlotRow ((F2 A E I T N Y K class) (hN #"xSet N") (hY #"xSet Y") (hK #"xSet K")) (str (slot-row "N" "Y" "K" "T" "I") " -> lz_fillRow F2 A E I T")
			`(!! opsUse n (La1i hN) (!! opsUse x (La1i hY) (!! opsUse k (La1i hK)
				(Lsyl (!! lzkRowI n) (Lsyl (!! iex n) (orrd (Lsyl (!! lzkStepI x k) (Lsyl (!! iex x) (Lsyl (!! iex k)
					(mpbird (Lsyl lzkSlotC (iand ,(at 3 1) (iand ,(at 3 2) anr))) ,(up 3))))))))))))
		(theorem F lzkSlotMore ((A E M N Y K class) (hN #"xSet N") (hY #"xSet Y") (hK #"xSet K"))
			#"lzOnly A N Y /\ lz_fills (lz_free M) A E (ms N) K -> lz_fills (lz_free M) A E N (lz_setSlot (lz_free M) N (lz_free Y) K)"
			`(Lsyl lzkFillsI (Lmpd (La1i ,(pS 'hN (set-slot-set 'ldrAddSet 'hN 'ldrAddSet 'hK))) (Lmpd anr (!! sx_indI1c x1 y1 (exp (exp (!! iald i (exp
				(Lsyl (bi2i lzFillEdge) (Lsyl (lzkSlotRow hN hY hK) (iand (iand ,(at 3 2) ,(fst (up 3))) (Lsyl sktMem (iand ,(at 3 1) anr))))))))))))))

		# -- The induction over the list
		(define filled #"lz_fills (lz_free (natv N)) A (yod_term K)")
		(def F local lzkFilling ((N K A L class) (dummy i set)) wff
			(str #"A. i (sx_isNat i /\ lzkRest A (natv i) (sxd_nats L) -> " filled " (natv i) (yod_term (s_lz_fill L i (s_lz_to N) K)))"))
		(theorem F lzkFillingI ((N K A L class) (bound i set))
			(str #"A. i (sx_isNat i /\ lzkRest A (natv i) (sxd_nats L) -> " filled " (natv i) (yod_term (s_lz_fill L i (s_lz_to N) K))) -> lzkFilling N K A L") 'Lid)
		(theorem F lzkFillingE ((N K A L class) (bound i set))
			(str #"lzkFilling N K A L -> (sx_isNat i /\ lzkRest A (natv i) (sxd_nats L) -> " filled " (natv i) (yod_term (s_lz_fill L i (s_lz_to N) K)))") '(!! eal i))
		(theorem F lzkFillingC ((N K A L M class)) #"L = M -> (lzkFilling N K A L <-> lzkFilling N K A M)" (proof (by congr)))
		(theorem F lzkFillingAtC ((N K A L I J class))
			(str #"I = J -> ((sx_isNat I /\ lzkRest A (natv I) (sxd_nats L) -> " filled " (natv I) (yod_term (s_lz_fill L I (s_lz_to N) K))) <-> "
				#"(sx_isNat J /\ lzkRest A (natv J) (sxd_nats L) -> " filled " (natv J) (yod_term (s_lz_fill L J (s_lz_to N) K))))") (proof (by congr)))
		(theorem F lzkFillingAt ((N K A L I class))
			(str #"lzkFilling N K A L /\ (sx_isNat I /\ lzkRest A (natv I) (sxd_nats L)) -> " filled " (natv I) (yod_term (s_lz_fill L I (s_lz_to N) K))")
			`(Lmpd anr (!! opsUse i (Lsyl sx_indSet ,(fst 'anr)) (mpbid (Lsyl lzkFillingAtC anr) (Lsyl (!! lzkFillingE i) ,(fst 'anl))))))
		(theorem F lzkFillsC ((F2 A E N M J L class)) #"N = M /\ J = L -> (lz_fills F2 A E N J <-> lz_fills F2 A E M L)" (proof (by congr)))
		(theorem F lzkTermC ((K L class)) #"K = L -> yod_term K = yod_term L" (proof (by congr)))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define (to-ty p) `(Lsyl ,(mp* 's_lz_toTy 'Lid) ,p))
		(define (base-nat k) (pth (up k) 'anl 'anl))
		(define (base-term k) (pth (up k) 'anl 'anr))
		(define term-set '(La1i sxd_trSet))
		(theorem F lzkFillingAll ((N K A L class)) #"(sx_isNat N /\ sx_isOTerm K) /\ lzkKeys A -> sx_isList sxt_Nat L -> lzkFilling N K A L"
			(by-list 'lzkFillingC
				`(Lsyl (!! lzkFillingI i) (!! iald i (exp
					(mpbird (Lsyl lzkFillsC (iand ,refl (Lsyl lzkTermC
							,(mp* 'lzkFillNil (set-of (fst 'anr)) (set-of (to-ty (base-nat 1))) (set-of (base-term 1)) (sized '(La1i sx_isList_Nil))))))
						(Lsyl (lzkFillsEnd sxd_natvSet sxd_trSet) (Lsyl lzkNoneLeft (iand (iand (Lsyl natvNat ,(fst 'anr)) ,(snd 'anl))
							(mpbid (Lsyl lzkRestC (iand ,refl (La1i sxd_natsNil))) ,(snd 'anr)))))))))
				(let* ((x (elem (at 4 1))) (l (at 4 2)) (i (fst 'anr)) (n (base-nat 4)) (k (base-term 4)) (inc `(Lsyl nat_incTy ,i)) (i-nat `(Lsyl natvNat ,i))
						(more (mp* 's_lz_fillTy l inc (to-ty n) k)) (rest `(mpbid (Lsyl lzkRestC (iand ,refl ,(mp* 'sxd_natsCons x l))) ,(snd 'anr))) (inc-is `(Lsyl sxa_incV ,i)))
					`(Lsyl (!! lzkFillingI i) (!! iald i (exp
						(mpbird (Lsyl lzkFillsC (iand ,refl
								,(tr `(Lsyl lzkTermC ,(mp* 'lzkFillCons (set-of x) (set-of l) (set-of i) (set-of (to-ty n)) (set-of k)
											(sized `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at 4 1)) ,l))))
										(tr `(Lsyl lz_writtenSet (iand (iand (iand ,i ,(to-ty x)) ,(to-ty n)) ,more))
											`(Lsyl lzkSetC (iand (Lsyl lz_toFree ,n) (iand ,refl (Lsyl lz_toFree ,x))))))))
							(Lsyl (lzkSlotMore sxd_natvSet sxd_natvSet sxd_trSet) (iand (Lsyl lzkHere (iand ,i-nat ,rest))
								(mpbid (Lsyl lzkFillsC (iand ,inc-is ,refl)) (Lsyl lzkFillingAt (iand ,(ih 'lzkFillingC 4) (iand ,inc
									(mpbird (Lsyl lzkRestC (iand ,inc-is ,refl)) (Lsyl lzkNext (iand ,i-nat ,rest))))))))))))))))
		(theorem F lzkListKeys ((L class)) #"sx_isList sxt_Nat L -> lzkKeys (sxd_from1 (sxd_nats L))"
			`(Lsyl (!! lzkKeysI p x) (!! iald p (!! iald x (exp (Lsyl anl (Lsyl anl (Lmpd anr (Lsyl (!! lzkAbove x) (iand (Lsyl ,len-nat anl) (Lsyl lzkNamed anl)))))))))))
		(theorem F pub lz_writtenFill ((L N K class))
			#"(sx_isList sxt_Nat L /\ sx_isNat N) /\ sx_isOTerm K -> lz_fills (lz_free (natv N)) (sxd_from1 (sxd_nats L)) (yod_term K) u1 (yod_term (s_lz_fill L (sx_B1 sx_Z) (s_lz_to N) K))"
			(let ((l '(Lsyl anl anl)) (one `(La1i ,(value 1))))
				`(mpbid (Lsyl lzkFillsC (iand ,one ,refl)) (Lsyl lzkFillingAt (iand
					,(mp* 'lzkFillingAll `(iand (iand (Lsyl anr anl) anr) (Lsyl lzkListKeys ,l)) l)
					(iand (La1i ,(is-nat 1)) (mpbird (Lsyl lzkRestC (iand ,one ,refl)) (La1i lzkFirst))))))))))
