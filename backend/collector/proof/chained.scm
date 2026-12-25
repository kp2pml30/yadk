# A list behind another one, as maps from positions: the names of arguments, their values and types
(define-library (backend collector proof chained)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof simtac) V mps congr)
		(only (backend collector proof kept) all)
		(only (backend collector proof output) by-list tr sym)
		(prefix (only (bootstrap sx-compiler bridge srcv) F) bootstrap/sx-compiler/bridge/srcv:)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:)
		(prefix (only (backend collector proof export lower) F) backend/collector/proof/export/lower:)
		(prefix (only (backend collector proof output) F) backend/collector/proof/output:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/chained"))
		(import-unit F backend/collector/proof/walk:F)
		(import-unit F backend/collector/proof/export/lower:F)
		(import-unit F backend/collector/proof/output:F)
		(import-unit F bootstrap/sx-compiler/bridge/srcv:F)
		(define str string-append)
		(define VV (pS V V))

		(define (joined i v) (str "pr " i " " v #" e. A \/ E. j ((pNat j /\ " i " = pAdd N j) /\\ pr j " v " e. B)"))
		(def F cgx_join ((N A B class) (dummy i v j set)) class (str "relationClass i v (" (joined "i" "v") ")"))
		(define F (congr-lemmas F '((cgx_join 3 #f))))
		(theorem F cgx_joinC ((N A B I V X W class) (bound j set)) (str #"I = X /\ V = W -> ((" (joined "I" "V") ") <-> (" (joined "X" "W") "))") '(:steps (by congr)))
		(theorem F pub cgx_joinAt ((N A B I V class) (bound j set) (hI #"xSet I") (hV #"xSet V")) (str "pr I V e. cgx_join N A B <-> (" (joined "I" "V") ")")
			'(ibii
				(Lsyl (!! eex i1 (!! eex w1 (mpbid (Lsyl (!! cgx_joinC j) anl) anr))) (!! xRelE i1 w1 hI hV))
				(Lsyl (!! xRelI i1 w1 hI hV) (!! xPut i1 hI (!! xPut w1 hV
					(iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl (!! cgx_joinC j) (iand (Lsyl anr anl) anr)) (Lsyl anl anl))))))))
		# from a part in the context P to the whole, at a value of the set S
		(define (join-in s p) `(Lsyl (bi2i (!! cgx_joinAt j ,V ,s)) ,p))
		(define (join-of s p) `(Lsyl (bi1i (!! cgx_joinAt j ,V ,s)) ,p))

		# -- The positions of a list

		(def F cgx_below ((N A class) (dummy i v set)) wff #"A. i A. v (pr i v e. A -> pNat i /\ paLT i N)")
		(def F cgx_full ((N A class) (dummy i v set)) wff #"A. i (pNat i /\ paLT i N -> E. v pr i v e. A)")
		(define F (congr-lemmas F '((cgx_below 2 #t) (cgx_full 2 #t))))
		(theorem F cgx_belowAt1 ((N A class) (bound i v set)) #"cgx_below N A -> pr i v e. A -> pNat i /\ paLT i N" '(Lsyl (!! eal v) (!! eal i)))
		(theorem F pub cgx_belowAt ((N A class) (i v set)) #"cgx_below N A -> pr i v e. A -> pNat i /\ paLT i N"
			(named (of-names `((i1 ,V) (v1 ,V)) '(imp (cgx_below N A) (imp (wcel (pr i1 v1) A) (and (pNat i1) (paLT i1 N)))) '(!! cgx_belowAt1 i1 v1))))
		(theorem F cgx_ltZero ((I N class)) "pNat N -> I = mz -> paLT I (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F cgx_ltSuc ((I J N class)) #"pNat N /\ pNat J -> paLT J N -> I = ms J -> paLT I (ms N)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgx_ltDown ((I J N class)) #"pNat N /\ pNat J -> paLT I (ms N) -> I = ms J -> paLT J N" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F cgx_belowCons ((N U M class)) #"pNat N /\ cgx_below N M -> cgx_below (ms N) (sxd_cons U M)"
			(let ((old (λ (d) `(sylc cgx_belowAt ,(pth (up d) 'anr) anrr))))
				(named (all '(i v) `(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
					(exp (iand (mpbird (Lsyl obl_natC anrl) (La1i pZeroNat)) (sylc cgx_ltZero ,(pth (up 2) 'anl) anrl)))
					(!! opsElim j (exp (iand (mpbird (Lsyl obl_natC anrl) (Lsyl pSuccNat ,(fst (old 2))))
						,(mps 'cgx_ltSuc `(iand ,(pth (up 2) 'anl) ,(fst (old 2))) (snd (old 2)) 'anrl)))))))))))
		(theorem F cgx_fullCons ((N U M class) (hU #"xSet U")) #"pNat N /\ cgx_full N M -> cgx_full (ms N) (sxd_cons U M)"
			(named `(!! iald i1 (exp (Lmpd (Lsyl (!! sxs_natCase k1) anrl) (eord
				(exp (!! xPut v1 hU (mpbird (Lsyl (obl_consZeroC ,V) anlr) anr)))
				(!! opsElim k1 (exp (Lmpd
					(Lmpd (iand (Lsyl indNatCv anrl) ,(mps 'cgx_ltDown `(iand ,(pth (up 2) 'anl) (Lsyl indNatCv anrl)) (pth (up 1) 'anr 'anr) 'anrr))
						(Lsyl (!! eal k1) ,(pth (up 2) 'anr)))
					(!! eximd v1 (exp (mpbird (Lsyl obl_consUp (Lsyl anrr anl)) anr))))))))))))
		(theorem F cgx_belowNil ((N class)) "cgx_below N mz" (named `(ax_mp tru ,(all '(i v) '(exp (Lsyl xNone (iand (La1i mEqId) anr)))))))
		(theorem F cgx_fullNil ((N class)) "N = mz -> cgx_full N mz"
			(named '(!! iald i1 (exp (sylc absurd (Lsyl ordZeroLeast anrl) (mpbid (Lsyl congr_paLT (iand (La1i mEqId) anl)) anrr))))))

		# -- Two lists

		(theorem F cgx_consTo ((V M N class) (i w set) (bound j set)) "obl_same M N -> pr i w e. sxd_cons V M -> pr i w e. sxd_cons V N"
			`(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
				(exp (mpbird (Lsyl obl_consZero anrl) anrr))
				(!! opsElim j (exp (mpbird (Lsyl obl_consUp anrl) (mpbid (Lsyl (obl_sameAt ,V ,V) anll) anrr))))))))
		(theorem F cgx_consSame ((V M N class)) "obl_same M N -> obl_same (sxd_cons V M) (sxd_cons V N)"
			(named (all '(i w) '(ibid (!! cgx_consTo j) (Lsyl (!! cgx_consTo j) obl_sameSym)))))
		(theorem F pub cgx_sameCons ((V M N class)) "obl_same M N -> sxd_cons V M = sxd_cons V N" (named '(Lsyl (!! obl_relEq a b c d) cgx_consSame)))
		(theorem F cgx_sameCg ((M N M2 N2 class)) #"M = M2 /\ N = N2 -> (obl_same M N <-> obl_same M2 N2)" '(:steps (by congr)))

		(theorem F cgx_sucAdd ((N I J K class)) #"pNat N /\ pNat K -> I = ms J -> J = pAdd N K -> I = pAdd (ms N) K" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgx_sucOff ((N I J K class)) #"pNat N /\ pNat K -> I = pAdd (ms N) K -> J = pAdd N K -> I = ms J" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F cgx_orIn ((G P A Q wff) (h "G -> P -> Q")) #"G -> P -> A \/ Q" '(exp (orrd (Lmpd anr (Lsyl h anl)))))
		(theorem F cgx_joinConsTo((N U A B class) (i w set) (bound k j set))
			"pNat N -> pr i w e. sxd_cons U (cgx_join N A B) -> pr i w e. cgx_join (ms N) (sxd_cons U A) B"
			`(exp ,(join-in V `(Lmpd (Lsyl (bi1i (!! sxd_consAt k)) anr) (eord
				(exp (orld (mpbird (Lsyl obl_consZero anrl) anrr)))
				(!! opsElim k (exp (Lmpd ,(join-of V 'anrr) (eord
					(exp (orld (mpbird (Lsyl obl_consUp (Lsyl anrl anl)) anr)))
					(cgx_orIn (!! eximd j (exp (iand
						(iand ,(pth 'anr 'anl 'anl) ,(mps 'cgx_sucAdd `(iand ,(pth (up 2) 'anl) ,(pth 'anr 'anl 'anl)) (pth (up 1) 'anr 'anl) (pth 'anr 'anl 'anr)))
						anrr)))))))))))))
		(theorem F cgx_joinConsOf ((N U A B class) (i w set) (bound k j set))
			"pNat N -> pr i w e. cgx_join (ms N) (sxd_cons U A) B -> pr i w e. sxd_cons U (cgx_join N A B)"
			`(exp (Lmpd ,(join-of V 'anr) (eord
				(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt k)) anr) (eord
					(exp (mpbird (Lsyl obl_consZero anrl) anrr))
					(!! opsElim k (exp (mpbird (Lsyl obl_consUp anrl) ,(join-in V '(orld anrr))))))))
				(!! opsElim j (exp (!! opsUseNat k (sylc pAddNat ,(up 2) ,(pth 'anr 'anl 'anl))
					(mpbird (Lsyl obl_consUp ,(mps 'cgx_sucOff `(iand ,(up 3),(pth (up 1) 'anr 'anl 'anl)) (pth (up 1) 'anr 'anl 'anr) 'anrr))
						,(join-in V `(orrd (Lsyl (!! iex j) (iand (iand ,(pth (up 1) 'anr 'anl 'anl) anrr) ,(pth (up 1) 'anr 'anr)))))))))))))
		(theorem F cgx_joinCons ((N U A B class)) "pNat N -> sxd_cons U (cgx_join N A B) = cgx_join (ms N) (sxd_cons U A) B"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) '(ibid (!! cgx_joinConsTo k j) (!! cgx_joinConsOf k j))))))
		(theorem F cgx_zeroAdd ((I J class)) "pNat J -> I = J -> I = pAdd mz J" (proof (by lia :cert ((0 1)))))
		(theorem F cgx_zeroOff ((I J class)) "pNat J -> I = pAdd mz J -> I = J" (proof (by lia :cert ((0 1)))))
		(theorem F cgx_joinNil ((N B class)) "cgx_below N B -> obl_same B (cgx_join mz mz B)"
			(named (all '(i w) `(ibid
				(exp ,(join-in V `(orrd (!! xPut j ,V (iand
					(iand (mpbird (Lsyl obl_natC anr) ,(fst '(Lsyl (sylc cgx_belowAt anl anr) anl)))
						(sylc cgx_zeroAdd (mpbird (Lsyl obl_natC anr) ,(fst '(Lsyl (sylc cgx_belowAt anl anr) anl))) ,(sym 'anr)))
					(sylc xElL (Lsyl xEq1 ,(sym 'anr)) anlr))))))
				(exp (Lmpd ,(join-of V 'anr) (eord
					(exp (Lsyl xNone (iand (La1i mEqId) anr)))
					(!! opsElim j (exp (sylc xElL (Lsyl xEq1 ,(sym `(sylc cgx_zeroOff ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr)))) anrr))))))))))

		# -- Lists of names and of types

		(generate F (λ (env mutation) (map (λ (r) (equation env r)) '(
			(cgx_natsAppNil (Y) ((sx_isList (sxt_Nat) Y) (sx_sized (sx_Nil))) (list_append (sx_Nil) Y))
			(cgx_natsAppCons (H L Y) ((sx_isList (sxt_Nat) (sx_Cons H L)) (sx_isList (sxt_Nat) Y)) (list_append (sx_Cons H L) Y))
			(cgx_tyAppNil (Y) ((sx_isList (sxt_BTy) Y) (sx_sized (sx_Nil))) (list_append (sx_Nil) Y))
			(cgx_tyAppCons (H L Y) ((sx_isList (sxt_BTy) (sx_Cons H L)) (sx_isList (sxt_BTy) Y)) (list_append (sx_Cons H L) Y))))))
		(define nil-sized '(La1i (ax_mp sx_isList_Nil (ax_mp sxt_NatSized sx_isListSized))))
		(define (cons-ty el) `(sylc sx_isList_Cons (Lsyl ,el anl) anr))
		(define (len-nat l sized) `(Lsyl natvNat (sylc list_lenTy ,l (La1i ,sized))))
		(define (len-cons el sized)
			(tr `(Lsyl natvEq ,(mps 'sxa_lenC `(Lsyl sxx_elSet (Lsyl ,el anl))'(Lsyl sx_indSet anr) `(sylc sx_isListSized (La1i ,sized) ,(cons-ty el))))
				`(Lsyl sxa_incV (sylc list_lenTy anr (La1i ,sized)))))
		(theorem F cgx_natsEq ((A B class)) "A = B -> sxd_nats A = sxd_nats B" '(:steps (by congr)))
		(theorem F cgx_tyEq ((A B class)) "A = B -> sxd_ty A = sxd_ty B" '(:steps (by congr)))
		(theorem F cgx_lenNil () "natv (list_len sx_Nil) = mz" `(mEqTr (ax_mp (ax_mp (ax_mp sx_isList_Nil (ax_mp sxt_NatSized sx_isListSized)) sxa_lenN) natvEq) natv_Z))
		(define (of-both is t) (str is " H /\\ sx_isList " t " L -> "))
		(define (len-text) "natv (list_len (sx_Cons H L)) = ms (natv (list_len L))")
		(theorem F cgx_natsLen ((H L class)) (str (of-both "sx_isNat" "sxt_Nat") (len-text)) (len-cons 'sx_isNat_el 'sxt_NatSized))
		(theorem F cgx_tyLen ((H L class)) (str (of-both "sx_isBTy" "sxt_BTy") (len-text)) (len-cons 'sx_isBTy_el 'sxt_BTySized))
		(theorem F cgx_natsDec ((H L class)) (str (of-both "sx_isNat" "sxt_Nat") "sxd_nats (sx_Cons H L) = sxd_cons (natv H) (sxd_nats L)") '(sylc sxd_natsCons anl anr))
		(theorem F cgx_tyDec ((H L class)) (str (of-both "sx_isBTy" "sxt_BTy") "sxd_ty (sx_Cons H L) = sxd_cons (sxd_ty H) (sxd_ty L)")
			'(sylc sxd_tyCons anl (Lsyl sx_isList__BTyMem anr)))

		(define (long dec x) (str "(cgx_below (natv (list_len " x ")) (" dec " " x #") /\ cgx_full (natv (list_len " x ")) (" dec " " x "))"))
		(define (long-cg len eq) `(aneqd (Lsyl congr_cgx_below (iand ,len ,eq)) (Lsyl congr_cgx_full (iand ,len ,eq))))
		(define (long-nil nil) `(ax_mp tru (mpbird ,(long-cg '(La1i cgx_lenNil) `(La1i ,nil)) (La1i (iani cgx_belowNil (ax_mp mEqId cgx_fullNil))))))
		(define (long-step len dec sized set)
			(let ((n (len-nat 'anlr sized)))
				`(mpbird ,(long-cg `(Lsyl ,len anl) `(Lsyl ,dec anl)) (iand (Lsyl cgx_belowCons (iand ,n anrl)) (Lsyl (cgx_fullCons ,set) (iand ,n anrr))))))
		(theorem F cgx_natsLongCg ((A B class)) (str "A = B -> (" (long "sxd_nats" "A") " <-> " (long "sxd_nats" "B") ")") (long-cg '(Lsyl natvEq list_lenEq) 'cgx_natsEq))
		(theorem F cgx_tyLongCg ((A B class)) (str "A = B -> (" (long "sxd_ty" "A") " <-> " (long "sxd_ty" "B") ")") (long-cg '(Lsyl natvEq list_lenEq) 'cgx_tyEq))
		(theorem F cgx_natsLongNil () (long "sxd_nats" "sx_Nil") (long-nil 'sxd_natsNil))
		(theorem F cgx_tyLongNil () (long "sxd_ty" "sx_Nil") (long-nil 'sxd_tyNil))
		(theorem F cgx_natsLongStep ((h l set)) (str #"(sx_isNat h /\ sx_isList sxt_Nat l) /\ " (long "sxd_nats" "l") " -> " (long "sxd_nats" "(sx_Cons h l)"))
			(long-step 'cgx_natsLen 'cgx_natsDec 'sxt_NatSized 'sxd_natvSet))
		(theorem F cgx_tyLongStep ((h l set)) (str #"(sx_isBTy h /\ sx_isList sxt_BTy l) /\ " (long "sxd_ty" "l") " -> " (long "sxd_ty" "(sx_Cons h l)"))
			(long-step 'cgx_tyLen 'cgx_tyDec 'sxt_BTySized 'sxd_trSet))
		(theorem F cgx_natsLong1 ((X class) (bound h l u v set)) (str "sx_isList sxt_Nat X -> " (long "sxd_nats" "X"))
			(by-list 'cgx_natsLongCg 'cgx_natsLongNil 'sx_isNat_elE 'cgx_natsLongStep))
		(theorem F cgx_tyLong1 ((X class) (bound h l u v set)) (str "sx_isList sxt_BTy X -> " (long "sxd_ty" "X"))
			(by-list 'cgx_tyLongCg 'cgx_tyLongNil 'sx_isBTy_elE 'cgx_tyLongStep))
		(theorem F pub cgx_natsLong ((X class)) (str "sx_isList sxt_Nat X -> " (long "sxd_nats" "X")) (named 'cgx_natsLong1))
		(theorem F pub cgx_tyLong ((X class)) (str "sx_isList sxt_BTy X -> " (long "sxd_ty" "X")) (named 'cgx_tyLong1))

		(define (app t dec x) (str "(sx_isList " t " Y -> obl_same (" dec " (list_append " x " Y)) (cgx_join (natv (list_len " x ")) (" dec " " x ") (" dec " Y)))"))
		(define (app-nil eq app nil long)
			`(mpbird (Lsyl cgx_sameCg (iand (Lsyl ,eq (sylc ,app Lid ,nil-sized)) ,(congr 'congr_cgx_join '(La1i cgx_lenNil) `(La1i ,nil) same)))
				(Lsyl cgx_joinNil (Lsyl anl ,long))))
		(define (app-step eq app len dec el sized)
			(let ((l-ty '(Lsyl anr anll)))
				`(exp (mpbird (Lsyl cgx_sameCg (iand
						,(tr `(Lsyl ,eq (sylc ,app (Lsyl ,(cons-ty el) anll) anr)) `(Lsyl ,dec (iand (Lsyl anl anll) ,(mps 'list_appendTy l-ty 'anr `(La1i ,sized)))))
						,(tr (congr 'congr_cgx_join `(Lsyl ,len anll) `(Lsyl ,dec anll) same) (sym `(Lsyl cgx_joinCons ,(len-nat l-ty sized))))))
					(Lsyl cgx_consSame (Lmpd anr anlr))))))
		(theorem F cgx_natsAppCg ((Y A B class)) (str "A = B -> (" (app "sxt_Nat" "sxd_nats" "A") " <-> " (app "sxt_Nat" "sxd_nats" "B") ")") '(:steps (by congr)))
		(theorem F cgx_tyAppCg ((Y A B class)) (str "A = B -> (" (app "sxt_BTy" "sxd_ty" "A") " <-> " (app "sxt_BTy" "sxd_ty" "B") ")") '(:steps (by congr)))
		(theorem F cgx_natsAppBase ((Y class)) (app "sxt_Nat" "sxd_nats" "sx_Nil") (app-nil 'cgx_natsEq 'cgx_natsAppNil 'sxd_natsNil 'cgx_natsLong))
		(theorem F cgx_tyAppBase ((Y class)) (app "sxt_BTy" "sxd_ty" "sx_Nil") (app-nil 'cgx_tyEq 'cgx_tyAppNil 'sxd_tyNil 'cgx_tyLong))
		(theorem F cgx_natsAppStep ((Y class) (h l set))
			(str #"(sx_isNat h /\ sx_isList sxt_Nat l) /\ " (app "sxt_Nat" "sxd_nats" "l") " -> " (app "sxt_Nat" "sxd_nats" "(sx_Cons h l)"))
			(app-step 'cgx_natsEq 'cgx_natsAppCons 'cgx_natsLen 'cgx_natsDec 'sx_isNat_el 'sxt_NatSized))
		(theorem F cgx_tyAppStep ((Y class) (h l set))
			(str #"(sx_isBTy h /\ sx_isList sxt_BTy l) /\ " (app "sxt_BTy" "sxd_ty" "l") " -> " (app "sxt_BTy" "sxd_ty" "(sx_Cons h l)"))
			(app-step 'cgx_tyEq 'cgx_tyAppCons 'cgx_tyLen 'cgx_tyDec 'sx_isBTy_el 'sxt_BTySized))
		(theorem F cgx_natsJoin1 ((X Y class) (bound h l u v set)) (str "sx_isList sxt_Nat X -> " (app "sxt_Nat" "sxd_nats" "X"))
			(by-list 'cgx_natsAppCg 'cgx_natsAppBase 'sx_isNat_elE 'cgx_natsAppStep))
		(theorem F cgx_tyJoin1 ((X Y class) (bound h l u v set)) (str "sx_isList sxt_BTy X -> " (app "sxt_BTy" "sxd_ty" "X"))
			(by-list 'cgx_tyAppCg 'cgx_tyAppBase 'sx_isBTy_elE 'cgx_tyAppStep))
		(theorem F pub cgx_natsJoin ((X Y class))
			#"sx_isList sxt_Nat X /\ sx_isList sxt_Nat Y -> obl_same (sxd_nats (list_append X Y)) (cgx_join (natv (list_len X)) (sxd_nats X) (sxd_nats Y))"
			(named '(sylc cgx_natsJoin1 anl anr)))
		(theorem F pub cgx_tyJoin ((X Y class))
			#"sx_isList sxt_BTy X /\ sx_isList sxt_BTy Y -> obl_same (sxd_ty (list_append X Y)) (cgx_join (natv (list_len X)) (sxd_ty X) (sxd_ty Y))"
			(named '(sylc cgx_tyJoin1 anl anr)))

		# -- Arguments and their types

		(define (args-in p) `(Lsyl (bi2i (!! obl_argsAt x ,V ,V)) (Lsyl (!! iex x) ,p)))
		(define (args-of p) `(Lsyl (bi1i (!! obl_argsAt x ,V ,V)) ,p))
		(define (types-in p) `(Lsyl (bi2i (!! cgr_typesAt x)) (Lsyl (!! iex x) ,p)))
		(define (types-of p) `(Lsyl (bi1i (!! cgr_typesAt x)) ,p))
		(define (one-value map p q) (mps `(abpD_mapAt ,V ,V ,V) map p q))
		(theorem F cgx_argsEq ((U M N class)) "obl_same M N -> yb_args U M = yb_args U N"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(bitrd (La1i (!! obl_argsAt x ,V ,V)) (bitrd (!! exeqd x (aneq1d (obl_sameAt ,V ,V)))
				(bicomd (La1i (!! obl_argsAt x ,V ,V)))))))))
		(theorem F cgx_okSame ((U M N class)) "obl_same M N -> yb_argsOk U M -> yb_argsOk U N"
			(let ((old (λ (d i) `(mpbird (Lsyl (obl_sameAt ,V ,V) ,(pth (up d) 'anl)) ,(at d i)))))
				(named `(exp (iand
					,(all '(i x) `(exp (sylc (!! obl_okHas i x v) anlr ,(old 1 1))))
					,(all '(i x y) `(exp (exp ,(one-value `(Lsyl obl_okMap ,(pth (up 2) 'anr)) (old 2 1) (old 2 2))))))))))
		(theorem F pub cgx_argsSame ((U M N class)) #"obl_same M N -> yb_args U M = yb_args U N /\ (yb_argsOk U M -> yb_argsOk U N)" '(iand cgx_argsEq cgx_okSame))

		(theorem F cgx_argsTo ((U N A B class) (i v set) (bound x j set)) "T. -> pr i v e. yb_args U (cgx_join N A B) -> pr i v e. cgx_join N (yb_args U A) (yb_args U B)"
			`(exp (Lmpd ,(args-of 'anr) (!! opsElim x (exp ,(join-in V `(Lmpd ,(join-of V 'anrl) (eord
				(exp (orld ,(args-in `(iand anr ,(pth 'anl 'anr 'anr)))))
				(cgx_orIn (!! eximd j (exp (iand anrl ,(args-in `(iand anrr ,(pth (up 1) 'anr 'anr)))))))))))))))
		(theorem F cgx_argsOf ((U N A B class) (i v set) (bound x j set)) "T. -> pr i v e. cgx_join N (yb_args U A) (yb_args U B) -> pr i v e. yb_args U (cgx_join N A B)"
			`(exp (Lmpd ,(join-of V 'anr) (eord
				(exp (Lmpd ,(args-of 'anr) (!! opsElim x (exp ,(args-in `(iand ,(join-in V '(orld anrl)) anrr))))))
				(!! opsElim j (exp (Lmpd ,(args-of 'anrr) (!! opsElim x (exp ,(args-in `(iand ,(join-in V `(orrd (Lsyl (!! iex j) (iand ,(pth 'anl 'anr 'anl) anrl)))) anrr)))))))))))
		(theorem F cgx_argsJoinEq ((U N A B class)) "T. -> yb_args U (cgx_join N A B) = cgx_join N (yb_args U A) (yb_args U B)"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) '(ibid (!! cgx_argsTo x j) (!! cgx_argsOf x j))))))
		(theorem F cgx_apart ((I N K class)) #"pNat N /\ pNat K -> I = pAdd N K -> ~ paLT I N" (proof (by lia :cert ((0 -1)))))
		(theorem F cgx_sameOff ((I N J K class)) #"(pNat J /\ pNat K) /\ pNat N -> I = pAdd N J -> I = pAdd N K -> J = K" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgx_okJoin ((U N A B class)) #"(pNat N /\ cgx_below N A) /\ (yb_argsOk U A /\ yb_argsOk U B) -> yb_argsOk U (cgx_join N A B)"
			(let* ((n (pth (up 4) 'anl 'anl)) (map-of (λ (which) `(Lsyl obl_okMap ,(pth (up 4) 'anr which))))
					# the position is in the 1st list by P and in the 2nd one by (nat /\ equation) of Q
					(clash (λ (p q) `(sylc absurd ,(mps 'cgx_apart `(iand ,n ,(fst q)) (snd q)) (Lsyl anr (sylc cgx_belowAt ,(pth (up 4) 'anl 'anr) ,p)))))
					(at-k (λ (p) `(Lsyl (bi1i (!! cgx_joinAt k ,V ,V)) ,p))))
				(named `(iand
					,(all '(i x) `(exp (Lmpd ,(join-of V 'anr) (eord
						(exp (sylc (!! obl_okHas i x v) ,(pth (up 2) 'anr 'anl) anr))
						(!! opsElim j (exp (sylc (!! obl_okHas j x v) ,(pth (up 2) 'anr 'anr) anrr)))))))
					,(all '(i x y) `(exp (exp (Lmpd ,(join-of V 'anlr) (eord
						(exp (Lmpd ,(at-k (at 2 1)) (eord
							(exp ,(one-value (map-of 'anl) (at 2 1) (at 2 2)))
							(!! opsElim k (exp ,(clash (at 2 1) 'anrl))))))
						(!! opsElim j (exp (Lmpd ,(at-k (at 2 1)) (eord
							(exp ,(clash 'anr (fst (at 2 1))))
							(!! opsElim k (exp ,(one-value (map-of 'anr) (snd (at 2 1)) `(sylc xElL (Lsyl xEq1
								,(sym (mps 'cgx_sameOff `(iand (iand ,(pth (at 2 1) 'anl 'anl) ,(pth 'anrl 'anl)) ,n) (pth (at 2 1) 'anl 'anr) '(Lsyl anr anrl)))) anrr)))))))))))))))))
		(theorem F pub cgx_argsJoin ((U N A B V W class))
			#"(pNat N /\ cgx_below N A) /\ (cgr_args U A V /\ cgr_args U B W) -> cgr_args U (cgx_join N A B) (cgx_join N V W)"
			`(iand (Lsyl cgx_okJoin (iand anl (iand ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anr 'anl))))
				,(tr '(La1i (ax_mp tru cgx_argsJoinEq)) (congr 'congr_cgx_join same (pth 'anr 'anl 'anr) (pth 'anr 'anr 'anr)))))

		(theorem F cgx_typesTo ((N A B class) (i v set) (bound x j set)) "T. -> pr i v e. yb_types (cgx_join N A B) -> pr i v e. cgx_join N (yb_types A) (yb_types B)"
			`(exp (Lmpd ,(types-of 'anr) (!! opsElim x (exp ,(join-in V `(Lmpd ,(join-of VV 'anr) (eord
				(exp (orld ,(types-in 'anr)))
				(cgx_orIn (!! eximd j (exp (iand anrl ,(types-in 'anrr)))))))))))))
		(theorem F cgx_typesOf ((N A B class) (i v set) (bound x j set)) "T. -> pr i v e. cgx_join N (yb_types A) (yb_types B) -> pr i v e. yb_types (cgx_join N A B)"
			`(exp (Lmpd ,(join-of V 'anr) (eord
				(exp (Lmpd ,(types-of 'anr) (!! opsElim x (exp ,(types-in (join-in VV '(orld anr)))))))
				(!! opsElim j (exp (Lmpd ,(types-of 'anrr) (!! opsElim x (exp ,(types-in (join-in VV `(orrd (Lsyl (!! iex j) (iand ,(pth 'anl 'anr 'anl) anr))))))))))))))
		(theorem F pub cgx_typesJoin ((N V W class)) "yb_types (cgx_join N V W) = cgx_join N (yb_types V) (yb_types W)"
			(named `(ax_mp tru (Lsyl (!! obl_relEq a b c d) ,(all '(i v) '(ibid (!! cgx_typesTo x j) (!! cgx_typesOf x j)))))))
		))
