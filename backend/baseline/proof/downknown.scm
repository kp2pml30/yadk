# What the lowering of objects knows of the names, next to what the typing and the rows know of them, and how a let changes the 3
(define-library (backend baseline proof downknown)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym with text)
		(only (backend baseline proof terms) str V)
		(prefix (only (backend baseline proof ranks) F) backend/baseline/proof/ranks:)
		(prefix (only (backend baseline proof downops) F) backend/baseline/proof/downops:)
		(prefix (only (bootstrap sx-compiler decode nat lsum) F) bootstrap/sx-compiler/decode/nat/lsum:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/downknown"))
		(import-unit F backend/baseline/proof/ranks:F)
		(import-unit F backend/baseline/proof/downops:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/lsum:F)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		# --What `ol_known` gives, K, for a name of the kind P with W
		(define (num-case c) (str #"(P = u2 /\ ((sx_isNat " c #" /\ natv " c #" = W) /\ K = sx_kNum " c "))"))
		(def F blq_knownAt ((K P W class) (dummy c set)) wff (str #"P = u1 /\ K = sx_kAny \/ (E. c " (num-case "c") #" \/ P = mz /\ K = sx_kOther)"))
		# by P, that it is so, with A, B and C for the 3 kinds; B has 2 facts more in its context, the others 1
		(define (kinds p a b c) `(Lmpd ,p (eord (exp ,a) (eord (exp ,(with 'c1 'anr b)) (exp ,c)))))
		(define (no a b) `(sylc absurd (La1i ,(ne a b)) (Lsyl anl anr)))
		(define (head-not a b) `(mt (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) Lid) ,(sx-sym-ne a b)))
		(theorem F blq_headIs ((K X S class)) #"K = X /\ ~ sx_head X = S -> ~ sx_head K = S" `(mpbird (noteqd (Teqeqd (Lsyl sx_headEq anl) ,same)) anr))
		(define (head-of k a b) `(Lsyl blq_headIs (iand ,k (La1i ,(head-not a b)))))
		(define k-is '(Lsyl anr anr))
		(define num-is '(Lsyl anr (Lsyl anr anr)))
		(theorem F blq_isAny ((K W class) (bound c1 set)) "blq_knownAt K u1 W -> sx_head K = sym_kAny"
			(kinds 'Lid `(mEqTrd (Lsyl sx_headEq ,k-is) (La1i sx_headNode)) (no 1 2) (no 1 0)))
		(theorem F blq_notAny ((K P W class) (bound c1 set)) #"blq_knownAt K P W /\ ~ P = u1 -> ~ sx_head K = sym_kAny"
			(kinds 'anl '(sylc absurd (Lsyl anr anl) (Lsyl anl anr)) (head-of num-is 'kNum 'kAny) (head-of k-is 'kOther 'kAny)))
		(theorem F blq_isNum ((K W class) (bound c1 set)) #"blq_knownAt K u2 W -> E. c1 ((sx_isNat c1 /\ natv c1 = W) /\ K = sx_kNum c1)"
			`(Lmpd Lid (eord (exp ,(no 2 1)) (eord (exp (Lsyl (!! eximi c1 anr) anr)) (exp ,(no 2 0))))))
		(theorem F blq_notNum ((K P W class) (bound c1 set)) #"blq_knownAt K P W /\ ~ P = u2 -> ~ sx_head K = sym_kNum"
			(kinds 'anl (head-of k-is 'kAny 'kNum) `(sylc absurd ,(from 2 'anr) (Lsyl anl anr)) (head-of k-is 'kOther 'kNum)))
		(theorem F blq_isZero ((K class) (bound c1 set)) "blq_knownAt K u2 mz -> K = sx_kNum sx_Z"
			`(Lsyl (!! eex c1 (mEqTrd anr (Lsyl sx_kNum_eq ,(mps 'natvInj 'anll '(La1i sx_isNat_Z) '(mEqTrd anlr (La1i (ax_mp natv_Z Teqcom))))))) (!! blq_isNum c1)))
		(theorem F blq_notZero ((K P W class) (bound c1 set)) #"blq_knownAt K P W /\ ~ (P = u2 /\ W = mz) -> ~ (sx_head K = sym_kNum /\ sx_head (sx_arg1 K) = sym_Z)"
			(let* ((arg `(mEqTrd (Lsyl sxx_arg1Eq ,(from 1 'anr 'anr 'anr)) (La1i sx_arg1Node)))
					(zero (mps 'sxa_headZ (from 1 'anr 'anr 'anl 'anl) (tr (sym `(Lsyl sx_headEq ,arg)) '(Lsyl anr anr))))
					(first (λ (a) `(mtd ,(head-of k-is a 'kNum) (exp anrl)))))
				(kinds 'anl (first 'kAny)
					`(mtd ,(from 2 'anr) (exp (iand ,(from 1 'anr 'anl) (mEqTrd ,(sym (from 1 'anr 'anr 'anl 'anr)) (mEqTrd (Lsyl natvEq ,zero) (La1i natv_Z))))))
					(first 'kOther))))
		(define (typed is ty) `(mpbird (Lsyl sx_indCong ,is) ,ty))
		(theorem F blq_knownTy ((K P W class) (bound c1 set)) "blq_knownAt K P W -> sx_isOKnown K"
			(kinds 'Lid (typed k-is '(La1i sx_isOKnown_kAny)) (typed num-is `(Lsyl sx_isOKnown_kNum ,(from 0 'anr 'anr 'anl 'anl))) (typed k-is '(La1i sx_isOKnown_kOther))))
		(theorem F blq_anyAt ((W class)) "blq_knownAt sx_kAny u1 W" (named `(ax_mp tru (orld (iand ,same ,same)))))
		(theorem F blq_otherAt ((W class)) "blq_knownAt sx_kOther mz W" (named `(ax_mp tru (orrd (orrd (iand ,same ,same))))))
		(theorem F blq_numC ((C D W class)) (str #"C = D -> ((u2 = u2 /\ ((sx_isNat C /\ natv C = W) /\ sx_kNum D = sx_kNum C)) <-> (u2 = u2 /\ ((sx_isNat D /\ natv D = W) /\ sx_kNum D = sx_kNum D)))")
			(proof (by congr)))
		(theorem F blq_numAt ((W C class) (bound c set) (hC "xSet C")) #"sx_isNat C /\ natv C = W -> blq_knownAt (sx_kNum C) u2 W"
			`(orrd (orld (!! xPut c hC (mpbird (Lsyl blq_numC anr) (iand ,same (iand anl ,same)))))))

		# --All that is known: E in the lowering, for the kinds V that the typing has
		(define (told-text y t x e v) (str "((sx_isNat " y #" /\ blz_isName (natv " y ")) -> pr (natv " y ") (pr " t " " x ") e. " v " -> blq_knownAt (ol_known " y " " e ") " t " " x ")"))
		(def F blq_told ((E V class) (dummy y t x set)) wff (str #"sx_isList sxt_OBind E /\ A. y A. t A. x " (told-text "y" "t" "x" "E" "V")))
		(theorem F blq_toldC ((E V Z P W class) (y t x set)) (str #"y = Z /\ (t = P /\ x = W) -> (" (told-text "y" "t" "x" "E" "V") " <-> " (told-text "Z" "P" "W" "E" "V") ")") (proof (by congr)))
		(theorem F blq_toldAt ((E V P W class) (y set) (bound t x set) (hP "xSet P") (hW "xSet W"))
			#"(blq_told E V /\ (sx_isNat y /\ blz_isName (natv y))) /\ pr (natv y) (pr P W) e. V -> blq_knownAt (ol_known y E) P W"
			(named `(!! opsUse y1 (La1i ,V) (!! opsUse t (La1i hP) (!! opsUse x (La1i hW) (Lmpd ,(from 3 'anr) (Lmpd ,(from 3 'anl 'anr)
				(mpbid (Lsyl blq_toldC (iand ,(at 3 1) (iand anlr anr))) (Lsyl (!! eal x) (Lsyl (!! eal t) (Lsyl (!! eal y1) ,(from 3 'anl 'anl 'anr))))))))))))
		(theorem F blq_knownC ((K L P Q W U class)) #"K = L /\ (P = Q /\ W = U) -> (blq_knownAt K P W <-> blq_knownAt L Q U)" (proof (by congr)))
		(theorem F blq_toldSet ((E V X K P W class) (bound y t x set) (hP "xSet P") (hW "xSet W"))
			#"(blq_told E V /\ sx_isNat X) /\ blq_knownAt K P W -> blq_told (sx_Cons (sx_kBind X K) E) (yb_set V (natv X) (pr P W))"
			(let* ((x-ty (λ (d) (from d 'anl 'anr))) (binds (λ (d) `(sylc sx_isList_Cons (Lsyl sx_isOBind_el (sylc sx_isOBind_kBind ,(x-ty d) (Lsyl blq_knownTy ,(from d 'anr)))) ,(from d 'anl 'anl 'anl))))
					# at depth 3 with the case, behind the name and that it is in V
					(ty (λ (d) (fst (at d 1)))) (xs `(xInjD ,V ,V hP hW anrr))
					(eq-true `(mpbird ,(mps 'sxa_eqV (x-ty 3) (ty 3)) ,(mps 'natvInj (x-ty 3) (ty 3) '(opsSym anrl)))))
				(named `(iand ,(binds 0) (!! iald y (!! iald t (!! iald x (exp (exp (Lmpd (Lsyl (bi1i (obl_setAt sxd_natvSet (xSetP ,V ,V))) anr) (eord
					(exp (mpbird (Lsyl blq_knownC (iand ,(mps 'obq_knownYes (binds 3) (ty 3) eq-true) (iand ,(fst xs) ,(snd xs)))) ,(from 3 'anr)))
					(exp (Lmpd (Lsyl sx_isBoolInv ,(mps 'nat_eqTy (x-ty 3) (ty 3))) (eord
						(exp (sylc absurd ,(fst (at 4 3)) (Lsyl natvEq (opsSym (mpbid (Lsyl ,(mps 'sxa_eqV (x-ty 3) (ty 3)) anl) anr)))))
						(exp (mpbird (Lsyl blq_knownC (iand (Lmpd anr (Lsyl ,(mps 'obq_knownNo (binds 3) (ty 3)) anl)) (iand ,same ,same)))
							(Lsyl (blq_toldAt ,V ,V) (iand (iand ,(from 4 'anl 'anl) ,(at 4 1)) ,(snd (at 4 3))))))))))))))))))))

		# --The rows know all that the typing does, and more
		(define (knows-text y z v u) (str "(blz_isName " y #" /\ pr " y " " z " e. " v " -> pr " y " " z " e. " u ")"))
		(def F blq_knows ((V Y class) (dummy y z set)) wff (str "A. y A. z " (knows-text "y" "z" "V" "Y")))
		(theorem F blq_knowsC ((V Y A Z class) (y z set)) (str #"y = A /\ z = Z -> (" (knows-text "y" "z" "V" "Y") " <-> " (knows-text "A" "Z" "V" "Y") ")") (proof (by congr)))
		(theorem F blq_knowsAt ((V Y A Z class) (bound y z set) (hA "xSet A") (hZ "xSet Z")) #"blq_knows V Y /\ (blz_isName A /\ pr A Z e. V) -> pr A Z e. Y"
			(named `(!! opsUse y (La1i hA) (!! opsUse z (La1i hZ) (Lmpd ,(from 2 'anr) (mpbid (Lsyl blq_knowsC (iand anlr anr)) (Lsyl (!! eal z) (Lsyl (!! eal y) ,(from 2 'anl)))))))))
		(define (both-set a p at-old) `(Lmpd (Lsyl (bi1i (obl_setAt ,a ,V)) anrr)
			(eord (exp (Lsyl (bi2i (obl_setAt ,a ,V)) (orld anr))) (exp (Lsyl (bi2i (obl_setAt ,a ,V)) (orrd (iand anrl (Lsyl ,at-old (iand ,p (iand ,(from 1 'anr 'anl) anrr))))))))))
		(theorem F blq_knowsSet ((V Y X Z class) (bound y z set)) "blq_knows V Y -> blq_knows (yb_set V X Z) (yb_set Y X Z)"
			(named `(!! iald y (!! iald z (exp ,(both-set V (from 1 'anl) `(blq_knowsAt ,V ,V)))))))

		# --The same of the widths, where names that the lowering has for itself don't disturb
		(theorem F blq_keepsSet ((D K X W class) (bound y w set)) "blq_keeps D K -> blq_keeps (yb_set D X W) (yb_set K X W)"
			(named `(!! iald y (!! iald w (exp ,(both-set 'blm_addSet (from 1 'anl) `(blq_keepsAt ,V ,V)))))))
		(theorem F blq_keepsC ((D K A B W class)) "A = B -> (blq_keeps D (yb_set K A W) <-> blq_keeps D (yb_set K B W))" (proof (by congr)))
		(theorem F blq_keepsLet ((D K X W class)) #"blq_keeps D K /\ sx_isNat X -> blq_keeps (yb_set D (pAdd u2 (natv X)) W) (yb_set K (natv (ol_x X)) W)"
			(named `(mpbird (Lsyl blq_keepsC (Lsyl blq_xVal anr)) (Lsyl (!! blq_keepsSet y1 w1) anl))))
		(theorem F blq_zeroLia ((N class)) #"pNat N -> ~ pAdd u2 N = mz" (proof (by lia)))
		(theorem F blq_topLia ((N class)) (str #"pNat N /\ paLT N " (text 4093) " -> ~ pAdd u2 N = " (text 4095)) (proof (by lia :cert (lt ((0 1))))))
		(define (own said ne)
			(named `(!! iald y (!! iald w (exp (Lsyl (bi2i (obl_setAt blm_addSet ,V)) (orrd (iand
				(mpbird (noteqd (Teqeqd ,same ,(from 1 'anr))) (Lsyl ,ne ,(from 0 'anr 'anl))) (Lsyl (blq_keepsAt ,V ,V) (iand ,(from 1 'anl) anr))))))))))
		(theorem F blq_keepsZero ((D K S W class) (bound y w set)) #"blq_keeps D K /\ S = mz -> blq_keeps D (yb_set K S W)" (own "mz" '(Lsyl blq_zeroLia anl)))
		(theorem F blq_keepsTop ((D K S W class) (bound y w set)) (str #"blq_keeps D K /\ S = " (text 4095) " -> blq_keeps D (yb_set K S W)") (own "top" '(Lsyl blq_topLia (iand anl anrr))))

		# --The names of rank 2 are the same in S and in Y, whatever is known of the others
		(define (sees-row z) (str "(pr blr_lispKey " z " e. S <-> pr blr_lispKey " z " e. Y)"))
		(def F blq_sees ((S Y class) (dummy z set)) wff (str "A. z " (sees-row "z")))
		(theorem F blq_notKey ((P class)) "blr_isKnown P -> ~ blr_lispKey = P" '(mtd blr_keyFar (exp (opsSym anr))))
		(define key-set `(obl_msSetC ,(num 4096)))
		(theorem F blq_seesSet ((S Y X Z class)) #"blq_sees S Y /\ blr_isKnown X -> blq_sees S (yb_set Y X Z)"
			(named `(!! iald z1 (bitrd (Lsyl (!! eal z1) anl) (ibid
				(exp (Lsyl (bi2i (obl_setAt ,key-set ,V)) (orrd (iand (Lsyl blq_notKey ,(from 1 'anr)) anr))))
				(exp (Lmpd (Lsyl (bi1i (obl_setAt ,key-set ,V)) anr) (eord (exp (sylc absurd (Lsyl blq_notKey ,(from 2 'anr)) (Lsyl anl anr))) (exp anrr)))))))))

		# --N is the number of blocks, S has the names of rank 2, D and V what the typing knows, K the widths, Y what the rows know, and E the list of the lowering
		(def F blq_ready ((N S D V K Y E class)) wff #"(blq_keeps D K /\ blq_knows V Y) /\ (blq_told E V /\ ((pNat N /\ pr blc_names N e. Y) /\ blq_sees S Y))")
		(theorem F blq_ownLia ((N class)) (str #"pNat N /\ paLT N " (text 4093) " -> paLT N " (text 4096)) (proof (by lia :cert ((0 1)))))
		(theorem F blq_isRow ((N class)) #"blz_isName N -> pNat N /\ paLT N blc_names" '(iand anl (Lsyl blq_ownLia (iand anl anrr))))
	))
