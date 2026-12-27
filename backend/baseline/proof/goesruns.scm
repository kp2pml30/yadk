# From the run of 1 item to what the induction says of the body that starts with it
(define-library (backend baseline proof goesruns)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(prefix (only (backend baseline proof wholeruns) F) backend/baseline/proof/wholeruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/goesruns"))
		(import-unit F backend/baseline/proof/wholeruns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		# --Sums
		(define (sums-text u v n) (str (sp "blt_costs C W" u "R" n) " -> E. m " (sp "blt_costs C W" v "T m")))
		(define F (at-terms F "bli_sumsAt" '(C W R T) '() "bli_sums C W R T" '(u v n) '(m) sums-text))
		(theorem F bli_sumsSet ((C W R T class) (bound u v n m set)) (str "A. u A. v A. n (" (sums-text "u" "v" "n") ") -> bli_sums C W R T") (named 'Lid))
		(define F (at-terms F "bli_totalAt" '(W) '() "bli_total W" '(u) '(f) (λ (u) (str "E. f (pNat f /\\ pr " u " f e. W)"))))
		(define F (add-closed F 'bli_sumsSame '((C W R class) (dummies u v n m s f g s1 f1 set)) "bli_total W -> bli_sums C W R R"
			`(Lsyl (!! bli_sumsSet u v n m) ,(all-in '(u v n) `(exp (Lmpd (Lsyl (!! bli_costsOut s f) anr) ,(elim '(s f) `(exp (Lmpd (Lsyl (!! bli_totalAt g xSetS) ,(up 2)) ,(elim '(g) `(exp
				(Lmpd (La1i blm_addSet) (!! eximd m (exp (Lsyl (!! bli_costsPut s1 f1 xSetS xSetS) (iand (iand ,(pth (at 4 2) 'anl 'anl) ,(snd (at 4 3))) (iand (iand ,(pth (at 4 2) 'anr 'anl 'anl) ,(fst (at 4 3))) ,(at 4 4))))))))))))))))))
		(define F (add-closed F 'bli_sumsMore '((C W F R T class) (dummies u v n m a w set) (hF "xSet F") (hR "xSet R")) "bli_sums C W R T -> bli_sums C W (pr F R) T"
			`(Lsyl (!! bli_sumsSet u v n m) ,(all-in '(u v n) `(exp (Lmpd (Lsyl (!! bli_costsOff a w hF hR) anr) ,(elim '(a w)
				`(exp (Lmpd ,(on 'anr 'anl 'anl 'anl) (Lsyl (!! bli_sumsAt m xSetS xSetS xSetS) anll))))))))))

		# --The body
		(define item "(pr (blt_with Fi E X) Is)")
		(define (some k e x l) (let ((w (sp "(blt_with" k e (str x ")")))) (str item " = pr " w " " l #" /\ ~ blt_opens " w)))
		(theorem F bli_itemC ((Fi E X Is class) (k e x l set)) (str #"k = Fi /\ (e = E /\ (x = X /\ l = Is)) -> ((" (some "k" "e" "x" "l") ") <-> (" (some "Fi" "E" "X" "Is") "))") (proof (by congr)))
		(define head-args '(J Vf A B C O S Z Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Sr D Y Fi E X Is I T Xb Js Ij))
		(define (runs-of t k e x l v) (sp "blr_runs J Vf A B C O S g h w Z f Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y" t k e x l "I" v "Js Ij a c P L R n b"))
		(define F (add-theorem F 'bli_runsC `((,@head-args class) (b set) (g h w f a c n t k e x l v set))
			(str #"((k = Fi /\ (e = E /\ x = X)) /\ l = Is) /\ (t = T /\ v = Xb) -> (" (runs-of "t" "k" "e" "x" "l" "v") " <-> " (runs-of "T" "Fi" "E" "X" "Is" "Xb") ")") '(:steps (by congr))))
		(define for-all '(g h w f a c n))
		(define goes-vars '(g h w f k e x l t v a c n))
		(define F (add-closed F 'bli_goesOf
			`((Gi wff) (,@head-args class) (b set) (bound ,@for-all set) (dummies k e x l t v set) (sFi "xSet Fi") (sE "xSet E") (sX "xSet X") (sIs "xSet Is") (sT "xSet T") (sXb "xSet Xb")
				(hShut "Gi -> ~ blt_opens (blt_with Fi E X)") (hI #"Gi -> (pNat I /\ pNat Ij) /\ ~ paLT Ij I") (hSums ,(str "Gi -> bli_sums Ct Cw " item " Js"))
				(hRuns ,(str "Gi -> " (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) (runs-of "T" "Fi" "E" "X" "Is" "Xb") for-all))))
			(str "Gi -> bli_goes J Vf A B C O S Z Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Sr D Y " item " I (pr T Xb) Js Ij b")
			(let* ((there (λ (set x p) `(Lmpd (La1i ,set) (!! eximd ,x (exp ,p))))) (eqs(λ (p) `(xInjD (xSetP sFi (xSetP sE sX)) sIs (xSetP xSetS (xSetP xSetS xSetS)) xSetS ,p))) (is (eqs (on 'anr 'anl))) (parts `(xInjD sFi (xSetP sE sX) xSetS (xSetP xSetS xSetS) ,(fst is)))
					(words `(xInjD sE sX xSetS xSetS ,(snd parts))) (end `(xInjD sT sXb xSetS xSetS ,(on 'anr 'anr))))
				`(Lsyl (!! bli_goesSet ,@goes-vars) (iand
					(iand (iand ,(there 'sFi 'k (there 'sE 'e (there 'sX 'x (there 'sIs 'l `(mpbird (Lsyl bli_itemC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) (iand ,same (Lsyl hShut ,(up 4)))))))) hI) hSums)
					,(all-in goes-vars `(exp (mpbird
						(Lsyl bli_runsC (iand (iand (iand (opsSym ,(fst parts)) (iand (opsSym ,(fst words)) (opsSym ,(snd words)))) (opsSym ,(snd is))) (iand (opsSym ,(fst end)) (opsSym ,(snd end)))))
						(Lsyl ,(foldr (λ (v p) (if p `(Lsyl (!! eal ,v) ,p) `(!! eal ,v))) #false (reverse for-all)) (Lsyl hRuns anl))))))))))
))
