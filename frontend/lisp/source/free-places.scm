# A head form put where a suspension was looked at gives a state related to the same eager one, if it stands for the same value
(define-library (frontend lisp source free-places)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem add-lifted fine show)
		(only (frontend lisp source free-relation) same add-related)
		(prefix (only (frontend lisp source free-match) F) frontend/lisp/source/free-match:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-places"))
		(import-unit F frontend/lisp/source/free-match:F)
		(define (same-on a b) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,a ,b))))

		# -- W is X with V in a place of R: what X is related to has something there that R is related to, and if V is too, then W is to all
		(define (used k) (str "E. u (" (same 0 'R 'u) " /\\ (" (same 0 'V 'u) " -> " (same k 'W 'Y) "))"))
		(def F local lfvUse0 ((R V W Y class) (dummy u set)) wff (used 0))
		(def F local lfvUse6 ((R V W Y class) (dummy u set)) wff (used 6))
		(def F local lfvIn ((R V X W class) (dummy y set)) wff (str "A. y (" (same 0 'X 'y) " -> lfvUse0 R V W y)"))
		(def F local lfvAt ((R V X W class) (dummy y set)) wff (str "A. y (" (same 6 'X 'y) " -> lfvUse6 R V W y)"))
		(theorem F lfvInC ((R V X W A B C D class)) #"R = A /\ (V = B /\ (X = C /\ W = D)) -> (lfvIn R V X W <-> lfvIn A B C D)" (proof (by congr)))
		(theorem F lfvAtC ((R V X W A B C D class)) #"R = A /\ (V = B /\ (X = C /\ W = D)) -> (lfvAt R V X W <-> lfvAt A B C D)" (proof (by congr)))
		(theorem F lfvSelf ((r v set)) #"lfvIn r v r v"
			`(ax_mp tru (!! iald y (exp (!! xPut u (! xSetS y) (iand (mpbird ,(same-on refl 'anr) ,(snd (up 1))) (exp (mpbid ,(same-on refl (at 2 1)) anr))))))))

		# the places in 1 form: the form with `_` for the place, and what else is in it, each with its kind
		(define forms
			'((Head 0 (lm_pair _ c) ((c 0))) (Tail 0 (lm_pair c _) ((c 0))) (Typed 0 (lp_typed c _) ((c 0)))
				(Fun 6 (lm_ap _ c k) ((c 0) (k 4))) (Args 6 (lm_ap c _ k) ((c 0) (k 4))) (Run 6 (lm_rt (lm_one _) (pr lm_kRun k)) ((k 4)))))
		(define (fill t s) (if (pair? t) (cons (fill (car t) s) (fill (cdr t) s)) (let ((x (assq t s))) (if x (cdr x) t))))
		(define (add-form u f)
			(lets ((n (λ (s) (string->symbol (str s (car f))))) (kind (cadr f)) (form (caddr f)) (rest (cadddr f)) (names (map car rest))
					(new (λ (x) (string->symbol (str x "1")))) (on (λ (x) (fill form (list (cons '_ x)))))
					(is (str "y = " (show (fill form (cons (cons '_ 'x) (map (λ (c) (cons c (new c))) names))))))
					(add-def
						(λ (u name ns new value)
							(put u 'decls (cons (list 'def name 'local (def-text name (list (append ns '(set)) (cons 'dummy (append new '(set)))) 'wff value) #false) (get u 'decls '())))))
					(hole (fold (λ (s c) (str s " " c)) (str (n "lfvHole") " x y") names))
					(u (add-def u (n "lfvHole") (append '(x y) names) (map new names)
							(foldr (λ (c s) (str "E. " (new c) " " s)) (str "(" is (foldr (λ (r s) (str " /\\ (" (same (cadr r) (car r) (new (car r))) s ")")) "" rest) ")") names)))
					(some (fold (λ (s c) (str s " " c)) (str (n "lfvSome") " l y") names))
					(u (add-def u (n "lfvSome") (append '(l y) names) '(x) (str "E. x (" (same 0 'l 'x) " /\\ " hole ")")))
					(u (add-related u (n "lfvOut") (list (append '(l y) (append names '(set)))) (str (same kind (on 'l) 'y) " -> " some)))
					(u (add-related u (n "lfvBack") (list (append '(m x y) (append names '(set)))) (str hole " /\\ " (same 0 'm 'x) " -> " (same kind (on 'm) 'y))))
					(u (add-theorem u (n "lfvOn") (list (append '(r v m x y) (append names '(set)))) (str hole " /\\ lfvUse0 r v m x -> lfvUse" kind " r v " (show (on 'm)) " y")
						(open 'anr (list '(u) (ex '(u) `(iand ,(fst 'anr) (exp (Lsyl ,(n "lfvBack") (iand ,(fst (up 2)) (Lmpd anr ,(snd (at 2 1)))))))))))))
				(add-theorem u (n "lfvPut") (list (append '(r v l m) (append names '(set))))
					(str "lfvIn r v l m -> " (if (= kind 0) "lfvIn" "lfvAt") " r v " (show (on 'l)) " " (show (on 'm)))
					`(!! iald y (exp ,(open (list 'Lsyl (n "lfvOut") 'anr)
						(list '(x) `(Lsyl ,(n "lfvOn") (iand ,(snd 'anr) (Lmpd ,(fst 'anr) (Lsyl (!! eal x) ,(fst (up 1)))))))))))))
		(define F (fold add-form F forms))
		# the same for classes
		(define (puts s) (map (λ (f) (string->symbol (str s (car f)))) forms))
		(define F
			(fold
				(λ (u f)
					(let ((form (λ (x on) (on (fill (caddr f) (list (cons '_ x)))))))
						(add-lifted u (string->symbol (str "lfvMk" (car f))) (string->symbol (str "lfvPut" (car f))) (append '(r v l m) (map car (cadddr f)))
							(λ (on) (str "lfvIn " (on 'r) " " (on 'v) " " (on 'l) " " (on 'm)))
							(λ (on) (str (if (= (cadr f) 0) "lfvIn " "lfvAt ") (on 'r) " " (on 'v) " " (show (form 'l on)) " " (show (form 'm on)))))))
				F forms))
		(define F (add-lifted F 'lfvMkSelf 'lfvSelf '(r v) #false (λ (on) (str "lfvIn " (on 'r) " " (on 'v) " " (on 'r) " " (on 'v)))))

		# -- The places that `lf_looks` names
		(def F local lfvOne ((T class) (dummy l m r v set)) wff #"A. r A. v A. l A. m (T = lf_put r v l m -> lfvIn r v l m)")
		(def F local lfvOnes ((dummy t set)) class #"{t | lfvOne t}")
		(theorem F lfvOneC ((T S class)) #"T = S -> (lfvOne T <-> lfvOne S)" (proof (by congr)))
		(theorem F lfvOneAt ((T class)) #"T e. lfvOnes -> lfvOne T" '(!! sx_abE t v lfvOneC))
		(theorem F lfvOneIn ((y set)) #"lfvOne y -> y ec. lfvOnes" '(bi2i (ax_mp mEqId (!! indBeta t lfvOneC))))
		(theorem F lfvOneUse ((r v l m set)) #"lf_put r v l m e. lfvOnes -> lfvIn r v l m"
			(inst '(r1 v1 l1 m1) '(r v l m) 'lfvOneAt
				(λ (p)
					`(mpbid (Lsyl lfvInC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4)))))
						(Lmpd (sylc xPairEq (sylc xPairEq ,(sym (at 4 1)) ,(sym (at 4 2))) (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))) ,p)))))
		(define (add-in u name binders stmt . more)
			(add-theorem u name binders stmt
				`(:steps (by decide lfvIn lfvAt ,@(remove pair? more) ,@(filter pair? more) (back lfvMkSelf ,@(puts "lfvMk")) (same lfvInC lfvAtC)))))
		(define F
			(add-in F 'lfvListStep '((i y r v l m set) (bound z set)) #"(A. z (z es. i -> z ec. lfvOnes) /\ lfePut i y) /\ y = lf_put r v l m -> lfvIn r v l m"
				'(through lfvOneUse)))
		(theorem F lfvListAll ((X class)) #"sx_ind lf_putRule X -> X e. lfvOnes"
			`(!! sx_indInd2 i y z (exp (Lsyl lfvOneIn (!! iald r (!! iald v (!! iald l (!! iald m (exp
				(Lsyl (!! lfvListStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfePutAt) ,(snd 'anl))) anr)))))))))))
		(theorem F lfvList ((r v l m set)) #"lf_inList r v l m -> lfvIn r v l m" '(Lsyl lfvOneUse lfvListAll))
		(define F (add-in F 'lfvArgs '((r v a b set)) #"mz = mz /\ lf_inArgs r v a b -> lfvIn r v a b" 'lf_inList '(through lfvList)))
		(theorem F lfvArgsOf ((r v a b set)) #"lf_inArgs r v a b -> lfvIn r v a b" '(Lsyl lfvArgs (iand (La1i mEqId) Lid)))
		(define F (add-in F 'lfvCall '((f r v a b set)) #"mz = mz /\ lf_inCall f r v a b -> lfvIn r v a b" 'lf_inList 'lf_inArgs '(through lfvList lfvArgsOf)))
		(theorem F lfvCallOf ((f r v a b set)) #"lf_inCall f r v a b -> lfvIn r v a b" '(Lsyl lfvCall (iand (La1i mEqId) Lid)))
		(define F (add-in F 'lfvAction '((r v a b set)) #"mz = mz /\ lf_inAction r v a b -> lfvIn r v a b" 'lf_inList 'lf_inArgs '(through lfvList lfvArgsOf)))
		(theorem F lfvActionOf ((r v a b set)) #"lf_inAction r v a b -> lfvIn r v a b" '(Lsyl lfvAction (iand (La1i mEqId) Lid)))
		(define F (add-in F 'lfvLooks '((r v s t set)) #"mz = mz /\ lf_looks r v s t -> lfvAt r v s t" 'lf_inCall 'lf_inAction '(through lfvCallOf lfvActionOf)))

		# -- `lfpPlaces`: the 2nd of what free-stops.scm takes from the simulation
		(theorem F lfvPutOf ((r v t z set)) #"lfvUse6 r v t z -> lfpPut r z v t" 'Lid)
		(theorem F lfvUseC ((R V W A B class)) #"A = B -> (lfvUse6 R V W A <-> lfvUse6 R V W B)" (proof (by congr)))
		(theorem F lfvPlace ((r s z v t set)) #"lfpPlace r s z v t"
			(inst '(y1) '(z) '(Lsyl lfvLooks (iand (La1i mEqId) anr))
				(λ (p) `(Lsyl lfvPutOf (mpbid (Lsyl lfvUseC anr) (Lmpd (mpbird ,(same-on refl 'anr) ,(fst (up 1))) ,p))))))
		(theorem F lfvPlaces () #"lfpPlaces" '(ax_mp tru (!! iald r (!! iald s (!! iald z (!! iald v (!! iald t (La1i lfvPlace))))))))
	))
