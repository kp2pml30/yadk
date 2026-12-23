# A ref_new of the program: its names, the code that it is lowered to, and its step
(define-library (backend object proof newcode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof newfits) F) backend/object/proof/newfits:)
		(prefix (only (backend object proof newgoal) F) backend/object/proof/newgoal:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/newcode"))
		(import-unit F backend/object/proof/newfits:F)
		(import-unit F backend/object/proof/newgoal:F)
		(define V 'xSetS)
		(define str string-append)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define n-4093 "(natv (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))))))))))")
		(define new "(sx_oNew R B L A C D)")
		# the type of the part I of the 6 of ref_new, from the proof P of its type
		(define (part i p) (let ((at-i (foldr (λ (_ p) (snd p)) `(Lsyl obl_formNew ,p) (iota 0 1 i)))) (if (= i 5) at-i (fst at-i))))
		(define (cons-ty x l) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,x) ,l))

		(theorem F pub obl_newNames ((R B L A C D class))
			(str "sx_isOTerm " new " /\\ ol_fits " new " = sx_True -> (~ natv R = " n-4093 " /\\ ~ natv B = " n-4093 ") /\\ (obl_avoid (sxd_nats A) " n-4093 " /\\ obl_avoid (sxd_nats D) " n-4093 ")")
			(let* ((ty (λ (i) (part i 'anl))) (b-list (cons-ty (ty 1) (ty 3))) (names (cons-ty (ty 0) b-list))
					(both `(Lsyl obl_andTrue (iand (Lsyl ol_belowTy ,names) (mEqTrd (opsSym (Lsyl obq_fitsNew anl)) anr))))
					(first `(Lsyl obl_belowStep (iand (iand ,(ty 0) ,b-list) ,(fst both)))) (second `(Lsyl obl_belowStep (iand (iand ,(ty 1) ,(ty 3)) ,(snd first)))))
				`(iand (iand ,(fst first) ,(fst second)) (iand (Lsyl obl_belowAvoid (iand ,(ty 3) ,(snd second))) (Lsyl obl_belowAvoid (iand ,(ty 5) ,(snd both)))))))

		(theorem F pub obl_newCode ((R B L A C D E class) (bound i j set))
			(str "sx_isOTerm " new " /\\ sx_isList sxt_OBind E -> E. i E. j ((((sx_isNat i /\\ ol_known R E = sx_kNum i) /\\ (sx_isNat j /\\ ol_known B E = sx_kNum j)) /\\ ol_sized i j = sx_True) /\\ ol_term "
				new " E = ol_new_of i j L A C D) \\/ ol_term " new " E = ol_new (ol_x R) (ol_x B) L A C D")
			(let* ((form (λ (d i k) `(Lsyl (!! obl_numForm ,k) (iand (sylc ol_knownTy ,(part i (pth (up d) 'anl)) ,(pth (up d) 'anr)) ,(at d (+ i 1))))))
					(code (λ (d . ps) `(mEqTrd (sylc obq_termNew ,(pth (up d) 'anl) ,(pth (up d) 'anr)) ,(foldr (λ (p q) (if q (list 'mEqTrd p q) p)) #f ps))))
					(yes (λ (d i) `(Lsyl ws_ifT ,(at d i)))) (no (λ (d) `(mEqTrd (Lsyl ws_ifF ,(at d d)) ,(mps 'ol_newEq same same same same same same))))
					(arg (λ (d) `(mEqTrd (Lsyl sxx_arg1Eq,(snd (at 5 d))) (La1i sx_arg1Node)))))
				`(casesd (exp (casesd (exp (casesd
					(exp (orld (Lmpd ,(form 3 0 'i) (!! eximd i (exp (Lmpd ,(form 4 1 'j) (!! eximd j (exp
						(iand (iand (iand ,(at 5 4) ,(at 5 5)) (mEqTrd (sylc ol_sizedEq (opsSym ,(arg 4)) (opsSym ,(arg 5))) ,(at 5 3)))
							,(code 5 (yes 5 1) (yes 5 2) (yes 5 3) (mps 'ol_new_ofEq (arg 4) (arg 5) same same same same)))))))))))
					(exp (orrd ,(code 3 (yes 3 1) (yes 3 2) (no 3)))))) (exp (orrd ,(code 2 (yes 2 1) (no 2)))))) (exp (orrd ,(code 1 (no 1)))))))

		# --The step
		(define facts '(and (and (yb_at g r1 N x) (yb_at g b1 N y))
			(and (and (and (yb_argsOk g a1) (not (ex o (wcel (pr (u1) o) a1)))) (yo_enters P j1 (yo_newArgs g a1 (mz)) i)) (and (yb_argsOk g d1) (yo_enters P c1 (yb_args g d1) u)))))
		(theorem F obl_srcNewStep ((P class) (h m g r b j a c d k w set) (bound x y i u o set))
			#"k = yo_new r b j a c d -> pr (yo_state h m g k) w e. yo_step P -> E. x E. y E. i E. u ((yb_at g r (yb_bv u40) x /\ yb_at g b (yb_bv u40) y) /\ (((yb_argsOk g a /\ ~ E. o pr u1 o e. a) /\ yo_enters P j (yo_newArgs g a mz) i) /\ (yb_argsOk g d /\ yo_enters P c (yb_args g d) u)))"
			`(exp (Lmpd (imp (!! obp_newE t1)) (!! opsElim t1 (exp ,(mps '(!! obl_srcNew x y i u o) 'anll 'anrr))))))
		(theorem F obl_srcNewC ((P R B J A C D class) (h m g w set) (bound r1 b1 j1 a1 c1 d1 k1 x y i u o set)
				(hR #"xSet R") (hB #"xSet B") (hJ #"xSet J") (hA #"xSet A") (hC #"xSet C") (hD #"xSet D"))
			#"T. -> pr (yo_state h m g (yo_new R B J A C D)) w e. yo_step P -> E. x E. y E. i E. u ((yb_at g R (yb_bv u40) x /\ yb_at g B (yb_bv u40) y) /\ (((yb_argsOk g A /\ ~ E. o pr u1 o e. A) /\ yo_enters P J (yo_newArgs g A mz) i) /\ (yb_argsOk g D /\ yo_enters P C (yb_args g D) u)))"
			`(La1i (ax_mp mEqId ,(of-names `((r1 hR) (b1 hB) (j1 hJ) (a1 hA) (c1 hC) (d1 hD)
					(k1 ,(list 'xSetP (num 12) (list 'xSetP 'hR (list 'xSetP 'hB (list 'xSetP (list 'xSetP 'hJ 'hA) (list 'xSetP 'hC 'hD)))))))
				`(imp (= k1 (yo_new r1 b1 j1 a1 c1 d1)) (imp (wcel (pr (yo_state h m g k1) w) (yo_step P)) (ex x (ex y (ex i (ex u ,facts))))))
				'(!! obl_srcNewStep x y i u o)))))
		(theorem F pub obl_srcNewText ((P class) (h m g w r b l a c d set) (bound x y i u o set))
			#"sx_isOTerm (sx_oNew r b l a c d) /\ pr (yo_state h m g (yod_term (sx_oNew r b l a c d))) w e. yo_step P -> E. x E. y E. i E. u ((yb_at g (natv r) (yb_bv u40) x /\ yb_at g (natv b) (yb_bv u40) y) /\ (((yb_argsOk g (sxd_from1 (sxd_from1 (sxd_nats a))) /\ ~ E. o pr u1 o e. sxd_from1 (sxd_from1 (sxd_nats a))) /\ yo_enters P (natv l) (yo_newArgs g (sxd_from1 (sxd_from1 (sxd_nats a))) mz) i) /\ (yb_argsOk g (sxd_from1 (sxd_nats d)) /\ yo_enters P (natv c) (yb_args g (sxd_from1 (sxd_nats d))) u)))"
			(let ((ty (λ (i) (part i 'anl))) (from1 '(ax_mp sxd_spSet sxd_from1Set)))
				(mps `(!! obl_srcNewC r1 b1 j1 a1 c1 d1 k1 x y i u o sxd_natvSet sxd_natvSet sxd_natvSet (ax_mp ,from1 sxd_from1Set) sxd_natvSet ,from1) '(La1i tru)
					`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same
						`(Lsyl yod_termNew (iand (iand (iand ,(ty 0) ,(ty 1)) (iand ,(ty 2) ,(ty 3))) (iand ,(ty 4) ,(ty 5)))))) anr))))
		))
