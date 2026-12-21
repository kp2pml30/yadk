# The fuel loop of (bootstrap sx rec gen) against `foldVal`: a loop that steps a state by `Nx` until it is in `D` returns
# `rec_done (O t)` for the first `t` in `D` that `n` steps of `foldVal` reach, given fuel above `n`
(define-library (bootstrap sx rec fold)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx rec fn) F) bootstrap/sx/rec/fn:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/fold"))
		(import-unit F bootstrap/sx/rec/fn:F)
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (mp* lem args) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem (car args)) (cdr args)))
		(define refl '(La1i mEqId))
		(define (app* p args) (fold (λ (acc a) (list 'Lmpd a acc)) p args))
		(define (f-eq k v) `(Lsyl rec_appEqA (sylc ws_prEq ,k ,v)))

		# --The step and the stop at a class fuel and a set state, from the hypotheses at bound ones
		(theorem F sxf_d ((G D O J class) (q set) (bound k v set)
				(hd #"pNat k -> v ec. D -> rec_app G (ws_pr (ms k) v) = rec_done (rec_app O v)"))
			#"pNat J -> q ec. D -> rec_app G (ws_pr (ms J) q) = rec_done (rec_app O q)"
			(lets ((nj '(Lsyl anl (Lsyl anl anl))) (qd '(Lsyl anr (Lsyl anl anl))) (ek '(Lsyl anr anl)) (ev 'anr)
					(nk `(mpbird (Lsyl bNatCong ,ek) ,nj)) (vd `(sylc ax_8b (Lsyl (bi1i mSetEq) ,(sym ev)) ,qd)))
				`(exp @ !! opsUse k (Lsyl ws_natSet anl) @ !! opsUse v (La1i ws_setSet)
					,(tr (sym (f-eq `(Lsyl Tsuceq ,ek) ev)) (mp* 'hd (list nk vd)) `(sylc ws_prEq ,refl (Lsyl rec_appEqA ,ev))))))
		(theorem F sxf_s ((G D Nx J class) (q set) (bound k v set)
				(hs #"pNat k -> ~ v ec. D -> rec_app G (ws_pr (ms k) v) = rec_app G (ws_pr k (rec_app Nx v))"))
			#"pNat J -> ~ q ec. D -> rec_app G (ws_pr (ms J) q) = rec_app G (ws_pr J (rec_app Nx q))"
			(lets ((nj '(Lsyl anl (Lsyl anl anl))) (qd '(Lsyl anr (Lsyl anl anl))) (ek '(Lsyl anr anl)) (ev 'anr)
					(nk `(mpbird (Lsyl bNatCong ,ek) ,nj)) (vd `(mtd ,qd (Lsyl ax_8b (Lsyl (bi1i mSetEq) ,ev)))))
				`(exp @ !! opsUse k (Lsyl ws_natSet anl) @ !! opsUse v (La1i ws_setSet)
					,(tr (sym (f-eq `(Lsyl Tsuceq ,ek) ev)) (mp* 'hs (list nk vd)) (f-eq ek `(Lsyl rec_appEqA ,ev))))))

		(theorem F sxf_f ((D Nx class) (q set) (bound v set) (hf #"v ec. D -> rec_app Nx v = v")) #"q ec. D -> rec_app Nx q = q"
			`(!! opsUse v (La1i ws_setSet)
				,(tr (sym '(Lsyl rec_appEqA anr)) `(Lsyl hf (sylc ax_8b (Lsyl (bi1i mSetEq) ,(sym 'anr)) anl)) 'anr)))

		# --The bridge. P c d: fuel `ms j` at the state `d` after `c` steps gives what fuel `K` gives at `z`
		(define (q-cong ej ec ed)
			`(imeqd (Lsyl bNatCong ,ej) (imeqd (Teqeq1d (sylc pAddEq (Lsyl Tsuceq ,ej) ,ec))
				(Teqeqd ,refl ,(f-eq `(Lsyl Tsuceq ,ej) ed)))))
		(define cong-p
			(lets ((ec '(Lsyl (bi2i mSetEq) anl)) (ed '(Lsyl (bi2i mSetEq) anr)))
				`(exp (aneqd (Lsyl bNatCong ,ec) (!! aleqd j ,(q-cong refl ec ed))))))
		(define cong-s '(exp (Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl rec_appEqA (Lsyl (bi2i mSetEq) anl)))))
		(define (p-at dir) `(,dir (!! relationAt c d ,cong-p)))
		(define base
			(lets ((ze '(Lsyl anl anl)) (nj '(Lsyl anr anl)) (add 'anr)
					(ke (tr (sym add) `(sylc pAddEq ,refl (Lsyl mZeroBridge ,ze)) `(Lsyl pAdd0 (Lsyl pSuccNat ,nj)))))
				`(!! ax_gen e @ Lsyl (bi2i (!! relationAt c d ,cong-p)) @
					iand (mpbird (Lsyl bNatCong mZeroBridge) (La1i pZeroNat)) (!! iald j @ exp @ exp ,(f-eq ke refl)))))
		# A. j Q j -> Q x, and A. x Q x -> A. j Q j: P's own bound `j` cannot be generalized in its context
		(define (get-q x) `(! get j ,x _ _ (bi1d ,(q-cong '(Lsyl (bi2i mSetEq) Lid) refl refl))))
		(define (re-q x y) `(!! iald ,y (! get ,x ,y _ _ (bi1d ,(q-cong '(Lsyl (bi2i mSetEq) Lid) refl refl)))))
		(define step
			# C3 = (((C1 /\ pNat j) /\ pAdd (ms j) m = K) /\ q = ms j), C1 = ((P p v /\ zSucc p m) /\ v S w)
			(lets ((c1 '(Lsyl anl (Lsyl anl anl)))
					(ih `(Lsyl (bi1i (!! relationAt c d ,cong-p)) (Lsyl anl (Lsyl anl ,c1))))
					(we `(Lsyl (bi1i (!! relationAt a b ,cong-s)) (Lsyl anr ,c1)))
					(me `(Lsyl mSuccBridge (Lsyl anr (Lsyl anl ,c1))))
					(nj '(Lsyl anr (Lsyl anl anl))) (addm '(Lsyl anr anl)) (eq 'anr) (np `(Lsyl anl ,ih))
					(ihq `(Lsyl ,(get-q 'q) (Lsyl anr ,ih)))
					(nq `(mpbird (Lsyl bNatCong ,eq) (Lsyl pSuccNat ,nj)))
					(addq (tr `(sylc pAddEq (Lsyl Tsuceq ,eq) ,refl) `(DaddSass (Lsyl pSuccNat ,nj) ,np) `(sylc pAddEq ,refl ,(sym me)) addm))
					(e1 (tr (app* ihq (list nq addq)) (f-eq `(Lsyl Tsuceq ,eq) refl)))
					(in-d `(exp ,(tr `(sylc (sxf_d hd) (Lsyl pSuccNat (Lsyl ,nj anl)) anr)
						(sym (tr (f-eq refl (tr `(Lsyl ,we anl) '(Lsyl (sxf_f hf) anr))) `(sylc (sxf_d hd) (Lsyl ,nj anl) anr))))))
					(out-d `(exp ,(tr `(sylc (sxf_s hs) (Lsyl pSuccNat (Lsyl ,nj anl)) anr) (f-eq refl (sym `(Lsyl ,we anl)))))))
				`(!! ax_gen p @ !! ax_gen m @ !! ax_gen s @ !! ax_gen w @ exp @ exp @ Lsyl (bi2i (!! relationAt c d ,cong-p)) @
					iand (mpbird (Lsyl bNatCong (Lsyl mSuccBridge (Lsyl anr anl))) (Lsyl pSuccNat (Lsyl anl (Lsyl (bi1i (!! relationAt c d ,cong-p)) (Lsyl anl anl)))))
						(Lsyl ,(re-q 'r 'j) @ !! iald r @ exp @ exp @ !! opsUse q (Lsyl ws_natSet (Lsyl pSuccNat (Lsyl anr anl)))
							,(tr e1 `(casesd ,in-d ,out-d))))))
		(theorem F pub rec_foldFuel ((G D Nx O class) (z n t set) (J class) (bound k v w a b c d j e m p q r s set)
				(hd #"pNat k -> v ec. D -> rec_app G (ws_pr (ms k) v) = rec_done (rec_app O v)")
				(hs #"pNat k -> ~ v ec. D -> rec_app G (ws_pr (ms k) v) = rec_app G (ws_pr k (rec_app Nx v))")
				(hf #"v ec. D -> rec_app Nx v = v"))
			#"foldVal z (relationClass a b (b = rec_app Nx a)) n t -> t ec. D -> pNat J -> rec_app G (ws_pr (pAdd (ms J) n) z) = rec_done (rec_app O t)"
			(lets ((stable `(iani ,base ,step))
					(pnt `(Lsyl (bi1i (!! relationAt c d ,cong-p)) (Lsyl (ax_mp ,stable foldInduction) (Lsyl anl (Lsyl anl anl)))))
					(ej 'anr) (nj `(mpbird (Lsyl bNatCong ,ej) (Lsyl anr anl)))
					(e1 (app* `(Lsyl ,(get-q 'r) (Lsyl anr ,pnt)) (list nj `(sylc pAddEq (Lsyl Tsuceq ,ej) ,refl)))))
				`(exp @ exp @ !! opsUse r (Lsyl ws_natSet anr)
					,(tr e1 (f-eq `(Lsyl Tsuceq ,ej) refl) `(sylc (sxf_d hd) (Lsyl anr anl) (Lsyl anr (Lsyl anl anl)))))))))
