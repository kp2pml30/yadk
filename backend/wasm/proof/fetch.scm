# What a running state of the module fetches
(define-library (backend wasm proof fetch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) pth)
		(prefix (only (backend wasm proof dec) F) backend/wasm/proof/dec:)
		(prefix (only (model wasm wasm32 example hi_command) F) model/wasm/wasm32/example/hi_command:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/fetch"))
		(import-unit F backend/wasm/proof/dec:F)
		(import-unit F model/wasm/wasm32/example/hi_command:F)
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define (right f l) (if (null? (cdr l)) (car l) (f (car l) (right f (cdr l)))))
		(define (rest-set k) (right (λ (a b) `(xSetP ,a ,b)) (map (λ (_) V) (iota 0 1 k))))
		# the equality of part I out of `e` for the tuples of K parts
		(define (both e k) `(xInjD ,V ,(rest-set (- k 1)) ,V ,(rest-set (- k 1)) ,e))
		(define (part e i k) (cond ((= k 1) e) ((= i 0) `(Lsyl anl ,(both e k))) (else (part `(Lsyl anr ,(both e k)) (- i 1) (- k 1)))))
		(define (case-ex xs body) `(Lcom12 ,(foldr (λ (x k) `(!! eex ,x ,k)) `(Lcom12 (exp ,body)) xs)))

		(theorem F pub bwd_runInj ((g c v l b r h d w m a q set))
			#"w32_run g c v l b r = w32_run h d w m a q -> ((g = h /\ c = d) /\ (v = w /\ l = m)) /\ (b = a /\ r = q)"
			(lets ((zero '(xSetN pZeroNat)) (e `(Lsyl anr (xInjD ,zero ,(rest-set 6) ,zero ,(rest-set 6) Lid))) (p (λ (i) (part e i 6))))
				`(iand (iand (iand ,(p 0) ,(p 1)) (iand ,(p 2) ,(p 3))) (iand ,(p 4) ,(p 5)))))
		(theorem F pub bwd_headIs ((C O K class) (i set)) #"C = seq_cons O K /\ w32_vec K -> w32_hasAt C mz i -> i = O"
			`(exp (Lmpd anr ,(case-ex '(j x) `(mEqTrd (opsSym ,(pth 'anr 'anl 'anr))
				(mpbid (sylc seq_consHead ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl)) (mpbid (Lsyl seq_edgeCong ,(pth 'anl 'anl 'anl)) ,(pth 'anr 'anr))))))))
		(theorem F pub bwd_tailIs ((C O K class)) #"C = seq_cons O K /\ w32_vec K -> seq_drop C u1 = K"
			`(mEqTrd (Lsyl congr_seq_drop (iand anl ,same)) (Lsyl w32ex_dropCons anr)))
		(theorem F pub bwd_fetchIs ((S O K class) (g c v l b r i h k w m a q set))
			#"S = w32_run g c v l b r /\ (c = seq_cons O K /\ w32_vec K) -> w32_fetch S i h k w m a q -> (i = O /\ k = K) /\ (((h = g /\ w = v) /\ (m = l /\ a = b)) /\ q = r)"
			(lets ((inj `(Lsyl bwd_runInj (mEqTrd (opsSym ,(pth 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anl)))) (p (λ (steps) `(opsSym ,(apply pth (cons inj steps)))))
					(code `(iand (mEqTrd ,(p '(anl anl anr)),(pth 'anl 'anl 'anr 'anl)) ,(pth 'anl 'anl 'anr 'anr))))
				`(exp (Lmpd anr ,(case-ex '(d) `(iand
					(iand (sylc bwd_headIs ,code ,(pth 'anr 'anl 'anr)) (mEqTrd ,(pth 'anr 'anr) (Lsyl bwd_tailIs ,code)))
					(iand (iand (iand ,(p '(anl anl anl)) ,(p '(anl anr anl))) (iand ,(p '(anl anr anr)) ,(p '(anr anl)))) ,(p '(anr anr)))))))))
		(theorem F pub bwd_fetchI ((S O K class) (g c v l b r set))
			#"S = w32_run g c v l b r /\ (c = seq_cons O K /\ (ws_isSet O /\ w32_vec K)) -> w32_fetch S O g K v l b r"
			(lets ((eq `(mEqTrd anr ,(pth 'anl 'anr 'anl))) (vec (pth 'anl 'anr 'anr 'anr)))
				`(!! xPut d ,V (iand
					(iand (mEqTrd ,(pth 'anl 'anl) (sylc xPairEq ,same (sylc xPairEq ,same (sylc xPairEq (opsSym anr) ,same))))
						(!! xPut j (xSetN pZeroNat) (Lmpd ,(pth 'anl 'anl 'anr 'anr 'anl) (!! eximd x (exp (iand(iand anlr anr)
							(mpbird (Lsyl seq_edgeCong (Lsyl ,eq anll)) (mpbird (sylc seq_consHead (Lsyl ,vec anll) anlr) anr))))))))
					(opsSym (Lsyl bwd_tailIs (iand ,eq ,vec)))))))
		(theorem F pub bwd_fetchNil ((S class) (g c v l b r i h k w m a q set)) #"S = w32_run g c v l b r /\ c = mz -> ~ w32_fetch S i h k w m a q"
			(lets ((inj `(Lsyl bwd_runInj (mEqTrd (opsSym ,(pth 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anl))))
					(nil `(mEqTrd (opsSym ,(pth inj 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anr))))
				`(inotda (Lmpd anr ,(case-ex '(d) `(Lmpd ,(pth 'anr 'anl 'anr) ,(case-ex '(j x) `(sylc w32ex_emptyAt (Lsyl ,nil anl) ,(pth 'anr 'anr)))))))))))
