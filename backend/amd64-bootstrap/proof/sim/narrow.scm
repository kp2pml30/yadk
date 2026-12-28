# The bottom's words of 32 bits are below 2^32: every op gives such a value
(define-library (backend amd64-bootstrap proof sim narrow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth num pS)
		(only (model amd64 mem sem) bkM-ne)
		(prefix (only (logic bytes literal helpers) F) logic/bytes/literal/helpers:)
		(prefix (only (backend amd64-bootstrap proof sim det) F)backend/amd64-bootstrap/proof/sim/det:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/narrow"))
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		(import-unit F logic/bytes/literal/helpers:F)
		(define (parts xs body) (foldr (λ (x e) `(!! eex ,x ,e)) body xs))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))
		(define V 'xSetS)

		(def F abp_narrow ((V class) (dummy x set)) wff #"A. x (V = pr (yb_bv u20) x -> yb_bits u20 x)")
		(theorem F pub abp_narrowCg ((V W class)) #"V = W -> (abp_narrow V <-> abp_narrow W)" '(:steps (by congr)))
		(theorem F abp_narrowIs ((V class) (bound x set)) #"abp_narrow V <-> A. x (V = pr (yb_bv u20) x -> yb_bits u20 x)" 'biid)
		(theorem F abp_narrowOf ((V X Y class)) #"X = Y -> ((V = pr (yb_bv u20) X -> yb_bits u20 X) <-> (V = pr (yb_bv u20) Y -> yb_bits u20 Y))" '(:steps (by congr)))
		(theorem F pub abp_narrowAt ((V X class)) #"(abp_narrow V /\ xSet X) /\ V = pr (yb_bv u20) X -> yb_bits u20 X"
			`(Lmpd anr (!! opsUse x ,(pth 'anl 'anr) (mpbid (Lsyl abp_narrowOf anr) (Lsyl (!! eal x) (Lsyl (bi1i (!! abp_narrowIs x)) ,(pth 'anl 'anl 'anl)))))))

		# -- A value by its type

		(theorem F abp_bitsOf ((N X M Y class)) #"N = M /\ X = Y -> (yb_bits N X <-> yb_bits M Y)" '(:steps (by congr)))
		# in the context (G /\ V = pr T y) /\ V = pr (yb_bv 32) x, with the set T, the 2 equations of the types and contents
		(define (same-value set-t) `(xInjD ,set-t ,V ,(pS (num 0) (num 32)) ,V (mEqTrd (opsSym (Lsyl anr anl)) anr)))
		(define (all body) `(Lsyl (bi2i (!! abp_narrowIs x)) (!! ialda x ,body)))
		(define (bv t) `(xInjD ,(num 0) ,t ,(num 0) ,(num 32) ,(fst (same-value (pS (num 0) t)))))
		(theorem F abp_narrowBits ((V class) (n y set)) #"yb_bits n y /\ V = pr (yb_bv n) y -> abp_narrow V"
			(all `(mpbid (Lsyl abp_bitsOf (iand ,(snd (bv V)) ,(snd (same-value (pS (num 0) V))))) ,(pth 'anl 'anl))))
		(theorem F abp_narrowCode ((V class) (s y set)) "T. /\\ V = pr (yb_code s) y -> abp_narrow V"
			(all `(sylc absurd (La1i ,(bkM-ne 1 0)) ,(fst `(xInjD ,(num 1) ,V ,(num 0) ,(num 32) ,(fst (same-value (pS (num 1) V))))))))
		(theorem F abp_narrow64 ((V class) (y set)) "T. /\\ V = pr (yb_bv u40) y -> abp_narrow V"
			(all `(sylc absurd (La1i ,(bkM-ne 64 32)) ,(snd (bv (num 64))))))
		(theorem F abp_narrow1 ((V class) (y set)) "T. /\\ V = pr (yb_bv u1) y -> abp_narrow V"
			(all `(sylc absurd (La1i ,(bkM-ne 1 32)) ,(snd (bv (num 1))))))
		(theorem F abp_narrowNone ((V class)) "V = mz -> abp_narrow V"
			(all `(sylc absurd (La1i (xPairNe ,(pS (num 0) (num 32)))) (mEqTrd (opsSym anr) anl))))
		(define (by-content lemma) `(!! opsUse y Lid (mpbird (Lsyl abp_narrowCg (Lsyl xEq2 (opsSym anr))) (Lsyl ,lemma (La1i (ax_mp tru (iand Lid (La1i mEqId))))))))
		(theorem F pub abp_narrowBig ((X class)) "xSet X -> abp_narrow (pr (yb_bv u40) X)" (by-content 'abp_narrow64))
		(theorem F pub abp_narrowFlag ((X class)) "xSet X -> abp_narrow (pr (yb_bv u1) X)" (by-content 'abp_narrow1))
		# of a width that is no name
		(theorem F abp_narrowSized ((V N class) (y set)) #"yb_bits N y /\ V = pr (yb_bv N) y -> abp_narrow V"
			`(!! opsUse n (Lsyl (!! eximi n anr) ,(pth 'anl 'anl 'anl 'anl)) (Lsyl abp_narrowBits (iand
				(mpbird (Lsyl abp_bitsOf (iand anr (La1i mEqId))) (Lsyl anl anl)) (mEqTrd (Lsyl anr anl) (Lsyl xEq1 (Lsyl xEq2 (opsSym anr))))))))

		# -- The ops

		(define (is-64 p) `(Lsyl abp_narrow64 (iand (La1i tru) ,p)))
		(define (code p) `(Lsyl abp_narrowCode (iand (La1i tru) ,p)))
		(theorem F abp_coreNarrow ((P L F G V class) (bound n x b s k w set)) "yb_core P L F G V -> abp_narrow V"
			`(eori ,(parts '(n x) '(Lsyl abp_narrowBits anr)) ,(parts '(b s k w) (code (pth 'anr 'anr)))))
		(theorem F abp_intNarrow ((F G V class) (bound n z set)) "yb_int F G V -> abp_narrow V"
			(parts '(n z) `(Lsyl abp_narrowBits (iand ,(pth 'anl 'anr) ,(pth 'anl 'anl)))))
		(theorem F abp_ptrNarrow ((P L F G V class) (bound a s w set)) "code_ptr_op P L F G V -> abp_narrow V"
			(with-dummies (k) (parts '(a s w) `(eori ,(is-64 (pth 'anr 'anr)) ,(code (pth 'anr 'anr 'anr))))))
		(theorem F abp_memNarrow ((F G M V N class) (bound a p k b x set)) "mem_raw_op F G M V N -> abp_narrow V"
			(let ((none `(Lsyl abp_narrowNone ,(pth 'anr 'anr 'anr 'anr))))
				(parts '(a p k b x) (split 'anr
					(split 'anr `(Lsyl abp_narrowSized (iand ,(pth 'anr 'anr 'anl 'anr 'anl) ,(pth 'anr 'anr 'anr 'anl))) none) none))))
		(theorem F abp_linuxNarrow ((F G M V N E class) (bound n c r set)) "linux_amd64_op F G M V N E -> abp_narrow V"
			(with-dummies (f a x p k j y) (parts '(n c r) (is-64 (pth 'anl 'anr)))))
		(theorem F abp_wasiNarrow ((F G M V N E class) (bound f a n x p c r set)) "wasip1_op F G M V N E -> abp_narrow V"
			(parts '(f a n x p c r) (is-64 (pth 'anl 'anr 'anr))))
		(theorem F pub abp_opNarrow ((P L F G M V N E class)) "yb_op P L F G M V N E -> abp_narrow V"
			`(eori (eori (Lsyl (eori (eori (!! abp_coreNarrow d1 d2 d3 d4 d5 d6) (!! abp_intNarrow d1 d2)) (!! abp_ptrNarrow d1 d2 d3)) anl)
				(Lsyl (!! abp_memNarrow d1 d2 d3 d4 d5) anl)) (eori (!! abp_linuxNarrow d1 d2 d3) (!! abp_wasiNarrow d1 d2 d3 d4 d5 d6 d7))))
))
