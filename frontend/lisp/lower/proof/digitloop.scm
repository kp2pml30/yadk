# What the loops of shifts and bit ops over digits share: the object that is made, where they end, and steps after a write
(define-library (frontend lisp lower proof digitloop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64)
		(only (frontend lisp lower proof slots) entered)
		(only (frontend lisp lower proof answers) pow)
		(only (frontend lisp lower proof lets) after lit shl sum)
		(prefix (only (frontend lisp lower proof slots) F) frontend/lisp/lower/proof/slots:)
		(prefix (only (frontend lisp lower proof masks) F) frontend/lisp/lower/proof/masks:)
		(prefix (only (frontend lisp lower proof digitops) F) frontend/lisp/lower/proof/digitops:)
		(prefix (only (frontend lisp lower proof digitshift) F) frontend/lisp/lower/proof/digitshift:)
		(prefix (only (frontend lisp lower proof shifts) F) frontend/lisp/lower/proof/shifts:))
	(export F object number rows part goes env-of any word far-digit far-place plain made-env shifted)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitloop"))
		(import-unit F frontend/lisp/lower/proof/digitops:F)
		(import-unit F frontend/lisp/lower/proof/digitshift:F)
		(import-unit F frontend/lisp/lower/proof/shifts:F)
		(import-unit F frontend/lisp/lower/proof/masks:F)
		(import-unit F frontend/lisp/lower/proof/slots:F)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (any x) (str "(pr yo_any " x ")"))
		(define (word x) (str "(pr (yb_bv u40) " x ")"))
		(define (object h) (cons ANY `(La1i ,h)))
		(define (number h) (cons BV64 `(La1i ,h)))
		(define (rows vals) (map (λ (e) (list (car e) (λ (_) (cadr e)) (caddr e))) (entered vals)))
		# the parts of the context at depth D before its first depth
		(define (part . path) (λ (d) (apply pth (cons (up d) path))))
		(define (goes store env n) (str "lz_goes U I T P Y C L " store " M " env " lzb_" (number->string n) " S"))
		(define (env-of . xs) (str "(sxd_from1 " (foldr (λ (x r) (str "(sxd_cons " x " " r ")")) "mz" xs) ")"))

		# -- The object as the value of a name

		(define made-text #"E. o (X = yo_ofObj o /\ lz_counting H G N D o)")
		(def F lz_madeAt ((H G N D X class) (dummy o set)) wff made-text)
		(theorem F ldlMadeE ((H G N D X class) (bound o set)) (str "lz_madeAt H G N D X -> " made-text) 'Lid)
		(theorem F ldlMadeI ((H G N D X class) (bound o set)) (str made-text " -> lz_madeAt H G N D X") 'Lid)
		(theorem F ldlObjIs ((G A X Q class)) #"X = Q -> (skv_is G A (pr yo_any X) <-> skv_is G A (pr yo_any Q))" (proof (by congr)))
		# the environment ENV where the object at K is the one that IS says
		(define (made-env env k is)
			(map (λ (e) (if (= (car e) k) (list k (λ (d) `(mpbid (Lsyl ldlObjIs ,(is d)) ,((cadr e) d))) (caddr e)) e)) env))
		# ENV for a context that starts OFF later
		(define (shifted env off) (map (λ (e) (list (car e) (λ (d) ((cadr e) (+ d off))) (caddr e))) env))

		# -- The end: `trim` with the number V in the N digits of the object, and the sign G

		(define ends-text
			(str #"A. h A. d (lz_madeAt H h N d O /\ lz_digits d N V -> lz_goes U I T P Y C L h M "
				(env-of (any "O") (word "N") (word "G") (any "F") (any "Z")) " lzb_71 S)"))
		(def F lz_trimsTo ((U I T P Y C L H M S O F Z N G V class) (dummy h d set)) wff ends-text)
		(theorem F ldlEndsAt ((U I T P Y C L H M S O F Z N G V class) (bound h d set))
			(str #"lz_trimsTo U I T P Y C L H M S O F Z N G V /\ (lz_madeAt H h N d O /\ lz_digits d N V) -> lz_goes U I T P Y C L h M " (env-of (any "O") (word "N") (word "G") (any "F") (any "Z")) " lzb_71 S")
			`(Lmpd anr ,(all-of '(h d) 'anl)))

		# -- Places of digits below 2^32, as a shift to the left may have them

		(theorem F ldlNextLow ((I class)) #"pNat I /\ paLT I u100000000 -> paLT (ms I) word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F ldlPlaceLow1 ((I class)) #"pNat I /\ paLT I u100000000 -> paLT (pMul u8 (ms I)) word_mod64" (proof (by lia :cert ((0 8)))))
		(theorem F ldlPlaceLow ((I class)) #"pNat I /\ paLT I u100000000 -> paLT (lz_digitPlace I) word_mod64" (named 'ldlPlaceLow1))
		(define (plain nat low) (λ (d) `(Lsyl skxRemSelf (iand ,(nat d) ,(low d)))))
		(define (far-digit nat low)
			(let ((next (λ (d) `(Lsyl lzPlaceNext2 (iand ,(nat d) ,refl)))) (below (λ (d) `(Lsyl ldlNextLow (iand ,(nat d) ,(low d))))))
				(sum 64 nat (lit 1) (λ (d) (fst (next d))) below
					(λ (d) `(mpbird (Lsyl skxRemC ,(snd (next d))) (Lsyl skxRemSelf (iand ,(fst (next d)) ,(below d))))))))
		(define (far-place nat low)
			(λ (k d env go)
				((far-digit nat low) k d env
					(λ (env)
						((shl (λ (d) `(Lsyl pSuccNat ,(nat d))) (λ (d) `(Lsyl lz_digitPlaceNat ,(nat d))) (λ (d) `(Lsyl ldlPlaceLow (iand ,(nat d) ,(low d))))
								(λ (d) `(Lsyl lzPlaceTimes ,(nat d))))
							(after 1 k) d env go)))))

		# -- Shifts by less than 32

		(theorem F ldlPowLow ((B class)) #"pNat B /\ paLT B u20 -> paLT (pow2 B) lz_base"
			`(mpbid (La1i (ax_mp lzPow32 ordLtCongR)) (Lsyl lbsPowMono (iand (iand anl ,(nat 32)) anr))))
		(theorem F ldlInWord ((B class)) #"pNat B /\ paLT B u20 -> paLT B u40" (proof (by lia :cert ((0 1)))))
))
