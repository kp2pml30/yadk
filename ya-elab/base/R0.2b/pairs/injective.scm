# Transpiled from R0.2b/pairs/injective.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b pairs injective)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b pairs succ) F) R0.2b/pairs/succ:))
	(export F)
	(begin
		(define F (unit "R0.2b/pairs/injective.mm1"))
		(import-unit F R0.2b/pairs/succ:F)
		(def F local parts ((a b s t p set)) wff #"upair a a s /\ upair a b t /\ upair s t p")
		(theorem F splitD ((G a b q wff) (h #"G -> a \/ b") (l #"G -> a -> q") (r #"G -> b -> q")) #"G -> q"
			'(Lmpd h (eord l r)))
		(theorem F memberFrom ((x y a set)) #"x =s y -> a es. y -> a es. x"
			'(Lsyl ax_9 eqcom))
		(theorem F everyFirst ((G wff) (a b s t p v set) (h #"G -> parts a b s t p") (hv #"G -> v es. p"))
			#"G -> a es. v"
			'(splitD (mpbid (Lsyl upAt (Lsyl anr h)) hv)
				(Lsyl (Lcom12 memberFrom) (Lsyl upLeft (Lsyl anll h)))
				(Lsyl (Lcom12 memberFrom) (Lsyl upLeft (Lsyl anlr h)))))
		(theorem F firstD
			((G wff) (a b s t p c d u v set) (h #"G -> parts a b s t p") (j #"G -> parts c d u v p"))
			#"G -> a =s c"
			'(Lsyl eqcom @ Lsyl (bi1i oridm) @ mpbid (Lsyl upAt (Lsyl anll h))
				(everyFirst j (Lsyl upLeft (Lsyl anr h)))))
		(theorem F possible
			((G wff) (a b s t p v x set) (h #"G -> parts a b s t p") (hv #"G -> v es. p") (hx #"G -> x es. v"))
			#"G -> x =s a \/ x =s b"
			'(splitD (mpbid (Lsyl upAt (Lsyl anr h)) hv)
				(exp @ orld @ Lsyl (bi1i oridm) @ mpbid (Lsyl upAt (Lsyl anll (anwl h)))
					(sylc ax_9 anr (anwl hx)))
				(exp @ mpbid (Lsyl upAt (Lsyl anlr (anwl h))) (sylc ax_9 anr (anwl hx)))))
		(theorem F possibleD
			((G wff) (a b s t p c d u v set) (h #"G -> parts a b s t p") (j #"G -> parts c d u v p"))
			#"G -> b =s c \/ b =s d"
			'(possible j (Lsyl upRight (Lsyl anr h)) (Lsyl upRight (Lsyl anlr h))))
		(theorem F sameSecond
			((G wff) (a b c d set) (f #"G -> a =s c") (r #"G -> b =s c \/ b =s d")
				(l #"G -> d =s a \/ d =s b"))
			#"G -> b =s d"
			'(splitD r
				(exp @ splitD (anwl l) (exp @ eqtr4d (eqtr4d anlr (Lsyl f anll)) anr) (exp @ Lsyl eqcom anr))
				(La1i Lid)))
		(theorem F partsBoth ((a b s t p c d u v set))
			#"parts a b s t p -> parts c d u v p -> (a =s c /\ b =s d)"
			'(exp @ iand (firstD anl anr)
				(sameSecond (firstD anl anr) (possibleD anl anr) (possibleD anr anl))))
		(theorem F pub opInject ((a b c d p set)) #"zOp a b p -> zOp c d p -> (a =s c /\ b =s d)"
			'(!! eex s @ !! eex t @ Lcom12 @ !! eex u @ !! eex v @ Lcom12 partsBoth))))
