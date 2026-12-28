(define-library (t gather)
	(import (owl toplevel) (core file) (logic zf gather)
		(prefix (only (logic zf logic) F) logic:))
	(export F)
	(begin
		(define F (unit "gather"))
		(import-unit F logic:F)
		(tactic F gather gather)
		(def F local gatherPair ((a b wff)) wff #"a /\ b")
		(theorem F gatherExample
			((a b c d e wff) (hc #"a -> c") (hd #"b -> d") (he #"e"))
			#"a /\ b -> (c /\ d) /\ (c /\ e)"
			(proof
				(gotC #"a /\ b -> c" (Lsyl hc (by gather)))
				(gotD #"a /\ b -> d" (Lsyl hd (by gather)))
				(by gather)))
		(theorem F gatherManual ((a b c wff) (h #"b /\ a -> c")) #"a /\ b -> c"
			(proof (reordered #"b /\ a -> c" h) (Lsyl reordered (iand anr anl))))
		(theorem F gatherWhole ((a b c wff) (h #"b /\ c")) #"a -> (b /\ c) /\ a" (proof (by gather)))
		# NEGATIVE
		(theorem F gatherOrder ((a b c wff) (h #"b /\ a -> c")) #"a /\ b -> c" (proof (reordered #"b /\ a -> c" h) (by gather)))
		(theorem F gatherScope ((a b c wff) (h #"a -> c")) #"a /\ b -> c" (proof (early #"a /\ b -> c" (by gather)) (late #"a /\ b -> c" (Lsyl h anl)) late))
		(theorem F gatherFailed ((a b wff)) #"a -> b" (proof (broken #"a -> b" Lid) (by gather)))
		(theorem F gatherShadow ((a b wff) (Lid #"a -> b")) #"a -> b" (proof (by gather)))
		(theorem F gatherBinder ((bound x set) (a b (wff x))) #"A. x (a /\ b) -> A. x a" (proof (by gather)))
		(theorem F gatherImp ((a b c wff)) #"a -> b -> c" (proof (by gather)))
		(theorem F gatherAlias ((a b wff)) #"gatherPair a b -> a" (proof (by gather)))
		(theorem F gatherShape ((a wff)) #"a" (proof (by gather)))
		(theorem F gatherArgs ((a wff)) #"a -> a" (proof (by gather a)))
		(theorem F gatherOmit ((a b c d e f g h i j k l m n o p q r wff)) #"a -> b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ j /\ k /\ l /\ m /\ n /\ o /\ p /\ q /\ r" (proof (by gather)))
))
