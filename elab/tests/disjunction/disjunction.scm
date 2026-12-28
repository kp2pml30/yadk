(define-library (t disjunction)
	(import (owl toplevel) (core file) (logic zf gather) (logic zf collect)
		(only (core tactic) refine) (prefix (only (logic zf logic) F) logic:))
	(export F)
	(begin
		(define F (unit "disjunction"))
		(import-unit F logic:F)
		(tactic F gather gather)
		(def F local either ((a b wff)) wff #"a \/ b")
		# Neither the root nor the inherited disjunction needs a split.
		(theorem F whole ((a b c wff) (eorda #"c") (orld #"c") (orrd #"c"))
			#"(a \/ b) /\ c -> (a \/ b) /\ c" (proof (by gather or)))
		(theorem F retain ((a b c wff) (eorda #"c") (orld #"c") (orrd #"c"))
			#"(a \/ b) /\ c -> c /\ (a \/ b)" (refine collect-or))
		# PAIRED
		(theorem F named ((a b c d e wff) (h #"a \/ b -> c") (k #"d"))
			#"(a \/ b) /\ e -> (b \/ a) /\ (c /\ d)"
			(proof (got #"(a \/ b) /\ e -> c" (Lsyl h anl)) (by gather or)))
		(theorem F mixed ((a b c d e wff))
			#"((a /\ c) \/ (b \/ d)) /\ e -> (d \/ (b \/ a)) /\ e" (refine collect-or))
		(theorem F nested ((a b c wff) (h #"b \/ a -> c"))
			#"a \/ b -> c" `(Lsyl h ,collect-or))
		(theorem F retry ((a b c wff)) #"a -> (a /\ b) \/ (c \/ a)" (proof (by gather or)))
		# END PAIRED
		# Exact inherited choice inside fallback, despite shadowed right introduction.
		(theorem F exact ((a b c wff) (orrd #"c")) #"(b \/ a) /\ c -> (b \/ a) /\ (c \/ a)" (refine collect-or))
		# NEGATIVE
		(theorem F oneSide ((a b wff)) #"a \/ b -> a" (proof (by gather or)))
		(theorem F noLeak ((a b wff)) #"a \/ b -> a /\ b" (refine collect-or))
		(theorem F noHint ((a b wff)) #"a \/ b -> a" (refine collect))
		(theorem F noSuggestion ((a b wff)) #"a \/ b -> a" (proof (by gather)))
		(theorem F alias ((a b wff)) #"either a b -> b \/ a" (refine collect-or))
		(theorem F binder ((bound x set) (a b (wff x))) #"A. x (a \/ b) -> A. x (b \/ a)" (proof (by gather or)))
		(theorem F implication ((a b c wff)) #"a -> b -> a \/ c" (refine collect-or))
		(theorem F shadow ((a b c wff) (eorda #"c")) #"a \/ b -> b \/ a" (proof (by gather or)))
		(theorem F shadowDefault ((a b c wff) (eorda #"c")) #"a \/ b -> b \/ a" (proof (by gather)))
		(theorem F blocked ((a b wff) (orrd #"a")) #"a -> b \/ a" (refine collect-or))
		(theorem F blockedDefault ((a b wff) (orrd #"a")) #"a -> b \/ a" (refine collect))
		(theorem F collectCut ((a b wff)) #"a \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b -> b \/ a" (refine collect-or))
		(theorem F collectDefault ((a b wff)) #"a \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b -> b \/ a" (refine collect))
		# Nine nested left branches exceed the depth bound before any leaf succeeds.
		(theorem F cut ((a b wff)) #"a \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b -> b \/ a" (proof (by gather or)))
		(theorem F cutDefault ((a b wff)) #"a \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b \/ b -> b \/ a" (proof (by gather)))
		(theorem F failed ((a b wff)) #"a \/ b -> b \/ a"
			(proof (bad #"a \/ b -> b \/ a" (by gather)) (by gather)))
))
