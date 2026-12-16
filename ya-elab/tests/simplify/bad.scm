(define-library (t consumer)
	(import (owl toplevel) (core file) (prefix (only (t setup) F) setup:))
	(export F)
	(begin
		(define F (unit "simplify/consumer"))
		(import-unit F setup:F)
		(theorem F discovery ((a wff)) #"((a /\ a) /\ (a /\ a)) <-> (a \/ a)"
			(proof (by simplify)))
		(theorem F discover_rev ((a b c set) (h #"a =s b") (k #"b =s c")) #"c =s a"
			(proof (by simplify h (rev k))))
		(theorem F order_h ((a b set) (h #"a =s b") (k #"a =s b")) #"a =s b"
			(proof (by simplify h k)))
		(theorem F order_k ((a b set) (h #"a =s b") (k #"a =s b")) #"a =s b"
			(proof (by simplify k h)))
		(theorem F malformed ((a wff)) #"a /\ a <-> a"
			(proof (by simplify :cert ((left (0) anidm)))))
		(theorem F disabled ((a wff)) #"~~a <-> a"
			(proof (by simplify :cert ((left () notnot)))))
		(theorem F mismatch ((a b wff)) #"a /\ b <-> a"
			(proof (by simplify :cert ((left () anidm)))))
		(theorem F incomplete ((a wff)) #"a /\ a <-> a \/ a"
			(proof (by simplify :cert ((left () anidm)))))
		(theorem F loop ((a b set) (h #"a =s b")) #"a =s b"
			(proof (by simplify h (rev h))))
		(theorem F missing ((a b c set) (h #"a =s b")) #"(a es. c) <-> (b es. c)"
			(proof (by simplify h)))
		(theorem F missing_cert ((a b c set) (h #"a =s b")) #"(a es. c) <-> (b es. c)"
			(proof (by simplify h :cert ((left (1) h)))))
		(theorem F unequal ((a b wff)) #"a <-> b"
			(proof (by simplify)))
		(theorem F bad_local ((a wff)) #"a <-> a"
			(proof (by simplify nope)))
		(theorem F collision ((a b set) (anidm #"a =s b")) #"a =s b"
			(proof (by simplify anidm)))
		(theorem F refl_collision ((a wff) (Lbiid #"a")) #"a <-> a"
			(proof (by simplify)))
		(theorem F helper_collision ((a wff) (ax_mp #"a")) #"a <-> (a /\ a)"
			(proof (by simplify :cert ((right () anidm)))))))
