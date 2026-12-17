# A source with statements and certificates missing, for tests/fix.sh: fixed.scm is what `fix` makes
# of it and report.expect what it says

(define-library (tests fix source)
	(import (owl toplevel) (core file) (prefix (tests steps logic) logic:))
	(export F)
	(begin
		(define F (unit "source"))
		(import-unit F logic:F)
		(prefix F P #"[]" 41)
		(term F ex ((bound x nat) (p (wff x))) wff)
		(def F both2 ((a b wff)) wff #"a /\ b")
		(infixr F both2 #"&" 35)

		# --Statements
		(theorem F statements ((a b c wff) (h1 #"a -> b") (h2 #"a") (h3 #"(a -> b) -> c")) #"c /\ b"
			(proof
				(h4 (ax_mp h1 h2)) # a comment
				(h5 _ (ax_mp h3 h1))	(h6 ? #| why |# (ax_an h5 h4))
				(h7
					# the term
					(ax_mp ax_1 h6))
				(h8(ax_an h2 h2))
				h6))
		# variables and dummies by their names here, notation with the parentheses it needs
		(theorem F scope ((bound x nat) (p (wff x)) (n nat) (h1 #"p")) #"al x p"
			(proof
				(h3 (! ax_gen x _ h1))
				(h4 (! ax_gen z #"P z -> al x p" (ax_mp ax_1 h3)))
				(h5 (! ax_1 #"(p -> p) -> p" #"P n -> p"))
				(h6 (! ax_2 #"p -> p" #"p & p" #"(p -> p) /\ p"))
				h3))

		# --Certificates
		(theorem F pub certificates ((a b c wff) (h1 #"a") (h2 #"a -> b") (h3 #"a -> b -> c")) #"c /\ b"
			(proof
				(h4 #"c" (by search))
				(h5 #"c /\ b" (ax_an (by search) (by search)))
				(h6 #"c /\ b" (ax_an (by search # what finds it
					) (by search)))
				(h7 #"c /\ b" (ax_an h4 @ by search))
				(h8 #"b" (by search :cert (h3 h1)))
				(h9 #"b" (by search
					:cert # the old one
						(h1)))
				(h10 #"b" (by assumption :cert (none)))
				(h11 #"b" (by assumption # none is needed
					:cert (none)))
				(h12 (ax_an (! ax_1 a b) h11))
				(by conj h4 h8)))

		# --Holes
		(theorem F holes ((a b wff) (h1 #"a")) #"b /\ (a /\ a)"
			(proof
				(h3 #"a /\ a" (ax_an _ h1))

				(h4 #"al y (P y -> a)" (! ax_gen y _ ?))
				(h5 (ax_an h1 ?))
				(h6 #"b" ?)
				(h7 #"b" (ax_mp _ h1))
				(ax_an ?x h3)))

		# --What stays
		(tactic F restless (λ (goal ctx args cert) (values 'h1 (if cert (list 'more cert) 'one))))
		(theorem F stays ((a b wff) (h1 #"a")) #"a"
			(proof
				(h2 #"b" (by search :cert (h1)))
				(h3 #"a" (by restless))
				(h4 (by search))
				(h5 #"b /\ a" (ax_an (by search) (by search :cert (h2))))
				(h6 _ (ax_an h4 h1))
				(h7 _ (ax_an h1))
				h1))

		# --Edits that would break something else, or lose it
		(tactic F early (λ (goal ctx args cert) (if (< (length (get ctx 'hyps #f)) 4) (values 'h1 #f) (values #f "too late"))))
		(theorem F later ((a wff) (h1 #"a")) #"a /\ a"
			(proof
				(h2 #"a /\ a" (ax_an _ h1))
				(h3 (ax_an h1 h1))
				(h4 #"a" (by early))
				h2))
		(theorem F silent ((a wff) (h1 #"a")) #"a /\ a"
			(proof
				(h9 _ (ax_an h1)) # no tactic after a failed step says that it gives up
				(h2 #"a /\ a" (ax_an _ h1))
				(h3 #"a /\ a" (ax_an h1 h1))
				(h4 #"a" (by early))
				h2))
		(theorem F hopeless ((a b c wff) (h1 #"a -> b") (h2 #"a")) #"b"
			(proof
				(h3 _ (ax_mp h1 _))
				(h5 #"c" (by search)) # nor this one, before h3 is proved
				(ax_mp h1 h2)))
		(theorem F nothing ((a wff) (h1 #"a")) #"a" (proof))
		(theorem F taken ((a wff) (h1 #"a")) #"a"
			(proof
				(k1 #"a /\ a" (ax_an ? h1)) # not h3 either
				(k2 #"al h2 (P h2) -> a -> al h2 (P h2)" ax_1)
				h1))
		(theorem F kept ((a b wff) (h1 #"a")) #"a"
			(proof
				(h2 #"a" (by search :cert (h3 # why
					)))
				(h3 #"a" (by assumption . (:cert (h3))))
				(h4 #"a /\ b" (ax_an (by assumption :cert (no)) nope))
				(h5 #"a /\ a" (ax_an (by assumption :cert (no)) _))
				(h6 #"a" (by search))
				(h6 (by search))
				(by assumption :cert (no))))

		(theorem F meanwhile ((a b wff) (h1 #"a")) #"b"
			(proof
				(h2 #"b /\ a" (ax_an ? h1))
				(by search :cert (h9)))) # found once h3 is there
		(set-option F extra-args (λ (e ps) (fold (λ (acc p) (list 'ax_an (list 'ax_mp acc p) p)) e ps)))
		(theorem F twice ((a b wff) (h1 #"a -> b") (h2 #"a")) #"a"
			(proof
				(h4 #"b /\ a" (h1 (by search :cert (no))))
				(h5 #"b /\ a" (h1 (by search)))
				(h6 #"b /\ a"
					(h1
						_))
				h2))

		# --What no text of a theorem is
		(define G (unit "other"))
		(import-unit G logic:F)
		(tactic G look (λ (goal ctx args cert) (if (eq? cert 'f) (values #f "not g") (values 'h1 'g))))
		(tactic F look (λ (goal ctx args cert) (if (eq? cert 'g) (values #f "not f") (values 'h1 'f))))
		(theorem G same ((a wff) (h1 #"a")) #"a" (proof (by look :cert g)))
		(theorem F same ((a wff) (h1 #"a")) #"a" (proof (by look :cert g)))
		(theorem F quoted ((a wff) (h1 #"a")) #"a" `(proof (h2 (ax_mp ax_1 h1)) (by search)))
		(define-syntax made
			(syntax-rules ()
				((made f . parts) (theorem f . parts))))
		(made F by_macro ((a wff) (h1 #"a")) #"a" (proof (h2 (ax_an h1 h1)) (by search)))
		(generate F
			(λ (env param)
				`((local (theorem generated ((reg a wff ())) ((h1 a)) a) (:steps (h2 (ax_an h1 h1)) (by search))))))
		(define text "(theorem F by_macro ((a wff) (h1 #\"a\")) #\"a\" (proof (h2 _ h1) (by search)))")
		#| (theorem F stays ((a wff) (h1 #"a")) #"a" (proof (by search))) |#
		(theorem F last ((a wff) (h1 #"a")) #"a" (proof (by search)))))
