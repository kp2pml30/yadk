# Calls of fresh, in before.scm, and what ya-elab/fix-fresh.scm makes of them, in after.scm (tests/fresh.sh)
(define-library (t fresh)
	(import (owl toplevel) (core file) (core mm1) (prefix (tests steps logic) logic:))
	(export F)
	(begin
		(define F (unit "fresh"))
		(import-unit F logic:F)
		(def F local allz ((a wff) (dummy y nat)) wff #"al y (P y -> a)")
		(def F local allp ((dummy y nat)) wff #"al y (P y)")
		(def F local impz ((a wff) (dummy y nat)) wff #"al y (P y) -> a")

		# no dummy: what begins its own line goes left, and strings do not
		(theorem F none ((a b wff) (h #"b")) #"a -> b" '(ax_1 h))
		(theorem F shifted ((a b wff) (h #"b")) #"a -> b"
			(refine
				# why
				'(ax_mp
					ax_1 h)))
		(theorem F lines ((a b wff) (h #"b")) #"a -> b"
			'(! ax_mp _ #"a ->
b" # what h gives
				ax_1 h))

		# an argument left out: of a call, of a name alone, after an @, with the holes there were
		(theorem F call ((a wff) (h #"a")) #"a"
			'(!! ax_inst aux1 (ax_gen
				(ax_1 h))))
		(theorem F self ((bound x nat) (a wff)) #"al x (P x) -> a -> al x (P x)" 'ax_1)
		(theorem F alone ((a wff) (h #"allp")) #"a -> allp" '(ax_mp (!! self aux1) h))
		(theorem F at ((a wff) (h #"a")) #"a" '(!! ax_inst aux1 @ ax_gen @ ax_1 h))
		(theorem F hole ((a wff) (h #"a")) #"a" '(!! ax_inst aux1 (! ax_gen _ _ (ax_1 h))))
		(theorem F holes ((a wff) (h #"a")) #"a" '(! ax_inst aux1 _ (ax_gen (ax_1 h))))
		(theorem F twice ((a b wff) (h #"a") (k #"b")) #"a /\ b"
			'(ax_an (!! ax_inst aux1 (ax_gen (ax_1 h))) (ax_inst @ !! ax_gen y (ax_1 k))))
		(theorem F listed ((a wff) (h #"a")) #"a" (list '!! 'ax_inst 'aux1 (list 'ax_gen '(ax_1 h))))

		# a dummy of a definition, which no bound argument is
		(theorem F unfolded ((a wff) (h #"impz a") (k #"allp")) #"a" (with-dummies (aux1) '(ax_mp h k)))

		# a regular argument at a !!, also when a helper has the dummy too
		(theorem F bang ((a wff) (h #"impz a") (k #"allp")) #"a" (with-dummies (aux1) '(!! ax_mp h k)))
		(theorem F same ((bound x nat) (a wff) (h #"al x (P x) -> a")) #"al x (P x) -> a" 'h)
		(define (again h) (list 'same h))
		(theorem F inner ((a wff) (h #"impz a") (k #"allp")) #"a" (with-dummies (aux1) `(ax_mp ,(again 'h) k)))
		# a splice after an @
		(theorem F spliced ((a b wff) (h #"a")) #"b -> a" (with-dummies (aux1) `(ax_mp ax_1 @ ax_inst ,@(list '(ax_gen (ax_1 h))))))

		# a dummy of the tactic before
		(theorem F earlier ((a wff) (h #"a")) #"a"
			(tac-then (refine '(ax_inst (ax_gen (ax_1 _)))) (with-dummies (aux1) 'h)))

		# a term that a tactic gives
		(theorem F bound ((a wff) (h #"a")) #"a"
			(mm1-proof (tac-return 'h)))
		(theorem F bound2 ((a wff) (h #"a")) #"a"
			(mm1-proof
				(tac-bind
					(tac-return '(ax_inst (ax_gen (ax_1 h)))) (lambda (%v) (with-dummies (aux1) %v)))))

		# a term with parts of other procedures, and helpers
		(define (given h) (list 'ax_1 h))
		(define (gen h) (list 'ax_gen (given h)))
		(define (inst h) (refine `(!! ax_inst aux1 (ax_gen ,(given h)))))
		(define (any-term t) (fresh t))
		(define (unused t) (fresh `(ax_inst ,t)))
		(define (proved tactic t) (tactic t))
		(theorem F parts ((a wff) (h #"a")) #"a" `(!! ax_inst aux1 ,(gen 'h)))
		(theorem F helper ((a wff) (h #"a")) #"a" (inst 'h))
		(theorem F helper2 ((a b wff) (h #"a") (k #"b")) #"b" (inst 'k))
		(theorem F differs ((a wff) (h #"a")) #"a" (any-term (list 'ax_inst (gen 'h))))
		(theorem F differs2 ((a wff) (h #"a")) #"a" (any-term 'h))
		(theorem F value ((a wff) (h #"a")) #"a" (proved fresh 'h))))
