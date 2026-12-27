# From a list of items to one behind it: some items off the top, none of them an `op-program`
(define-library (backend baseline proof passages)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open ex)
		(backend object proof tac)
		(only (backend baseline proof items) ind-none ind-one)
		(only (backend baseline proof made) on from same sym)
		(prefix (only (backend baseline proof items) F) backend/baseline/proof/items:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/passages"))
		(import-unit F backend/baseline/proof/items:F)
		(import-unit F frontend/sx/text/unique:F)
		(define (str . parts) (flat (foldr string-append "" parts)))
		(define V 'xSetS)
		(define pair `(xSetP ,V ,V))

		(def F pub blp_isProgram ((F class) (dummy t e x set)) wff "E. t E. e E. x F = blt_with (pr blc_op_program t) e x")
		(define (passed-row i y) (str "E. r " y #" = pr r r \/ E. f E. r E. s ((pr r s e. " i #" /\ ~ blp_isProgram f) /\ " y " = pr (pr f r) s)"))
		(def F pub blp_passedRule ((dummy i y f r s set)) class (str "relationClass i y (" (passed-row "i" "y") ")"))
		(def F pub blp_passed ((R S class)) wff "sx_ind blp_passedRule (pr R S)")
		(theorem F bpa_isProgramC ((F G class)) "F = G -> (blp_isProgram F <-> blp_isProgram G)" (proof (by congr)))
		(def F local bpa_row ((I Y class) (dummy f r s set)) wff (passed-row "I" "Y"))
		(theorem F bpa_rowC ((I J X Y class)) #"I = J /\ X = Y -> (bpa_row I X <-> bpa_row J Y)" (proof (by congr)))
		(theorem F bpa_rowAt ((i y set)) "iterEdge i y blp_passedRule <-> bpa_row i y"
			(named `(!! relationAt i1 y1 @ exp @ Lsyl bpa_rowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F bpa_noneRow ((i y set) (bound r set)) "y = pr r r -> bpa_row i y" (named '(orld (Lsyl (!! iex r) Lid))))
		(theorem F bpa_moreRow ((i y set) (bound f r s set)) #"(pr r s e. i /\ ~ blp_isProgram f) /\ y = pr (pr f r) s -> bpa_row i y" (named `(orrd ,(ex '(f r s) 'Lid))))
		(theorem F bpa_passedNone ((bound r set)) "T. -> blp_passed r r" (named (ind-none 'bpa_rowAt pair '(Lsyl (!! bpa_noneRow r) Lid))))
		(theorem F bpa_passedMore ((bound f r s set)) #"blp_passed r s /\ ~ blp_isProgram f -> blp_passed (pr f r) s"
			(named (ind-one 'bpa_rowAt `(xSetP ,pair ,V) 'anl
				'(Lsyl (!! bpa_moreRow f r s) (iand (iand (Lsyl blt_mem (iand (Lsyl anr (Lsyl anl anl)) anr)) (Lsyl anr (Lsyl anl (Lsyl anl anl)))) (Lsyl anr anl))))))
		(theorem F bpa_passedC ((R S T U class)) #"R = T /\ S = U -> (blp_passed R S <-> blp_passed T U)" (proof (by congr)))
		(theorem F pub blp_passedNone ((R class) (hR "xSet R")) "T. -> blp_passed R R"
			(named '(!! opsUse r (La1i hR) (mpbid (Lsyl bpa_passedC (iand anr anr)) (La1i (ax_mp tru (!! bpa_passedNone r)))))))
		(theorem F pub blp_passedMore ((F R S class) (hF "xSet F") (hR "xSet R") (hS "xSet S")) #"blp_passed R S /\ ~ blp_isProgram F -> blp_passed (pr F R) S"
			(named `(!! opsUse f (La1i hF) (!! opsUse r (La1i hR) (!! opsUse s (La1i hS)
				(mpbid (Lsyl bpa_passedC (iand (sylc xPairEq ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (Lsyl (!! bpa_passedMore f r s) (iand
					(mpbird (Lsyl bpa_passedC (iand ,(at 3 2) ,(at 3 3))) ,(fst (up 3)))
					(mpbird (noteqd (Lsyl bpa_isProgramC ,(at 3 1))) ,(snd (up 3)))))))))))

		# --The 1st step of such a way, by induction: each member is one, and says so of itself
		(define (behind x f r s) (str "(" x " = pr (pr " f " " r ") " s " -> " s " = pr " f " " r #" \/ blp_passed " r " " s ")"))
		(define behind-text (str #"sx_ind blp_passedRule X /\ A. f A. r A. s " (behind "X" "f" "r" "s")))
		(def F local bpa_behind ((X class) (dummy f r s set)) wff behind-text)
		(theorem F bpa_behindAll ((X class) (bound f r s set)) (str "bpa_behind X -> " behind-text) (named 'Lid))
		(theorem F bpa_behindC ((X Y class)) "X = Y -> (bpa_behind X <-> bpa_behind Y)" (proof (by congr)))
		(theorem F bpa_behindIs ((R S class)) "bpa_behind (pr R S) -> blp_passed R S" (named 'anl))
		(theorem F bpa_behindAt ((X F R S G T U class)) (str #"F = G /\ (R = T /\ S = U) -> (" (behind "X" "F" "R" "S") " <-> " (behind "X" "G" "T" "U") ")") (proof (by congr)))
		(theorem F bpa_behindFor ((X F R S class) (hF "xSet F") (hR "xSet R") (hS "xSet S")) (str "bpa_behind X -> " (behind "X" "F" "R" "S"))
			(named `(!! opsUse f (La1i hF) (!! opsUse r (La1i hR) (!! opsUse s (La1i hS) (mpbid (Lsyl bpa_behindAt (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (!! eal s) (Lsyl (!! eal r) (Lsyl (!! eal f) (Lsyl anr (Lsyl (!! bpa_behindAll f r s) ,(up 3))))))))))))
		(define (alls p) `(!! iald f2 (!! iald r2 (!! iald s2 (exp ,p)))))
		(theorem F bpa_behindNone ((y q set)) "y = pr q q -> bpa_behind y"
			(let ((is `(xInjD ,V ,V ,pair ,V ,(tr (sym 'anl) 'anr))))
				(named `(iand (mpbird (Lsyl sx_indCong Lid) (La1i (ax_mp tru (blp_passedNone ,V)))) ,(alls `(orld ,(tr (sym (snd is)) (fst is))))))))
		(theorem F bpa_behindMore ((y f r s set)) #"(bpa_behind (pr r s) /\ ~ blp_isProgram f) /\ y = pr (pr f r) s -> bpa_behind y"
			(let* ((was `(Lsyl bpa_behindIs ,(on 'anl 'anl))) (is `(xInjD ,pair ,V ,pair ,V ,(tr (sym (on 'anl 'anr)) 'anr))))
				(named `(iand (mpbird (Lsyl sx_indCong anr) (Lsyl (blp_passedMore ,V ,V ,V) (iand ,was ,(on 'anl 'anr))))
					,(alls `(orrd (mpbid (Lsyl bpa_passedC (iand ,(snd `(xInjD ,V ,V ,V ,V ,(fst is))) ,(snd is))) (Lsyl ,was anl))))))))
		(define all #"A. o1 (o1 es. i -> o1 ec. {v | bpa_behind v})")
		(theorem F bpa_behindRow ((i y set) (bound o1 v f r s set)) (str "bpa_row i y -> " all " -> y ec. {v | bpa_behind v}")
			(named `(exp (Lsyl sx_elAt (Lsyl (ax_mp xSetS (!! sx_abI v w6 bpa_behindC)) ,(open 'anl
				(list '(r) '(Lsyl bpa_behindNone anr))
				(list '(f r s) `(Lsyl bpa_behindMore (iand (iand
					(Lsyl (!! sx_abE v w6 bpa_behindC) (Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! sxuSub o1) ,(from 1 'anr)))) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr))))))))))
		(theorem F bpa_behindEach ((X class) (bound i y o1 v set)) "sx_ind blp_passedRule X -> bpa_behind X"
			(named '(Lsyl (!! sx_abE v w6 bpa_behindC) (!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! bpa_behindRow o1 v f5 r5 s5) (bi1i bpa_rowAt)))))))
		(theorem F pub blp_passedOut ((F R S class) (hF "xSet F") (hR "xSet R") (hS "xSet S")) #"blp_passed (pr F R) S -> S = pr F R \/ blp_passed R S"
			(named `(Lmpd ,same (Lsyl (bpa_behindFor hF hR hS) (!! bpa_behindEach i5 y5 o5 v5)))))
	))
