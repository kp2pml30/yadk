# Lists of octets, the last first: a run of the text, one with an octet more at its other end, and those of words
(define-library (frontend lisp reader proof lines)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp reader proof rounds) ruled)
		(prefix (only (frontend lisp reader proof paths) F) frontend/lisp/reader/proof/paths:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/lines"))
		(import-unit F frontend/lisp/reader/proof/paths:F)

		(def F lrn_textAt ((T Q N C class)) wff #"pr (pAdd Q N) C e. T /\ (pNat C /\ paLT C u80)")
		(def F lrn_runEdge ((T Q class) (i y set) (dummy k n c l set)) wff
			(flat #"y = pr mz lm_nil \/
				E. k E. n E. c E. l (((pr n l e. i /\ (pNat n /\ k = ms n)) /\ lrn_textAt T Q n c) /\ y = pr k (lm_pair (lp_nat c) l))"))
		(def F lrn_runRule ((T Q class) (dummy i y set)) class #"relationClass i y (lrn_runEdge T Q i y)")
		(def F lrn_stretch ((T Q N L class)) wff #"sx_ind (lrn_runRule T Q) (pr N L)")
		(def F lrn_endEdge ((H class) (i y set) (dummy x l m set)) wff
			#"y = pr lm_nil (lm_pair (lp_nat H) lm_nil) \/ E. x E. l E. m (pr l m e. i /\ y = pr (lm_pair x l) (lm_pair x m))")
		(def F lrn_endRule ((H class) (dummy i y set)) class #"relationClass i y (lrn_endEdge H i y)")
		(def F lrn_behind ((H L M class)) wff #"sx_ind (lrn_endRule H) (pr L M)")
		(def F lrn_letterly ((C class)) wff #"lr_inner C /\ ~ C = lr_point")
		(def F lrn_plainEdge ((i y set) (dummy c l set)) wff
			#"y = lm_nil \/ E. c E. l ((lrn_letterly c /\ l e. i) /\ y = lm_pair (lp_nat c) l)")
		(def F lrn_plainRule ((dummy i y set)) class #"relationClass i y (lrn_plainEdge i y)")
		(def F lrn_plain ((L class)) wff #"sx_ind lrn_plainRule L")

		(theorem F lrnTextAtC ((T Q N C M D class)) #"N = M /\ C = D -> (lrn_textAt T Q N C <-> lrn_textAt T Q M D)" (proof (by congr)))
		(theorem F lrnLetterlyC ((C D class)) #"C = D -> (lrn_letterly C <-> lrn_letterly D)" (proof (by congr)))
		(define F (ruled F "lrnRun" '((T Q class)) "lrn_runEdge" "lrn_runRule" '(lrn_textAt) '(lrnTextAtC)))
		(define F (ruled F "lrnEnd" '((H class)) "lrn_endEdge" "lrn_endRule" '() '(lrnEndEdgeC)))
		(define F (ruled F "lrnPlain" '() "lrn_plainEdge" "lrn_plainRule" '(lrn_letterly) '(lrnLetterlyC)))

		# -- The parts of each
		(define step '(:steps (by decide lrn_textAt lrn_letterly (same lrnTextAtC lrnLetterlyC))))
		(theorem F lrnRunNoneStep ((T Q class) (y i set)) #"mz = mz /\ y = pr mz lm_nil -> lrn_runEdge T Q i y" step)
		(theorem F pub lrn_runNone ((T Q class)) #"lrn_stretch T Q mz lm_nil" `(ax_mp mEqId ,(close-0 'lrnRunAt 'lrnRunNoneStep '(0 0 . 0))))
		(theorem F lrnRunMoreStep ((T Q class) (k n c l u z y i set))
			(flat #"((((((pNat n /\ k = ms n) /\ lrn_textAt T Q n c) /\ u = pr n l) /\ z = pr n l) /\ y = pr k (lm_pair (lp_nat c) l)) /\ u es. i) /\ z es. i ->
				lrn_runEdge T Q i y") step)
		(theorem F pub lrn_runMore ((T Q class) (k n c l set))
			#"(lrn_stretch T Q n l /\ (pNat n /\ k = ms n)) /\ lrn_textAt T Q n c -> lrn_stretch T Q k (lm_pair (lp_nat c) l)"
			(close-1 'lrnRunAt 'lrnRunMoreStep '(k 2 (8 . c) . l) '(iand (Lsyl anr anl) anr) '(Lsyl anl anl)))
		(theorem F lrnBehindNoneStep ((h y i set)) #"mz = mz /\ y = pr lm_nil (lm_pair (lp_nat h) lm_nil) -> lrn_endEdge h i y" step)
		(theorem F pub lrn_behindNone ((h set)) #"lrn_behind h lm_nil (lm_pair (lp_nat h) lm_nil)"
			`(ax_mp mEqId ,(close-0 'lrnEndAt 'lrnBehindNoneStep '((0 . 0) 2 (8 . h) 0 . 0))))
		(theorem F lrnBehindMoreStep ((H class) (x l m u z y i set))
			#"((((mz = mz /\ u = pr l m) /\ z = pr l m) /\ y = pr (lm_pair x l) (lm_pair x m)) /\ u es. i) /\ z es. i -> lrn_endEdge H i y" step)
		(theorem F pub lrn_behindMore ((H class) (x l m set)) #"lrn_behind H l m -> lrn_behind H (lm_pair x l) (lm_pair x m)"
			(close-1 'lrnEndAt 'lrnBehindMoreStep '((2 x . l) 2 x . m) refl 'Lid))
		(theorem F lrnPlainNilStep ((y i set)) #"mz = mz /\ y = lm_nil -> lrn_plainEdge i y" step)
		(theorem F pub lrn_plainNil () #"lrn_plain lm_nil" `(ax_mp mEqId ,(close-0 'lrnPlainAt 'lrnPlainNilStep '(0 . 0))))
		(theorem F lrnPlainMoreStep ((c l u z y i set))
			#"((((lrn_letterly c /\ u = l) /\ z = l) /\ y = lm_pair (lp_nat c) l) /\ u es. i) /\ z es. i -> lrn_plainEdge i y" step)
		(theorem F pub lrn_plainMore ((c l set)) #"lrn_letterly c /\ lrn_plain l -> lrn_plain (lm_pair (lp_nat c) l)"
			(close-1 'lrnPlainAt 'lrnPlainMoreStep '(2 (8 . c) . l) 'anl 'anr))

		# -- And back
		(theorem F lrnBehindOut ((h l m set)) #"pr l m e. sxuOf (lrn_endRule h) -> lrn_behind h l m" 'sxuOfAt)
		(theorem F lrnPlainOut ((l set)) #"l e. sxuOf lrn_plainRule -> lrn_plain l" 'sxuOfAt)
		(theorem F lrnBehindC ((H L M K N class)) #"L = K /\ M = N -> (lrn_behind H L M <-> lrn_behind H K N)" (proof (by congr)))
		(theorem F lrnPlainC ((L K class)) #"L = K -> (lrn_plain L <-> lrn_plain K)" (proof (by congr)))
		(define back '(:steps (by decide lrn_behind lrn_plain lrn_letterly (through lrnBehindOut lrnPlainOut) (same lrnBehindC lrnPlainC lrnLetterlyC))))
		(define behind-hyp #"(A. u (u es. i -> u ec. sxuOf (lrn_endRule h)) /\ lrn_endEdge h i z) /\ z = ")
		(def F local lrnBehindTo ((H C D L M class) (dummy k set)) wff #"E. k (L = lm_pair C k /\ lrn_behind H k (lm_pair D M))")
		(define (inverted step) `(!! sxuInv z i u lrnEndMono (Lsyl (!! ,step u) (anim1 (anim2 (bi1i lrnEndAt))))))
		(theorem F lrnBehindNilStep ((h l i z set) (bound u set)) (str behind-hyp "pr l lm_nil -> ~ l = l") back)
		(theorem F lrnBehindNil ((h l set)) #"lrn_behind h l lm_nil -> ~ l = l" (inverted 'lrnBehindNilStep))
		(define back '(:steps (by decide lrn_behind (through lrnBehindOut lrnBehindNil) (same lrnBehindC))))
		(theorem F lrnBehindOneStep ((h c l i z set) (bound u set)) (str behind-hyp "pr l (lm_pair c lm_nil) -> l = lm_nil") back)
		(theorem F lrnBehindTwoStep ((h c d l m i z set) (bound u set)) (str behind-hyp "pr l (lm_pair c (lm_pair d m)) -> lrnBehindTo h c d l m") back)
		(theorem F pub lrn_behindOne ((h c l set)) #"lrn_behind h l (lm_pair c lm_nil) -> l = lm_nil" (inverted 'lrnBehindOneStep))
		(theorem F lrnBehindTwoOf ((h c d l m set)) #"lrn_behind h l (lm_pair c (lm_pair d m)) -> lrnBehindTo h c d l m" (inverted 'lrnBehindTwoStep))
		(theorem F pub lrn_behindTwo ((bound k set) (h c d l m set))
			#"lrn_behind h l (lm_pair c (lm_pair d m)) -> E. k (l = lm_pair c k /\ lrn_behind h k (lm_pair d m))" 'lrnBehindTwoOf)
		(theorem F lrnPlainOfStep ((c l i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf lrn_plainRule) /\ lrn_plainEdge i z) /\ z = lm_pair (lp_nat c) l -> lrn_letterly c /\ lrn_plain l"
			'(:steps (by decide lrn_plain lrn_letterly (through lrnPlainOut) (same lrnPlainC lrnLetterlyC))))
		(theorem F pub lrn_plainOf ((c l set)) #"lrn_plain (lm_pair (lp_nat c) l) -> lrn_letterly c /\ lrn_plain l"
			'(!! sxuInv z i u lrnPlainMono (Lsyl (!! lrnPlainOfStep u) (anim1 (anim2 (bi1i lrnPlainAt))))))
))
