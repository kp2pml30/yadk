# The nodes of parameters are names: a list of nodes doesn't say so of the one behind the dot
(define-library (frontend lisp reader proof onlynames)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (backend baseline proof links) F) backend/baseline/proof/links:)
		(prefix (only (frontend lisp reader proof trails) F) frontend/lisp/reader/proof/trails:)
		(prefix (only (frontend lisp reader proof stays) F) frontend/lisp/reader/proof/stays:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/onlynames"))
		(import-unit F backend/baseline/proof/links:F)
		(import-unit F frontend/lisp/reader/proof/trails:F)
		(import-unit F frontend/lisp/reader/proof/stays:F)
		(define str string-append)

		(def F lrl_nameAt ((M B E T Y A class)) wff #"(Y = lrn_at B A /\ (pNat A /\ ~ paLT E (lrn_at B (ms A)))) /\ (lrn_slot M B A mz mz /\ lrn_slot M B A u2 T)")
		(def F lrl_nameStep ((M B E class) (t y set) (dummy a set)) wff "E. a lrl_nameAt M B E t y a")
		(def F lrl_namesRule ((M B E class) (dummy t y set)) class "relationClass t y (lrl_nameStep M B E t y)")
		(def F lrl_onlyNames ((M B E P class)) wff "lrl_trail mz (lrl_namesRule M B E) P")
		(def F lrl_takesAt ((M B E P A O class)) wff
			#"(P = lrn_at B A /\ (pNat A /\ ~ paLT E (lrn_at B (ms A)))) /\ (lrn_slot M B A mz mz \/ (lrn_slot M B A u1 O /\ lrl_onlyNames M B E O))")
		(def F lrl_takesNode ((M B E P class) (dummy a o set)) wff "E. a E. o lrl_takesAt M B E P a o")

		# -- The steps
		(theorem F lrlNameAtC ((M B E T Y A C class)) "A = C -> (lrl_nameAt M B E T Y A <-> lrl_nameAt M B E T Y C)" (proof (by congr)))
		(theorem F lrlNameStepC ((M B E class) (t y s x set)) #"t = s /\ y = x -> (lrl_nameStep M B E t y <-> lrl_nameStep M B E s x)" (proof (by congr)))
		(theorem F lrlNamesRuleAt ((M B E class) (t y set)) "iterEdge t y (lrl_namesRule M B E) <-> lrl_nameStep M B E t y"
			'(!! relationAt t1 y1 (exp (Lsyl lrlNameStepC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))))
		(theorem F pub lrl_onlyNone ((M B E class)) "T. -> lrl_onlyNames M B E mz" `(lrl_trailNone ,(num-set 0)))
		(theorem F lrlNameStepIn ((M B E class) (r p a set)) "lrl_nameAt M B E r p a -> lrl_nameStep M B E r p" '(!! xPut a1 xSetS (mpbird (Lsyl lrlNameAtC anr) anl)))
		(theorem F pub lrl_onlyMore ((M B E class) (p a r set)) #"lrl_nameAt M B E r p a /\ lrl_onlyNames M B E r -> lrl_onlyNames M B E p"
			'(Lsyl lrl_trailMore (iand anr (Lsyl (bi2i lrlNamesRuleAt) (Lsyl lrlNameStepIn anl)))))
		(theorem F pub lrl_onlyBack ((M B E class) (p set) (bound r set)) #"lrl_onlyNames M B E p -> p = mz \/ E. r (lrl_onlyNames M B E r /\ lrl_nameStep M B E r p)"
			'(Lmpd (!! lrl_trailBack r) (orimd idd (La1i (!! eximi r (anim2 (bi1i lrlNamesRuleAt)))))))

		# -- A word of a node stays where only octets apart from the nodes change
		(define stay #"((pNat B /\ pNat E) /\ (blm_same S M N /\ blm_far S (blm_span B E)))")
		(define within #"((pNat I /\ ~ paLT E (lrn_at B (ms I))) /\ (pNat J /\ paLT J u4))")
		(define word "(pAdd (lrn_at B I) (pMul u8 J))")
		(theorem F lrlWordStart ((B I J class)) (str #"(pNat B /\ pNat I) /\ pNat J -> ~ paLT " word " B") (proof (by lia)))
		(theorem F lrlWordBelow ((B I J E class))
			(str #"(((pNat B /\ pNat I) /\ (pNat J /\ paLT J u4)) /\ pNat E) /\ ~ paLT E (lrn_at B (ms I)) -> ~ paLT E (pAdd " word " u8)") (proof (by lia :cert ((0 8) (1 1)))))
		(theorem F lrlWordNat ((B I J class)) (str #"(pNat B /\ pNat I) /\ pNat J -> pNat " word)
			`(sylc pAddNat (sylc pAddNat ,(fst 'anl) (sylc pMulNat (La1i ,(nat 32)) ,(snd 'anl))) (sylc pMulNat (La1i ,(nat 8)) anr)))
		(theorem F pub lrl_wordStays ((S M N B E I J V class) (hV "xSet V")) (str "(" stay #" /\ " within #") /\ lrn_slot M B I J V -> lrn_slot N B I J V")
			(let* ((st (down 'anl)) (nb (fst (fst st))) (ne (snd (fst st))) (w (snd 'anl)) (ni (fst (fst w))) (nj (fst (snd w))) (word `(Lsyl lrlWordNat (iand (iand ,nb ,ni) ,nj))))
				`(Lmpd anr (Lsyl (blm_sameLoad blm_addSet hV) (iand ,(fst (snd st)) (iand ,word (Lsyl blm_farClear (iand ,(snd (snd st)) (iand ,word
					(Lsyl blm_underEnds (iand (iand (iand ,word (sylc pAddNat ,word (La1i ,(nat 8)))) (iand ,nb ,ne))
						(iand (Lsyl lrlWordStart (iand (iand ,nb ,ni) ,nj)) (Lsyl lrlWordBelow (iand (iand (iand (iand ,nb ,ni) ,(snd w)) ,ne) ,(snd (fst w))))))))))))))))
		(define (kept-as set j stays place slot) `(Lsyl (lrl_wordStays ,set) (iand (iand ,stays (iand ,place (La1i (iani ,(nat j) ,(lt j 4))))) ,slot)))
		(define (kept j stays place slot) (kept-as 'xSetS j stays place slot))
		(define (zero stays place slot) (kept-as (num-set 0) 0 stays place slot))
		(theorem F lrlNameStays ((S M N B E class) (t y a set)) (str stay #" /\ lrl_nameAt M B E t y a -> lrl_nameAt N B E t y a")
			(let ((place (snd (fst 'anr))))
				`(iand ,(fst 'anr) (iand ,(zero 'anl place (fst (snd 'anr))) ,(kept 2 'anl place (snd (snd 'anr)))))))
		(theorem F lrlNameStepStays ((S M N B E class) (t y set)) (str stay #" /\ lrl_nameStep M B E t y -> lrl_nameStep N B E t y") '(imp (!! eximd a1 (exp lrlNameStays))))
		(theorem F lrl_onlyKept ((S M N B E class) (p set)) (str stay #" /\ lrl_onlyNames M B E p -> lrl_onlyNames N B E p")
			'(!! lrl_trailKept t2 x2 (Lsyl (bi2i lrlNamesRuleAt) (Lsyl lrlNameStepStays (iand anl (Lsyl (bi1i lrlNamesRuleAt) (Lsyl anr anr)))))))
		(theorem F lrlTakesStays ((S M N B E class) (p a o set)) (str stay #" /\ lrl_takesAt M B E p a o -> lrl_takesAt N B E p a o")
			(let ((place (down (snd (fst 'anr)))) (stays (down 'anl)))
				`(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (orimd
					(exp ,(zero stays place 'anr))
					(exp (iand ,(kept 1 stays place (fst 'anr)) (Lsyl lrl_onlyKept (iand ,stays ,(snd 'anr))))))))))
		(theorem F pub lrl_takesKept ((S M N B E class) (p set)) (str stay #" /\ lrl_takesNode M B E p -> lrl_takesNode N B E p")
			'(imp (!! eximd a1 (!! eximd o1 (exp lrlTakesStays)))))
))
