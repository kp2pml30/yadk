# How the values of the dialect lie in the store of a compiled program, and that a larger store has the same ones
(define-library (frontend lisp lower proof rep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (model yair object machine) F) model/yair/object/machine:)
		(prefix (only (frontend lisp dialect machine) F) frontend/lisp/dialect/machine:)
		(prefix (only (frontend sx baseline proof safe) F) frontend/sx/baseline/proof/safe:)
		(prefix (only (frontend lisp lower proof numerals) F) frontend/lisp/lower/proof/numerals:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/rep"))
		(import-unit F frontend/lisp/dialect/machine:F)
		(import-unit F model/yair/object/machine:F)
		(import-unit F frontend/sx/baseline/proof/safe:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F frontend/lisp/lower/proof/numerals:F)
		(define V 'xSetS)

		(def F lz_ofBody ((B class)) class #"pr u2 B")
		(def F lz_ofBlock ((B T class)) class #"pr mz (pr B T)")
		(def F lz_wants ((D class)) class #"yb_types (ll_resume D mz)")
		(def F lz_atEnd () class #"pr u1 mz")
		(def F lz_atRun () class #"pr u1 u1")
		(def F lz_atThen () class #"pr u1 u2")
		(def F lz_sig () class #"sxd_from1 (sxd_cons yo_any (sxd_cons yo_any (sxd_cons yo_any mz)))")
		(def F lz_code ((C B Z class) (dummy q set)) wff #"E. q (pr B q e. C /\ Z = yo_ofCode lz_sig q)")
		(def F lz_word ((H X W class) (dummy o r b s d set)) wff
			#"E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has H o yo_refKind r b s d) /\ mem_raw_loadRel d mz u8 W)")
		(def F lz_slot ((H X P Z class) (dummy o r b s d set)) wff
			#"E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has H o yo_refKind r b s d) /\ (paLT P r /\ pr P Z e. s))")
		(def F lz_octets ((H X S N class) (dummy o r b s d set)) wff
			#"E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has H o yo_refKind r b s d) /\ (bytes_seq S N /\ bytes_slice d u8 N = S))")
		(def F lz_small ((Y V W class) (dummy n m set)) wff
			(flat #"paLT W u80000000 /\ (
				(V = lm_nil /\ W = Tb1 u2 \/ (V = lm_false /\ W = Tb1 (Tb0 (Tb1 u1)) \/ V = lp_true /\ W = Tb1 (Tb0 (Tb1 u2)))) \/
				E. n (pNat n /\ (
					(V = lm_prim n /\ W = pAdd (pMul u8 n) (Tb1 u1) \/ E. m ((V = lp_sym m /\ pr m n e. Y) /\ W = pAdd (pMul u8 n) u1)) \/
					paLT n u20000000 /\ (V = lp_nat n /\ W = pMul u2 n \/ V = lp_neg n /\ pAdd W (pMul u2 (ms n)) = u80000000))))"))
		(def F lz_heap ((K N class)) class #"pAdd u80000000 (pAdd (pMul u10 N) K)")
		(def F lz_isPair () class #"lz_heap u1 mz")
		(def F lz_isClosure ((N class)) class #"lz_heap (Tb1 u1) N")
		(def F lz_ofCount ((Q W class) (dummy r n set)) wff
			#"E. r E. n ((Q = ll_count r n /\ (pNat n /\ (r = mz \/ r = u1))) /\ W = lz_isClosure (pAdd (pMul u2 n) r))")
		(def F lz_takes ((H X Q class) (dummy w set)) wff #"E. w (lz_word H X w /\ lz_ofCount Q w)")
		(def F lz_isBytes ((N class)) class #"lz_heap (Tb1 u2) N")
		(def F lz_isTyped () class #"lz_heap (Tb1 (Tb1 u1)) mz")
		(def F lz_isArgs ((N class)) class #"lz_heap (Tb1 u4) N")
		(def F lz_isGroup () class #"lz_heap (Tb1 (Tb1 u2)) mz")
		(def F lz_isCont () class #"lz_heap (Tb1 (Tb0 (Tb1 u1))) mz")
		(def F lz_hasOctets ((H X D class) (dummy o r b s set)) wff #"E. o E. r E. b E. s (X = yo_ofObj o /\ yo_has H o yo_refKind r b s D)")
		(def F lz_signs ((X N P class)) wff #"P = mz /\ X = lp_nat N \/ P = u1 /\ X = lp_neg N")
		(def F lz_isWide ((N P class)) class #"lz_heap (pAdd u2 (pMul u8 P)) N")
		(def F lz_wide ((H X V W class) (dummy n m b p d set)) wff
			(flat #"E. n E. m E. b E. p E. d (((lz_hasOctets H X d /\ mem_raw_loadRel d mz u8 W) /\ (lz_digits d n b /\ lz_signs V b p)) /\
				((paLT n u8000000 /\ W = lz_isWide n p) /\ (~ paLT b u20000000 /\ (n = ms m /\ ~ paLT b (lz_weight m)))))"))
		(def F lz_mValue ((X V class)) class #"pr mz (pr X V)")
		(def F lz_mEnv ((X G class)) class #"pr u1 (pr X G)")
		(def F lz_mCont ((X K class)) class #"pr u2 (pr X K)")
		(def F lz_mList ((X P A class)) class #"pr (Tb1 u1) (pr (pr X P) A)")
		(def F lz_mNames ((X P D class)) class #"pr u4 (pr (pr X P) D)")
		(def F lz_valueRow ((Y C H I T class) (dummy x v w z a c n b r g h set)) wff
			(flat #"E. x (
				E. v E. w (T = lz_mValue x v /\ (lz_word H x w /\ lz_small Y v w)) \/
				E. v E. w E. a E. c ((T = lz_mValue x (lm_pair v w) /\ lz_word H x lz_isPair) /\
					((lz_slot H x mz a /\ lz_mValue a v e. I) /\ (lz_slot H x u1 c /\ lz_mValue c w e. I))) \/
				E. v E. w E. a E. c ((T = lz_mValue x (lp_typed v w) /\ lz_word H x lz_isTyped) /\
					((lz_slot H x mz a /\ lz_mValue a v e. I) /\ (lz_slot H x u1 c /\ lz_mValue c w e. I))) \/
				E. v E. n (T = lz_mValue x (lp_bytes v) /\ ((paLT n u8000000 /\ lz_word H x (lz_isBytes n)) /\ lz_octets H x v n)) \/
				E. n E. b E. r E. g E. h E. z E. c ((T = lz_mValue x (lm_clo n b r g) /\ lz_takes H x n) /\
					((lz_slot H x mz c /\ lz_code C (lz_ofBody b) c) /\ (ll_within r g h /\ (lz_slot H x u1 z /\ lz_mEnv z h e. I)))) \/
				E. v E. w (T = lz_mValue x v /\ lz_wide H x v w))"))
		(def F lz_member ((C H X J N B class) (dummy z c set)) wff
			(flat #"E. z E. c ((lz_slot H X (ms J) z /\ lz_takes H z N) /\
				((lz_slot H z mz c /\ lz_code C (lz_ofBody B) c) /\ lz_slot H z u1 X))"))
		(def F lz_envRow ((C H I T class) (dummy x g z a n r j b set)) wff
			(flat #"E. x (T = lz_mEnv x lm_nil \/ E. g E. z (
				(lz_slot H x mz z /\ lz_mEnv z g e. I) /\ (
					E. a E. n ((T = lz_mEnv x (lm_pair (ll_args a) g) /\ lz_word H x (lz_isArgs n)) /\ (ll_drop a n lm_nil /\ lz_mList x u1 a e. I)) \/
					E. r ((T = lz_mEnv x (lm_pair (ll_group r) g) /\ lz_word H x lz_isGroup) /\
						A. j A. n A. b (pr j (pr n b) e. r -> lz_member C H x j n b)))))"))
		(def F lz_contRow ((C H I T class) (dummy x c q b d k z f u set)) wff
			(flat #"E. x E. c E. q (
				(lz_word H x lz_isCont /\ (lz_slot H x mz c /\ lz_code C q c)) /\ (
					(q = lz_atEnd /\ T = lz_mCont x mz) \/
					E. b E. d ((q = lz_ofBlock b (lz_wants d) /\ T = lz_mCont x (pr b d)) /\ lz_mNames x u1 d e. I) \/
					E. k E. z ((q = lz_atRun /\ T = lz_mCont x (pr lm_kRun k)) /\ (lz_slot H x u1 z /\ lz_mCont z k e. I)) \/
					E. f E. k E. u E. z ((q = lz_atThen /\ T = lz_mCont x (pr (lm_kThen f) k)) /\
						((lz_slot H x u1 u /\ lz_mValue u f e. I) /\ (lz_slot H x u2 z /\ lz_mCont z k e. I)))))"))
		(def F lz_partRow ((H I T class) (dummy x p v a z d w t q set)) wff
			(flat #"E. x E. p (
				T = lz_mList x p lm_nil \/
				E. v E. a E. z (T = lz_mList x p (lm_pair v a) /\ ((lz_slot H x p z /\ lz_mValue z v e. I) /\ lz_mList x (ms p) a e. I)) \/
				E. d (T = lz_mNames x p d /\ ~ E. q E. w (pr q w e. d /\ ~ paLT q p)) \/
				E. d E. v E. t E. z ((T = lz_mNames x p d /\ A. w (pr p w e. d <-> w = pr t v)) /\ ((lz_slot H x p z /\ lz_mNames x (ms p) d e. I) /\
					(t = ll_value /\ lz_mValue z v e. I \/ (t = ll_env /\ lz_mEnv z v e. I \/ t = ll_cont /\ lz_mCont z v e. I)))))"))
		(def F lz_repRule ((Y C H class) (dummy i y set)) class
			#"relationClass i y ((lz_valueRow Y C H i y \/ lz_envRow C H i y) \/ (lz_contRow C H i y \/ lz_partRow H i y))")
		(def F lz_rep ((Y C H X V class)) wff #"sx_ind (lz_repRule Y C H) (lz_mValue X V)")
		(def F lz_env ((Y C H X G class)) wff #"sx_ind (lz_repRule Y C H) (lz_mEnv X G)")
		(def F lz_cont ((Y C H X K class)) wff #"sx_ind (lz_repRule Y C H) (lz_mCont X K)")
		(def F lz_grows ((H I class) (dummy o v set)) wff #"A. o A. v (pr o v e. H -> pr o v e. I)")

		# -- A rule with more edges derives more

		(def F local lzSub ((R S class) (dummy p set)) wff #"A. p (p ec. R -> p ec. S)")
		(theorem F lzSubEdge ((R S class) (bound p set) (i y set)) #"lzSub R S -> iterEdge i y R -> iterEdge i y S"
			'(!! eximd p (anim2d (!! eal p))))
		(theorem F lzSubLc ((R S class) (c i set) (bound y set)) #"lzSub R S -> sx_lc S c i -> sx_lc R c i"
			'(exp (!! iald y (exp (exp (Lmpd (sylc (!! lzSubEdge p) (Lsyl anl (Lsyl anl anl)) anr) (Lmpd anlr (Lsyl (!! eal y) (Lsyl anr (Lsyl anl anl))))))))))
		(theorem F lzSubIn ((R S class) (c x set) (bound i set)) #"lzSub R S -> sx_in R c x -> sx_in S c x"
			'(anim2d (!! alimd i (exp (exp (Lmpd (sylc (!! lzSubLc y) (Lsyl anl anl) anr) anlr))))))
		(theorem F lzSubInd ((R S X class) (bound c x set)) #"lzSub R S -> sx_ind R X -> sx_ind S X"
			'(!! eximd c (!! eximd x (anim2d (!! lzSubIn i)))))

		# -- The rows, whose facts on the store are all of the 3 kinds here

		(theorem F lzHasKeep ((H I class) (bound o v set) (r b s d set))
			#"lz_grows H I -> yo_has H o yo_refKind r b s d -> yo_has I o yo_refKind r b s d"
			`(exp ,(wits `((v ,(pS (num 7) V V V V)))
				`(sylc xElL (Lsyl xEq2 anr) (Lmpd (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(at 2 1)) (Lsyl (!! eal v) (Lsyl (!! eal o) ,(up 2))))))))
		(define (E names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))
		(define (A p q) `(animd ,p ,q))
		(define (O p . more) (fold (λ (p q) `(orimd ,p ,q)) p more))
		(define I '(La1i Lid))
		(define has (E '(o r b s d) '(anim1d (anim2d (!! lzHasKeep o v)))))
		(theorem F lzWordKeep ((H I X W class)) #"lz_grows H I -> lz_word H X W -> lz_word I X W" has)
		(theorem F lzSlotKeep ((H I X P Z class)) #"lz_grows H I -> lz_slot H X P Z -> lz_slot I X P Z" has)
		(theorem F lzOctetsKeep ((H I X S N class)) #"lz_grows H I -> lz_octets H X S N -> lz_octets I X S N" has)
		(theorem F lzTakesKeep ((H I X Q class)) #"lz_grows H I -> lz_takes H X Q -> lz_takes I X Q" (E '(w) '(anim1d lzWordKeep)))
		(theorem F lzAllOctetsKeep ((H I X class) (d set)) #"lz_grows H I -> lz_hasOctets H X d -> lz_hasOctets I X d" (E '(o r b s) '(anim2d (!! lzHasKeep o v))))
		(theorem F lzWideKeep ((H I X V W class)) #"lz_grows H I -> lz_wide H X V W -> lz_wide I X V W" (E '(n m b p d) (A (A (A 'lzAllOctetsKeep I) I) I)))
		(define W 'lzWordKeep)
		(define Z 'lzSlotKeep)
		(define T 'lzTakesKeep)
		(theorem F lzMemberKeep ((C H I X J N B class)) #"lz_grows H I -> lz_member C H X J N B -> lz_member C I X J N B"
			(E '(z c) (A (A Z T) (A (A Z I) Z))))
		(define slot (A Z I))
		(define two-slots (E '(v w a c) (A (A I W) (A slot slot))))
		(theorem F lzValueKeep ((Y C H I class) (i y set)) #"lz_grows H I -> lz_valueRow Y C H i y -> lz_valueRow Y C I i y"
			(E '(x)
				(O (E '(v w) (A I (A W I))) two-slots two-slots (E '(v n) (A I (A (A I W) 'lzOctetsKeep)))
					(E '(n b r g h z c) (A (A I T) (A slot (A I slot)))) (E '(v w) (A I 'lzWideKeep)))))
		(theorem F lzEnvKeep ((C H I class) (i y set)) #"lz_grows H I -> lz_envRow C H i y -> lz_envRow C I i y"
			(E '(x)
				(O I
					(E '(g z)
						(A slot
							(O (E '(a n) (A (A I W) I))
								(E '(r) (A (A I W) '(!! alimd j (!! alimd n (!! alimd b (imim2d lzMemberKeep))))))))))))
		(theorem F lzContKeep ((C H I class) (i y set)) #"lz_grows H I -> lz_contRow C H i y -> lz_contRow C I i y"
			(E '(x c q)
				(A (A W slot)
					(O I (E '(b d) I) (E '(k z) (A I slot)) (E '(f k u z) (A I (A slot slot)))))))
		(theorem F lzPartKeep ((H I class) (i y set)) #"lz_grows H I -> lz_partRow H i y -> lz_partRow I i y"
			(E '(x p)
				(O I (E '(v a z) (A I (A slot I)))
					(E '(d) (A I '(con3d (La1i (!! eximi q (!! eximi w Lid))))))
					(E '(d v t z) (A (A I '(La1i (!! alimi w Lid))) (A slot I))))))
		(theorem F lzRuleKeep ((Y C H I class)) #"lz_grows H I -> lzSub (lz_repRule Y C H) (lz_repRule Y C I)"
			`(!! iald p (exp (Lsyl (bi2i relationBit) (Lmpd (Lsyl (bi1i relationBit) anr)
				(Lsyl ,(E '(i y) `(anim2d ,(O (O 'lzValueKeep 'lzEnvKeep) (O 'lzContKeep 'lzPartKeep)))) anl))))))

		(define keep '(Lsyl (!! lzSubInd c x) lzRuleKeep))
		(theorem F pub lz_repKeep ((Y C H I X V class)) #"lz_grows H I -> lz_rep Y C H X V -> lz_rep Y C I X V" keep)
		(theorem F pub lz_envKeep ((Y C H I X G class)) #"lz_grows H I -> lz_env Y C H X G -> lz_env Y C I X G" keep)
		(theorem F pub lz_contKeep ((Y C H I X K class)) #"lz_grows H I -> lz_cont Y C H X K -> lz_cont Y C I X K" keep)))
