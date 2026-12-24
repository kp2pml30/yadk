# From a text to a program of the dialect: the reader, the induction and the simulation together
(define-library (frontend lisp push correct)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push opens) mp*)
		(prefix (only (frontend lisp push reads) F) frontend/lisp/push/reads:)
		(prefix (only (frontend lisp push codes) F) frontend/lisp/push/codes:)
		(prefix (only (frontend lisp push export text) F) frontend/lisp/push/export/text:)
		(prefix (only (frontend lisp push simulates) F) frontend/lisp/push/simulates:)
		(prefix (only (frontend lisp source one-program) F) frontend/lisp/source/one-program:)
		(prefix (only (backend amd64-bootstrap proof sx oct) F) backend/amd64-bootstrap/proof/sx/oct:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/correct"))
		(import-unit F frontend/lisp/push/reads:F)
		(import-unit F frontend/lisp/push/codes:F)
		(import-unit F frontend/lisp/push/export/text:F)
		(import-unit F frontend/lisp/push/simulates:F)
		(import-unit F frontend/lisp/source/one-program:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/oct:F)

		# -- The forms
		(define means #"refines (ll_traces lp_table lp_operations (lpd_prog Q)) (lm_limited lp_table lp_operations p)")
		(def F local lphMeans ((D Q class) (dummy p set)) wff (str #"E. p (lt_forms (lpd_datum D) p /\ " means ")"))
		(theorem F lphMeansBack ((D Q class) (bound p set)) (str #"E. p (lt_forms (lpd_datum D) p /\ " means ") -> lphMeans D Q") 'Lid)
		(theorem F lphMeansOf ((D Q class)) #"sx_isLDatum D /\ lps_push D = sx_Some Q -> lphMeans D Q"
			(open '(imp (!! lpc_program e1))
				(list '(e1) `(Lsyl (!! lphMeansBack e1) ,(ex '(e1) `(iand ,(fst 'anr) (Lsyl lpg_refines ,(snd 'anr))))))))
		(theorem F lphTyped ((D Q class)) #"sx_isLDatum D /\ lps_push D = sx_Some Q -> sx_isList sxt_LBlock Q"
			(let ((types (snd (fst 'lcnCode))))
				`(mpbird (Lsyl sx_indCong ,(snd 'lcnCode))
					,(mp* 'sx_isList_Cons `(Lsyl sx_isLBlock_el ,(mp* 'sx_isLBlock_lbBody (list 'La1i (sxb-isnat 0)) (fst types))) (snd types)))))
		(theorem F pub lph_push ((D Q class) (bound p set))
			(str #"sx_isLDatum D -> lps_push D = sx_Some Q -> sx_isList sxt_LBlock Q /\ E. p (lt_forms (lpd_datum D) p /\ " means ")")
			'(exp (iand lphTyped lphMeansOf)))

		# -- The text
		(theorem F lphSplit ((I Q class))
			#"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> lps_read I = sx_Some (sx_arg1 (lps_read I)) /\ lps_push (sx_arg1 (lps_read I)) = sx_Some Q"
			(cases* '(La1i em)
				`(iand
					,(fst `(Lsyl lpvSome (iand ,(mp* 'lps_readTy (fst '(Lsyl abs_octSeq (Lsyl anl anl)))) anr)))
					,(tr (sym '(Lsyl ws_ifT anr)) (snd 'anl)))
				`(sylc absurd (La1i ,(sx-sym-ne 'None 'Some))
					,(tr (sym '(La1i sx_headNode)) (tr `(Lsyl sx_headEq ,(tr (sym '(Lsyl ws_ifF anr)) (snd 'anl))) '(La1i sx_headNode))))))
		(def F local lphOne ((I Q P class)) wff #"lm_text (sxd_bytes I) P /\ refines (ll_traces lp_table lp_operations (lpd_prog Q)) (lm_limited lp_table lp_operations P)")
		(def F local lphSome ((I Q class) (dummy p set)) wff #"E. p lphOne I Q p")
		(theorem F lphSomeBack ((I Q class) (bound p set)) #"E. p lphOne I Q p -> lphSome I Q" 'Lid)
		(theorem F lphMeansOut ((D Q class) (bound p set)) (str #"lphMeans D Q -> E. p (lt_forms (lpd_datum D) p /\ " means ")") 'Lid)
		(theorem F lphReadsC ((B D E class)) #"D = E -> (lr_reads B D <-> lr_reads B E)" (proof (by congr)))
		(theorem F lphFormsC ((P D E class)) #"D = E -> (lt_forms D P <-> lt_forms E P)" (proof (by congr)))
		(theorem F lphDatum ((B D class) (e set) (bound d set) (hd #"xSet D")) #"lr_reads B D /\ lt_forms D e -> lm_text B e"
			`(!! opsUse d (La1i hd) (Lsyl (!! iex d) (iand (mpbird (Lsyl lphReadsC anr) ,(fst 'anl)) (mpbird (Lsyl lphFormsC anr) ,(snd 'anl))))))
		(theorem F lphText ((I Q class)) #"sx_isList abs_byte I /\ lps_text I = sx_Some Q -> lphSome I Q"
			(let ((read `(Lmpd ,(fst 'lphSplit) (Lmpd anl (La1i lph_read)))))
				(open `(Lsyl (!! lphMeansOut e1) (Lsyl lphMeansOf (iand ,(fst read) ,(snd 'lphSplit))))
					(list '(e1)
						`(Lsyl (!! lphSomeBack e1)
							,(ex '(e1) `(iand (Lsyl (!! lphDatum d1 sxd_trSet) (iand ,(down (snd read)) ,(fst 'anr))) ,(snd 'anr))))))))
		(theorem F pub lph_correct ((I Q class) (bound p set))
			(str #"sx_isList abs_byte I -> lps_text I = sx_Some Q -> E. p (lm_text (sxd_bytes I) p /\ " means ")") '(exp lphText))

		# -- The same with the histories of the text
		(def F lm_textTraces ((Q A B class) (dummy h p set)) class #"{h | E. p (lm_text B p /\ h ec. lm_limited Q A p)}")
		(def F local lphHasOne ((B class) (h set) (P class)) wff #"lm_text B P /\ h ec. lm_limited lp_table lp_operations P")
		(def F local lphHas ((B class) (h set) (dummy p set)) wff #"E. p lphHasOne B h p")
		(theorem F lphHasByC ((B class) (h j set) (bound p set)) #"h = j -> (lphHas B h <-> lphHas B j)"
			'(!! exeqd p (aneqd (La1i biid) (Lsyl xClel (bi1i mSetEq)))))
		(theorem F lphHasC ((B class) (h j set)) #"h = j -> (lphHas B h <-> lphHas B j)" '(!! lphHasByC p1))
		(theorem F lphHasAt ((B class) (h set)) #"h ec. lm_textTraces lp_table lp_operations B <-> lphHas B h"
			(with-dummies (p1) '(ax_mp mEqId (!! indBeta t1 lphHasC))))
		(theorem F lphHasIn ((B class) (h set) (bound p set)) #"lphHasOne B h p -> lphHas B h" '(!! iex p))
		(theorem F lphOnceC ((h p q set)) #"q = p -> (h ec. lm_limited lp_table lp_operations q <-> h ec. lm_limited lp_table lp_operations p)" (proof (by congr)))
		# the text has no other program than p
		(theorem F lphSame ((B class) (h p set)) #"lm_text B p /\ h ec. lm_textTraces lp_table lp_operations B -> h ec. lm_limited lp_table lp_operations p"
			(open '(Lsyl (bi1i lphHasAt) anr)
				(list '(q1) `(mpbid (Lsyl lphOnceC (Lsyl lm_textOnce (iand ,(fst 'anr) ,(fst 'anl)))) ,(snd 'anr)))))
		(theorem F lphRefinesOf ((I Q class) (bound p set)) #"lphOne I Q p -> refines (ll_traces lp_table lp_operations (lpd_prog Q)) (lm_textTraces lp_table lp_operations (sxd_bytes I))"
			`(iand
				(exp (!! opsUse h1 (La1i ,(tset 0))
					(Lmpd
						(sylc xElL anr (Lsyl sx_elOf (Lsyl lphSame (iand ,(fst '(Lsyl anl anl)) (Lsyl sx_elAt (sylc xElL ,(sym 'anr) ,(snd 'anl)))))))
						(Lsyl refines_start ,(snd '(Lsyl anl anl))))))
				(!! iald h2 (exp (Lsyl (bi2i lphHasAt) (Lsyl (!! lphHasIn p) (iand ,(fst 'anl) (Lmpd anr (Lsyl refines_at ,(snd 'anl))))))))))
		(theorem F pub lph_refines ((I Q class))
			#"sx_isList abs_byte I -> lps_text I = sx_Some Q -> refines (ll_traces lp_table lp_operations (lpd_prog Q)) (lm_textTraces lp_table lp_operations (sxd_bytes I))"
			`(exp ,(open 'lphText (list '(p1) '(Lsyl (!! lphRefinesOf p1) anr)))))))
