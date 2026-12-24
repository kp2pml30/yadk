# The induction over the codes of the pushing
(define-library (frontend lisp push codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend lisp push opens) mp*)
		(prefix (only (frontend lisp push picks) F) frontend/lisp/push/picks:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/codes"))
		(import-unit F frontend/lisp/push/picks:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))

		# `lpc_good` from the 4 modes, each with its code behind the scope and the numbers
		(define (modes expr rest forms group)
			`(!! iald s1 (!! iald g1 (!! iald k1 (!! iald f1 (!! iald n1 (!! iald t1 (!! iald b1 (exp
				(iand (iand (exp ,expr) (!! iald l1 (exp ,rest))) (iand (exp ,forms) (!! iald h1 (exp ,group)))))))))))))
		(theorem F lcnPair ((A R class)) #"lcmFit A /\ lcmFit R -> lpc_good (sx_ldPair A R)"
			(let ((turn `(iand (iand anl ,(fst 'anr)) ,(snd 'anr))))
				(modes 'lcmExpr `(Lsyl lcmRest ,turn) 'lcmForms `(Lsyl lcmGroup ,turn))))
		(theorem F lcnRestC ((L D E S G K F N T B class)) #"D = E -> (lpc_rest L D S G K F N T B <-> lpc_rest L E S G K F N T B)" (proof (by congr)))
		(theorem F lcnAtom ((D class)) #"sx_isLDatum D /\ ~ sx_head D = sym_ldPair -> lpc_good D"
			(let* ((known '(Lsyl anl anl)) (at '(Lsyl anr anl)) (typed `(iand (iand ,(fst known) ,(fst at)) ,(snd at)))
					(as-nil (λ (congr eq code p)
						`(mpbird (Lsyl ,congr ,eq) ,(p `(mpbid (Lsyl lcmTypedC ,eq) ,typed) `(mpbid (Lsyl lcmCodeC ,eq) ,code)))))
					(atom `(iand ,typed ,(snd known))))
				(modes
					`(Lsyl lpaAtom (iand ,typed (iand ,(snd known) anr)))
					(as-nil 'lcnRestC `(Lsyl lcaEndRest (iand ,(fst 'anr) (iand ,atom ,(snd 'anr)))) (snd 'anr)
						(λ (typed code) `(Lsyl lcvRestEnd (iand (iand ,typed ,(fst 'anr)) ,code))))
					(as-nil 'lcmFormsC `(Lsyl lcaEndForms (iand ,atom anr)) 'anr (λ (typed code) `(Lsyl lceForms (iand ,typed ,code))))
					(let ((eq `(Lsyl lcaEndGroup (iand ,atom ,(snd 'anr)))))
						(as-nil 'lcmGroupC eq (snd 'anr)
							(λ (typed code) `(Lsyl lcuGroupEnd (iand (iand ,typed (mpbid (Lsyl lcmFirstsC ,eq) ,(fst 'anr))) ,code))))))))
		(theorem F lcnWhole ((D class)) #"sx_isLDatum D -> lczAll D"
			(let* ((in (λ (set p) `(sylc (!! sx_abI u v lczAllC) (La1i ,set) ,p)))
					(no-pair (λ (name) `(Lsyl inot (exp (sylc absurd (La1i ,(sx-sym-ne name 'ldPair)) ,(tr (sym '(La1i sx_headNode)) 'anr))))))
					(atom (λ (name set typed)
						(in set `(Lsyl (lczAtom ,set) (iand (Lsyl lcnAtom (iand ,typed ,(no-pair name))) ,(no-pair name))))))
					(flat (λ (name) `(ax_mp tru ,(atom name (cat "sx_" name "_set") `(La1i ,(cat "sx_isLDatum_" name))))))
					(leaf (λ (name) (atom name `(ax_mp ws_setSet ,(cat "sx_" name "_set")) (cat "sx_isLDatum_" name))))
					(part (λ (p) `(Lsyl (!! sx_abE u v lczAllC) (Lsyl sx_elOf ,p))))
					(a `(iand ,(downs 2 'anl) ,(part (downs 2 'anr)))) (b `(iand ,(down 'anr) ,(part 'anr))))
				`(Lsyl (!! sx_abE u v lczAllC)
					(!! sx_isLDatumInd a b
						,(flat 'ldNil) ,(flat 'ldTrue) ,(flat 'ldFalse) ,(leaf 'ldInt) ,(leaf 'ldNeg) ,(leaf 'ldSym) ,(leaf 'ldStr)
						(exp (exp (exp ,(in '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set))
							`(Lsyl (lczPair ws_setSet ws_setSet) (iand (Lsyl lcnPair (iand ,a ,b)) (iand ,(snd a) ,(snd b))))))))))))
		(theorem F pub lpc_codes ((D class)) #"sx_isLDatum D -> lpc_good D" '(Lsyl lczGood (iand sx_indSet lcnWhole)))
		(theorem F pub lpc_only ((M D S G K F N T B class))
			#"(sx_isLMode M /\ sx_isLDatum D) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N))) -> lps_code M D S G K F N = sx_lCode T B \/ lps_code M D S G K F N = sx_lLams T B -> lpg_only (lpd_prog B) /\ lpc_within (lpd_prog B) D N"
			'Lid)
		(theorem F pub lpc_program ((D Q class) (bound e set))
			#"sx_isLDatum D -> lps_push D = sx_Some Q -> E. e (lt_forms (lpd_datum D) e /\ lpg_program (lpd_prog Q) e)" 'Lid)))
