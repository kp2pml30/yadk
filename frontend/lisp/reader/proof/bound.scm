# A new scope that has bound nothing yet, and one whose names are all bound on the stack of scopes
(define-library (frontend lisp reader proof bound)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (frontend sx text terms) open)
		(prefix (only (frontend lisp reader proof undoes) F) frontend/lisp/reader/proof/undoes:)
		(prefix (only (frontend lisp reader proof called) F) frontend/lisp/reader/proof/called:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/bound"))
		(import-unit F frontend/lisp/reader/proof/undoes:F)
		(import-unit F frontend/lisp/reader/proof/called:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define fresh (str #"j = lrl_levels M (lrc_symbols A Q) Y /\ ((lrc_field M A blf_reader_undone U /\ ((pNat U /\ ~ paLT U (lrc_undones A Q)) /\ ~ paLT (lrc_todos A Q) U)) /\ "
			"lrl_scopeIs M A Q Y H E N mz) -> lrl_binding M A Q Y H U U j E N mz"))

		(theorem F lrlScopeNoneC ((M A Q Y H E N W V class)) "W = V -> (lrl_scopeIs M A Q Y H E N W <-> lrl_scopeIs M A Q Y H E N V)" (proof (by congr)))
		(theorem F lrlFreshNamesC ((M Y U L O E J K class)) (str "J = K -> (((J = L /\\ lrl_hidden M Y U O U J) /\\ lrl_after J O E mz) <-> ((K = L /\\ lrl_hidden M Y U O U K) /\\ lrl_after K O E mz))") (proof (by congr)))
		(theorem F lrlFreshScope((M A Q Y H U E N class) (j set) (hU "xSet U"))
			fresh
			(named `(iand ,(on 'anr 'anl) (iand
				(!! xPut j1 xSetS (mpbird (Lsyl lrlFreshNamesC anr) (iand (iand ,(on 'anl 'anl) (La1i (ax_mp (xSetP hU xSetS) lrl_hiddenNone))) (La1i lrlAfterNone))))
				(mpbid (Lsyl lrlScopeNoneC (La1i lraNoNames)) ,(on 'anr 'anr))))))
		(theorem F pub lrl_bindingNone ((M A Q Y H U E N class) (j set) (hU "xSet U"))
			fresh '(lrlFreshScope hU))

		(theorem F lrlScopesNamesC ((M Y A S I U J L E N Z class)) "J = L -> (lrl_scopes M Y A S I U J E N Z <-> lrl_scopes M Y A S I U L E N Z)" (proof (by congr)))
		(theorem F lrlNamesNowC ((J L E N Z class)) "J = L -> (lrl_names J E N Z <-> lrl_names L E N Z)" (proof (by congr)))
		(theorem F lrlUndonesSet ((A Q class)) "xSet (lrc_undones A Q)" (named 'blm_addSet))
		(theorem F pub lrl_boundScopes((X M m A Q Y H E N W class) (s i u j e n z v t r set))
			(str #"((blm_same X M m /\ blm_far X (blm_span (lrc_undones A Q) u)) /\ lrl_scopes M Y (lrc_undones A Q) s i u j e n z) /\ "
				#"(lrl_binding m A Q Y H u v j (ms e) N W /\ lrl_names (lrl_levels m (lrc_symbols A Q) Y) (ms e) t r) -> "
				"lrl_scopes m Y (lrc_undones A Q) (pr (lrl_todo (Tb1 u4) mz mz mz mz u mz) s) (pr (lra_leave n z) i) v (lrl_levels m (lrc_symbols A Q) Y) (ms e) t r")
			(named (open (on 'anr 'anl 'anr 'anl) (list '(k1)
				(let ((is (on 'anr 'anl 'anl)))
					`(mpbid (Lsyl lrlScopesNamesC ,is) (Lsyl lrlScopesLeave (iand
						(iand ,(on 'anr 'anl 'anr) (mpbird (Lsyl lrlNamesNowC ,is) ,(on 'anl 'anr 'anr)))
						(Lsyl (lrl_scopesKept lrlUndonesSet) ,(on 'anl 'anl))))))))))
		))
