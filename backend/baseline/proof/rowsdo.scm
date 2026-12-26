# What the rows of the bodies and of the start tell, in the form that the whole program takes
(define-library (backend baseline proof rowsdo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp push letters) is-nat value digits)
		(backend object proof tac)
		(prefix (only (backend baseline proof programmed) F) backend/baseline/proof/programmed:)
		(prefix (only (backend baseline proof hosted) F) backend/baseline/proof/hosted:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rowsdo"))
		(import-unit F backend/baseline/proof/programmed:F)
		(import-unit F backend/baseline/proof/hosted:F)
		(define str string-append)

		(define (body-in s) (str "E. j ((lz_allAny " s #" u2 /\ lz_runs U I T P (lz_sim U P Y C L) Y C L u2 " s #" K j) /\ skv_is P Q (pr lz_types3 (yb_let u4 (yo_toAny u1) j)))"))
		(define (rest-in s) (str "E. f E. j ((lz_allAny " s #" V /\ lz_runs U I T P (lz_sim U P Y C L) Y C L V " s #" K f) /\ (lz_loads V f u1 j /\ skv_is P Q (pr lz_types3 j)))"))
		(define (start-in k)
			(str "E. j ((skv_is P lz_runtimeBlocks (pr lz_wordType (lz_makeRt N " k #")) /\ skv_is P " k #" (pr lz_rtTypes (lz_openRt j))) /\ "
				"(lz_entersWell I T P (lz_sim U P Y C L) U Y C L E B -> blz_fillsIf I T P (lz_sim U P Y C L) U Y C L N j B))"))
		(theorem F blz_bodyInI ((U I T P Y C L K Q class) (bound s j set)) (str "E. s " (body-in "s") " -> blz_bodyIn U I T P Y C L K Q") 'Lid)
		(theorem F blz_restInI ((U I T P Y C L V K Q class) (bound s f j set)) (str "E. s " (rest-in "s") " -> blz_restIn U I T P Y C L V K Q") 'Lid)
		(theorem F blz_startInI ((U I T P Y C L N E B class) (bound k j set)) (str "E. k " (start-in "k") " -> blz_startIn U I T P Y C L N E B") 'Lid)
		(theorem F blz_bodyInC ((U I T P Y C L K Q S D class) (bound j set)) (str "S = D -> (" (body-in "S") " <-> " (body-in "D") ")") (proof (by congr)))
		(theorem F blz_restInC ((U I T P Y C L V K Q S D class) (bound f j set)) (str "S = D -> (" (rest-in "S") " <-> " (rest-in "D") ")") (proof (by congr)))
		(theorem F blz_startInC ((U I T P Y C L N E B K D class) (bound j set)) (str "K = D -> (" (start-in "K") " <-> " (start-in "D") ")") (proof (by congr)))
		(theorem F blz_anyC ((S N M class)) "N = M -> (lz_allAny S N <-> lz_allAny S M)" (proof (by congr)))
		(theorem F blz_types2 () (str "lz_allAny (yod_ty (s_lz_anys " (digits 2) ")) u2")
			`(ax_mp (ax_mp (ax_mp ,(is-nat 2) lz_anysAll) anl) (ax_mp (ax_mp ,(value 2) blz_anyC) bi1)))
		(theorem F blz_typesS ((N class)) "sx_isNat N -> lz_allAny (yod_ty (s_lz_anys (nat_inc N))) (ms (natv N))"
			'(mpbid (Lsyl blz_anyC sxa_incV) (Lsyl anl (Lsyl lz_anysAll nat_incTy))))
		(theorem F pub blz_bodyInOf ((U I T Y C L Qn K P class)) "P e. blz_bodyRuns U I T Y C L Qn K -> blz_bodyIn U I T P Y C L K (natv Qn)"
			(named `(Lsyl (!! blz_bodyInI s j) (Lsyl (!! skqWith s (!! blz_bodyInC j)) (iand (La1i sxd_trSet)
				(Lsyl (!! eximi j (iand (iand (La1i blz_types2) anr) anl)) (!! blz_bodyRunsOut j)))))))
		(theorem F pub blz_restInOf ((U I T Y C L Qn Cn K P class)) #"sx_isNat Cn /\ P e. blz_restRuns U I T Y C L Qn Cn K -> blz_restIn U I T P Y C L (ms (natv Cn)) K (natv Qn)"
			(named `(Lsyl (!! blz_restInI s f j) (Lsyl (!! skqWith s (!! blz_restInC f j)) (iand (La1i sxd_trSet)
				(Lmpd (Lsyl (!! blz_restRunsOut f j) anr) (!! eximd f (!! eximd j (exp (iand (iand (Lsyl blz_typesS (Lsyl anl anl)) ,(snd 'anr)) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anl 'anl))))))))))))
		(theorem F pub blz_startInOf ((U I T Y C L Ef B Qn Vn Mn P class))
			#"natv Qn = lz_runtimeBlocks /\ P e. blz_programRuns U I T Y C L Ef B Qn Vn Mn -> blz_startIn U I T P Y C L (natv Vn) Ef B"
			(named `(Lsyl (!! blz_startInI k j) (Lsyl (!! skqWith k (!! blz_startInC j)) (iand (La1i sxd_natvSet)
				(Lmpd (Lsyl (!! blz_programRunsOut j m) anr) (!! eximd j (exp (iand
					(iand (Lmpd ,(pth 'anr 'anl 'anl) (Lsyl skv_isEq (iand (iand ,same ,(pth 'anl 'anl)) ,same))) ,(pth 'anr 'anl 'anr)) ,(snd 'anr))))))))))
	))
