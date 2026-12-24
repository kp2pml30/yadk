# Where the code of each block of the dialect begins, and that this is what the simulation asks
(define-library (frontend lisp lower proof entries)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof tables) F) frontend/lisp/lower/proof/tables:)
		(prefix (only (frontend lisp lower proof forms) F) frontend/lisp/lower/proof/forms:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/entries"))
		(import-unit F frontend/lisp/lower/proof/tables:F)
		(import-unit F frontend/lisp/lower/proof/forms:F)
		(define V 'xSetS)
		(define (set-of p) `(Lsyl sx_indSet ,p))

		(def F lz_hasRest ((W B T class) (dummy k set)) wff #"pNat B /\ E. k pr B (pr T k) e. W")
		(def F lz_blockCode ((W P M K class) (dummy n r b t set)) wff
			(flat #"E. n E. r E. b (((sx_isNat n /\ s_lz_place n P = sx_Some r) /\ (b = natv n /\ K = natv r)) /\
				(M = lz_ofBody b /\ lz_hasBody W b \/ E. t (M = lz_ofBlock b t /\ lz_hasRest W b t)))"))
		(def F lz_codeAt ((W P M K class)) wff
			(flat #"(M = lz_atEnd /\ K = lz_finishBlock \/ (M = lz_atRun /\ K = lz_runBlock \/ M = lz_atThen /\ K = lz_thenBlock)) \/
				lz_blockCode W P M K"))
		(def F lz_codes ((W P class) (dummy m k set)) class #"relationClass m k (lz_codeAt W P m k)")

		(theorem F lzcAtC ((W P A B C D class)) #"A = C /\ B = D -> (lz_codeAt W P A B <-> lz_codeAt W P C D)" (proof (by congr)))
		(theorem F lzcAt ((W P class) (m k set)) #"pr m k e. lz_codes W P <-> lz_codeAt W P m k"
			`(ax_mp (!! relationAt a b (exp (Lsyl lzcAtC (iand ,(eqs 'anl) ,(eqs 'anr))))) (ax_mp (ax_mp xEdge bicom) bitr)))
		(theorem F lzcPairC ((A B C D X class)) #"A = C /\ B = D -> (pr A B e. X <-> pr C D e. X)" (proof (by congr)))
		(theorem F lzcAtIn ((W P M K class) (hm #"xSet M") (hk #"xSet K")) #"pr M K e. lz_codes W P <-> lz_codeAt W P M K"
			`(ax_mp tru (!! opsUse m (La1i hm) (!! opsUse k (La1i hk)
				(bitrd (bicomd (Lsyl lzcPairC (iand ,(at 2 1) ,(at 2 2)))) (bitrd (La1i lzcAt) (Lsyl lzcAtC (iand ,(at 2 1) ,(at 2 2)))))))))

		# -- What an entry tells

		(theorem F lzcBodyC ((W A B class)) #"A = B -> (lz_hasBody W A <-> lz_hasBody W B)" (proof (by congr)))
		(theorem F lzcRestC ((W A B S T class)) #"A = B /\ S = T -> (lz_hasRest W A S <-> lz_hasRest W B T)" (proof (by congr)))
		(define row '(:steps (by decide lz_hasBody lz_hasRest sx_isNat s_lz_place natv (same lzcBodyC lzcRestC))))
		(theorem F lzcEndRow ((W P class) (q set)) #"lz_codeAt W P lz_atEnd q -> q = lz_finishBlock" row)
		(theorem F lzcRunRow ((W P class) (q set)) #"lz_codeAt W P lz_atRun q -> q = lz_runBlock" row)
		(theorem F lzcThenRow ((W P class) (q set)) #"lz_codeAt W P lz_atThen q -> q = lz_thenBlock" row)
		(theorem F lzcBodyRow ((W P class) (b q set)) #"lz_codeAt W P (lz_ofBody b) q -> lz_hasBody W b" row)
		(theorem F lzcRestRow ((W P class) (b t q set)) #"lz_codeAt W P (lz_ofBlock b t) q -> lz_hasRest W b t" row)
		(define (told row m) `(Lsyl ,row (Lsyl (bi1i (lzcAtIn ,(tset m) xSetS)) Lid)))
		# the entry M of the runtime is at K alone, IN is the place of this in the def
		(define (fixed row m k in)
			`(ibida (Lsyl ,(told row m) anr) (mpbird (Lsyl lzcPairC (iand ,refl anr)) (La1i (ax_mp ,in (bi2i (lzcAtIn ,(tset m) ,(tset k))))))))
		(define same 'mEqId)
		(define end-in `(ax_mp (ax_mp (iani ,same ,same) orl) orl))
		(define run-in `(ax_mp (ax_mp (ax_mp (iani ,same ,same) orl) orr) orl))
		(define then-in `(ax_mp (ax_mp (ax_mp (iani ,same ,same) orr) orr) orl))
		(theorem F pub lz_codesFixed ((W P class)) #"lz_codesOf (lz_codes W P)"
			`(!! ax_gen q (ax_mp tru (iand ,(fixed 'lzcEndRow '(1 . 0) 5 end-in)
				(iand ,(fixed 'lzcRunRow '(1 . 1) 31 run-in) ,(fixed 'lzcThenRow '(1 . 2) 35 then-in))))))
		(theorem F lzcEnteredOf ((C W class) (bound b t q k set))
			(flat #"A. b A. q (pr (lz_ofBody b) q e. C -> lz_hasBody W b) /\ A. b A. t A. q (pr (lz_ofBlock b t) q e. C -> lz_hasRest W b t) ->
				lz_entered C W") 'Lid)
		(theorem F pub lz_codesEntered ((W P class)) #"lz_entered (lz_codes W P) W"
			`(ax_mp (iani (!! ax_gen b (!! ax_gen q ,(told 'lzcBodyRow '(2 . b))))
				(!! ax_gen b (!! ax_gen t (!! ax_gen q ,(told 'lzcRestRow '(0 . (b . t))))))) (!! lzcEnteredOf b t q k1)))

		# -- The entry of a block of the program

		(def F local lzcIsRest ((W M B class) (dummy t set)) wff #"E. t (M = lz_ofBlock B t /\ lz_hasRest W B t)")
		(def F local lzcOf ((W M B class)) wff #"M = lz_ofBody B /\ lz_hasBody W B \/ lzcIsRest W M B")
		(theorem F lzcBlockI ((W P M K class) (bound n r b set))
			#"E. n E. r E. b (((sx_isNat n /\ s_lz_place n P = sx_Some r) /\ (b = natv n /\ K = natv r)) /\ lzcOf W M b) -> lz_blockCode W P M K" 'Lid)
		(theorem F lzcBlockC ((W P M N R K Z A B C class))
			#"(N = A /\ R = B) /\ K = C -> (((sx_isNat N /\ s_lz_place N P = sx_Some R) /\ (K = natv N /\ Z = natv R)) /\ lzcOf W M K <-> ((sx_isNat A /\ s_lz_place A P = sx_Some B) /\ (C = natv A /\ Z = natv B)) /\ lzcOf W M C)"
			(proof (by congr)))
		(theorem F lzcBlockIn ((W P M N R class) (bound n r b set))
			#"((sx_isNat N /\ sx_isNat R) /\ s_lz_place N P = sx_Some R) /\ lzcOf W M (natv N) -> lz_blockCode W P M (natv R)"
			(gets 0 `((n ,(set-of '(Lsyl anl (Lsyl anl anl)))) (r ,(set-of '(Lsyl anr (Lsyl anl anl)))) (b (La1i sxd_natvSet)))
				`(Lsyl (!! lzcBlockI n r b) ,(ex '(n r b) `(mpbird (Lsyl lzcBlockC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
					(iand (iand (iand ,(downs 3 '(Lsyl anl (Lsyl anl anl))) ,(downs 3 '(Lsyl anr anl))) (iand ,refl ,refl)) ,(downs 3 'anr)))))))
		(theorem F lzcEntry ((W P M N R class) (h #"xSet M")) #"((sx_isNat N /\ sx_isNat R) /\ s_lz_place N P = sx_Some R) /\ lzcOf W M (natv N) -> pr M (natv R) e. lz_codes W P"
			`(Lsyl (bi2i (lzcAtIn h sxd_natvSet)) (orrd (!! lzcBlockIn n r b))))
		(theorem F lzcBodyOf ((W B class)) #"lz_hasBody W B -> lzcOf W (lz_ofBody B) B" `(orld (iand ,refl Lid)))
		(theorem F pub lz_codesBody ((W P N R class))
			#"((sx_isNat N /\ sx_isNat R) /\ s_lz_place N P = sx_Some R) /\ lz_hasBody W (natv N) -> pr (lz_ofBody (natv N)) (natv R) e. lz_codes W P"
			`(Lsyl (lzcEntry (xSetP ,(tset 2) sxd_natvSet)) (iand anl (Lsyl lzcBodyOf anr))))
		(theorem F lzcRestAtC ((W B S T class)) #"S = T -> ((lz_ofBlock B T = lz_ofBlock B S /\ lz_hasRest W B S) <-> (lz_ofBlock B T = lz_ofBlock B T /\ lz_hasRest W B T))" (proof (by congr)))
		(theorem F lzcIsRestI ((W M B class) (bound t set)) #"E. t (M = lz_ofBlock B t /\ lz_hasRest W B t) -> lzcIsRest W M B" 'Lid)
		(theorem F lzcRestOf((W B T class) (bound t set)) #"xSet T /\ lz_hasRest W B T -> lzcOf W (lz_ofBlock B T) B"
			(gets 0 '((t anl)) `(orrd (Lsyl (!! lzcIsRestI t) ,(ex '(t) `(mpbird (Lsyl lzcRestAtC anr) (iand ,refl ,(down 'anr))))))))
		(theorem F lzcRestEntry ((W P N R class) (t set))
			#"((sx_isNat N /\ sx_isNat R) /\ s_lz_place N P = sx_Some R) /\ lz_hasRest W (natv N) t -> pr (lz_ofBlock (natv N) t) (natv R) e. lz_codes W P"
			`(Lsyl (lzcEntry (xSetP ,(tset 0) (xSetP sxd_natvSet xSetS))) (iand anl (Lsyl (!! lzcRestOf t1) (iand (La1i xSetS) anr)))))
		(theorem F lzcRestEntryC ((W P N R S T class) (G wff))
			#"S = T -> ((G /\ lz_hasRest W (natv N) S -> pr (lz_ofBlock (natv N) S) (natv R) e. lz_codes W P) <-> (G /\ lz_hasRest W (natv N) T -> pr (lz_ofBlock (natv N) T) (natv R) e. lz_codes W P))"
			(proof (by congr)))
		(theorem F pub lz_codesRest ((W P N R T class))
			#"((sx_isNat N /\ sx_isNat R) /\ s_lz_place N P = sx_Some R) /\ (xSet T /\ lz_hasRest W (natv N) T) -> pr (lz_ofBlock (natv N) T) (natv R) e. lz_codes W P"
			(gets 0 '((t (Lsyl anl anr))) `(Lmpd (iand ,(down 'anl) ,(down '(Lsyl anr anr))) (mpbid (Lsyl lzcRestEntryC anr) (La1i lzcRestEntry)))))
		(theorem F pub lz_linkedOf ((Q P class)) #"sx_isList sxt_LBlock Q -> lz_linked (lz_symbolsOf (lz_symbols Q)) (lz_codes (lpd_prog Q) P) (lz_constsOf (lz_consts Q))"
			'(iand (La1i (iani lz_codesFixed (ax_mp lz_codesEntered lz_enteredNumbered))) lz_tablesOf))
		))
