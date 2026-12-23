# The decoder of source programs of dec.mm0, with the proof terms of backend/object/proof/dectac.scm
(define-library (frontend sx source dec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof dectac)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (frontend sx text export source) F) frontend/sx/text/export/source:)
		(prefix (only (frontend sx source machine) F) frontend/sx/source/machine:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/dec"))
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F frontend/sx/text/export/source:F)
		(import-unit F frontend/sx/source/machine:F)

		# the machine's syntax is `pr TAG (pr .. ..)`: congruence and sethood of a node with tag K, from those of its parts
		(define (num k) (if (= k 0) 'pZeroNat (list (if (even? k) 'gd0 'gd1) (num (quotient k 2)))))
		(define (tuple f ps) (if (null? (cdr ps)) (car ps) `(sylc ,f ,(car ps) ,(tuple f (cdr ps)))))
		(define (cong . ps) (tuple 'xPairEq (cons refl ps)))
		(define (setn k) `(La1i (ax_mp ,(num k) ws_natSet)))
		(define (tset k . ps) (tuple 'sxd_prSet (cons (setn k) ps)))
		(define (sets l) (foldr (λ (s d) (if d `(sylc sxd_ifSet ,s ,d) s)) #f l))
		(define (ifqs h l) (if (null? (cdr l)) (car l) (ifq (hq h) (car l) (ifqs h (cdr l)))))
		(define n '(La1i sxd_natvSet))
		(define (nq p) `(Lsyl natvEq ,p))
		(define (nv j) (nq (sxd-arg j refl)))
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(define fq '(Lsyl ws_fstEq anr))
		(define sq '(Lsyl ws_sndEq anr))
		(define (setsOf ps) (map (λ (p) `(Lsyl sx_indSet ,p)) ps))

		# -- SPat
		(def F srd_patR1v ((Y class)) class #"ws_if (sx_head Y = sym_pCon) (sx_arg2 Y) (ws_if (sx_head Y = sym_pArg) (sx_arg1 Y) sx_Nil)")
		(def F srd_patR2v ((Y class)) class #"ws_if (sx_head Y = sym_pArg) (sx_arg2 Y) sx_Nil")
		(def F srd_patCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_pAny) sxm_pAny (ws_if (sx_head Y = sym_pVar) (sxm_pVar (natv (sx_arg1 Y))) (ws_if (sx_head Y = sym_pCon) (sxm_pCon (natv (sx_arg1 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_pNil) sxm_pNil (sxm_pArg (ws_fst D) (ws_snd D)))))")
		(def F srd_patR1 ((dummy y set)) class #"sxb_fn y (srd_patR1v y)")
		(def F srd_patR2 ((dummy y set)) class #"sxb_fn y (srd_patR2v y)")
		(def F srd_patC ((dummy y d set)) class #"sxb_fn2 y d (srd_patCv y d)")
		(def F srd_pat ((X class)) class #"sxb_tr srd_patR1 srd_patR2 srd_patC sym_Nil mz X")
		(theorem F srd_patR1vEq ((X Y class)) #"X = Y -> srd_patR1v X = srd_patR1v Y" (ifqs 'Lid (list (aq 2 'Lid) (aq 1 'Lid) refl)))
		(theorem F srd_patR2vEq ((X Y class)) #"X = Y -> srd_patR2v X = srd_patR2v Y" (ifqs 'Lid (list (aq 2 'Lid) refl)))
		(theorem F srd_patCvEq ((X Y D E class)) #"X = Y -> D = E -> srd_patCv X D = srd_patCv Y E"
			(let ((a (nq (aq 1 'anl)))) `(exp ,(ifqs 'anl (list refl (cong a) (cong a fq) refl (cong fq sq))))))
		(theorem F srd_patR1At ((X class)) #"ws_isSet X -> ws_isSet (srd_patR1v X) -> sxb_ap srd_patR1 X = srd_patR1v X"
			(with-dummies (y) '(sxb_apFn srd_patR1vEq)))
		(theorem F srd_patR2At ((X class)) #"ws_isSet X -> ws_isSet (srd_patR2v X) -> sxb_ap srd_patR2 X = srd_patR2v X"
			(with-dummies (y) '(sxb_apFn srd_patR2vEq)))
		(theorem F srd_patCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (srd_patCv X D) -> sxb_ap srd_patC (ws_pr X D) = srd_patCv X D"
			(with-dummies (y d) '(sxb_apFn2 srd_patCvEq)))
		(theorem F srd_patCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (srd_patCv Y D)"
			`(exp ,(sets (list (tset 0 (setn 0)) (tset 1 n) (tset 2 n 'anl) (tset 3 (setn 0)) (tset 4 'anl 'anr)))))
		(theorem F srd_patCs ((y b c set)) #"ws_isSet (sxb_ap srd_patC (ws_pr y (ws_pr b c)))" (tree-cs 'srd_patCvSet 'srd_patCAt))
		(theorem F srd_patS ((i y b c set)) #"iterEdge i y sxr_SPat -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap srd_patC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i srd_patCs)))
		(define pat-cases
			'((() () pAny nil nil)
				(() () pNil nil nil)
				((a) (k) pVar nil nil)
				((a b) (k m) pCon (2 . 1) nil)
				((a b) (m m) pArg (1 . 0) (2 . 1))))
		(theorem F srd_patAt ((i y set) (bound a b set))
			#"iterEdge i y sxr_SPat <-> y = sx_pAny \/ y = sx_pNil \/ E. a (sx_isNat a /\ y = sx_pVar a) \/ E. a E. b (sx_isNat a /\ (b es. i /\ y = sx_pCon a b)) \/ E. a E. b (a es. i /\ (b es. i /\ y = sx_pArg a b))"
			(tree-at pat-cases))
		(define pat-g
			`((cases . ,pat-cases) (vars a b) (at . srd_patAt) (at1 . srd_patR1At) (at2 . srd_patR2At) (r1 (pCon . 2) (pArg . 1)) (r2 (pArg . 2))
				(t1 . srd_patT1) (t2 . srd_patT2) (s . srd_patS) (nil . srd_patZ) (step . srd_patStep) (cat . srd_patCAt) (cvset . srd_patCvSet)
				(heads pAny pVar pCon pNil)))
		(theorem F srd_patT1 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_SPat -> ~ sx_head y = sym_Nil -> sxb_ap srd_patR1 y e. i \/ (ws_isSet (sxb_ap srd_patR1 y) /\ sx_head (sxb_ap srd_patR1 y) = sym_Nil)"
			(tree-hT pat-g 1))
		(theorem F srd_patT2 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_SPat -> ~ sx_head y = sym_Nil -> sxb_ap srd_patR2 y e. i \/ (ws_isSet (sxb_ap srd_patR2 y) /\ sx_head (sxb_ap srd_patR2 y) = sym_Nil)"
			(tree-hT pat-g 2))
		(theorem F srd_patZ () #"srd_pat sx_Nil = mz" '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_Nil_set sxb_trZ))))
		(theorem F srd_patStep ((X class))
			#"sx_ind sxr_SPat X -> ~ sx_head X = sym_Nil -> srd_pat X = sxb_ap srd_patC (ws_pr X (ws_pr (srd_pat (sxb_ap srd_patR1 X)) (srd_pat (sxb_ap srd_patR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl pat-g)))
		(theorem F pub srd_patSet ((X class)) #"ws_isSet (srd_pat X)" 'sxd_trSet)
		(define (const g K ty set) `(ax_mp tru ,(tree-eq g K `(La1i ,ty) `(La1i ,set) 'nil 'nil refl)))
		(theorem F pub srd_patAny () #"srd_pat sx_pAny = sxm_pAny" (const pat-g 'pAny 'sx_isSPat_pAny 'sx_pAny_set))
		(theorem F pub srd_patVar ((X class)) #"sx_isNat X -> srd_pat (sx_pVar X) = sxm_pVar (natv X)"
			(tree-eq pat-g 'pVar 'sx_isSPat_pVar '(Lsyl sx_pVar_set sx_indSet) 'nil 'nil (cong (nv 1))))
		(theorem F pub srd_patCon ((T Q class)) #"sx_isNat T -> sx_isSPat Q -> srd_pat (sx_pCon T Q) = sxm_pCon (natv T) (srd_pat Q)"
			`(exp ,(tree-eq pat-g 'pCon '(sylc sx_isSPat_pCon anl anr) `(sylc sx_pCon_set ,@(setsOf '(anl anr))) '(2 . anr) 'nil (cong (nv 1) f1))))
		(theorem F pub srd_patNil () #"srd_pat sx_pNil = sxm_pNil" (const pat-g 'pNil 'sx_isSPat_pNil 'sx_pNil_set))
		(theorem F pub srd_patArg ((Q R class)) #"sx_isSPat Q -> sx_isSPat R -> srd_pat (sx_pArg Q R) = sxm_pArg (srd_pat Q) (srd_pat R)"
			`(exp ,(tree-eq pat-g 'pArg '(sylc sx_isSPat_pArg anl anr) `(sylc sx_pArg_set ,@(setsOf '(anl anr))) '(1 . anl) '(2 . anr) (cong f1 s1))))

		# -- SRow
		(def F srd_row ((X class)) class #"pr (srd_pat (sx_arg1 X)) (natv (sx_arg2 X))")
		(def F srd_rowE ((dummy x set)) class #"sxb_fn x (srd_row x)")
		(def F srd_rows ((X class)) class #"sxb_lst sym_Nil srd_rowE sxd_consK mz X")
		(theorem F pub srd_rowEq ((X Y class)) #"X = Y -> srd_row X = srd_row Y" `(sylc xPairEq (Lsyl sxb_trEq ,(aq 1 'Lid)) ,(nq (aq 2 'Lid))))
		(theorem F pub srd_rowSet ((X class)) #"ws_isSet (srd_row X)" '(ax_mp sxd_natvSet (ax_mp srd_patSet sxd_prSet)))
		(theorem F pub srd_rowRow ((Q J class)) #"srd_row (sx_row Q J) = pr (srd_pat Q) (natv J)"
			`(ax_mp tru (sylc xPairEq (Lsyl sxb_trEq ,(sxd-arg 1 refl)) ,(nv 2))))
		(theorem F srd_rowEAt ((X class)) #"ws_isSet X -> sxb_ap srd_rowE X = srd_row X"
			(with-dummies (x) '(sylc (sxb_apFn srd_rowEq) Lid (La1i srd_rowSet))))
		(theorem F srd_rowEs ((bound a set)) #"ws_isSet (sxb_ap srd_rowE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom srd_rowEAt) (La1i srd_rowSet))))
		(theorem F pub srd_rowsSet ((X class)) #"ws_isSet (srd_rows X)" 'sxd_spSet)
		(theorem F pub srd_rowsNil () #"srd_rows sx_Nil = mz" '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub srd_rowsCons ((H L class)) #"sx_isSRow H -> sx_isList sxt_SRow L -> srd_rows (sx_Cons H L) = sxd_cons (srd_row H) (srd_rows L)"
			(lst-cons 'srd_rowEAt '(La1i srd_rowSet) 'srd_rowEs '(Lsyl sx_isSRow_el anl)))

		# -- SExp
		(def F srd_expR1v ((Y class)) class
			#"ws_if (sx_head Y = sym_eLet) (sx_arg2 Y) (ws_if (sx_head Y = sym_eCon) (sx_arg2 Y) (ws_if (sx_head Y = sym_eCall) (sx_arg2 Y) (ws_if (sx_head Y = sym_eMatch) (sx_arg1 Y) (ws_if (sx_head Y = sym_eArg) (sx_arg1 Y) sx_Nil))))")
		(def F srd_expR2v ((Y class)) class
			#"ws_if (sx_head Y = sym_eLet) (sx_arg3 Y) (ws_if (sx_head Y = sym_eMatch) (sx_arg3 Y) (ws_if (sx_head Y = sym_eArg) (sx_arg2 Y) sx_Nil))")
		(def F srd_expCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_eVar) (sxm_var (natv (sx_arg1 Y))) (ws_if (sx_head Y = sym_eLet) (sxm_let (natv (sx_arg1 Y)) (ws_fst D) (ws_snd D)) (ws_if (sx_head Y = sym_eCon) (sxm_con (natv (sx_arg1 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_eCall) (sxm_call (natv (sx_arg1 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_eMatch) (sxm_match (ws_fst D) (srd_rows (sx_arg2 Y)) (ws_snd D)) (ws_if (sx_head Y = sym_eNil) sxm_nil (sxm_arg (ws_fst D) (ws_snd D)))))))")
		(def F srd_expR1 ((dummy y set)) class #"sxb_fn y (srd_expR1v y)")
		(def F srd_expR2 ((dummy y set)) class #"sxb_fn y (srd_expR2v y)")
		(def F srd_expC ((dummy y d set)) class #"sxb_fn2 y d (srd_expCv y d)")
		(def F srd_exp ((X class)) class #"sxb_tr srd_expR1 srd_expR2 srd_expC sym_Nil mz X")
		(theorem F srd_expR1vEq ((X Y class)) #"X = Y -> srd_expR1v X = srd_expR1v Y"
			(ifqs 'Lid (list (aq 2 'Lid) (aq 2 'Lid) (aq 2 'Lid) (aq 1 'Lid) (aq 1 'Lid) refl)))
		(theorem F srd_expR2vEq ((X Y class)) #"X = Y -> srd_expR2v X = srd_expR2v Y" (ifqs 'Lid (list (aq 3 'Lid) (aq 3 'Lid) (aq 2 'Lid) refl)))
		(theorem F srd_expCvEq ((X Y D E class)) #"X = Y -> D = E -> srd_expCv X D = srd_expCv Y E"
			(let ((a (nq (aq 1 'anl))))
				`(exp ,(ifqs 'anl (list (cong a) (cong a fq sq) (cong a fq) (cong a fq) (cong fq `(Lsyl sxb_spEq ,(aq 2 'anl)) sq) refl (cong fq sq))))))
		(theorem F srd_expR1At ((X class)) #"ws_isSet X -> ws_isSet (srd_expR1v X) -> sxb_ap srd_expR1 X = srd_expR1v X"
			(with-dummies (y) '(sxb_apFn srd_expR1vEq)))
		(theorem F srd_expR2At ((X class)) #"ws_isSet X -> ws_isSet (srd_expR2v X) -> sxb_ap srd_expR2 X = srd_expR2v X"
			(with-dummies (y) '(sxb_apFn srd_expR2vEq)))
		(theorem F srd_expCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (srd_expCv X D) -> sxb_ap srd_expC (ws_pr X D) = srd_expCv X D"
			(with-dummies (y d) '(sxb_apFn2 srd_expCvEq)))
		(theorem F srd_expCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (srd_expCv Y D)"
			`(exp ,(sets (list (tset 0 n) (tset 1 n 'anl 'anr) (tset 2 n 'anl) (tset 3 n 'anl) (tset 4 'anl '(La1i srd_rowsSet) 'anr)
				(tset 5 (setn 0)) (tset 6 'anl 'anr)))))
		(theorem F srd_expCs ((y b c set)) #"ws_isSet (sxb_ap srd_expC (ws_pr y (ws_pr b c)))" (tree-cs 'srd_expCvSet 'srd_expCAt))
		(theorem F srd_expS ((i y b c set)) #"iterEdge i y sxr_SExp -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap srd_expC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i srd_expCs)))
		(define exp-cases
			'((() () eNil nil nil)
				((a) (k) eVar nil nil)
				((a b c) (k m m) eLet (2 . 1) (3 . 2))
				((a b) (k m) eCon (2 . 1) nil)
				((a b) (k m) eCall (2 . 1) nil)
				((a b c) (m k m) eMatch (1 . 0) (3 . 2))
				((a b) (m m) eArg (1 . 0) (2 . 1))))
		(theorem F srd_expAt ((i y set) (bound a b c set))
			#"iterEdge i y sxr_SExp <-> y = sx_eNil \/ E. a (sx_isNat a /\ y = sx_eVar a) \/ E. a E. b E. c (sx_isNat a /\ (b es. i /\ (c es. i /\ y = sx_eLet a b c))) \/ E. a E. b (sx_isNat a /\ (b es. i /\ y = sx_eCon a b)) \/ E. a E. b (sx_isNat a /\ (b es. i /\ y = sx_eCall a b)) \/ E. a E. b E. c (a es. i /\ (sx_isList sxt_SRow b /\ (c es. i /\ y = sx_eMatch a b c))) \/ E. a E. b (a es. i /\ (b es. i /\ y = sx_eArg a b))"
			(tree-at exp-cases))
		(define exp-g
			`((cases . ,exp-cases) (vars a b c) (at . srd_expAt) (at1 . srd_expR1At) (at2 . srd_expR2At)
				(r1 (eLet . 2) (eCon . 2) (eCall . 2) (eMatch . 1) (eArg . 1)) (r2 (eLet . 3) (eMatch . 3) (eArg . 2))
				(t1 . srd_expT1) (t2 . srd_expT2) (s . srd_expS) (nil . srd_expZ) (step . srd_expStep) (cat . srd_expCAt) (cvset . srd_expCvSet)
				(heads eVar eLet eCon eCall eMatch eNil)))
		(theorem F srd_expT1 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_SExp -> ~ sx_head y = sym_Nil -> sxb_ap srd_expR1 y e. i \/ (ws_isSet (sxb_ap srd_expR1 y) /\ sx_head (sxb_ap srd_expR1 y) = sym_Nil)"
			(tree-hT exp-g 1))
		(theorem F srd_expT2 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_SExp -> ~ sx_head y = sym_Nil -> sxb_ap srd_expR2 y e. i \/ (ws_isSet (sxb_ap srd_expR2 y) /\ sx_head (sxb_ap srd_expR2 y) = sym_Nil)"
			(tree-hT exp-g 2))
		(theorem F srd_expZ () #"srd_exp sx_Nil = mz" '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_Nil_set sxb_trZ))))
		(theorem F srd_expStep ((X class))
			#"sx_ind sxr_SExp X -> ~ sx_head X = sym_Nil -> srd_exp X = sxb_ap srd_expC (ws_pr X (ws_pr (srd_exp (sxb_ap srd_expR1 X)) (srd_exp (sxb_ap srd_expR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl exp-g)))
		(theorem F pub srd_expSet ((X class)) #"ws_isSet (srd_exp X)" 'sxd_trSet)
		(theorem F pub srd_expVar ((X class)) #"sx_isNat X -> srd_exp (sx_eVar X) = sxm_var (natv X)"
			(tree-eq exp-g 'eVar 'sx_isSExp_eVar '(Lsyl sx_eVar_set sx_indSet) 'nil 'nil (cong (nv 1))))
		(theorem F pub srd_expLet ((X A B class))
			#"sx_isNat X -> sx_isSExp A -> sx_isSExp B -> srd_exp (sx_eLet X A B) = sxm_let (natv X) (srd_exp A) (srd_exp B)"
			`(exp @ exp ,(tree-eq exp-g 'eLet '(sxn_syl3 sx_isSExp_eLet anll anlr anr) `(sxn_syl3 sx_eLet_set ,@(setsOf '(anll anlr anr)))
				'(2 . anlr) '(3 . anr) (cong (nv 1) f1 s1))))
		(theorem F pub srd_expCon ((T A class)) #"sx_isNat T -> sx_isSExp A -> srd_exp (sx_eCon T A) = sxm_con (natv T) (srd_exp A)"
			`(exp ,(tree-eq exp-g 'eCon '(sylc sx_isSExp_eCon anl anr) `(sylc sx_eCon_set ,@(setsOf '(anl anr))) '(2 . anr) 'nil (cong (nv 1) f1))))
		(theorem F pub srd_expCall ((N A class)) #"sx_isNat N -> sx_isSExp A -> srd_exp (sx_eCall N A) = sxm_call (natv N) (srd_exp A)"
			`(exp ,(tree-eq exp-g 'eCall '(sylc sx_isSExp_eCall anl anr) `(sylc sx_eCall_set ,@(setsOf '(anl anr))) '(2 . anr) 'nil (cong (nv 1) f1))))
		(theorem F pub srd_expMatch ((A R B class))
			#"sx_isSExp A -> sx_isList sxt_SRow R -> sx_isSExp B -> srd_exp (sx_eMatch A R B) = sxm_match (srd_exp A) (srd_rows R) (srd_exp B)"
			`(exp @ exp ,(tree-eq exp-g 'eMatch '(sxn_syl3 sx_isSExp_eMatch anll anlr anr) `(sxn_syl3 sx_eMatch_set ,@(setsOf '(anll anlr anr)))
				'(1 . anll) '(3 . anr) (cong f1 `(Lsyl sxb_spEq ,(sxd-arg 2 refl)) s1))))
		(theorem F pub srd_expNil () #"srd_exp sx_eNil = sxm_nil" (const exp-g 'eNil 'sx_isSExp_eNil 'sx_eNil_set))
		(theorem F pub srd_expArg ((A B class)) #"sx_isSExp A -> sx_isSExp B -> srd_exp (sx_eArg A B) = sxm_arg (srd_exp A) (srd_exp B)"
			`(exp ,(tree-eq exp-g 'eArg '(sylc sx_isSExp_eArg anl anr) `(sylc sx_eArg_set ,@(setsOf '(anl anr))) '(1 . anl) '(2 . anr) (cong f1 s1))))

		# -- SFun
		(def F srd_fun ((X class)) class #"pr (srd_pat (sx_arg1 X)) (srd_exp (sx_arg2 X))")
		(def F srd_funE ((dummy x set)) class #"sxb_fn x (srd_fun x)")
		(def F srd_prog ((X class)) class #"sxb_lst sym_Nil srd_funE sxd_consK mz X")
		(theorem F pub srd_funEq ((X Y class)) #"X = Y -> srd_fun X = srd_fun Y"
			`(sylc xPairEq (Lsyl sxb_trEq ,(aq 1 'Lid)) (Lsyl sxb_trEq ,(aq 2 'Lid))))
		(theorem F pub srd_funSet ((X class)) #"ws_isSet (srd_fun X)" '(ax_mp srd_expSet (ax_mp srd_patSet sxd_prSet)))
		(theorem F pub srd_funFun ((Q A class)) #"srd_fun (sx_fun Q A) = pr (srd_pat Q) (srd_exp A)"
			`(ax_mp tru (sylc xPairEq (Lsyl sxb_trEq ,(sxd-arg 1 refl)) (Lsyl sxb_trEq ,(sxd-arg 2 refl)))))
		(theorem F srd_funEAt ((X class)) #"ws_isSet X -> sxb_ap srd_funE X = srd_fun X"
			(with-dummies (x) '(sylc (sxb_apFn srd_funEq) Lid (La1i srd_funSet))))
		(theorem F srd_funEs ((bound a set)) #"ws_isSet (sxb_ap srd_funE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom srd_funEAt) (La1i srd_funSet))))
		(theorem F pub srd_progSet ((X class)) #"ws_isSet (srd_prog X)" 'sxd_spSet)
		(theorem F pub srd_progNil () #"srd_prog sx_Nil = mz" '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub srd_progCons ((H L class)) #"sx_isSFun H -> sx_isList sxt_SFun L -> srd_prog (sx_Cons H L) = sxd_cons (srd_fun H) (srd_prog L)"
			(lst-cons 'srd_funEAt '(La1i srd_funSet) 'srd_funEs '(Lsyl sx_isSFun_el anl)))))
