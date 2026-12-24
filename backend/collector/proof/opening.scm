# How a `ref_new` begins: the body, what the ghost and the program ask for, and its names
(define-library (backend collector proof opening)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend object proof eval) equation)
		(only (backend collector proof kept) sym)
		(prefix (only (backend collector proof ghosts) F) backend/collector/proof/ghosts:)
		(prefix (only (backend collector proof jumps) F) backend/collector/proof/jumps:)
		(prefix (only (backend object proof newcode) F) backend/object/proof/newcode:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/opening"))
		(import-unit F backend/collector/proof/ghosts:F)
		(import-unit F backend/collector/proof/jumps:F)
		(import-unit F backend/object/proof/newcode:F)
		(define str string-append)
		(define tr 'sxd_trSet)
		(define from '(ax_mp sxd_spSet sxd_from1Set))
		(define args '(ax_mp (ax_mp sxd_spSet sxd_from1Set) sxd_from1Set))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define new "(sx_oNew r p l a c d)")
		(define news '(r p l a c d))

		# --The body
		(def F local cgop_makes ((K class) (dummy r b j x c d set)) wff "E. r E. b E. j E. x E. c E. d K = yo_new r b j x c d")
		(def F local cgop_isNew ((S class) (dummy r p l a c d set)) wff "E. r E. p E. l E. a E. c E. d S = sx_oNew r p l a c d")
		(def F local cgop_only ((S class)) wff "cgop_makes (yod_term S) -> cgop_isNew S")
		(define F (congr-lemmas F '((cgop_makes 1 #t) (cgop_isNew 1 #t) (cgop_only 1 #t))))
		(theorem F cgop_makesE ((K class) (bound r b j x c d set)) "cgop_makes K -> E. r E. b E. j E. x E. c E. d K = yo_new r b j x c d" 'Lid)
		(theorem F cgop_newE ((S class) (bound r p l a c d set)) (str "cgop_isNew S -> E. r E. p E. l E. a E. c E. d S = " new) 'Lid)
		(theorem F cgop_newOf ((S class) (bound r p l a c d set)) (str "E. r E. p E. l E. a E. c E. d S = " new " -> cgop_isNew S") 'Lid)
		(theorem F congr_sx_oNew ((A1 A2 A3 A4 A5 A6 B1 B2 B3 B4 B5 B6 class))
			#"A1 = B1 /\ (A2 = B2 /\ (A3 = B3 /\ (A4 = B4 /\ (A5 = B5 /\ A6 = B6)))) -> sx_oNew A1 A2 A3 A4 A5 A6 = sx_oNew B1 B2 B3 B4 B5 B6"
			(mps 'sx_oNew_eq 'anl (pth 'anr 'anl) (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr 'anl) (pth 'anr 'anr 'anr 'anr 'anl) (pth 'anr 'anr 'anr 'anr 'anr)))
		(theorem F cgop_newI ((r p l a c d set)) (str "cgop_isNew " new)
			(named `(ax_mp tru (Lsyl (!! cgop_newOf r1 p1 l1 a1 c1 d1)
				,(put-names '() (map (λ (n) (list n V)) '(r1 p1 l1 a1 c1 d1)) (λ (lf eq) (lf `(= (sx_oNew ,@news) (sx_oNew r1 p1 l1 a1 c1 d1)) same)))))))
		# a body of another tag
		(theorem F cgop_tagNe ((K N T class) (hN #"xSet N") (hT #"xSet T") (h #"~ N = Tb0 (Tb0 (Tb1 u1))")) "K = pr N T -> ~ cgop_makes K"
			(named `(mtd (La1i h) (exp (Lmpd (Lsyl (!! cgop_makesE r b j x c d) anr) ,(elim '(r b j x c d)
				(fst `(xInjD hN hT ,(num 12) ,(pS V V (pS V V) (pS V V)) (mEqTrd ,(sym 'anll) anr)))))))))
		(theorem F cgop_onlyAll ((S class) (bound a b c d e f u v set)) "sx_isOTerm S -> cgop_only S"
			(let* ((in '(!! sx_abI u v congr_cgop_only)) (set (λ (name n) (fold (λ (p _) `(ax_mp ws_setSet ,p)) name (iota 0 1 n))))
					(form (λ (name arity hyps p) (fold (λ (p _) `(exp ,p)) `(sylc ,in (La1i ,(set name arity)) ,p) (iota 1 1 hyps))))
					# EQ gives the tag N and the parts of the sets SETS
					(other (λ (n sets eq) `(exp (sylc absurd (Lsyl (cgop_tagNe ,(num n) ,sets ,(ne n 12)) (Lsyl ,eq anl)) anr))))
					(ps (λ (f . is) (apply mps (cons f is)))))
				`(Lsyl (!! sx_abE u v congr_cgop_only) (!! sx_isOTermInd a b c d e f
					,(form 'sx_oLet_set 3 4 (other 5 (pS nat 'yod_opSet tr) (ps 'yod_termLet '(Lsyl anl (Lsyl anl anl)) '(Lsyl anr (Lsyl anl anl)) '(Lsyl anr anl))))
					,(form 'sx_oDo_set 2 3 (other 6 (pS 'yod_opSet tr) (ps 'yod_termDo '(Lsyl anl anl) '(Lsyl anr anl))))
					,(form 'sx_oBranch_set 3 5 (other 7 (pS nat tr tr) (ps 'yod_termBranch (pth (up 4) 'Lid) (at 5 2) (at 5 4))))
					,(form 'sx_oJump_set 2 2 (other 8 (pS nat from) (ps 'yod_termJump 'anl 'anr)))
					,(form 'sx_oJumpInd_set 2 2 (other 9 (pS nat from) (ps 'yod_termJumpInd 'anl 'anr)))
					,(form 'sx_oExit_set 1 1 (other 4 (pS (num 3) nat) 'yod_termExit))
					,(form 'sx_oNew_set 6 6 '(La1i (La1i cgop_newI)))))))
		(theorem F cgop_onlyIs ((S class)) "sx_isOTerm S -> cgop_only S" (named '(!! cgop_onlyAll a b c d e f u v)))

		(theorem F cgop_stateInj ((h m g i n t k set) (K class) (hK "xSet K")) #"yo_state h m g k = yo_state i n t K -> (h = i /\ m = n) /\ (g = t /\ k = K)"
			(let* ((one `(xInjD ,V ,(pS V V V) ,V ,(pS V V 'hK) Lid)) (two `(xInjD ,V ,(pS V V) ,V ,(pS V 'hK) ,(snd one))) (three `(xInjD ,V ,V ,V hK ,(snd two))))
				`(iand (iand ,(fst one) ,(fst two)) (iand ,(fst three) ,(snd three)))))
		(theorem F cgop_makesOf ((h m g k set)) "cgf_makes (yo_state h m g k) -> cgop_makes k"
			(named `(!! eex h1 (!! eex m1 (!! eex g1 ,(foldr (λ (x p) `(!! eximi ,x ,p))
				(snd (snd `(cgop_stateInj ,(pS (num 12) V V (pS V V) (pS V V))))) '(r b j x c d)))))))
		(define opened #"((cgf_near A E h m t i n g /\ b = yo_state h m t (yod_term S)) /\ E. r E. p E. l E. a E. c E. d S = sx_oNew r p l a c d)")
		(theorem F cgop_openedAt ((A E S class) (b z i n g h1 m1 t1 k1 i1 n1 g1 set) (bound h m t r p l a c d set))
			(str #"((cgf_states A E b z /\ cgf_makes b) /\ (z = yo_state i n g (yod_term S) /\ sx_isOTerm S)) /\ (cgf_near A E h1 m1 t1 i1 n1 g1 /\ (b = yo_state h1 m1 t1 k1 /\ z = yo_state i1 n1 g1 k1)) -> E. h E. m E. t " opened)
			(let* ((same-z (mps `(cgop_stateInj ,tr) `(mEqTrd ,(sym (pth 'anr 'anr 'anr)) ,(pth 'anl 'anr 'anl)))) (k-is (pth same-z 'anr 'anr))
					(makes `(mpbid (Lsyl congr_cgop_makes ,k-is) (Lsyl cgop_makesOf (mpbid (Lsyl congr_cgf_makes ,(pth 'anr 'anr 'anl)) ,(pth 'anl 'anl 'anr))))))
				(put-names '() `((h ,V) (m ,V) (t ,V)) (λ (lf eq)
					`(iand
						,(lf '(and (cgf_near A E h m t i n g) (= b (yo_state h m t (yod_term S)))) `(iand
							(mpbid ,(congr 'congr_cgf_near same same same same same (pth same-z 'anl 'anl) (pth same-z 'anl 'anr) (pth same-z 'anr 'anl)) ,(fst 'anr))
							(mEqTrd ,(pth 'anr 'anr 'anl) ,(congr 'congr_yo_state same same same k-is))))
						(Lsyl (!! cgop_newE r p l a c d) (Lsyl (Lmpd ,makes (Lsyl cgop_onlyIs ,(pth 'anl 'anr 'anr))) ,(up 3))))))))
		(theorem F pub cgop_opened ((A E S class) (b z i n g set) (bound h m t r p l a c d set))
			(str #"(cgf_states A E b z /\ cgf_makes b) /\ (z = yo_state i n g (yod_term S) /\ sx_isOTerm S) -> E. h E. m E. t " opened)
			(named `(Lmpd (Lsyl (!! cgf_statesE h1 m1 t1 k1 i1 n1 g1) anll) (eord
				(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd ,(sym (pth 'anl 'anr 'anl)) (Lsyl anr anr))))
				,(elim '(h1 m1 t1 k1 i1 n1 g1) '(!! cgop_openedAt h m t r p l a c d))))))

		# --What is asked for
		(theorem F cgop_asksI ((P class) (g r b u a c d x y k l set) (bound o set))
			#"((yb_at g r (yb_bv u40) x /\ yb_at g b (yb_bv u40) y) /\ (pNat x /\ pNat y)) /\ (((yb_argsOk g a /\ ~ E. o pr u1 o e. a) /\ yo_enters P u (yo_newArgs g a mz) k) /\ (yb_argsOk g d /\ yo_enters P c (yb_args g d) l)) -> cgh_asks P g r b u a c d x y k l" 'Lid)
		(define both #"(cgh_asks P t r1 b1 l1 a1 c1 d1 x y k j /\ cgh_asks P g r1 b1 l1 a1 c1 d1 x y k j)")
		(define asked (str "E. x E. y E. k E. j " both))
		(define near #"(cgf_near A W h m t i n g /\ obl_fitsEnv g)")
		(theorem F cgop_askedOf ((A W P class) (h m t i n g r1 b1 l1 a1 c1 d1 x y k j set) (bound o set))
			(str near #" /\ ((yb_at t r1 (yb_bv u40) x /\ yb_at t b1 (yb_bv u40) y) /\ (((yb_argsOk t a1 /\ ~ E. o pr u1 o e. a1) /\ yo_enters P l1 (yo_newArgs t a1 mz) k) /\ (yb_argsOk t d1 /\ yo_enters P c1 (yb_args t d1) j))) -> " both)
			(let* ((env (pth 'anll 'anr 'anr 'anl)) (null (pS (num 2) (num 0))) (obj (pS (num 1) (num 0)))
					(word (λ (side) `(Lmpd ,(pth 'anr 'anl side) (Lsyl (cgf_envWord ,(num 64) ,V) ,env))))
					(is-nat (λ (side) (pth (mps `(obl_fitsAt ,V ,V) 'anlr (word side)) 'anr 'anl)))
					(ok (λ p `(mpbid (Lsyl cgf_argsOk ,env) ,(apply pth (cons 'anr p)))))
					(new-env `(Lsyl (cgf_envSet ,(pS null obj) ,(pS null obj)) (iand (Lsyl cgf_envArgs ,env)
						(sylc (cgf_valAs ,obj ,obj) ,same (Lsyl cgf_anyNull (Lsyl cgf_heapNames ,(pth 'anll 'anl 'anl)))))))
					(enters (λ (env . p) `(mpbid (Lsyl cgf_entersSame ,env) ,(apply pth (cons 'anr p)))))
					(nats `(iand ,(is-nat 'anl) ,(is-nat 'anr))))
				`(iand
					(Lsyl (!! cgop_asksI o) (iand (iand ,(fst 'anr) ,nats) ,(snd 'anr)))
					(Lsyl (!! cgop_asksI o) (iand (iand (iand ,(word 'anl) ,(word 'anr)) ,nats)
						(iand (iand (iand ,(ok 'anr 'anl 'anl 'anl) ,(pth 'anr 'anr 'anl 'anl 'anr)) ,(enters new-env 'anr 'anl 'anr))
							(iand ,(ok 'anr 'anr 'anl) ,(enters `(Lsyl cgf_envArgs ,env) 'anr 'anr 'anr))))))))
		(theorem F cgop_askedBy ((A W P class) (h m t i n g k0 r1 b1 l1 a1 c1 d1 w set) (bound x y k j o set))
			(str near #" /\ (k0 = yo_new r1 b1 l1 a1 c1 d1 /\ pr (yo_state h m t k0) w e. yo_step P) -> " asked)
			`(Lmpd ,(mps '(!! obl_srcNewStep x y k j o) 'anrl 'anrr) ,(foldr (λ (x p) `(!! eximd ,x ,p)) '(exp (Lsyl (!! cgop_askedOf o) (iand anll anr))) '(x y k j))))
		(theorem F pub cgop_asked ((A W P class) (h m t i n g r p l a c d w set) (bound r1 b1 l1 a1 c1 d1 x y k j set))
			(str near #" /\ (sx_isOTerm " new #" /\ pr (yo_state h m t (yod_term " new #")) w e. yo_step P) -> E. r1 E. b1 E. l1 E. a1 E. c1 E. d1 ((((r1 = natv r /\ b1 = natv p) /\ ((l1 = natv l /\ a1 = sxd_from1 (sxd_from1 (sxd_nats a))) /\ (c1 = natv c /\ d1 = sxd_from1 (sxd_nats d)))) /\ yod_term " new #" = yo_new r1 b1 l1 a1 c1 d1) /\ " asked ")")
			(let* ((ty (λ (i) (let ((p (foldr (λ (_ p) (snd p)) '(Lsyl obl_formNew anrl) (iota 0 1 i)))) (if (= i 5) p (fst p)))))
					(text `(Lsyl yod_termNew (iand (iand (iand ,(ty 0) ,(ty 1)) (iand ,(ty 2) ,(ty 3))) (iand ,(ty 4) ,(ty 5))))))
				(named (put-names '() `((r1 ,nat) (b1 ,nat) (l1 ,nat) (a1 ,args) (c1 ,nat) (d1 ,from)) (λ (lf eq)
					(let ((is (λ (x) (eq x #f))) (term `(mEqTrd (Lsyl ,text ,(up 6)) ,(eq #f '(yo_new r1 b1 l1 a1 c1 d1)))))
						`(iand
							(iand (iand (iand ,(is 'r1) ,(is 'b1)) (iand (iand ,(is 'l1) ,(is 'a1)) (iand ,(is 'c1) ,(is 'd1)))) ,term)
							(!! opsUse k0 (La1i ,(pS (num 12) V V (pS V V) (pS V V))) (Lsyl (!! cgop_askedBy x y k j o) (iand (Lsyl anl ,(up 7)) (iand anr
								(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same `(mEqTrd (Lsyl ,term anl) ,(sym 'anr)))) (Lsyl anrr ,(up 7))))))))))))))

		# --The names
		(define n-4080 "(Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(define n-4082 "(Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(define n-4084 "(Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(define n-4086 "(Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(def F cgop_user ((X class)) wff (str #"pNat X /\ paLT X " n-4080))
		(def F cgop_users ((A class) (dummy i x set)) wff #"A. i A. x (pr i x e. A -> cgop_user x)")
		(define F (congr-lemmas F '((cgop_user 1 #t) (cgop_users 1 #t))))
		(theorem F cgop_usersAt ((A class) (bound i x set)) #"cgop_users A -> pr i x e. A -> cgop_user x" '(Lsyl (!! eal x) (!! eal i)))
		(theorem F pub cgop_usersFrom ((A class)) "cgop_users A -> cgop_users (sxd_from1 A)"
			(named (all '(i x) `(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (sylc (!! cgop_usersAt j x) anll anrr))))))))
		(theorem F pub cgop_avoid ((A K class)) #"cgop_users A /\ ~ cgop_user K -> obl_avoid A K"
			(named (all '(i x) `(exp (mtd anlr (exp (mpbid (Lsyl congr_cgop_user anr) (sylc (!! cgop_usersAt i x) (Lsyl anl anll) anlr))))))))
		(theorem F cgop_over4 () (str "T. -> ~ paLT " n-4084 " " n-4080) (proof (by lia)))
		(theorem F cgop_over6 () (str "T. -> ~ paLT " n-4086 " " n-4080) (proof (by lia)))
		(theorem F cgop_own1 () (str "T. -> paLT u1 " n-4082) (proof (by lia)))
		(theorem F cgop_own2 () (str "T. -> paLT u2 " n-4082) (proof (by lia)))
		(theorem F cgop_up2 ((X class)) (str #"pNat X /\ paLT X " n-4080 " -> paLT (ms (ms X)) " n-4082) (proof (by lia :cert ((0 1)))))
		(theorem F cgop_no4084 () (str "~ cgop_user " n-4084) '(mt anr (ax_mp tru cgop_over4)))
		(theorem F cgop_no4086 () (str "~ cgop_user " n-4086) '(mt anr (ax_mp tru cgop_over6)))
		(theorem F pub cgop_avoids ((A class)) (str #"cgop_users A -> obl_avoid A " n-4084 #" /\ obl_avoid A " n-4086)
			'(iand (Lsyl cgop_avoid (iand Lid (La1i cgop_no4084))) (Lsyl cgop_avoid (iand Lid (La1i cgop_no4086)))))
		(theorem F pub cgop_lowered ((X class)) (str #"sx_isNat X /\ cgop_user (natv X) -> ~ natv (ol_x X) = mz /\ paLT (natv (ol_x X)) " n-4082)
			(let ((is '(Lsyl obl_xVal anl)))
				`(iand (mpbird (noteqd (Lsyl Teqeq1 ,is)) (La1i (obl_msNeC (obl_msSetC ,nat))))
					(mpbird ,(congr 'congr_paLT is same) (Lsyl cgop_up2 anr)))))
		(generate F (λ (env mutation) (list
			(equation env '(cgop_belowCons (X R) ((sx_isList (sxt_Nat) (sx_Cons X R))) (cg_below (sx_Cons X R))))
			(equation env '(cgop_fitsNew (Y R B L A C D) ((ws_isSet Y) (sx_isOTerm (sx_oNew R B L A C D))) (cg_fits Y (sx_oNew R B L A C D)))
				'cg_below 'cg_types 'bool_and 'nat_lt))))
		(theorem F cgop_belowStep ((X L class)) #"(sx_isNat X /\ sx_isList sxt_Nat L) /\ cg_below (sx_Cons X L) = sx_True -> cgop_user (natv X) /\ cg_below L = sx_True"
			`(Lmpd (Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl cgop_belowCons (Lsyl (sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr) anl))) anr)) (exp (iand
				(iand (Lsyl natvNat ,(pth 'anl 'anl 'anl)) (mpbid (Lsyl ordLtCongR ,(sxb-natv 4080)) (mpbid (sylc sxa_ltV ,(pth 'anl 'anl 'anl) (La1i ,(sxb-isnat 4080))) anrl)))
				anrr))))
		(theorem F congr_cg_below ((A1 B1 class)) "A1 = B1 -> cg_below A1 = cg_below B1" 'cg_belowEq)
		(def F local cgop_belowOk ((X class)) wff "cg_below X = sx_True -> cgop_users (sxd_nats X)")
		(define F (congr-lemmas F '((cgop_belowOk 1 #t))))
		(theorem F cgop_belowNil () "cgop_belowOk sx_Nil"
			(named '(La1i (ax_mp tru (!! iald i1 (!! iald x1 (exp (Lsyl xNone (iand (La1i sxd_natsNil) anr)))))))))
		(theorem F cgop_belowMore ((a l set)) #"(sx_isNat a /\ sx_isList sxt_Nat l) /\ cgop_belowOk l -> cgop_belowOk (sx_Cons a l)"
			(let ((step '(Lsyl cgop_belowStep (iand anll anr))))
				(named `(exp ,(all '(i1 x1) `(exp (Lmpd
					(Lsyl (bi1i (!! sxd_consAt j1)) (mpbid (Lsyl obl_elR (Lsyl (sylc sxd_natsCons anl anr) ,(pth 'anl 'anl 'anl))) anr))
					(eord
						(exp (mpbird (Lsyl congr_cgop_user anrr) (Lsyl (Lsyl anl ,step) anll)))
						(!! opsElim j1 (exp (sylc (!! cgop_usersAt j1 x1) (Lsyl (Lmpd (Lsyl anr ,step) anlr) anll) anrr)))))))))))
		(theorem F cgop_belowUsers ((X class)) #"sx_isList sxt_Nat X /\ cg_below X = sx_True -> cgop_users (sxd_nats X)"
			(named '(imp (Lsyl (!! sx_abE w v congr_cgop_belowOk) (!! sx_isListInd x l
				(ax_mp cgop_belowNil (ax_mp sx_Nil_set (!! sx_abI w v congr_cgop_belowOk)))
				(exp (exp (sylc (!! sx_abI w v congr_cgop_belowOk) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl cgop_belowMore (iand (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE w v congr_cgop_belowOk) (Lsyl sx_elOf anr))))))))))))
		(theorem F pub cgop_names ((Y class) (r p l a c d set))
			(str #"(ws_isSet Y /\ sx_isOTerm " new #") /\ cg_fits Y " new #" = sx_True -> (cgop_user (natv r) /\ cgop_user (natv p)) /\ (cgop_users (sxd_nats a) /\ cgop_users (sxd_nats d))")
			(let* ((ty (λ (i) (let ((p (foldr (λ (_ p) (snd p)) '(Lsyl obl_formNew anlr) (iota 0 1 i)))) (if (= i 5) p (fst p)))))
					(cons-ty (λ (x l) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,x) ,l)))
					(p-list (cons-ty (ty 1) (ty 3))) (names (cons-ty (ty 0) p-list))
					(lists `(Lsyl obl_andTrue (iand (sylc bool_andTy (Lsyl cg_belowTy ,names) (Lsyl cg_belowTy ,(ty 5))) (mEqTrd (opsSym (sylc cgop_fitsNew anll anlr)) anr))))
					(both `(Lsyl obl_andTrue (iand (Lsyl cg_belowTy ,names) ,(fst lists))))
					(first `(Lsyl cgop_belowStep (iand (iand ,(ty 0) ,p-list) ,(fst both)))) (second `(Lsyl cgop_belowStep (iand (iand ,(ty 1) ,(ty 3)) ,(snd first)))))
				`(iand (iand ,(fst first) ,(fst second)) (iand (Lsyl cgop_belowUsers (iand ,(ty 3) ,(snd second))) (Lsyl cgop_belowUsers (iand ,(ty 5) ,(snd both)))))))

		# --The environment with only these names
		(define args-at `(!! obl_argsAt x ,V ,V))
		(def F cgop_low ((G class) (dummy x v set)) class #"relationClass x v (cgop_user x /\ pr x v e. G)")
		(theorem F cgop_lowC ((X V X2 V2 G class)) #"X = X2 /\ V = V2 -> (cgop_user X /\ pr X V e. G <-> cgop_user X2 /\ pr X2 V2 e. G)" '(:steps (by congr)))
		(theorem F pub cgop_lowAt ((G X V class) (hX #"xSet X") (hV #"xSet V")) #"pr X V e. cgop_low G <-> cgop_user X /\ pr X V e. G"
			(named '(ibii
				(Lsyl (!! eex a1 @ !! eex w1 @ mpbid (Lsyl cgop_lowC anl) anr) (!! xRelE a1 w1 hX hV))
				(Lsyl (!! xRelI a1 w1 hX hV) @ !! xPut a1 hX @ !! xPut w1 hV @
					iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl cgop_lowC (iand (Lsyl anr anl) anr)) (Lsyl anl anl))))))
		(define low-at `(cgop_lowAt ,V ,V))
		(theorem F cgop_memOf ((A C class) (a set) (bound x set)) #"a = A /\ A e. C -> a ec. C"
			'(Lmpd (Lsyl (bi1i (!! df_clel x)) anr) (!! opsElim x (exp (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) (mEqTrd anll (opsSym anrl)))) anrr)))))
		(theorem F pub cgop_lowSet ((g set)) "xSet (cgop_low g)"
			(named `(ax_mp tru (Lsyl (!! bsSep s t) (!! iald t (exp (Lmpd (Lsyl (bi1i (!! relationBit a b)) anr) ,(elim '(a b)
				'(Lsyl (bi1i mMember) (Lsyl (!! cgop_memOf y) (iand (Lsyl (bi1i xOp) anrl) (Lsyl anrr anr))))))))))))
		(theorem F pub cgop_lowFits ((G class)) "obl_fitsEnv G -> obl_fitsEnv (cgop_low G)"
			(named (all '(y v) `(exp (Lmpd (Lsyl anr (Lsyl (bi1i ,low-at) anr)) (Lsyl (!! eal v) (Lsyl (!! eal y) anl)))))))
		(theorem F pub cgop_lowArgs ((G A class)) "cgop_users A -> yb_args (cgop_low G) A = yb_args G A"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) `(bitrd (La1i ,args-at) (bitrd (!! exeqd x (ibid
				(exp (iand anrl (Lsyl (Lsyl anr (bi1i ,low-at)) anrr)))
				(exp (iand anrl (mpbird (La1i ,low-at) (iand (sylc (!! cgop_usersAt i x) anl anrl) anrr))))))
				(bicomd (La1i ,args-at))))))))
		(theorem F pub cgop_lowNew ((G A O class)) "cgop_users A -> yo_newArgs (cgop_low G) A O = yo_newArgs G A O"
			(congr 'congr_yb_set 'cgop_lowArgs same same))
		(theorem F pub cgop_lowOk ((G A class)) #"cgop_users A /\ yb_argsOk G A -> yb_argsOk (cgop_low G) A"
			(named `(iand
				,(all '(i x) `(exp (Lmpd (sylc (!! obl_okHas i x v) anlr anr) (!! eximd v (exp
					(mpbird (La1i ,low-at) (iand (sylc (!! cgop_usersAt i x) (Lsyl anl anll) anlr) anr)))))))
				(Lsyl obl_okMap anr))))

		(define (rest i v) (str "(~ " i #" = mz /\ paLT " i " " n-4082 " -> (pr " i " " v " e. T <-> pr " i " " v " e. U))"))
		(def F local cgop_rest ((T U class) (dummy i v set)) wff (str "A. i A. v " (rest "i" "v")))
		(theorem F cgop_restI ((T U class) (bound i v set)) (str "A. i A. v " (rest "i" "v") " -> cgop_rest T U") 'Lid)
		(theorem F cgop_restOf ((T U class) (bound i v set)) (str "cgop_rest T U -> " (rest "i" "v")) '(Lsyl (!! eal v) (!! eal i)))
		(theorem F cgop_restAt ((T U X W class) (hX #"xSet X") (hW #"xSet W")) (str "cgop_rest T U -> " (rest "X" "W"))
			(named `(!! opsUse i1 (La1i hX) (!! opsUse v1 (La1i hW) (mpbid (imeqd
				(aneqd (noteqd (Lsyl Teqeq1 anlr)) ,(congr 'congr_paLT 'anlr same))
				(bieqd ,(congr 'congr_wcel '(sylc xPairEq anlr anr) same) ,(congr 'congr_wcel '(sylc xPairEq anlr anr) same)))
				(Lsyl (!! cgop_restOf i1 v1) anll))))))
		(theorem F pub cgop_envLow ((L A G T U class) (p q set) (bound i v set))
			(str #"obl_env L A G T p q /\ (abp_ybEnv U /\ A. i A. v " (rest "i" "v") ") -> obl_env L A (cgop_low G) U p q")
			(let* ((word (pS (num 0) (num 64))) (to (λ (set-x val rest name at) `(mpbid (Lmpd ,name (Lsyl (cgop_restAt ,set-x ,val) (Lsyl (!! cgop_restI i v) ,rest))) ,at)))
					(own (λ (k side) (to (num k) (pS word V) 'anrr `(iand (La1i ,(ne k 0)) (La1i (ax_mp tru ,(if (= k 1) 'cgop_own1 'cgop_own2)))) (pth 'anl 'anr side)))))
				(named `(iand
					(iand anrl ,(all '(x w) `(exp (Lmpd
						(Lmpd (Lsyl anr (Lsyl (bi1i ,low-at) anr)) (Lsyl (!! eal w) (Lsyl (!! eal x) ,(pth 'anl 'anl 'anl 'anr))))
						(!! eximd z (exp (iand anrl ,(to 'obl_ms2Set V '(Lsyl anrr anll)
							`(iand (La1i (obl_msNeC obl_msSet)) (Lsyl cgop_up2 (Lsyl (Lsyl anl (bi1i ,low-at)) anlr))) 'anrr))))))))
					(iand ,(own 1 'anl) ,(own 2 'anr))))))
		))
