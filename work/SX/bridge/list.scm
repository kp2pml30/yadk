# Lists `(or ('Cs t L) 'Nl)` (B's `List`, YAIR's `IrList`) and their decoder: `sxb_lst Nl E K N` sends `Nl` to `N`
# and `('Cs x l)` to `K at (E at x, decoded l)`; `E`, `K` graphs (SX bridge ap)
(define-library (SX bridge list)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge spine) F) SX/bridge/spine:))
	(export F)
	(begin
		(define F (unit "SX/bridge/list"))
		(import-unit F SX/bridge/spine:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		# B's and the export's rule of a list type, element class `T`
		(def F sxbr_lt ((Nl Cs T class) (dummy i y a b set)) class
			#"relationClass i y (y = sx_node Nl mz \/ E. a E. b (a ec. T /\ (b es. i /\ y = sx_node Cs (ws_pr a (ws_pr b mz)))))")
		(theorem F sxbr_ltAt ((Nl Cs T class) (i y set) (bound a b set))
			#"iterEdge i y (sxbr_lt Nl Cs T) <-> y = sx_node Nl mz \/ E. a E. b (a ec. T /\ (b es. i /\ y = sx_node Cs (ws_pr a (ws_pr b mz))))"
			'(!! relationAt p q @ exp @ oreqd (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)
				(!! exeqd a @ !! exeqd b @ aneq2d @ aneqd (Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl) (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))))
		(theorem F pub sxb_isList ((T class)) #"sxr_List T = sxbr_lt sym_Nil sym_Cons T" 'mEqId)
		(theorem F pub sxbr_ltNil ((Nl Cs T class)) #"ws_isSet Nl -> sx_ind (sxbr_lt Nl Cs T) (sx_node Nl mz)"
			'(sylc (!! sx_indI0c y @ exp @ !! iald i @ Lsyl (bi2i (!! sxbr_ltAt a b)) @ Lsyl orl anr) Lid
				(ax_mp sx_nilSet (Lcom12 ws_prSet))))
		(theorem F pub sxbr_ltCons ((Nl Cs T H L class))
			#"ws_isSet Cs -> H e. T -> sx_ind (sxbr_lt Nl Cs T) L -> sx_ind (sxbr_lt Nl Cs T) (sx_node Cs (ws_pr H (ws_pr L mz)))"
			(lets ((h `(exp @ exp @ !! iald i @ exp @ Lsyl (bi2i (!! sxbr_ltAt a x)) @ Lsyl orr @
						Lmpd (Lsyl (bi1i (!! df_clel a)) an3lr) @ !! eximd a @ exp @ Lsyl (!! iex x) @
						iand (Lsyl anr anr) @ iand (Lsyl anr anl)
							,(tr (L 'anlr 'anl) `(sylc sx_nodeEq ,refl (sylc ws_prEq ,(sym '(Lsyl anl anr)) (sylc ws_prEq ,(sym (L 'anllr 'anl)) ,refl)))))))
				`(exp @ exp @ sxn_syl3 (!! sx_indI1c x y ,h) anl anr
					(sylc ws_prSet anll (sylc ws_prSet (Lsyl sx_elSet anlr) (sylc ws_prSet (Lsyl sx_indSet anr) (La1i sx_nilSet)))))))
		(theorem F sxb_esEl ((a i set) (bound x set)) #"a es. i -> a e. i"
			'(Lsyl (bi2i (!! df_clel x)) @ put @ exp @ iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mMember) (sylc ax_8 (Lsyl eqcom anl) anr))))
		(theorem F pub sxb_elEq ((A B P class)) #"A = B -> (A e. P <-> B e. P)" '(!! exeqd y @ aneq1d Teqeq2))
		(theorem F pub sxb_apSet1 ((E A class) (bound a set) (h #"ws_isSet (sxb_ap E a)")) #"ws_isSet A -> ws_isSet (sxb_ap E A)"
			`(!! opsUse a (!! sxb_setE a) @ sylc sxb_setEq (sylc sxb_apEq ,refl anr) (La1i h)))
		(theorem F sxb_ecEl ((a set) (T class) (bound x set)) #"a ec. T -> a e. T"
			'(Lsyl (bi2i (!! df_clel x)) @ put @ exp @ iand (Lsyl (bi2i mSetEq) anl) (sylc ax_8b (Lsyl eqcom anl) anr)))
		(theorem F pub sxb_apSet1T ((T E A class) (bound a set) (h #"a ec. T -> ws_isSet (sxb_ap E a)"))
			#"A e. T -> ws_isSet (sxb_ap E A)"
			`(Lsyl (!! eex a @ sylc sxb_setEq (sylc sxb_apEq ,refl anl) (Lsyl h anr)) (bi1i (!! df_clel a))))
		(theorem F pub sxb_apSet2 ((K A D class) (bound a d set) (h #"ws_isSet (sxb_ap K (ws_pr a d))"))
			#"ws_isSet A -> ws_isSet D -> ws_isSet (sxb_ap K (ws_pr A D))"
			`(exp @ !! opsUse a (Lsyl (!! sxb_setE a) anl) @ !! opsUse d (Lsyl (!! sxb_setE d) anlr) @
				sylc sxb_setEq (sylc sxb_apEq ,refl (sylc ws_prEq anlr anr)) (La1i h)))
		# the decoder: `R` takes the tail, `C` takes `(x, d)` to `K at (E at head, d)`
		(def F sxbr_lR ((dummy y set)) class #"sxb_fn y (sx_arg2 y)")
		(def F sxbr_lC ((E K class) (dummy y d set)) class #"sxb_fn2 y d (sxb_ap K (ws_pr (sxb_ap E (sx_arg1 y)) d))")
		(def F sxb_lst ((Nl E K N X class)) class #"sxb_sp sxbr_lR (sxbr_lC E K) Nl N X")
		(theorem F sxbr_lRAt ((X class)) #"ws_isSet X -> ws_isSet (sx_arg2 X) -> sxb_ap sxbr_lR X = sx_arg2 X"
			(with-dummies (y) '(sxb_apFn (Lsyl ws_fstEq (Lsyl ws_sndEq sx_argsEq)))))
		(theorem F sxbr_lCAt ((E K X V class))
			#"ws_isSet X -> ws_isSet V -> ws_isSet (sxb_ap K (ws_pr (sxb_ap E (sx_arg1 X)) V)) -> sxb_ap (sxbr_lC E K) (ws_pr X V) = sxb_ap K (ws_pr (sxb_ap E (sx_arg1 X)) V)"
			(with-dummies (y d) `(sxb_apFn2 (exp @ sylc sxb_apEq ,refl (sylc ws_prEq (sylc sxb_apEq ,refl (Lsyl ws_fstEq (Lsyl sx_argsEq anl))) anr)))))
		(theorem F sxbr_lCSet ((T E K X V class) (bound a d set) (hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hK #"ws_isSet (sxb_ap K (ws_pr a d))"))
			#"ws_isSet X -> sx_arg1 X e. T -> ws_isSet V -> ws_isSet (sxb_ap (sxbr_lC E K) (ws_pr X V))"
			(lets ((kv '(sylc (sxb_apSet2 hK) (Lsyl (sxb_apSet1T hE) anlr) anr)))
				`(exp @ exp @ sylc sxb_setEq ,(sym `(sxn_syl3 sxbr_lCAt anll anr ,kv)) ,kv)))
		# an edge of a list type not at `Nl` is a `Cs` node
		(define (edge-cases body)
			`(exp @ Lmpd (Lsyl (bi1i (!! sxbr_ltAt a c)) anl) @ eord
				(exp @ sylc absurd (Lsyl anr anl) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))
				(Lcom12 @ !! eex a @ !! eex c @ Lcom12 @ exp ,body)))
		(define yeq '(Lsyl anr anrr))
		(define (on-arg k h) `(mEqTrd (Lsyl ws_fstEq ,(if (= k 1) `(Lsyl sx_argsEq ,h) `(Lsyl ws_sndEq (Lsyl sx_argsEq ,h))))
			(La1i ,(if (= k 1) 'sx_arg1Node 'sx_arg2Node))))
		(theorem F sxbr_lT ((Nl Cs T class) (i y set) (bound a c set))
			#"iterEdge i y (sxbr_lt Nl Cs T) -> ~ sx_head y = Nl -> sxb_ap sxbr_lR y e. i"
			(lets ((a2 (on-arg 2 yeq))
					(eq (tr `(sylc sxbr_lRAt (La1i ws_setSet) (sylc sxb_setEq ,(sym a2) (La1i ws_setSet))) a2)))
				(edge-cases `(mpbird (Lsyl sxb_elEq ,eq) (Lsyl (!! sxb_esEl x) (Lsyl anl anrr))))))
		(theorem F sxbr_lS ((Nl Cs T E K class) (i y b set) (bound a c d set) (hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hK #"ws_isSet (sxb_ap K (ws_pr a d))"))
			#"iterEdge i y (sxbr_lt Nl Cs T) -> ~ sx_head y = Nl -> ws_isSet (sxb_ap (sxbr_lC E K) (ws_pr y b))"
			(edge-cases `(sxn_syl3 (sxbr_lCSet hE hK) (La1i ws_setSet) (mpbird (Lsyl sxb_elEq ,(on-arg 1 yeq)) (Lsyl (!! sxb_ecEl x) (Lsyl anl anr))) (La1i ws_setSet))))
		(theorem F pub sxb_lstNil ((Nl E K N class)) #"ws_isSet Nl -> ws_isSet N -> sxb_lst Nl E K N (sx_node Nl mz) = N"
			'(exp @ sxn_syl3 sxb_spZ (sylc ws_prSet anl (La1i sx_nilSet)) anr (La1i sx_headNode)))
		(theorem F pub sxb_lstCons ((Nl Cs T E K N H L class) (bound i y z b a c d set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hK #"ws_isSet (sxb_ap K (ws_pr a d))") (hN #"ws_isSet N"))
			#"ws_isSet Cs -> ~ Cs = Nl -> H e. T -> sx_ind (sxbr_lt Nl Cs T) L -> sxb_lst Nl E K N (sx_node Cs (ws_pr H (ws_pr L mz))) = sxb_ap K (ws_pr (sxb_ap E H) (sxb_lst Nl E K N L))"
			(lets ((hT '(!! sxbr_lT a c)) (hs '(!! sxbr_lS a c d hE hK))
					(setL '(Lsyl sx_indSet anr)) (setH '(Lsyl sx_elSet anlr))
					(sX `(sylc ws_prSet an3l (sylc ws_prSet ,setH (sylc ws_prSet ,setL (La1i sx_nilSet)))))
					(a1 '(La1i sx_arg1Node)) (a2 '(La1i sx_arg2Node))
					(rX (tr `(sylc sxbr_lRAt ,sX (sylc sxb_setEq ,(sym a2) ,setL)) a2))
					(setV `(Lsyl (!! sxb_spSet i y z b ,hT ,hs hN) anr))
					(kv `(sylc (sxb_apSet2 hK) (Lsyl (sxb_apSet1T hE) (mpbird (Lsyl sxb_elEq ,a1) anlr)) ,setV))
					(S `(sylc (!! sxb_spS i y z b ,hT ,hs hN) (sxn_syl3 sxbr_ltCons an3l anlr anr)
						(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) anllr))))
				`(exp @ exp @ exp ,(tr S `(sylc sxb_apEq ,refl (sylc ws_prEq ,refl (Lsyl sxb_spEq ,rX)))
					`(sxn_syl3 sxbr_lCAt ,sX ,setV ,kv)
					`(sylc sxb_apEq ,refl (sylc ws_prEq (sylc sxb_apEq ,refl ,a1) ,refl))))))))
