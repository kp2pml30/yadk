# Decoders from the SX values of the syntax with objects (model yair object syntax) to the programs of its machine.mm0
(define-library (backend object proof dec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof dectac)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (backend object proof export syntax) F) backend/object/proof/export/syntax:)
		(prefix (only (model yair object machine) F) model/yair/object/machine:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/dec"))
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F backend/object/proof/export/syntax:F)
		(import-unit F model/yair/object/machine:F)
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(define h (hq 'anl))
		(define (nv j) `(Lsyl natvEq ,(sxd-arg j refl)))
		(define (sets . l) (fold (λ (d s) `(sylc sxd_ifSet ,s ,d)) (car (reverse l)) (cdr (reverse l))))
		# OTy and its list: R1 the list of `oCodeOf`, the head of `Cons`; R2 the tail of `Cons`
		(def F yod_tyR1v ((Y class)) class #"ws_if (sx_head Y = sym_oCodeOf) (sx_arg1 Y) (ws_if (sx_head Y = sym_Cons) (sx_arg1 Y) sx_Nil)")
		(def F yod_tyR2v ((Y class)) class #"ws_if (sx_head Y = sym_Cons) (sx_arg2 Y) sx_Nil")
		(def F yod_tyCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_oBv) (yb_bv (natv (sx_arg1 Y))) (ws_if (sx_head Y = sym_oCodeOf) (yb_code (sxd_from1 (ws_fst D))) (ws_if (sx_head Y = sym_oAny) yo_any (sxd_cons (ws_fst D) (ws_snd D))))")
		(def F yod_tyR1 ((dummy y set)) class #"sxb_fn y (yod_tyR1v y)")
		(def F yod_tyR2 ((dummy y set)) class #"sxb_fn y (yod_tyR2v y)")
		(def F yod_tyC ((dummy y d set)) class #"sxb_fn2 y d (yod_tyCv y d)")
		(def F yod_ty ((X class)) class #"sxb_tr yod_tyR1 yod_tyR2 yod_tyC sym_Nil mz X")
		(theorem F yod_tyR1vEq ((X Y class)) #"X = Y -> yod_tyR1v X = yod_tyR1v Y" (ifq (hq 'Lid) (aq 1 'Lid) (ifq (hq 'Lid) (aq 1 'Lid) refl)))
		(theorem F yod_tyR2vEq ((X Y class)) #"X = Y -> yod_tyR2v X = yod_tyR2v Y" (ifq (hq 'Lid) (aq 2 'Lid) refl))
		(theorem F yod_tyCvEq ((X Y D E class)) #"X = Y -> D = E -> yod_tyCv X D = yod_tyCv Y E"
			(let ((f '(Lsyl ws_fstEq anr)))
				`(exp ,(ifq h (skel-cong 'yb_bv (list `(Lsyl natvEq ,(aq 1 'anl))))
					(ifq h (skel-cong 'yb_code (list `(Lsyl sxd_from1Eq ,f))) (ifq h refl `(sylc sxd_consEq ,f (Lsyl ws_sndEq anr))))))))
		(theorem F yod_tyR1At ((X class)) #"ws_isSet X -> ws_isSet (yod_tyR1v X) -> sxb_ap yod_tyR1 X = yod_tyR1v X"
			(with-dummies (y) '(sxb_apFn yod_tyR1vEq)))
		(theorem F yod_tyR2At ((X class)) #"ws_isSet X -> ws_isSet (yod_tyR2v X) -> sxb_ap yod_tyR2 X = yod_tyR2v X"
			(with-dummies (y) '(sxb_apFn yod_tyR2vEq)))
		(theorem F yod_tyCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (yod_tyCv X D) -> sxb_ap yod_tyC (ws_pr X D) = yod_tyCv X D"
			(with-dummies (y d) '(sxb_apFn2 yod_tyCvEq)))
		(theorem F yod_tyCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (yod_tyCv Y D)"
			`(exp ,(sets (skel-set 'yb_bv '((La1i sxd_natvSet))) (skel-set 'yb_code '((Lsyl sxd_from1Set anl))) (skel-set 'yo_any '())
				'(sylc sxd_consSet anl anr))))
		(theorem F yod_tyCs ((y b c set)) #"ws_isSet (sxb_ap yod_tyC (ws_pr y (ws_pr b c)))" (tree-cs 'yod_tyCvSet 'yod_tyCAt))
		(theorem F yod_tyS ((i y b c set)) #"iterEdge i y sxr_OTy -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap yod_tyC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i yod_tyCs)))
		(define ty-cases
			'((() () oAny nil nil)
				((a) (k) oBv nil nil)
				((a) (m k) oCodeOf (1 . 0) nil)
				(() () Nil nil nil)
				((a b) (m k m k) Cons (1 . 0) (2 . 2))))
		(theorem F yod_tyAt ((i y set) (bound a b set))
			#"iterEdge i y sxr_OTy <-> y = sx_oAny \/ E. a (sx_isNat a /\ y = sx_oBv a) \/ E. a (a es. i /\ ((sx_head a = sym_Cons \/ sx_head a = sym_Nil) /\ y = sx_oCodeOf a)) \/ y = sx_Nil \/ E. a E. b (a es. i /\ ((sx_head a = sym_oBv \/ sx_head a = sym_oCodeOf \/ sx_head a = sym_oAny) /\ (b es. i /\ ((sx_head b = sym_Cons \/ sx_head b = sym_Nil) /\ y = sx_Cons a b))))"
			(tree-at ty-cases))
		(define ty-g
			`((cases . ,ty-cases) (vars a b) (at . yod_tyAt) (at1 . yod_tyR1At) (at2 . yod_tyR2At) (r1 (oCodeOf . 1) (Cons . 1)) (r2 (Cons . 2))
				(t1 . yod_tyT1) (t2 . yod_tyT2) (s . yod_tyS) (nil . yod_tyNil) (step . yod_tyStep) (cat . yod_tyCAt) (cvset . yod_tyCvSet)
				(heads oBv oCodeOf oAny)))
		(theorem F yod_tyT1 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_OTy -> ~ sx_head y = sym_Nil -> sxb_ap yod_tyR1 y e. i \/ (ws_isSet (sxb_ap yod_tyR1 y) /\ sx_head (sxb_ap yod_tyR1 y) = sym_Nil)"
			(tree-hT ty-g 1))
		(theorem F yod_tyT2 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_OTy -> ~ sx_head y = sym_Nil -> sxb_ap yod_tyR2 y e. i \/ (ws_isSet (sxb_ap yod_tyR2 y) /\ sx_head (sxb_ap yod_tyR2 y) = sym_Nil)"
			(tree-hT ty-g 2))
		(theorem F pub yod_tyNil () #"yod_ty sx_Nil = mz" '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_Nil_set sxb_trZ))))
		(theorem F yod_tyStep ((X class))
			#"sx_ind sxr_OTy X -> ~ sx_head X = sym_Nil -> yod_ty X = sxb_ap yod_tyC (ws_pr X (ws_pr (yod_ty (sxb_ap yod_tyR1 X)) (yod_ty (sxb_ap yod_tyR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl ty-g)))
		(theorem F pub yod_tyBv ((N class)) #"sx_isNat N -> yod_ty (sx_oBv N) = yb_bv (natv N)"
			(tree-eq ty-g 'oBv '(Lsyl anl sx_isOTy_oBv) '(Lsyl sx_oBv_set sx_indSet) 'nil 'nil (skel-cong 'yb_bv (list (nv 1)))))
		(theorem F pub yod_tyAny () #"yod_ty sx_oAny = yo_any"
			`(ax_mp tru ,(tree-eq ty-g 'oAny '(La1i (ax_mp sx_isOTy_oAny anl)) '(La1i sx_oAny_set) 'nil 'nil refl)))
		(theorem F pub yod_tyCodeOf ((S class)) #"sx_isList__OTy S -> yod_ty (sx_oCodeOf S) = yb_code (sxd_from1 (yod_ty S))"
			(tree-eq ty-g 'oCodeOf '(Lsyl anl sx_isOTy_oCodeOf) '(Lsyl sx_oCodeOf_set (Lsyl sx_indSet anl)) '(1 . anl) 'nil
				(skel-cong 'yb_code (list `(Lsyl sxd_from1Eq ,f1)))))
		(theorem F pub yod_tyCons ((H T class)) #"sx_isOTy H -> sx_isList__OTy T -> yod_ty (sx_Cons H T) = sxd_cons (yod_ty H) (yod_ty T)"
			`(exp ,(tree-eq ty-g 'Cons '(Lsyl anl (sylc sx_isList__OTy_Cons anl anr)) '(sylc sx_Cons_set (Lsyl sx_indSet (Lsyl anl anl)) (Lsyl sx_indSet (Lsyl anl anr)))
				'(1 . (Lsyl anl anl)) '(2 . (Lsyl anl anr)) `(sylc sxd_consEq ,f1 ,s1))))
		# OOp, a case per form: the model's op over the operands it takes, `s` the parameter types of `oCast`, else `natv`;
		# `oB` is the bottom's own op
		(define ops
			'((oB) (oAddr yb_addr 1 1) (oToAny yo_toAny 1 1) (oCast yo_cast 2 s 2) (oKind yo_getKind 1 1) (oSame yo_eq 2 1 2)
				(oSlots yo_numSlots 1 1) (oOctets yo_numOctets 1 1) (oGet yo_readSlot 2 1 2) (oSet yo_writeSlot 3 1 2 3)
				(oLoad yo_readOctets 3 1 2 3) (oStore yo_writeOctets 4 1 2 3 4) (oEmpty yo_refEmpty 0)))
		(define (str . xs) (apply string-append (map (λ (x) (cond ((symbol? x) (symbol->string x)) ((number? x) (number->string x)) (else x))) xs)))
		(define (join sep l) (if (null? (cdr l)) (car l) (str (car l) sep (join sep (cdr l)))))
		(define (own? o) (eq? (car o) 'oB))
		# its value, from ARG for the argument J, and the proof of it from NAT for a name, TYS for the types and OP for `oB`
		(define (op-leaf o arg)
			(if (own? o) (str "sxd_op (" (arg 1) ")")
				(join " " (cons (symbol->string (cadr o)) (map (λ (a) (if (eq? a 's) (str "(sxd_from1 (yod_ty (" (arg 1) ")))") (str "(natv (" (arg a) "))"))) (cdddr o))))))
		(define (op-by o build nat tys op) (if (own? o) op (build (cadr o) (map (λ (a) (if (eq? a 's) tys (nat a))) (cdddr o)))))
		(define (op-cong o arg) (op-by o skel-cong (λ (a) `(Lsyl natvEq ,(arg a))) `(Lsyl sxd_from1Eq (Lsyl sxb_trEq ,(arg 1))) `(Lsyl sxd_opCong ,(arg 1))))
		(def F yod_op ((X class)) class
			(let loop ((l ops))
				(let ((leaf (op-leaf (car l) (λ (j) (str "sx_arg" j " X")))))
					(if (null? (cdr l)) leaf (str "ws_if (sx_head X = sym_" (caar l) ") (" leaf ") (" (loop (cdr l)) ")")))))
		(theorem F pub yod_opCong ((X Y class)) #"X = Y -> yod_op X = yod_op Y"
			(let loop ((l ops))
				(let ((leaf (op-cong (car l) (λ (j) (aq j 'Lid))))) (if (null? (cdr l)) leaf (ifq (hq 'Lid) leaf (loop (cdr l)))))))
		(theorem F pub yod_opSet ((X class)) #"ws_isSet (yod_op X)"
			`(ax_mp tru ,(apply sets (map (λ (o) (op-by o skel-set (λ (a) '(La1i sxd_natvSet)) '(Lsyl sxd_from1Set (La1i sxd_trSet)) '(La1i sxd_opSet))) ops))))
		(define (op-stmt form)
			(lets ((o (assq form ops)) (xs (map (λ (k) (str " X" k)) (iota 1 1 (+ (if (own? o) 1 (caddr o)) 1)))))
				(str "yod_op (sx_" form (apply str xs) ") = " (op-leaf o (λ (j) (str "X" j))))))
		(define (op-proof form)
			(let ((leaf (op-cong (assq form ops) (λ (j) (sxd-arg j refl)))))
				`(ax_mp tru ,(sxd-case refl form (map (λ (p) (cons (car p) leaf)) (reverse (cdr (reverse ops)))) leaf))))
		(theorem F pub yod_opB ((X1 class)) (op-stmt 'oB) (op-proof 'oB))
		(theorem F pub yod_opAddr ((X1 class)) (op-stmt 'oAddr) (op-proof 'oAddr))
		(theorem F pub yod_opToAny ((X1 class)) (op-stmt 'oToAny) (op-proof 'oToAny))
		(theorem F pub yod_opCast ((X1 X2 class)) (op-stmt 'oCast) (op-proof 'oCast))
		(theorem F pub yod_opKind ((X1 class)) (op-stmt 'oKind) (op-proof 'oKind))
		(theorem F pub yod_opSame ((X1 X2 class)) (op-stmt 'oSame) (op-proof 'oSame))
		(theorem F pub yod_opSlots ((X1 class)) (op-stmt 'oSlots) (op-proof 'oSlots))
		(theorem F pub yod_opOctets ((X1 class)) (op-stmt 'oOctets) (op-proof 'oOctets))
		(theorem F pub yod_opGet ((X1 X2 class)) (op-stmt 'oGet) (op-proof 'oGet))
		(theorem F pub yod_opSetSlot ((X1 X2 X3 class)) (op-stmt 'oSet) (op-proof 'oSet))
		(theorem F pub yod_opLoad ((X1 X2 X3 class)) (op-stmt 'oLoad) (op-proof 'oLoad))
		(theorem F pub yod_opStore ((X1 X2 X3 X4 class)) (op-stmt 'oStore) (op-proof 'oStore))
		(theorem F pub yod_opEmpty () (op-stmt 'oEmpty) (op-proof 'oEmpty))
		# OTerm: R1 the body after `oLet` and `oDo`, the 1st branch; R2 the 2nd branch
		(def F yod_args ((X class)) class #"sxd_from1 (sxd_nats X)")
		(def F yod_termR1v ((Y class)) class
			#"ws_if (sx_head Y = sym_oLet) (sx_arg3 Y) (ws_if (sx_head Y = sym_oDo) (sx_arg2 Y) (ws_if (sx_head Y = sym_oBranch) (sx_arg2 Y) sx_Nil))")
		(def F yod_termR2v ((Y class)) class #"ws_if (sx_head Y = sym_oBranch) (sx_arg3 Y) sx_Nil")
		(def F yod_termCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_oLet) (yb_let (natv (sx_arg1 Y)) (yod_op (sx_arg2 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_oDo) (yb_do (yod_op (sx_arg1 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_oBranch) (yb_branch (natv (sx_arg1 Y)) (ws_fst D) (ws_snd D)) (ws_if (sx_head Y = sym_oJump) (yb_jump (natv (sx_arg1 Y)) (yod_args (sx_arg2 Y))) (ws_if (sx_head Y = sym_oJumpInd) (yb_jumpInd (natv (sx_arg1 Y)) (yod_args (sx_arg2 Y))) (ws_if (sx_head Y = sym_oExit) (linux_amd64_exit (natv (sx_arg1 Y))) (yo_new (natv (sx_arg1 Y)) (natv (sx_arg2 Y)) (natv (sx_arg3 Y)) (sxd_from1 (yod_args (sx_arg4 Y))) (natv (sx_arg5 Y)) (yod_args (sx_arg6 Y))))))))")
		(def F yod_termR1 ((dummy y set)) class #"sxb_fn y (yod_termR1v y)")
		(def F yod_termR2 ((dummy y set)) class #"sxb_fn y (yod_termR2v y)")
		(def F yod_termC ((dummy y d set)) class #"sxb_fn2 y d (yod_termCv y d)")
		(def F yod_term ((X class)) class #"sxb_tr yod_termR1 yod_termR2 yod_termC sym_Nil mz X")
		(theorem F yod_argsEq ((X Y class)) #"X = Y -> yod_args X = yod_args Y" '(Lsyl sxd_from1Eq sxb_spEq))
		(theorem F yod_argsSet ((X class)) #"ws_isSet (yod_args X)" '(ax_mp sxd_spSet sxd_from1Set))
		(theorem F yod_termR1vEq ((X Y class)) #"X = Y -> yod_termR1v X = yod_termR1v Y"
			(ifq (hq 'Lid) (aq 3 'Lid) (ifq (hq 'Lid) (aq 2 'Lid) (ifq (hq 'Lid) (aq 2 'Lid) refl))))
		(theorem F yod_termR2vEq ((X Y class)) #"X = Y -> yod_termR2v X = yod_termR2v Y" (ifq (hq 'Lid) (aq 3 'Lid) refl))
		(define (new-cong n a) (skel-cong 'yo_new (list (n 1) (n 2) (n 3) `(Lsyl sxd_from1Eq ,(a 4)) (n 5) (a 6))))
		(theorem F yod_termCvEq ((X Y D E class)) #"X = Y -> D = E -> yod_termCv X D = yod_termCv Y E"
			(lets ((n (λ (j) `(Lsyl natvEq ,(aq j 'anl)))) (o (λ (j) `(Lsyl yod_opCong ,(aq j 'anl)))) (a (λ (j) `(Lsyl yod_argsEq ,(aq j 'anl))))
					(f '(Lsyl ws_fstEq anr)) (s '(Lsyl ws_sndEq anr)))
				`(exp ,(ifq h (skel-cong 'yb_let (list (n 1) (o 2) f)) (ifq h (skel-cong 'yb_do (list (o 1) f))
					(ifq h (skel-cong 'yb_branch (list (n 1) f s)) (ifq h (skel-cong 'yb_jump (list (n 1) (a 2)))
						(ifq h (skel-cong 'yb_jumpInd (list (n 1) (a 2))) (ifq h (skel-cong 'linux_amd64_exit (list (n 1))) (new-cong n a))))))))))
		(theorem F yod_termR1At ((X class)) #"ws_isSet X -> ws_isSet (yod_termR1v X) -> sxb_ap yod_termR1 X = yod_termR1v X"
			(with-dummies (y) '(sxb_apFn yod_termR1vEq)))
		(theorem F yod_termR2At ((X class)) #"ws_isSet X -> ws_isSet (yod_termR2v X) -> sxb_ap yod_termR2 X = yod_termR2v X"
			(with-dummies (y) '(sxb_apFn yod_termR2vEq)))
		(theorem F yod_termCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (yod_termCv X D) -> sxb_ap yod_termC (ws_pr X D) = yod_termCv X D"
			(with-dummies (y d) '(sxb_apFn2 yod_termCvEq)))
		(theorem F yod_termCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (yod_termCv Y D)"
			(lets ((n '(La1i sxd_natvSet)) (o '(La1i yod_opSet)) (a '(La1i yod_argsSet)))
				`(exp ,(sets (skel-set 'yb_let (list n o 'anl)) (skel-set 'yb_do (list o 'anl)) (skel-set 'yb_branch (list n 'anl 'anr))
					(skel-set 'yb_jump (list n a)) (skel-set 'yb_jumpInd (list n a)) (skel-set 'linux_amd64_exit (list n))
					(skel-set 'yo_new (list n n n `(Lsyl sxd_from1Set ,a) n a))))))
		(theorem F yod_termCs ((y b c set)) #"ws_isSet (sxb_ap yod_termC (ws_pr y (ws_pr b c)))" (tree-cs 'yod_termCvSet 'yod_termCAt))
		(theorem F yod_termS ((i y b c set)) #"iterEdge i y sxr_OTerm -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap yod_termC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i yod_termCs)))
		(define term-cases
			'(((a b c) (k k m) oLet (3 . 2) nil)
				((a b) (k m) oDo (2 . 1) nil)
				((a b c) (k m m) oBranch (2 . 1) (3 . 2))
				((a b) (k k) oJump nil nil)
				((a b) (k k) oJumpInd nil nil)
				((a) (k) oExit nil nil)
				((a b c d e f) (k k k k k k) oNew nil nil)))
		(theorem F yod_termAt ((i y set) (bound a b c d e f set))
			#"iterEdge i y sxr_OTerm <-> E. a E. b E. c (sx_isNat a /\ (sx_isOOp b /\ (c es. i /\ y = sx_oLet a b c))) \/ E. a E. b (sx_isOOp a /\ (b es. i /\ y = sx_oDo a b)) \/ E. a E. b E. c (sx_isNat a /\ (b es. i /\ (c es. i /\ y = sx_oBranch a b c))) \/ E. a E. b (sx_isNat a /\ (sx_isList sxt_Nat b /\ y = sx_oJump a b)) \/ E. a E. b (sx_isNat a /\ (sx_isList sxt_Nat b /\ y = sx_oJumpInd a b)) \/ E. a (sx_isNat a /\ y = sx_oExit a) \/ E. a E. b E. c E. d E. e E. f (sx_isNat a /\ (sx_isNat b /\ (sx_isNat c /\ (sx_isList sxt_Nat d /\ (sx_isNat e /\ (sx_isList sxt_Nat f /\ y = sx_oNew a b c d e f))))))"
			(tree-at term-cases))
		(define term-g
			`((cases . ,term-cases) (vars a b c d e f) (at . yod_termAt) (at1 . yod_termR1At) (at2 . yod_termR2At)
				(r1 (oLet . 3) (oDo . 2) (oBranch . 2)) (r2 (oBranch . 3))
				(t1 . yod_termT1) (t2 . yod_termT2) (s . yod_termS) (nil . yod_termNil) (step . yod_termStep) (cat . yod_termCAt) (cvset . yod_termCvSet)
				(heads oLet oDo oBranch oJump oJumpInd oExit)))
		(theorem F yod_termT1 ((i y set) (bound a b c d e f x set))
			#"iterEdge i y sxr_OTerm -> ~ sx_head y = sym_Nil -> sxb_ap yod_termR1 y e. i \/ (ws_isSet (sxb_ap yod_termR1 y) /\ sx_head (sxb_ap yod_termR1 y) = sym_Nil)"
			(tree-hT term-g 1))
		(theorem F yod_termT2 ((i y set) (bound a b c d e f x set))
			#"iterEdge i y sxr_OTerm -> ~ sx_head y = sym_Nil -> sxb_ap yod_termR2 y e. i \/ (ws_isSet (sxb_ap yod_termR2 y) /\ sx_head (sxb_ap yod_termR2 y) = sym_Nil)"
			(tree-hT term-g 2))
		(theorem F yod_termNil () #"yod_term sx_Nil = mz" '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_Nil_set sxb_trZ))))
		(theorem F yod_termStep ((X class))
			#"sx_ind sxr_OTerm X -> ~ sx_head X = sym_Nil -> yod_term X = sxb_ap yod_termC (ws_pr X (ws_pr (yod_term (sxb_ap yod_termR1 X)) (yod_term (sxb_ap yod_termR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl term-g)))
		(define (setsOf . ps) (map (λ (p) `(Lsyl sx_indSet ,p)) ps))
		(define (oc j) `(Lsyl yod_opCong ,(sxd-arg j refl)))
		(define (as j) `(Lsyl yod_argsEq ,(sxd-arg j refl)))
		(theorem F pub yod_termLet ((X F K class)) #"sx_isNat X -> sx_isOOp F -> sx_isOTerm K -> yod_term (sx_oLet X F K) = yb_let (natv X) (yod_op F) (yod_term K)"
			`(exp @ exp ,(tree-eq term-g 'oLet '(sxn_syl3 sx_isOTerm_oLet anll anlr anr) `(sxn_syl3 sx_oLet_set ,@(setsOf 'anll 'anlr 'anr)) '(3 . anr) 'nil
				(skel-cong 'yb_let (list (nv 1) (oc 2) f1)))))
		(theorem F pub yod_termDo ((F K class)) #"sx_isOOp F -> sx_isOTerm K -> yod_term (sx_oDo F K) = yb_do (yod_op F) (yod_term K)"
			`(exp ,(tree-eq term-g 'oDo '(sylc sx_isOTerm_oDo anl anr) `(sylc sx_oDo_set ,@(setsOf 'anl 'anr)) '(2 . anr) 'nil
				(skel-cong 'yb_do (list (oc 1) f1)))))
		(theorem F pub yod_termBranch ((C K J class))
			#"sx_isNat C -> sx_isOTerm K -> sx_isOTerm J -> yod_term (sx_oBranch C K J) = yb_branch (natv C) (yod_term K) (yod_term J)"
			`(exp @ exp ,(tree-eq term-g 'oBranch '(sxn_syl3 sx_isOTerm_oBranch anll anlr anr) `(sxn_syl3 sx_oBranch_set ,@(setsOf 'anll 'anlr 'anr)) '(2 . anlr) '(3 . anr)
				(skel-cong 'yb_branch (list (nv 1) f1 s1)))))
		(define (term-jump K ty set ctor)
			`(exp ,(tree-eq term-g K `(sylc ,ty anl anr) `(sylc ,set ,@(setsOf 'anl 'anr)) 'nil 'nil (skel-cong ctor (list (nv 1) (as 2))))))
		(theorem F pub yod_termJump ((B A class)) #"sx_isNat B -> sx_isList sxt_Nat A -> yod_term (sx_oJump B A) = yb_jump (natv B) (yod_args A)"
			(term-jump 'oJump 'sx_isOTerm_oJump 'sx_oJump_set 'yb_jump))
		(theorem F pub yod_termJumpInd ((V A class)) #"sx_isNat V -> sx_isList sxt_Nat A -> yod_term (sx_oJumpInd V A) = yb_jumpInd (natv V) (yod_args A)"
			(term-jump 'oJumpInd 'sx_isOTerm_oJumpInd 'sx_oJumpInd_set 'yb_jumpInd))
		(theorem F pub yod_termExit ((C class)) #"sx_isNat C -> yod_term (sx_oExit C) = linux_amd64_exit (natv C)"
			(tree-eq term-g 'oExit 'sx_isOTerm_oExit '(Lsyl sx_oExit_set sx_indSet) 'nil 'nil (skel-cong 'linux_amd64_exit (list (nv 1)))))
		(define (syl* t ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,t) ps))
		(theorem F pub yod_termNew ((R B J A C D class))
			#"((sx_isNat R /\ sx_isNat B) /\ (sx_isNat J /\ sx_isList sxt_Nat A)) /\ (sx_isNat C /\ sx_isList sxt_Nat D) -> yod_term (sx_oNew R B J A C D) = yo_new (natv R) (natv B) (natv J) (sxd_from1 (yod_args A)) (natv C) (yod_args D)"
			(let ((ps '((Lsyl anl anll) (Lsyl anr anll) (Lsyl anl anlr) (Lsyl anr anlr) anrl anrr)))
				(tree-eq term-g 'oNew (syl* 'sx_isOTerm_oNew ps) (syl* 'sx_oNew_set (apply setsOf ps)) 'nil 'nil (new-cong nv as))))
		# OBlock to `pr S K`, the parameter types from position 1; a program to its blocks from 0
		(def F yod_block ((X class)) class #"pr (sxd_from1 (yod_ty (sx_arg1 X))) (yod_term (sx_arg2 X))")
		(theorem F pub yod_blockEq ((X Y class)) #"X = Y -> yod_block X = yod_block Y"
			`(sylc xPairEq (Lsyl sxd_from1Eq (Lsyl sxb_trEq ,(aq 1 'Lid))) (Lsyl sxb_trEq ,(aq 2 'Lid))))
		(theorem F pub yod_blockSet ((X class)) #"ws_isSet (yod_block X)" '(ax_mp sxd_trSet (ax_mp (ax_mp sxd_trSet sxd_from1Set) sxd_prSet)))
		(theorem F pub yod_blockBlock ((S K class)) #"yod_block (sx_oBlock S K) = pr (sxd_from1 (yod_ty S)) (yod_term K)"
			`(ax_mp tru (sylc xPairEq (Lsyl sxd_from1Eq (Lsyl sxb_trEq ,(sxd-arg 1 refl))) (Lsyl sxb_trEq ,(sxd-arg 2 refl)))))
		(def F yod_blockE ((dummy x set)) class #"sxb_fn x (yod_block x)")
		(def F yod_prog ((X class)) class #"sxb_lst sym_Nil yod_blockE sxd_consK mz X")
		(theorem F yod_blockEAt ((X class)) #"ws_isSet X -> sxb_ap yod_blockE X = yod_block X"
			(with-dummies (x) '(sylc (sxb_apFn yod_blockEq) Lid (La1i yod_blockSet))))
		(theorem F yod_blockEs ((bound a set)) #"ws_isSet (sxb_ap yod_blockE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom yod_blockEAt) (La1i yod_blockSet))))
		(theorem F pub yod_progNil () #"yod_prog sx_Nil = mz" '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub yod_progCons ((H L class))
			#"sx_isOBlock H -> sx_isList sxt_OBlock L -> yod_prog (sx_Cons H L) = sxd_cons (yod_block H) (yod_prog L)"
			(lst-cons 'yod_blockEAt '(La1i yod_blockSet) 'yod_blockEs '(Lsyl sx_isOBlock_el anl)))))
