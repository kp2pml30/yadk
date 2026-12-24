# The numbers of the blocks of a code: no 2 are the same
(define-library (frontend lisp push onlys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend object proof eval) equation)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push places) mp*)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push joins) F) frontend/lisp/push/joins:)
		(prefix (only (frontend lisp push splits) F) frontend/lisp/push/splits:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/onlys"))
		(import-unit F frontend/lisp/push/joins:F)
		(import-unit F frontend/lisp/push/splits:F)

		# -- The program P has each number once, and all from N on and below X
		(def F local lcqIn ((B N X class)) wff #"pNat B /\ (~ paLT B N /\ paLT B X)")
		(def F local lcqOne ((P N X class) (b w set)) wff #"pr b w e. P -> lcqIn b N X")
		(def F local lcqAll ((P N X class) (dummy b w set)) wff #"A. b A. w lcqOne P N X b w")
		(def F local lcqSame ((P class) (b x y set)) wff #"pr b x e. P /\ pr b y e. P -> x = y")
		(def F local lcqBlocks ((P N X class)) wff #"lpg_only P /\ lcqAll P N X")
		(theorem F lcqInC ((B C N X class)) #"B = C -> (lcqIn B N X <-> lcqIn C N X)" (proof (by congr)))
		(theorem F lcqOneC ((P N X class) (b w c v set)) #"b = c /\ w = v -> (lcqOne P N X b w <-> lcqOne P N X c v)" (proof (by congr)))
		(theorem F lcqSameC ((P class) (b x y c v z set)) #"b = c /\ (x = v /\ y = z) -> (lcqSame P b x y <-> lcqSame P c v z)" (proof (by congr)))
		(theorem F lcqAllAt ((P N X class) (b w set)) #"lcqAll P N X -> lcqOne P N X b w" (use-all '(b1 w1) '(b w) 'lcqOneC))
		(theorem F lcqOnlyAt ((P class) (b x y set)) #"lpg_only P -> lcqSame P b x y" (use-all '(b1 x1 y1) '(b x y) 'lcqSameC))
		(theorem F lcqBlocksC ((P Q N M X Y class)) #"P = Q /\ (N = M /\ X = Y) -> (lcqBlocks P N X <-> lcqBlocks Q M Y)" (proof (by congr)))
		(theorem F lcqNone ((N X class) (bound b w v set)) #"lcqBlocks mz N X"
			`(ax_mp tru (iand (!! iald b (!! iald w (!! iald v (exp (sylc absurd (La1i lnNot0) ,(fst 'anr))))))
				(!! iald b (!! iald w (exp (sylc absurd (La1i lnNot0) anr)))))))

		(theorem F lcqWider ((B N X M Y class)) #"((pNat N /\ pNat X) /\ (pNat M /\ pNat Y)) /\ ((~ paLT N M /\ ~ paLT Y X) /\ lcqIn B N X) -> ~ paLT B M /\ paLT B Y"
			(proof (by lia :cert (((0 1) (2 1)) ((3 1) (1 1))))))
		(def F local lcqInside ((N X M Y class)) wff #"((pNat N /\ pNat X) /\ (pNat M /\ pNat Y)) /\ (~ paLT N M /\ ~ paLT Y X)")
		(theorem F lcqInGrow ((B N X M Y class)) #"lcqInside N X M Y /\ lcqIn B N X -> lcqIn B M Y"
			`(iand ,(fst 'anr) (Lsyl lcqWider (iand ,(fst 'anl) (iand ,(snd 'anl) anr)))))
		(theorem F lcqGrow ((P N X M Y class) (bound b w set)) #"lcqInside N X M Y /\ lcqBlocks P N X -> lcqBlocks P M Y"
			`(iand ,(fst 'anr) (!! iald b (!! iald w (exp (Lsyl lcqInGrow (iand ,(fst 'anl) (Lmpd anr (Lsyl lcqAllAt ,(snd (snd 'anl)))))))))))

		# -- 1 block more, with a number below the others
		(define irrefl (λ (p) `(Lsyl ordIrrefl ,p)))
		(theorem F lcqSelf ((B class)) #"pNat B -> paLT B (ms B)" (proof (by lia)))
		(theorem F lcqAbove ((N B class)) #"(pNat N /\ pNat B) /\ ~ paLT B N -> ~ paLT (ms B) N" (proof (by lia :cert ((0 1)))))
		(theorem F lcqClash ((B C X class)) #"pNat B /\ (lcqIn C (ms B) X /\ C = B) -> mz = u1"
			`(sylc absurd ,(fst (snd (fst (snd 'Lid)))) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) (Lsyl lcqSelf anl))))
		(def F local lcqBelow ((N B X class)) wff #"(pNat N /\ (pNat B /\ pNat X)) /\ (~ paLT B N /\ paLT B X)")
		(define nats '(Lsyl anl anl))
		(theorem F lcqPut ((P N B X W class) (bound b x y set) (hb #"xSet B") (hw #"xSet W"))
			#"lcqBelow N B X /\ lcqBlocks P (ms B) X -> lcqBlocks (lt_add P (pr B W)) N X"
			(let* ((which (λ (p) `(Lsyl (bi1i (lnAddAt (xSetP xSetS xSetS))) ,p))) (is (λ (p) `(xInjD xSetS xSetS hb hw ,p)))
					(b-nat (λ (d) (downs d (fst (snd nats))))) (in (λ (d p) `(Lmpd ,p (Lsyl lcqAllAt ,(downs d (snd 'anr))))))
					(clash (λ (old new) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lcqClash (iand ,(b-nat 3) (iand ,(in 3 old) ,(fst (is new)))))))))
				`(iand
					(!! iald b (!! iald x (!! iald y (exp
						,(cases* (which (fst 'anr))
							(cases* (down (which (snd 'anr)))
								`(Lmpd (iand ,(down 'anr) anr) (Lsyl lcqOnlyAt ,(downs 3 (fst 'anr))))
								(clash (down 'anr) 'anr))
							(cases* (down (which (snd 'anr)))
								(clash 'anr (down 'anr))
								(tr (snd (is (down 'anr))) (sym (snd (is 'anr))))))))))
					(!! iald b (!! iald w1 (exp
						,(cases* (which 'anr)
							`(Lsyl lcqInGrow
								(iand
									,(downs 2 `(iand (iand (iand (Lsyl pSuccNat ,(fst (snd nats))) ,(snd (snd nats))) (iand ,(fst nats) ,(snd (snd nats))))
										(iand (Lsyl lcqAbove (iand (iand ,(fst nats) ,(fst (snd nats))) ,(fst (snd 'anl)))) ,(irrefl (snd (snd nats))))))
									,(in 2 'anr)))
							`(mpbird (Lsyl lcqInC ,(fst (is 'anr))) (iand ,(b-nat 2) ,(downs 2 (snd 'anl)))))))))))

		# -- The program R has the blocks of P, below M, and of Q, from M on
		(def F local lcqSubOne ((R P Q class) (x set)) wff #"x e. R -> x e. P \/ x e. Q")
		(def F local lcqSub ((R P Q class) (dummy x set)) wff #"A. x lcqSubOne R P Q x")
		(theorem F lcqSubOneC ((R P Q class) (x y set)) #"x = y -> (lcqSubOne R P Q x <-> lcqSubOne R P Q y)" (proof (by congr)))
		(theorem F lcqSubAt ((R P Q class) (x set)) #"lcqSub R P Q -> lcqSubOne R P Q x" (use-all '(x1) '(x) 'lcqSubOneC))
		(theorem F lcqSubPair ((R P Q class) (b w set)) #"lcqSub R P Q /\ pr b w e. R -> pr b w e. P \/ pr b w e. Q"
			`(!! opsUse x1 (La1i (xSetP xSetS xSetS))
				,(cases* `(Lmpd (Lmpd ,(down 'anr) (Lsyl xElL ,(sym 'anr))) (Lsyl lcqSubAt ,(down 'anl)))
					'(orld (Lmpd anr (Lsyl xElL (Lsyl anr anl))))
					'(orrd (Lmpd anr (Lsyl xElL (Lsyl anr anl)))))))
		(theorem F lcqSubSwap ((R P Q class) (bound x set)) #"lcqSub R P Q -> lcqSub R Q P"
			`(!! iald x (exp ,(cases* '(imp lcqSubAt) '(orrd anr) '(orld anr)))))
		(def F local lcqSteps ((N M X class)) wff #"((pNat N /\ pNat M) /\ pNat X) /\ (~ paLT M N /\ ~ paLT X M)")
		(theorem F lcqJoin ((R P Q N M X class) (bound b x y set))
			#"(lcqSub R P Q /\ lcqSteps N M X) /\ (lcqBlocks P N M /\ lcqBlocks Q M X) -> lcqBlocks R N X"
			(let* ((which (λ (p) `(Lsyl lcqSubPair (iand ,(down (fst 'anl)) ,p))))
					(p-in (λ (d p) `(Lmpd ,p (Lsyl lcqAllAt ,(downs d (snd (fst 'anr))))))) (q-in (λ (d p) `(Lmpd ,p (Lsyl lcqAllAt ,(downs d (snd (snd 'anr)))))))
					(same (λ (side) `(Lmpd (iand ,(down 'anr) anr) (Lsyl lcqOnlyAt ,(downs 3 (fst (side 'anr)))))))
					(clash (λ (p q) `(sylc absurd ,(fst (snd (q-in 3 q))) ,(snd (snd (p-in 3 p))))))
					(s (snd 'anl)) (n (fst (fst (fst s)))) (m (snd (fst (fst s)))) (x (snd (fst s))))
				`(iand
					(!! iald b (!! iald x (!! iald y (exp
						,(cases* (which (fst 'anr))
							(cases* (down (which (snd 'anr))) (same fst) (clash (down 'anr) 'anr))
							(cases* (down (which (snd 'anr))) (clash 'anr (down 'anr)) (same snd)))))))
					(!! iald b (!! iald w1 (exp
						,(cases* (which 'anr)
							`(Lsyl lcqInGrow (iand ,(downs 2 `(iand (iand (iand ,n ,m) (iand ,n ,x)) (iand ,(irrefl n) ,(snd (snd s))))) ,(p-in 2 'anr)))
							`(Lsyl lcqInGrow (iand ,(downs 2 `(iand (iand (iand ,m ,x) (iand ,n ,x)) (iand ,(fst (snd s)) ,(irrefl x)))) ,(q-in 2 'anr))))))))))

		# -- The blocks of 2 lists
		(define blocks-set (λ (p) `(Lsyl sx_indSet ,p)))
		(def F local lcqParts ((C B class)) wff #"sx_isList sxt_LBlock C -> lcqSub (lpd_prog (list_append B C)) (lpd_prog B) (lpd_prog C)")
		(theorem F lcqProgC ((B C class)) #"B = C -> lpd_prog B = lpd_prog C" (proof (by congr)))
		(theorem F lcqPartsC ((C A B class)) #"A = B -> (lcqParts C A <-> lcqParts C B)" (proof (by congr)))
		(theorem F lcqNilParts ((C class) (bound x set)) #"lcqParts C sx_Nil"
			`(!! iald x (exp (orrd (Lmpd anr (Lsyl xElR (Lsyl lcqProgC (Lsyl abs_appNilT ,(blocks-set 'anl)))))))))
		(theorem F lcqConsParts ((C H L class) (bound x set)) #"(sx_isLBlock H /\ sx_isList sxt_LBlock L) /\ lcqParts C L -> lcqParts C (sx_Cons H L)"
			(let* ((up2 (λ (p) (downs 2 p))) (h (up2 (fst 'anl))) (l (up2 (snd 'anl))) (c '(Lsyl anr anl)) (added '(lnAddAt xSetS))
					(eq
						(tr
							`(Lsyl lcqProgC (Lsyl abs_appCons
								(iand (Lsyl (ax_mp sxt_LBlockSized sx_isListSized) (sylc sx_isList_Cons (Lsyl sx_isLBlock_el ,h) ,l))
									(iand ,(blocks-set h) (iand ,(blocks-set l) ,(blocks-set c))))))
							`(sylc lpd_progCons ,h (Lmpd (La1i sxt_LBlockSized) (sylc list_appendTy ,l ,c)))))
					(back (λ (d p) `(orld (Lmpd (Lsyl (bi2i ,added) ,p) (Lsyl xElR ,(downs d (sym `(sylc lpd_progCons ,h ,l)))))))))
				`(exp (!! iald x (exp
					,(cases* `(Lsyl (bi1i ,added) (Lmpd anr (Lsyl xElR ,eq)))
						(cases* `(Lmpd anr (Lsyl lcqSubAt (Lmpd ,(downs 2 'anr) ,(downs 3 'anr))))
							(back 2 '(orld anr))
							'(orrd anr))
						(back 1 '(orrd anr))))))))
		(theorem F lcqPartsAll ((C B class)) #"sx_isList sxt_LBlock B -> lcqParts C B"
			`(Lsyl (!! sx_abE u v lcqPartsC)
				(!! sx_isListInd x l (ax_mp (!! lcqNilParts x1) (ax_mp sx_Nil_set (!! sx_abI u v lcqPartsC)))
					(exp (exp (sylc (!! sx_abI u v lcqPartsC) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
						(Lsyl (!! lcqConsParts x1)
							(iand (iand (Lsyl sx_isLBlock_elE (Lsyl sx_elOf ,(fst 'anl))) ,(snd 'anl)) (Lsyl (!! sx_abE u v lcqPartsC) (Lsyl sx_elOf anr))))))))))
		(def F local lcqLists ((B C class)) wff #"sx_isList sxt_LBlock B /\ sx_isList sxt_LBlock C")
		(define subset `(Lmpd ,(snd (fst 'anl)) (Lsyl lcqPartsAll ,(fst (fst 'anl)))))
		(theorem F lcqAppend ((B C N M X class))
			#"(lcqLists B C /\ lcqSteps N M X) /\ (lcqBlocks (lpd_prog B) N M /\ lcqBlocks (lpd_prog C) M X) -> lcqBlocks (lpd_prog (list_append B C)) N X"
			`(Lsyl (!! lcqJoin b x y) (iand (iand ,subset ,(snd 'anl)) anr)))
		(theorem F lcqAppendBack ((B C N M X class))
			#"(lcqLists B C /\ lcqSteps N M X) /\ (lcqBlocks (lpd_prog B) M X /\ lcqBlocks (lpd_prog C) N M) -> lcqBlocks (lpd_prog (list_append B C)) N X"
			`(Lsyl (!! lcqJoin b x y) (iand (iand (Lsyl (!! lcqSubSwap x) ,subset) ,(snd 'anl)) (iand ,(snd 'anr) ,(fst 'anr)))))
		(theorem F lcqCons ((H L N B X W class) (hb #"xSet B") (hw #"xSet W"))
			#"((sx_isLBlock H /\ sx_isList sxt_LBlock L) /\ lpd_block H = pr B W) /\ (lcqBelow N B X /\ lcqBlocks (lpd_prog L) (ms B) X) -> lcqBlocks (lpd_prog (sx_Cons H L)) N X"
			`(mpbird (Lsyl lcqBlocksC (iand ,(tr (mp* 'lpd_progCons (fst (fst 'anl)) (snd (fst 'anl))) `(Lsyl lnAddC (iand ,refl ,(snd 'anl)))) (iand ,refl ,refl)))
				(Lsyl (!! lcqPut b x y hb hw) anr)))

		# -- The blocks of a code, if it is one, are in the range
		(def F local lcqHas ((C N X class)) wff #"sx_head C = sym_lCode \/ sx_head C = sym_lLams -> lcqBlocks (lpd_prog (sx_arg2 C)) N X")
		(theorem F lcqHasC ((C D N M X Y class)) #"C = D /\ (N = M /\ X = Y) -> (lcqHas C N X <-> lcqHas D M Y)" (proof (by congr)))
		(theorem F lcqHasGrow ((C N X M Y class)) #"lcqInside N X M Y /\ lcqHas C N X -> lcqHas C M Y"
			`(exp (Lsyl (!! lcqGrow b w) (iand ,(fst 'anl) (Lmpd anr ,(snd 'anl))))))
		(define (has-same p) `(Lsyl lcqHasC (iand ,p (iand ,refl ,refl))))
		(define (blocks-same p) `(Lsyl lcqBlocksC (iand (Lsyl lcqProgC ,p) (iand ,refl ,refl))))
		(define of-node `(exp (mpbird ,(blocks-same '(La1i sx_arg2Node)) anl)))
		(theorem F lcqOfCode ((T B N X class)) #"lcqBlocks (lpd_prog B) N X -> lcqHas (sx_lCode T B) N X" of-node)
		(theorem F lcqOfLams ((T B N X class)) #"lcqBlocks (lpd_prog B) N X -> lcqHas (sx_lLams T B) N X" of-node)
		(theorem F lcqOfNil ((N X class)) #"lcqBlocks (lpd_prog sx_Nil) N X"
			`(ax_mp tru (mpbird (Lsyl lcqBlocksC (iand (La1i lpd_progNil) (iand ,refl ,refl))) (La1i (!! lcqNone b w v)))))
		(theorem F lcqEmpty ((T N X class)) #"lcqHas (sx_lCode T sx_Nil) N X" '(ax_mp lcqOfNil lcqOfCode))
		(theorem F lcqEmptyLams ((T N X class)) #"lcqHas (sx_lLams T sx_Nil) N X" '(ax_mp lcqOfNil lcqOfLams))
		(define (other a b p) `(sylc absurd (La1i ,(sx-sym-ne a b)) ,(tr (sym '(La1i sx_headNode)) p)))
		(theorem F lcqNotCode ((N X class)) #"lcqHas sx_lNone N X" (cases* 'Lid (other 'lNone 'lCode 'anr) (other 'lNone 'lLams 'anr)))
		(theorem F lcqHasIf ((p wff) (A B N X class)) #"(p -> lcqHas A N X) /\ (~ p -> lcqHas B N X) -> lcqHas (ws_if p A B) N X"
			(cases* '(La1i em)
				`(mpbird ,(has-same '(Lsyl ws_ifT anr)) (Lmpd anr ,(fst 'anl)))
				`(mpbird ,(has-same '(Lsyl ws_ifF anr)) (Lmpd anr ,(snd 'anl)))))
		(define typed-if
			(cases* '(La1i em)
				`(mpbird (Lsyl sx_indCong (Lsyl ws_ifT anr)) (Lmpd anr ,(fst 'anl)))
				`(mpbird (Lsyl sx_indCong (Lsyl ws_ifF anr)) (Lmpd anr ,(snd 'anl)))))
		(theorem F lcqTyIf ((p wff) (A B class)) #"(p -> sx_isLCode A) /\ (~ p -> sx_isLCode B) -> sx_isLCode (ws_if p A B)" typed-if)
		(theorem F lcqOptionIf ((p wff) (T A B class)) #"(p -> sx_isOption T A) /\ (~ p -> sx_isOption T B) -> sx_isOption T (ws_if p A B)" typed-if)

		# -- The makers of codes. The block of a maker is at B, the codes in it from there on, the 1st below M
		(define (when p) `(Lsyl lcqHasIf (iand (exp ,p) (exp (La1i lcqNotCode)))))
		(theorem F lcqLet ((F O C N X class)) #"lcqHas C N X -> lcqHas (lps_let F O C) N X" (when (when `(Lsyl lcqOfCode (Lmpd (orld anr) ,(up 2))))))
		(theorem F lcqCall ((L K N X class)) #"lcqHas (lps_call L K) N X" `(ax_mp tru ,(when '(La1i lcqEmpty))))
		(def F local lcqRoom ((A B M X class)) wff #"(pNat A /\ (pNat B /\ (pNat M /\ pNat X))) /\ ((~ paLT B A /\ ~ paLT M (ms B)) /\ (~ paLT X M /\ paLT B X))")
		(theorem F lcqRoomBelow ((A B M X class)) #"lcqRoom A B M X -> lcqBelow A B X"
			`(iand (iand ,(fst 'anl) (iand ,(fst (snd 'anl)) ,(snd (snd (snd 'anl))))) (iand ,(fst (fst 'anr)) ,(snd (snd 'anr)))))
		(theorem F lcqRoomSteps ((A B M X class)) #"lcqRoom A B M X -> lcqSteps (ms B) M X"
			`(iand (iand (iand (Lsyl pSuccNat ,(fst (snd 'anl))) ,(fst (snd (snd 'anl)))) ,(snd (snd (snd 'anl)))) (iand ,(snd (fst 'anr)) ,(fst (snd 'anr)))))
		(define head-c '(Lsyl anr anl))
		(define (c-in lemma) `(Lsyl ,lemma (iand ,(downs 2 (fst (fst 'Lid))) ,head-c)))
		(define (d-in lemma head) `(Lsyl ,lemma (iand ,(downs 2 (snd (fst 'Lid))) ,head)))
		(define (lists c d head) `(iand ,(snd (snd (c-in c))) ,(snd (snd (d-in d head)))))
		(define (c-has or) `(Lmpd (,or ,head-c) ,(downs 2 (fst (snd (snd 'Lid))))))
		(define (d-has or head) `(Lmpd (,or ,head) ,(downs 2 (snd (snd (snd 'Lid))))))
		(define (makes of append c c-or d d-or)
			(when (when `(Lsyl ,of (Lsyl ,append (iand (iand ,(lists c d 'anr) ,(downs 2 (fst (snd 'Lid)))) (iand ,(c-has c-or) ,(d-has d-or 'anr))))))))
		(theorem F lcqBranch ((X1 F C D N M X class))
			#"(sx_isLCode C /\ sx_isLCode D) /\ (lcqSteps N M X /\ (lcqHas C N M /\ lcqHas D M X)) -> lcqHas (lps_branch X1 F C D) N X"
			(makes 'lcqOfCode 'lcqAppend 'lpvCode 'orld 'lpvCode 'orld))
		(theorem F lcqGroup ((G F C D N M X class))
			#"(sx_isLCode C /\ sx_isLCode D) /\ (lcqSteps N M X /\ (lcqHas C N M /\ lcqHas D M X)) -> lcqHas (lps_group G F C D) N X"
			(makes 'lcqOfCode 'lcqAppend 'lpvLams 'orrd 'lpvCode 'orld))
		(theorem F lcqEnd ((B G F C N X class)) #"sx_isLCode C /\ (lcqSteps N N X /\ lcqHas C N X) -> lcqHas (lps_end B G F C) N X"
			`(Lsyl lcqHasIf
				(iand
					(exp ,(down `(Lsyl lcqGroup
						(iand (iand (La1i (ax_mp sx_isList_Nil (ax_mp sx_isList_Nil sx_isLCode_lLams))) anl)
							(iand ,(fst 'anr) (iand (La1i lcqEmptyLams) ,(snd 'anr)))))))
					(exp ,(down (snd 'anr))))))
		(define cont-set (tset '(5 . 0)))
		(define body-set `(xSetP (ax_mp (ax_mp sx_nilSet (ax_mp ,cont-set sxd_consSet)) (ax_mp ,(tset '(4 . 0)) sxd_consSet)) sxd_trSet))
		(define rest-set
			`(xSetP (ax_mp (ax_mp (ax_mp sxd_spSet (ax_mp ,cont-set sxd_consSet)) (ax_mp ,(tset '(4 . 0)) sxd_consSet)) (ax_mp ,(tset '(3 . 0)) sxd_consSet)) sxd_trSet))
		# the type of the block's number, and its room
		(define number (downs 2 (snd (snd (fst (snd 'Lid))))))
		(define room (downs 2 (fst (fst (snd 'Lid)))))
		# HEAD is what the maker asks of the head of the 2nd code
		(define (numbers of append block block-is set d d-or head)
			(when (when
				`(Lsyl ,of
					(Lsyl (lcqCons sxd_natvSet ,set)
						(iand
							(iand (iand ,block (Lmpd (La1i sxt_LBlockSized) (sylc list_appendTy ,(snd (snd (c-in 'lpvCode))) ,(snd (snd (d-in d head)))))) (La1i ,block-is))
							(iand (Lsyl lcqRoomBelow ,room)
								(Lsyl ,append (iand (iand ,(lists 'lpvCode d head) (Lsyl lcqRoomSteps ,room)) (iand ,(c-has 'orld) ,(d-has d-or head)))))))))))
		(define body (mp* 'sx_isLBlock_lbBody number (fst (snd (c-in 'lpvCode)))))
		(theorem F lcqThen ((G K F N L C D A M X class))
			#"(sx_isLCode C /\ sx_isLCode D) /\ ((lcqRoom A (natv N) M X /\ (sx_isList sxt_Nat L /\ sx_isNat N)) /\ (lcqHas C (ms (natv N)) M /\ lcqHas D M X)) -> lcqHas (lps_then G K F N L C D) A X"
			(numbers 'lcqOfCode 'lcqAppend (mp* 'sx_isLBlock_lbRest number (downs 2 (fst (snd (fst (snd 'Lid))))) (fst (snd (d-in 'lpvCode 'anr)))) 'lpd_blockRest rest-set
				'lpvCode 'orld 'anr))
		(theorem F lcqLam ((P N C D A M X class))
			#"(sx_isLCode C /\ sx_isLCode D) /\ ((lcqRoom A (natv N) M X /\ (T. /\ sx_isNat N)) /\ (lcqHas C (ms (natv N)) M /\ lcqHas D M X)) -> lcqHas (lps_lam P N C D) A X"
			(numbers 'lcqOfLams 'lcqAppend body 'lpd_blockBody body-set 'lpvLams 'orrd 'anr))
		(theorem F lcqJoined ((P N C D A M X class))
			#"(sx_isLCode C /\ sx_isLCode D) /\ ((lcqRoom A (natv N) M X /\ (T. /\ sx_isNat N)) /\ (lcqHas C (ms (natv N)) M /\ lcqHas D M X)) -> lcqHas (lps_joined P N C D) A X"
			(numbers 'lcqOfCode 'lcqAppend body 'lpd_blockBody body-set 'lpvCode 'orld (fst 'anr)))
		(theorem F lcqClosure ((G F N P C D A M X class))
			#"(sx_isLCode C /\ sx_isLCode D) /\ ((lcqRoom A (natv N) M X /\ (T. /\ sx_isNat N)) /\ (lcqHas C M X /\ lcqHas D (ms (natv N)) M)) -> lcqHas (lps_closure G F N P C D) A X"
			(numbers 'lcqOfCode 'lcqAppendBack body 'lpd_blockBody body-set 'lpvCode 'orld 'anr))

		# -- Sizes
		(theorem F lcqSizeC ((A B class)) #"A = B -> natv (lps_size A) = natv (lps_size B)" (proof (by congr)))
		(theorem F lcqSizePair ((D class)) #"sx_isLDatum D /\ sx_head D = sym_ldPair -> natv (lps_size D) = pAdd u2 (pAdd (natv (lps_size (sx_arg1 D))) (natv (lps_size (sx_arg2 D))))"
			(tr `(Lsyl lcqSizeC ,(fst 'lwsPair)) `(Lsyl ljPair ,(snd 'lwsPair))))
		(theorem F lcqSizeNil ((D class)) #"sx_isLDatum D /\ sx_head D = sym_ldNil -> natv (lps_size D) = u1"
			(tr `(Lsyl lcqSizeC (Lmpd anr ,(fst '(Lsyl lwnWholeAll anl)))) '(La1i ljNil)))

		# -- What is known of a smaller datum
		(def F local lcqTyped ((M D S G K F N class)) wff #"(sx_isLMode M /\ sx_isLDatum D) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N)))")
		(def F local lcqOf ((D M S G K F N class)) wff #"lcqTyped M D S G K F N -> lcqHas (lps_code M D S G K F N) (natv N) (pAdd (natv N) (natv (lps_size D)))")
		(def F local lcqGood ((D class) (dummy m s g k f n set)) wff #"A. m A. s A. g A. k A. f A. n lcqOf D m s g k f n")
		(theorem F lcqOfC ((D M S G K F N O T H L I J class)) #"M = O /\ (S = T /\ (G = H /\ (K = L /\ (F = I /\ N = J)))) -> (lcqOf D M S G K F N <-> lcqOf D O T H L I J)" (proof (by congr)))
		(theorem F lcqGoodC ((D E class)) #"D = E -> (lcqGood D <-> lcqGood E)" (proof (by congr)))
		(theorem F lcqGoodSet ((D class) (m s g k f n set)) #"lcqGood D -> lcqOf D m s g k f n" (use-all '(m1 s1 g1 k1 f1 n1) '(m s g k f n) 'lcqOfC))
		# of P, a proof of `lcqTyped`, each part
		(define (parts p)
			(let* ((r (snd (snd p)))) (list (fst (fst p)) (snd (fst p)) (fst (snd p)) (fst (fst r)) (snd (fst r)) (fst (snd r)) (snd (snd r)))))
		(theorem F lcqGoodAt ((D M S G K F N class)) #"lcqGood D -> lcqOf D M S G K F N"
			(let* ((t (parts 'anr)) (sets (map (λ (p) `(Lsyl sx_indSet ,p)) (cons (car t) (cddr t)))))
				`(exp ,(gets 0 (zip (λ (x p) (list x p)) '(m1 s1 g1 k1 f1 n1) sets)
					`(Lmpd ,(downs 6 'anr)
						(mpbid (Lsyl lcqOfC ,(let loop ((i 1)) (if (= i 6) (at 6 i) `(iand ,(at 6 i) ,(loop (+ i 1)))))) (Lsyl lcqGoodSet ,(downs 6 'anl))))))))
		(def F local lcqUnder ((E X class)) wff #"sx_isLDatum E /\ paLT (natv (lps_size E)) X -> lcqGood E")
		(def F local lcqSmall ((X class) (dummy e set)) wff #"A. e lcqUnder e X")
		(theorem F lcqUnderC ((E D X class)) #"E = D -> (lcqUnder E X <-> lcqUnder D X)" (proof (by congr)))
		(theorem F lcqSmallSet ((X class) (e set)) #"lcqSmall X -> lcqUnder e X" (use-all '(e1) '(e) 'lcqUnderC))
		(theorem F lcqSmallAt ((E X class)) #"lcqSmall X -> lcqUnder E X"
			`(exp ,(gets 0 `((e1 (Lsyl sx_indSet ,(fst 'anr)))) `(Lmpd ,(down 'anr) (mpbid (Lsyl lcqUnderC anr) (Lsyl lcqSmallSet ,(down 'anl)))))))
		(theorem F lcqLtC ((A B C D class)) #"A = B /\ C = D -> (paLT A C <-> paLT B D)" (proof (by congr)))

		# -- The walk over the equation of `lps_code`. What is known is a depth and a list of (FACT DEPTH . PROOF), a type is the fact (KIND TERM)
		(define (known facts x) (let ((f (assoc x (cdr facts)))) (and f (downs (- (car facts) (cadr f)) (cddr f)))))
		(define (learn facts w p)
			(if (eq? (car w) 'wa) (learn (learn facts (cadr w) (fst p)) (caddr w) (snd p)) (cons (car facts) (cons (ilist w (car facts) p) (cdr facts)))))
		(define (under facts w) (learn (cons (+ (car facts) 1) (cdr facts)) w 'anr))
		(define (is-head t s) (list 'wceq (list 'sx_head t) (list s)))
		(define frame-sized '(ax_mp sxt_NatSized sxt_ListSized))
		(theorem F lcqSomeTy ((T X class)) #"sx_isOption (sxt_List T) X /\ sx_head X = sym_Some -> sx_isList T (sx_arg1 X)" `(Lsyl sx_isList_elE ,(snd 'lpvSome)))
		# the type of the argument behind the head YES, by INV, whose cases are the constants NONE and the heads ONE with an argument
		(define (argument inv none one yes)
			(define (leaf s d)
				(define (no is) `(sylc absurd (La1i ,(sx-sym-ne s yes)) ,(tr (sym is) (downs d 'anr))))
				(cond ((eq? s yes) (snd 'anr)) ((memq s one) (no (fst 'anr))) (else (no (tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))))))
			(let loop ((l (reverse (append none one))) (d 1) (p `(Lsyl ,inv anl)))
				(cases* p (if (null? (cddr l)) (leaf (cadr l) d) (loop (cdr l) (+ d 1) 'anr)) (leaf (car l) d))))
		(define (way-argument yes) (argument 'sx_isLWayInv '(lyBad lyQuote lyIf lyLambda lyLetrec lySeq lyGroup) '(lyOperands lyNamed lyDefine) yes))
		(theorem F lcqOperands ((X class)) #"sx_isLWay X /\ sx_head X = sym_lyOperands -> sx_isList sxt_Nat (sx_arg1 X)" (way-argument 'lyOperands))
		(theorem F lcqNamedIn ((X class)) #"sx_isLWay X /\ sx_head X = sym_lyNamed -> sx_isBool (sx_arg1 X)" (way-argument 'lyNamed))
		(theorem F lcqDefineIn ((X class)) #"sx_isLWay X /\ sx_head X = sym_lyDefine -> sx_isBool (sx_arg1 X)" (way-argument 'lyDefine))
		(theorem F lcqFormsIn ((X class)) #"sx_isLMode X /\ sx_head X = sym_lmForms -> sx_isBool (sx_arg1 X)"
			(argument 'sx_isLModeInv '(lmExpr lmGroup) '(lmRest lmForms) 'lmForms))
		# the scope of the lambdas behind a definition, whose group is open or begins here
		(theorem F lcqScopeTy ((M D S class)) #"sx_isLMode M -> sx_isLDatum D -> lpn_isScope S -> sx_isOption (sxt_List (sxt_List (sxt_List sxt_Nat))) (lps_code__7 M D S)"
			(let ((some (λ (p) `(Lsyl sx_isOption_Some (Lsyl sx_isList_el ,p)))) (none (mp* 'lps_definedTy '(Lsyl anr anl) 'anr '(La1i sx_isList_Nil))))
				`(exp (exp (Lsyl lcqOptionIf
					(iand (exp ,(some (down 'anr)))
						(exp (Lsyl lcqOptionIf
							(iand
								(exp ,(some (mp* 'sx_isList_Cons `(Lsyl sx_isList_el (Lsyl lcqSomeTy (iand ,(downs 2 none) anr))) (downs 2 'anr))))
								(exp (La1i sx_isOption_None)))))))))))
		(theorem F lcqSymTy ((D class)) #"sx_isLDatum D /\ sx_head D = sym_ldSym -> sx_isList sxt_Nat (sx_arg1 D)" (snd `(Lmpd anr ,(snd (snd '(Lsyl lwnWholeAll anl))))))
		# the number that a term is written as, or #false
		(define (literal t)
			(case (car t)
				((sx_Z) 0)
				((sx_B0 sx_B1) (let ((n (literal (cadr t)))) (and n (+ (* 2 n) (if (eq? (car t) 'sx_B1) 1 0)))))
				(else #false)))
		# a head with the kind it has, its typing lemma and the kinds of its arguments
		(define typings
			'((nat_inc nat nat_incTy nat) (nat_add nat nat_addTy nat nat) (lps_size nat lps_sizeTy datum)
				(lps_saved names lps_savedTy names nat) (sx_lmExpr mode sx_isLMode_lmExpr) (sx_lmGroup mode sx_isLMode_lmGroup) (sx_lmForms mode sx_isLMode_lmForms bool)
				(sx_lmRest mode sx_isLMode_lmRest names) (sx_ldNil datum sx_isLDatum_ldNil) (sx_ldPair datum sx_isLDatum_ldPair datum datum) (sx_ldSym datum sx_isLDatum_ldSym names)
				(sx_True bool sx_isBool_True) (sx_False bool sx_isBool_False) (sx_lCount count sx_isLCount_lCount bool nat) (lps_count count lps_countTy datum)
				(lps_firsts datum lps_firstsTy datum) (lps_params datum lps_paramsTy datum) (lps_env nat lps_envTy bool nat nat) (lps_free nat lps_freeTy bool nat)
				(lps_code__7 some-scope lcqScopeTy mode datum scope) (lps_way way lps_wayTy mode datum) (lps_names some-frame lps_namesTy datum frame) (lps_simple some-op lps_simpleTy datum scope nat)
				(sx_ltReturn term sx_isLTerm_ltReturn nat nat) (sx_ltLet term sx_isLTerm_ltLet nat op term) (sx_ltApply term sx_isLTerm_ltApply nat names nat)
				(sx_loVar op sx_isLOp_loVar nat nat nat) (sx_lCode code sx_isLCode_lCode term blocks) (sx_lLams code sx_isLCode_lLams lams blocks)
				(lps_code code lps_codeTy mode datum scope nat nat nat nat) (lps_let code lps_letTy nat some-op code) (lps_then code lps_thenTy nat nat nat nat names code code)
				(lps_branch code lps_branchTy nat nat code code) (lps_lam code lps_lamTy count nat code code) (lps_group code lps_groupTy nat nat code code)
				(lps_joined code lps_joinedTy count nat code code) (lps_end code lps_endTy bool nat nat code) (lps_closure code lps_closureTy nat nat nat count code code) (lps_call code lps_callTy names nat)))
		# whether a definition is behind a group that is open, by its way
		(define way-in '(sx_arg1 (lps_way M (sx_arg1 D))))
		# that T is of KIND
		(define (type facts kind t)
			(define (go k x) (type facts k x))
			(define (listed el x l) (mp* 'sx_isList_Cons `(Lsyl ,(car el) ,(go (cdr el) x)) (go kind l)))
			(define h (if (pair? t) (car t) t))
			(cond
				((known facts (list kind t)) => self)
				((and (eq? kind 'nat) (literal t)) => (λ (n) `(La1i ,(sxb-isnat n))))
				((eq? h 'sx_Nil) '(La1i sx_isList_Nil))
				((eq? h 'sx_Cons)
					(listed (case kind ((names) '(sx_isNat_el . nat)) ((frame) '(sx_isList_el . names)) (else '(sx_isList_el . frame))) (cadr t) (caddr t)))
				((eq? h 'lps_code_h) (go kind `(lps_env ,way-in ,(cadddr t) ,(list-ref t 4))))
				((eq? h 'lps_code_x) (go kind `(lps_free ,way-in ,(cadddr t))))
				((eq? h 'list_append) (mp* 'list_appendTy (go kind (cadr t)) (go kind (caddr t)) '(La1i sxt_NatSized)))
				((eq? h 'list_len)
					(let ((way (eq? (car (cadr (cadr t))) 'lps_way)))
						(mp* 'list_lenTy (go (if way 'names 'frame) (cadr t)) `(La1i ,(if way 'sxt_NatSized frame-sized)))))
				((and (eq? h 'sx_arg1) (assq kind '((names (sym_lyOperands lcqOperands way) (sym_ldSym lcqSymTy datum)) (frame (sym_Some lcqSomeTy some-frame)) (scope (sym_Some lcqSomeTy some-scope))
							(bool (sym_lyNamed lcqNamedIn way) (sym_lyDefine lcqDefineIn way) (sym_lmForms lcqFormsIn mode)))))
					=> (λ (rows)
						(let* ((x (cadr t)) (row (find (λ (r) (known facts (is-head x (car r)))) (cdr rows))))
							(if row `(Lsyl ,(cadr row) (iand ,(go (caddr row) x) ,(known facts (is-head x (car row))))) (error "no head for " (list kind t))))))
				((and (memq h '(sx_arg1 sx_arg2)) (eq? kind 'datum))
					((if (eq? h 'sx_arg1) fst snd) (snd `(Lsyl lwsPair (iand ,(go 'datum (cadr t)) ,(known facts (is-head (cadr t) 'sym_ldPair)))))))
				((eq? h 'ws_if)
					`(Lsyl lcqTyIf (iand (exp ,(type (under facts (cadr t)) kind (caddr t))) (exp ,(type (under facts (list 'wn (cadr t))) kind (cadddr t))))))
				(else
					(let ((row (assq h typings)))
						(if (and row (eq? (cadr row) kind)) (apply mp* (cons (caddr row) (zip go (cdddr row) (cdr t)))) (error "no type for " (list kind t)))))))
		# the class that the number of T is, in sums of the sizes of data without a known head, and the proof
		(define (sum a b) (cons (list 'pAdd (car a) (car b)) `(Taddeqd ,(cdr a) ,(cdr b))))
		(define (via p s) (cons (car s) (tr p (cdr s))))
		(define two '(u2))
		(define (size facts d)
			(let ((has (λ (s) (known facts (is-head d s)))))
				(cond
					((has 'sym_ldPair) =>
						(λ (h) (via `(Lsyl lcqSizePair (iand ,(type facts 'datum d) ,h)) (sum (cons two refl) (sum (size facts (list 'sx_arg1 d)) (size facts (list 'sx_arg2 d)))))))
					((has 'sym_ldNil) => (λ (h) (cons '(u1) `(Lsyl lcqSizeNil (iand ,(type facts 'datum d) ,h)))))
					(else (cons `(natv (lps_size ,d)) refl)))))
		(define (value facts t)
			(define (ty x) (type facts 'nat x))
			(cond
				((symbol? t) (cons (list 'natv t) refl))
				((literal t) => (λ (n) (cons two (sxb-natv n))))
				((eq? (car t) 'nat_inc) (let ((v (value facts (cadr t)))) (cons (list 'ms (car v)) (tr `(Lsyl sxa_incV ,(ty (cadr t))) `(Lsyl Tsuceq ,(cdr v))))))
				((eq? (car t) 'nat_add) (via (mp* 'sxa_addV (ty (cadr t)) (ty (caddr t))) (sum (value facts (cadr t)) (value facts (caddr t)))))
				(else (size facts (cadr t)))))
		(define (nat-of facts v)
			(case (car v)
				((natv) `(Lsyl natvNat ,(type facts 'nat (cadr v)))) ((ms) `(Lsyl pSuccNat ,(nat-of facts (cadr v))))
				((pAdd) `(sylc pAddNat ,(nat-of facts (cadr v)) ,(nat-of facts (caddr v)))) ((u2) `(La1i ,(nat 2))) (else `(La1i ,(nat 1)))))
		# W of sums, by a lemma (LINEAR W) over names for the numbers in it, which `lemmas-of` puts out
		(define (atoms v l) (case (car v) ((natv) (if (member v l) l (append l (list v)))) ((u1 u2) l) (else (fold (λ (l x) (atoms x l)) l (cdr v)))))
		(define vars '(A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 B0 B1 B2 B3 B4 B5 B6 B7 B8 B9))
		(define (linear facts wrap a b)
			(let* ((l (atoms b (atoms a '()))) (names (zip cons l vars))
					(put (λ (v) (let loop ((v v)) (cond ((assoc v names) => cdr) (else (cons (car v) (map loop (cdr v)))))))))
				`(Lsyl (linear ,(foldr (λ (n r) (list 'wa (list 'pNat (cdr n)) r)) '(wtru) names) ,(wrap (put a) (put b)))
					,(foldr (λ (x r) `(iand ,(nat-of facts x) ,r)) '(La1i tru) l))))
		(define (less facts a b) (linear facts (λ (a b) (list 'paLT a b)) a b))
		(define (most facts a b) (linear facts (λ (a b) (list 'wn (list 'paLT b a))) a b))
		(define (lemma-name l) (string->symbol (str "lcqLinear" l)))
		(define (linears p l)
			(cond ((not (pair? p)) l) ((eq? (car p) 'linear) (if (member (cdr p) l) l (append l (list (cdr p))))) (else (linears (cdr p) (linears (car p) l)))))
		(define (index x l) (let loop ((l l) (i 0)) (if (equal? x (car l)) i (loop (cdr l) (+ i 1)))))
		(define (named p l) (cond ((not (pair? p)) p) ((eq? (car p) 'linear) (lemma-name (index (cdr p) l))) (else (cons (named (car p) l) (named (cdr p) l)))))
		(define (used w l) (cond ((pair? w) (used (cdr w) (used (car w) l))) ((and (memq w vars) (not (memq w l))) (cons w l)) (else l)))
		(define (class-of x) (list 'reg x 'class '()))
		(define (lemmas-of l)
			(map (λ (w) (list 'local (list 'theorem (lemma-name (index w l)) (map class-of (used w '())) '() (cons 'wi w)) '(:steps (by lia)))) l))

		# the least number of the blocks of a code, or #false for a code without blocks
		(define (lowest facts t)
			(case (car t)
				((lps_code) (car (value facts (last t #false)))) ((lps_let) (lowest facts (cadddr t))) ((lps_branch lps_group) (lowest facts (cadddr t)))
				((lps_then) (car (value facts (list-ref t 4)))) ((lps_lam lps_joined) (car (value facts (caddr t)))) ((lps_closure) (car (value facts (cadddr t)))) (else #false)))
		(define (inside facts a b x y)
			(let ((n (λ (v) (nat-of facts v)))) `(iand (iand (iand ,(n a) ,(n b)) (iand ,(n x) ,(n y))) (iand ,(most facts x a) ,(most facts b y)))))
		# what `lps_code` makes of a definition: REST is the code of the other forms, VALUE that of its value
		(define (definition rest value)
			(let ((e '(sx_arg1 (sx_arg2 (sx_arg2 (sx_arg1 D))))) (h `(lps_env ,way-in G F)) (x `(lps_free ,way-in F))
					(lit (λ (n) (let loop ((n n)) (if (= n 0) '(sx_Z) (list (if (odd? n) 'sx_B1 'sx_B0) (loop (quotient n 2))))))))
				`(lps_end ,way-in G F
					(lps_closure ,h ,x N (sx_lCount (sx_False) ,(lit 1)) ,rest
						(ws_if (wceq (lps_simple__p ,e) (sx_True))
							(lps_let (nat_inc ,x) (lps_simple ,e S ,h) (lps_call (sx_Cons ,x (sx_Cons (nat_inc ,x) (sx_Nil))) K))
							(lps_then ,h K (nat_inc ,x) (nat_inc N) (sx_Cons ,x (sx_Nil)) ,value (sx_lCode (sx_ltApply ,(lit 3) (sx_Cons (sx_Z) (sx_Nil)) ,(lit 2)) (sx_Nil))))))))
		# that the blocks of T are in LO .. HI
		(define (has facts t lo hi)
			(define (go x lo hi) (has facts x lo hi))
			(define (codes c d) `(iand ,(type facts 'code c) ,(type facts 'code d)))
			(define (joined lemma c d)
				(let ((m (or (lowest facts d) hi)) (n (λ (v) (nat-of facts v))))
					`(Lsyl ,lemma (iand ,(codes c d)
						(iand (iand (iand (iand ,(n lo) ,(n m)) ,(n hi)) (iand ,(most facts lo m) ,(most facts m hi))) (iand ,(go c lo m) ,(go d m hi)))))))
			# the block at N, LIST for its names, the lower and the higher code, and whether the lower is the 1st
			(define (numbered lemma n names c d first)
				(let* ((v (value facts n)) (b (car v)) (after (list 'ms b)) (low (if first c d)) (high (if first d c)) (m (or (lowest facts high) hi)) (nt (λ (v) (nat-of facts v)))
						(at-b (λ (p) `(mpbird (Lsyl lcqHasC (iand ,refl (iand (Lsyl Tsuceq ,(cdr v)) ,refl))) ,p)))
						(l (at-b (go low after m))) (h (go high m hi)))
					`(Lsyl ,lemma (iand ,(codes c d)
						(iand
							(iand
								(mpbird (Lsyl lcqRoomC ,(cdr v))
									(iand (iand ,(nt lo) (iand ,(nt b) (iand ,(nt m) ,(nt hi))))
										(iand (iand ,(most facts lo b) ,(most facts after m)) (iand ,(most facts m hi) ,(less facts b hi)))))
								(iand ,names ,(type facts 'nat n)))
							(iand ,(if first l h) ,(if first h l)))))))
			(define (arg i) (list-ref t i))
			(case (car t)
				((ws_if)
					`(Lsyl lcqHasIf (iand (exp ,(has (under facts (cadr t)) (caddr t) lo hi)) (exp ,(has (under facts (list 'wn (cadr t))) (cadddr t) lo hi)))))
				((sx_lNone) '(La1i lcqNotCode)) ((sx_lCode) '(La1i lcqEmpty)) ((sx_lLams) '(La1i lcqEmptyLams)) ((lps_call) '(La1i lcqCall))
				((lps_code)
					(let* ((d (caddr t)) (v (value facts (arg 7))) (s (size facts d)) (w (size facts 'D)) (to (sum v s)))
						`(Lsyl lcqHasGrow
							(iand ,(inside facts (car v) (car to) lo hi)
								(mpbid (Lsyl lcqHasC (iand ,refl (iand ,(cdr v) ,(cdr to))))
									(Lmpd
										,(let ((ty (λ (i k) (type facts k (arg i)))))
											`(iand (iand ,(ty 1 'mode) ,(ty 2 'datum)) (iand ,(ty 3 'scope) (iand (iand ,(ty 4 'nat) ,(ty 5 'nat)) (iand ,(ty 6 'nat) ,(ty 7 'nat))))))
										(Lsyl lcqGoodAt
											(Lmpd (iand ,(type facts 'datum d) (mpbird (Lsyl lcqLtC (iand ,(cdr s) ,(cdr w))) ,(less facts (car s) (car w))))
												(Lsyl lcqSmallAt ,(known facts '(small)))))))))))
				((lps_let) `(Lsyl lcqLet ,(go (arg 3) lo hi)))
				((lps_branch) (joined 'lcqBranch (arg 3) (arg 4)))
				((lps_group) (joined 'lcqGroup (arg 3) (arg 4)))
				((lps_then) (numbered 'lcqThen (arg 4) (type facts 'names (arg 5)) (arg 6) (arg 7) #true))
				((lps_lam) (numbered 'lcqLam (arg 2) '(La1i tru) (arg 3) (arg 4) #true))
				((lps_joined) (numbered 'lcqJoined (arg 2) '(La1i tru) (arg 3) (arg 4) #true))
				((lps_closure) (numbered 'lcqClosure (arg 3) '(La1i tru) (arg 5) (arg 6) #false))
				((lps_end)
					(let ((n (nat-of facts lo)))
						`(Lsyl lcqEnd (iand ,(type facts 'code (arg 4))
							(iand (iand (iand (iand ,n ,n) ,(nat-of facts hi)) (iand ,(most facts lo lo) ,(most facts lo hi))) ,(go (arg 4) lo hi))))))
				((lps_code__9) (go (definition (arg 8) (arg 9)) lo hi))
				(else (error "no maker " (car t)))))
		# the same after the heads of D are known, as the sizes are by them
		(define (walk facts t)
			(if (eq? (car t) 'ws_if)
				`(Lsyl lcqHasIf (iand (exp ,(walk (under facts (cadr t)) (caddr t))) (exp ,(walk (under facts (list 'wn (cadr t))) (cadddr t)))))
				(let ((hi (sum '((natv N) . (La1i mEqId)) (size facts 'D))))
					`(mpbird (Lsyl lcqHasC (iand ,refl (iand ,refl ,(cdr hi)))) ,(has facts t '(natv N) (car hi))))))
		(theorem F lcqRoomC ((A B C M X class)) #"B = C -> (lcqRoom A B M X <-> lcqRoom A C M X)" (proof (by congr)))

		# -- By the head of the datum
		(define (set-of x) (list 'ws_isSet x))
		(define (last-eq t) (if (eq? (car t) 'wi) (last-eq (caddr t)) (caddr t)))
		(define (right-of e) (last-eq (list-ref (cadr e) 4)))
		(define start
			(cons 1
				(append
					(zip (λ (k p) (ilist k 1 (down p))) '((mode M) (datum D) (scope S) (nat G) (nat K) (nat F) (nat N)) (parts 'anl))
					(list (ilist '(small) 1 (down 'anr))))))
		(define here '(wa (lcqTyped M D S G K F N) (lcqSmall (natv (lps_size D)))))
		# opened, each would evaluate its codes again wherever its body names them
		(define shut '(lps_code lps_code__9 lps_simple lps_let lps_then lps_branch lps_lam lps_group lps_joined lps_closure lps_end lps_call))
		(define (by-equation env name lemma w)
			(let* ((p (parts (fst 'anl)))
					(e (apply equation
							(ilist env
								(list name '(M D S G K F N) (append (map set-of '(M D S G K F N)) (list '(sx_sized D) w)) '(lps_code__rc_step (lps_code__rc_G) (ws_pr M (ws_pr D (ws_pr S (ws_pr G (ws_pr K (ws_pr F N))))))))
								shut)))
					(sets (map (λ (x) `(Lsyl sx_indSet ,x)) p)))
				(list e
					(list 'local (list 'theorem lemma (map class-of '(M D S G K F N)) '() `(wi (wa ,here ,w) (lcqHas (lps_code M D S G K F N) (natv N) (pAdd (natv N) (natv (lps_size D))))))
						`(mpbird
							,(has-same (tr (apply mp* (cons 'lps_code_eq sets)) (apply mp* (cons name (append sets (list `(Lsyl sx_isLDatumSized ,(cadr p)) 'anr))))))
							,(walk (learn start w 'anr) (right-of e)))))))
		(generate F (λ (env mutation)
			(let* ((pair (is-head 'D 'sym_ldPair)) (made (append (by-equation env 'lcqPairE 'lcqPairIs pair) (by-equation env 'lcqAtomE 'lcqAtomIs (list 'wn pair)))) (l (linears made '())))
				(append (lemmas-of l) (named made l)))))

		# -- All data, by their sizes
		(theorem F lcqGoodStep ((D class) (bound m s g k f n set)) #"lcqSmall (natv (lps_size D)) -> lcqGood D"
			`(!! iald m (!! iald s (!! iald g (!! iald k (!! iald f (!! iald n (exp
				,(cases* '(La1i em) '(Lsyl lcqPairIs (iand (iand (Lsyl anr anl) (Lsyl anl anl)) anr)) '(Lsyl lcqAtomIs (iand (iand (Lsyl anr anl) (Lsyl anl anl)) anr)))))))))))
		(theorem F lcqSmallC ((X Y class)) #"X = Y -> (lcqSmall X <-> lcqSmall Y)" (proof (by congr)))
		(theorem F lcqNarrow ((A B C class)) #"(pNat A /\ (pNat B /\ pNat C)) /\ (paLT A B /\ paLT B (ms C)) -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lcqSmallZero ((bound e set)) #"lcqSmall mz"
			'(!! ax_gen e (sylc absurd (Lsyl ordZeroLeast (Lsyl natvNat (Lsyl lps_sizeTy anl))) anr)))
		(theorem F lcqSmallMore ((X class) (bound d e set)) #"pNat X /\ lcqSmall X -> lcqSmall (ms X)"
			(let* ((size-nat (λ (p) `(Lsyl natvNat (Lsyl lps_sizeTy ,p)))))
				`(!! iald d (exp (Lsyl (!! lcqGoodStep m s g k f n)
					(!! iald e (exp
						(Lmpd
							(iand ,(fst 'anr)
								(Lsyl lcqNarrow (iand (iand ,(size-nat (fst 'anr)) (iand ,(down (size-nat (fst 'anr))) ,(downs 2 'anl))) (iand ,(snd 'anr) ,(down (snd 'anr))))))
							(Lsyl lcqSmallAt ,(downs 2 'anr))))))))))
		(theorem F lcqAllSmall ((X class)) #"pNat X -> lcqSmall X"
			'(!! interpInd x y lcqSmallC lcqSmallC lcqSmallC lcqSmallC (!! lcqSmallZero e) (exp (!! lcqSmallMore d e))))
		(def F local lcqCodeOf ((C B class)) wff #"(sx_head C = sym_lCode \/ sx_head C = sym_lLams) /\ sx_arg2 C = B")
		(theorem F lcqCodeIs ((C T B class)) #"C = sx_lCode T B \/ C = sx_lLams T B -> lcqCodeOf C B"
			(let ((head (tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))) (arg (tr '(Lsyl sxx_arg2Eq anr) '(La1i sx_arg2Node))))
				(cases* 'Lid `(iand (orld ,head) ,arg) `(iand (orrd ,head) ,arg))))
		(theorem F pub lcq_only ((M D S G K F N T B class))
			#"(sx_isLMode M /\ sx_isLDatum D) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N))) -> lps_code M D S G K F N = sx_lCode T B \/ lps_code M D S G K F N = sx_lLams T B -> lpg_only (lpd_prog B) /\ lpc_within (lpd_prog B) D N"
			(let ((small `(Lsyl lcqAllSmall (Lsyl natvNat (Lsyl lps_sizeTy ,(snd (fst 'anl)))))))
				`(exp (mpbid ,(blocks-same (snd '(Lsyl lcqCodeIs anr)))
					(Lmpd ,(fst '(Lsyl lcqCodeIs anr)) (Lmpd anl (Lsyl lcqGoodAt (Lsyl (!! lcqGoodStep m s g k f n) ,small))))))))))
