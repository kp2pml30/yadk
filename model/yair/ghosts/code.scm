(define-library (model yair ghosts code)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat)
		(only (model yair bottom access) el el-ex el-and el-or leaf ex inj pS ne)
		(prefix (only (model yair ghosts memory) F) model/yair/ghosts/memory:)
		(prefix (only (logic sep safe) F) logic/sep/safe:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/code"))
		(import-unit F model/yair/ghosts/memory:F)
		(import-unit F logic/sep/safe:F)
		(def F yg_go ((P L class) (dummy s t e set)) class #"relationClass s t (E. e pr s (pr e t) e. yb_step P L)")
		(def F yg_bad ((P L class) (dummy s set)) class #"{s | run_ub (yb_step P L) s}")
		(def F yg_safe ((P L class) (n set) (M G K class) (dummy s set)) wff
			#"A. s (s = yb_state M G K -> sp_safe (yg_go P L) (yg_bad P L) n s)")
		(def F yg_ok ((P L class) (n set) (Q G K class) (dummy m h set)) wff
			#"A. m A. h ((yg_mem m /\ yg_in m h) /\ h ec. Q -> yg_safe P L n m G K)")
		(def F yg_code ((P L class) (n set) (S W Q class) (dummy j g h m k set)) wff
			#"E. k yb_blockAt P L S W k /\ A. j A. g A. h A. m A. k ((j es. n /\ yb_blockAt P L S W k) /\ ((yg_env g /\ yb_types g = S) /\ pr g h e. Q) -> yg_mem m /\ yg_in m h -> yg_safe P L j m g k)")
		(theorem F yg_okAt ((P L Q G K class) (n set) (bound m h set))
			#"yg_ok P L n Q G K -> (yg_mem m /\ yg_in m h) /\ h ec. Q -> yg_safe P L n m G K" '(Lsyl (!! eal h) (!! eal m)))
		(theorem F pub yg_okLe ((P L Q R G K class) (n set)) #"sp_le R Q -> yg_ok P L n Q G K -> yg_ok P L n R G K"
			'(exp (!! iald m (!! iald h (exp (Lmpd (iand (Lsyl anl anr) (sylc (!! sp_leAt h) (Lsyl anl anl) (Lsyl anr anr))) (Lsyl (!! yg_okAt m h) (Lsyl anr anl))))))))
		(define V 'yg_setS)
		(define (n k) (list 'yg_setN (bkM-nat k)))
		# The step of an indirect jump
		(theorem F yg_jiI ((c a c1 a1 set)) #"yb_jumpInd c a = yb_jumpInd c1 a1 -> c = c1 /\ a = a1"
			(inj V V V V (snd (inj (n 9) (pS V V) (n 9) (pS V V) 'Lid))))
		(theorem F yg_jiC ((P L M G R J W C A C2 A2 class))
			#"C = C2 /\ A = A2 -> ((yb_argsOk G A /\ R = yb_state M (yb_args G A) J) /\ (yb_at G C (yb_code (yb_types (yb_args G A))) W /\ yb_blockAt P L (yb_types (yb_args G A)) W J) <-> (yb_argsOk G A2 /\ R = yb_state M (yb_args G A2) J) /\ (yb_at G C2 (yb_code (yb_types (yb_args G A2))) W /\ yb_blockAt P L (yb_types (yb_args G A2)) W J))"
			(proof (by congr)))
		(theorem F yg_jiE ((P L class) (m g k c a e r set) (bound j w set))
			#"k = yb_jumpInd c a /\ yg_body P L m g k e r -> E. j E. w ((yb_argsOk g a /\ r = yb_state m (yb_args g a) j) /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j))"
			(lets
				((no (λ (d tag) (leaf `(yg_tag ,(n 9) ,(n tag) ,(ne 9 tag) ,(fst (up d)) ,(fst 'anr)))))
					# a case with another tag, its names taken for no goal that has them
					(dis (λ (names k) (list 'syl6 '(ax_mp tru (Lcom12 absurd)) (el-ex names k)))))
				(el 'anr (el-or
					(dis '(x1 f1 j v1 n1) (el-and (el-or (no 2 5) (no 2 6))))
					(dis '(c1 w) (no 1 4))
					(el-and (el-or
						(dis '(c1 i1 j) (no 2 7))
						(el-ex '(a1) (list 'Lcom12 (list '!! 'eximd 'j (list 'Lcom12 (el-and (el-or
							(dis '(b1) (no 3 8))
							(el-ex '(c1) (list 'Lcom12 (list '!! 'eximd 'w (list 'exp
								`(mpbird (Lsyl yg_jiC (Lsyl yg_jiI (mEqTrd (opsSym ,(fst (up 3))) ,(fst 'anr)))) (iand ,(at 3 2) ,(snd 'anr)))))))))))))))))))
		(theorem F yg_jiStep ((P L class) (bound m g k c a e r j w set))
			#"((k = yb_jumpInd c a /\ e = mz) /\ (yb_argsOk g a /\ r = yb_state m (yb_args g a) j)) /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j) -> yg_body P L m g k e r"
			(with-dummies (x f v n i b)
				`(orrd (iand (Lsyl anr anll) (orrd ,(ex '(a j) `(iand anlr (orrd ,(ex '(c w) '(iand (Lsyl anl anll) anr))))))))))
		# The arguments of a jump are an environment
		(theorem F yg_argC ((I J U V G A class) (bound x set))
			#"I = J /\ U = V -> (E. x (pr I x e. A /\ pr x U e. G) <-> E. x (pr J x e. A /\ pr x V e. G))" (proof (by congr)))
		(theorem F yg_argAt ((G A class) (i v set) (bound x set)) #"pr i v e. yb_args G A <-> E. x (pr i x e. A /\ pr x v e. G)"
			'(bitr (bicom yg_edge) (!! relationAt i1 v1 (exp (Lsyl (!! yg_argC x) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F yg_okOne ((G A class) (bound i x y set)) #"yb_argsOk G A -> pr i x e. A -> pr i y e. A -> x = y"
			(named '(Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal i) anr)))))
		(theorem F yg_argsOne ((G A class) (bound i v w set))
			#"(yg_env G /\ yb_argsOk G A) /\ (pr i v e. yb_args G A /\ pr i w e. yb_args G A) -> v = w"
			(uses '(x) '(Lsyl (bi1i (!! yg_argAt x)) anrl) (uses '(y) '(Lsyl (bi1i (!! yg_argAt y)) (Lsyl anrr anl))
				'(Lmpd (sylc yg_elL (Lsyl yg_prEq1 (opsSym
							(Lmpd (Lsyl anl anr) (Lmpd (Lsyl anl anlr) (Lsyl (!! yg_okOne i x y) (Lsyl anr (Lsyl anl anll))))))) (Lsyl anr anr))
					(Lmpd (Lsyl anr anlr) (Lsyl yg_envAt (Lsyl anl (Lsyl anl anll))))))))
		(theorem F yg_one ((bound y x z w set) (G (wff y)) (p (wff y z)) (q (wff y w)) (hc #"w =s z -> (q <-> p)") (hu #"(G /\ q) /\ p -> z =s w"))
			#"G -> E. x A. z (p -> z =s x)"
			'(Lmpd (La1i em) (eord
				(Lcom12 (!! eex w (Lcom12 (exp (!! put x (exp (!! iald z (exp (mpbird (Lsyl eqeq2 anll) (Lsyl hu (iand anlr anr)))))))))))
				(La1i (! put x y _ _ (La1i (!! iald z (Lsyl absurd (Lsyl (!! get w (bi1d (noteqd hc))) (bi2i alnex))))))))))
		(def F local yg_arg ((G class) (y z set) (dummy i x v set)) wff #"E. i E. x E. v ((y = pr i x /\ z = pr i v) /\ pr x v e. G)")
		(theorem F yg_argI ((G class) (bound y z i x v set)) #"(y = pr i x /\ z = pr i v) /\ pr x v e. G -> yg_arg G y z" (ex '(i x v) 'Lid))
		(theorem F yg_argE ((G class) (y z set) (bound i x v set)) #"yg_arg G y z -> E. i E. x E. v ((y = pr i x /\ z = pr i v) /\ pr x v e. G)" 'Lid)
		(theorem F yg_argZ ((G class) (y z w set)) #"w =s z -> (yg_arg G y w <-> yg_arg G y z)"
			(named '(!! exeqd i (!! exeqd x (!! exeqd v (aneq1d (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))))
		(theorem F yg_argU ((G class) (bound y z w set)) #"(yg_env G /\ yg_arg G y w) /\ yg_arg G y z -> z =s w"
			(uses '(i x v) '(Lsyl (!! yg_argE i x v) anr) (uses '(j u t) '(Lsyl (!! yg_argE j u t) (Lsyl anr anll))
				'(Lmpd (Lsyl yg_prInj (mEqTrd (opsSym (Lsyl anll anlr)) (Lsyl anll anr))) (exp (Lsyl (bi1i mSetEq)
					(mEqTrd (Lsyl anlr anllr) (mEqTrd (sylc yg_prEq (Lsyl anl anr)
						(Lmpd (sylc yg_elL (Lsyl yg_prEq1 (opsSym (Lsyl anr anr))) (Lsyl anr anlr)) (Lmpd (Lsyl anr anllr) (Lsyl yg_envAt (Lsyl anll an3l)))))
						(opsSym (Lsyl anlr anlr))))))))))
		(def F local yg_isArgs ((G class) (a k set) (dummy z y set)) wff #"A. z (z es. k <-> E. y (y es. a /\ yg_arg G y z))")
		(theorem F yg_isArgsAt ((G class) (a k set) (bound z y set)) #"yg_isArgs G a k -> (z es. k <-> E. y (y es. a /\ yg_arg G y z))" '(!! eal z))
		(theorem F yg_isArgsSet ((G class) (a set) (bound k set)) #"yg_env G -> E. k yg_isArgs G a k"
			'(Lsyl (! ax_rep k y z a (yg_arg G y z)) (!! iald y (!! yg_one y k z w yg_argZ (!! yg_argU y z w)))))
		(theorem F yg_argsMem1 ((G class) (a set) (bound y z set)) #"y es. a /\ yg_arg G y z -> z ec. yb_args G a"
			(uses '(i x v) '(Lsyl (!! yg_argE i x v) anr)
				'(Lsyl (bi2i relationBit) (Lsyl (!! iex i) (Lsyl (!! iex v) (iand (Lsyl (bi2i yg_op) (Lsyl anlr anr))
					(Lsyl (!! iex x) (iand (Lsyl (!! yg_elI y) (iand (Lsyl anll anr) anll)) (Lsyl anr anr)))))))))
		(theorem F yg_argsMem2 ((G class) (a set) (bound y z set)) #"z ec. yb_args G a -> E. y (y es. a /\ yg_arg G y z)"
			'(Lsyl (!! eex i (!! eex v (imp (Lcom12 (!! eex x (Lcom12 (exp (Lmpd (Lsyl (!! yg_elE y) anrl) (!! eximd y (exp
				(iand (Lsyl anr anr) (Lsyl (!! yg_argI y z i x v) (iand (iand (Lsyl anl anr) (Lsyl (bi1i yg_op) anll)) (Lsyl anrr anl))))))))))))))
				(bi1i relationBit)))
		(theorem F yg_argsSet ((G class) (a set)) #"yg_env G -> yg_set (yb_args G a)"
			(named '(Lmpd (!! yg_isArgsSet k) (!! eximd k (exp (!! iald z (bitrd (La1i mMember) (bitrd (Lsyl (!! yg_isArgsAt z y) anr)
				(La1i (ibii (!! eex y (!! yg_argsMem1 y z)) (!! yg_argsMem2 y z)))))))))))
		(theorem F yg_envArgs ((G class) (a set)) #"yg_env G /\ yb_argsOk G a -> yg_env (yb_args G a)"
			(named '(iand (Lsyl yg_argsSet anl) (!! iald i (!! iald v (!! iald w (exp (exp (Lsyl (!! yg_argsOne i v w) (iand anll (iand anlr anr)))))))))))
		# The state <M, <G, jumpInd C A>> has a step, and each goes to a body of the block
		(def F local yg_J ((G C A W class)) wff #"(yg_env G /\ yb_argsOk G A) /\ yb_at G C (yb_code (yb_types (yb_args G A))) W")
		(def F local yg_to ((P L M G A W class) (t set) (dummy j set)) wff
			#"E. j (t = yb_state M (yb_args G A) j /\ yb_blockAt P L (yb_types (yb_args G A)) W j)")
		(theorem F yg_goC ((S E T S2 T2 R class)) #"S = S2 /\ T = T2 -> (pr S (pr E T) e. R <-> pr S2 (pr E T2) e. R)" (proof (by congr)))
		(theorem F yg_goE ((P L class) (s t set) (bound e set)) #"iterEdge s t (yg_go P L) -> E. e pr s (pr e t) e. yb_step P L"
			'(bi1i (!! relationAt x y (exp (!! exeqd e (Lsyl yg_goC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))))))
		(theorem F yg_badE ((P L class) (s set) (bound p set)) #"s ec. yg_bad P L -> ~ E. p pr s p e. yb_step P L"
			'(Lsyl anr (bi1i (!! mBeta x (aneqd (noteqd (Lsyl Teqeq1 (bi2i mSetEq))) (noteqd (!! exeqd p (Lsyl yg_elC (Lsyl yg_prEq1 (bi2i mSetEq))))))))))
		(theorem F yg_someP ((S X R class) (bound p set) (h #"yg_set X")) #"pr S X e. R -> E. p pr S p e. R"
			'(!! opsUse q (La1i h) (!! put p (exp (sylc yg_elL (Lsyl yg_prEq2 (mEqTrd (opsSym (Lsyl anr anr)) (opsSym (Lsyl (bi2i mSetEq) anl)))) (Lsyl anl anr))))))
		(theorem F yg_blockC ((P L S W J W2 class)) #"W = W2 -> (yb_blockAt P L S W J <-> yb_blockAt P L S W2 J)" (proof (by congr)))
		(theorem F yg_jiNext ((P L class) (bound m g c a w s t set))
			#"(yg_J g c a w /\ s = yb_state m g (yb_jumpInd c a)) /\ iterEdge s t (yg_go P L) -> yg_to P L m g a w t"
			(uses '(k) `(La1i ,(pS (n 9) V V)) (uses '(e) '(Lsyl (!! yg_goE e) anlr) (uses '(p) `(La1i ,(pS V V))
				(uses '(d r) `(Lsyl (!! yg_stepE d r) (sylc yg_elL (sylc yg_prEq
						(mEqTrd ,(snd (fst (up 3))) (Lsyl yg_prEq2 (Lsyl yg_prEq2 (opsSym ,(at 3 1))))) (opsSym ,(at 3 3))) ,(at 3 2)))
					(uses '(j v) `(Lsyl (!! yg_jiE j v) (iand ,(at 4 1) ,(snd (at 4 4))))
						`(Lsyl (!! iex j) (iand
							(mEqTrd ,(snd (inj V V V V `(mEqTrd (opsSym ,(at 5 3)) ,(fst (at 5 4))))) ,(snd (fst (at 5 5))))
							(mpbird (Lsyl yg_blockC (Lsyl yg_envU (iand ,(fst (fst (fst (fst (up 5))))) (iand ,(snd (fst (fst (up 5)))) ,(fst (snd (at 5 5)))))))
								,(snd (snd (at 5 5))))))))))))
		(theorem F yg_jiGood ((P L class) (bound m g c a w s j set))
			#"(yg_J g c a w /\ s = yb_state m g (yb_jumpInd c a)) /\ yb_blockAt P L (yb_types (yb_args g a)) w j -> ~ s ec. yg_bad P L"
			(let ((has
					(uses '(k) `(La1i ,(pS (n 9) V V)) (uses '(e) `(La1i ,(n 0)) (uses '(r) '(La1i (ax_mp (ax_mp yg_setS yg_prSet) yg_prSet))
						`(Lsyl (yg_someP ,(pS V V)) (sylc yg_elL
							(Lsyl yg_prEq1 (opsSym (mEqTrd ,(snd (fst (up 3))) (Lsyl yg_prEq2 (Lsyl yg_prEq2 (opsSym ,(at 3 1)))))))
							(Lsyl (!! yg_stepI m g k e r) (Lsyl (!! yg_jiStep m g k c a e r j w)
								(iand (iand (iand ,(at 3 1) ,(at 3 2)) (iand ,(snd (fst (fst (fst (up 3))))) ,(at 3 3)))
									(iand ,(snd (fst (fst (up 3)))) ,(snd (up 3)))))))))))))
				`(Lmpd ,has (con2d (La1i (!! yg_badE p))))))
		(theorem F yg_codeSome ((P L S W Q class) (n set) (bound k set)) #"yg_code P L n S W Q -> E. k yb_blockAt P L S W k" (named 'anl))
		(theorem F yg_codeAt ((P L S W Q class) (n set) (bound j g h m k set))
			#"yg_code P L n S W Q -> (j es. n /\ yb_blockAt P L S W k) /\ ((yg_env g /\ yb_types g = S) /\ pr g h e. Q) -> yg_mem m /\ yg_in m h -> yg_safe P L j m g k"
			(named '(Lsyl (!! eal k) (Lsyl (!! eal m) (Lsyl (!! eal h) (Lsyl (!! eal g) (Lsyl (!! eal j) anr)))))))
		(theorem F yg_safeAt ((P L M G K class) (n set) (bound t set))
			#"yg_safe P L n M G K -> t = yb_state M G K -> sp_safe (yg_go P L) (yg_bad P L) n t" '(!! eal t))
		(theorem F yg_typesC ((G H class)) #"G = H -> yb_types G = yb_types H" (proof (by congr)))
		(theorem F yg_toE ((P L M G A W class) (t set) (bound j set))
			#"yg_to P L M G A W t -> E. j (t = yb_state M (yb_args G A) j /\ yb_blockAt P L (yb_types (yb_args G A)) W j)" 'Lid)
		# The jump by the contract `Q` of the code, with 1 step less
		(theorem F yg_jiTo ((P L Q class) (bound n m g a w u h t set))
			#"(zSucc n m /\ (yg_env g /\ yb_argsOk g a)) /\ ((yg_code P L m (yb_types (yb_args g a)) w Q /\ pr (yb_args g a) h e. Q) /\ (yg_mem u /\ yg_in u h)) -> yg_to P L u g a w t -> sp_safe (yg_go P L) (yg_bad P L) n t"
			`(exp ,(uses '(j) '(Lsyl (!! yg_toE j) anr) (uses '(b) '(Lsyl yg_envIs (Lsyl yg_envArgs (Lsyl anr (Lsyl anl anll))))
				`(Lmpd (mEqTrd ,(fst (at 3 2)) (Lsyl yg_prEq2 (Lsyl yg_prEq1 (opsSym ,(at 3 3)))))
					(Lsyl (!! yg_safeAt t) (Lmpd ,(snd (snd (up 3))) (sylc (!! yg_codeAt n b h u j) ,(fst (fst (snd (up 3)))) (iand
						(iand (mpbird (Lsyl succMember ,(fst (fst (up 3)))) (La1i (orr (ax_mp eqid Lid)))) ,(snd (at 3 2)))
						(iand (iand (mpbird (Lsyl yg_envC ,(at 3 3)) (Lsyl yg_envArgs ,(snd (fst (up 3))))) (Lsyl yg_typesC ,(at 3 3)))
							(sylc yg_elL (Lsyl yg_prEq1 (opsSym ,(at 3 3))) ,(snd (fst (snd (up 3)))))))))))))))
		(theorem F yg_jiRun ((P L Q class) (bound n m g c a w u h set))
			#"((finiteNat n /\ zSucc n m) /\ yg_J g c a w) /\ ((yg_code P L m (yb_types (yb_args g a)) w Q /\ pr (yb_args g a) h e. Q) /\ (yg_mem u /\ yg_in u h)) -> yg_safe P L m u g (yb_jumpInd c a)"
			`(!! iald s (exp (Lsyl (!! sp_safeStep n m t) (iand ,(fst (fst (up 1))) (iand
				,(uses '(j) `(Lsyl (!! yg_codeSome j) ,(fst (fst (snd (up 1)))))
					`(Lsyl (!! yg_jiGood u g c a w s j) (iand (iand ,(snd (fst (up 2))) ,(at 2 1)) anr)))
				(!! iald t (exp (Lmpd (Lsyl (!! yg_jiNext u g c a w s t) (iand (iand ,(snd (fst (up 2))) ,(at 2 1)) anr))
					(Lsyl (!! yg_jiTo n m g a w u h t) (iand (iand ,(snd (fst (fst (up 2)))) ,(fst (snd (fst (up 2))))) ,(snd (up 2)))))))))))))
		(def F local yg_jiP ((P L class) (n m set) (Q R G C A W class) (dummy h set)) wff
			#"((finiteNat n /\ zSucc n m) /\ yg_J G C A W) /\ (yg_code P L m (yb_types (yb_args G A)) W Q /\ A. h (h ec. R -> pr (yb_args G A) h e. Q))")
		(theorem F yg_jiPC ((P L class) (n m set) (Q R G C A W G2 C2 A2 W2 class))
			#"(G = G2 /\ C = C2) /\ (A = A2 /\ W = W2) -> (yg_jiP P L n m Q R G C A W <-> yg_jiP P L n m Q R G2 C2 A2 W2)" (proof (by congr)))
		(theorem F yg_jiOkC ((P L class) (m set) (R G C A W G2 C2 A2 W2 class))
			#"(G = G2 /\ C = C2) /\ (A = A2 /\ W = W2) -> (yg_ok P L m R G (yb_jumpInd C A) <-> yg_ok P L m R G2 (yb_jumpInd C2 A2))" (proof (by congr)))
		(theorem F yg_jiAt ((P L class) (n m set) (Q R G C A W class) (bound h set))
			#"yg_jiP P L n m Q R G C A W -> h ec. R -> pr (yb_args G A) h e. Q" (named '(Lsyl (!! eal h) anrr)))
		(theorem F yg_jiSets ((P L Q R class) (bound n m g c a w set)) #"yg_jiP P L n m Q R g c a w -> yg_ok P L m R g (yb_jumpInd c a)"
			(named '(!! iald u (!! iald h (exp (Lsyl (!! yg_jiRun n m g c a w u h) (iand (Lsyl anl anl) (iand
				(iand (Lsyl anrl anl) (sylc (!! yg_jiAt h) anl (Lsyl anr anr))) (Lsyl anl anr)))))))))
		(theorem F yg_jiAll ((P L Q R G C A W class) (bound n m set))
			#"(yg_set G /\ yg_set C) /\ (yg_set A /\ yg_set W) -> yg_jiP P L n m Q R G C A W -> yg_ok P L m R G (yb_jumpInd C A)"
			(let ((eqs '(iand (iand an3lr anllr) (iand anlr anr))))
				`(exp (!! opsUse g (Lsyl anll anl) (!! opsUse c (Lsyl anlr (Lsyl anl anl)) (!! opsUse a (Lsyl anrl (Lsyl anl anll))
					(!! opsUse w (Lsyl anrr (Lsyl anl an3l))
						(mpbid (Lsyl yg_jiOkC ,eqs) (Lsyl (!! yg_jiSets n m g c a w) (mpbird (Lsyl yg_jiPC ,eqs) (Lsyl anr an4l)))))))))))
		(theorem F yg_jiS ((P L S T Q G C W class) (m set))
			#"S = T -> (yb_at G C (yb_code S) W /\ yg_code P L m S W Q <-> yb_at G C (yb_code T) W /\ yg_code P L m T W Q)" (proof (by congr)))
		(theorem F pub yg_okJumpInd ((P L S W Q R G C A class) (bound n m h set))
			#"finiteNat n /\ zSucc n m -> (yg_env G /\ (yg_set C /\ (yg_set A /\ yg_set W))) /\ (yb_argsOk G A /\ (S = yb_types (yb_args G A) /\ yb_at G C (yb_code S) W)) -> yg_code P L m S W Q -> A. h (h ec. R -> pr (yb_args G A) h e. Q) -> yg_ok P L m R G (yb_jumpInd C A)"
			(let ((x (λ (p) `(Lsyl ,p anllr)))
					(all '(Lsyl (mpbid (Lsyl yg_jiS (Lsyl anl anl)) (iand (Lsyl anr anl) anr)) (iand (Lsyl anrr anllr) anlr))))
				`(exp (exp (exp (sylc (!! yg_jiAll n m)
					(iand (iand (Lsyl yg_envIs ,(x 'anll)) ,(x '(Lsyl anl anlr))) (iand ,(x '(Lsyl anrl anlr)) ,(x '(Lsyl anrr anlr))))
					(iand (iand an3l (iand (iand ,(x 'anll) ,(x 'anrl)) (Lsyl anl ,all))) (iand (Lsyl anr ,all) anr))))))))
))
