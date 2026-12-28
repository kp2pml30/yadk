(define-library (model yair ghosts code)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat)
		(only (model yair bottom access) el el-ex el-and el-or leaf ex inj pS ne sel)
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
			#"E. k yb_blockAt P L S W k /\ A. j A. g A. h A. m A. k ((j es. n /\ yb_blockAt P L S W k) /\ ((yg_env g /\ yb_types g = S) /\ pr j (pr g h) e. Q) -> yg_mem m /\ yg_in m h -> yg_safe P L j m g k)")
		(def F yg_enters ((n set) (R G Q class) (dummy j h set)) wff #"A. j A. h (j es. n /\ h ec. R -> pr j (pr G h) e. Q)")
		(theorem F yg_entersAt ((n set) (R G Q class) (bound j h set)) #"yg_enters n R G Q -> j es. n /\ h ec. R -> pr j (pr G h) e. Q" '(Lsyl (!! eal h) (!! eal j)))
		(theorem F yg_okAt ((P L Q G K class) (n set) (bound m h set))
			#"yg_ok P L n Q G K -> (yg_mem m /\ yg_in m h) /\ h ec. Q -> yg_safe P L n m G K" '(Lsyl (!! eal h) (!! eal m)))
		(theorem F pub yg_okLe ((P L Q R G K class) (n set)) #"sp_le R Q -> yg_ok P L n Q G K -> yg_ok P L n R G K"
			'(exp (!! iald m (!! iald h (exp (Lmpd (iand (Lsyl anl anr) (sylc (!! sp_leAt h) (Lsyl anl anl) (Lsyl anr anr))) (Lsyl (!! yg_okAt m h) (Lsyl anr anl))))))))
		# A part of a piece says less
		(theorem F yg_subEl ((a h set) (C class) (bound x set)) #"yg_sub a h -> C e. a -> C e. h"
			'(!! yg_putEl x (Lsyl (!! yg_elI x) (iand anrl (sylc (!! yg_subAt x) anl anrr)))))
		(theorem F yg_inSub ((M class) (a h set)) #"yg_in M h /\ yg_sub a h -> yg_in M a"
			(named '(iand
				(!! iald u (!! iald i (!! iald b (iand
					(syld (eord (syl6 orl (Lsyl yg_subEl anr)) (syl6 orr (Lsyl yg_subEl anr))) (Lsyl anl (Lsyl (!! yg_inAt u i b) anl)))
					(syld (Lsyl yg_subEl anr) (Lsyl anr (Lsyl (!! yg_inAt u i b) anl)))))))
				(!! iald u (!! iald i (!! iald b (!! iald c (Lmpd (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (!! eal u) (Lsyl anr anl)))))
					(con3d (exp (iand (sylc yg_subEl (Lsyl anr anl) anrl) (sylc yg_subEl (Lsyl anr anl) anrr))))))))))))
		(theorem F pub yg_okDrop ((P L Q R G K class) (n set)) #"yg_ok P L n Q G K -> yg_ok P L n (yg_and Q R) G K"
			'(!! iald m (!! iald h (impd (exp (!! yg_andE a e (sylc (!! yg_okAt m a) (Lsyl anl anr) (iand
				(iand (Lsyl anl (Lsyl anr anr)) (Lsyl yg_inSub (iand (Lsyl anr (Lsyl anr anr)) (Lsyl yg_subA (Lsyl anl anl))))) (Lsyl anrl anl)))))))))
		(theorem F yg_safeAt ((P L M G K class) (n set) (bound t set))
			#"yg_safe P L n M G K -> t = yb_state M G K -> sp_safe (yg_go P L) (yg_bad P L) n t" '(!! eal t))
		(theorem F yg_safeOf ((P L M G K class) (n s set)) #"yg_safe P L n M G K -> s = yb_state M G K -> sp_safe (yg_go P L) (yg_bad P L) n s"
			'(!! get t (bi1d (imeqd (Lsyl Teqeq1 (bi2i mSetEq)) sp_safeEq))))
		# Fewer steps are fine too, and 0 always: so a rule may take a number of steps with 1 before it
		(theorem F yg_okLess ((P L Q G K class) (bound n m set)) #"finiteNat n /\ zSucc n m -> yg_ok P L m Q G K -> yg_ok P L n Q G K"
			(named '(exp (!! iald u (!! iald h (exp (!! iald s (exp (sylc (!! sp_safeLess m)
				(iand (Lsyl (imp finiteStep) (Lsyl anl anll)) (mpbird (Lsyl succMember (Lsyl anr (Lsyl anl anll))) (La1i (orr (ax_mp eqid Lid)))))
				(Lmpd anr (Lsyl (!! yg_safeAt s) (sylc (!! yg_okAt u h) (Lsyl anr anll) anlr))))))))))))
		(theorem F yg_okNone ((P L Q G K class) (n set)) #"zEmpty n -> yg_ok P L n Q G K"
			(named '(!! iald u (!! iald h (a1d (!! iald s (a1d sp_safeNone)))))))
		(def F local yg_nat ((dummy n k set)) class #"{n | zEmpty n \/ E. k (finiteNat k /\ zSucc k n)}")
		(theorem F yg_natAt ((n set) (bound k set)) #"n ec. yg_nat <-> zEmpty n \/ E. k (finiteNat k /\ zSucc k n)"
			(named '(!! mBeta x (oreqd (!! aleqd y (noteqd yg_flip)) (!! exeqd k (aneq2d (!! aleqd i (bieq1d yg_flip))))))))
		(theorem F yg_natFin ((bound n k set)) #"zEmpty n \/ E. k (finiteNat k /\ zSucc k n) -> finiteNat n"
			'(eori finiteZero (!! eex k (imp finiteStep))))
		(theorem F yg_natCase ((bound n k set)) #"finiteNat n -> zEmpty n \/ E. k (finiteNat k /\ zSucc k n)"
			(proof
				(ind #"zIndC yg_nat"
					(ax_mp tru (iand (!! iald z (exp (Lsyl (bi2i (!! yg_natAt j)) (orld anr))))
						(!! iald a (!! iald b (exp (exp (Lsyl (bi2i (!! yg_natAt a)) (orrd (Lsyl (!! iex a)
							(iand (Lsyl (!! yg_natFin a j) (Lsyl (bi1i (!! yg_natAt j)) anlr)) anr)))))))))))
				(Lsyl (bi1i (!! yg_natAt k)) (finiteInduction ind))))
		(theorem F yg_okPred ((P L Q G K class) (bound n k set) (A (wff n)) (hf #"A -> finiteNat n") (h #"A /\ (finiteNat k /\ zSucc k n) -> yg_ok P L n Q G K"))
			#"A -> yg_ok P L n Q G K"
			'(Lmpd (Lsyl (!! yg_natCase n k) hf) (eord (La1i yg_okNone) (Lcom12 (!! eex k (Lcom12 (exp h)))))))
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
		(theorem F yg_badAt ((P L class) (s set)) #"s ec. yg_bad P L <-> run_ub (yb_step P L) s"
			'(!! mBeta x (aneqd (noteqd (Lsyl Teqeq1 (bi2i mSetEq))) (noteqd (!! exeqd p (Lsyl yg_elC (Lsyl yg_prEq1 (bi2i mSetEq))))))))
		(theorem F yg_badE ((P L class) (s set) (bound p set)) #"s ec. yg_bad P L -> ~ E. p pr s p e. yb_step P L" (named '(Lsyl anr (bi1i yg_badAt))))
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
			#"yg_code P L n S W Q -> (j es. n /\ yb_blockAt P L S W k) /\ ((yg_env g /\ yb_types g = S) /\ pr j (pr g h) e. Q) -> yg_mem m /\ yg_in m h -> yg_safe P L j m g k"
			(named '(Lsyl (!! eal k) (Lsyl (!! eal m) (Lsyl (!! eal h) (Lsyl (!! eal g) (Lsyl (!! eal j) anr)))))))
		(theorem F pub yg_codeLess ((P L S W Q class) (bound n set) (m set)) #"finiteNat n /\ m es. n -> yg_code P L n S W Q -> yg_code P L m S W Q"
			(named '(exp (iand (Lsyl anl anr) (!! iald j (!! iald g (!! iald h (!! iald i (!! iald k (syld
				(exp (iand (iand (Lmpd (Lsyl anll anr) (Lmpd (Lsyl anr anll) (Lsyl (!! sp_trIn n j) (Lsyl anl anll)))) (Lsyl anlr anr)) (Lsyl anr anr)))
				(Lsyl (!! yg_codeAt j g h i k) anr)))))))))))
		(theorem F yg_leEl ((Q R A class)) #"sp_le Q R -> A e. Q -> A e. R"
			'(syl6 (bi2i (!! df_clel x)) (syl5 (bi1i (!! df_clel x)) (!! eximd x (exp (iand anrl (Lmpd anrr (Lsyl (!! sp_leAt x) anl))))))))
		(theorem F pub yg_codeLe ((P L S W Q R class) (n set)) #"sp_le Q R -> yg_code P L n S W R -> yg_code P L n S W Q"
			(named '(exp (iand (Lsyl anl anr) (!! iald j (!! iald g (!! iald h (!! iald i (!! iald k (syld
				(exp (iand (Lsyl anl anr) (iand (Lsyl anrl anr) (sylc yg_leEl anll (Lsyl anrr anr)))))
				(Lsyl (!! yg_codeAt j g h i k) anr)))))))))))
		(theorem F yg_okN ((P L Q G K class) (m n set)) #"m =s n -> (yg_ok P L m Q G K <-> yg_ok P L n Q G K)"
			(named '(!! aleqd u (!! aleqd h (imeq2d (!! aleqd s (imeq2d (!! aleqd k (!! aleqd t (imeq1d (aneq1d sp_flipE)))))))))))
		(theorem F pub yg_okSteps ((P L Q G K class) (n set) (bound m set)) #"A. m (m = n -> yg_ok P L m Q G K) -> yg_ok P L n Q G K"
			'(!! get m (exp (mpbid (Lsyl yg_okN anl) (Lmpd (Lsyl (bi2i mSetEq) anl) anr)))))
		(theorem F yg_predIn ((n m set)) #"zSucc n m -> n es. m" '(mpbird succMember (La1i (orr (ax_mp eqid Lid)))))
		(theorem F yg_typesC ((G H class)) #"G = H -> yb_types G = yb_types H" (proof (by congr)))
		(theorem F yg_toE ((P L M G A W class) (t set) (bound j set))
			#"yg_to P L M G A W t -> E. j (t = yb_state M (yb_args G A) j /\ yb_blockAt P L (yb_types (yb_args G A)) W j)" 'Lid)
		# The jump by the contract `Q` of the code, with 1 step less
		(theorem F yg_jiTo ((P L Q class) (bound n m g a w u h t set))
			#"(zSucc n m /\ (yg_env g /\ yb_argsOk g a)) /\ ((yg_code P L m (yb_types (yb_args g a)) w Q /\ pr n (pr (yb_args g a) h) e. Q) /\ (yg_mem u /\ yg_in u h)) -> yg_to P L u g a w t -> sp_safe (yg_go P L) (yg_bad P L) n t"
			`(exp ,(uses '(j) '(Lsyl (!! yg_toE j) anr) (uses '(b) '(Lsyl yg_envIs (Lsyl yg_envArgs (Lsyl anr (Lsyl anl anll))))
				`(Lmpd (mEqTrd ,(fst (at 3 2)) (Lsyl yg_prEq2 (Lsyl yg_prEq1 (opsSym ,(at 3 3)))))
					(Lsyl (!! yg_safeAt t) (Lmpd ,(snd (snd (up 3))) (sylc (!! yg_codeAt n b h u j) ,(fst (fst (snd (up 3)))) (iand
						(iand (Lsyl yg_predIn ,(fst (fst (up 3)))) ,(snd (at 3 2)))
						(iand (iand (mpbird (Lsyl yg_envC ,(at 3 3)) (Lsyl yg_envArgs ,(snd (fst (up 3))))) (Lsyl yg_typesC ,(at 3 3)))
							(sylc yg_elL (Lsyl yg_prEq2 (Lsyl yg_prEq1 (opsSym ,(at 3 3)))) ,(snd (fst (snd (up 3)))))))))))))))
		(theorem F yg_jiRun ((P L Q class) (bound n m g c a w u h set))
			#"((finiteNat n /\ zSucc n m) /\ yg_J g c a w) /\ ((yg_code P L m (yb_types (yb_args g a)) w Q /\ pr n (pr (yb_args g a) h) e. Q) /\ (yg_mem u /\ yg_in u h)) -> yg_safe P L m u g (yb_jumpInd c a)"
			`(!! iald s (exp (Lsyl (!! sp_safeStep n m t) (iand ,(fst (fst (up 1))) (iand
				,(uses '(j) `(Lsyl (!! yg_codeSome j) ,(fst (fst (snd (up 1)))))
					`(Lsyl (!! yg_jiGood u g c a w s j) (iand (iand ,(snd (fst (up 2))) ,(at 2 1)) anr)))
				(!! iald t (exp (Lmpd (Lsyl (!! yg_jiNext u g c a w s t) (iand (iand ,(snd (fst (up 2))) ,(at 2 1)) anr))
					(Lsyl (!! yg_jiTo n m g a w u h t) (iand (iand ,(snd (fst (fst (up 2)))) ,(fst (snd (fst (up 2))))) ,(snd (up 2)))))))))))))
		(def F local yg_jiP ((P L class) (n m set) (Q R G C A W class)) wff
			#"((finiteNat n /\ zSucc n m) /\ yg_J G C A W) /\ (yg_code P L m (yb_types (yb_args G A)) W Q /\ yg_enters m R (yb_args G A) Q)")
		(theorem F yg_jiPC ((P L class) (n m set) (Q R G C A W G2 C2 A2 W2 class))
			#"(G = G2 /\ C = C2) /\ (A = A2 /\ W = W2) -> (yg_jiP P L n m Q R G C A W <-> yg_jiP P L n m Q R G2 C2 A2 W2)" (proof (by congr)))
		(theorem F yg_jiOkC ((P L class) (m set) (R G C A W G2 C2 A2 W2 class))
			#"(G = G2 /\ C = C2) /\ (A = A2 /\ W = W2) -> (yg_ok P L m R G (yb_jumpInd C A) <-> yg_ok P L m R G2 (yb_jumpInd C2 A2))" (proof (by congr)))
		(theorem F yg_jiSets ((P L Q R class) (bound n m g c a w set)) #"yg_jiP P L n m Q R g c a w -> yg_ok P L m R g (yb_jumpInd c a)"
			(named '(!! iald u (!! iald h (exp (Lsyl (!! yg_jiRun n m g c a w u h) (iand (Lsyl anl anl) (iand
				(iand (Lsyl anrl anl) (sylc (!! yg_entersAt n h) (Lsyl anrr anl) (iand (Lsyl yg_predIn (Lsyl (Lsyl anr anll) anl)) (Lsyl anr anr))))
				(Lsyl anl anr)))))))))
		(theorem F yg_jiAll ((P L Q R G C A W class) (bound n m set))
			#"(yg_set G /\ yg_set C) /\ (yg_set A /\ yg_set W) -> yg_jiP P L n m Q R G C A W -> yg_ok P L m R G (yb_jumpInd C A)"
			(let ((eqs '(iand (iand an3lr anllr) (iand anlr anr))))
				`(exp (!! opsUse g (Lsyl anll anl) (!! opsUse c (Lsyl anlr (Lsyl anl anl)) (!! opsUse a (Lsyl anrl (Lsyl anl anll))
					(!! opsUse w (Lsyl anrr (Lsyl anl an3l))
						(mpbid (Lsyl yg_jiOkC ,eqs) (Lsyl (!! yg_jiSets n m g c a w) (mpbird (Lsyl yg_jiPC ,eqs) (Lsyl anr an4l)))))))))))
		(theorem F yg_jiS ((P L S T Q G C W class) (m set))
			#"S = T -> (yb_at G C (yb_code S) W /\ yg_code P L m S W Q <-> yb_at G C (yb_code T) W /\ yg_code P L m T W Q)" (proof (by congr)))
		(theorem F pub yg_okJumpInd ((P L S W Q R G C A class) (bound n set))
			#"finiteNat n -> (yg_env G /\ (yg_set C /\ (yg_set A /\ yg_set W))) /\ (yb_argsOk G A /\ (S = yb_types (yb_args G A) /\ yb_at G C (yb_code S) W)) -> yg_code P L n S W Q -> yg_enters n R (yb_args G A) Q -> yg_ok P L n R G (yb_jumpInd C A)"
			(let ((x (λ (p) `(Lsyl ,p ,(at 4 1))))
					(all `(mpbid (Lsyl yg_jiS (Lsyl anrl ,(snd (at 4 1)))) (iand (Lsyl anrr ,(snd (at 4 1))) ,(at 4 2)))))
				`(exp (exp (exp (!! yg_okPred n k an3l (sylc (!! yg_jiAll k n)
					(iand (iand (Lsyl yg_envIs ,(x 'anll)) ,(x '(Lsyl anl anlr))) (iand ,(x '(Lsyl anrl anlr)) ,(x '(Lsyl anrr anlr))))
					(iand (iand anr (iand (iand ,(x 'anll) ,(x 'anrl)) ,(fst all))) (iand ,(snd all) ,(at 4 3))))))))))
		# A jump without arguments
		(theorem F yg_noEl ((A class) (q wff)) #"A e. mz -> q" '(Lsyl (!! eex x (sylc absurd (La1i mNoBits) anr)) (bi1i (!! df_clel x))))
		(theorem F yg_noArgs ((G class)) #"yb_args G mz = mz"
			'(!! ax_gen t (ibii (Lsyl (!! eex i (!! eex v (Lsyl (!! eex x (Lsyl yg_noEl anl)) anr))) (bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		(theorem F yg_noTypes () #"yb_types mz = mz"
			'(!! ax_gen t (ibii (Lsyl (!! eex i (!! eex v (Lsyl (!! eex x yg_noEl) anr))) (bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		(theorem F yg_noOk ((G class)) #"yb_argsOk G mz"
			(named '(ax_mp tru (iand (!! iald i (!! iald x (La1i yg_noEl))) (!! iald i (!! iald x (!! iald y (La1i yg_noEl))))))))
		(theorem F yg_entersC ((n set) (R G H Q class)) #"G = H -> (yg_enters n R G Q <-> yg_enters n R H Q)" (proof (by congr)))
		(theorem F pub yg_okReturn ((P L W Q R G C class) (bound n set))
			#"finiteNat n -> (yg_env G /\ (yg_set C /\ yg_set W)) /\ yb_at G C (yb_code mz) W -> yg_code P L n mz W Q -> yg_enters n R mz Q -> yg_ok P L n R G (yb_jumpInd C mz)"
			`(exp (exp (exp (Lmpd (mpbird (La1i (ax_mp yg_noArgs yg_entersC)) anr) (Lmpd anlr (Lmpd
				(iand (iand ,(sel (at 3 1) 'anl 'anl) (iand ,(sel (at 3 1) 'anl 'anr 'anl) (iand (La1i ,(n 0)) ,(sel (at 3 1) 'anl 'anr 'anr))))
					(iand (La1i yg_noOk) (iand (La1i (Teqcom (Teqtr (ax_mp yg_noArgs yg_typesC) yg_noTypes))) ,(snd (at 3 1)))))
				(Lsyl (!! yg_okJumpInd n) an3l))))))))

		# A ghost whose pieces are there only if W holds lets one use W
		(theorem F yg_okVoid ((P L Q G K class) (n set) (bound h set)) #"A. h ~ h ec. Q -> yg_ok P L n Q G K"
			(named '(!! iald m (!! iald i (exp (sylc absurd (Lsyl (!! get h (bi1d (noteqd yg_isC))) anl) (Lsyl anr anr)))))))
		(theorem F yg_okIf ((P L Q G K class) (n set) (W wff) (bound h set) (hw #"h ec. Q -> W")) #"(W -> yg_ok P L n Q G K) -> yg_ok P L n Q G K"
			'(casesd (exp (Lmpd anr anl)) (exp (Lsyl (!! yg_okVoid h) (Lsyl (!! iald h (con3 hw)) anr)))))
		(theorem F yg_leIn ((P Q class) (h set)) #"sp_le P Q -> h ec. P -> h ec. Q" '(!! get k (bi1d (imeqd yg_isC yg_isC))))
		(theorem F yg_ownLe ((Q A K X R class)) #"sp_le (yg_and (yg_own Q A K X) R) (yg_and (yg_range Q A K (mem_raw_le K X)) R)"
			'(ax_mp sp_leId (ax_mp (!! ax_gen h (Lsyl anr (bi1i yg_ownIs))) sp_mono)))
		(theorem F yg_roLe ((A K X R class)) #"sp_le (yg_and (yg_ro A K X) R) (yg_and (yg_roRange A K (mem_raw_le K X)) R)"
			'(ax_mp sp_leId (ax_mp (!! ax_gen h (Lsyl anr (bi1i yg_roIs))) sp_mono)))
		(theorem F yg_ownWord ((Q A K X R class) (h set)) #"h ec. yg_and (yg_own Q A K X) R -> yg_word A K X"
			'(!! sp_sepE a e (Lsyl anl (Lsyl (bi1i yg_ownIs) anrl))))
		(theorem F yg_roWord ((A K X R class) (h set)) #"h ec. yg_and (yg_ro A K X) R -> yg_word A K X"
			'(!! sp_sepE a e (Lsyl anl (Lsyl (bi1i yg_roIs) anrl))))
		(theorem F pub yg_okOwnWord ((P L Q A K X R G J class) (n set))
			#"(yg_word A K X -> yg_ok P L n (yg_and (yg_own Q A K X) R) G J) -> yg_ok P L n (yg_and (yg_own Q A K X) R) G J" '(!! yg_okIf h yg_ownWord))
		(theorem F pub yg_okRoWord ((P L A K X R G J class) (n set))
			#"(yg_word A K X -> yg_ok P L n (yg_and (yg_ro A K X) R) G J) -> yg_ok P L n (yg_and (yg_ro A K X) R) G J" '(!! yg_okIf h yg_roWord))

		# The ops. What a ghost of a word gives of the memory
		(theorem F yg_wordSeq ((A K X class)) #"yg_word A K X -> bytes_seq (mem_raw_le K X) K" '(sylc mem_raw_leSeq anrl anrr))
		(theorem F yg_seqC ((B C N class)) #"B = C -> (bytes_seq B N <-> bytes_seq C N)" (proof (by congr)))
		(theorem F yg_wordReads ((M A K X class)) #"yg_word A K X /\ bytes_slice M A K = mem_raw_le K X -> mem_raw_loadRel M A K X"
			'(iand (iand (Lsyl anrl anl) (mpbird (Lsyl yg_seqC anr) (Lsyl yg_wordSeq anl))) (iand (Lsyl anrr anl) anr)))
		(theorem F yg_ownReads ((M U A K X R class) (h set))
			#"yg_share U /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_own U A K X) R -> mem_raw_loadRel M A K X"
			(let ((word '(Lsyl yg_ownWord anr)))
				`(exp (Lsyl yg_wordReads (iand ,word (Lmpd (sylc yg_leIn (La1i yg_ownLe) anr)
					(Lsyl yg_loadRange (iand (iand (iand (Lsyl anll ,word) anll) (Lsyl yg_wordSeq ,word)) anlr))))))))
		(theorem F yg_roReads ((M A K X R class) (h set))
			#"yg_mem M /\ yg_in M h -> h ec. yg_and (yg_ro A K X) R -> mem_raw_loadRel M A K X"
			(let ((word '(Lsyl yg_roWord anr)))
				`(exp (Lsyl yg_wordReads (iand ,word (Lmpd (sylc yg_leIn (La1i yg_roLe) anr)
					(Lsyl yg_loadRo (iand (iand (Lsyl anll ,word) (Lsyl yg_wordSeq ,word)) anl))))))))
		(def F local yg_reads ((A K X T class) (dummy m h set)) wff #"A. m A. h ((yg_mem m /\ yg_in m h) /\ h ec. T -> mem_raw_loadRel m A K X)")
		(theorem F yg_readsAt ((A K X T class) (bound m h set)) #"yg_reads A K X T -> (yg_mem m /\ yg_in m h) /\ h ec. T -> mem_raw_loadRel m A K X" '(Lsyl (!! eal h) (!! eal m)))
		(theorem F yg_sliceC ((M A B K class)) #"A = B -> bytes_slice M A K = bytes_slice M B K" (proof (by congr)))
		(theorem F yg_readOne ((M P A K X Y class)) #"P = A -> mem_raw_loadRel M P K X -> mem_raw_loadRel M A K Y -> X = Y"
			`(exp (exp (Lmpd (mEqTrd (opsSym ,(snd (snd (at 2 1)))) (mEqTrd (Lsyl yg_sliceC ,(up 2)) ,(snd (snd (at 2 2)))))
				(Lmpd ,(fst (snd (at 2 2))) (Lmpd ,(fst (snd (at 2 1))) (Lsyl mem_raw_leInj (Lsyl yw_sizeNat ,(fst (fst (at 2 1)))))))))))
		(theorem F yg_opC ((P L F G M V N E F2 class)) #"F = F2 -> (yb_op P L F G M V N E <-> yb_op P L F2 G M V N E)" (proof (by congr)))
		(theorem F yg_stC ((N G J N2 G2 class)) #"N = N2 /\ G = G2 -> yb_state N G J = yb_state N2 G2 J" (proof (by congr)))
		(theorem F yg_setC ((G X V W class)) #"V = W -> yb_set G X V = yb_set G X W" (proof (by congr)))
		(theorem F yg_letC2 ((M G V F J F2 class)) #"F = F2 -> yb_state M G (yb_let V F J) = yb_state M G (yb_let V F2 J)" (proof (by congr)))
		(theorem F yg_doC2 ((M G F J F2 class)) #"F = F2 -> yb_state M G (yb_do F J) = yb_state M G (yb_do F2 J)" (proof (by congr)))

		# A context has the state s first, then f, the op, a step to t with the event e and q, the pair of e and t
		(define (from-step opset to-f body)
			`(!! opsUse f (La1i ,opset) ,(uses '(e) `(Lsyl (!! yg_goE e) ,(snd (up 1))) `(!! opsUse q (La1i ,(pS V V)) ,(body
				`(sylc yg_elL (sylc yg_prEq (mEqTrd ,(snd (fst (up 3))) (Lsyl ,to-f (opsSym ,(at 3 1)))) (opsSym ,(at 3 3))) ,(at 3 2)))))))
		# A state with a step, by ENTRY, is not bad
		(define (not-bad entry) `(Lmpd ,entry (con2d (La1i (!! yg_badE p)))))
		(define (op-set . parts) (apply pS (cons (n 2) parts)))
		(define load-set (op-set (n 0) V V))
		(define store-set (op-set (n 1) V V V))

		(def F local yg_ldS ((P L class) (u g v y k j a x s set)) wff
			#"((yg_env g /\ yb_at g y (yb_bv u40) a) /\ mem_raw_loadRel u a k x) /\ s = yb_state u g (yb_let v (mem_raw_load y k) j)")
		(theorem F yg_ldNext ((P L class) (bound u g v y k j a x s t set))
			#"yg_ldS P L u g v y k j a x s /\ iterEdge s t (yg_go P L) -> t = yb_state u (yb_set g v (pr (yb_bv (pMul u8 k)) x)) j"
			(from-step load-set 'yg_letC2 (λ (step)
				(uses '(d w m) `(Lsyl (bi1i (!! yb_stepLet u g v f j d w m)) ,step)
					(uses '(b z) `(Lsyl anr (Lsyl (bi1i (!! yb_opLoad y k b z)) (mpbid (Lsyl yg_opC ,(at 4 1)) ,(fst (snd 'anr)))))
						(let ((st (fst (up 5))))
							`(mEqTrd ,(snd (inj V V V (pS V 'yg_putSet V) `(mEqTrd (opsSym ,(at 5 3)) ,(fst (at 5 4)))))
								(Lsyl yg_stC (iand ,(snd (snd (snd 'anr))) (Lsyl yg_setC (mEqTrd ,(fst (snd (snd 'anr))) (Lsyl yg_prEq2
									(Lmpd ,(snd (fst st)) (Lmpd ,(fst (snd 'anr)) (Lsyl yg_readOne
										(Lsyl yg_envU (iand ,(fst (fst (fst st))) (iand ,(fst 'anr) ,(snd (fst (fst st)))))))))))))))))))))
		(theorem F yg_ldGood ((P L class) (bound u g v y k j a x s set)) #"yg_ldS P L u g v y k j a x s -> ~ s ec. yg_bad P L"
			(let ((bits '(Lsyl anl (Lsyl anr (Lsyl anr anl)))))
				(not-bad `(!! opsUse f (La1i ,load-set) (!! opsUse w (Lsyl yg_wordSet (Lsyl ,bits anl)) (!! opsUse d (La1i ,(n 0)) (!! opsUse m (La1i yg_setS)
					(!! opsUse q (La1i ,(pS V V 'yg_putSet V)) (Lsyl (!! yg_someP p yg_setS) (sylc yg_elL
						(Lsyl yg_prEq1 (opsSym (mEqTrd ,(snd (up 5)) (Lsyl yg_letC2 (opsSym ,(at 5 1))))))
						(Lsyl (bi2i (!! yb_stepLet u g v f j d w m)) ,(ex '(d w m) `(iand anr (iand
							(mpbird (Lsyl yg_opC ,(at 5 1)) (Lsyl (bi2i (!! yb_opLoad y k a x)) (iand ,(at 5 3)
								,(ex '(a x) `(iand ,(snd (fst (fst (up 5)))) (iand ,(snd (fst (up 5))) (iand ,(at 5 2) ,(at 5 4))))))))
							(mpbird (noteqd (Lsyl Teqeq1 ,(at 5 2))) (Lsyl yg_wordNe (Lsyl ,bits ,(up 5))))))))))))))))))
		# A load by any ghosts T that tell what is there, as 1 hypothesis: for sets first, then for classes that are sets
		(def F local yg_ldP ((P L T class) (n m set) (G A Y K X V J class)) wff
			#"((finiteNat n /\ zSucc n m) /\ ((yg_env G /\ yb_at G Y (yb_bv u40) A) /\ yg_word A K X)) /\ (yg_reads A K X T /\ yg_ok P L n T (yb_set G V (pr (yb_bv (pMul u8 K)) X)) J)")
		(theorem F yg_ldRun ((P L T class) (bound n m g a y k x v j u h set))
			#"yg_ldP P L T n m g a y k x v j /\ ((yg_mem u /\ yg_in u h) /\ h ec. T) -> yg_safe P L m u g (yb_let v (mem_raw_load y k) j)"
			(let ((c `(iand (iand (Lsyl anl (Lsyl anr (Lsyl anl anll))) (Lmpd anlr (Lsyl (!! yg_readsAt u h) (Lsyl anl (Lsyl anr anll))))) anr)))
				`(!! iald s (exp (Lsyl (!! sp_safeStep n m t) (iand (Lsyl anl (Lsyl anl anll)) (iand (Lsyl (!! yg_ldGood u g v y k j a x s) ,c)
					(!! iald t (exp (Lmpd (Lsyl (!! yg_ldNext u g v y k j a x s t) (iand (Lsyl ,c anl) anr))
						(Lsyl (!! yg_safeAt t) (sylc (!! yg_okAt u h) (Lsyl anrr (Lsyl anll anl)) (Lsyl anlr anl)))))))))))))
		(theorem F yg_ldSets ((P L T class) (bound n m g a y k x v j set))
			#"yg_ldP P L T n m g a y k x v j -> yg_ok P L m T g (yb_let v (mem_raw_load y k) j)"
			(named '(!! iald u (!! iald h (exp (!! yg_ldRun n m g a y k x v j u h))))))
		(theorem F yg_ldPC ((P L T class) (n m set) (G A Y K X V J G2 A2 Y2 K2 X2 V2 J2 class))
			#"((G = G2 /\ A = A2) /\ (Y = Y2 /\ K = K2)) /\ (X = X2 /\ (V = V2 /\ J = J2)) -> (yg_ldP P L T n m G A Y K X V J <-> yg_ldP P L T n m G2 A2 Y2 K2 X2 V2 J2)"
			(proof (by congr)))
		(theorem F yg_ldOkC ((P L T class) (m set) (G A Y K X V J G2 A2 Y2 K2 X2 V2 J2 class))
			#"((G = G2 /\ A = A2) /\ (Y = Y2 /\ K = K2)) /\ (X = X2 /\ (V = V2 /\ J = J2)) -> (yg_ok P L m T G (yb_let V (mem_raw_load Y K) J) <-> yg_ok P L m T G2 (yb_let V2 (mem_raw_load Y2 K2) J2))"
			(proof (by congr)))
		# FROM for the names, by the proofs that their classes are sets, then the lemma for sets between the 2 congruences
		(define (for-sets xs pc okc lem)
			(let loop ((ys xs) (d 0))
				(if (null? ys)
					(let ((eqs `(iand (iand (iand ,(at 7 1) ,(at 7 2)) (iand ,(at 7 3) ,(at 7 4))) (iand ,(at 7 5) (iand ,(at 7 6) ,(at 7 7))))))
						`(mpbid (Lsyl ,okc ,eqs) (Lsyl ,lem (mpbird (Lsyl ,pc ,eqs) ,(snd (up 7))))))
					`(!! opsUse ,(car (car ys)) (Lsyl ,(cadr (car ys)) ,(up d)) ,(loop (cdr ys) (+ d 1))))))
		(define nat-of-size '(Lsyl yg_natSet yw_sizeNat))
		(theorem F yg_ldAll ((P L T G A Y K X V J class) (bound n m set))
			#"(yg_set Y /\ (yg_set V /\ yg_set J)) /\ yg_ldP P L T n m G A Y K X V J -> yg_ok P L m T G (yb_let V (mem_raw_load Y K) J)"
			(let ((p '(Lsyl anr (Lsyl anl anr))))
				(for-sets `((g (Lsyl yg_envIs (Lsyl anl (Lsyl anl ,p)))) (a (Lsyl yg_natSet (Lsyl anl (Lsyl anl (Lsyl anr ,p))))) (y anll)
						(k (Lsyl ,nat-of-size (Lsyl anl (Lsyl anr (Lsyl anr ,p))))) (x (Lsyl yg_natSet (Lsyl anrl (Lsyl anr (Lsyl anr (Lsyl anr ,p))))))
						(v (Lsyl anl anlr)) (j (Lsyl anr anlr)))
					'yg_ldPC 'yg_ldOkC '(!! yg_ldSets n m g a y k x v j))))
		(theorem F yg_okRead ((P L T A Y K X G V J class) (bound n set))
			#"((finiteNat n /\ (yg_env G /\ (yg_set Y /\ (yg_set V /\ yg_set J)))) /\ (yb_at G Y (yb_bv u40) A /\ yg_word A K X)) /\ (yg_reads A K X T /\ yg_ok P L n T (yb_set G V (pr (yb_bv (pMul u8 K)) X)) J) -> yg_ok P L n T G (yb_let V (mem_raw_load Y K) J)"
			(let ((env (snd (up 3))) (word (snd (up 2))))
				`(!! yg_okPred n k an3l (Lsyl (!! yg_ldAll k n) (iand ,(snd env) (iand
					(iand anr (iand (iand ,(fst env) ,(fst word)) ,(snd word)))
					(iand (Lsyl anl anlr) (sylc (!! yg_okLess k n) anr (Lsyl anr anlr)))))))))
		(theorem F yg_ownReadsAll ((U A K X R class)) #"yg_share U -> yg_reads A K X (yg_and (yg_own U A K X) R)"
			(named '(!! iald m (!! iald h (exp (Lmpd anrr (Lsyl yg_ownReads (iand anl anrl))))))))
		(theorem F yg_roReadsAll ((A K X R class)) #"yg_reads A K X (yg_and (yg_ro A K X) R)" (named '(!! ax_gen m (!! ax_gen h (imp yg_roReads)))))
		(theorem F pub yg_okLoad ((P L U A Y K X R G V J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set Y /\ (yg_set V /\ yg_set J)) -> yb_at G Y (yb_bv u40) A -> yg_share U -> yg_ok P L n (yg_and (yg_own U A K X) R) (yb_set G V (pr (yb_bv (pMul u8 K)) X)) J -> yg_ok P L n (yg_and (yg_own U A K X) R) G (yb_let V (mem_raw_load Y K) J)"
			`(exp (exp (exp (exp (Lsyl yg_okOwnWord (exp (Lsyl (!! yg_okRead n) (iand
				(iand (iand ,(up 5) ,(at 5 1)) (iand ,(at 5 2) ,(at 5 5)))
				(iand (Lsyl yg_ownReadsAll ,(at 5 3)) ,(at 5 4)))))))))))
		(theorem F pub yg_okLoadRo ((P L A Y K X R G V J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set Y /\ (yg_set V /\ yg_set J)) -> yb_at G Y (yb_bv u40) A -> yg_ok P L n (yg_and (yg_ro A K X) R) (yb_set G V (pr (yb_bv (pMul u8 K)) X)) J -> yg_ok P L n (yg_and (yg_ro A K X) R) G (yb_let V (mem_raw_load Y K) J)"
			`(exp (exp (exp (Lsyl yg_okRoWord (exp (Lsyl (!! yg_okRead n) (iand
				(iand (iand ,(up 4) ,(at 4 1)) (iand ,(at 4 2) ,(at 4 4)))
				(iand (La1i yg_roReadsAll) ,(at 4 3))))))))))

		# A store
		(theorem F yg_ownWrites ((M A K X O R class) (h set))
			#"yb_bits (pMul u8 K) X /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_own yg_all A K O) R -> mem_raw_storeRel M A K X (seq_write M A (mem_raw_le K X) K)"
			'(exp (iand (Lsyl anl (imp (Lsyl yg_ownReads (iand (La1i yg_allShare) anr)))) (iand anll (La1i mEqId)))))
		# The word after the store is one too, so the ghost of the new range is that of the new word
		(theorem F yg_wordNew ((A K X O class)) #"yg_word A K O /\ yb_bits (pMul u8 K) X -> yg_word A K X" '(iand anll (iand (Lsyl anrl anl) anr)))
		(theorem F yg_ownNew ((A K X R class)) #"yg_word A K X -> sp_le (yg_and (yg_range yg_all A K (mem_raw_le K X)) R) (yg_and (yg_own yg_all A K X) R)"
			'(mpi sp_leId (Lsyl sp_mono (!! iald h (exp (bi2i yg_ownIs))))))
		(theorem F yg_ownStore ((M A K X O R class) (h set) (bound k set))
			#"yb_bits (pMul u8 K) X /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_own yg_all A K O) R -> yg_mem (seq_write M A (mem_raw_le K X) K) /\ E. k (yg_in (seq_write M A (mem_raw_le K X) K) k /\ k ec. yg_and (yg_own yg_all A K X) R)"
			(lets
				((old '(Lsyl yg_ownWord anr)) (new `(Lsyl yg_wordNew (iand ,old anll)))
					(after `(Lmpd (sylc yg_leIn (La1i yg_ownLe) anr) (Lsyl (!! yg_storeRange k)
						(iand (iand (Lsyl anll ,old) (iand (Lsyl yg_wordSeq ,old) (Lsyl yg_wordSeq ,new))) anlr)))))
				`(exp (iand (Lsyl anl ,after) (Lmpd (Lsyl anr ,after) (!! eximd k (exp (iand anrl
					(Lmpd anrr (Lsyl (!! sp_leAt k) (Lsyl yg_ownNew (Lsyl ,new anl))))))))))))
		(theorem F yg_writeC ((M P A X Y K class)) #"P = A /\ X = Y -> seq_write M P (mem_raw_le K X) K = seq_write M A (mem_raw_le K Y) K" (proof (by congr)))
		(def F local yg_sdS ((P L class) (u g y k z j a x w s set)) wff
			#"((yg_env g /\ (yb_at g y (yb_bv u40) a /\ yb_at g z (yb_bv (pMul u8 k)) x)) /\ mem_raw_storeRel u a k x w) /\ s = yb_state u g (yb_do (mem_raw_store y k z) j)")
		(theorem F yg_sdNext ((P L class) (bound u g y k z j a x w s t set))
			#"yg_sdS P L u g y k z j a x w s /\ iterEdge s t (yg_go P L) -> t = yb_state w g j"
			(from-step store-set 'yg_doC2 (λ (step)
				(uses '(d v m) `(Lsyl (bi1i (!! yb_stepDo u g f j d v m)) ,step)
					(uses '(b c) `(Lsyl anr (Lsyl (bi1i (!! yb_opStore y k z b c)) (mpbid (Lsyl yg_opC ,(at 4 1)) ,(fst (snd 'anr)))))
						(let ((st (fst (up 5))))
							`(mEqTrd ,(snd (inj V V V (pS V V V) `(mEqTrd (opsSym ,(at 5 3)) ,(fst (at 5 4)))))
								(Lsyl yg_stC (iand (mEqTrd ,(snd (snd (fst (snd (snd 'anr))))) (mEqTrd (Lsyl yg_writeC (iand
										(Lsyl yg_envU (iand ,(fst (fst (fst st))) (iand ,(fst 'anr) ,(fst (snd (fst (fst st)))))))
										(Lsyl yg_envU (iand ,(fst (fst (fst st))) (iand ,(fst (snd 'anr)) ,(snd (snd (fst (fst st)))))))))
									(opsSym ,(snd (snd (snd (fst st))))))) (La1i mEqId))))))))))
		(theorem F yg_sdGood ((P L class) (bound u g y k z j a x w s set)) #"yg_sdS P L u g y k z j a x w s -> ~ s ec. yg_bad P L"
			(not-bad `(!! opsUse f (La1i ,store-set) (!! opsUse v (La1i ,(n 0)) (!! opsUse d (La1i ,(n 0))
				(!! opsUse q (La1i ,(pS V V V V)) (Lsyl (!! yg_someP p yg_setS) (sylc yg_elL
					(Lsyl yg_prEq1 (opsSym (mEqTrd ,(snd (up 4)) (Lsyl yg_doC2 (opsSym ,(at 4 1))))))
					(Lsyl (bi2i (!! yb_stepDo u g f j d v w)) ,(ex '(d v w) `(iand anr (iand
						(mpbird (Lsyl yg_opC ,(at 4 1)) (Lsyl (bi2i (!! yb_opStore y k z a x)) (iand ,(at 4 3)
							,(ex '(a x) `(iand ,(fst (snd (fst (fst (up 4))))) (iand ,(snd (snd (fst (fst (up 4))))) (iand ,(snd (fst (up 4))) ,(at 4 2))))))))
						,(at 4 2)))))))))))))
		(def F local yg_sdP ((P L R O class) (n m set) (G A Y K X Z J class)) wff
			#"((finiteNat n /\ zSucc n m) /\ ((yg_env G /\ (yb_at G Y (yb_bv u40) A /\ yb_at G Z (yb_bv (pMul u8 K)) X)) /\ (yg_word A K O /\ yb_bits (pMul u8 K) X))) /\ yg_ok P L n (yg_and (yg_own yg_all A K X) R) G J")
		(theorem F yg_afterC ((M W class) (c set)) #"M = W -> (yg_mem M /\ yg_in M c <-> yg_mem W /\ yg_in W c)" (proof (by congr)))
		(theorem F yg_relC ((M A K X N W class)) #"N = W -> (mem_raw_storeRel M A K X N <-> mem_raw_storeRel M A K X W)" (proof (by congr)))
		(theorem F yg_sdRun ((P L R O class) (bound n m g a y k x z j u h set))
			#"yg_sdP P L R O n m g a y k x z j /\ ((yg_mem u /\ yg_in u h) /\ h ec. yg_and (yg_own yg_all a k O) R) -> yg_safe P L m u g (yb_do (mem_raw_store y k z) j)"
			(lets
				((q '(Lsyl anr (Lsyl anl anl))) (words `(Lsyl anr ,q)) (nat `(Lsyl anll (Lsyl anl ,words))) (new `(Lsyl yg_wordSeq (Lsyl yg_wordNew ,words)))
					(store (λ (lem) `(sylc ,lem (iand (Lsyl anr ,words) anrl) anrr)))
					(rel `(mpbird (Lsyl yg_relC ,(at 3 1)) (Lsyl ,(store 'yg_ownWrites) ,(up 3))))
					(c `(iand (iand (Lsyl (Lsyl anl ,q) ,(up 3)) ,rel) anr)))
				`(!! opsUse w (sylc yg_writeSet (La1i yg_setS) (iand ,nat ,new))
					,(uses '(c) `(Lsyl (anrd ,(store '(!! yg_ownStore c))) anl)
						`(!! iald s (exp (Lsyl (!! sp_safeStep n m t) (iand (Lsyl (Lsyl anl anll) ,(up 3)) (iand (Lsyl (!! yg_sdGood u g y k z j a x w s) ,c)
							(!! iald t (exp (Lmpd (Lsyl (!! yg_sdNext u g y k z j a x w s t) (iand (Lsyl ,c anl) anr))
								(Lsyl (!! yg_safeAt t) (sylc (!! yg_okAt w c) (Lsyl (Lsyl anr anl) ,(up 4)) (iand
									(mpbird (Lsyl yg_afterC ,(at 4 1)) (iand (Lsyl (Lsyl yg_writeMem (iand (iand ,nat ,new) (Lsyl anll anr))) ,(up 4)) ,(fst (at 4 2)))) ,(snd (at 4 2)))))))))))))))))
		(theorem F yg_sdSets ((P L R O class) (bound n m g a y k x z j set))
			#"yg_sdP P L R O n m g a y k x z j -> yg_ok P L m (yg_and (yg_own yg_all a k O) R) g (yb_do (mem_raw_store y k z) j)"
			(named '(!! iald u (!! iald h (exp (!! yg_sdRun n m g a y k x z j u h))))))
		(theorem F yg_sdPC ((P L R O class) (n m set) (G A Y K X Z J G2 A2 Y2 K2 X2 Z2 J2 class))
			#"((G = G2 /\ A = A2) /\ (Y = Y2 /\ K = K2)) /\ (X = X2 /\ (Z = Z2 /\ J = J2)) -> (yg_sdP P L R O n m G A Y K X Z J <-> yg_sdP P L R O n m G2 A2 Y2 K2 X2 Z2 J2)"
			(proof (by congr)))
		(theorem F yg_sdOkC ((P L R O class) (m set) (G A Y K X Z J G2 A2 Y2 K2 X2 Z2 J2 class))
			#"((G = G2 /\ A = A2) /\ (Y = Y2 /\ K = K2)) /\ (X = X2 /\ (Z = Z2 /\ J = J2)) -> (yg_ok P L m (yg_and (yg_own yg_all A K O) R) G (yb_do (mem_raw_store Y K Z) J) <-> yg_ok P L m (yg_and (yg_own yg_all A2 K2 O) R) G2 (yb_do (mem_raw_store Y2 K2 Z2) J2))"
			(proof (by congr)))
		(theorem F yg_sdAll ((P L R O G A Y K X Z J class) (bound n m set))
			#"(yg_set Y /\ (yg_set Z /\ yg_set J)) /\ yg_sdP P L R O n m G A Y K X Z J -> yg_ok P L m (yg_and (yg_own yg_all A K O) R) G (yb_do (mem_raw_store Y K Z) J)"
			(let ((p '(Lsyl anr (Lsyl anl anr))))
				(for-sets `((g (Lsyl yg_envIs (Lsyl anl (Lsyl anl ,p)))) (a (Lsyl yg_natSet (Lsyl anll (Lsyl anl (Lsyl anr ,p))))) (y anll)
						(k (Lsyl ,nat-of-size (Lsyl anrl (Lsyl anl (Lsyl anr ,p))))) (x (Lsyl yg_natSet (Lsyl anrl (Lsyl anr (Lsyl anr ,p)))))
						(z (Lsyl anl anlr)) (j (Lsyl anr anlr)))
					'yg_sdPC 'yg_sdOkC '(!! yg_sdSets n m g a y k x z j))))
		(theorem F pub yg_okStore ((P L A Y Z K X O R G J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set Y /\ (yg_set Z /\ yg_set J)) -> (yb_at G Y (yb_bv u40) A /\ yb_at G Z (yb_bv (pMul u8 K)) X) /\ yb_bits (pMul u8 K) X -> yg_ok P L n (yg_and (yg_own yg_all A K X) R) G J -> yg_ok P L n (yg_and (yg_own yg_all A K O) R) G (yb_do (mem_raw_store Y K Z) J)"
			`(exp (exp (exp (Lsyl yg_okOwnWord (exp (!! yg_okPred n k an4l (Lsyl (!! yg_sdAll k n) (iand ,(snd (at 5 1)) (iand (iand anr
				(iand (iand ,(fst (at 5 1)) ,(fst (at 5 2))) (iand ,(at 5 4) ,(snd (at 5 2)))))
				(sylc (!! yg_okLess k n) anr ,(at 5 3))))))))))))

		# A change of what the ghosts say that no step makes
		(def F local yg_view ((R Q class) (dummy m h i set)) wff #"A. m A. h ((yg_mem m /\ yg_in m h) /\ h ec. R -> E. i (yg_in m i /\ i ec. Q))")
		(theorem F yg_viewAt ((R Q class) (bound m h i set)) #"yg_view R Q -> (yg_mem m /\ yg_in m h) /\ h ec. R -> E. i (yg_in m i /\ i ec. Q)" '(Lsyl (!! eal h) (!! eal m)))
		(theorem F yg_okViewF ((P L Q R G K class) (n set)) #"yg_view R Q -> yg_ok P L n Q G K -> yg_ok P L n R G K"
			(named `(exp (!! iald m (!! iald h (exp ,(uses '(i) '(Lmpd anr (Lsyl (!! yg_viewAt m h i) anll))
				'(sylc (!! yg_okAt m i) (Lsyl anlr anl) (iand (iand (Lsyl anll anlr) anrl) anrr)))))))))
		(theorem F yg_roNew ((A K X R class)) #"yg_word A K X -> sp_le (yg_and (yg_roRange A K (mem_raw_le K X)) R) (yg_and (yg_ro A K X) R)"
			'(mpi sp_leId (Lsyl sp_mono (!! iald h (exp (bi2i yg_roIs))))))
		(theorem F pub yg_okView ((P L Q R G K class) (bound n m h i set))
			#"A. m A. h ((yg_mem m /\ yg_in m h) /\ h ec. R -> E. i (yg_in m i /\ i ec. Q)) -> yg_ok P L n Q G K -> yg_ok P L n R G K"
			'(!! yg_okViewF))
		(theorem F pub yg_okFreezeRange ((P L A K W R G J class) (n set))
			#"pNat A /\ bytes_seq W K -> yg_ok P L n (yg_and (yg_roRange A K W) R) G J -> yg_ok P L n (yg_and (yg_range yg_all A K W) R) G J"
			(named '(Lsyl yg_okViewF (!! iald m (!! iald h (exp (Lmpd anrr (Lsyl (!! yg_freezeRange i) (iand anl anrl)))))))))
		(theorem F pub yg_okFreeze ((P L A K X R G J class) (n set))
			#"yg_ok P L n (yg_and (yg_ro A K X) R) G J -> yg_ok P L n (yg_and (yg_own yg_all A K X) R) G J"
			'(Lsyl yg_okOwnWord (exp (sylc yg_okLe (La1i yg_ownLe) (sylc yg_okFreezeRange (Lsyl (iand anll yg_wordSeq) anr)
				(sylc yg_okLe (Lsyl yg_roNew anr) anl))))))
))
