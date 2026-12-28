(define-library (model yair ghosts rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat)
		(only (model yair bottom access) el el-ex el-and el-or leaf ex inj pS ne sel)
		(prefix (only (model yair ghosts program) F) model/yair/ghosts/program:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/rules"))
		(import-unit F model/yair/ghosts/program:F)
		(def F yg_gives ((P L G F U class) (dummy m v u e set)) wff
			#"(E. v v ec. U /\ A. v (v ec. U -> ~ v = mz)) /\ A. m A. v A. u A. e (yb_op P L F G m v u e <-> e = mz /\ (u = m /\ v ec. U))")
		(def F yg_just ((V class) (dummy v set)) class #"{v | v = V}")
		(define V 'yg_setS)
		(define (n k) (list 'yg_setN (bkM-nat k)))
		(define any-state '(ax_mp (ax_mp yg_setS yg_prSet) yg_prSet))

		# A rule from what the steps of the body are: there is one, and each goes to a state that is safe for 1 step less
		(theorem F yg_okBy ((P L Q G K class) (bound k n m h e r q set) (A (wff k n)) (hf #"A -> finiteNat k /\ zSucc k n")
				(some #"A /\ ((yg_mem m /\ yg_in m h) /\ h ec. Q) -> E. q pr (yb_state m G K) q e. yb_step P L")
				(next #"((A /\ ((yg_mem m /\ yg_in m h) /\ h ec. Q)) /\ q = pr e r) /\ pr (yb_state m G K) q e. yb_step P L -> sp_safe (yg_go P L) (yg_bad P L) k r"))
			#"A -> yg_ok P L n Q G K"
			`(!! iald m (!! iald h (exp (!! iald s (exp (Lsyl (!! sp_safeStep k n r) (iand (Lsyl hf ,(up 2)) (iand
				(Lmpd (mpbird (!! exeqd q (Lsyl yg_elC (Lsyl yg_prEq1 anr))) (Lsyl some anl)) (con2d (La1i (!! yg_badE q))))
				(!! iald r (exp ,(uses '(e) '(Lsyl (!! yg_goE e) anr) `(!! opsUse q (La1i ,(pS V V)) (Lsyl next (iand (iand ,(up 4) anr)
					(sylc yg_elL (sylc yg_prEq ,(at 4 1) (opsSym anr)) anlr))))))))))))))))
		(theorem F yg_second ((q e r set) (X R class) (hx #"yg_set X") (hr #"yg_set R")) #"q = pr e r /\ q = pr X R -> r = R"
			(snd (inj V V 'hx 'hr '(mEqTrd (opsSym anl) anr))))
		# `r` is the state at the body J, which is fine
		(theorem F yg_okNext ((P L Q G J class) (k r set) (bound m h set))
			#"(((yg_mem m /\ yg_in m h) /\ h ec. Q) /\ yg_ok P L k Q G J) /\ r = yb_state m G J -> sp_safe (yg_go P L) (yg_bad P L) k r"
			`(Lmpd anr (Lsyl yg_safeOf (sylc (!! yg_okAt m h) anlr anll))))
		(theorem F yg_atV ((G A T X Y class)) #"X = Y -> (yb_at G A T X <-> yb_at G A T Y)" (proof (by congr)))
		(theorem F yg_atOne ((G T X class) (a x set) (hx #"yg_set X")) #"yg_env G /\ (yb_at G a T x /\ yb_at G a T X) -> x = X"
			'(!! opsUse y (La1i hx) (mEqTrd (Lsyl yg_envU (iand (Lsyl anl anl) (iand (Lsyl anrl anl) (mpbird (Lsyl yg_atV anr) (Lsyl anrr anl))))) anr)))
		# In yg_okBy: H, that the memory is fine, and the 2 equalities for q that yg_second takes
		(define h (at 2 1))
		(define (by-steps some next) `(!! yg_okBy k n m h e r q anl ,some ,next))
		(define (some-step set-of iff body) `(!! opsUse p (La1i ,set-of) (Lsyl (!! yg_someP q yg_setS) (Lsyl (bi2i ,iff) ,body))))
		# LEM for sets, between the 2 congruences, from the names in XS, each with the proof that its class is a set
		(define (for-classes xs pc okc lem)
			(lets ((d (length xs)) (eqs (fold (λ (l i) `(iand ,l ,(at d i))) (at d 1) (iota 2 1 (+ d 1)))))
				(let loop ((ys xs) (k 0))
					(if (null? ys) `(mpbid (Lsyl ,okc ,eqs) (Lsyl ,lem (mpbird (Lsyl ,pc ,eqs) ,(up d))))
						`(!! opsUse ,(car (car ys)) (Lsyl ,(cadr (car ys)) ,(up k)) ,(loop (cdr ys) (+ k 1)))))))

		# The end of a run
		(theorem F yg_endNone ((P L T class) (q wff) (ht #"yg_set T")) #"pr mz T e. yb_step P L -> q"
			(with-dummies (x f j v n c w i a b)
				(el `(!! yg_relE s t ,(n 0) ht) (el-ex '(s t) (el-and (el-ex '(m g k e r)
					(leaf `(sylc absurd (La1i (ax_mp yg_setS yg_prNe)) (mEqTrd (opsSym ,(sel 'anr 'anl 'anl)) ,(fst (at 2 1)))))))))))
		(theorem F yg_badNe ((P L class) (s set)) #"s ec. yg_bad P L -> ~ s = mz" (named '(Lsyl anl (bi1i yg_badAt))))
		(theorem F yg_endSafe ((P L class) (bound n set) (s set)) #"finiteNat n /\ s = mz -> sp_safe (yg_go P L) (yg_bad P L) n s"
			`(!! opsUseSucc m (sylc (!! sp_safeLess m) (iand (sylc finiteStep anll anr) (Lsyl yg_predIn anr)) (Lsyl (!! sp_safeStep n m t) (iand (iand anll anr) (iand
				(Lsyl inot (exp (sylc absurd (Lsyl yg_badNe anr) ,(snd (up 2)))))
				(!! iald t (exp ,(uses '(e) '(Lsyl (!! yg_goE e) anr) `(Lsyl (yg_endNone ,(pS V V)) (sylc yg_elL (Lsyl yg_prEq1 ,(snd (up 3))) anr)))))))))))
		(def F local yg_exP ((P L class) (k n set) (G C W class)) wff
			#"(finiteNat k /\ zSucc k n) /\ ((yg_env G /\ (yg_set C /\ yg_set W)) /\ yb_at G C (yb_bv u40) W)")
		(theorem F yg_exSets ((P L Q class) (bound k n g c w set)) #"yg_exP P L k n g c w -> yg_ok P L n Q g (linux_amd64_exit c)"
			(by-steps
				(some-step (pS (pS (n 60) V) (n 0)) '(!! yb_stepExit m g c w) `(Lsyl (!! iex w) (iand anr ,(sel (up 2) 'anr 'anr))))
				(uses '(x) '(Lsyl (bi1i (!! yb_stepExit m g c x)) anr)
					`(Lsyl (!! yg_endSafe k) (iand ,(sel (up 4) 'anl 'anl) (Lsyl (yg_second ,(pS (n 60) V) ,(n 0)) (iand ,(at 4 2) ,(fst 'anr))))))))
		(theorem F yg_exPC ((P L class) (k n set) (G C W G2 C2 W2 class)) #"(G = G2 /\ C = C2) /\ W = W2 -> (yg_exP P L k n G C W <-> yg_exP P L k n G2 C2 W2)"
			(proof (by congr)))
		(theorem F yg_exOkC ((P L Q class) (n set) (G C W G2 C2 W2 class))
			#"(G = G2 /\ C = C2) /\ W = W2 -> (yg_ok P L n Q G (linux_amd64_exit C) <-> yg_ok P L n Q G2 (linux_amd64_exit C2))" (proof (by congr)))
		(theorem F yg_exAll ((P L Q G C W class) (bound k n set)) #"yg_exP P L k n G C W -> yg_ok P L n Q G (linux_amd64_exit C)"
			(for-classes `((g (Lsyl yg_envIs ,(sel 'anr 'anl 'anl))) (c ,(sel 'anr 'anl 'anr 'anl)) (w ,(sel 'anr 'anl 'anr 'anr)))
				'yg_exPC 'yg_exOkC '(!! yg_exSets k n g c w)))
		(theorem F pub yg_okExit ((P L Q G C W class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set C /\ yg_set W) -> yb_at G C (yb_bv u40) W -> yg_ok P L n Q G (linux_amd64_exit C)"
			`(exp (exp (!! yg_okPred n k anll (Lsyl (!! yg_exAll k n) (iand anr (iand ,(at 3 1) ,(at 3 2))))))))

		(def F local yg_brP ((P L Q class) (k n set) (G C X I J class)) wff
			#"(finiteNat k /\ zSucc k n) /\ ((yg_env G /\ (yg_set C /\ (yg_set I /\ yg_set J))) /\ (yb_at G C (yb_bv u1) X /\ (X = u1 /\ yg_ok P L k Q G I \/ X = mz /\ yg_ok P L k Q G J)))")
		(theorem F yg_brSets ((P L Q class) (bound k n g c x i j set)) #"yg_brP P L Q k n g c x i j -> yg_ok P L n Q g (yb_branch c i j)"
			(lets
				((is (λ (d) (sel (up d) 'anr 'anr 'anl))) (arms (λ (d) (sel (up d) 'anr 'anr 'anr)))
					(go (λ (side) (some-step (pS (n 0) V V V) '(!! yb_stepBranch m g c i j)
						(list side `(iand anr (mpbid (Lsyl yg_atV ,(fst (at 3 2))) ,(is 3)))))))
					(value (λ (k) `(Lsyl (yg_atOne ,(n k)) (iand ,(sel (up 5) 'anr 'anl 'anl) (iand ,(is 5) ,(snd (at 5 4)))))))
					(arrive `(Lsyl (!! yg_okNext m h) (iand (iand ,(at 5 1) ,(snd 'anr)) (Lsyl (yg_second ,(n 0) ,(pS V V V)) (iand ,(at 5 2) ,(fst (at 5 4)))))))
					(never (λ (one zero) `(sylc absurd (La1i ,(ne 1 0)) (mEqTrd (opsSym ,one) ,zero)))))
				(by-steps (split (arms 1) (go 'orld) (go 'orrd))
					(split '(Lsyl (bi1i (!! yb_stepBranch m g c i j)) anr)
						(split (arms 4) arrive (never (value 1) (fst 'anr)))
						(split (arms 4) (never (fst 'anr) (value 0)) arrive)))))
		(theorem F yg_brPC ((P L Q class) (k n set) (G C X I J G2 C2 X2 I2 J2 class))
			#"(((G = G2 /\ C = C2) /\ X = X2) /\ I = I2) /\ J = J2 -> (yg_brP P L Q k n G C X I J <-> yg_brP P L Q k n G2 C2 X2 I2 J2)" (proof (by congr)))
		(theorem F yg_brOkC ((P L Q class) (n set) (G C X I J G2 C2 X2 I2 J2 class))
			#"(((G = G2 /\ C = C2) /\ X = X2) /\ I = I2) /\ J = J2 -> (yg_ok P L n Q G (yb_branch C I J) <-> yg_ok P L n Q G2 (yb_branch C2 I2 J2))" (proof (by congr)))
		(theorem F yg_bitSet ((X class) (p q wff)) #"X = u1 /\ p \/ X = mz /\ q -> yg_set X"
			`(eori (!! opsUse a (La1i ,(n 1)) (Lsyl (!! iex a) (mEqTrd anr (opsSym anll)))) (!! opsUse a (La1i ,(n 0)) (Lsyl (!! iex a) (mEqTrd anr (opsSym anll))))))
		(theorem F yg_brAll ((P L Q G C X I J class) (bound k n set)) #"yg_brP P L Q k n G C X I J -> yg_ok P L n Q G (yb_branch C I J)"
			(for-classes `((g (Lsyl yg_envIs ,(sel 'anr 'anl 'anl))) (c ,(sel 'anr 'anl 'anr 'anl)) (x (Lsyl yg_bitSet ,(sel 'anr 'anr 'anr)))
					(i ,(sel 'anr 'anl 'anr 'anr 'anl)) (j ,(sel 'anr 'anl 'anr 'anr 'anr)))
				'yg_brPC 'yg_brOkC '(!! yg_brSets k n g c x i j)))
		(theorem F pub yg_okBranch ((P L Q G C X I J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set C /\ (yg_set I /\ yg_set J)) -> yb_at G C (yb_bv u1) X /\ (X = u1 \/ X = mz) -> (X = u1 -> yg_ok P L n Q G I) -> (X = mz -> yg_ok P L n Q G J) -> yg_ok P L n Q G (yb_branch C I J)"
			(let ((arm (λ (i) `(iand anr (sylc (!! yg_okLess k n) ,(at 6 5) (Lmpd anr ,(at 6 i)))))))
				`(exp (exp (exp (exp (!! yg_okPred n k an4l (Lsyl (!! yg_brAll k n) (iand anr (iand ,(at 5 1) (iand ,(fst (at 5 2))
					,(split (snd (at 5 2)) `(orld ,(arm 3)) `(orrd ,(arm 4))))))))))))))

		# A direct jump: the word of the block is some word that the layout gives it
		(def F local yg_wordCode ((P L class) (n set) (B S Q class) (dummy w set)) wff #"A. w (pr B w e. L -> yg_code P L n S w Q)")
		(theorem F yg_codeWC ((P L S W Q V class) (n set)) #"W = V -> (yg_code P L n S W Q <-> yg_code P L n S V Q)" (proof (by congr)))
		(theorem F yg_layoutSome ((P L class) (bound b d w set)) #"yb_layout P L -> pr b d e. P -> E. w pr b w e. L"
			(named '(syl6 (!! eximi w anl) (Lsyl (!! eal d) (Lsyl (!! eal b) anll)))))
		(theorem F yg_wordCodeAt ((P L B S Q class) (n set) (w set)) #"yg_wordCode P L n B S Q -> pr B w e. L -> yg_code P L n S w Q"
			'(!! get v (bi1d (imeqd (Lsyl yg_elC (Lsyl yg_prEq2 (bi2i mSetEq))) (Lsyl yg_codeWC (bi2i mSetEq))))))
		(theorem F yg_layoutWord ((P L D class) (bound b w set)) #"yb_layout P L /\ (yg_set D /\ pr b D e. P) -> E. w pr b w e. L"
			`(!! opsUse d anrl (Lmpd (sylc yg_elL (Lsyl yg_prEq2 (opsSym anr)) (Lsyl anrr anl)) (Lsyl (!! yg_layoutSome b d w) anll))))
		(theorem F yg_toI ((P L M G A W class) (t set) (bound j set))
			#"t = yb_state M (yb_args G A) j /\ yb_blockAt P L (yb_types (yb_args G A)) W j -> yg_to P L M G A W t" '(!! iex j))
		(def F local yg_djP ((P L Q R class) (k n set) (G B K A class)) wff
			#"(finiteNat k /\ zSucc k n) /\ (((yg_env G /\ yb_argsOk G A) /\ (yb_layout P L /\ pr B (pr (yb_types (yb_args G A)) K) e. P)) /\ (yg_wordCode P L n B (yb_types (yb_args G A)) Q /\ (yg_enters n R (yb_args G A) Q /\ (yg_set B /\ (yg_set K /\ yg_set A)))))")
		(theorem F yg_djSets ((P L Q R class) (bound k n g b i a set)) #"yg_djP P L Q R k n g b i a -> yg_ok P L n R g (yb_jump b a)"
			(lets
				((env (λ (d) (sel (up d) 'anr 'anl 'anl))) (block (λ (d) (sel (up d) 'anr 'anl 'anr))) (code (λ (d) (sel (up d) 'anr 'anr)))
					(in (snd (snd (at 5 4)))))
				(by-steps
					(some-step `(ax_mp ,any-state yg_prSet) '(!! yb_stepJump m g b a i) `(Lsyl (!! iex i) (iand anr (iand ,(snd (env 2)) ,(snd (block 2))))))
					(uses '(j) '(Lsyl (bi1i (!! yb_stepJump m g b a j)) anr)
						(uses '(w) `(Lsyl (!! yg_layoutWord b w) (iand ,(fst (block 4)) (iand (La1i (ax_mp yg_setS yg_prSet)) ,(snd (snd 'anr)))))
							`(Lmpd (Lsyl (!! yg_toI j) (iand
									(Lsyl (yg_second ,(n 0) ,any-state) (iand ,(at 5 2) ,(fst (at 5 4)))) (Lsyl (!! yg_blockI b) (iand anr ,in))))
								(Lsyl (!! yg_jiTo k n g a w m h r) (iand (iand ,(sel (up 5) 'anl 'anr) ,(env 5)) (iand
									(iand (Lmpd anr (Lsyl yg_wordCodeAt ,(fst (code 5))))
										(sylc (!! yg_entersAt k h) ,(sel (code 5) 'anr 'anl) (iand (Lsyl yg_predIn ,(sel (up 5) 'anl 'anr)) ,(snd (at 5 1)))))
									,(fst (at 5 1)))))))))))
		(theorem F yg_djPC ((P L Q R class) (k n set) (G B K A G2 B2 K2 A2 class))
			#"((G = G2 /\ B = B2) /\ K = K2) /\ A = A2 -> (yg_djP P L Q R k n G B K A <-> yg_djP P L Q R k n G2 B2 K2 A2)" (proof (by congr)))
		(theorem F yg_djOkC ((P L R class) (n set) (G B K A G2 B2 K2 A2 class))
			#"((G = G2 /\ B = B2) /\ K = K2) /\ A = A2 -> (yg_ok P L n R G (yb_jump B A) <-> yg_ok P L n R G2 (yb_jump B2 A2))" (proof (by congr)))
		(theorem F yg_djAll ((P L Q R G B K A class) (bound k n set))
			#"yg_djP P L Q R k n G B K A -> yg_ok P L n R G (yb_jump B A)"
			(for-classes `((g (Lsyl yg_envIs ,(sel 'anr 'anl 'anl 'anl))) (b ,(sel 'anr 'anr 'anr 'anr 'anl))
					(i ,(sel 'anr 'anr 'anr 'anr 'anr 'anl)) (a ,(sel 'anr 'anr 'anr 'anr 'anr 'anr)))
				'yg_djPC 'yg_djOkC '(!! yg_djSets k n g b i a)))
		(theorem F yg_wordCodeC ((P L B S Q T class) (n set)) #"S = T -> (yg_wordCode P L n B S Q <-> yg_wordCode P L n B T Q)" (proof (by congr)))
		(theorem F yg_typeC ((P B S K T class)) #"S = T -> (pr B (pr S K) e. P <-> pr B (pr T K) e. P)" (proof (by congr)))
		(theorem F yg_djOk ((P L S K Q R G B A class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set B /\ (yg_set K /\ yg_set A)) -> yb_layout P L /\ (pr B (pr S K) e. P /\ (yb_argsOk G A /\ S = yb_types (yb_args G A))) -> yg_wordCode P L n B S Q -> yg_enters n R (yb_args G A) Q -> yg_ok P L n R G (yb_jump B A)"
			(let ((types (sel (at 5 2) 'anr 'anr 'anr)))
				`(exp (exp (exp (exp (!! yg_okPred n k an4l (Lsyl (!! yg_djAll k n) (iand anr (iand
					(iand (iand ,(fst (at 5 1)) ,(sel (at 5 2) 'anr 'anr 'anl)) (iand ,(fst (at 5 2)) (mpbid (Lsyl yg_typeC ,types) ,(sel (at 5 2) 'anr 'anl))))
					(iand (mpbid (Lsyl yg_wordCodeC ,types) ,(at 5 3)) (iand ,(at 5 4) ,(snd (at 5 1))))))))))))))
		(theorem F pub yg_okJump ((P L S K Q R G B A class) (bound n w set))
			#"finiteNat n -> yg_env G /\ (yg_set B /\ (yg_set K /\ yg_set A)) -> yb_layout P L /\ (pr B (pr S K) e. P /\ (yb_argsOk G A /\ S = yb_types (yb_args G A))) -> A. w (pr B w e. L -> yg_code P L n S w Q) -> yg_enters n R (yb_args G A) Q -> yg_ok P L n R G (yb_jump B A)"
			'(!! yg_djOk n))

		# Ops that only give a value
		(theorem F yg_givesSome ((P L G F U class) (bound v set)) #"yg_gives P L G F U -> E. v v ec. U" (named 'anll))
		(theorem F yg_givesNe ((P L G F U class) (bound v set)) #"yg_gives P L G F U -> v ec. U -> ~ v = mz" (named '(Lsyl (!! eal v) anlr)))
		(theorem F yg_givesAt ((P L G F U class) (bound m v u e set)) #"yg_gives P L G F U -> (yb_op P L F G m v u e <-> e = mz /\ (u = m /\ v ec. U))"
			'(Lsyl (!! eal e) (Lsyl (!! eal u) (Lsyl (!! eal v) (Lsyl (!! eal m) anr)))))
		(def F local yg_after ((P L class) (n set) (Q G X J U class) (dummy v set)) wff #"A. v (v ec. U -> yg_ok P L n Q (yb_set G X v) J)")
		(theorem F yg_afterAt ((P L Q G X J U class) (n set) (bound v set)) #"yg_after P L n Q G X J U -> v ec. U -> yg_ok P L n Q (yb_set G X v) J" '(!! eal v))
		(theorem F yg_afterLess ((P L Q G X J U class) (bound k n set)) #"finiteNat k /\ zSucc k n -> yg_after P L n Q G X J U -> yg_after P L k Q G X J U"
			(named '(exp (!! iald v (exp (sylc (!! yg_okLess k n) anll (Lmpd anr (Lsyl (!! yg_afterAt v) anlr))))))))
		(def F local yg_leP ((P L Q U class) (k n set) (G X F J class)) wff
			#"(finiteNat k /\ zSucc k n) /\ (((yg_env G /\ yg_gives P L G F U) /\ (yg_set X /\ (yg_set F /\ yg_set J))) /\ yg_after P L k Q G X J U)")
		(theorem F yg_leSets ((P L Q U class) (bound k n g x f j set)) #"yg_leP P L Q U k n g x f j -> yg_ok P L n Q g (yb_let x f j)"
			(let ((gives (λ (d) (sel (up d) 'anr 'anl 'anl 'anr))))
				(by-steps
					(uses '(v) `(Lsyl (!! yg_givesSome v) ,(gives 1)) `(!! opsUse e (La1i ,(n 0)) (!! opsUse u (La1i yg_setS)
						,(some-step (pS V V 'yg_putSet V) '(!! yb_stepLet m g x f j e v u)
							(ex '(e v u) `(iand anr (iand (mpbird (Lsyl (!! yg_givesAt m v u e) ,(gives 5)) (iand ,(at 5 3) (iand ,(at 5 4) ,(at 5 2))))
								(Lmpd ,(at 5 2) (Lsyl (!! yg_givesNe v) ,(gives 5))))))))))
					(uses '(d v u) '(Lsyl (bi1i (!! yb_stepLet m g x f j d v u)) anr)
						(note `(mpbid (Lsyl (!! yg_givesAt m v u d) ,(gives 4)) ,(fst (snd 'anr)))
							`(Lsyl (!! yg_okNext m h) (iand
								(iand ,(at 5 1) (Lmpd ,(snd (snd 'anr)) (Lsyl (!! yg_afterAt v) ,(sel (up 5) 'anr 'anr))))
								(mEqTrd (Lsyl (yg_second yg_setS ,(pS V 'yg_putSet V)) (iand ,(at 5 2) ,(fst (at 5 4))))
									(Lsyl yg_stC (iand ,(fst (snd 'anr)) (La1i mEqId)))))))))))
		(theorem F yg_lePC ((P L Q U class) (k n set) (G X F J G2 X2 F2 J2 class))
			#"((G = G2 /\ X = X2) /\ F = F2) /\ J = J2 -> (yg_leP P L Q U k n G X F J <-> yg_leP P L Q U k n G2 X2 F2 J2)" (proof (by congr)))
		(theorem F yg_leOkC ((P L Q class) (n set) (G X F J G2 X2 F2 J2 class))
			#"((G = G2 /\ X = X2) /\ F = F2) /\ J = J2 -> (yg_ok P L n Q G (yb_let X F J) <-> yg_ok P L n Q G2 (yb_let X2 F2 J2))" (proof (by congr)))
		(theorem F yg_leAll ((P L Q U G X F J class) (bound k n set)) #"yg_leP P L Q U k n G X F J -> yg_ok P L n Q G (yb_let X F J)"
			(for-classes `((g (Lsyl yg_envIs ,(sel 'anr 'anl 'anl 'anl))) (x ,(sel 'anr 'anl 'anr 'anl))
					(f ,(sel 'anr 'anl 'anr 'anr 'anl)) (j ,(sel 'anr 'anl 'anr 'anr 'anr)))
				'yg_lePC 'yg_leOkC '(!! yg_leSets k n g x f j)))
		(theorem F yg_leOk ((P L Q G X F J U class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set X /\ (yg_set F /\ yg_set J)) -> yg_gives P L G F U -> yg_after P L n Q G X J U -> yg_ok P L n Q G (yb_let X F J)"
			`(exp (exp (exp (!! yg_okPred n k an3l (Lsyl (!! yg_leAll k n) (iand anr (iand
				(iand (iand ,(fst (at 4 1)) ,(at 4 2)) ,(snd (at 4 1))) (sylc (!! yg_afterLess k n) anr anlr)))))))))
		(theorem F pub yg_okLet ((P L Q G X F J U class) (bound n v set))
			#"finiteNat n -> yg_env G /\ (yg_set X /\ (yg_set F /\ yg_set J)) -> yg_gives P L G F U -> A. v (v ec. U -> yg_ok P L n Q (yb_set G X v) J) -> yg_ok P L n Q G (yb_let X F J)"
			'(!! yg_leOk n))

		(theorem F yg_justAt ((V class) (v set)) #"v ec. yg_just V <-> v = V" '(!! mBeta x (Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F yg_justC ((V W class)) #"V = W -> yg_just V = yg_just W" (proof (by congr)))
		(theorem F yg_giveC ((P L G F U F2 U2 class)) #"F = F2 /\ U = U2 -> (yg_gives P L G F U <-> yg_gives P L G F2 U2)" (proof (by congr)))
		(theorem F yg_constSets ((P L G class) (bound n x set)) #"yb_bits n x -> yg_gives P L G (yb_const n x) (yg_just (pr (yb_bv n) x))"
			(named '(iand (iand (!! opsUse w yg_wordSet (!! put v (exp (Lsyl (bi2i yg_justAt) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr))))))
					(!! iald v (exp (mpbird (noteqd (Lsyl Teqeq1 (Lsyl (bi1i yg_justAt) anr))) (Lsyl yg_wordNe anl)))))
				(!! iald m (!! iald v (!! iald u (!! iald e (bitrd (La1i yb_opConst) (aneq2d (aneq2d
					(ibid (La1i (Lsyl (bi2i yg_justAt) anr)) (exp (iand anl (Lsyl (bi1i yg_justAt) anr))))))))))))))
		(theorem F yg_constC2 ((N X N2 X2 class)) #"N = N2 /\ X = X2 -> pr (yb_bv N) X = pr (yb_bv N2) X2" (proof (by congr)))
		(theorem F yg_bitsC ((N X N2 X2 class)) #"N = N2 /\ X = X2 -> (yb_bits N X <-> yb_bits N2 X2)" (proof (by congr)))
		(theorem F pub yg_givesConst ((P L G N X class)) #"yb_bits N X -> yg_gives P L G (yb_const N X) (yg_just (pr (yb_bv N) X))"
			(let ((eqs `(iand ,(at 2 1) ,(at 2 2))))
				(named `(!! opsUse n (Lsyl yg_natSet (Lsyl anl anll)) (!! opsUse x (Lsyl (Lsyl yg_natSet anrl) anl)
					(mpbid (Lsyl yg_giveC (iand (Lsyl yg_constEq ,eqs) (Lsyl yg_justC (Lsyl yg_constC2 ,eqs)))) (Lsyl (!! yg_constSets n x) (mpbird (Lsyl yg_bitsC ,eqs) anll))))))))
		(theorem F yg_okPut ((P L Q G X J V W class) (n set)) #"V = W -> (yg_ok P L n Q (yb_set G X V) J <-> yg_ok P L n Q (yb_set G X W) J)" (proof (by congr)))
		(theorem F yg_afterJust ((P L Q G V J W class) (n set)) #"yg_ok P L n Q (yb_set G V W) J -> yg_after P L n Q G V J (yg_just W)"
			(named '(!! iald v (exp (mpbird (Lsyl yg_okPut (Lsyl (bi1i yg_justAt) anr)) anl)))))
		(theorem F pub yg_okConst ((P L Q G V N X J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set V /\ yg_set J) -> yb_bits N X -> yg_ok P L n Q (yb_set G V (pr (yb_bv N) X)) J -> yg_ok P L n Q G (yb_let V (yb_const N X) J)"
			`(exp (exp (exp (Lmpd (Lsyl yg_afterJust anr) (Lmpd (Lsyl yg_givesConst anlr) (Lmpd
				(iand ,(fst (at 3 1)) (iand ,(sel (at 3 1) 'anr 'anl) (iand (Lsyl (Lsyl yg_prSet (Lsyl yg_prSet (Lsyl yg_prSet (Lsyl yg_natSet anrl)))) anlr) ,(sel (at 3 1) 'anr 'anr))))
				(Lsyl (!! yg_leOk n) an3l))))))))

		# The value of `yb_addr` is the word that the layout gives the block, with its types
		(def F local yg_wordsOf ((L B S class) (dummy v w set)) class #"{v | E. w (pr B w e. L /\ v = pr (yb_code S) w)}")
		(theorem F yg_wordsAt ((L B S class) (v set) (bound w set)) #"v ec. yg_wordsOf L B S <-> E. w (pr B w e. L /\ v = pr (yb_code S) w)"
			'(!! mBeta x (!! exeqd w (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F yg_sameTypes ((P L class) (bound b w s k i j set))
			#"(yb_layout P L /\ pr b w e. L) /\ (pr b (pr s k) e. P /\ pr b (pr i j) e. P) -> i = s"
			(let ((at-c `(Lsyl yg_prEq1 (opsSym ,(at 3 3)))))
				`(!! opsUse d (La1i ,(pS V V)) (!! opsUse e (La1i ,(pS V V)) (!! opsUse c (La1i yg_setS) ,(fst (inj V V V V `(mEqTrd (opsSym ,(at 3 1)) (mEqTrd
					(Lmpd (sylc yg_elL (sylc yg_prEq (opsSym ,(at 3 3)) (opsSym ,(at 3 2))) ,(sel (up 3) 'anr 'anl))
						(Lmpd (sylc yg_elL (Lsyl yg_prEq2 (opsSym ,(at 3 1))) ,(sel (up 3) 'anr 'anr))
							(Lmpd (sylc yg_elL ,at-c ,(sel (up 3) 'anl 'anr)) (Lmpd ,(sel (up 3) 'anl 'anr) (Lsyl (!! yg_layoutOne b c w d e) ,(sel (up 3) 'anl 'anl))))))
					,(at 3 2))))))))))
		(theorem F yg_codeValC ((S T W class)) #"S = T -> pr (yb_code S) W = pr (yb_code T) W" (proof (by congr)))
		(theorem F yg_codeSet ((S class)) #"yg_set S -> yg_set (yb_code S)" 'yg_prSet)
		(theorem F yg_addrInv ((P L class) (bound b s k i j w set) (v set))
			#"yb_layout P L /\ pr b (pr s k) e. P -> E. i E. j E. w ((pr b (pr i j) e. P /\ pr b w e. L) /\ v = pr (yb_code i) w) -> v ec. yg_wordsOf L b s"
			(list 'Lcom12 (el-ex '(i j w) (leaf `(Lsyl (bi2i (!! yg_wordsAt w)) (Lsyl (!! iex w) (iand ,(sel 'anr 'anl 'anr) (mEqTrd ,(snd 'anr)
				(Lsyl yg_codeValC (Lsyl (!! yg_sameTypes b w s k i j) (iand (iand ,(sel (up 1) 'anl) ,(sel 'anr 'anl 'anr)) (iand ,(sel (up 1) 'anr) ,(sel 'anr 'anl 'anl)))))))))))))
		(theorem F yg_addrSets ((P L G class) (bound b s k set)) #"yb_layout P L /\ pr b (pr s k) e. P -> yg_gives P L G (yb_addr b) (yg_wordsOf L b s)"
			`(iand (iand
					,(uses '(w) '(Lsyl (!! yg_layoutWord b w) (iand anl (iand (La1i (ax_mp yg_setS yg_prSet)) anr)))
						`(!! opsUse t (La1i (ax_mp yg_setS yg_prSet)) (!! put v (exp (Lsyl (bi2i (!! yg_wordsAt w)) (Lsyl (!! iex w)
							(iand ,(sel 'anr 'anl 'anr) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)))))))))
					(!! iald v (exp ,(uses '(w) '(Lsyl (bi1i (!! yg_wordsAt w)) anr) '(mpbird (noteqd (Lsyl Teqeq1 anrr)) (La1i (ax_mp (ax_mp yg_setS yg_codeSet) yg_prNe)))))))
				(!! iald m (!! iald v (!! iald u (!! iald e (ibid
					(exp ,(note '(Lsyl (bi1i (!! yb_opAddr i j w)) anr)
						`(iand ,(fst 'anr) (iand ,(sel 'anr 'anr 'anl) (Lmpd ,(sel 'anr 'anr 'anr) (Lsyl (!! yg_addrInv b s k i j w) anll))))))
					(exp (Lsyl (bi2i (!! yb_opAddr s k w)) (iand ,(fst 'anr) (iand ,(sel 'anr 'anr 'anl) ,(uses '(c) `(Lsyl (bi1i (!! yg_wordsAt c)) ,(sel 'anr 'anr 'anr))
						(let ((back '(Lsyl yg_prEq2 (opsSym (Lsyl (bi2i mSetEq) anl)))))
							(ex '(s k) `(!! put w (exp (iand (iand ,(sel 'anr 'anl 'anl 'anr) (sylc yg_elL ,back ,(sel 'anr 'anr 'anl))) (mEqTrd ,(sel 'anr 'anr 'anr) ,back))))))))))))))))))
		(theorem F yg_blockC3 ((P B S K B2 S2 K2 class)) #"(B = B2 /\ S = S2) /\ K = K2 -> (pr B (pr S K) e. P <-> pr B2 (pr S2 K2) e. P)" (proof (by congr)))
		(theorem F yg_wordsC ((L B S B2 S2 class)) #"B = B2 /\ S = S2 -> yg_wordsOf L B S = yg_wordsOf L B2 S2" (proof (by congr)))
		(theorem F yg_givesAddr ((P L G B S K class))
			#"yb_layout P L /\ (pr B (pr S K) e. P /\ (yg_set B /\ (yg_set S /\ yg_set K))) -> yg_gives P L G (yb_addr B) (yg_wordsOf L B S)"
			(named `(!! opsUse b (Lsyl anl anrr) (!! opsUse s (Lsyl (Lsyl anrl anrr) anl) (!! opsUse k (Lsyl (Lsyl anrr anrr) anll)
				(mpbid (Lsyl yg_giveC (iand (Lsyl yg_addrEq ,(at 3 1)) (Lsyl yg_wordsC (iand ,(at 3 1) ,(at 3 2)))))
					(Lsyl (!! yg_addrSets b s k) (iand (Lsyl anl ,(up 3)) (mpbird (Lsyl yg_blockC3 (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (Lsyl anrl ,(up 3)))))))))))
		(def F local yg_atWords ((P L class) (n set) (Q G V B S J class) (dummy w set)) wff
			#"A. w (pr B w e. L -> yg_ok P L n Q (yb_set G V (pr (yb_code S) w)) J)")
		(theorem F yg_atWordsAt ((P L class) (n set) (Q G V B S J class) (bound w set))
			#"yg_atWords P L n Q G V B S J -> pr B w e. L -> yg_ok P L n Q (yb_set G V (pr (yb_code S) w)) J" '(!! eal w))
		(theorem F yg_afterWords ((P L class) (n set) (Q G V B S J class)) #"yg_atWords P L n Q G V B S J -> yg_after P L n Q G V J (yg_wordsOf L B S)"
			(named `(!! iald v (exp ,(uses '(w) '(Lsyl (bi1i (!! yg_wordsAt w)) anr)
				'(mpbird (Lsyl yg_okPut anrr) (Lmpd anrl (Lsyl (!! yg_atWordsAt w) anll))))))))
		(theorem F yg_addrOk ((P L Q G V B S K J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set V /\ yg_set J) -> yb_layout P L /\ (pr B (pr S K) e. P /\ (yg_set B /\ (yg_set S /\ yg_set K))) -> yg_atWords P L n Q G V B S J -> yg_ok P L n Q G (yb_let V (yb_addr B) J)"
			`(exp (exp (exp (Lmpd (Lsyl yg_afterWords anr) (Lmpd (Lsyl yg_givesAddr anlr) (Lmpd
				(iand ,(fst (at 3 1)) (iand ,(sel (at 3 1) 'anr 'anl) (iand (Lsyl (Lsyl yg_prSet yg_prSet) ,(sel (at 3 2) 'anr 'anr 'anl)) ,(sel (at 3 1) 'anr 'anr))))
				(Lsyl (!! yg_leOk n) an3l))))))))
		(theorem F pub yg_okAddr ((P L Q G V B S K J class) (bound n w set))
			#"finiteNat n -> yg_env G /\ (yg_set V /\ yg_set J) -> yb_layout P L /\ (pr B (pr S K) e. P /\ (yg_set B /\ (yg_set S /\ yg_set K))) -> A. w (pr B w e. L -> yg_ok P L n Q (yb_set G V (pr (yb_code S) w)) J) -> yg_ok P L n Q G (yb_let V (yb_addr B) J)"
			'(!! yg_addrOk n))
))
