(define-library (model yair bottom access)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt bkM-mul)
		(prefix (only (model yair bottom machine) F) model/yair/bottom/machine:)
		(prefix (only (logic seq ops) F) logic/seq/ops:)
		(prefix (only (logic word pow) F) logic/word/pow:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:))
	(export F el el-ex el-and el-or leaf ex wits inj pS ne sel pow2-num)
	(begin
		(define F (unit "model/yair/bottom/access"))
		(import-unit F model/yair/bottom/machine:F)
		(import-unit F logic/seq/ops:F)
		(import-unit F logic/word/pow:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(def F yg_set ((A class) (dummy a set)) wff #"E. a a = A")
		(def F yg_env ((G class) (dummy a v w set)) wff #"yg_set G /\ A. a A. v A. w (pr a v e. G -> pr a w e. G -> v = w)")

		# Eliminations prove X -> G -> Q, so that X, with its E., is in no context: `el` for a proof of X in G, `el-and` adds
		# A of A /\ B to G, `leaf` adds X
		(theorem F yg_andX ((A B G Q wff) (h #"B -> G /\ A -> Q")) #"A /\ B -> G -> Q" '(exp (sylc h (Lsyl anr anl) (iand anr (Lsyl anl anl)))))
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-and k) (list 'yg_andX k))
		(define (el-or . ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body) (foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (inj a b c d e) (list 'yg_prInjD a b c d e))
		(define (pS . xs) (let ((r (reverse xs))) (fold (λ (t x) (list 'yg_setP x t)) (car r) (cdr r))))
		(define V 'yg_setS)
		(define (n k) (list 'yg_setN (bkM-nat k)))
		(define (ne a b)
			(if (< a b) (list 'yg_ltNe (bkM-nat a) (bkM-lt a b)) (list 'mt 'Teqcom (list 'yg_ltNe (bkM-nat b) (bkM-lt b a)))))

		# Pairs of sets are sets and equal by their parts
		(theorem F yg_flip ((a b c set)) #"a =s b -> (c es. a <-> c es. b)" '(ibid ax_9 (Lsyl ax_9 eqcom)))
		(theorem F yg_singleAt ((a x set) (bound y set)) #"upair a a x <-> A. y (y es. x <-> y = a)"
			'(aleqi (bieq2 (bitr oridm (bicom mSetEq)))))
		(theorem F yg_doubleAt ((a b x set) (bound y set)) #"upair a b x <-> A. y (y es. x <-> (y = a \/ y = b))"
			'(aleqi (bieq2 (oreqi (bicom mSetEq) (bicom mSetEq)))))
		(theorem F yg_prC ((bound y set) (A B class) (s set))
			#"s ec. pr A B <-> A. y (y es. s <-> y = A) \/ A. y (y es. s <-> (y = A \/ y = B))"
			'(!! mBeta x (oreqd (!! aleqd y (bieq1d yg_flip)) (!! aleqd y (bieq1d yg_flip)))))
		(theorem F yg_prAt ((a b x set)) #"x ec. pr a b <-> upair a a x \/ upair a b x"
			'(bitr (!! yg_prC y) (oreqi (bicom (!! yg_singleAt y)) (bicom (!! yg_doubleAt y)))))
		(theorem F yg_upC ((a b u w set)) #"u =s w -> (upair a b u <-> upair a b w)" '(!! aleqd z (bieq1d yg_flip)))
		(theorem F yg_upIs ((a b s x set)) #"upair a b s -> (x =s s <-> upair a b x)"
			'(ibid (Lcom12 (bi2d yg_upC)) (Lcom12 upUnique)))
		(theorem F yg_upQ ((a b s t p set) (bound x set))
			#"upair a a s /\ upair a b t -> (upair s t p <-> A. x (x es. p <-> upair a a x \/ upair a b x))"
			'(!! aleqd x (bieq2d (bitrd (oreq1d (Lsyl yg_upIs anl)) (oreq2d (Lsyl yg_upIs anr))))))
		(theorem F yg_op ((a b p set)) #"zOp a b p <-> p = pr a b"
			'(bitr4
				(ibii (!! eex s (!! eex t (impbi yg_upQ)))
					(Lmpd (La1i pairExists) (!! eximd s (exp (Lmpd (La1i pairExists) (!! eximd t (exp
						(iand (iand anlr anr) (mpbird (Lsyl yg_upQ (iand anlr anr)) anll)))))))))
				(bitr df_cleq (!! aleqi x (bieq mMember yg_prAt)))))
		(theorem F yg_prEq ((A B C D class)) #"A = C -> B = D -> pr A B = pr C D"
			'(exp (!! mAbsCond x (oreqd (!! aleqd y (bieq2d (Lsyl Teqeq2 anl)))
				(!! aleqd y (bieq2d (oreqd (Lsyl Teqeq2 anl) (Lsyl Teqeq2 anr))))))))
		(theorem F yg_prEq1 ((A B C class)) #"A = B -> pr A C = pr B C" '(sylc yg_prEq Lid (La1i mEqId)))
		(theorem F yg_prEq2 ((A B C class)) #"B = C -> pr A B = pr A C" '(sylc yg_prEq (La1i mEqId) Lid))
		(theorem F yg_prInj ((a b c d set)) #"pr a b = pr c d -> a = c /\ b = d"
			'(!! opsUse p (La1i orderedPairExists) (Lsyl (anim (bi2i mSetEq) (bi2i mSetEq)) (sylc opInject anr
				(Lsyl (bi2i yg_op) (mEqTrd (Lsyl (bi1i yg_op) anr) anl))))))
		(theorem F yg_setS ((a set)) #"yg_set a" '(!! put x (a1d (bi2i mSetEq)) (! mEqId (cv a))))
		(theorem F yg_setN ((A class) (h #"pNat A")) #"yg_set A" '(ax_mp h (!! eximi a anr)))
		(theorem F yg_setP ((A B class) (ha #"yg_set A") (hb #"yg_set B")) #"yg_set (pr A B)"
			'(ax_mp tru (!! opsUse a (La1i ha) (!! opsUse b (La1i hb) (!! opsUse p (La1i orderedPairExists)
				(Lsyl (!! iex p) (mEqTrd (Lsyl (bi1i yg_op) anr) (sylc yg_prEq anllr anlr))))))))
		(theorem F yg_prInjD ((G wff) (A B C D class) (ha #"yg_set A") (hb #"yg_set B") (hc #"yg_set C") (hd #"yg_set D")
				(e #"G -> pr A B = pr C D"))
			#"G -> A = C /\ B = D"
			(proof
				(in #"(((G /\ a1 = A) /\ b1 = B) /\ c1 = C) /\ d1 = D -> a1 = c1 /\ b1 = d1"
					(Lsyl yg_prInj (mEqTrd (sylc yg_prEq an3lr anllr) (mEqTrd (Lsyl e an4l) (opsSym (sylc yg_prEq anlr anr))))))
				(!! opsUse a1 (La1i ha) (!! opsUse b1 (La1i hb) (!! opsUse c1 (La1i hc) (!! opsUse d1 (La1i hd)
					(iand (mEqTrd (opsSym an3lr) (mEqTrd (Lsyl anl in) anlr)) (mEqTrd (opsSym anllr) (mEqTrd (Lsyl anr in) anr)))))))))
		(theorem F yg_elL ((A B C class)) #"A = B -> A e. C -> B e. C" '(!! eximd x (anim1d (bi1d Teqeq2))))
		(theorem F yg_elC ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid yg_elL (Lsyl yg_elL Teqcom)))
		(theorem F yg_edge ((a b set) (R class)) #"iterEdge a b R <-> pr a b e. R" '(!! exeqi p (aneq1i yg_op)))
		(theorem F yg_relE ((bound a b set) (A B class) (P (wff a b)) (ha #"yg_set A") (hb #"yg_set B"))
			#"pr A B e. relationClass a b P -> E. a E. b ((a = A /\ b = B) /\ P)"
			'(!! eex x (imp (syl5 (bi1i relationBit) (!! eximd a (!! eximd b (exp (iand
				(yg_prInjD yg_setS yg_setS ha hb (mEqTrd (opsSym (Lsyl (bi1i yg_op) (Lsyl anl anr))) anl)) anrr))))))))
		(theorem F yg_relI ((bound a b set) (A B class) (P (wff a b)) (ha #"yg_set A") (hb #"yg_set B"))
			#"E. a E. b ((a = A /\ b = B) /\ P) -> pr A B e. relationClass a b P"
			'(!! opsUse x (La1i (yg_setP ha hb)) (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anr (Lsyl
				(bi2i relationBit) (Lmpd anl (Lsyl (!! eximd a (!! eximd b (exp (iand
					(Lsyl (bi2i yg_op) (mEqTrd anl (sylc yg_prEq (opsSym (Lsyl anl (Lsyl anl anr))) (opsSym (Lsyl anr (Lsyl anl anr)))))) anrr)))) anr))))))))
		(theorem F yg_singleC ((A class) (c s set) (bound y set)) #"A. y (y es. s <-> y = A) -> (c es. s <-> c = A)"
			'(!! get y (bi1d (bieqd elemEq (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F yg_doubleC ((A B class) (c s set) (bound y set)) #"A. y (y es. s <-> (y = A \/ y = B)) -> (c es. s <-> (c = A \/ c = B))"
			'(!! get y (bi1d (bieqd elemEq (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (Lsyl Teqeq1 (bi2i mSetEq)))))))
		# The 1st parts are equal even where the 2nd are no sets
		(theorem F yg_fst ((A B C D class) (ha #"yg_set A") (hc #"yg_set C")) #"pr A B = pr C D -> A = C"
			(wits '((a ha) (c hc) (s pairExists))
				(note `(mpbid (!! aleqd y (bieq2d (Lsyl Teqeq2 ,(at 3 1)))) (Lsyl (bi1i (!! yg_singleAt y)) ,(at 3 3)))
					(note
						`(Lsyl (bi1i (!! yg_prC y)) (mpbid (Lsyl (!! eal s) ,(up 4)) (Lsyl (bi2i (!! yg_prC y)) (orld anr))))
						`(mEqTrd
							(opsSym (mpbid (Lsyl (!! yg_singleC y) ,(at 5 4))
								,(split (at 5 5) `(mpbird (Lsyl (!! yg_singleC y) anr) ,(at 6 2))
									`(mpbird (Lsyl (!! yg_doubleC y) anr) (orld ,(at 6 2))))))
							,(at 5 2))))))
		(theorem F yg_tag ((G Q wff) (A B C D X class) (ha #"yg_set A") (hc #"yg_set C") (ne #"~ A = C") (e #"G -> X = pr A B")
				(f #"G -> X = pr C D"))
			#"G -> Q"
			'(sylc absurd (La1i ne) (Lsyl (yg_fst ha hc) (mEqTrd (opsSym e) f))))
		(theorem F yg_ltNe ((A B class) (n #"pNat A") (l #"paLT A B")) #"~ A = B" '(mt (mpbird ordLtCongR (La1i l)) (ordIrrefl n)))
		# A pair with a set as its 2nd part is a set and gives that part, whatever its 1st part is
		(theorem F yg_notA ((A class) (bound y set)) #"~ yg_set A -> ~ y = A" '(ax_mp (!! iex y) con3))
		(theorem F yg_prNo ((A B class) (s set) (bound y set))
			#"~ yg_set A -> (s ec. pr A B <-> A. y ~ y es. s \/ A. y (y es. s <-> y = B))"
			'(bitrd (La1i (!! yg_prC y)) (oreqd (!! aleqd y (Lsyl bibin2 yg_notA)) (!! aleqd y (bieq2d (Lsyl bior1 yg_notA))))))
		(theorem F yg_setExt ((a b set) (bound y set)) #"a =s b <-> A. y (y es. a <-> y es. b)"
			'(bitr (bicom mSetEq) (!! aleqi y (bieq mMember mMember))))
		(theorem F yg_prSetS ((A B class) (bound a b p set)) #"yg_set A /\ yg_set B -> yg_set (pr A B)"
			'(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (Lmpd (La1i (yg_setP yg_setS yg_setS)) (!! eximd p (exp
				(mEqTrd anr (sylc yg_prEq anllr anlr))))))))
		(theorem F yg_inj2S ((A class) (b c set) (bound a set)) #"yg_set A /\ pr A b = pr A c -> b = c"
			'(!! opsUse a anl (Lsyl anr (Lsyl yg_prInj (mEqTrd (sylc yg_prEq anr (La1i mEqId)) (mEqTrd (Lsyl anr anl) (opsSym (sylc yg_prEq anr (La1i mEqId)))))))))
		(theorem F yg_prSet ((A B class)) #"yg_set B -> yg_set (pr A B)"
			`(casesd
				(exp (Lsyl (!! yg_prSetS a b p) (iand anr anl)))
				# where A is no set, pr A B is {0, {B}}
				(exp (!! opsUse b anl (!! opsUse e (La1i emptySet) (!! opsUse s (La1i (! pairExists b b s))
					(!! opsUse p (La1i (! pairExists e s p)) (Lsyl (!! iex p) (!! iald x (bitr4d
						(bitrd (La1i mMember) (bitrd (Lsyl upAt anr) (oreqd
							(bitrd (La1i yg_setExt) (!! aleqd y (Lsyl bibin2 (Lsyl (!! eal y) ,(at 4 2)))))
							(bitrd (La1i yg_setExt) (!! aleqd y (bieq2d (bitrd (Lsyl upAt ,(at 4 3))
								(bitrd (La1i oridm) (bitrd (La1i (bicom mSetEq)) (Lsyl Teqeq2 ,(at 4 1)))))))))))
						(Lsyl (!! yg_prNo y) (Lsyl anr ,(up 4)))))))))))))
		(theorem F yg_inj2 ((A class) (b c set)) #"pr A b = pr A c -> b = c"
			`(casesd
				(exp (Lsyl (!! yg_inj2S a) (iand anr anl)))
				# {b} is in pr A b, so in pr A c, which has no set with b in it but {c}
				(exp (!! opsUse s (La1i (! pairExists b b s))
					,(split
						`(mpbid (Lsyl (!! yg_prNo y) ,(snd (up 1))) (mpbid (Lsyl bCEval ,(fst (up 1)))
							(mpbird (Lsyl (!! yg_prNo y) ,(snd (up 1))) (orrd (!! iald y
								(bitrd (Lsyl upAt anr) (bitrd (La1i oridm) (La1i (bicom mSetEq)))))))))
						`(sylc absurd (Lsyl (! get y b _ _ (bi1d (noteqd elemEq))) anr) (Lsyl upLeft ,(at 2 1)))
						`(mpbid (Lsyl (!! yg_singleC y) anr) (Lsyl upLeft ,(at 2 1))))))))

		# A class with all it has in 2 sets is a set
		(theorem F yg_inSome ((a t x set) (bound z set)) #"a es. t /\ x es. a -> E. z (x es. z /\ z es. t)"
			'(! put z a _ _ (exp (iand (mpbird (Lsyl yg_flip anl) (Lsyl anr anr)) (mpbird (Lsyl elemEq anl) (Lsyl anl anr))))))
		(def F local yg_un ((d t set) (dummy x z set)) wff #"A. x (E. z (x es. z /\ z es. t) -> x es. d)")
		(theorem F yg_unSet ((t set) (bound d set)) #"E. d yg_un d t" '(!! ax_un d x z))
		(theorem F yg_inUn ((d a t set) (bound x z set)) #"yg_un d t /\ a es. t -> x es. a -> x es. d"
			'(exp (Lmpd (Lsyl (!! yg_inSome z) (iand anlr anr)) (Lsyl (!! eal x) anll))))
		(def F local yg_two ((B G class) (q set) (dummy t set)) wff #"A. t (t ec. B -> t ec. G \/ t es. q)")
		(theorem F yg_setIn ((B G class) (q set) (bound t set)) #"yg_set G /\ yg_two B G q -> yg_set B"
			`(!! opsUse g anl (!! opsUse p (La1i (! pairExists g q p)) (!! opsUse d (La1i (!! yg_unSet d)) (Lsyl (!! bsSep s t)
				(!! iald t (syld (Lsyl (!! eal t) ,(snd (up 3))) (eord
					(syld (syl6 (bi1i mMember) (bi2d (Lsyl (!! eal t) ,(at 3 1)))) (Lsyl (!! yg_inUn t z) (iand anr (Lsyl upLeft ,(at 3 2)))))
					(Lsyl (!! yg_inUn t z) (iand anr (Lsyl upRight ,(at 3 2))))))))))))

		# Environments
		(theorem F yg_envIs ((G class)) #"yg_env G -> yg_set G" (named 'anl))
		(theorem F yg_envC ((G H class)) #"G = H -> (yg_env G <-> yg_env H)" (proof (by congr)))
		(theorem F yg_envAt ((G class) (a v w set)) #"yg_env G -> pr a v e. G -> pr a w e. G -> v = w"
			(let ((c1 '(Lsyl yg_prEq1 (bi2i mSetEq))))
				(named `(Lsyl (!! get a1 (bi1d (imeqd (Lsyl yg_elC ,c1) (imeqd (Lsyl yg_elC ,c1) (La1i Lbiid)))))
					(!! iald a1 (Lsyl (!! get v1 (bi1d (imeqd (Lsyl yg_elC (Lsyl yg_prEq2 (bi2i mSetEq))) (imeq2d (Lsyl Teqeq1 (bi2i mSetEq))))))
						(!! iald v1 (Lsyl (!! get w1 (bi1d (imeq2d (imeqd (Lsyl yg_elC (Lsyl yg_prEq2 (bi2i mSetEq))) (Lsyl Teqeq2 (bi2i mSetEq))))))
							(Lsyl (!! eal v1) (Lsyl (!! eal a1) anr))))))))))
		(theorem F yg_envU ((G T class) (a v w set)) #"yg_env G /\ (yb_at G a T v /\ yb_at G a T w) -> v = w"
			`(!! opsUse x (La1i (ax_mp yg_setS yg_prSet)) (!! opsUse y (La1i (ax_mp yg_setS yg_prSet)) (Lsyl yg_inj2
				(mEqTrd (opsSym anlr) (mEqTrd
					(Lmpd (sylc yg_elL (sylc yg_prEq (La1i mEqId) (opsSym anr)) (Lsyl anrr anll))
						(Lmpd (sylc yg_elL (sylc yg_prEq (La1i mEqId) (opsSym anlr)) (Lsyl anrl anll)) (Lsyl yg_envAt (Lsyl anl anll))))
					anr))))))
		(theorem F yg_putC ((A W A2 W2 X U G class))
			#"A = A2 /\ W = W2 -> ((A = X /\ W = U \/ ~ A = X /\ pr A W e. G) <-> (A2 = X /\ W2 = U \/ ~ A2 = X /\ pr A2 W2 e. G))"
			(proof (by congr)))
		(theorem F yg_putAt ((G X U class) (a w set)) #"pr a w e. yb_set G X U <-> (a = X /\ w = U \/ ~ a = X /\ pr a w e. G)"
			'(bitr (bicom yg_edge) (!! relationAt a1 w1 (exp (Lsyl yg_putC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F yg_putSet ((g x u set)) #"yg_set (yb_set g x u)"
			`(ax_mp tru (!! opsUse p (La1i orderedPairExists) (!! opsUse q (La1i (! pairExists p p q)) (Lsyl (!! yg_setIn t) (iand (La1i yg_setS)
				(!! iald t (exp ,(uses '(a w) '(Lsyl (bi1i relationBit) anr) (split (snd 'anr)
					`(orrd (mpbird (Lsyl upAt ,(at 5 2)) (orld (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl (bi1i yg_op) ,(fst (at 5 4)))
						(mEqTrd (sylc yg_prEq ,(fst 'anr) ,(snd 'anr)) (opsSym (Lsyl (bi1i yg_op) ,(at 5 1)))))))))
					`(orld (sylc bsAtMember ,(fst (at 5 4)) (Lsyl (bi2i yg_edge) ,(snd 'anr))))))))))))))
		(theorem F yg_envPutS ((g x u set)) #"yg_env g -> yg_env (yb_set g x u)"
			(let ((m (λ (p) `(Lsyl (bi1i yg_putAt) ,p))) (c1 (at 4 3)) (c2 (at 4 4)))
				(named `(iand (La1i yg_putSet) (!! iald a (!! iald v (!! iald w (exp (exp ,(split (m (at 2 1))
					(split (m (snd (up 1))) `(mEqTrd ,(snd c1) (opsSym ,(snd c2))) `(sylc absurd ,(fst c2) ,(fst c1)))
					(split (m (snd (up 1))) `(sylc absurd ,(fst c1) ,(fst c2))
						`(Lmpd ,(snd c2) (Lmpd ,(snd c1) (Lsyl yg_envAt ,(up 4)))))))))))))))
		(theorem F yg_putE ((G X U G2 X2 U2 class)) #"(G = G2 /\ X = X2) /\ U = U2 -> (yg_env (yb_set G X U) <-> yg_env (yb_set G2 X2 U2))"
			(proof (by congr)))
		(theorem F pub yg_envPut ((G X V class)) #"yg_env G /\ (yg_set X /\ yg_set V) -> yg_env (yb_set G X V)"
			`(!! opsUse g (Lsyl yg_envIs anl) (!! opsUse x (Lsyl anrl anl) (!! opsUse u (Lsyl anrr anll)
				(mpbid (Lsyl yg_putE (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
					(Lsyl yg_envPutS (mpbird (Lsyl yg_envC ,(at 3 1)) ,(fst (up 3)))))))))
		(theorem F pub yb_atNew ((G N T X class)) #"yg_set N /\ yg_set (pr T X) -> yb_at (yb_set G N (pr T X)) N T X"
			'(!! opsUse a anl (!! opsUse w (Lsyl anr anl) (sylc yg_elL (sylc yg_prEq anlr anr) (Lsyl (bi2i yg_putAt) (orld (iand anlr anr)))))))
		(theorem F pub yb_atOld ((G N V A T X class))
			#"yg_set A /\ yg_set (pr T X) -> ~ A = N -> yb_at G A T X -> yb_at (yb_set G N V) A T X"
			(let ((eq '(sylc yg_prEq anlr anr)))
				`(exp (exp (!! opsUse a (Lsyl anl anll) (!! opsUse w (Lsyl (Lsyl anr anll) anl) (sylc yg_elL ,eq (Lsyl (bi2i yg_putAt) (orrd (iand
					(mpbird (noteqd (Lsyl Teqeq1 anlr)) (Lsyl anlr anll)) (sylc yg_elL (opsSym ,eq) (Lsyl anr anll))))))))))))
		(theorem F yg_natSet ((A class)) #"pNat A -> yg_set A" '(!! eximi a anr))
		(theorem F pub yg_wordSet ((N X class)) #"yb_bits N X -> yg_set (pr (yb_bv N) X)" '(Lsyl yg_prSet (Lsyl yg_natSet anrl)))
		(theorem F yg_inNe ((bound s set) (C class)) #"s ec. C -> ~ C = mz" '(mpi mNoBits (Lsyl con3 (Lcom12 (bi1d (!! eal s))))))
		(theorem F yg_prNe ((A B class)) #"yg_set A -> ~ pr A B = mz"
			`(!! opsUse a Lid (!! opsUse s (La1i (! pairExists a a s)) (Lsyl (!! yg_inNe s) (Lsyl (bi2i (!! yg_prC y)) (orld
				(mpbid (!! aleqd y (bieq2d (Lsyl Teqeq2 ,(at 2 1)))) (Lsyl (bi1i (!! yg_singleAt y)) anr))))))))
		(theorem F yg_wordNe ((N X class)) #"yb_bits N X -> ~ pr (yb_bv N) X = mz" '(Lsyl yg_prNe (Lsyl yg_prSet (Lsyl yg_natSet (Lsyl anl anll)))))

		# What a store leaves is in the old memory or a pair of numbers
		(theorem F pub yg_writeSet ((M A W K class)) #"yg_set M -> pNat A /\ bytes_seq W K -> yg_set (seq_write M A W K)"
			(let ((fin (λ (x p) `(mpbird (Lsyl (!! omegaFinite ,x) ,(at 6 1)) ,p))) (e (fst 'anr)))
				`(exp (!! opsUse o (La1i (!! omegaExists o)) (!! opsUse p (La1i (!! powerBound p)) (!! opsUse q (La1i (!! powerBound q))
					(Lsyl (!! yg_setIn t) (iand ,(fst (up 3)) (!! iald t (exp ,(el '(Lsyl (bi1i relationBit) anr) (el-ex '(i b) (el-and (el-or
						(el-ex '(j) (leaf `(orrd (Lmpd ,(at 6 5) (bsOp ,(at 6 2) ,(at 6 3)
							,(fin 'i `(bytes_catFin (sylc pAddNat ,(fst (snd (up 6))) (Lsyl indNatCv ,(fst (fst e)))) ,(snd e)))
							,(fin 'b `(Lsyl anl (anrd (sylc (!! bytes_bound j b) ,(snd (snd (up 6))) ,(snd 'anr))))))))))
						(leaf `(orld (sylc bsAtMember ,(at 6 5) ,(snd 'anr))))))))))))))))))

		# A power of 256 is positive
		(theorem F yw_clel ((a b set) (C class)) #"a =s b -> (a ec. C <-> b ec. C)" '(ibid ax_8b (Lsyl ax_8b eqcom)))
		(def F local yw_in ((P class) (dummy n v set)) class #"relationClass n v (v ec. P)")
		(theorem F yw_inAt ((P class) (n v set)) #"iterEdge n v (yw_in P) <-> v ec. P" '(!! relationAt aux1 aux2 (a1i yw_clel)))
		(theorem F yw_reach ((G wff) (bound v w set) (R P class) (x n y set) (step #"(G /\ v ec. P) /\ iterEdge v w R -> w ec. P"))
			#"(G /\ x ec. P) /\ foldVal x R n y -> y ec. P"
			`(Lsyl (bi1i yw_inAt) @ sylc foldInduction
				(iand (!! iald e @ exp @ Lsyl (bi2i yw_inAt) ,(snd (up 2)))
					(!! iald i @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i yw_inAt) @ Lsyl step @ iand
						(iand ,(fst (up 4)) (Lsyl (bi1i yw_inAt) ,(at 3 1))) anr)) anr))
		(def F local yw_pos ((dummy v set)) class #"{v | finiteNat v /\ paLT mz v}")
		(theorem F yw_posAt ((v set)) #"v ec. yw_pos <-> finiteNat v /\ paLT mz v" '(!! mBeta x @ aneqd bFin (Lsyl ordLtCongR (bi2i mSetEq))))
		(theorem F yw_pos8 () #"paLT mz word_mod8" (bkM-lt 0 256))
		(theorem F yw_posMul ((B class) (v w set) (hn #"pNat B") (hp #"paLT mz B")) #"v ec. yw_pos /\ w = pMul v B -> w ec. yw_pos"
			(let ((one '(La1i (ax_mp pZeroNat pSuccNat))) (nd `(Lsyl indNatCv ,(fst (at 2 1)))) (nf `(Lsyl indNatCv ,(fst 'anr))))
				`(Lsyl (bi2i yw_posAt) @ iand
					(bytes_catFin (sylc pMulNat (Lsyl indNatCv ,(fst '(Lsyl (bi1i yw_posAt) anl))) (La1i hn)) (opsSym anr))
					(mpbird (Lsyl ordLtCongR anr) @ !! opsUse d ,(snd '(Lsyl (bi1i yw_posAt) anl)) @ !! opsUse f (La1i hp) @
						word_ltI (sylc pAddNat ,nf (sylc pMulNat ,nd (La1i hn))) @ mEqTrd
						(opsSym (Daddass ,one ,nf (sylc pMulNat ,nd (La1i hn)))) @ mEqTrd
						(Lsyl Taddeq1 @ mEqTrd ,(snd 'anr) (opsSym (Dmul11 (La1i hn)))) @ mEqTrd
						(opsSym (Daddmul ,one ,nd (La1i hn))) (Lsyl Tmuleq1 ,(snd (at 2 1)))))))
		(theorem F yw_posPow ((i k set)) #"word_power word_mod8 i k -> paLT mz k"
			`(!! eex u @ Lsyl ,(snd '(bi1i yw_posAt)) @ Lsyl
				(!! yw_reach v w (Lsyl (yw_posMul word_mod8Nat yw_pos8) @ iand (Lsyl anr anl) (Lsyl (bi1i word_scaleEdge) anr))) @ iand
				(iand (La1i tru) (Lsyl (bi2i yw_posAt) @ iand (bytes_catFin (La1i (ax_mp pZeroNat pSuccNat)) (opsSym anl))
					(mpbird (Lsyl ordLtCongR anl) (La1i (ax_mp pZeroNat ordLtSuccSelf))))) anr))

		# There is exactly 1 octet at each place of a number
		(theorem F yw_carry
			((G H wff) (M Q R B C class) (nm #"G -> pNat M") (nq #"G -> pNat Q") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(lt #"G -> paLT Q R") (bm #"G -> paLT B M") (e #"G -> pAdd (pMul Q M) B = pAdd (pMul R M) C"))
			#"G -> H"
			(let ((dm '(sylc pMulNat (Lsyl indNatCv anrl) (anwl nm))) (qm '(sylc pMulNat (anwl nq) (anwl nm))))
				`(!! opsUse d lt @ word_noUp (anwl nb) (sylc pAddNat ,dm (anwl nc)) (anwl bm) @ opsSym @ Lmpd
					(mEqTrd (anwl e) @ mEqTrd (Lsyl Taddeq1 @ Lsyl Tmuleq1 @ opsSym anrr) @ mEqTrd
						(Lsyl Taddeq1 @ Daddmul (Lsyl pSuccNat @ anwl nq) (Lsyl indNatCv anrl) (anwl nm)) @
						mEqTrd (Lsyl Taddeq1 @ Lsyl Taddeq1 @ DmulS1 (anwl nq) (anwl nm)) @ mEqTrd
						(Daddass (sylc pAddNat ,qm (anwl nm)) ,dm (anwl nc)) (Daddass ,qm (anwl nm) (sylc pAddNat ,dm (anwl nc)))) @ Lmpd
					,qm @ sylc word_cancel (anwl nb) (sylc pAddNat (anwl nm) (sylc pAddNat ,dm (anwl nc))))))
		(theorem F yw_quo ((x k q p set))
			#"(finiteNat k /\ (finiteNat q /\ finiteNat p)) /\ (word_div x k q /\ word_div x k p) -> q =s p"
			(let ((nat (λ (p) (list 'Lsyl 'indNatCv p))))
				(uses '(r) (fst 'anr)
					(uses '(s) (snd (snd (up 1)))
						(let
							((nk (nat (fst (fst (up 2))))) (nq (nat (fst (snd (fst (up 2)))))) (np (nat (snd (snd (fst (up 2))))))
								(nr (nat (fst (fst (at 2 1))))) (ns (nat (fst (fst 'anr)))) (lr (snd (fst (at 2 1)))) (ls (snd (fst 'anr)))
								(e `(mEqTrd ,(snd (at 2 1)) (opsSym ,(snd 'anr)))))
							`(Lsyl (bi1i mSetEq) @ Lmpd (sylc word_compare ,nq ,np) @ eord
								(exp @ Lmpd (bytes_leCases (anwl ,np) anr) @ eord (exp @ opsSym anr)
									(exp @ yw_carry (anwll ,nk) (anwll ,np) (anwll ,ns) (anwll ,nr) anr (anwll ,ls) (opsSym @ anwll ,e)))
								(exp @ yw_carry (anwl ,nk) (anwl ,nq) (anwl ,nr) (anwl ,ns) anr (anwl ,lr) (anwl ,e))))))))
		(theorem F yw_divK ((X K M Q class)) #"K = M -> (word_div X K Q <-> word_div X M Q)"
			'(!! exeqd r @ aneqd (aneq2d ordLtCongR) (Teqeq1d (Lsyl Taddeq1 Tmuleq2))))
		(theorem F yw_octet ((x set) (bound i b set)) #"finiteNat x /\ finiteNat i -> E. b word_octet x i b"
			(let ((rem (λ (p) `(Lmpd (Lsyl indNatCv ,p) (La1i (ax_mp yw_pos8 (ax_mp word_mod8Nat word_remTotal)))))))
				(with-dummies (l p) `(casesd
					(exp @ Lmpd ,(rem (fst 'anl)) @ !! eximd b @ exp @ iand (iand ,(up 2) ,(fst 'anr)) (orld (iand ,(at 2 1) ,(snd 'anr))))
					(exp
						,(uses '(k) `(Lsyl (ax_mp word_mod8Nat word_powerFiniteTotal) ,(snd 'anl))
							(uses '(r)
								`(Lmpd (Lsyl indNatCv ,(fst (up 2))) @ sylc word_remTotal (Lsyl indNatCv ,(fst 'anr)) (Lsyl yw_posPow ,(snd 'anr)))
								(uses '(q) (snd (snd 'anr))
									`(Lmpd ,(rem (fst 'anr)) @ !! eximd b @ exp @ iand (iand ,(up 5) ,(fst 'anr)) @ orrd @ iand ,(at 5 1)
										,(ex '(k q)
											`(iand
												(iand (iand (iand ,(fst (at 5 2)) ,(fst (at 5 4))) ,(snd (at 5 2)))
													(Lsyl (!! iex r) (iand (iand ,(fst (at 5 3)) ,(fst (snd (at 5 3)))) ,(snd (at 5 4)))))
												,(snd 'anr))))))))))))
		(theorem F yw_octetBelow ((x b set) (bound i set)) #"word_octet x i b -> word_below word_mod8 b"
			(with-dummies (l p) `(iand ,(snd 'anl)
				,(el 'anr (el-or (leaf (fst (snd 'anr))) (el-and (el-ex '(k q) (leaf (fst (snd 'anr))))))))))
		(theorem F yw_octetOne ((x b c set) (bound i set)) #"word_octet x i b /\ word_octet x i c -> b =s c"
			(lets
				((nb (λ (d) `(Lsyl indNatCv ,(snd (fst (fst (up d)))))))
					(nc (λ (d) `(Lsyl indNatCv ,(snd (fst (snd (up d))))))))
				(with-dummies (k1 q1 k2 q2 k3 q3 k4 q4 k5 q5) (el '(Lsyl anr anl)
					(el-or
						(leaf
							(el (snd (snd (up 1)))
								(el-or
									(leaf `(Lsyl (bi1i mSetEq) @ word_uniqueD (La1i word_mod8Nat) ,(nb 2) ,(nc 2) ,(snd (at 2 1)) ,(snd 'anr)))
									(el-and (el-ex '(k q) (leaf `(sylc absurd ,(at 3 2) ,(fst (at 3 1)))))))))
						(el-and
							(el-ex '(k q)
								(leaf
									(el (snd (snd (up 2)))
										(el-or (leaf `(sylc absurd ,(at 3 1) ,(fst 'anr)))
											(el-and
												(el-ex '(l p)
													(leaf
														(let ((h (λ (d i . path) (fold (λ (p s) (list 'Lsyl s p)) (at d i) path))))
															(note
																`(Lmpd ,(h 4 4 'anl 'anl 'anr) @ Lmpd ,(h 4 2 'anl 'anl 'anr) @ Lsyl word_powerUnique
																	,(snd (fst (fst (fst (up 4))))))
																(note
																	`(Lsyl yw_quo @ iand
																		(iand ,(h 5 2 'anl 'anl 'anl 'anl) (iand ,(h 5 2 'anl 'anl 'anl 'anr) ,(h 5 4 'anl 'anl 'anl 'anr)))
																		(iand ,(h 5 2 'anl 'anr)
																			(mpbird (Lsyl yw_divK (Lsyl (bi2i mSetEq) anr)) ,(h 5 4 'anl 'anr))))
																	`(Lsyl (bi1i mSetEq) @ word_uniqueD (La1i word_mod8Nat) ,(nb 6) ,(nc 6) ,(h 6 2 'anr)
																		(mpbird (Lsyl word_remCongT (Lsyl (bi2i mSetEq) anr)) ,(h 6 4 'anr)))))))))))))))))))

		# The octets of a word
		(theorem F yw_leRaw ((K X class) (i b set) (bound x set))
			#"iterEdge i b (mem_raw_le K X) <-> word_below K i /\ E. x (x = X /\ word_octet x i b)"
			'(!! relationAt aux1 aux2 @ exp @ aneqd (Lsyl seq_belowCong anl) (!! exeqd x @ aneq2d (word_octetCong (La1i eqid) anl anr))))
		(theorem F yw_leAt ((K X class) (y i b set)) #"y = X -> (iterEdge i b (mem_raw_le K X) <-> word_below K i /\ word_octet y i b)"
			'(bitrd (La1i (!! yw_leRaw x)) @ aneq2d @ ibid
				(Lcom12 @ !! eex x @ Lcom12 @ exp @ mpbid
					(word_octetCong (Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anl anr) (opsSym anl)) (La1i eqid) (La1i eqid)) anrr)
				(exp @ Lmpd (La1i yg_setS) @ !! eximd x @ exp @ iand (mEqTrd anr anll)
					(mpbird (word_octetCong (Lsyl (bi1i mSetEq) anr) (La1i eqid) (La1i eqid)) anlr))))
		(theorem F yw_leSeq ((K X class) (y set)) #"(pNat K /\ finiteNat y) /\ y = X -> bytes_seq (mem_raw_le K X) K"
			(let ((le (λ (d p) `(mpbid (Lsyl yw_leAt ,(snd (up d))) ,p))))
				(with-dummies (x)
					`(iand
						(iand
							(iand
								(iand ,(fst 'anl) (!! iald t @ exp @ Lsyl (!! eximi i @ !! eximi b anl) (Lsyl (bi1i relationBit) anr)))
								(!! iald i @ exp @ Lmpd (Lsyl (!! yw_octet i b) (iand ,(snd (fst (up 1))) ,(fst 'anr))) @ !! eximd b @
									exp @ mpbird (Lsyl yw_leAt ,(snd (up 2))) (iand ,(at 2 1) anr)))
							(!! iald i @ !! iald b @ exp @ iand ,(fst (le 1 'anr)) (Lsyl yw_octetBelow ,(snd (le 1 'anr)))))
						(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ Lsyl yw_octetOne (iand ,(snd (le 2 (at 2 1))) ,(snd (le 2 'anr))))))))
		(theorem F yw_sizeNat ((K class)) #"mem_raw_size K -> pNat K"
			'(eori (mpbird (Lsyl bNatCong Lid) (La1i tu1)) (mpbird (Lsyl bNatCong Lid) (La1i tu8))))
		(theorem F pub mem_raw_leSeq ((K X class)) #"mem_raw_size K -> yb_bits (pMul u8 K) X -> bytes_seq (mem_raw_le K X) K"
			`(exp (!! opsUseNat y ,(fst (snd 'anr)) (Lsyl yw_leSeq (iand (iand (Lsyl yw_sizeNat ,(fst (up 1))) ,(fst 'anr)) ,(snd 'anr))))))

		# The octets below `K` of a number below `pow2 (8 K)` tell it
		(define (pow2-num n)
			(if (= n 0) `(Teqtr (ax_mp tu2 word_powZero) ,(bkM-suc 0))
				`(Teqtr
					(Teqtr (Teqtr (ax_mp (Teqcom ,(bkM-suc (- n 1))) word_powIdx) (ax_mp ,(bkM-nat (- n 1)) (ax_mp tu2 word_powSucc)))
						(Tmuleq1 ,(pow2-num (- n 1))))
					,(bkM-mul (expt 2 (- n 1)) 2))))
		(theorem F yw_pow2W ((N class)) #"pow2 N = word_pow u2 N" 'mEqId)
		(theorem F yw_pow8 () #"word_pow u2 u8 = word_mod8" (pow2-num 8))
		(theorem F yw_powK ((K class)) #"pNat K -> pow2 (pMul u8 K) = word_pow word_mod8 K"
			'(mEqTrd (La1i yw_pow2W) @ mEqTrd (ax_mp tu8 (ax_mp tu2 word_powMul)) (ax_mp yw_pow8 (ax_mp word_powNat word_powBase))))
		(define (sel p . ss) (fold (λ (acc s) (list 'Lsyl s acc)) p ss))
		(theorem F yw_div1 ((x set) (bound e set)) #"finiteNat x -> word_div x (ms mz) x"
			(let ((nx '(Lsyl indNatCv anl)))
				`(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ iand
					(iand (Lsyl finiteZero anr) (mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i (ax_mp pZeroNat ordLtSuccSelf))))
					(mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anr)) @ mEqTrd
						(Dadd02 (sylc pMulNat ,nx (La1i (ax_mp pZeroNat pSuccNat)))) (Dmul12 ,nx)))))
		(theorem F yw_octQC ((X K M B Q R class))
			#"Q = R -> (word_div X K Q /\ paRem Q M B <-> word_div X K R /\ paRem R M B)" (proof (by congr)))
		# The quotient of `x` by the power at the octet `i` has that octet as its remainder
		(theorem F yw_octDiv ((x b set) (bound i w set))
			#"word_octet x i b -> E. w (finiteNat w /\ (word_div x (word_pow word_mod8 i) w /\ paRem w word_mod8 b))"
			(lets
				((put-w '(!! put w @ bi2d @ aneqd bFin (Lsyl yw_octQC (bi2i mSetEq))))
					(fx (sel 'anl 'anl 'anl 'anl))
					(c1 `(Lsyl ,put-w @ iand ,fx @ iand
						(mpbird
							(Lsyl yw_divK @ mEqTrd (Lsyl word_powIdx (Lsyl mZeroBridge (Lsyl anl anr))) (La1i (ax_mp word_mod8Nat word_powZero)))
							(Lsyl yw_div1 ,fx))
						(Lsyl anr anr)))
					(fi (sel (up 2) 'anl 'anl 'anr))
					(kq `(!! opsUseNat m1 (Lsyl indNatCv ,fi) @ opsSym @ Lmpd
						(mpbid (Lsyl word_powerIndex (Lsyl (bi1i mSetEq) (opsSym (Lsyl anr anr)))) (anwl ,(sel 'anr 'anl 'anl 'anr))) @
						Lmpd (Lsyl anr anr) @ Lmpd (anwl (Lsyl indNatCv ,fi)) (La1i (ax_mp word_mod8Nat word_powAt))))
					(c2 `(Lsyl ,put-w @ iand ,(sel 'anr 'anl 'anl 'anl 'anr) @ iand
						(mpbid (Lsyl yw_divK ,kq) ,(sel 'anr 'anl 'anr)) (Lsyl anr anr))))
				(with-dummies (k1 q1 e1 k2 q2 k3 q3 k4 q4) (el 'anr (el-or (leaf c1) (el-and (el-ex '(k q) (leaf c2))))))))
		(theorem F yw_modC ((M N A B class)) #"M = N -> (word_modEq M A B <-> word_modEq N A B)" (proof (by congr)))
		# With the quotients of `X` and `Y` by `K` of the same remainder `B` by 256, equal mod `K` gives equal mod `256 K`
		(theorem F yw_octMod
			((G wff) (X Y K Q R B class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (nk #"G -> pNat K") (nq #"G -> pNat Q")
				(nr #"G -> pNat R") (nb #"G -> pNat B") (dx #"G -> word_div X K Q") (dy #"G -> word_div Y K R")
				(rx #"G -> paRem Q word_mod8 B") (ry #"G -> paRem R word_mod8 B") (m #"G -> word_modEq K X Y"))
			#"G -> word_modEq (pMul K word_mod8) X Y"
			(lets
				((lift (λ (h) `(Lsyl ,h ,(up 4)))) (p (λ (i) (at 4 i))) (n8 '(La1i word_mod8Nat))
					(nr1 `(Lsyl indNatCv ,(fst (fst (p 1))))) (ns1 `(Lsyl indNatCv ,(fst (fst (p 2)))))
					(na1 `(Lsyl indNatCv ,(fst (p 3)))) (nc1 `(Lsyl indNatCv ,(fst (p 4))))
					(nK (lift 'nk)) (nX (lift 'nx)) (nY (lift 'ny)) (nB (lift 'nb))
					(z+ (λ (n) `(mEqTrd (Lsyl Taddeq1 (Dmul01 ,nK)) (Dadd01 ,n))))
					(mod-rx `(word_modI ,(lift 'nq) (La1i pZeroNat) (mEqTrd ,(snd (p 1)) (opsSym ,(z+ nX)))))
					(mod-ys `(word_modI (La1i pZeroNat) ,(lift 'nr) (mEqTrd ,(z+ nY) (opsSym ,(snd (p 2))))))
					(rs `(word_canon ,nK ,nr1 ,ns1 ,(snd (fst (p 1))) ,(snd (fst (p 2)))
						(word_modTr ,nK ,nr1 ,nX ,ns1 ,mod-rx (word_modTr ,nK ,nX ,nY ,ns1 ,(lift 'm) ,mod-ys))))
					(nM `(sylc pMulNat ,nK ,n8))
					# `X` is `a (256 K) + (B K + r)` for its quotient `a 256 + B` and remainder `r`
					(parts (λ (e q na nr)
						`(mEqTrd (opsSym ,e) @ mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym ,q))) @ mEqTrd
							(word_mulSum ,nK ,nr (sylc pMulNat ,na ,n8) ,nB)
							(Lsyl Taddeq1 @ mEqTrd (Dmulass ,na ,n8 ,nK) (Tmuleq2d (Dmulcom ,n8 ,nK))))))
					(ex (parts (snd (p 1)) (snd (p 3)) na1 nr1))
					(ey `(mEqTrd ,(parts (snd (p 2)) (snd (p 4)) nc1 ns1) (Lsyl Taddeq2 @ Lsyl Taddeq2 @ opsSym ,rs))))
				`(!! opsUse r1 dx @ !! opsUse s1 (anwl dy) @ !! opsUse a1 (Lsyl anr (anwll rx)) @
					!! opsUse c1 (Lsyl anr (Lsyl ry ,(up 3))) @ word_modI ,nc1 ,na1 @ mEqTrd (Lsyl Taddeq2 ,ex) @ mEqTrd
					(Daddlass (sylc pMulNat ,nc1 ,nM) (sylc pMulNat ,na1 ,nM) (sylc pAddNat (sylc pMulNat ,nB ,nK) ,nr1))
					(Lsyl Taddeq2 (opsSym ,ey)))))
		(theorem F yw_leModC ((A B K X Y class))
			#"A = B -> ((paLT A (ms K) -> word_modEq (word_pow word_mod8 A) X Y) <-> (paLT B (ms K) -> word_modEq (word_pow word_mod8 B) X Y))"
			(proof (by congr)))
		# Numbers whose octets below `K` are the same are equal below the power at `K`
		(theorem F yw_leMod
			((G wff) (K class) (x y set) (bound i b z v set) (nk #"G -> pNat K") (fx #"G -> finiteNat x")
				(fy #"G -> finiteNat y") (ho #"G -> word_below K i -> word_octet x i b -> word_octet y i b"))
			#"G -> word_modEq (word_pow word_mod8 K) x y"
			(lets
				((lift (λ (d h) `(Lsyl ,h ,(up d))))
					(one (λ (n) `(mEqTrd (Tmuleq2d (La1i (ax_mp word_mod8Nat word_powZero))) (Dmul12 ,n))))
					(nx0 '(Lsyl indNatCv (anwl fx))) (ny0 '(Lsyl indNatCv (anwl fy)))
					(ltv (λ (d) `(mpbid (sylc ordSucc ,(at d 1) ,(lift d 'nk)) ,(at d 3))))
					(below (λ (d) `(iand (Lsyl anl ,(at d 4)) (mpbird (Lsyl word_ltCongL (Lsyl anr ,(at d 4))) ,(ltv d)))))
					(octy (λ (d) `(Lmpd ,(at d 5) (Lmpd ,(below d) ,(lift d 'ho)))))
					(mod-v `(Lmpd (Lmpd (Lsyl ordLtSuccSelf ,(lift 7 'nk)) (sylc ordTrans ,(at 7 1) ,(ltv 7))) ,(at 7 2)))
					(mod-i `(mpbird (Lsyl yw_modC (Lsyl word_powIdx (Lsyl anr ,(at 7 4)))) ,mod-v))
					(nat (λ (p) `(Lsyl indNatCv ,p)))
					(om `(yw_octMod ,(nat (lift 7 'fx)) ,(nat (lift 7 'fy)) (La1i word_powNat) ,(nat (fst (at 7 6)))
						,(nat (fst (at 7 7))) ,(nat (sel (at 7 5) 'anl 'anr)) ,(sel (at 7 6) 'anr 'anl) ,(sel (at 7 7) 'anr 'anl)
						,(sel (at 7 6) 'anr 'anr) ,(sel (at 7 7) 'anr 'anr) ,mod-i))
					(step `(exp @ exp @ !! opsUseNat i ,(at 3 1) @ !! opsUse b (Lsyl yw_octet (iand ,(lift 4 'fx) (Lsyl anl anr))) @
						!! opsUse t1 (Lsyl yw_octDiv anr) @ !! opsUse t2 (Lsyl yw_octDiv ,(octy 6)) @ mpbird
						(Lsyl yw_modC @ mEqTrd (sylc word_powSucc (La1i word_mod8Nat) ,(at 7 1))
							(Lsyl Tmuleq1 @ Lsyl word_powIdx @ opsSym @ Lsyl anr ,(at 7 4)))
						,om)))
				(with-dummies (k1 q1)
					`(Lmpd (Lsyl ordLtSuccSelf nk) @ Lmpd nk @ !! interpIndD z v yw_leModC yw_leModC yw_leModC yw_leModC
						(exp @ word_modI ,ny0 ,nx0 @ mEqTrd (Lsyl Taddeq1 ,(one ny0)) @ mEqTrd (Daddcom ,ny0 ,nx0) @ opsSym
							(Lsyl Taddeq1 ,(one nx0)))
						,step))))
		(theorem F yw_edgeC ((A B class) (i b set)) #"A = B -> (iterEdge i b A <-> iterEdge i b B)" '(!! exeqd p @ aneq2d @ !! eal p))
		(theorem F pub mem_raw_leInj ((K X Y class))
			#"pNat K -> yb_bits (pMul u8 K) X -> yb_bits (pMul u8 K) Y -> mem_raw_le K X = mem_raw_le K Y -> X = Y"
			(lets
				((ho `(exp @ exp @ Lsyl anr @ mpbid (Lsyl yw_leAt (Lsyl anr ,(at 7 5))) @ mpbid (Lsyl yw_edgeC ,(at 7 3)) @ mpbird
						(Lsyl yw_leAt (Lsyl anr ,(at 7 4))) (iand anlr anr)))
					(lt (λ (i j) `(mpbid (Lsyl ordLtCongR (Lsyl yw_powK ,(up 5)))
						(mpbird (Lsyl word_ltCongL (Lsyl anr ,(at 5 i))) ,(sel (at 5 j) 'anr 'anr)))))
					(nat (λ (i) `(Lsyl indNatCv (Lsyl anl ,(at 5 i))))))
				`(exp @ exp @ exp @ !! opsUseNat x ,(sel (at 3 1) 'anr 'anl) @ !! opsUseNat y ,(sel (at 4 2) 'anr 'anl) @ mEqTrd
					(opsSym (Lsyl anr ,(at 5 4))) @ mEqTrd
					(word_canon (La1i word_powNat) ,(nat 4) ,(nat 5) ,(lt 4 1) ,(lt 5 2)
						(!! yw_leMod i b z v ,(up 5) (Lsyl anl ,(at 5 4)) (Lsyl anl ,(at 5 5)) ,ho))
					(Lsyl anr anr))))

		# An op of memory is none of another dialect. X = pr A _ and X = pr B _ for numerals A and B that differ
		(define (clash a b e f) `(yg_tag ,(n a) ,(n b) ,(ne a b) ,e ,f))
		(define (other own tag d) (leaf (clash own tag (fst (up d)) (fst 'anr))))
		(define (no-int own)
			(let ((o (other own 1 3)))
				(with-dummies (i m)
					(el 'anr
						(el-ex '(n z)
							(el-and
								(el-or (el-ex '(a b w x y) (el-and (el-or o o o o o o o))) (el-ex '(a k w x) (el-and (el-or o o o o)))
									(el-ex '(a b w x y) (el-and (el-or o o o o o o o o o))) (el-ex '(a k w x) (el-and (el-or o o))))))))))
		(define (no-cptr own) (with-dummies (k) (el 'anr (el-ex '(a s w) (el-or (other own 3 1) (other own 3 1))))))
		(define (no-sys own)
			(el 'anr (el-ex '(n c r) (el-and (el-or (el-ex '(f a x p) (el-and (el-or (other own 4 3) (other own 4 3)))) (other own 4 2))))))
		(define (no-wasi own) (let ((o (other own 16 2))) (el 'anr (el-ex '(f a n x p c r) (el-and (el-or o o))))))
		(theorem F yg_noCore ((P L F G V Y class) (Q wff)) #"F = pr u2 Y /\ yb_core P L F G V -> Q"
			(el 'anr (el-or (el-ex '(n1 x1) (other 2 0 1)) (el-ex '(b1 s1 k1 w1) (other 2 0 1)))))
		(theorem F yg_noInt ((F G V Y class) (Q wff)) #"F = pr u2 Y /\ yb_int F G V -> Q" (no-int 2))
		(theorem F yg_noCptr ((P L F G V Y class) (Q wff)) #"F = pr u2 Y /\ code_ptr_op P L F G V -> Q" (no-cptr 2))
		(theorem F yg_noSys ((F G M V M2 E Y class) (Q wff)) #"F = pr u2 Y /\ linux_amd64_op F G M V M2 E -> Q" (no-sys 2))
		(theorem F yg_noWasi ((F G M V M2 E Y class) (Q wff)) #"F = pr u2 Y /\ wasip1_op F G M V M2 E -> Q" (no-wasi 2))
		(theorem F yg_opMem ((P L F G M V N E Y class)) #"F = pr u2 Y /\ yb_op P L F G M V N E -> mem_raw_op F G M V N /\ E = mz"
			(let ((no (λ (t p) `(Lsyl ,t (iand ,(fst (up 2)) ,p)))))
				(split 'anr
					(split 'anr
						(split (fst 'anr)
							`(Lsyl ,(split 'anr '(Lsyl yg_noCore (iand anll anr)) '(Lsyl yg_noInt (iand anll anr))) (iand ,(fst (up 3)) anr))
							`(Lsyl yg_noCptr (iand ,(fst (up 3)) anr)))
						'anr)
					(split 'anr (no 'yg_noSys 'anr) (no 'yg_noWasi 'anr)))))

		# X = pr TAG (pr P1 (pr P2 ...)) by its parts, from an equality at each of the parts' sets
		(define (tuple-eqs parts e)
			(if (null? (cdr parts)) (list e)
				(let ((q (inj (car parts) (apply pS (cdr parts)) (car parts) (apply pS (cdr parts)) e)))
					(cons (fst q) (tuple-eqs (cdr parts) (snd q))))))
		# The equalities of the parts after the first K, which are tags
		(define (tuple-inj k . parts)
			(let ((eqs (list-tail (tuple-eqs parts 'Lid) k))) (fold (λ (l r) (list 'iand l r)) (car eqs) (cdr eqs))))
		(theorem F yg_loadI ((a k a1 k1 set)) #"mem_raw_load a k = mem_raw_load a1 k1 -> a1 = a /\ k1 = k"
			`(Lsyl (anim Teqcom Teqcom) ,(tuple-inj 2 (n 2) (n 0) V V)))
		(theorem F yg_storeI ((a k b a1 k1 b1 set)) #"mem_raw_store a k b = mem_raw_store a1 k1 b1 -> (a1 = a /\ k1 = k) /\ b1 = b"
			`(Lsyl (anim (anim Teqcom Teqcom) Teqcom) ,(tuple-inj 2 (n 2) (n 1) V V V)))
		(theorem F yg_loadC ((G M V N P X A K A2 K2 class))
			#"A = A2 /\ K = K2 -> (yb_at G A (yb_bv u40) P /\ (mem_raw_loadRel M P K X /\ (V = pr (yb_bv (pMul u8 K)) X /\ N = M)) <-> yb_at G A2 (yb_bv u40) P /\ (mem_raw_loadRel M P K2 X /\ (V = pr (yb_bv (pMul u8 K2)) X /\ N = M)))"
			(proof (by congr)))
		(theorem F yg_storeC ((G M V N P X A K B A2 K2 B2 class))
			#"(A = A2 /\ K = K2) /\ B = B2 -> (yb_at G A (yb_bv u40) P /\ (yb_at G B (yb_bv (pMul u8 K)) X /\ (mem_raw_storeRel M P K X N /\ V = mz)) <-> yb_at G A2 (yb_bv u40) P /\ (yb_at G B2 (yb_bv (pMul u8 K2)) X /\ (mem_raw_storeRel M P K2 X N /\ V = mz)))"
			(proof (by congr)))
		# X = pr T (pr A _) and X = pr T (pr B _), where PA and PB are the sets of the parts after A and B
		(define (clash-in t a pa b pb e f) `(yg_tag ,(n a) ,(n b) ,(ne a b) (La1i mEqId) ,(snd (inj (n t) (apply pS (cons (n a) pa)) (n t) (apply pS (cons (n b) pb)) `(mEqTrd (opsSym ,e) ,f)))))
		(define (clash2 a pa b pb e f) (clash-in 2 a pa b pb e f))
		(define (mem-inv real-is tag parts lem cong)
			(lets
				((no (λ (other ps) (leaf (clash2 tag parts other ps (fst (up 2)) (fst 'anr)))))
					(real (leaf (ex '(p x) `(mpbid (Lsyl ,cong (Lsyl ,lem (mEqTrd (opsSym ,(fst (up 2))) ,(fst 'anr)))) (iand ,(at 2 1) ,(snd 'anr)))))))
				(el 'anr (el-ex '(a1 p k1 b1 x) (el-and
					(cond ((eq? real-is 'load) (el-or real (no 1 (list V V V)) (no 2 (list V V))))
						((eq? real-is 'store) (el-or (no 0 (list V V)) real (no 2 (list V V))))
						(else (el-or (no 0 (list V V)) (no 1 (list V V V)) real))))))))
		(def F local yg_loads ((G M V N class) (a k set) (dummy p x set)) wff
			#"E. p E. x (yb_at G a (yb_bv u40) p /\ (mem_raw_loadRel M p k x /\ (V = pr (yb_bv (pMul u8 k)) x /\ N = M)))")
		(def F local yg_stores ((G M V N class) (a k b set) (dummy p x set)) wff
			#"E. p E. x (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ (mem_raw_storeRel M p k x N /\ V = mz)))")
		(theorem F yg_loadE ((F G M V N class) (a k set)) #"F = mem_raw_load a k /\ mem_raw_op F G M V N -> yg_loads G M V N a k"
			(mem-inv 'load 0 (list V V) 'yg_loadI 'yg_loadC))
		(theorem F yg_storeE ((F G M V N class) (a k b set)) #"F = mem_raw_store a k b /\ mem_raw_op F G M V N -> yg_stores G M V N a k b"
			(mem-inv 'store 1 (list V V V) 'yg_storeI 'yg_storeC))
		(theorem F yg_loadEq ((A K A2 K2 class)) #"A = A2 /\ K = K2 -> mem_raw_load A K = mem_raw_load A2 K2" (proof (by congr)))
		(theorem F yg_storeEq ((A K B A2 K2 B2 class)) #"(A = A2 /\ K = K2) /\ B = B2 -> mem_raw_store A K B = mem_raw_store A2 K2 B2" (proof (by congr)))
		(theorem F yg_memLoad ((F G M V N class) (bound a p k b x set))
			#"F = mem_raw_load a k /\ (yb_at G a (yb_bv u40) p /\ (mem_raw_loadRel M p k x /\ (V = pr (yb_bv (pMul u8 k)) x /\ N = M))) -> mem_raw_op F G M V N"
			(ex '(a p k b x) '(iand anrl (orld (orld (iand anl anrr))))))
		(theorem F yg_memStore ((F G M V N class) (bound a p k b x set))
			#"F = mem_raw_store a k b /\ (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ (mem_raw_storeRel M p k x N /\ V = mz))) -> mem_raw_op F G M V N"
			(ex '(a p k b x) '(iand anrl (orld (orrd (iand anl anrr))))))
		(define (op-iff lem intro)
			`(ibii
				(iand (Lsyl anr (Lsyl yg_opMem (iand (La1i mEqId) Lid)))
					(Lsyl ,lem (iand (La1i mEqId) (Lsyl anl (Lsyl yg_opMem (iand (La1i mEqId) Lid))))))
				(imp (Lcom12 ,(el-ex '(p x) (leaf `(orld (orrd (iand ,intro anl)))))))))
		(theorem F pub yb_opLoad ((P L G M V N E class) (bound a k p x set))
			#"yb_op P L (mem_raw_load a k) G M V N E <-> E = mz /\ E. p E. x (yb_at G a (yb_bv u40) p /\ (mem_raw_loadRel M p k x /\ (V = pr (yb_bv (pMul u8 k)) x /\ N = M)))"
			(op-iff 'yg_loadE
				`(!! opsUse a1 (La1i yg_setS) (!! opsUse k1 (La1i yg_setS) (Lsyl (!! yg_memLoad a1 p k1 b x) (iand (Lsyl yg_loadEq (iand (opsSym anlr) (opsSym anr)))
					(mpbird (Lsyl yg_loadC (iand anlr anr)) ,(snd (up 2)))))))))
		(theorem F pub yb_opStore ((P L G M V N E class) (bound a k b p x set))
			#"yb_op P L (mem_raw_store a k b) G M V N E <-> E = mz /\ E. p E. x (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ (mem_raw_storeRel M p k x N /\ V = mz)))"
			(op-iff 'yg_storeE
				`(!! opsUse a1 (La1i yg_setS) (!! opsUse k1 (La1i yg_setS) (!! opsUse b1 (La1i yg_setS) (Lsyl (!! yg_memStore a1 p k1 b1 x) (iand
					(Lsyl yg_storeEq (iand (iand (opsSym anllr) (opsSym anlr)) (opsSym anr)))
					(mpbird (Lsyl yg_storeC (iand (iand anllr anlr) anr)) ,(snd (up 3))))))))))
		(theorem F yg_forgetI ((a b a1 b1 set)) #"mem_raw_forget a b = mem_raw_forget a1 b1 -> a1 = a /\ b1 = b"
			`(Lsyl (anim Teqcom Teqcom) ,(tuple-inj 2 (n 2) (n 2) V V)))
		(theorem F yg_forgetC ((G M V N P X A B A2 B2 class))
			#"A = A2 /\ B = B2 -> (yb_at G A (yb_bv u40) P /\ (yb_at G B (yb_bv u40) X /\ (mem_raw_forgetRel M P X N /\ V = mz)) <-> yb_at G A2 (yb_bv u40) P /\ (yb_at G B2 (yb_bv u40) X /\ (mem_raw_forgetRel M P X N /\ V = mz)))"
			(proof (by congr)))
		(def F local yg_forgets ((G M V N class) (a b set) (dummy p x set)) wff
			#"E. p E. x (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv u40) x /\ (mem_raw_forgetRel M p x N /\ V = mz)))")
		(theorem F yg_forgetE ((F G M V N class) (a b set)) #"F = mem_raw_forget a b /\ mem_raw_op F G M V N -> yg_forgets G M V N a b"
			(mem-inv 'forget 2 (list V V) 'yg_forgetI 'yg_forgetC))
		(theorem F yg_forgetEq ((A B A2 B2 class)) #"A = A2 /\ B = B2 -> mem_raw_forget A B = mem_raw_forget A2 B2" (proof (by congr)))
		(theorem F yg_memForget ((F G M V N class) (bound a p k b x set))
			#"F = mem_raw_forget a b /\ (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv u40) x /\ (mem_raw_forgetRel M p x N /\ V = mz))) -> mem_raw_op F G M V N"
			(ex '(a p k b x) '(iand anrl (orrd (iand anl anrr)))))
		(theorem F pub yb_opForget ((P L G M V N E class) (bound a b p x set))
			#"yb_op P L (mem_raw_forget a b) G M V N E <-> E = mz /\ E. p E. x (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv u40) x /\ (mem_raw_forgetRel M p x N /\ V = mz)))"
			(op-iff 'yg_forgetE
				`(!! opsUse a1 (La1i yg_setS) (!! opsUse b1 (La1i yg_setS) (Lsyl (!! yg_memForget a1 p k b1 x) (iand (Lsyl yg_forgetEq (iand (opsSym anlr) (opsSym anr)))
					(mpbird (Lsyl yg_forgetC (iand anlr anr)) ,(snd (up 2)))))))))

		# An op of the system is none of another dialect
		(define (only-core own) (let ((o (other own 0 1))) (el 'anr (el-or (el-ex '(n1 x1) o) (el-ex '(b1 s1 k1 w1) o)))))
		(define (only-mem own) (let ((o (other own 2 2))) (el 'anr (el-ex '(a p k b x) (el-and (el-or o o o))))))
		(theorem F yg_sysCore ((P L F G V Y class) (Q wff)) #"F = pr u4 Y /\ yb_core P L F G V -> Q" (only-core 4))
		(theorem F yg_sysInt ((F G V Y class) (Q wff)) #"F = pr u4 Y /\ yb_int F G V -> Q" (no-int 4))
		(theorem F yg_sysCptr ((P L F G V Y class) (Q wff)) #"F = pr u4 Y /\ code_ptr_op P L F G V -> Q" (no-cptr 4))
		(theorem F yg_sysMem ((F G M V N Y class) (Q wff)) #"F = pr u4 Y /\ mem_raw_op F G M V N -> Q" (only-mem 4))
		(theorem F yg_sysWasi ((F G M V M2 E Y class) (Q wff)) #"F = pr u4 Y /\ wasip1_op F G M V M2 E -> Q" (no-wasi 4))
		(theorem F yg_opSys ((P L F G M V N E Y class)) #"F = pr u4 Y /\ yb_op P L F G M V N E -> linux_amd64_op F G M V N E"
			(let ((no (λ (t d p) `(Lsyl ,t (iand ,(fst (up d)) ,p)))))
				(split 'anr
					(split 'anr
						(split (fst 'anr) (split 'anr (no 'yg_sysCore 4 'anr) (no 'yg_sysInt 4 'anr)) (no 'yg_sysCptr 3 'anr))
						(no 'yg_sysMem 2 (fst 'anr)))
					(split 'anr 'anr (no 'yg_sysWasi 2 'anr)))))
		(theorem F yg_mmapI ((a a1 set)) #"linux_amd64_mmap a = linux_amd64_mmap a1 -> a1 = a" `(Lsyl Teqcom ,(tuple-inj 2 (n 4) (n 2) V)))
		(theorem F yg_atA ((G A B T X class)) #"A = B -> (yb_at G A T X <-> yb_at G B T X)" (proof (by congr)))
		(def F local yg_mmaps ((G M V N class) (a set) (dummy c r set)) wff
			#"E. c E. r (yb_at G a (yb_bv u40) c /\ (linux_amd64_mmapRel M c r N /\ V = pr (yb_bv u40) r))")
		(theorem F yg_mmapE ((F G M V N E class) (a set)) #"F = linux_amd64_mmap a /\ linux_amd64_op F G M V N E -> E = mz /\ yg_mmaps G M V N a"
			(let ((not-sys (λ (tag) (leaf (clash-in 4 2 (list V) tag (list V V V) (fst (up 3)) (fst 'anr))))))
				(el 'anr (el-ex '(n1 c r) (el-and (el-or
					(el-ex '(f1 a1 x1 p1) (el-and (el-or (not-sys 0) (not-sys 1))))
					(leaf `(iand ,(snd (snd 'anr)) ,(ex '(c r) `(iand
						(mpbid (Lsyl yg_atA (Lsyl yg_mmapI (mEqTrd (opsSym ,(fst (up 2))) ,(fst 'anr)))) ,(fst (at 2 1)))
						(iand ,(fst (snd 'anr)) ,(snd (at 2 1)))))))))))))
		(theorem F yg_sysMmap ((F G M V N E class) (bound a c r set))
			#"F = linux_amd64_mmap a /\ ((yb_at G a (yb_bv u40) c /\ V = pr (yb_bv u40) r) /\ (linux_amd64_mmapRel M c r N /\ E = mz)) -> linux_amd64_op F G M V N E"
			(with-dummies (f x p b) (ex '(a c r) '(iand anrl (orrd (iand anl anrr))))))
		(theorem F yg_mmapEq ((A B class)) #"A = B -> linux_amd64_mmap A = linux_amd64_mmap B" (proof (by congr)))
		(theorem F pub yb_opMmap ((P L G M V N E class) (bound a c r set))
			#"yb_op P L (linux_amd64_mmap a) G M V N E <-> E = mz /\ E. c E. r (yb_at G a (yb_bv u40) c /\ (linux_amd64_mmapRel M c r N /\ V = pr (yb_bv u40) r))"
			`(ibii (Lsyl yg_mmapE (iand (La1i mEqId) (Lsyl yg_opSys (iand (La1i mEqId) Lid))))
				(imp (Lcom12 ,(el-ex '(c r) (leaf `(orrd (orld (!! opsUse a1 (La1i yg_setS) (Lsyl (!! yg_sysMmap a1 c r)
					(iand (Lsyl yg_mmapEq (opsSym anr)) (iand
						(iand (mpbird (Lsyl yg_atA anr) ,(sel (up 1) 'anr 'anl)) ,(sel (up 1) 'anr 'anr 'anr))
						(iand ,(sel (up 1) 'anr 'anr 'anl) ,(fst (up 1)))))))))))))))

		# An op of `int` is none of another dialect
		(theorem F yg_intCore ((P L F G V Y class) (Q wff)) #"F = pr u1 Y /\ yb_core P L F G V -> Q" (only-core 1))
		(theorem F yg_intCptr ((P L F G V Y class) (Q wff)) #"F = pr u1 Y /\ code_ptr_op P L F G V -> Q" (no-cptr 1))
		(theorem F yg_intMem ((F G M V N Y class) (Q wff)) #"F = pr u1 Y /\ mem_raw_op F G M V N -> Q" (only-mem 1))
		(theorem F yg_intSys ((F G M V M2 E Y class) (Q wff)) #"F = pr u1 Y /\ linux_amd64_op F G M V M2 E -> Q" (no-sys 1))
		(theorem F yg_intWasi ((F G M V M2 E Y class) (Q wff)) #"F = pr u1 Y /\ wasip1_op F G M V M2 E -> Q" (no-wasi 1))
		(theorem F yg_opInt ((P L F G M V N E Y class)) #"F = pr u1 Y /\ yb_op P L F G M V N E -> yb_int F G V /\ (N = M /\ E = mz)"
			(let ((no (λ (t d p) `(Lsyl ,t (iand ,(fst (up d)) ,p)))))
				(split 'anr
					(split 'anr
						`(iand ,(split (fst 'anr) (split 'anr (no 'yg_intCore 4 'anr) 'anr) (no 'yg_intCptr 3 'anr)) ,(snd 'anr))
						(no 'yg_intMem 2 (fst 'anr)))
					(split 'anr (no 'yg_intSys 2 'anr) (no 'yg_intWasi 2 'anr)))))
		(theorem F yg_ltuI ((a b a1 b1 set)) #"yb_ltu a b = yb_ltu a1 b1 -> a1 = a /\ b1 = b"
			`(Lsyl (anim Teqcom Teqcom) ,(tuple-inj 2 (n 1) (n 3) V V)))
		(theorem F yg_ltuC ((G A B A2 B2 T X Y class)) #"A = A2 /\ B = B2 -> (yb_at G A T X /\ yb_at G B T Y <-> yb_at G A2 T X /\ yb_at G B2 T Y)" (proof (by congr)))
		(theorem F yg_ltuEq ((A B A2 B2 class)) #"A = A2 /\ B = B2 -> yb_ltu A B = yb_ltu A2 B2" (proof (by congr)))
		(theorem F yg_bvEq ((N X N2 X2 class)) #"N = N2 /\ X = X2 -> pr (yb_bv N) X = pr (yb_bv N2) X2" (proof (by congr)))
		(theorem F yg_bitsEq ((N X N2 X2 class)) #"N = N2 /\ X = X2 -> (yb_bits N X <-> yb_bits N2 X2)" (proof (by congr)))
		(def F local yg_ltus ((G V class) (a b set) (dummy w x y set)) wff
			#"E. w E. x E. y ((yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ (paLT x y /\ V = pr (yb_bv u1) u1 \/ ~ paLT x y /\ V = pr (yb_bv u1) mz))")
		(theorem F yg_ltuE ((F G V class) (a b set)) #"F = yb_ltu a b /\ yb_int F G V -> yg_ltus G V a b"
			(lets
				((no (λ (tag) (leaf (clash-in 1 3 (list V V) tag (list V V) (fst (up 3)) (fst 'anr)))))
					(value `(iand ,(fst 'anr) (mEqTrd ,(fst (at 4 1)) (Lsyl yg_bvEq (iand ,(sel (up 1) 'anr 'anr 'anl) ,(snd 'anr))))))
					(real (leaf (ex '(w x y) `(iand
						(mpbid (Lsyl yg_ltuC (Lsyl yg_ltuI (mEqTrd (opsSym ,(fst (up 3))) ,(fst 'anr)))) ,(at 3 2))
						,(split (snd (snd 'anr)) `(orld ,value) `(orrd ,value)))))))
				(with-dummies (i m) (el 'anr (el-ex '(n1 z) (el-and (el-or
					(el-ex '(a1 b1 w x y) (el-and (el-or (no 0) (no 1) (no 2) real (no 8) (no 9) (no 10))))
					(el-ex '(a1 k1 w x) (el-and (el-or (no 4) (no 5) (no 6) (no 7))))
					(el-ex '(a1 b1 w x y) (el-and (el-or (no 11) (no 12) (no 13) (no 14) (no 15) (no 16) (no 17) (no 18) (no 19))))
					(el-ex '(a1 k1 w x) (el-and (el-or (no 20) (no 21)))))))))))
		(theorem F yg_intLtu ((F G V class) (bound a b w x y m z set))
			#"F = yb_ltu a b /\ ((V = pr (yb_bv m) z /\ yb_bits m z) /\ ((yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ (m = u1 /\ (paLT x y /\ z = u1 \/ ~ paLT x y /\ z = mz)))) -> yb_int F G V"
			(ex '(m z) `(iand anrl (orld (orld (orld ,(ex '(a b w x y) '(iand (Lsyl anl anrr) (orld (orld (orld (orrd (iand anl (Lsyl anr anrr))))))))))))))
		(theorem F yg_bits1 ((X class) (hn #"pNat X") (hl #"paLT X u2")) #"yb_bits u1 X"
			`(iani (iani (iani ,(bkM-nat 1) ,(bkM-lt 0 1)) (mt (ax_mp ,(bkM-lt 1 64) (ax_mp ,(bkM-nat 1) ordTrans)) (ordIrrefl ,(bkM-nat 1))))
				(iani hn (mpbir (ordLtCongR ,(pow2-num 1)) hl))))
		(theorem F yg_ltuBack ((G V class) (a b set)) #"yg_ltus G V a b -> yb_int (yb_ltu a b) G V"
			(let ((side (λ (k lt or)
						`(!! opsUse z (La1i ,(n k)) (Lsyl (!! yg_intLtu a1 b1 w x y m z) (iand (Lsyl yg_ltuEq (iand (opsSym ,(at 6 2)) (opsSym ,(at 6 3)))) (iand
							(iand (mEqTrd ,(snd (at 6 5)) (Lsyl yg_bvEq (iand (opsSym ,(at 6 4)) (opsSym anr))))
								(mpbird (Lsyl yg_bitsEq (iand ,(at 6 4) anr)) (La1i (yg_bits1 ,(bkM-nat k) ,lt))))
							(iand (mpbird (Lsyl yg_ltuC (iand ,(at 6 2) ,(at 6 3))) ,(fst (at 6 1)))
								(iand ,(at 6 4) (,or (iand ,(fst (at 6 5)) anr)))))))))))
				(el 'Lid (el-ex '(w x y) (leaf `(!! opsUse a1 (La1i yg_setS) (!! opsUse b1 (La1i yg_setS) (!! opsUse m (La1i ,(n 1))
					,(split (snd (at 4 1)) (side 1 (bkM-lt 1 2) 'orld) (side 0 (bkM-lt 0 2) 'orrd))))))))))
		(theorem F pub yb_opLtu ((P L G M V N E class) (bound a b w x y set))
			#"yb_op P L (yb_ltu a b) G M V N E <-> E = mz /\ (N = M /\ E. w E. x E. y ((yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ (paLT x y /\ V = pr (yb_bv u1) u1 \/ ~ paLT x y /\ V = pr (yb_bv u1) mz)))"
			`(ibii
				,(note '(Lsyl yg_opInt (iand (La1i mEqId) Lid)) `(iand ,(sel 'anr 'anr 'anr) (iand ,(sel 'anr 'anr 'anl) (Lsyl yg_ltuE (iand (La1i mEqId) ,(fst 'anr))))))
				(orld (orld (iand (orld (orrd (Lsyl yg_ltuBack anrr))) (iand anrl anl))))))

		# An op of the core is none of another dialect
		(theorem F yg_coreInt ((F G V Y class) (Q wff)) #"F = pr mz Y /\ yb_int F G V -> Q" (no-int 0))
		(theorem F yg_coreCptr ((P L F G V Y class) (Q wff)) #"F = pr mz Y /\ code_ptr_op P L F G V -> Q" (no-cptr 0))
		(theorem F yg_coreMem ((F G M V N Y class) (Q wff)) #"F = pr mz Y /\ mem_raw_op F G M V N -> Q"
			(let ((o (other 0 2 2))) (el 'anr (el-ex '(a p k b x) (el-and (el-or o o o))))))
		(theorem F yg_coreSys ((F G M V M2 E Y class) (Q wff)) #"F = pr mz Y /\ linux_amd64_op F G M V M2 E -> Q" (no-sys 0))
		(theorem F yg_coreWasi ((F G M V M2 E Y class) (Q wff)) #"F = pr mz Y /\ wasip1_op F G M V M2 E -> Q" (no-wasi 0))
		(theorem F yg_opCore ((P L F G M V N E Y class)) #"F = pr mz Y /\ yb_op P L F G M V N E -> yb_core P L F G V /\ (N = M /\ E = mz)"
			(let ((no (λ (t d p) `(Lsyl ,t (iand ,(fst (up d)) ,p)))))
				(split 'anr
					(split 'anr
						`(iand ,(split (fst 'anr) (split 'anr 'anr (no 'yg_coreInt 4 'anr)) (no 'yg_coreCptr 3 'anr)) ,(snd 'anr))
						(no 'yg_coreMem 2 (fst 'anr)))
					(split 'anr (no 'yg_coreSys 2 'anr) (no 'yg_coreWasi 2 'anr)))))
		(theorem F yg_constI ((n x n1 x1 set)) #"yb_const n x = yb_const n1 x1 -> n1 = n /\ x1 = x"
			`(Lsyl (anim Teqcom Teqcom) ,(tuple-inj 2 (n 0) (n 0) V V)))
		(theorem F yg_addrI ((b b1 set)) #"yb_addr b = yb_addr b1 -> b1 = b" `(Lsyl Teqcom ,(tuple-inj 2 (n 0) (n 1) V)))
		(theorem F yg_constC ((V N X N2 X2 class)) #"N = N2 /\ X = X2 -> (yb_bits N X /\ V = pr (yb_bv N) X <-> yb_bits N2 X2 /\ V = pr (yb_bv N2) X2)" (proof (by congr)))
		(theorem F yg_addrC ((P L V S K W B B2 class))
			#"B = B2 -> ((pr B (pr S K) e. P /\ pr B W e. L) /\ V = pr (yb_code S) W <-> (pr B2 (pr S K) e. P /\ pr B2 W e. L) /\ V = pr (yb_code S) W)" (proof (by congr)))
		(theorem F yg_constE ((P L F G V class) (n x set)) #"F = yb_const n x /\ yb_core P L F G V -> yb_bits n x /\ V = pr (yb_bv n) x"
			(el 'anr (el-or
				(el-ex '(n1 x1) (leaf `(mpbid (Lsyl yg_constC (Lsyl yg_constI (mEqTrd (opsSym ,(fst (up 1))) ,(fst 'anr)))) ,(snd 'anr))))
				(el-ex '(b1 s1 k1 w1) (leaf (clash-in 0 0 (list V V) 1 (list V) (fst (up 1)) (fst 'anr)))))))
		(def F local yg_addrs ((P L V class) (b set) (dummy s k w set)) wff
			#"E. s E. k E. w ((pr b (pr s k) e. P /\ pr b w e. L) /\ V = pr (yb_code s) w)")
		(theorem F yg_addrE ((P L F G V class) (b set)) #"F = yb_addr b /\ yb_core P L F G V -> yg_addrs P L V b"
			(el 'anr (el-or
				(el-ex '(n1 x1) (leaf (clash-in 0 1 (list V) 0 (list V V) (fst (up 1)) (fst 'anr))))
				(el-ex '(b1 s k w) (leaf (ex '(s k w) `(mpbid (Lsyl yg_addrC (Lsyl yg_addrI (mEqTrd (opsSym ,(fst (up 1))) ,(fst 'anr)))) ,(snd 'anr))))))))
		(theorem F yg_constIn ((P L F G V class) (bound n x set))
			#"F = yb_const n x /\ (yb_bits n x /\ V = pr (yb_bv n) x) -> yb_core P L F G V" (with-dummies (b s k w) `(orld ,(ex '(n x) 'Lid))))
		(theorem F yg_addrIn ((P L F G V class) (bound b s k w set))
			#"F = yb_addr b /\ ((pr b (pr s k) e. P /\ pr b w e. L) /\ V = pr (yb_code s) w) -> yb_core P L F G V" (with-dummies (n x) `(orrd ,(ex '(b s k w) 'Lid))))
		(theorem F yg_constEq ((N X N2 X2 class)) #"N = N2 /\ X = X2 -> yb_const N X = yb_const N2 X2" (proof (by congr)))
		(theorem F yg_addrEq ((B B2 class)) #"B = B2 -> yb_addr B = yb_addr B2" (proof (by congr)))
		(define (core-iff inv back) `(ibii
			,(note '(Lsyl yg_opCore (iand (La1i mEqId) Lid)) `(iand ,(sel 'anr 'anr 'anr) (iand ,(sel 'anr 'anr 'anl) (Lsyl ,inv (iand (La1i mEqId) ,(fst 'anr))))))
			(orld (orld (iand (orld (orld (Lsyl ,back anrr))) (iand anrl anl))))))
		(theorem F yg_constBack ((P L G V class) (n x set)) #"yb_bits n x /\ V = pr (yb_bv n) x -> yb_core P L (yb_const n x) G V"
			'(!! opsUse n1 (La1i yg_setS) (!! opsUse x1 (La1i yg_setS) (Lsyl (!! yg_constIn n1 x1)
				(iand (Lsyl yg_constEq (iand (opsSym anlr) (opsSym anr))) (mpbird (Lsyl yg_constC (iand anlr anr)) anll))))))
		(theorem F yg_addrBack ((P L G V class) (b set)) #"yg_addrs P L V b -> yb_core P L (yb_addr b) G V"
			`(!! opsUse b1 (La1i yg_setS) ,(el 'anl (el-ex '(s k w) (leaf `(Lsyl (!! yg_addrIn b1 s k w)
				(iand (Lsyl yg_addrEq (opsSym ,(snd (up 1)))) (mpbird (Lsyl yg_addrC ,(snd (up 1))) anr))))))))
		(theorem F pub yb_opConst ((P L G M V N E class) (n x set))
			#"yb_op P L (yb_const n x) G M V N E <-> E = mz /\ (N = M /\ (yb_bits n x /\ V = pr (yb_bv n) x))" (core-iff 'yg_constE 'yg_constBack))
		(theorem F pub yb_opAddr ((P L G M V N E class) (b set) (bound s k w set))
			#"yb_op P L (yb_addr b) G M V N E <-> E = mz /\ (N = M /\ E. s E. k E. w ((pr b (pr s k) e. P /\ pr b w e. L) /\ V = pr (yb_code s) w))"
			(core-iff 'yg_addrE 'yg_addrBack))

		# The disjuncts of `yb_step` at the state <M, <G, K>> and the step <E, R>
		(def F local yg_body ((P L M G K E R class) (dummy x f j v n c w i a b set)) wff
			#"E. x E. f E. j E. v E. n (yb_op P L f G M v n E /\ (K = yb_let x f j /\ (~ v = mz /\ R = yb_state n (yb_set G x v) j) \/ K = yb_do f j /\ (v = mz /\ R = yb_state n G j))) \/ E. c E. w (K = linux_amd64_exit c /\ (yb_at G c (yb_bv u40) w /\ (E = linux_amd64_exitEvent w /\ R = mz))) \/ E = mz /\ (E. c E. i E. j (K = yb_branch c i j /\ (yb_at G c (yb_bv u1) u1 /\ R = yb_state M G i \/ yb_at G c (yb_bv u1) mz /\ R = yb_state M G j)) \/ E. a E. j ((yb_argsOk G a /\ R = yb_state M (yb_args G a) j) /\ (E. b (K = yb_jump b a /\ pr b (pr (yb_types (yb_args G a)) j) e. P) \/ E. c E. w (K = yb_jumpInd c a /\ (yb_at G c (yb_code (yb_types (yb_args G a))) w /\ yb_blockAt P L (yb_types (yb_args G a)) w j)))))")
		(theorem F yg_bodyC ((P L M G K E R M2 G2 K2 class))
			#"(M = M2 /\ G = G2) /\ K = K2 -> (yg_body P L M G K E R <-> yg_body P L M2 G2 K2 E R)" (proof (by congr)))
		(theorem F yg_stepE ((P L class) (m g k t set) (bound e r set))
			#"pr (yb_state m g k) t e. yb_step P L -> E. e E. r (t = pr e r /\ yg_body P L m g k e r)"
			(with-dummies (x f j v n c w i a b)
				(let ((i1 (inj V (pS V V) V (pS V V) `(mEqTrd (opsSym ,(fst (fst 'anr))) ,(fst (at 2 1))))))
					(el `(!! yg_relE s t1 ,(pS V V V) yg_setS)
						(el-ex '(s t1) (el-and (el-ex '(m1 g1 k1) (list 'Lcom12 (foldr (λ (x k) (list '!! 'eximd x k))
							`(exp (iand (mEqTrd (opsSym ,(snd (at 2 1))) ,(snd (fst 'anr)))
								(mpbid (Lsyl yg_bodyC (iand (iand ,(fst i1) ,(fst (inj V V V V (snd i1)))) ,(snd (inj V V V V (snd i1))))) ,(snd 'anr))))
							'(e r))))))))))
		(theorem F yg_stepI ((P L class) (bound m g k e r set))
			#"yg_body P L m g k e r -> pr (yb_state m g k) (pr e r) e. yb_step P L"
			(with-dummies (x f j v n c w i a b)
				`(!! opsUse s (La1i ,(pS V V V)) (!! opsUse t (La1i ,(pS V V))
					(Lsyl (!! yg_relI s t ,(pS V V V) ,(pS V V)) ,(ex '(s t) `(iand (iand anlr anr) ,(ex '(m g k e r) '(iand (iand anlr anr) anll)))))))))
		(theorem F yg_letI ((x f j x1 f1 j1 set)) #"yb_let x f j = yb_let x1 f1 j1 -> (x1 = x /\ f1 = f) /\ j1 = j"
			`(Lsyl (anim (anim Teqcom Teqcom) Teqcom) ,(tuple-inj 1 (n 5) V V V)))
		(theorem F yg_doI ((f j f1 j1 set)) #"yb_do f j = yb_do f1 j1 -> f1 = f /\ j1 = j"
			`(Lsyl (anim Teqcom Teqcom) ,(tuple-inj 1 (n 6) V V)))
		(theorem F yg_letC ((P L G M V N E R X F J X2 F2 J2 class))
			#"(X = X2 /\ F = F2) /\ J = J2 -> (R = yb_state N (yb_set G X V) J /\ (yb_op P L F G M V N E /\ ~ V = mz) <-> R = yb_state N (yb_set G X2 V) J2 /\ (yb_op P L F2 G M V N E /\ ~ V = mz))"
			(proof (by congr)))
		(theorem F yg_doC ((P L G M V N E R F J F2 J2 class))
			#"F = F2 /\ J = J2 -> (R = yb_state N G J /\ (yb_op P L F G M V N E /\ V = mz) <-> R = yb_state N G J2 /\ (yb_op P L F2 G M V N E /\ V = mz))"
			(proof (by congr)))
		# The disjuncts of `yg_body` at a body with the tag TAG, a let or a do
		(define (body-inv tag lem cong)
			(lets
				((no (λ (d other) (leaf (clash tag other (fst (up d)) (fst 'anr)))))
					(real (leaf (ex '(v n) `(mpbid (Lsyl ,cong (Lsyl ,lem (mEqTrd (opsSym ,(fst (up 2))) ,(fst 'anr))))
						(iand ,(snd (snd 'anr)) (iand ,(at 2 1) ,(fst (snd 'anr)))))))))
				(el 'anr (el-or
					(el-ex '(x1 f1 j1 v n) (el-and (if (= tag 5) (el-or real (no 2 6)) (el-or (no 2 5) real))))
					(el-ex '(c1 w1) (no 1 4))
					(el-and (el-or (el-ex '(c1 i1 j1) (no 2 7))
						(el-ex '(a1 j1) (el-and (el-or (el-ex '(b1) (no 3 8)) (el-ex '(c1 w1) (no 3 9)))))))))))
		(def F local yg_lets ((P L class) (m g x f j e r set) (dummy v n set)) wff
			#"E. v E. n (r = yb_state n (yb_set g x v) j /\ (yb_op P L f g m v n e /\ ~ v = mz))")
		(def F local yg_dos ((P L class) (m g f j e r set) (dummy v n set)) wff #"E. v E. n (r = yb_state n g j /\ (yb_op P L f g m v n e /\ v = mz))")
		(theorem F yg_letE ((P L class) (m g k x f j e r set)) #"k = yb_let x f j /\ yg_body P L m g k e r -> yg_lets P L m g x f j e r"
			(body-inv 5 'yg_letI 'yg_letC))
		(theorem F yg_doE ((P L class) (m g k f j e r set)) #"k = yb_do f j /\ yg_body P L m g k e r -> yg_dos P L m g f j e r"
			(body-inv 6 'yg_doI 'yg_doC))
		(theorem F yg_letsAt ((P L class) (m g x f j e r set) (bound v n set))
			#"yg_lets P L m g x f j e r -> E. v E. n (r = yb_state n (yb_set g x v) j /\ (yb_op P L f g m v n e /\ ~ v = mz))" 'Lid)
		(theorem F yg_dosAt ((P L class) (m g f j e r set) (bound v n set))
			#"yg_dos P L m g f j e r -> E. v E. n (r = yb_state n g j /\ (yb_op P L f g m v n e /\ v = mz))" 'Lid)
		(def F local yg_letTo ((P L class) (m g x f j t set) (dummy e v n set)) wff
			#"E. e E. v E. n (t = pr e (yb_state n (yb_set g x v) j) /\ (yb_op P L f g m v n e /\ ~ v = mz))")
		(def F local yg_doTo ((P L class) (m g f j t set) (dummy e v n set)) wff
			#"E. e E. v E. n (t = pr e (yb_state n g j) /\ (yb_op P L f g m v n e /\ v = mz))")
		(theorem F yg_stateK ((M G K J T class)) #"K = J -> pr (yb_state M G K) T = pr (yb_state M G J) T" (proof (by congr)))
		# A step from K, a set by HK, gives the parts by INV and AT
		(define (step-to hk inv at-names)
			`(!! opsUse k (La1i ,hk) ,(uses '(e r) '(Lsyl (!! yg_stepE e r) (sylc yg_elL (Lsyl yg_stateK (opsSym anr)) anl))
				(uses '(v n) `(Lsyl (!! ,at-names v n) (Lsyl ,inv (iand ,(at 2 1) ,(snd 'anr))))
					(ex '(e v n) `(iand (mEqTrd ,(fst (at 3 2)) (Lsyl yg_prEq2 ,(fst 'anr))) ,(snd 'anr)))))))
		(theorem F yg_letStep ((P L class) (t m g x f j set)) #"pr (yb_state m g (yb_let x f j)) t e. yb_step P L -> yg_letTo P L m g x f j t"
			(step-to (pS (n 5) V V V) 'yg_letE 'yg_letsAt))
		(theorem F yg_doStep ((P L class) (t m g f j set)) #"pr (yb_state m g (yb_do f j)) t e. yb_step P L -> yg_doTo P L m g f j t"
			(step-to (pS (n 6) V V) 'yg_doE 'yg_dosAt))
		(theorem F yg_letBody ((P L M G K E R class) (bound x f j v n set))
			#"(K = yb_let x f j /\ R = yb_state n (yb_set G x v) j) /\ (yb_op P L f G M v n E /\ ~ v = mz) -> yg_body P L M G K E R"
			(with-dummies (c w i a b) `(orld (orld ,(ex '(x f j v n) '(iand anrl (orld (iand (Lsyl anl anl) (iand anrr (Lsyl anr anl))))))))))
		(theorem F yg_doBody ((P L M G K E R class) (bound x f j v n set))
			#"(K = yb_do f j /\ R = yb_state n G j) /\ (yb_op P L f G M v n E /\ v = mz) -> yg_body P L M G K E R"
			(with-dummies (c w i a b) `(orld (orld ,(ex '(x f j v n) '(iand anrl (orrd (iand (Lsyl anl anl) (iand anrr (Lsyl anr anl))))))))))
		# and back, where HR is that the state after it is a set
		(define (step-iff to hk hr body)
			`(ibii ,to
				,(el-ex '(e v n) `(!! opsUse k (La1i ,hk) (!! opsUse r (La1i ,hr)
					(sylc yg_elL (sylc yg_prEq (Lsyl yg_prEq2 (Lsyl yg_prEq2 ,(at 2 1))) (mEqTrd (Lsyl yg_prEq2 anr) (opsSym ,(fst (up 2)))))
						(Lsyl (!! yg_stepI m g k e r) (Lsyl (!! ,body x f j v n) (iand (iand anlr anr) ,(snd (up 2)))))))))))
		(theorem F pub yb_stepLet ((P L class) (t set) (bound m g x f j e v n set))
			#"pr (yb_state m g (yb_let x f j)) t e. yb_step P L <-> E. e E. v E. n (t = pr e (yb_state n (yb_set g x v) j) /\ (yb_op P L f g m v n e /\ ~ v = mz))"
			(step-iff 'yg_letStep (pS (n 5) V V V) (pS V 'yg_putSet V) 'yg_letBody))
		(theorem F pub yb_stepDo ((P L class) (t set) (bound m g f j e v n set))
			#"pr (yb_state m g (yb_do f j)) t e. yb_step P L <-> E. e E. v E. n (t = pr e (yb_state n g j) /\ (yb_op P L f g m v n e /\ v = mz))"
			(step-iff 'yg_doStep (pS (n 6) V V) (pS V V V) 'yg_doBody))

		# The same for the ends of a body, in the context (k = BODY /\ t = pr e r) /\ yg_body, where BODY has the tag OWN
		(define (end-inv own exit branch jump)
			(let ((no (λ (d other) (leaf (clash own other (fst (fst (up d))) (fst 'anr))))))
				(el 'anr (el-or
					(el-ex '(x1 f1 j1 v1 n1) (el-and (el-or (no 2 5) (no 2 6))))
					(el-ex '(c1 w1) (or exit (no 1 4)))
					(el-and (el-or (el-ex '(c1 i1 j1) (or branch (no 2 7)))
						(el-ex '(a1 j1) (el-and (el-or (el-ex '(b1) (or jump (no 3 8))) (el-ex '(c1 w1) (no 3 9)))))))))))
		(define (end-step hk inv)
			`(!! opsUse k (La1i ,hk) ,(uses '(e r) '(Lsyl (!! yg_stepE e r) (sylc yg_elL (Lsyl yg_stateK (opsSym anr)) anl))
				`(Lsyl ,inv (iand (iand ,(at 2 1) ,(fst (at 2 2))) ,(snd (at 2 2)))))))
		# From the context G to a step with the sets K, E and R, given their proofs and that of `yg_body`, which has them last
		(define (end-back hk he hr t-eq body)
			`(!! opsUse k (La1i ,hk) (!! opsUse e (La1i ,he) (!! opsUse r (La1i ,hr)
				(sylc yg_elL (sylc yg_prEq (Lsyl yg_prEq2 (Lsyl yg_prEq2 ,(at 3 1)))
						(mEqTrd (sylc yg_prEq ,(at 3 2) ,(at 3 3)) (opsSym (Lsyl ,t-eq ,(up 3)))))
					(Lsyl (!! yg_stepI m g k e r) ,body))))))
		(theorem F yg_atN ((G A B T X class)) #"A = B -> (yb_at G A T X <-> yb_at G B T X)" (proof (by congr)))
		(theorem F yg_stateJ ((M G J K class)) #"J = K -> yb_state M G J = yb_state M G K" '(Lsyl yg_prEq2 yg_prEq2))

		(theorem F yg_exitI ((c c1 set)) #"linux_amd64_exit c = linux_amd64_exit c1 -> c1 = c" `(Lsyl Teqcom ,(tuple-inj 2 (n 4) (n 3) V)))
		(def F local yg_exits ((G class) (c t set) (dummy w set)) wff #"E. w (t = pr (linux_amd64_exitEvent w) mz /\ yb_at G c (yb_bv u40) w)")
		(theorem F yg_exitE ((P L M G class) (k c e r t set)) #"(k = linux_amd64_exit c /\ t = pr e r) /\ yg_body P L M G k e r -> yg_exits G c t"
			(end-inv 4
				(leaf (ex '(w1) `(iand (mEqTrd ,(snd (fst (up 1))) (sylc yg_prEq ,(sel 'anr 'anr 'anr 'anl) ,(sel 'anr 'anr 'anr 'anr)))
					(mpbid (Lsyl yg_atN (Lsyl yg_exitI (mEqTrd (opsSym ,(fst (fst (up 1)))) ,(fst 'anr)))) ,(sel 'anr 'anr 'anl)))))
				#f #f))
		(theorem F yg_exitStep ((P L class) (m g c t set)) #"pr (yb_state m g (linux_amd64_exit c)) t e. yb_step P L -> yg_exits g c t"
			(end-step (pS (n 4) (n 3) V) 'yg_exitE))
		(theorem F yg_exitBody ((P L M G K E R class) (bound c w set))
			#"K = linux_amd64_exit c /\ (yb_at G c (yb_bv u40) w /\ (E = linux_amd64_exitEvent w /\ R = mz)) -> yg_body P L M G K E R"
			(with-dummies (x f j v n i a b) `(orld (orrd ,(ex '(c w) 'Lid)))))
		(theorem F pub yb_stepExit ((P L class) (t set) (bound m g c w set))
			#"pr (yb_state m g (linux_amd64_exit c)) t e. yb_step P L <-> E. w (t = pr (linux_amd64_exitEvent w) mz /\ yb_at g c (yb_bv u40) w)"
			`(ibii yg_exitStep ,(el-ex '(w) (end-back (pS (n 4) (n 3) V) (pS (n 60) V) (n 0) 'anl
				`(Lsyl (!! yg_exitBody c w) (iand ,(at 3 1) (iand ,(snd (up 3)) (iand ,(at 3 2) ,(at 3 3)))))))))

		(theorem F yg_branchI ((c i j c1 i1 j1 set)) #"yb_branch c i j = yb_branch c1 i1 j1 -> (c1 = c /\ i1 = i) /\ j1 = j"
			`(Lsyl (anim (anim Teqcom Teqcom) Teqcom) ,(tuple-inj 1 (n 7) V V V)))
		(theorem F yg_branchE ((P L M G class) (k c i j e r t set))
			#"(k = yb_branch c i j /\ t = pr e r) /\ yg_body P L M G k e r -> t = pr mz (yb_state M G i) /\ yb_at G c (yb_bv u1) u1 \/ t = pr mz (yb_state M G j) /\ yb_at G c (yb_bv u1) mz"
			(lets
				((parts `(Lsyl yg_branchI (mEqTrd (opsSym ,(fst (fst (up 3)))) ,(fst (at 3 2)))))
					(to (λ (eq) `(iand
						(mEqTrd ,(snd (fst (up 3))) (sylc yg_prEq ,(at 3 1) (mEqTrd ,(snd 'anr) (Lsyl yg_stateJ ,eq))))
						(mpbid (Lsyl yg_atN ,(sel parts 'anl 'anl)) ,(fst 'anr))))))
				(end-inv 7 #f (leaf (split (snd 'anr) `(orld ,(to (sel parts 'anl 'anr))) `(orrd ,(to (snd parts))))) #f)))
		(theorem F yg_branchStep ((P L class) (m g c i j t set))
			#"pr (yb_state m g (yb_branch c i j)) t e. yb_step P L -> t = pr mz (yb_state m g i) /\ yb_at g c (yb_bv u1) u1 \/ t = pr mz (yb_state m g j) /\ yb_at g c (yb_bv u1) mz"
			(end-step (pS (n 7) V V V) 'yg_branchE))
		(theorem F yg_branchBody ((P L M G K E R class) (bound c i j set))
			#"(K = yb_branch c i j /\ E = mz) /\ (yb_at G c (yb_bv u1) u1 /\ R = yb_state M G i \/ yb_at G c (yb_bv u1) mz /\ R = yb_state M G j) -> yg_body P L M G K E R"
			(with-dummies (x f v n w a b) `(orrd (iand anlr (orld ,(ex '(c i j) '(iand anll anr)))))))
		(theorem F pub yb_stepBranch ((P L class) (t set) (bound m g c i j set))
			#"pr (yb_state m g (yb_branch c i j)) t e. yb_step P L <-> t = pr mz (yb_state m g i) /\ yb_at g c (yb_bv u1) u1 \/ t = pr mz (yb_state m g j) /\ yb_at g c (yb_bv u1) mz"
			(let ((to (λ (side) (end-back (pS (n 7) V V V) (n 0) (pS V V V) 'anl
						`(Lsyl (!! yg_branchBody c i j) (iand (iand ,(at 3 1) ,(at 3 2)) (,side (iand ,(snd (up 3)) ,(at 3 3)))))))))
				`(ibii yg_branchStep (eori ,(to 'orld) ,(to 'orrd)))))

		(theorem F yg_jumpI ((b a b1 a1 set)) #"yb_jump b a = yb_jump b1 a1 -> b1 = b /\ a1 = a" `(Lsyl (anim Teqcom Teqcom) ,(tuple-inj 1 (n 8) V V)))
		(def F local yg_jumps ((P M G class) (b a t set) (dummy j set)) wff
			#"E. j (t = pr mz (yb_state M (yb_args G a) j) /\ (yb_argsOk G a /\ pr b (pr (yb_types (yb_args G a)) j) e. P))")
		(theorem F yg_jumpC ((P T M G B A B2 A2 J class))
			#"B = B2 /\ A = A2 -> (T = pr mz (yb_state M (yb_args G A) J) /\ (yb_argsOk G A /\ pr B (pr (yb_types (yb_args G A)) J) e. P) <-> T = pr mz (yb_state M (yb_args G A2) J) /\ (yb_argsOk G A2 /\ pr B2 (pr (yb_types (yb_args G A2)) J) e. P))"
			(proof (by congr)))
		(theorem F yg_jumpE ((P L M G class) (k b a e r t set)) #"(k = yb_jump b a /\ t = pr e r) /\ yg_body P L M G k e r -> yg_jumps P M G b a t"
			(end-inv 8 #f #f
				(leaf (ex '(j1) `(mpbid (Lsyl yg_jumpC (Lsyl yg_jumpI (mEqTrd (opsSym ,(fst (fst (up 3)))) ,(fst 'anr)))) (iand
					(mEqTrd ,(snd (fst (up 3))) (sylc yg_prEq ,(at 3 1) ,(snd (at 3 2)))) (iand ,(fst (at 3 2)) ,(snd 'anr))))))))
		(theorem F yg_jumpStep ((P L class) (m g b a t set)) #"pr (yb_state m g (yb_jump b a)) t e. yb_step P L -> yg_jumps P m g b a t"
			(end-step (pS (n 8) V V) 'yg_jumpE))
		(theorem F yg_jumpBody ((P L M G K E R class) (bound b a j set))
			#"(K = yb_jump b a /\ E = mz) /\ ((yb_argsOk G a /\ R = yb_state M (yb_args G a) j) /\ pr b (pr (yb_types (yb_args G a)) j) e. P) -> yg_body P L M G K E R"
			(with-dummies (x f v n c w i) `(orrd (iand anlr (orrd ,(ex '(a j) `(iand anrl (orld ,(ex '(b) '(iand anll anrr))))))))))
		(theorem F pub yb_stepJump ((P L class) (t set) (bound m g b a j set))
			#"pr (yb_state m g (yb_jump b a)) t e. yb_step P L <-> E. j (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ pr b (pr (yb_types (yb_args g a)) j) e. P))"
			`(ibii yg_jumpStep ,(el-ex '(j) (end-back (pS (n 8) V V) (n 0) '(ax_mp (ax_mp yg_setS yg_prSet) yg_prSet) 'anl
				`(Lsyl (!! yg_jumpBody b a j) (iand (iand ,(at 3 1) ,(at 3 2)) (iand (iand ,(sel (up 3) 'anr 'anl) ,(at 3 3)) ,(sel (up 3) 'anr 'anr))))))))
))
