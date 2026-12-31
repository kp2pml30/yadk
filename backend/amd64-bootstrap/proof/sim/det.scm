# How the bottom machine steps from each form of body: the relation of the step, that it is a function where the op is,
# and that runs keep their environments maps to values of numbers
(define-library (backend amd64-bootstrap proof sim det)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt bkM-mul)
		(only (logic nat peano logic cong) congr-name congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof sim wides) F) backend/amd64-bootstrap/proof/sim/wides:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/det"))
		(import-unit F backend/amd64-bootstrap/proof/sim/wides:F)

		# A context is G /\ P1 /\ ... /\ Pd; `(at d i)` proves Pi in it, `(up k)` drops the last k
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define (note p body) (list 'Lmpd p (list 'exp body)))
		# Eliminations prove X -> G -> Q, so that X, with its E., is in no context: `el` for a proof of X in G, `el-and`
		# adds A of A /\ B to G, `leaf` adds X
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-and k) (list 'xAnd k))
		(define (el-or . ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		# E. NAMES X -> G -> E. NAMES Y, from a proof of Y in G /\ X
		(define (keep names body) (list 'Lcom12 (foldr (λ (x k) (list '!! 'eximd x k)) (list 'exp body) names)))
		(define (split p l r) (list 'Lmpd p (list 'eord (list 'exp l) (list 'exp r))))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body)
			(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (cong2 a b) (list 'sylc 'xPairEq a b))
		(define (to a b) (list 'mEqTrd a (list 'opsSym b)))
		(define (pS . xs) (let ((r (reverse xs))) (fold (λ (t x) (list 'xSetP x t)) (car r) (cdr r))))
		(define V 'xSetS)
		(define (n k) (list 'xSetN (bkM-nat k)))
		(define (ne a b)
			(if (< a b) (list 'xLtNe (bkM-nat a) (bkM-lt a b)) (list 'mt 'Teqcom (list 'xLtNe (bkM-nat b) (bkM-lt b a)))))
		# X = pr A _ and X = pr B _ for numerals A and B that differ
		(define (clash a b e f) (list 'xTag (n a) (n b) (ne a b) e f))
		(define (inj a b c d e) (list 'xInjD a b c d e))

		# The disjuncts of `yb_step` at the state <M, <G, K>> and the step <E, R>
		(def F local abpD_body ((P L M G K E R class) (dummy x f j v n c w i a b set)) wff
			#"E. x E. f E. j E. v E. n (yb_op P L f G M v n E /\ (K = yb_let x f j /\ (~ v = mz /\ R = yb_state n (yb_set G x v) j) \/ K = yb_do f j /\ (v = mz /\ R = yb_state n G j))) \/ E. c E. w (K = linux_amd64_exit c /\ (yb_at G c (yb_bv u40) w /\ (E = linux_amd64_exitEvent w /\ R = mz))) \/ E = mz /\ (E. c E. i E. j (K = yb_branch c i j /\ (yb_at G c (yb_bv u1) u1 /\ R = yb_state M G i \/ yb_at G c (yb_bv u1) mz /\ R = yb_state M G j)) \/ E. a E. j ((yb_argsOk G a /\ R = yb_state M (yb_args G a) j) /\ (E. b (K = yb_jump b a /\ pr b (pr (yb_types (yb_args G a)) j) e. P) \/ E. c E. w (K = yb_jumpInd c a /\ (yb_at G c (yb_code (yb_types (yb_args G a))) w /\ yb_blockAt P L (yb_types (yb_args G a)) w j)))))")
		(theorem F abpD_bodyC ((P L M G K E R M2 G2 K2 class))
			#"(M = M2 /\ G = G2) /\ K = K2 -> (abpD_body P L M G K E R <-> abpD_body P L M2 G2 K2 E R)"
			(proof (by congr)))
		(define ST (pS V V V))
		(theorem F abpD_stepE ((P L class) (m g k t set) (bound e r set))
			#"pr (yb_state m g k) t e. yb_step P L -> E. e E. r (t = pr e r /\ abpD_body P L m g k e r)"
			(with-dummies (x f j v n c w i a b) (el `(!! xRelE s t1 ,ST xSetS)
				(el-ex '(s t1)
					(el-and
						(el-ex '(m1 g1 k1)
							(keep '(e r)
								(let ((i1 (inj V (pS V V) V (pS V V) `(mEqTrd (opsSym ,(fst (fst 'anr))) ,(fst (at 2 1))))))
									`(iand (mEqTrd (opsSym ,(snd (at 2 1))) ,(snd (fst 'anr)))
										(mpbid
											(Lsyl abpD_bodyC
												(iand (iand ,(fst i1) ,(fst (inj V V V V (snd i1)))) ,(snd (inj V V V V (snd i1)))))
											,(snd 'anr)))))))))))

		# A body by its parts
		(define (tuple-inj tag parts)
			(let loop ((p0 (inj (n tag) (apply pS parts) (n tag) (apply pS parts) 'Lid)) (parts parts) (acc '()))
				(if (null? (cdr parts))
					(let ((eqs (reverse (cons (snd p0) acc))))
						(fold (λ (l r) (list 'iand l r)) (car eqs) (cdr eqs)))
					(let ((q (inj (car parts) (apply pS (cdr parts)) (car parts) (apply pS (cdr parts)) (snd p0))))
						(loop q (cdr parts) (cons (fst q) acc))))))
		(theorem F abpD_letI ((x f j x1 f1 j1 set)) #"yb_let x f j = yb_let x1 f1 j1 -> (x = x1 /\ f = f1) /\ j = j1"
			(tuple-inj 5 (list V V V)))
		(theorem F abpD_doI ((f j f1 j1 set)) #"yb_do f j = yb_do f1 j1 -> f = f1 /\ j = j1" (tuple-inj 6 (list V V)))
		(theorem F abpD_brI ((c i j c1 i1 j1 set)) #"yb_branch c i j = yb_branch c1 i1 j1 -> (c = c1 /\ i = i1) /\ j = j1"
			(tuple-inj 7 (list V V V)))
		(theorem F abpD_jI ((b a b1 a1 set)) #"yb_jump b a = yb_jump b1 a1 -> b = b1 /\ a = a1" (tuple-inj 8 (list V V)))
		(theorem F abpD_jiI ((c a c1 a1 set)) #"yb_jumpInd c a = yb_jumpInd c1 a1 -> c = c1 /\ a = a1"
			(tuple-inj 9 (list V V)))
		(theorem F abpD_exitI ((c c1 set)) #"linux_amd64_exit c = linux_amd64_exit c1 -> c = c1"
			(snd (inj (n 3) V (n 3) V (snd (inj (n 4) (pS (n 3) V) (n 4) (pS (n 3) V) 'Lid)))))
		# The parts of the step that name them
		(theorem F abpD_opC ((P L F G M V N E F2 class))
			#"F = F2 -> (yb_op P L F G M V N E <-> yb_op P L F2 G M V N E)" (proof (by congr)))
		(theorem F abpD_letR ((N G V X J X2 J2 class))
			#"X2 = X /\ J2 = J -> yb_state N (yb_set G X2 V) J2 = yb_state N (yb_set G X V) J" (proof (by congr)))
		(theorem F abpD_atC ((G A B T X class)) #"A = B -> (yb_at G A T X <-> yb_at G B T X)" (proof (by congr)))
		(theorem F abpD_brC ((M G R C I J C2 I2 J2 class))
			#"(C = C2 /\ I = I2) /\ J = J2 -> ((yb_at G C (yb_bv u1) u1 /\ R = yb_state M G I \/ yb_at G C (yb_bv u1) mz /\ R = yb_state M G J) <-> (yb_at G C2 (yb_bv u1) u1 /\ R = yb_state M G I2 \/ yb_at G C2 (yb_bv u1) mz /\ R = yb_state M G J2))"
			(proof (by congr)))
		(theorem F abpD_jC ((P M G R J B A B2 A2 class))
			#"B = B2 /\ A = A2 -> ((yb_argsOk G A /\ R = yb_state M (yb_args G A) J) /\ pr B (pr (yb_types (yb_args G A)) J) e. P <-> (yb_argsOk G A2 /\ R = yb_state M (yb_args G A2) J) /\ pr B2 (pr (yb_types (yb_args G A2)) J) e. P)"
			(proof (by congr)))
		(theorem F abpD_jiC ((P L M G R J W C A C2 A2 class))
			#"C = C2 /\ A = A2 -> ((yb_argsOk G A /\ R = yb_state M (yb_args G A) J) /\ (yb_at G C (yb_code (yb_types (yb_args G A))) W /\ yb_blockAt P L (yb_types (yb_args G A)) W J) <-> (yb_argsOk G A2 /\ R = yb_state M (yb_args G A2) J) /\ (yb_at G C2 (yb_code (yb_types (yb_args G A2))) W /\ yb_blockAt P L (yb_types (yb_args G A2)) W J))"
			(proof (by congr)))

		# The disjuncts of `abpD_body` at a body of the form FORM: REAL proves the goal in the case of that form, and the others
		# have other tags. The names of the conclusion's E. are those of the dummies they come from
		(define (keep-el names k) (list 'Lcom12 (foldr (λ (x k) (list '!! 'eximd x k)) (list 'Lcom12 k) names)))
		(define (body-inv form real)
			(lets
				((tag (cdr (assq form '((let . 5) (do . 6) (exit . 4) (branch . 7) (jump . 8) (jumpInd . 9)))))
					(kept (cdr (assq form '((let v n) (do v n) (exit w) (branch) (jump j) (jumpInd j w)))))
					(nm (λ (d) (if (memq d kept) d (string->symbol (string-append (symbol->string d) "1")))))
					(nms (λ (ds) (map nm ds)))
					(no (λ (d other) (leaf (clash tag other (fst (up d)) (fst 'anr)))))
					# a case refuted, its names taken for no goal that has them
					(dis (λ (names k) (list 'syl6 '(ax_mp tru (Lcom12 absurd)) (el-ex names k))))
					(letdo
						(case form
							((let) (el-ex (nms '(x f j)) (keep-el '(v n) (el-and (el-or (leaf real) (no 2 6))))))
							((do) (el-ex (nms '(x f j)) (keep-el '(v n) (el-and (el-or (no 2 5) (leaf real))))))
							(else (dis (nms '(x f j v n)) (el-and (el-or (no 2 5) (no 2 6)))))))
					(exit
						(if (eq? form 'exit) (el-ex (nms '(c)) (keep-el '(w) (leaf real))) (dis (nms '(c w)) (no 1 4))))
					(branch (if (eq? form 'branch) (el-ex (nms '(c i j)) (leaf real)) (dis (nms '(c i j)) (no 2 7))))
					(jumps
						(case form
							((jump)
								(el-ex (nms '(a))
									(keep-el '(j) (el-and (el-or (el-ex (nms '(b)) (leaf real)) (el-ex (nms '(c w)) (no 3 9)))))))
							((jumpInd)
								(el-ex (nms '(a))
									(keep-el '(j)
										(el-and (el-or (el-ex (nms '(b)) (no 3 8)) (el-ex (nms '(c)) (keep-el '(w) (leaf real))))))))
							(else (dis (nms '(a j)) (el-and (el-or (el-ex (nms '(b)) (no 3 8)) (el-ex (nms '(c w)) (no 3 9)))))))))
				(el 'anr (el-or letdo exit (el-and (el-or branch jumps))))))
		# the equalities of the parts, from `k` of the statement and of the case, at depth D
		(define (parts lem d) `(Lsyl ,lem (mEqTrd (opsSym ,(fst (up d))) ,(fst 'anr))))
		(theorem F abpD_letE ((P L class) (m g k x f j e r set) (bound v n set))
			#"k = yb_let x f j /\ abpD_body P L m g k e r -> E. v E. n (yb_op P L f g m v n e /\ (~ v = mz /\ r = yb_state n (yb_set g x v) j))"
			(let ((i (parts 'abpD_letI 2)))
				(body-inv 'let
					`(iand (mpbird (Lsyl abpD_opC ,(snd (fst i))) ,(at 2 1))
						(iand ,(fst (snd 'anr))
							(mEqTrd ,(snd (snd 'anr)) (Lsyl abpD_letR (iand (opsSym ,(fst (fst i))) (opsSym ,(snd i))))))))))
		(theorem F abpD_doE ((P L class) (m g k f j e r set) (bound v n set))
			#"k = yb_do f j /\ abpD_body P L m g k e r -> E. v E. n (yb_op P L f g m v n e /\ (v = mz /\ r = yb_state n g j))"
			(let ((i (parts 'abpD_doI 2)))
				(body-inv 'do
					`(iand (mpbird (Lsyl abpD_opC ,(fst i)) ,(at 2 1))
						(iand ,(fst (snd 'anr)) (mEqTrd ,(snd (snd 'anr)) (Lsyl xEq2 (Lsyl xEq2 (opsSym ,(snd i))))))))))
		(theorem F abpD_exitE ((P L class) (m g k c e r set) (bound w set))
			#"k = linux_amd64_exit c /\ abpD_body P L m g k e r -> E. w (yb_at g c (yb_bv u40) w /\ (e = linux_amd64_exitEvent w /\ r = mz))"
			(body-inv 'exit `(iand (mpbird (Lsyl abpD_atC ,(parts 'abpD_exitI 1)) ,(fst (snd 'anr))) ,(snd (snd 'anr)))))
		(theorem F abpD_branchE ((P L class) (m g k c i j e r set))
			#"k = yb_branch c i j /\ abpD_body P L m g k e r -> e = mz /\ (yb_at g c (yb_bv u1) u1 /\ r = yb_state m g i \/ yb_at g c (yb_bv u1) mz /\ r = yb_state m g j)"
			(body-inv 'branch `(iand ,(at 2 1) (mpbird (Lsyl abpD_brC ,(parts 'abpD_brI 2)) ,(snd 'anr)))))
		(theorem F abpD_jumpE ((P L class) (m g k b a e r set) (bound j set))
			#"k = yb_jump b a /\ abpD_body P L m g k e r -> E. j (e = mz /\ ((yb_argsOk g a /\ r = yb_state m (yb_args g a) j) /\ pr b (pr (yb_types (yb_args g a)) j) e. P))"
			(body-inv 'jump `(iand ,(at 3 1) (mpbird (Lsyl abpD_jC ,(parts 'abpD_jI 3)) (iand ,(at 3 2) ,(snd 'anr))))))
		(theorem F abpD_jumpIndE ((P L class) (m g k c a e r set) (bound j w set))
			#"k = yb_jumpInd c a /\ abpD_body P L m g k e r -> E. j E. w (e = mz /\ ((yb_argsOk g a /\ r = yb_state m (yb_args g a) j) /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j)))"
			(body-inv 'jumpInd `(iand ,(at 3 1) (mpbird (Lsyl abpD_jiC ,(parts 'abpD_jiI 3)) (iand ,(at 3 2) ,(snd 'anr))))))

		# A pair with a set as its 2nd part is a set and gives that part, also where its 1st part, such as the types of a
		# block, is not known to be a set
		(theorem F abpD_notA ((A class) (bound y set)) #"~ xSet A -> ~ y = A" '(ax_mp (!! iex y) con3))
		(theorem F abpD_prNo ((A B class) (s set) (bound y set))
			#"~ xSet A -> (s ec. pr A B <-> A. y ~ y es. s \/ A. y (y es. s <-> y = B))"
			'(bitrd (La1i (!! xMemC y)) (oreqd (!! aleqd y (Lsyl bibin2 abpD_notA)) (!! aleqd y (bieq2d (Lsyl bior1 abpD_notA))))))
		(theorem F abpD_setExt ((a b set) (bound y set)) #"a =s b <-> A. y (y es. a <-> y es. b)"
			'(bitr (bicom mSetEq) (!! aleqi y (bieq mMember mMember))))
		(theorem F abpD_prSetS ((A B class) (bound a b p set)) #"xSet A /\ xSet B -> xSet (pr A B)"
			`(!! opsUse a anl @ !! opsUse b ,(snd (up 1)) @ Lmpd (La1i (xSetP xSetS xSetS)) @ !! eximd p @ exp
				(mEqTrd anr ,(cong2 (at 3 1) (at 3 2)))))
		(theorem F abpD_inj2S ((A class) (b c set) (bound a set)) #"xSet A /\ pr A b = pr A c -> b = c"
			`(!! opsUse a anl @ Lsyl (bi2i mSetEq) @ Lsyl anr @ Lsyl xInj @
				mEqTrd (Lsyl xEq1 anr) @ mEqTrd ,(snd 'anl) (opsSym (Lsyl xEq1 anr))))
		(theorem F abpD_prSet ((A B class)) #"xSet B -> xSet (pr A B)"
			(let ((d (λ (i) (at 4 i))))
				`(casesd
					(exp (Lsyl (!! abpD_prSetS a b p) (iand anr anl)))
					# where A is no set, pr A B is {0, {B}}
					(exp @ !! opsUse b anl @ !! opsUse e (La1i emptySet) @ !! opsUse s (La1i (! pairExists b b s)) @
						!! opsUse p (La1i (! pairExists e s p)) @ Lsyl (!! iex p) @ !! iald x @ bitr4d
						(bitrd (La1i mMember) @ bitrd (Lsyl upAt anr) @ oreqd
							(bitrd (La1i abpD_setExt) @ !! aleqd y @ Lsyl bibin2 @ Lsyl (!! eal y) ,(d 2))
							(bitrd (La1i abpD_setExt) @ !! aleqd y @ bieq2d @ bitrd (Lsyl upAt ,(d 3)) @
								bitrd (La1i oridm) @ bitrd (La1i (bicom mSetEq)) (Lsyl Teqeq2 ,(d 1))))
						(Lsyl (!! abpD_prNo y) ,(snd (up 4)))))))
		(theorem F abpD_inj2 ((A class) (b c set)) #"pr A b = pr A c -> b = c"
			`(casesd
				(exp (Lsyl (!! abpD_inj2S a) (iand anr anl)))
				# {b} is in pr A b, so in pr A c, which has no set with b in it but {c}
				(exp @ !! opsUse s (La1i (! pairExists b b s))
					,(split
						`(mpbid (Lsyl (!! abpD_prNo y) ,(snd (up 1))) @ mpbid (Lsyl bCEval ,(fst (up 1))) @
							mpbird (Lsyl (!! abpD_prNo y) ,(snd (up 1))) @ orrd @ !! iald y @
							bitrd (Lsyl upAt anr) @ bitrd (La1i oridm) (La1i (bicom mSetEq)))
						`(sylc absurd (Lsyl (! get y b _ _ (bi1d (noteqd elemEq))) anr) (Lsyl upLeft ,(at 2 1)))
						`(mpbid (Lsyl (!! xSingleC y) anr) (Lsyl upLeft ,(at 2 1)))))))

		# Environments and programs as maps
		(def F abp_ybMap ((G class) (dummy x v u set)) wff #"A. x A. v A. u (pr x v e. G -> pr x u e. G -> v = u)")
		(def F abp_ybNat ((G class) (dummy a v t x set)) wff #"A. a A. v (pr a v e. G -> E. t E. x (v = pr t x /\ pNat x))")
		(def F abp_ybEnv ((G class)) wff #"abp_ybMap G /\ abp_ybNat G")
		(theorem F abpD_mapAt ((G A V U class) (ha #"xSet A") (hv #"xSet V") (hu #"xSet U"))
			#"abp_ybMap G -> pr A V e. G -> pr A U e. G -> V = U"
			(let ((m (λ (x i) `(sylc xElL (opsSym ,(cong2 (at 3 1) (at 3 i))) ,x))))
				`(exp @ exp
					,(wits '((a ha) (v hv) (u hu))
						`(mEqTrd (opsSym ,(at 3 2))
							(mEqTrd
								(Lmpd ,(m (snd (up 3)) 3)
									(Lmpd ,(m (snd (fst (up 3))) 2) (Lsyl (!! eal u) (Lsyl (!! eal v) (Lsyl (!! eal a) ,(fst (fst (up 3))))))))
								,(at 3 3)))))))
		(theorem F abpD_layoutW ((P L class) (bound b d w set))
			#"yb_layout P L -> pr b d e. P -> E. w pr b w e. L"
			(with-dummies (c1 e1)
				'(syl6 (!! eximi w anl) (Lsyl (!! eal d) (Lsyl (!! eal b) (Lsyl anl anl))))))
		(theorem F abpD_blockOne ((P L S class) (bound w set) (j1 j2 set))
			#"yb_layout P L /\ (yb_blockAt P L S w j1 /\ yb_blockAt P L S w j2) -> j1 = j2"
			(el '(Lsyl anl anr)
				(el-ex '(b)
					(leaf
						(el '(Lsyl anr (Lsyl anr anl))
							(el-ex '(c)
								(leaf
									(let ((p (λ (i k) `(sylc xElL (Lsyl xEq2 (opsSym ,(at 4 k))) ,(snd (at 4 i))))))
										(wits '((d1 (ax_mp xSetS abpD_prSet)) (d2 (ax_mp xSetS abpD_prSet)))
											`(Lsyl abpD_inj2
												(mEqTrd (opsSym ,(at 4 3))
													(mEqTrd
														(Lmpd ,(p 2 4) @ Lmpd ,(p 1 3) @ Lmpd ,(fst (at 4 2)) @
															sylc (!! xOneWord b c w d1 d2) ,(fst (up 4)) ,(fst (at 4 1)))
														,(at 4 4)))))))))))))

		# 2 steps from 1 body give 1 event and 1 state
		(def F abp_ybOpFun ((P L F G M class) (dummy v n e v2 n2 e2 set)) wff
			#"A. v A. n A. e A. v2 A. n2 A. e2 (yb_op P L F G M v n e -> yb_op P L F G M v2 n2 e2 -> (v = v2 /\ n = n2) /\ e = e2)")
		(theorem F abpD_letEq ((N G X V J N2 V2 class))
			#"N = N2 /\ V = V2 -> yb_state N (yb_set G X V) J = yb_state N2 (yb_set G X V2) J" (proof (by congr)))
		(theorem F abpD_baC ((P L S W J W2 class)) #"W = W2 -> (yb_blockAt P L S W J <-> yb_blockAt P L S W2 J)"
			(proof (by congr)))
		# The 2 steps by LEM, whose E. take NAMES1 and NAMES2; FINAL has their parts last in the context
		(define (fun-of lem names1 names2 final)
			`(exp @ exp
				,(el `(Lsyl ,lem (iand ,(snd (up 2)) ,(snd (up 1))))
					(el-ex names1 (leaf (el `(Lsyl ,lem (iand ,(snd (up 3)) ,(snd (up 1)))) (el-ex names2 (leaf final))))))))
		(define (op-fun d)
			(let ((sp (fold (λ (p x) (list 'Lsyl (list '!! 'eal x) p)) (fst (up d)) '(v n e v2 n2 e2))))
				`(Lmpd ,(fst (at 2 2)) (Lmpd ,(fst (at 2 1)) ,sp))))
		(define (same-e) `(mEqTrd ,(fst (at 2 1)) (opsSym ,(fst 'anr))))
		(theorem F abpD_letFun ((P L class) (bound e e2 set) (m g k x f j r r2 set))
			#"abp_ybOpFun P L f g m /\ k = yb_let x f j -> abpD_body P L m g k e r -> abpD_body P L m g k e2 r2 -> e = e2 /\ r = r2"
			(let ((o (op-fun 4)))
				(fun-of 'abpD_letE '(v n) '(v2 n2)
					`(iand ,(snd o)
						(mEqTrd ,(snd (snd (at 2 1)))
							(mEqTrd (Lsyl abpD_letEq (iand ,(snd (fst o)) ,(fst (fst o)))) (opsSym ,(snd (snd 'anr)))))))))
		(theorem F abpD_doFun ((P L class) (bound e e2 set) (m g k f j r r2 set))
			#"abp_ybOpFun P L f g m /\ k = yb_do f j -> abpD_body P L m g k e r -> abpD_body P L m g k e2 r2 -> e = e2 /\ r = r2"
			(let ((o (op-fun 4)))
				(fun-of 'abpD_doE '(v n) '(v2 n2)
					`(iand ,(snd o)
						(mEqTrd ,(snd (snd (at 2 1))) (mEqTrd (Lsyl xEq1 ,(snd (fst o))) (opsSym ,(snd (snd 'anr)))))))))
		(define Z (n 0))
		(define (map-at a v u) `(Lsyl (abpD_mapAt ,a ,v ,u) ,(snd (fst (up 4)))))
		(theorem F abpD_exitFun ((P L class) (m g k c e r e2 r2 set))
			#"(yb_layout P L /\ abp_ybMap g) /\ k = linux_amd64_exit c -> abpD_body P L m g k e r -> abpD_body P L m g k e2 r2 -> e = e2 /\ r = r2"
			(let*
				((bv (pS Z (n 64)))
					(w `(Lmpd ,(fst 'anr) (Lmpd ,(fst (at 2 1)) ,(map-at V (pS bv V) (pS bv V)))))
					(w (snd (inj bv V bv V w))))
				(fun-of 'abpD_exitE '(w) '(w2)
					`(iand (mEqTrd ,(fst (snd (at 2 1))) (mEqTrd (Lsyl xEq2 ,w) (opsSym ,(fst (snd 'anr)))))
						(mEqTrd ,(snd (snd (at 2 1))) (opsSym ,(snd (snd 'anr))))))))
		(theorem F abpD_branchFun ((P L class) (m g k c i j e r e2 r2 set))
			#"(yb_layout P L /\ abp_ybMap g) /\ k = yb_branch c i j -> abpD_body P L m g k e r -> abpD_body P L m g k e2 r2 -> e = e2 /\ r = r2"
			(lets
				((bv (pS Z (n 1)))
					# the flag at the depth D of the 2 cases, from the 1st case I and the 2nd J
					(flag (λ (d i j a b)
						(snd (inj bv a bv b `(Lmpd ,(fst (at d j)) (Lmpd ,(fst (at d i)) (Lsyl (abpD_mapAt ,V ,(pS bv a) ,(pS bv b)) ,(snd (fst (up (+ d 2))))))))))))
				(fun-of 'abpD_branchE '() '()
					`(iand ,(same-e)
						,(split (snd (at 2 1))
							(split (snd (at 3 2))
								`(mEqTrd ,(snd (at 4 3)) (opsSym ,(snd 'anr)))
								`(sylc absurd (La1i ,(ne 1 0)) ,(flag 4 3 4 (n 1) Z)))
							(split (snd (at 3 2))
								`(sylc absurd (La1i ,(ne 0 1)) ,(flag 4 3 4 Z (n 1)))
								`(mEqTrd ,(snd (at 4 3)) (opsSym ,(snd 'anr)))))))))
		(define (jump-r j) `(mEqTrd ,(snd (fst (snd (at 2 1)))) (mEqTrd (Lsyl xEq2 (Lsyl xEq2 ,j)) (opsSym ,(snd (fst (snd 'anr)))))))
		(theorem F abpD_jumpFun ((P L class) (bound b set) (m g k a e r e2 r2 set))
			#"(yb_layout P L /\ abp_ybMap g) /\ k = yb_jump b a -> abpD_body P L m g k e r -> abpD_body P L m g k e2 r2 -> e = e2 /\ r = r2"
			(fun-of 'abpD_jumpE '(j1) '(j2)
				`(iand ,(same-e)
					,(wits '((d (ax_mp xSetS abpD_prSet)))
						(el
							`(sylc (!! abpD_layoutW b d w) ,(fst (fst (up 5)))
									(sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd (snd (at 3 1)))))
							(el-ex '(w)
								(leaf
									(let ((ba (λ (i) `(Lsyl (!! iex b) (iand anr ,(snd (snd (at 4 i))))))))
										(note `(Lsyl abpD_blockOne (iand ,(fst (fst (up 6))) (iand ,(ba 1) ,(ba 2))))
											`(mEqTrd ,(snd (fst (snd (at 5 1))))
												(mEqTrd (Lsyl xEq2 (Lsyl xEq2 anr)) (opsSym ,(snd (fst (snd (at 5 2))))))))))))))))
		(theorem F abpD_jumpIndFun ((P L class) (m g k c a e r e2 r2 set))
			#"(yb_layout P L /\ abp_ybMap g) /\ k = yb_jumpInd c a -> abpD_body P L m g k e r -> abpD_body P L m g k e2 r2 -> e = e2 /\ r = r2"
			(lets
				((cs '(ax_mp xSetS abpD_prSet))
					(w `(Lsyl abpD_inj2 (Lmpd ,(fst (snd (snd 'anr))) (Lmpd ,(fst (snd (snd (at 2 1)))) ,(map-at V cs cs)))))
					(j `(Lsyl abpD_blockOne
						(iand ,(fst (fst (up 4)))
							(iand ,(snd (snd (snd (at 2 1)))) (mpbird (Lsyl abpD_baC ,w) ,(snd (snd (snd 'anr)))))))))
				(fun-of 'abpD_jumpIndE '(j1 w1) '(j2 w2) `(iand ,(same-e) ,(jump-r j)))))

		(def F abp_ybDet ((P L G M K class) (dummy x f j c i a b set)) wff
			#"E. x E. f E. j (K = yb_let x f j /\ abp_ybOpFun P L f G M) \/ E. f E. j (K = yb_do f j /\ abp_ybOpFun P L f G M) \/ E. c K = linux_amd64_exit c \/ E. c E. i E. j K = yb_branch c i j \/ E. b E. a K = yb_jump b a \/ E. c E. a K = yb_jumpInd c a")
		(theorem F abpD_bodyFun ((P L class) (bound e e2 set) (m g k r r2 set))
			#"(yb_layout P L /\ abp_ybMap g) /\ abp_ybDet P L g m k -> abpD_body P L m g k e r -> abpD_body P L m g k e2 r2 -> e = e2 /\ r = r2"
			(let ((form (λ (lem) `(Lsyl ,lem (iand ,(fst (up 1)) anr)))))
				(el 'anr
					(el-or
						(el-ex '(x f j) (leaf `(Lsyl (!! abpD_letFun e e2) (iand ,(snd 'anr) ,(fst 'anr)))))
						(el-ex '(f j) (leaf `(Lsyl (!! abpD_doFun e e2) (iand ,(snd 'anr) ,(fst 'anr)))))
						(el-ex '(c) (leaf (form 'abpD_exitFun)))
						(el-ex '(c i j) (leaf (form 'abpD_branchFun)))
						(el-ex '(b a) (leaf (form '(!! abpD_jumpFun b))))
						(el-ex '(c a) (leaf (form 'abpD_jumpIndFun)))))))
		(theorem F pub abp_ybStepFun ((P L class) (m g k t1 t2 set))
			#"yb_layout P L -> abp_ybMap g -> abp_ybDet P L g m k -> pr (yb_state m g k) t1 e. yb_step P L -> pr (yb_state m g k) t2 e. yb_step P L -> t1 = t2"
			`(exp @ exp @ exp @ exp
				,(el `(Lsyl abpD_stepE ,(at 2 1))
					(el-ex '(e r)
						(leaf
							(el `(Lsyl abpD_stepE ,(snd (up 1)))
								(el-ex '(e2 r2)
									(leaf
										(let ((q `(Lmpd ,(snd 'anr) (Lmpd ,(snd (at 2 1)) (Lsyl (!! abpD_bodyFun e e2) ,(fst (fst (up 2))))))))
											`(mEqTrd ,(fst (at 2 1)) (mEqTrd ,(cong2 (fst q) (snd q)) (opsSym ,(fst 'anr)))))))))))))
		# The step from a let or a do is the op's
		(define (op-step lem)
			`(exp ,(el '(Lsyl abpD_stepE anr) (keep '(e r) `(iand ,(fst 'anr) (Lsyl ,lem (iand ,(fst (up 1)) ,(snd 'anr))))))))
		(theorem F pub abp_ybLetE ((P L class) (m g k x f j t set) (bound e r v n set))
			#"k = yb_let x f j -> pr (yb_state m g k) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. v E. n (yb_op P L f g m v n e /\ (~ v = mz /\ r = yb_state n (yb_set g x v) j)))"
			(op-step 'abpD_letE))
		(theorem F pub abp_ybDoE ((P L class) (m g k f j t set) (bound e r v n set))
			#"k = yb_do f j -> pr (yb_state m g k) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. v E. n (yb_op P L f g m v n e /\ (v = mz /\ r = yb_state n g j)))"
			(op-step 'abpD_doE))

		# Ops of 1 outcome
		(theorem F pub abp_ybOpFunC ((P L F G M F2 class))
			#"F = F2 -> (abp_ybOpFun P L F G M <-> abp_ybOpFun P L F2 G M)" (proof (by congr)))
		(theorem F abpD_andL ((A B G Q wff) (h #"A -> G /\ B -> Q")) #"A /\ B -> G -> Q"
			'(exp @ sylc h (Lsyl anl anl) (iand anr (Lsyl anr anl))))
		(theorem F abpD_tag2
			((G Q wff) (T A B C D X class) (ht #"xSet T") (ha #"xSet A") (hc #"xSet C") (hb #"xSet B") (hd #"xSet D")
				(ne #"~ A = C") (e #"G -> X = pr T (pr A B)") (f #"G -> X = pr T (pr C D)"))
			#"G -> Q"
			'(xTag ha hc ne (La1i mEqId) (Lsyl anr (xInjD ht (xSetP ha hb) ht (xSetP hc hd) (mEqTrd (opsSym e) f)))))
		(theorem F abpD_layoutL ((P L class) (bound b c d set)) #"yb_layout P L -> pr b c e. L -> pr b d e. L -> c = d"
			(with-dummies (w1 e1) '(Lsyl (!! eal d) (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl anr anl))))))
		(theorem F abpD_natC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F abpD_natExC ((V W class) (bound t x set))
			#"V = W -> (E. t E. x (V = pr t x /\ pNat x) <-> E. t E. x (W = pr t x /\ pNat x))" (proof (by congr)))
		(theorem F abpD_natV ((G A W class) (bound t x set) (ha #"xSet A") (hw #"xSet W"))
			#"abp_ybNat G -> pr A W e. G -> E. t E. x (W = pr t x /\ pNat x)"
			`(exp
				,(wits '((a ha) (v hw))
					`(mpbid (Lsyl abpD_natExC ,(at 2 2))
						(Lmpd (sylc xElL (opsSym ,(cong2 (at 2 1) (at 2 2))) ,(snd (up 2)))
							(Lsyl (!! eal v) (Lsyl (!! eal a) ,(fst (up 2)))))))))
		(theorem F abpD_natAt ((G A T X class) (ha #"xSet A") (ht #"xSet T") (hx #"xSet X"))
			#"abp_ybNat G -> pr A (pr T X) e. G -> pNat X"
			`(exp
				,(el `(Lmpd anr (Lsyl (abpD_natV ha ,(pS 'ht 'hx)) anl))
					(el-ex '(t1 x1)
						(el-and (leaf `(mpbird (Lsyl abpD_natC ,(snd (inj 'ht 'hx V V (at 2 1)))) anr)))))))
		(theorem F abpD_ltNat ((A B class)) #"pNat A -> paLT A B -> pNat B"
			'(exp @ !! opsUse d anr @ mpbid (Lsyl abpD_natC (Lsyl anr anr))
				(sylc pAddNat (Lsyl pSuccNat (Lsyl anl anl)) (Lsyl indNatCv (Lsyl anl anr)))))
		(theorem F abpD_powNat ((N W Z class)) #"yb_bits N Z -> N = W -> pNat (pow2 W)"
			'(exp @ mpbid (Lsyl abpD_natC (Lsyl xPow anr))
				(sylc abpD_ltNat (Lsyl anl (Lsyl anr anl)) (Lsyl anr (Lsyl anr anl)))))
		(theorem F abpD_remAddC ((X Y W X2 Y2 W2 Z class))
			#"(X = X2 /\ Y = Y2) /\ W = W2 -> (paRem (pAdd X Y) (pow2 W) Z <-> paRem (pAdd X2 Y2) (pow2 W2) Z)"
			(proof (by congr)))
		(theorem F abpD_remC ((X K X2 K2 Z class))
			#"X = X2 /\ K = K2 -> (paRem X (pow2 K) Z <-> paRem X2 (pow2 K2) Z)" (proof (by congr)))
		(theorem F abpD_remMulC ((X K W X2 K2 W2 Z class))
			#"(X = X2 /\ K = K2) /\ W = W2 -> (paRem (pMul X (pow2 K)) (pow2 W) Z <-> paRem (pMul X2 (pow2 K2)) (pow2 W2) Z)"
			(proof (by congr)))
		(theorem F abpD_remProdC ((X Y W X2 Y2 W2 Z class))
			#"(X = X2 /\ Y = Y2) /\ W = W2 -> (paRem (pMul X Y) (pow2 W) Z <-> paRem (pMul X2 Y2) (pow2 W2) Z)"
			(proof (by congr)))
		(theorem F abpD_quoC ((X Y X2 Y2 Z class)) #"X = X2 /\ Y = Y2 -> (word_div X Y Z <-> word_div X2 Y2 Z)" (proof (by congr)))
		(theorem F abpD_restC ((X Y X2 Y2 Z class)) #"X = X2 /\ Y = Y2 -> (paRem X Y Z <-> paRem X2 Y2 Z)" (proof (by congr)))
		(theorem F abpD_ltC ((X Y X2 Y2 class)) #"X = X2 /\ Y = Y2 -> (paLT X Y <-> paLT X2 Y2)" (proof (by congr)))
		(theorem F abpD_atTC ((G B X K K2 class))
			#"K = K2 -> (yb_at G B (yb_bv (pMul u8 K)) X <-> yb_at G B (yb_bv (pMul u8 K2)) X)" (proof (by congr)))
		(theorem F abpD_ltPowC ((Z N W class)) #"N = W -> (paLT Z (pow2 N) <-> paLT Z (pow2 W))" (proof (by congr)))
		(theorem F abpD_remSubC ((Z Y W X Y2 W2 X2 class))
			#"(Y = Y2 /\ W = W2) /\ X = X2 -> (paRem (pAdd Z Y) (pow2 W) X <-> paRem (pAdd Z Y2) (pow2 W2) X2)"
			(proof (by congr)))
		(theorem F abpD_divC ((X K X2 K2 Z class))
			#"X = X2 /\ K = K2 -> (word_div X (pow2 K) Z <-> word_div X2 (pow2 K2) Z)" (proof (by congr)))
		(theorem F abpD_divNat ((X K Q class)) #"word_div X K Q -> pNat K"
			'(!! opsUse r Lid @ sylc abpD_ltNat (Lsyl indNatCv (Lsyl anl (Lsyl anl anr))) (Lsyl anr (Lsyl anl anr))))
		(theorem F abpD_swC ((M P K X P2 K2 X2 class))
			#"(P = P2 /\ K = K2) /\ X = X2 -> seq_write M P (mem_raw_le K X) K = seq_write M P2 (mem_raw_le K2 X2) K2"
			(proof (by congr)))

		# The disjuncts of `yb_op`: (op TOP SUB REST) is a disjunct F = <TOP, <SUB, REST>> /\ _, REST proving the set of
		# the rest. `gen` refutes the disjuncts of other ops than TGT and calls K at its own with the depth and where the
		# conjuncts were put; the E. take the names of the tree with the suffix POOL
		(define op-tree
			(let ((v2 (pS V V)) (v3 (pS V V V)))
				`(or
					(and2
						(or
							(or (ex (n x) (op 0 0 ,v2)) (ex (b s k w) (op 0 1 ,V)))
							(ex (n z)
								(and1
									(or
										(ex (a b w x y) (and1 (or (op 1 0 ,v2) (op 1 1 ,v2) (op 1 2 ,v2) (op 1 3 ,v2) (op 1 8 ,v2) (op 1 9 ,v2) (op 1 10 ,v2))))
										(ex (a k w x) (and1 (or (op 1 4 ,v2) (op 1 5 ,v2) (op 1 6 ,v2) (op 1 7 ,v2))))
										(ex (a b w x y) (and1 (or ,@(map (λ (i) `(op 1 ,i ,v2)) (iota 11 1 20)))))
										(ex (a k w x) (and1 (or (op 1 20 ,v2) (op 1 21 ,v2)))))))
							(ex (a s w) (or (op 3 0 ,V) (op 3 1 ,v2)))))
					(and2 (ex (a p k b x) (and1 (or (op 2 0 ,v2) (op 2 1 ,v3) (op 2 2 ,v2)))))
					(or (ex (n c r) (and1 (or (ex (f a x p) (and1 (or (or (op 4 0 ,v3) (op 4 1 ,v3))
								(or (op 4 5 ,v3) (ex (k j y) (and1 (op 4 4 ,(pS V V V V V)))))))) (op 4 2 ,V))))
						(ex (f a n x p c r) (and1 (or (op 16 0 ,v3) (op 16 1 ,v3))))))))
		(define (nm pool x) (string->symbol (string-append (symbol->string x) pool)))
		(define (gen node d ps pool tgt k)
			(case (car node)
				((ex) (el-ex (map (λ (x) (nm pool x)) (cadr node)) (gen (caddr node) d ps pool tgt k)))
				((or) (apply el-or (map (λ (x) (gen x d ps pool tgt k)) (cdr node))))
				((and1) (el-and (gen (cadr node) (+ d 1) (append ps (list (+ d 1))) pool tgt k)))
				((and2) (list 'abpD_andL (gen (cadr node) (+ d 1) (append ps (list (+ d 1))) pool tgt k)))
				((op)
					(let ((top (cadr node)) (sub (caddr node)) (rest (cadddr node)))
						(leaf
							(cond
								((not (= top (car tgt))) (clash (car tgt) top '(La1i mEqId) (fst 'anr)))
								((not (= sub (cadr tgt)))
									`(abpD_tag2 ,(n top) ,(n (cadr tgt)) ,(n sub) ,(caddr tgt) ,rest ,(ne (cadr tgt) sub) (La1i mEqId) ,(fst 'anr)))
								(else (k (+ d 1) (append ps (list (+ d 1)))))))))))
		# In H /\ op1 /\ op2 for H the layout and the map: CMP proves the goal from the depth, the places and the pools of
		# the 2 outcomes
		(define (op-fun tgt cmp)
			(with-dummies (cpk1 cpk2 cpk3 cpk4 cpk5 cpk6)
				`(!! iald v @ !! iald n @ !! iald e @ !! iald v2 @ !! iald n2 @ !! iald e2 @ exp @ exp
					,(el (at 2 1)
						(gen op-tree 2 '() "sa" tgt
							(λ (d1 ps1)
								(el (at d1 2) (gen op-tree d1 '() "sb" tgt (λ (d2 ps2) (cmp d2 ps1 ps2 "sa" "sb"))))))))))
		(define (mp f . args) (fold (λ (acc a) (list 'Lmpd a acc)) f args))
		# the parts of the 2 ops, equal by the shape of PARTS
		(define (op-eqs e parts)
			(if (null? (cddr parts))
				(let ((q (inj (car parts) (cadr parts) (car parts) (cadr parts) e))) (list (fst q) (snd q)))
				(let* ((rest (apply pS (cdr parts))) (q (inj (car parts) rest (car parts) rest e)))
					(cons (fst q) (op-eqs (snd q) (cdr parts))))))
		(define (args-eq d l1 l2 parts) (op-eqs `(mEqTrd (opsSym ,(fst l1)) ,(fst l2)) parts))
		# the values at 2 names that are equal
		(define (map-eq d aq at1 at2 vs us)
			(mp `(Lsyl (abpD_mapAt ,V ,vs ,us) ,(fst (snd (up d)))) at1 `(sylc xElL (Lsyl xEq1 (opsSym ,aq)) ,at2)))
		(define (same a b) `(mEqTrd ,a (opsSym ,b)))
		(define (via a q b) `(mEqTrd ,a (mEqTrd ,q (opsSym ,b))))
		(define (pure-fin vq e1 e2) `(iand (iand ,vq ,(same (fst e1) (fst e2))) ,(same (snd e1) (snd e2))))
		(define BV (pS (pS Z V) V))
		(define (rem-eq bits1 bits2 pm rem1 rem2) (mp '(La1i word_remUnique) pm (fst (snd bits1)) (fst (snd bits2)) rem1 rem2))
		(define (int-fin d p1 p2 nq zq)
			(pure-fin (via (fst (at d (list-ref p1 1))) (cong2 `(Lsyl xEq2 ,nq) zq) (fst (at d (list-ref p2 1))))
				(at d (car p1)) (at d (car p2))))
		# int ops of 2 operands: K gets the depth, the 2 rests and the equal x, y and w; OPERANDS makes the operands from the conjunct
		(define (int2-fun-at operands sub k)
			(op-fun (list 1 sub (pS V V))
				(λ (d p1 p2 e1 e2)
					(let ((part (λ (d) (lets
								((at1 (operands (at d (list-ref p1 2)))) (at2 (operands (at d (list-ref p2 2))))
									(l1 (at d (list-ref p1 3))) (l2 (at d (list-ref p2 3)))
									(eqs (args-eq d l1 l2 (list (n 1) (n sub) V V)))
									(i1 (inj (pS Z V) V (pS Z V) V (map-eq d (list-ref eqs 2) (fst at1) (fst at2) BV BV)))
									(i2 (inj (pS Z V) V (pS Z V) V (map-eq d (list-ref eqs 3) (snd at1) (snd at2) BV BV))))
								(list (snd l1) (snd l2) (snd i1) (snd i2) `(Lsyl abpD_inj2 ,(fst i1)))))))
						(k d p1 p2 part)))))
		(define (int2-fun sub k) (int2-fun-at self sub k))
		(define (int1-fun-at operands sub k)
			(op-fun (list 1 sub (pS V V))
				(λ (d p1 p2 e1 e2)
					(let ((part (λ (d) (lets
								((l1 (at d (list-ref p1 3))) (l2 (at d (list-ref p2 3)))
									(eqs (args-eq d l1 l2 (list (n 1) (n sub) V V)))
									(i (inj (pS Z V) V (pS Z V) V
										(map-eq d (list-ref eqs 3) (operands (at d (list-ref p1 2))) (operands (at d (list-ref p2 2))) BV BV))))
								(list (snd l1) (snd l2) (snd i) `(Lsyl abpD_inj2 ,(fst i)) (list-ref eqs 2))))))
						(k d p1 p2 part)))))
		(define (int1-fun sub k) (int1-fun-at self sub k))
		(define (bits d p) (snd (at d (list-ref p 1))))
		(theorem F abpD_constFun ((P L G M class) (n1 x1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_const n1 x1) G M"
			(op-fun (list 0 0 (pS V V))
				(λ (d p1 p2 e1 e2)
					(lets ((l1 (at d (cadr p1))) (l2 (at d (cadr p2))) (eqs (args-eq d l1 l2 (list Z Z V V))))
						(pure-fin (via (snd (snd l1)) (cong2 `(Lsyl xEq2 ,(list-ref eqs 2)) (list-ref eqs 3)) (snd (snd l2)))
							(at d (car p1)) (at d (car p2)))))))
		(theorem F abpD_addrFun ((P L G M class) (b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_addr b1) G M"
			(op-fun (list 0 1 V)
				(λ (d p1 p2 e1 e2)
					(lets
						((l1 (at d (cadr p1))) (l2 (at d (cadr p2))) (lay (fst (up d)))
							(bq (list-ref (args-eq d l1 l2 (list Z (n 1) V)) 2))
							(pa (fst (fst (snd l1)))) (la (snd (fst (snd l1)))) (pb (fst (fst (snd l2)))) (lb (snd (fst (snd l2))))
							(wq (mp `(Lsyl (!! abpD_layoutL ,(nm e1 'b) ,(nm e1 'w) ,(nm e2 'w)) ,lay) la
								`(sylc xElL (Lsyl xEq1 (opsSym ,bq)) ,lb)))
							(ba `(Lsyl (!! iex ,(nm e1 'b)) (iand ,la ,pa)))
							(bb `(Lsyl (!! iex ,(nm e2 'b)) (iand (sylc xElL (Lsyl xEq2 (opsSym ,wq)) ,lb) ,pb)))
							(sq (fst (mp `(Lsyl yb_blockAtOne ,lay) ba bb))))
						(pure-fin (via (snd (snd l1)) (cong2 `(Lsyl xEq2 ,sq) wq) (snd (snd l2))) (at d (car p1)) (at d (car p2)))))))
		(theorem F abpD_wordFun ((P L G M class) (a1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (code_ptr_word a1) G M"
			(op-fun (list 3 0 V)
				(λ (d p1 p2 e1 e2)
					(lets
						((l1 (at d (cadr p1))) (l2 (at d (cadr p2))) (cs (pS (pS (n 1) V) V))
							(aq (list-ref (args-eq d l1 l2 (list (n 3) Z V)) 2))
							(wq (snd (inj (pS (n 1) V) V (pS (n 1) V) V (map-eq d aq (fst (snd l1)) (fst (snd l2)) cs cs)))))
						(pure-fin (via (snd (snd l1)) `(Lsyl xEq2 ,wq) (snd (snd l2))) (at d (car p1)) (at d (car p2)))))))
		(theorem F abpD_codeFun ((P L G M class) (s1 a1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (code_ptr_code s1 a1) G M"
			(op-fun (list 3 1 (pS V V))
				(λ (d p1 p2 e1 e2)
					(lets
						((l1 (at d (cadr p1))) (l2 (at d (cadr p2))) (ws (pS (pS Z (n 64)) V))
							(eqs (args-eq d l1 l2 (list (n 3) (n 1) V V)))
							(wq `(Lsyl abpD_inj2 ,(map-eq d (list-ref eqs 3) (fst (snd l1)) (fst (snd l2)) ws ws))))
						(pure-fin (via (snd (snd (snd l1))) (cong2 `(Lsyl xEq2 ,(list-ref eqs 2)) wq) (snd (snd (snd l2))))
							(at d (car p1)) (at d (car p2)))))))
		(theorem F abpD_addFun ((P L G M class) (a1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_add a1 b1) G M"
			(int2-fun 0
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (wq (list-ref q 4)))
						(int-fin d p1 p2 (via (fst r1) wq (fst r2))
							(rem-eq (bits d p1) (bits d p2) `(sylc abpD_powNat ,(bits d p1) ,(fst r1)) (snd r1)
								`(mpbird (Lsyl abpD_remAddC (iand (iand ,(list-ref q 2) ,(list-ref q 3)) ,wq)) ,(snd r2))))))))
		# eq and ltu give 1 or 0 by a test R of x and y; the cases of the 2 outcomes that differ have x, y that R tells
		# apart. RQ gives R of the 2nd outcome's x and y from the 1st's and the equalities of x and of y
		(define (test-fun sub rq)
			(int2-fun sub
				(λ (d p1 p2 part)
					(lets
						((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1))
							(c (λ (d) (let ((q (part d))) (list (list-ref q 2) (list-ref q 3)))))
							(c3 (c (+ d 2)))
							(r2d (λ (d) (snd (snd (at d (list-ref p2 3))))))
							(zq (split (snd r1)
								(split (r2d (+ d 1))
									(same (snd (at (+ d 2) (+ d 1))) (snd 'anr))
									`(sylc absurd ,(fst 'anr) ,(rq (fst (at (+ d 2) (+ d 1))) (car c3) (cadr c3) #t)))
								(split (r2d (+ d 1))
									`(sylc absurd ,(fst (at (+ d 2) (+ d 1))) ,(rq (fst 'anr) (car c3) (cadr c3) #f))
									(same (snd (at (+ d 2) (+ d 1))) (snd 'anr))))))
						(int-fin d p1 p2 (same (fst r1) (fst r2)) zq)))))
		(theorem F abpD_eqFun ((P L G M class) (a1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_eq a1 b1) G M"
			(test-fun 2 (λ (h xq yq fwd) (if fwd `(mEqTrd (opsSym ,xq) (mEqTrd ,h ,yq)) (via xq h yq)))))
		(theorem F abpD_ltuFun ((P L G M class) (a1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_ltu a1 b1) G M"
			(test-fun 3 (λ (h xq yq fwd) `(,(if fwd 'mpbid 'mpbird) (Lsyl abpD_ltC (iand ,xq ,yq)) ,h))))
		(theorem F abpD_zextFun ((P L G M class) (k1 a1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_zext k1 a1) G M"
			(int1-fun 4
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)))
						(int-fin d p1 p2 (via (fst (fst r1)) (list-ref q 4) (fst (fst r2))) (via (snd r1) (list-ref q 2) (snd r2)))))))
		(theorem F abpD_truncFun ((P L G M class) (k1 a1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_trunc k1 a1) G M"
			(int1-fun 5
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (kq (list-ref q 4)))
						(int-fin d p1 p2 (via (fst (fst r1)) kq (fst (fst r2)))
							(rem-eq (bits d p1) (bits d p2) `(sylc abpD_powNat ,(bits d p1) ,(fst (fst r1))) (snd r1)
								`(mpbird (Lsyl abpD_remC (iand ,(list-ref q 2) ,kq)) ,(snd r2))))))))
		(theorem F abpD_shlFun ((P L G M class) (k1 a1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_shl k1 a1) G M"
			(int1-fun 6
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (wq (list-ref q 3)))
						(int-fin d p1 p2 (via (fst r1) wq (fst r2))
							(rem-eq (bits d p1) (bits d p2) `(sylc abpD_powNat ,(bits d p1) ,(fst r1)) (snd r1)
								`(mpbird (Lsyl abpD_remMulC (iand (iand ,(list-ref q 2) ,(list-ref q 4)) ,wq)) ,(snd r2))))))))
		(theorem F abpD_subFun ((P L G M class) (a1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_sub a1 b1) G M"
			(int2-fun 1
				(λ (d p1 p2 part)
					(lets
						((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (wq (list-ref q 4))
							(b1 (bits d p1)) (b2 (bits d p2)) (at1 (at d (list-ref p1 2)))
							(nat (λ (h) (mp `(Lsyl (abpD_natAt ,V ,(pS Z V) ,V) ,(snd (snd (up d)))) h))))
						(int-fin d p1 p2 (via (fst r1) wq (fst r2))
							`(word_subUniqueD (sylc abpD_powNat ,b1 ,(fst r1)) ,(nat (fst at1)) ,(fst (snd b1)) ,(fst (snd b2))
								,(nat (snd at1)) (mpbid (Lsyl abpD_ltPowC ,(fst r1)) ,(snd (snd b1)))
								(mpbid (Lsyl abpD_ltPowC (mEqTrd ,(fst r2) (opsSym ,wq))) ,(snd (snd b2))) ,(snd r1)
								(mpbird (Lsyl abpD_remSubC (iand (iand ,(list-ref q 3) ,wq) ,(list-ref q 2))) ,(snd r2))))))))
		(theorem F abpD_lshrFun ((P L G M class) (k1 a1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_lshr k1 a1) G M"
			(int1-fun 7
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)))
						(int-fin d p1 p2 (via (fst r1) (list-ref q 3) (fst r2))
							`(!! word_quoUniqueD rd1 rd2 (Lsyl abpD_divNat ,(snd r1)) ,(fst (snd (bits d p1))) ,(fst (snd (bits d p2))) ,(snd r1)
								(mpbird (Lsyl abpD_divC (iand ,(list-ref q 2) ,(list-ref q 4))) ,(snd r2))))))))
		(theorem F abpD_mulFun ((P L G M class) (a1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_mul a1 b1) G M"
			(int2-fun 8
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (wq (list-ref q 4)))
						(int-fin d p1 p2 (via (fst r1) wq (fst r2))
							(rem-eq (bits d p1) (bits d p2) `(sylc abpD_powNat ,(bits d p1) ,(fst r1)) (snd r1)
								`(mpbird (Lsyl abpD_remProdC (iand (iand ,(list-ref q 2) ,(list-ref q 3)) ,wq)) ,(snd r2))))))))
		(theorem F abpD_divuFun ((P L G M class) (a1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_divu a1 b1) G M"
			(int2-fun 9
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)))
						(int-fin d p1 p2 (via (fst r1) (list-ref q 4) (fst r2))
							`(!! word_quoUniqueD rd1 rd2 (Lsyl abpD_divNat ,(snd r1)) ,(fst (snd (bits d p1))) ,(fst (snd (bits d p2))) ,(snd r1)
								(mpbird (Lsyl abpD_quoC (iand ,(list-ref q 2) ,(list-ref q 3))) ,(snd r2))))))))
		(theorem F abpD_remuFun ((P L G M class) (a1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (yb_remu a1 b1) G M"
			(int2-fun 10
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)))
						(int-fin d p1 p2 (via (fst r1) (list-ref q 4) (fst r2))
							(rem-eq (bits d p1) (bits d p2) `(sylc abpD_ltNat ,(fst (snd (bits d p1))) ,(fst (snd r1))) (snd r1)
								`(mpbird (Lsyl abpD_restC (iand ,(list-ref q 2) ,(list-ref q 3))) ,(snd r2))))))))

		# The ops of 32 and 64 bits: REL is what the op gives, and ONE that it gives 1 word
		(define (nat-operand d h) (mp `(Lsyl (abpD_natAt ,V ,(pS Z V) ,V) ,(snd (snd (up d)))) h))
		(define (cong-rel rel . ps) `(Lsyl ,(congr-name rel) ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f ps)))
		# the bits of both outcomes, for the width of the 1st: N = W, N2 = W2 and W = W2
		(define (both-bits d p1 p2 nw nw2 wq)
			`(iand (mpbid (Lsyl xBits (iand ,nw (La1i mEqId))) ,(bits d p1))
				(mpbid (Lsyl xBits (iand (mEqTrd ,nw2 (opsSym ,wq)) (La1i mEqId))) ,(bits d p2))))
		(define (wide2-fun sub rel one nats?)
			(int2-fun-at snd sub
				(λ (d p1 p2 part)
					(lets
						((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (wq (list-ref q 4))
							(ats (snd (at d (list-ref p1 2)))) (bs (both-bits d p1 p2 (fst r1) (fst r2) wq)))
						(int-fin d p1 p2 (via (fst r1) wq (fst r2))
							(mp `(La1i ,one)
								(case nats?
									((x) `(iand ,(nat-operand d (fst ats)) ,bs))
									((xy) `(iand (iand ,(nat-operand d (fst ats)) ,(nat-operand d (snd ats))) ,bs))
									(else bs))
								(snd r1)
								`(mpbird ,(cong-rel rel wq (list-ref q 2) (list-ref q 3) '(La1i mEqId)) ,(snd r2))))))))
		(define (fun-of-op form) (string-append #"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (" form ") G M"))
		(theorem F abpD_andFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_and a1 b1") (wide2-fun 11 'abp_isAnd 'abp_andOne #f))
		(theorem F abpD_orFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_or a1 b1") (wide2-fun 12 'abp_isOr 'abp_orOne #f))
		(theorem F abpD_xorFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_xor a1 b1") (wide2-fun 13 'abp_isXor 'abp_xorOne #f))
		(theorem F abpD_shlByFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_shlBy a1 b1") (wide2-fun 14 'abp_isShl 'abp_shlOne #f))
		(theorem F abpD_lshrByFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_lshrBy a1 b1") (wide2-fun 15 'abp_isLshr 'abp_lshrOne #f))
		(theorem F abpD_ashrByFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_ashrBy a1 b1") (wide2-fun 16 'abp_isAshr 'abp_ashrOne 'x))
		(theorem F abpD_divsFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_divs a1 b1") (wide2-fun 18 'abp_isDivs 'abp_divsOne 'xy))
		(theorem F abpD_remsFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_rems a1 b1") (wide2-fun 19 'abp_isRems 'abp_remsOne 'xy))
		(theorem F abpD_ltsFun ((P L G M class) (a1 b1 set)) (fun-of-op "yb_lts a1 b1")
			(int2-fun-at snd 17
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)))
						(int-fin d p1 p2 (same (fst r1) (fst r2))
							(mp '(La1i abp_ltsOne) (snd r1)
								`(mpbird ,(cong-rel 'abp_isLts (list-ref q 4) (list-ref q 2) (list-ref q 3) '(La1i mEqId)) ,(snd r2))))))))
		(theorem F abpD_ashrFun ((P L G M class) (k1 a1 set)) (fun-of-op "yb_ashr k1 a1")
			(int1-fun-at snd 20
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (wq (list-ref q 3)))
						(int-fin d p1 p2 (via (fst r1) wq (fst r2))
							(mp '(La1i abp_sarOne)
								`(iand ,(nat-operand d (snd (at d (list-ref p1 2)))) ,(both-bits d p1 p2 (fst r1) (fst r2) wq))
								(snd r1)
								`(mpbird ,(cong-rel 'yb_sar wq (list-ref q 4) (list-ref q 2) '(La1i mEqId)) ,(snd r2))))))))
		(theorem F abpD_sextFun ((P L G M class) (k1 a1 set)) (fun-of-op "yb_sext k1 a1")
			(int1-fun-at snd 21
				(λ (d p1 p2 part)
					(lets ((q (part d)) (r1 (list-ref q 0)) (r2 (list-ref q 1)) (kq (list-ref q 4)))
						(int-fin d p1 p2 (via (fst r1) kq (fst r2))
							(mp '(La1i abp_sextOne) (both-bits d p1 p2 (fst r1) (fst r2) kq) (snd r1)
								`(mpbird ,(cong-rel 'abp_isSext (list-ref q 3) kq (list-ref q 2) '(La1i mEqId)) ,(snd r2))))))))
		(theorem F abpD_storeFun ((P L G M class) (a1 k1 b1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (mem_raw_store a1 k1 b1) G M"
			(op-fun (list 2 1 (pS V V V))
				(λ (d p1 p2 e1 e2)
					(lets
						((at1 (at d (list-ref p1 1))) (at2 (at d (list-ref p2 1))) (l1 (at d (list-ref p1 2))) (l2 (at d (list-ref p2 2)))
							(eqs (args-eq d l1 l2 (list (n 2) (n 1) V V V))) (kq (list-ref eqs 3))
							(ps (pS (pS Z (n 64)) V)) (cs '(ax_mp xSetS abpD_prSet))
							(pq `(Lsyl abpD_inj2 ,(map-eq d (list-ref eqs 2) at1 at2 ps ps)))
							(xq `(Lsyl abpD_inj2
								,(map-eq d (list-ref eqs 4) (fst (snd l1)) `(mpbird (Lsyl abpD_atTC ,kq) ,(fst (snd l2))) cs cs)))
							(sw (λ (l) (snd (snd (fst (snd (snd l))))))))
						`(iand
							(iand ,(same (snd (snd (snd l1))) (snd (snd (snd l2))))
								,(via (sw l1) `(Lsyl abpD_swC (iand (iand ,pq ,kq) ,xq)) (sw l2)))
							,(same (at d (car p1)) (at d (car p2))))))))

		# A load reads 1 number: the octets below `K` of a number below `pow2 (8 K)` tell it
		(theorem F abpD_pow2W ((N class)) #"pow2 N = word_pow u2 N" 'mEqId)
		(define (pow2-num n)
			(if (= n 0) `(Teqtr (ax_mp tu2 word_powZero) ,(bkM-suc 0))
				`(Teqtr
					(Teqtr
						(Teqtr (ax_mp (Teqcom ,(bkM-suc (- n 1))) word_powIdx) (ax_mp ,(bkM-nat (- n 1)) (ax_mp tu2 word_powSucc)))
						(Tmuleq1 ,(pow2-num (- n 1))))
					,(bkM-mul (expt 2 (- n 1)) 2))))
		(theorem F abpD_pow8 () #"word_pow u2 u8 = word_mod8" (pow2-num 8))
		(theorem F abpD_powK ((K class)) #"pNat K -> pow2 (pMul u8 K) = word_pow word_mod8 K"
			'(mEqTrd (La1i abpD_pow2W) @ mEqTrd (ax_mp tu8 (ax_mp tu2 word_powMul))
				(ax_mp abpD_pow8 (ax_mp word_powNat word_powBase))))
		(define (sel p . ss) (fold (λ (acc s) (list 'Lsyl s acc)) p ss))
		(theorem F abpD_div1 ((x set) (bound e set)) #"finiteNat x -> word_div x (ms mz) x"
			(let ((nx '(Lsyl indNatCv anl)))
				`(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ iand
					(iand (Lsyl finiteZero anr)
						(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i (ax_mp pZeroNat ordLtSuccSelf))))
					(mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anr)) @ mEqTrd
						(Dadd02 (sylc pMulNat ,nx (La1i (ax_mp pZeroNat pSuccNat)))) (Dmul12 ,nx)))))
		(theorem F abpD_octQC ((X K M B Q R class))
			#"Q = R -> (word_div X K Q /\ paRem Q M B <-> word_div X K R /\ paRem R M B)" (proof (by congr)))
		# The quotient of `x` by the power at the octet `i` has that octet as its remainder
		(theorem F abpD_octDiv ((x b set) (bound i w set))
			#"word_octet x i b -> E. w (finiteNat w /\ (word_div x (word_pow word_mod8 i) w /\ paRem w word_mod8 b))"
			(lets
				((put-w '(!! put w @ bi2d @ aneqd bFin (Lsyl abpD_octQC (bi2i mSetEq))))
					(fx (sel 'anl 'anl 'anl 'anl))
					(c1 `(Lsyl ,put-w @ iand ,fx @ iand
						(mpbird
							(Lsyl xDivK @ mEqTrd (Lsyl word_powIdx (Lsyl mZeroBridge (Lsyl anl anr)))
								(La1i (ax_mp word_mod8Nat word_powZero)))
							(Lsyl abpD_div1 ,fx))
						(Lsyl anr anr)))
					(fi (sel (up 2) 'anl 'anl 'anr))
					(kq `(!! opsUseNat m1 (Lsyl indNatCv ,fi) @ opsSym @ Lmpd
						(mpbid (Lsyl word_powerIndex (Lsyl (bi1i mSetEq) (opsSym (Lsyl anr anr)))) (anwl ,(sel 'anr 'anl 'anl 'anr))) @
						Lmpd (Lsyl anr anr) @ Lmpd (anwl (Lsyl indNatCv ,fi)) (La1i (ax_mp word_mod8Nat word_powAt))))
					(c2 `(Lsyl ,put-w @ iand ,(sel 'anr 'anl 'anl 'anl 'anr) @ iand
						(mpbid (Lsyl xDivK ,kq) ,(sel 'anr 'anl 'anr)) (Lsyl anr anr))))
				(with-dummies (k1 q1 e1 k2 q2 k3 q3 k4 q4) (el 'anr (el-or (leaf c1) (el-and (el-ex '(k q) (leaf c2))))))))
		(theorem F abpD_modC ((M N A B class)) #"M = N -> (word_modEq M A B <-> word_modEq N A B)" (proof (by congr)))
		# With the quotients of `X` and `Y` by `K` of the same remainder `B` by 256, equal mod `K` gives equal mod `256 K`
		(theorem F abpD_octMod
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
					(split (λ (e q na nr)
						`(mEqTrd (opsSym ,e) @ mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym ,q))) @ mEqTrd
							(word_mulSum ,nK ,nr (sylc pMulNat ,na ,n8) ,nB)
							(Lsyl Taddeq1 @ mEqTrd (Dmulass ,na ,n8 ,nK) (Tmuleq2d (Dmulcom ,n8 ,nK))))))
					(ex (split (snd (p 1)) (snd (p 3)) na1 nr1))
					(ey `(mEqTrd ,(split (snd (p 2)) (snd (p 4)) nc1 ns1) (Lsyl Taddeq2 @ Lsyl Taddeq2 @ opsSym ,rs))))
				`(!! opsUse r1 dx @ !! opsUse s1 (anwl dy) @ !! opsUse a1 (Lsyl anr (anwll rx)) @
					!! opsUse c1 (Lsyl anr (Lsyl ry ,(up 3))) @ word_modI ,nc1 ,na1 @ mEqTrd (Lsyl Taddeq2 ,ex) @ mEqTrd
					(Daddlass (sylc pMulNat ,nc1 ,nM) (sylc pMulNat ,na1 ,nM) (sylc pAddNat (sylc pMulNat ,nB ,nK) ,nr1))
					(Lsyl Taddeq2 (opsSym ,ey)))))
		(theorem F abpD_leModC ((A B K X Y class))
			#"A = B -> ((paLT A (ms K) -> word_modEq (word_pow word_mod8 A) X Y) <-> (paLT B (ms K) -> word_modEq (word_pow word_mod8 B) X Y))"
			(proof (by congr)))
		# Numbers whose octets below `K` are the same are equal below the power at `K`
		(theorem F abpD_leMod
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
					(mod-i `(mpbird (Lsyl abpD_modC (Lsyl word_powIdx (Lsyl anr ,(at 7 4)))) ,mod-v))
					(nat (λ (p) `(Lsyl indNatCv ,p)))
					(om `(abpD_octMod ,(nat (lift 7 'fx)) ,(nat (lift 7 'fy)) (La1i word_powNat) ,(nat (fst (at 7 6)))
						,(nat (fst (at 7 7))) ,(nat (sel (at 7 5) 'anl 'anr)) ,(sel (at 7 6) 'anr 'anl) ,(sel (at 7 7) 'anr 'anl)
						,(sel (at 7 6) 'anr 'anr) ,(sel (at 7 7) 'anr 'anr) ,mod-i))
					(step `(exp @ exp @ !! opsUseNat i ,(at 3 1) @ !! opsUse b (Lsyl xOctet (iand ,(lift 4 'fx) (Lsyl anl anr))) @
						!! opsUse t1 (Lsyl abpD_octDiv anr) @ !! opsUse t2 (Lsyl abpD_octDiv ,(octy 6)) @ mpbird
						(Lsyl abpD_modC @ mEqTrd (sylc word_powSucc (La1i word_mod8Nat) ,(at 7 1))
							(Lsyl Tmuleq1 @ Lsyl word_powIdx @ opsSym @ Lsyl anr ,(at 7 4)))
						,om)))
				(with-dummies (k1 q1)
					`(Lmpd (Lsyl ordLtSuccSelf nk) @ Lmpd nk @ !! interpIndD z v abpD_leModC abpD_leModC abpD_leModC abpD_leModC
						(exp @ word_modI ,ny0 ,nx0 @ mEqTrd (Lsyl Taddeq1 ,(one ny0)) @ mEqTrd (Daddcom ,ny0 ,nx0) @ opsSym
							(Lsyl Taddeq1 ,(one nx0)))
						,step))))
		(theorem F abpD_leInj ((K X Y class))
			#"pNat K -> yb_bits (pMul u8 K) X -> yb_bits (pMul u8 K) Y -> mem_raw_le K X = mem_raw_le K Y -> X = Y"
			(lets
				((ho `(exp @ exp @ Lsyl anr @ mpbid (Lsyl xLeAt (Lsyl anr ,(at 7 5))) @ mpbid (Lsyl xEdgeC ,(at 7 3)) @ mpbird
						(Lsyl xLeAt (Lsyl anr ,(at 7 4))) (iand anlr anr)))
					(lt (λ (i j) `(mpbid (Lsyl ordLtCongR (Lsyl abpD_powK ,(up 5)))
						(mpbird (Lsyl word_ltCongL (Lsyl anr ,(at 5 i))) ,(sel (at 5 j) 'anr 'anr)))))
					(nat (λ (i) `(Lsyl indNatCv (Lsyl anl ,(at 5 i))))))
				`(exp @ exp @ exp @ !! opsUseNat x ,(sel (at 3 1) 'anr 'anl) @ !! opsUseNat y ,(sel (at 4 2) 'anr 'anl) @ mEqTrd
					(opsSym (Lsyl anr ,(at 5 4))) @ mEqTrd
					(word_canon (La1i word_powNat) ,(nat 4) ,(nat 5) ,(lt 4 1) ,(lt 5 2)
						(!! abpD_leMod i b z v ,(up 5) (Lsyl anl ,(at 5 4)) (Lsyl anl ,(at 5 5)) ,ho))
					(Lsyl anr anr))))
		(theorem F abpD_sizeNat ((K class)) #"mem_raw_size K -> pNat K"
			'(eori (mpbird (Lsyl bNatCong Lid) (La1i tu1)) (mpbird (Lsyl bNatCong Lid) (La1i tu8))))
		(theorem F abpD_sliceC ((M P K P2 K2 class)) #"P = P2 /\ K = K2 -> bytes_slice M P K = bytes_slice M P2 K2"
			(proof (by congr)))
		(theorem F abpD_leKC ((K K2 X class)) #"K = K2 -> mem_raw_le K X = mem_raw_le K2 X" (proof (by congr)))
		(theorem F abpD_bvC ((A B class)) #"A = B -> yb_bv (pMul u8 A) = yb_bv (pMul u8 B)" (proof (by congr)))
		(theorem F abpD_loadFun ((P L G M class) (a1 k1 set))
			#"yb_layout P L /\ abp_ybEnv G -> abp_ybOpFun P L (mem_raw_load a1 k1) G M"
			(op-fun (list 2 0 (pS V V))
				(λ (d p1 p2 e1 e2)
					(lets
						((at1 (at d (list-ref p1 1))) (at2 (at d (list-ref p2 1))) (l1 (at d (list-ref p1 2))) (l2 (at d (list-ref p2 2)))
							(eqs (args-eq d l1 l2 (list (n 2) Z V V))) (kq (list-ref eqs 3)) (ps (pS (pS Z (n 64)) V))
							(pq `(Lsyl abpD_inj2 ,(map-eq d (list-ref eqs 2) at1 at2 ps ps)))
							(rel (λ (l) (fst (snd l))))
							(lq `(mEqTrd (opsSym ,(snd (snd (rel l1)))) @ mEqTrd (Lsyl abpD_sliceC (iand ,pq ,kq)) @ mEqTrd
								,(snd (snd (rel l2))) (Lsyl abpD_leKC (opsSym ,kq))))
							(b2 `(mpbird (Lsyl xBits (iand (Lsyl Tmuleq2 ,kq) (La1i mEqId))) ,(fst (snd (rel l2)))))
							(xq (mp '(La1i abpD_leInj) `(Lsyl abpD_sizeNat ,(fst (fst (rel l1)))) (fst (snd (rel l1))) b2 lq))
							(vv (λ (l) (fst (snd (snd l))))) (mm (λ (l) (snd (snd (snd l))))))
						`(iand (iand ,(via (vv l1) (cong2 `(Lsyl abpD_bvC ,kq) xq) (vv l2)) ,(same (mm l1) (mm l2)))
							,(same (at d (car p1)) (at d (car p2))))))))
		(def F abp_ybFunOp ((F class) (dummy a b k s set)) wff
			#"E. a E. b F = yb_const a b \/ E. b F = yb_addr b \/ E. a F = code_ptr_word a \/ E. s E. a F = code_ptr_code s a \/ E. a E. b F = yb_add a b \/ E. a E. b F = yb_sub a b \/ E. a E. b F = yb_eq a b \/ E. a E. b F = yb_ltu a b \/ E. k E. a F = yb_zext k a \/ E. k E. a F = yb_trunc k a \/ E. k E. a F = yb_shl k a \/ E. k E. a F = yb_lshr k a \/ E. a E. k E. b F = mem_raw_store a k b \/ E. a E. k F = mem_raw_load a k \/ E. a E. b F = yb_mul a b \/ E. a E. b F = yb_divu a b \/ E. a E. b F = yb_remu a b \/ E. a E. b F = yb_and a b \/ E. a E. b F = yb_or a b \/ E. a E. b F = yb_xor a b \/ E. a E. b F = yb_shlBy a b \/ E. a E. b F = yb_lshrBy a b \/ E. a E. b F = yb_ashrBy a b \/ E. a E. b F = yb_lts a b \/ E. a E. b F = yb_divs a b \/ E. a E. b F = yb_rems a b \/ E. k E. a F = yb_ashr k a \/ E. k E. a F = yb_sext k a")
		(theorem F pub abp_ybOpFunI ((P L F G M class))
			#"yb_layout P L -> abp_ybEnv G -> abp_ybFunOp F -> abp_ybOpFun P L F G M"
			(let ((case (λ (names lem) (el-ex names (leaf `(mpbird (Lsyl abp_ybOpFunC anr) (Lsyl ,lem ,(fst (up 1)))))))))
				`(exp @ exp
					,(el 'anr
						(el-or (case '(a b) 'abpD_constFun) (case '(b) 'abpD_addrFun) (case '(a) 'abpD_wordFun)
							(case '(s a) 'abpD_codeFun) (case '(a b) 'abpD_addFun) (case '(a b) 'abpD_subFun) (case '(a b) 'abpD_eqFun)
							(case '(a b) 'abpD_ltuFun) (case '(k a) 'abpD_zextFun) (case '(k a) 'abpD_truncFun) (case '(k a) 'abpD_shlFun)
							(case '(k a) 'abpD_lshrFun)
							(case '(a k b) 'abpD_storeFun) (case '(a k) 'abpD_loadFun)
							(case '(a b) 'abpD_mulFun) (case '(a b) 'abpD_divuFun) (case '(a b) 'abpD_remuFun)
							(case '(a b) 'abpD_andFun) (case '(a b) 'abpD_orFun) (case '(a b) 'abpD_xorFun) (case '(a b) 'abpD_shlByFun)
							(case '(a b) 'abpD_lshrByFun) (case '(a b) 'abpD_ashrByFun) (case '(a b) 'abpD_ltsFun) (case '(a b) 'abpD_divsFun)
							(case '(a b) 'abpD_remsFun) (case '(k a) 'abpD_ashrFun) (case '(k a) 'abpD_sextFun))))))

		# Runs keep `abp_ybEnv`. Values from ops have numbers as contents
		(theorem F abpD_natSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		(theorem F abpD_putD ((G wff) (bound x set) (A class) (P (wff x)) (ha #"G -> xSet A") (h #"G /\ x = A -> P"))
			#"G -> E. x P"
			'(Lmpd ha @ !! eximd x @ exp h))
		(theorem F abpD_layoutB ((P L class) (bound b d w set))
			#"yb_layout P L -> pr b d e. P -> E. w (pr b w e. L /\ word_below word_mod64 w)"
			(with-dummies (c1 e1) '(Lsyl (!! eal d) (Lsyl (!! eal b) (Lsyl anl anl)))))
		(define (g0 d) (if (= d 0) 'Lid (up d)))
		(define (lay d) (fst (fst (fst (g0 d)))))
		(define (nv d) (snd (fst (g0 d))))
		(define (nat-at d T at) (mp `(Lsyl (abpD_natAt ,V ,T ,V) ,(snd (fst (fst (g0 d))))) at))
		# E. t E. z (v = pr t z /\ pNat z) from v = pr T X, pNat X and the set T
		(define (val hT veq nat)
			`(!! abpD_putD t ,hT @ !! abpD_putD z (La1i xSetS) @
				iand (mEqTrd (anwl (anwl ,veq)) ,(cong2 '(opsSym (Lsyl anr anl)) '(opsSym anr)))
					(mpbird (Lsyl abpD_natC anr) (anwl (anwl ,nat)))))
		(define val-tree
			(lets
				((bv (λ (w) `(La1i ,(pS Z w)))) (w64 (bv (n 64))) (code `(La1i ,(pS (n 1) V)))
					(no (λ (d) (leaf `(sylc absurd ,(nv d) ,(snd (snd (at d d)))))))
					(const (el-ex '(n1 x1) (el-and (leaf (val (bv V) (snd (at 3 3)) (fst (snd (fst (at 3 3)))))))))
					(addr
						(el-ex '(b1 s1 k1 w1)
							(el-and
								(leaf
									(wits '((d1 (ax_mp xSetS abpD_prSet)))
										(el `(sylc (!! abpD_layoutB b1 d1 w2) ,(lay 4) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(fst (fst (at 4 3)))))
											(el-ex '(w2)
												(leaf
													(let ((wq (mp `(Lsyl (!! abpD_layoutL b1 w1 w2) ,(lay 5)) (snd (fst (at 5 3))) (fst (at 5 5)))))
														(val code (snd (at 5 3))
															`(mpbird (Lsyl abpD_natC ,wq) (Lsyl indNatCv ,(fst (snd (at 5 5)))))))))))))))
					(int (el-ex '(n1 z1) (el-and (leaf (val (bv V) (fst (at 3 2)) (fst (snd (snd (at 3 2)))))))))
					(cptr
						(el-ex '(a1 s1 w1)
							(el-or
								(el-and (leaf (val w64 (snd (at 3 3)) (nat-at 3 (pS (n 1) V) (fst (at 3 3))))))
								(el-and (leaf (val code (snd (snd (at 3 3))) (nat-at 3 (pS Z (n 64)) (fst (at 3 3)))))))))
					(load
						(el-and
							(leaf
								(let ((bits (fst (snd (fst (at 4 4))))))
									(val `(Lsyl abpD_prSet (Lsyl abpD_natSet ,(fst (fst (fst bits))))) (fst (snd (at 4 4))) (fst (snd bits)))))))
					(mem (list 'abpD_andL (el-ex '(a1 p1 k1 b1 x1) (el-and (el-or load (el-and (no 4)) (el-and (no 4)))))))
					(lx (λ (d i) (leaf (val w64 (snd (at d 1)) (fst (at d i))))))
					(reads (λ (d) (el-and (el-ex '(w1 d1) (el-and (el-and (el-or (el-and (lx d (- d 1))) (el-and (lx d (- d 1))))))))))
					(read (el-and (reads 8))) (list-dir (el-and (el-ex '(d2) (list 'abpD_andL (reads 9)))))
					(write (el-and (list 'abpD_andL (el-and (el-and (el-or (lx 7 7) (lx 7 7)))))))
					(ask (el-ex '(k1 j1 y1) (el-and (el-and (list 'abpD_andL (list 'abpD_andL (el-or (el-or (lx 7 7) (lx 7 7)) (el-and (lx 8 8)))))))))
					(mmap (el-and (list 'abpD_andL (el-or (el-and (lx 5 4)) (el-and (leaf (val w64 (snd (at 5 1)) (fst (fst (at 5 4))))))))))
					(linux (el-ex '(n1 c1 r1) (el-and (el-or (el-ex '(f1 a1 x1 p1) (el-and (el-or (el-or read write) (el-or list-dir ask)))) mmap))))
					# a call of WASIp1: its value is an error, or the count of a reply
					(fx (λ (d nat) (leaf (val w64 (snd (snd (at d 1))) nat))))
					(error (λ (d) (el-ex '(e1) (el-and (fx d (fst (at d (- d 1))))))))
					(reply (el-or (el-and (fx 7 `(mpbird (Lsyl abpD_natC ,(at 7 6)) ,(fst (snd (fst (at 7 5))))))) (error 7)))
					(fd-read (el-and (el-and (el-or (error 5) (el-ex '(w1 s1 l1) (el-and (el-and reply)))))))
					(fd-write (el-and (list 'abpD_andL (el-and (el-or (error 6) (el-ex '(s1 l1) (el-and reply)))))))
					(fd (el-ex '(f1 a1 n1 x1 p1 c1 r1) (el-and (el-or fd-read fd-write)))))
				(el 'anr (el-or (list 'abpD_andL (el-or (el-or const addr) int cptr)) mem (el-or linux fd)))))
		(theorem F abpD_opVal ((P L class) (f g m v n e set) (bound t z set))
			#"yb_layout P L /\ abp_ybNat g -> ~ v = mz -> yb_op P L f g m v n e -> E. t E. z (v = pr t z /\ pNat z)"
			(with-dummies (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11) `(exp @ exp ,val-tree)))
		(theorem F abpD_envC ((A B class)) #"A = B -> (abp_ybEnv A <-> abp_ybEnv B)" (proof (by congr)))
		(def F abp_ybStateEnv ((S class) (dummy m g k set)) wff #"A. m A. g A. k (S = yb_state m g k -> abp_ybEnv g)")
		(theorem F abpD_stEnvC ((A B class)) #"A = B -> (abp_ybStateEnv A <-> abp_ybStateEnv B)" (proof (by congr)))
		# The 1st part of a pair of sets, also where it is a class not known to be a set
		(theorem F abpD_prFstS ((A class) (b c d set)) #"xSet A /\ pr A b = pr c d -> A = c"
			`(!! opsUse a anl @ mEqTrd (opsSym anr) @ Lsyl (bi2i mSetEq) @ Lsyl anl @ Lsyl xInj @ mEqTrd (Lsyl xEq1 anr) ,(snd 'anl)))
		(theorem F abpD_prFst ((A class) (b c d set)) #"pr A b = pr c d -> A = c"
			# else 0 is in pr A b, so in pr c d, whose sets have c in them
			`(casesd (exp (Lsyl abpD_prFstS (iand anr anl)))
				(exp @ !! opsUse e (La1i emptySet) @
					sylc absurd (Lsyl (! get y c _ _ (bi1d (noteqd elemEq))) anr) @
					Lmpd
						(Lsyl (bi1i xMem) @ mpbid (Lsyl bCEval (Lsyl anl anl)) @
							mpbird (Lsyl (!! abpD_prNo y) (Lsyl anr anl)) (orld anr))
						(eord (exp (Lsyl upLeft anr)) (exp (Lsyl upLeft anr))))))
		(theorem F abpD_stEq ((G N class) (j m g k set) (hn #"xSet N")) #"yb_state N G j = yb_state m g k -> G = g"
			`(Lsyl abpD_prFst ,(snd (inj 'hn '(ax_mp xSetS abpD_prSet) V (pS V V) 'Lid))))
		(theorem F abpD_stEnvI ((G N class) (j set) (hn #"xSet N")) #"abp_ybEnv G -> abp_ybStateEnv (yb_state N G j)"
			'(!! iald m @ !! iald g @ !! iald k @ exp @ mpbid (Lsyl abpD_envC (Lsyl (abpD_stEq hn) anr)) anl))
		(theorem F abpD_envMz () #"abp_ybEnv mz"
			(with-dummies (t1 x1) '(ax_mp tru @ iand
				(!! iald x @ !! iald v @ !! iald u @ exp @ Lsyl xNone (iand (La1i mEqId) anr))
				(!! iald a @ !! iald v @ exp @ Lsyl xNone (iand (La1i mEqId) anr)))))
		(theorem F abpD_stEnvMz () #"abp_ybStateEnv mz"
			'(ax_mp tru @ !! iald m @ !! iald g @ !! iald k @ exp @ sylc absurd (La1i (xPairNe xSetS)) (opsSym anr)))
		(theorem F abpD_setBC ((A W A2 W2 X U G class))
			#"A = A2 /\ W = W2 -> ((A = X /\ W = U \/ ~ A = X /\ pr A W e. G) <-> (A2 = X /\ W2 = U \/ ~ A2 = X /\ pr A2 W2 e. G))"
			(proof (by congr)))
		(theorem F abpD_setAt ((W class) (g x u a set) (hw #"xSet W"))
			#"pr a W e. yb_set g x u <-> (a = x /\ W = u \/ ~ a = x /\ pr a W e. g)"
			'(ibii
				(Lsyl (!! eex a1 @ !! eex w1 @ mpbid (Lsyl abpD_setBC anl) anr) (!! xRelE a1 w1 xSetS hw))
				(Lsyl (!! xRelI a1 w1 xSetS hw) @ !! xPut a1 xSetS @ !! xPut w1 hw @
					iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl abpD_setBC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))
		(theorem F abpD_argsBC ((I W I2 W2 A G class) (bound x set))
			#"I = I2 /\ W = W2 -> (E. x (pr I x e. A /\ pr x W e. G) <-> E. x (pr I2 x e. A /\ pr x W2 e. G))"
			(proof (by congr)))
		(theorem F abpD_argsAt ((W class) (g a i set) (bound x set) (hw #"xSet W"))
			#"pr i W e. yb_args g a <-> E. x (pr i x e. a /\ pr x W e. g)"
			'(ibii
				(Lsyl (!! eex i1 @ !! eex w1 @ mpbid (Lsyl abpD_argsBC anl) anr) (!! xRelE i1 w1 xSetS hw))
				(Lsyl (!! xRelI i1 w1 xSetS hw) @ !! xPut i1 xSetS @ !! xPut w1 hw @
					iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl abpD_argsBC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))
		(define (map-g p) `(Lsyl (abpD_mapAt ,V ,V ,V) ,p))
		(define (nat-g p) `(Lsyl (abpD_natV ,V ,V) ,p))
		(theorem F abpD_envSet ((g x u set) (bound t z set))
			#"E. t E. z (u = pr t z /\ pNat z) -> abp_ybEnv g -> abp_ybEnv (yb_set g x u)"
			(lets
				((m (λ (p) `(Lsyl (bi1i (abpD_setAt xSetS)) ,p)))
					(c1 '(Lsyl anr anl)) (c2 'anr)
					(map
						`(!! iald a1 @ !! iald v1 @ !! iald u1 @ exp @ exp
							,(split (m (snd (up 1)))
								(split (m (snd (up 1)))
									`(mEqTrd ,(snd c1) (opsSym ,(snd c2)))
									`(sylc absurd ,(fst c2) ,(fst c1)))
								(split (m (snd (up 1)))
									`(sylc absurd ,(fst c1) ,(fst c2))
									(mp (map-g (fst (snd (up 4)))) (snd c1) (snd c2))))))
					(nat
						`(!! iald a1 @ !! iald v1 @ exp
							,(split (m 'anr)
								`(mpbid (Lsyl abpD_natExC (opsSym ,(snd 'anr))) ,(fst (up 2)))
								(mp (nat-g (snd (snd (up 2)))) (snd 'anr))))))
				`(exp @ iand ,map ,nat)))
		(theorem F abpD_envArgs ((g a set))
			#"abp_ybEnv g /\ yb_argsOk g a -> abp_ybEnv (yb_args g a)"
			(lets
				((map
					`(!! iald i1 @ !! iald v1 @ !! iald u1 @ exp @ exp
						,(el '(Lsyl (bi1i (abpD_argsAt xSetS)) (Lsyl anr anl))
							(el-ex '(x1)
								(leaf
									(el `(Lsyl (bi1i (abpD_argsAt xSetS)) ,(snd (up 1)))
										(el-ex '(x2)
											(leaf
												(lets
													((h (fst (fst (up 2))))
														(xq (mp `(Lsyl (!! eal x2) (Lsyl (!! eal x1) (Lsyl (!! eal i1) ,(snd (snd h)))))
															(fst (at 2 1)) (fst (at 2 2))))
														(pu `(sylc xElL (Lsyl xEq1 (opsSym ,xq)) ,(snd (at 2 2)))))
													(mp (map-g (fst (fst h))) (snd (at 2 1)) pu))))))))))
					(nat
						`(!! iald i1 @ !! iald v1 @ exp
							,(el `(Lsyl (bi1i (abpD_argsAt xSetS)) anr)
								(el-ex '(x1) (leaf (mp (nat-g (snd (fst (fst (up 1))))) (snd (at 1 1)))))))))
				(with-dummies (vv t3 x3)
					`(iand ,map ,nat))))
		(theorem F abpD_envBody ((P L class) (m g k e r set))
			#"(yb_layout P L /\ abp_ybEnv g) /\ abpD_body P L m g k e r -> abp_ybStateEnv r"
			(lets
				((env (λ (d) (snd (fst (up d)))))
					(to-st (λ (rq envp) `(mpbird (Lsyl abpD_stEnvC ,rq) (Lsyl (abpD_stEnvI ,V) ,envp))))
					(letdo
						(el-ex '(x1 f1 j1 v1 n1)
							(el-and
								(el-or
									(el-and
										(leaf
											(to-st (snd (at 3 3))
												`(sylc (!! abpD_envSet t z)
													,(mp `(Lsyl (!! abpD_opVal t z) (iand ,(fst (fst (up 3))) ,(snd (env 3)))) (fst (at 3 3)) (at 3 1))
													,(env 3)))))
									(el-and (leaf (to-st (snd (at 3 3)) (env 3))))))))
					(exit (el-ex '(c1 w1) (el-and (leaf `(mpbird (Lsyl abpD_stEnvC ,(snd (snd (at 2 2)))) (La1i abpD_stEnvMz))))))
					(branch
						(el-ex '(c1 i1 j1)
							(el-and (el-or (el-and (leaf (to-st (at 4 4) (env 4)))) (el-and (leaf (to-st (at 4 4) (env 4))))))))
					(jumps
						(el-ex '(a1 j1)
							(el-and (leaf (to-st (snd (at 3 2)) `(Lsyl abpD_envArgs (iand ,(env 3) ,(fst (at 3 2))))))))))
				(with-dummies (b1)
					(el 'anr (el-or letdo exit (el-and (el-or branch jumps)))))))
		(theorem F abpD_startAt ((P class) (s set) (bound k set))
			#"s ec. yb_start P <-> E. k (pr mz (pr mz k) e. P /\ s = yb_state mz mz k)"
			'(!! mBeta x @ !! exeqd k @ aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F pub abp_ybEnvStart ((P class) (s set))
			#"s ec. yb_start P -> abp_ybStateEnv s"
			`(Lsyl (!! eex k1 @ mpbird (Lsyl abpD_stEnvC anr) (La1i (ax_mp abpD_envMz (abpD_stEnvI ,Z))))
				(bi1i (!! abpD_startAt k1))))
		(theorem F pub abp_ybEnvStep ((P L class) (s e t set))
			#"yb_layout P L -> abp_ybStateEnv s -> pr s (pr e t) e. yb_step P L -> abp_ybStateEnv t"
			(with-dummies (x2 f2 j2 i2 v2 n2 c2 a2 b2 w2)
				`(exp @ exp
					,(el `(Lsyl (!! xRelE s1 t1 xSetS ,(pS V V)) anr)
						(el-ex '(s1 t1)
							(el-and
								(el-ex '(m1 g1 k1 e1 r1)
									(el-and
										(leaf
											(lets
												((sq `(mEqTrd (opsSym ,(fst (at 3 1))) ,(fst (at 3 2))))
													(eg (mp `(Lsyl (!! eal k1) (Lsyl (!! eal g1) (Lsyl (!! eal m1) ,(snd (fst (up 3)))))) sq))
													(tq (snd (inj V V V V `(mEqTrd (opsSym ,(snd (at 3 1))) ,(snd (at 3 2)))))))
												`(mpbird (Lsyl abpD_stEnvC ,tq)
													(Lsyl abpD_envBody (iand (iand ,(fst (fst (up 3))) ,eg) ,(at 3 3))))))))))))))
		(theorem F abpD_stEnvAt ((N G K class) (hn #"xSet N") (hg #"xSet G") (hk #"xSet K"))
			#"abp_ybStateEnv (yb_state N G K) -> abp_ybEnv G"
			(wits '((m hn) (g hg) (k hk))
				`(mpbid (Lsyl abpD_envC ,(at 3 2))
					(Lmpd ,(cong2 `(opsSym ,(at 3 1)) (cong2 `(opsSym ,(at 3 2)) `(opsSym ,(at 3 3))))
						(Lsyl (!! eal k) (Lsyl (!! eal g) (Lsyl (!! eal m) ,(up 3))))))))
		(theorem F pub abp_ybStateTy ((K class) (m g a set) (bound s j v d x set) (hk #"xSet K"))
			#"abp_ybStateEnv (yb_state m g K) -> A. s A. j A. v (pr s j e. a -> pr j v e. g -> E. d E. x v = pr d x)"
			'(!! iald s @ !! iald j @ !! iald v @ exp @ exp @ Lsyl (!! eximi d @ !! eximi x anl) @ Lmpd anr @
				Lsyl (abpD_natV xSetS xSetS) @ Lsyl anr @ Lsyl (abpD_stEnvAt xSetS xSetS hk) @ Lsyl anl anl))
		(theorem F pub abp_ybArgsTy ((m g a k set) (bound s j v d x set) (hg #"xSet (yb_args g a)"))
			#"abp_ybStateEnv (yb_state m (yb_args g a) k) -> A. s A. j A. v (pr s j e. a -> pr j v e. g -> E. d E. x v = pr d x)"
			'(!! iald s @ !! iald j @ !! iald v @ exp @ exp @ Lsyl (!! eximi d @ !! eximi x anl) @
				Lmpd (Lsyl (bi2i (abpD_argsAt xSetS)) (Lsyl (!! iex j) (iand (Lsyl anr anl) anr))) @
				Lsyl (abpD_natV xSetS xSetS) @ Lsyl anr @ Lsyl (abpD_stEnvAt xSetS hg xSetS) @ Lsyl anl anl))

		# for the units on this one, as a theorem has at most 55 bound variables
		(define F (congr-lemmas F '((yb_op 8 #t))))
	))
