# How the bottom machine steps from each form of body: the relation of the step, and that it is a function where the op is
(define-library (backend amd64-bootstrap proof sim det)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(prefix (only (backend amd64-bootstrap proof cong) F) backend/amd64-bootstrap/proof/cong:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/det"))
		(import-unit F backend/amd64-bootstrap/proof/cong:F)
		(import-unit F model/yair/bottom/example:F)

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
			(op-step 'abpD_doE))))
