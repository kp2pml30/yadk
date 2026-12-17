# Transpiled once from R3.1.3/stagebe/R3.2.3/x/xiLib.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 x xiLib)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk table) F) R3.1.3/stagebe/R3.2.3/bk/table:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-find sem-hasl sem-unfold))
	(export F xiNat xiSuc xiAdd xiLt xiMul xic-has xic-tab xic-lemma xic-steps xic-directl xic-direct? xic-w xic-c xic-cong xi-gat xi-or2 xi-fn xi-up xi-node-step xi-edgeI xi-nstep xi-kindI xi-len xi-pj xi-uses xi-pjs xi-nkind xi-ej xi-em xi-et xi-eq xi-eeq xi-efin xi-evs xi-wb xi-wbr xi-app xi-pairPf)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/x/xiLib"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/table:F)
		# Numerals: `(xiNat n)` proves `pNat n`, `(xiSuc n)` `ms n = n + 1`, `(xiAdd m n)`, `(xiMul m n)`, `(xiLt m n)`
		(define (xiNat n)
			(if (= n 0) 'pZeroNat
				(if (= (modulo n 2) 0) (list 'gd0 (xiNat (quotient n 2))) (list 'gd1 (xiNat (quotient n 2))))))
		(define (xiSuc n)
			(if (= n 0) '(Teqcom Tb10)
				(if (= (modulo n 2) 0) (list 'Tsucb0 (xiNat (quotient n 2)))
					(list 'Teqtr (list 'Tsucb1 (xiNat (quotient n 2))) (list 'Tb0eq (xiSuc (quotient n 2)))))))
		(define (xiAdd m n)
			(if (= n 0) (list 'Tadd0 (xiNat m))
				(if (= m 0) (list 'Tadd01 (xiNat n))
					(let* ((a (quotient m 2)) (b (quotient n 2)) (r (modulo m 2)) (s (modulo n 2)))
						(if (= r 0)
							(if (= s 0)
								(list 'Teqtr (list 'Taddb00 (xiNat a) (xiNat b)) (list 'Tb0eq (xiAdd a b)))
								(list 'Teqtr (list 'Taddb01 (xiNat a) (xiNat b)) (list 'Tb1eq (xiAdd a b))))
							(if (= s 0)
								(list 'Teqtr (list 'Taddb10 (xiNat a) (xiNat b)) (list 'Tb1eq (xiAdd a b)))
								(list 'Teqtr (list 'Taddb11 (xiNat a) (xiNat b)) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (xiAdd a b)) (xiSuc (+ a b)))))))))))
		(define (xiLt m n)
			(list 'gLt (xiNat (- (- n m) 1))
				(list 'Teqtr (list 'Taddeq1 (xiSuc m)) (xiAdd (+ m 1) (- (- n m) 1)))))
		(define (xiMul m n)
			(if (= n 0) (list 'Tmul0 (xiNat m))
				(if (= m 0) (list 'Tmul01 (xiNat n))
					(if (= n 1) (list 'Teqtr '(Tmuleq2 Tb10) (list 'Tmul12 (xiNat m)))
						(let* ((b (quotient n 2)))
							(let*
								((ev (list 'Teqtr (list 'Tmuladd (xiNat m) (xiNat b) (xiNat b)) (list 'Tb0eq (xiMul m b)))))
								(if (= (modulo n 2) 0) ev (list 'Teqtr (list 'TmulS2 (xiNat m) (xiNat (* 2 b))) (list 'Teqtr (list 'Taddeq1 ev) (xiAdd (* m (* 2 b)) m))))))))))
		# Congruence generator: `(xic-w xic-tab e vs)` proves `G -> (e <-> e')` and `(xic-c xic-tab e vs)` proves `G -> e = e'`, `vs` listing
		# `(v p)` with `p` a proof of `G -> v = V`; definitions in `xic-tab` use their per-argument lemmas, others are unfolded
		(theorem F xi_celD ((G wff) (A B C D class) (h1 #"G -> A = C") (h2 #"G -> B = D"))
			#"G -> (A e. B <-> C e. D)"
			'(!! exeqd aux1 @ aneqd (sem_ceqd sem_ceqidd h1) (Lsyl bCEval h2)))
		(theorem F xi_natSet ((A class)) #"pNat A -> ir_isSet A"
			'(!! eximi n anr))
		(theorem F xi_welD ((G wff) (a b set) (B class) (h #"G -> b = B")) #"G -> (a es. b <-> a ec. B)"
			'(bitrd (La1i (bicom mMember)) (Lsyl bCEval h)))
		(define (xic-has e vs)
			(if (mm1-atom? e) (if (mm1-truthy (sem-find e vs)) #true #false)
				(if (mm1-pair? e) (sem-hasl e vs) #false)))
		# The lemma table: an ff of a definition → its congruence lemmas by argument, #undef for none. MM1 inserted
		# into one table as the files ran; here each insert defines xic-tab anew, and every generator takes the
		# table its caller sees
		(define xic-tab empty)
		(define (xic-lemma tab f . ls) (put tab f ls))
		(define-values (xic-steps xic-directl xic-direct? xic-w xic-c)
			(letrec
				((xic-steps
						(lambda (xic-tab f args j vs acc tr)
							(mm1-lazy
								(if (mm1-null? args) (tac-return acc) (tac-bind (if (mm1-truthy (xic-has (car args) vs)) (tac-bind (tac-bind (tac-return (get xic-tab f mm1-undef)) (lambda (%v4) (tac-return (mm1-nth j %v4)))) (lambda (%v5) (tac-bind (xic-c xic-tab (car args) vs) (lambda (%v6) (tac-return (list 'Lsyl %v5 %v6)))))) (tac-return #false)) (lambda (step) (xic-steps xic-tab f (cdr args) (+ j 1) vs (if (mm1-truthy step) (if (mm1-null? acc) step (list tr acc step)) acc) tr)))))))
					(xic-directl
						(lambda (ls args vs)
							(if (mm1-null? args) #true
								(if (mm1-truthy (if (mm1-truthy (xic-has (car args) vs)) (mm1-def? (car ls)) #true)) (xic-directl (cdr ls) (cdr args) vs) #false))))
					(xic-direct?
						(lambda (xic-tab f args vs)
							(mm1-lazy
								(tac-bind (tac-return (get xic-tab f mm1-undef)) (lambda (ls) (tac-return (if (mm1-def? ls) (xic-directl ls args vs) #false)))))))
					(xic-w
						(lambda (xic-tab e vs)
							(mm1-lazy
								(if (mm1-not (xic-has e vs)) (tac-return 'biidd) (let ((%m26 e)) (cond ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wi) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (xic-w xic-tab a vs) (lambda (%v28) (tac-bind (xic-w xic-tab b vs) (lambda (%v29) (tac-return (list 'imeqd %v28 %v29)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wn) (mm1-pair? (cdr %m26)) (mm1-null? (cdr (cdr %m26)))) (let* ((a (car (cdr %m26)))) (tac-bind (xic-w xic-tab a vs) (lambda (%v30) (tac-return (list 'noteqd %v30)))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wa) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (xic-w xic-tab a vs) (lambda (%v31) (tac-bind (xic-w xic-tab b vs) (lambda (%v32) (tac-return (list 'aneqd %v31 %v32)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'or) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (xic-w xic-tab a vs) (lambda (%v33) (tac-bind (xic-w xic-tab b vs) (lambda (%v34) (tac-return (list 'oreqd %v33 %v34)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wb) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (xic-w xic-tab a vs) (lambda (%v35) (tac-bind (xic-w xic-tab b vs) (lambda (%v36) (tac-return (list 'bieqd %v35 %v36)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wal) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr (cdr %m26))))) (tac-bind (xic-w xic-tab a vs) (lambda (%v37) (tac-return (list 'aleqd %v37)))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wex) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr (cdr %m26))))) (tac-bind (xic-w xic-tab a vs) (lambda (%v38) (tac-return (list 'exeqd %v38)))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wceq) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (xic-c xic-tab a vs) (lambda (%v39) (tac-bind (xic-c xic-tab b vs) (lambda (%v40) (tac-return (list 'sem_ceqd %v39 %v40)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wcel) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (xic-c xic-tab a vs) (lambda (%v41) (tac-bind (xic-c xic-tab b vs) (lambda (%v42) (tac-return (list 'xi_celD %v41 %v42)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'welc) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (if (mm1-truthy (xic-has a vs)) (mm1-error "xic: variable in a set position") (tac-bind (xic-c xic-tab b vs) (lambda (%v43) (tac-return (list 'Lsyl 'bCEval %v43))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wel) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (if (mm1-truthy (xic-has a vs)) (mm1-error "xic: variable in a set position") (tac-bind (xic-c xic-tab (list 'cv b) vs) (lambda (%v44) (tac-return (list 'xi_welD %v44))))))) ((mm1-pair? %m26) (let* ((f (car %m26)) (args (cdr %m26))) (tac-bind (xic-direct? xic-tab f args vs) (lambda (%v46) (if (mm1-truthy %v46) (xic-steps xic-tab f args 0 vs '() 'bitrd) (tac-bind (sem-unfold f args) (lambda (%v45) (xic-w xic-tab %v45 vs)))))))) (else (mm1-error "match: no arm matches" %m26))))))))
					(xic-c
						(lambda (xic-tab e vs)
							(mm1-lazy
								(if (mm1-not (xic-has e vs)) (tac-return 'sem_ceqidd) (if (mm1-atom? e) (tac-return (sem-find e vs)) (let ((%m50 e)) (cond ((and (mm1-pair? %m50) (mm1-equal? (car %m50) 'cv) (mm1-pair? (cdr %m50)) (mm1-null? (cdr (cdr %m50)))) (let* ((v (car (cdr %m50)))) (tac-return ((lambda () (define p (sem-find v vs)) (if (mm1-truthy p) p (error "xic: variable in a set position"))))))) ((and (mm1-pair? %m50) (mm1-equal? (car %m50) 'cab) (mm1-pair? (cdr %m50)) (mm1-pair? (cdr (cdr %m50))) (mm1-null? (cdr (cdr (cdr %m50))))) (let* ((p (car (cdr (cdr %m50))))) (tac-bind (xic-w xic-tab p vs) (lambda (%v52) (tac-return (list 'mAbsCond %v52)))))) ((mm1-pair? %m50) (let* ((f (car %m50)) (args (cdr %m50))) (tac-bind (xic-direct? xic-tab f args vs) (lambda (%v54) (if (mm1-truthy %v54) (xic-steps xic-tab f args 0 vs '() 'mEqTrd) (tac-bind (sem-unfold f args) (lambda (%v53) (xic-c xic-tab %v53 vs)))))))) (else (mm1-error "match: no arm matches" %m50))))))))))
				(values xic-steps xic-directl xic-direct? xic-w xic-c)))
		# Congruence of definition `f` in argument `i`: `A = B -> f .. A .. = f .. B ..` (or `<->` for a formula)
		(define (xic-cong xic-tab f i)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (mm1-get-decl f)
							(lambda (%m58)
								(cond ((and (mm1-pair? %m58) (mm1-pair? (cdr %m58)) (mm1-pair? (cdr (cdr %m58)))) (let* ((bis (car (cdr (cdr %m58))))) (tac-return bis))) (else (mm1-error "match: no arm matches" %m58)))))
						(lambda (%v60) (tac-return (map (lambda (bi) (car bi)) %v60))))
					(lambda (args)
						(tac-bind (sem-unfold f args)
							(lambda (body)
								(let ((vs (list (list (mm1-nth i args) 'Lid)))) (tac-bind (mm1-get-decl f) (lambda (%m60) (cond ((and (mm1-pair? %m60) (mm1-pair? (cdr %m60)) (mm1-pair? (cdr (cdr %m60))) (mm1-pair? (cdr (cdr (cdr %m60)))) (mm1-pair? (car (cdr (cdr (cdr %m60))))) (mm1-equal? (car (car (cdr (cdr (cdr %m60))))) 'wff)) (xic-w xic-tab body vs)) (#true (xic-c xic-tab body vs)) (else (mm1-error "match: no arm matches" %m60))))))))))))
		# Lists
		(theorem F xi_tlAt ((a b set) (bound w set)) #"iterEdge a b bk_tl <-> E. w zOp w b a"
			'(!! relationAt u v @ exp @ !! exeqd w @ bitrd (Lsyl fOpR anr) (Lsyl opOut anl)))
		(theorem F xi_tlFun () #"rightUnique bk_tl"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ Lsyl
				(!! eex w @ syl5 (bi1i xi_tlAt) @ Lcom12 @ !! eex w2 @ Lcom12 @ syl6 anr opInject)
				(bi1i xi_tlAt)))
		(def F local xi_finC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F xi_finAt ((n v set)) #"iterEdge n v xi_finC <-> finiteNat n"
			'(!! relationAt a b @ exp @ Lsyl bFin anl))
		(theorem F xi_finStable ((z set) (R class)) #"foldStable z R xi_finC"
			'(iani (!! ax_gen e (Lsyl (bi2i xi_finAt) finiteZero))
				(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl (bi2i xi_finAt)
					@ sylc finiteStep (Lsyl (bi1i xi_finAt) anl) anr)))
		(theorem F xi_foldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i xi_finAt) (foldInduction xi_finStable)))
		(theorem F xi_funB ((bound a b c set) (z set) (R class))
			#"rightUnique R -> foldVal z R a b -> foldVal z R a c -> b =s c"
			'(exp @ exp @ Lmpd anr @ Lmpd anlr @ Lmpd (Lsyl xi_foldFin anlr) @ Lsyl foldFunction anll))
		(theorem F xi_cp ((t set) (bound x set)) #"E. x x =s t"
			'(!! put1 x Lid))
		(theorem F xi_funW ((bound a b c set) (z set) (R class) (n u v set))
			#"a =s n -> b =s u -> c =s v -> rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			'(exp @ exp @ mpbid
				(imeqd biidd @ imeqd (bitrd (Lsyl foldL anll) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl foldL anll) (Lsyl foldR anr)) (eqeqd anlr anr)) (La1i xi_funB)))
		(theorem F xi_funR ((z set) (R class) (n u v set))
			#"rightUnique R -> foldVal z R n u -> foldVal z R n v -> u =s v"
			'(!! opsUse a (La1i xi_cp) @ !! opsUse b (La1i xi_cp) @ !! opsUse c (La1i xi_cp) @ Lmpd an3l @
				Lmpd anr @ Lmpd anlr @ Lsyl xi_funW anllr))
		(theorem F xi_tlFunR ((z n u v set)) #"foldVal z bk_tl n u -> foldVal z bk_tl n v -> u =s v"
			'(ax_mp xi_tlFun xi_funR))
		(theorem F xi_foldBase ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(theorem F xi_dropI ((L J class) (z j l set))
			#"z = L -> j = J -> foldVal z bk_tl j l -> bk_drop L J l"
			'(exp @ exp @ !! put z2 @ exp @ !! put j2 @ exp @ iand
				(iand (mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anll (Lsyl anr anr)))
					(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr (Lsyl anr anr))))
				(mpbird (Lsyl foldL anl) (mpbird (Lsyl xi_foldBase anrl) (Lsyl anr (Lsyl anr anr))))))
		(theorem F xi_dropE ((L J class) (z j l set))
			#"z = L -> j = J -> bk_drop L J l -> foldVal z bk_tl j l"
			'(exp @ Lcom12 @ !! eex z2 @ !! eex j2 @ Lcom12 @ exp @ mpbid
				(Lsyl foldL (opsSame (Lsyl anlr anr) anlr (La1i mEqId)))
				(mpbid (Lsyl xi_foldBase (opsSame (Lsyl anll anr) anll (La1i mEqId))) (Lsyl anr anr))))
		(theorem F xi_dropCong ((L J class) (a b set)) #"a =s b -> (bk_drop L J a <-> bk_drop L J b)"
			'(!! exeqd z @ !! exeqd j @ aneq2d foldR))
		(theorem F xi_mzCz () #"mz = cz"
			'(ax_mp emptySet (!! eex e (sylc ir_eqtr3 mZeroBridge (bi1i ir_emptyCz)))))
		(theorem F xi_dropZero ((L class) (l set)) #"bk_drop L mz l <-> l = L"
			'(ibii
				(!! eex z @ !! eex j @ mEqTrd
					(Lsyl (bi2i mSetEq) @ sylc xi_tlFunR anr
						(Lsyl foldZero @ Lsyl (bi2i ir_emptyCz) @ mEqTrd anlr (La1i xi_mzCz))) anll)
				(!! opsUse e (La1i emptySet) @ Lmpd (Lsyl foldZero anr) @ Lmpd (Lsyl mZeroBridge anr) @
					Lsyl xi_dropI anl)))
		(theorem F xi_dropCongJ ((L J K class) (l set)) #"J = K -> (bk_drop L J l <-> bk_drop L K l)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneq2d ir_eqeq2))
		(theorem F xi_dropBase ((L J class) (l set) (bound z set)) #"bk_drop L J l -> E. z z = L"
			'(!! eex z2 @ !! eex j @ !! put z @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anll anr)))
		(theorem F xi_succW ((bound a b c d set) (z set) (R class) (n m v w set))
			#"a =s n -> b =s m -> c =s v -> d =s w -> foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			'(exp @ exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl foldL an3l) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl succEqL an3l) (Lsyl succEqR anllr)) @ imeqd
					(bitrd (Lsyl edgeL anlr) (Lsyl edgeR anr)) (bitrd (Lsyl foldL anllr) (Lsyl foldR anr)))
				(La1i foldSucc)))
		(theorem F xi_foldSuccR ((z set) (R class) (n m v w set))
			#"foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			'(!! opsUse a (La1i xi_cp) @ !! opsUse b (La1i xi_cp) @ !! opsUse c (La1i xi_cp) @ !! opsUse d
				(La1i xi_cp) @ Lmpd an4l @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl xi_succW an3lr))
		(theorem F xi_succEW ((bound a b c v set) (z set) (R class) (n m w set))
			#"a =s n -> b =s m -> c =s w -> zSucc n m -> foldVal z R m w -> E. v (foldVal z R n v /\ iterEdge v w R)"
			'(exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl succEqL anll) (Lsyl succEqR anlr)) @ imeqd
					(bitrd (Lsyl foldL anlr) (Lsyl foldR anr)) @ !! exeqd v @ aneqd (Lsyl foldL anll)
					(Lsyl edgeR anr)) (La1i (bi1d foldSuccEq))))
		(theorem F xi_foldSuccE ((z set) (R class) (n m w set) (bound v set))
			#"zSucc n m -> foldVal z R m w -> E. v (foldVal z R n v /\ iterEdge v w R)"
			'(!! opsUse a (La1i xi_cp) @ !! opsUse b (La1i xi_cp) @ !! opsUse c (La1i xi_cp) @ Lmpd an3l @
				Lmpd anr @ Lmpd anlr @ Lsyl xi_succEW anllr))
		(theorem F xi_dropSuccS ((L class) (n s l set) (bound m x set))
			#"zSucc n s -> (bk_drop L s l <-> E. m (bk_drop L n m /\ E. x zOp x l m))"
			(begin (define FOLD '(mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (Lsyl anr anr)))
				(define DROP
					'(Lmpd (Lsyl anl anr) (Lmpd (La1i mEqId) (Lsyl xi_dropI (Lsyl anll (Lsyl anr anl))))))
				(define FOLDn '(Lmpd (Lsyl anl (Lsyl anr anl)) (Lmpd (La1i mEqId) (Lsyl xi_dropE anr))))
				(define FOLDs
					`(Lmpd (Lsyl (bi2i xi_tlAt) (Lsyl anr (Lsyl anr anl)))
						(Lmpd (Lsyl anl anl) (Lsyl xi_foldSuccR ,FOLDn))))
				`(ibid
					(Lcom12
						(!! eex z
							(!! eex j (Lcom12 (exp (Lmpd (sylc xi_foldSuccE anl ,FOLD) (!! eximd m (exp (iand ,DROP (Lsyl (bi1i xi_tlAt) (Lsyl anr anr)))))))))))
					(Lcom12
						(!! eex m
							(Lcom12 (exp (!! opsUse z (Lsyl xi_dropBase (Lsyl anl anr)) (Lmpd ,FOLDs (Lmpd (La1i mEqId) (Lsyl xi_dropI anr)))))))))))
		(theorem F xi_dropSucc ((L N class) (l set) (bound m x set))
			#"pNat N -> (bk_drop L (ms N) l <-> E. m (bk_drop L N m /\ E. x zOp x l m))"
			'(!! eex n @ !! opsUse s (La1i successorExists) @ bitrd
				(Lsyl xi_dropCongJ @ Lsyl ir_eqcom @ mEqTrd (Lsyl mSuccBridge anr)
					(mSuccEqd (Lsyl anr anl)))
				(bitrd (Lsyl xi_dropSuccS anr) (!! exeqd m @ aneq1d @ Lsyl xi_dropCongJ (Lsyl anr anl)))))
		(theorem F xi_dropFun ((L N class) (l m set)) #"bk_drop L N l -> bk_drop L N m -> l = m"
			'(!! eex z @ !! eex j @ exp @ Lsyl (bi2i mSetEq) @ sylc xi_tlFunR (Lsyl anr anl)
				(Lmpd anr @ Lmpd (Lsyl anlr anl) @ Lsyl xi_dropE (Lsyl anll anl))))
		(theorem F xi_nthI ((L J X class) (l r x set)) #"bk_drop L J l -> x = X -> zOp x r l -> bk_nth L J X"
			(begin (define P3 '(Lsyl anr (Lsyl anr anr)))
				`(exp
					(exp
						(!! put l2
							(exp (!! put r2 (exp (!! put x2 (exp (iand (iand (mpbird (Lsyl xi_dropCong (Lsyl anl (Lsyl anr anr))) (Lsyl anll ,P3)) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr ,P3))) (mpbird (Lsyl opCongA anl) (mpbird (Lsyl opCongB anrl) (mpbird (Lsyl opCongP (Lsyl anl (Lsyl anr anr))) (Lsyl anr ,P3)))))))))))))))
		(theorem F xi_nthFun ((L N X Y class)) #"bk_nth L N X -> bk_nth L N Y -> X = Y"
			(begin (define ll2 '(Lsyl (bi1i mSetEq) (sylc xi_dropFun (Lsyl anll anl) (Lsyl anll anr))))
				(define xx2
					`(Lsyl anl (sylc opInject (Lsyl anr anl) (mpbird (Lsyl opCongP ,ll2) (Lsyl anr anr)))))
				`(!! eex l
					(!! eex r
						(!! eex x
							(Lcom12 (!! eex l2 (!! eex r2 (!! eex x2 (Lcom12 (exp (mEqTrd (Lsyl ir_eqcom (Lsyl anlr anl)) (mEqTrd (Lsyl (bi2i mSetEq) ,xx2) (Lsyl anlr anr))))))))))))))
		(theorem F xi_nthCongJ ((L J K X class)) #"J = K -> (bk_nth L J X <-> bk_nth L K X)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d xi_dropCongJ))
		(theorem F xi_nthCongX ((L J X Y class)) #"X = Y -> (bk_nth L J X <-> bk_nth L J Y)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq2d ir_eqeq2))
		(theorem F xi_nthSet ((L J X class) (bound j set)) #"bk_nth L J X -> E. j j = J"
			'(!! eex l @ !! eex r @ !! eex x @ Lsyl
				(!! eex z @ !! eex j2 @ !! put j @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr))
				anll))
		(theorem F xi_nthAt ((L N class) (x set)) #"bk_nth L N x -> bk_at L N = x"
			(begin (define NY '(mpbid (Lsyl xi_nthCongJ (Lsyl anll anr)) (Lsyl anlr anr)))
				(define YX (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'xi_nthFun NY 'anl)))
				(define JN '(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anr (Lsyl anr anr))))
				(define NJY
					(list 'mpbird
						(list 'bitrd (list 'Lsyl 'xi_nthCongJ JN)
							'(Lsyl xi_nthCongX (Lsyl (bi2i mSetEq) anl)))
						'(Lsyl anl (Lsyl anl (Lsyl anr anr)))))
				`(!! iald i
					(bitr4d
						(bitrd (La1i (!! mBeta z (!! exeqd j (!! exeqd y (aneq2d elemEq)))))
							(ibid (Lcom12 (!! eex j (!! eex y (Lcom12 (exp (mpbid (Lsyl memREq ,YX) (Lsyl anr anr))))))) (exp (Lmpd (Lsyl xi_nthSet anl) (Lcom12 (!! eex j2 (Lcom12 (exp (!! put j (exp (!! put y (exp (iand (iand ,JN ,NJY) (mpbird (Lsyl memREq anl) (Lsyl anr (Lsyl anl (Lsyl anr anr)))))))))))))))))
						(La1i mMember)))))
		# Order facts
		(theorem F xi_fin ((y set)) #"pNat y -> finiteNat y"
			'(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F xi_ltSucc ((A Q class)) #"pNat A -> pNat Q -> (paLT A (ms Q) <-> paLT A Q \/ A = Q)"
			'(exp @ ibid
				(exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
					(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr)
					(exp @ orld @ ordSuccDown an3l anllr anr))
				(eord (exp @ word_cmpLtStep anll anr)
					(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr)))))
		(theorem F xi_zeroLe ((B class)) #"pNat B -> mz = B \/ paLT mz B"
			'(casesd (exp @ orld @ Lsyl Teqcom anr) (exp @ orrd @ sylc ordNonzero anl anr)))
		(def F local xi_tr ((A B class)) wff #"(A = B \/ paLT A B) \/ paLT B A")
		(theorem F xi_trCong ((A C B class)) #"A = C -> (xi_tr A B <-> xi_tr C B)"
			'(oreqd (oreqd Teqeq1 word_ltCongL) ordLtCongR))
		(theorem F xi_tri ((A B class)) #"pNat B -> pNat A -> (A = B \/ paLT A B) \/ paLT B A"
			'(!! interpIndD x y xi_trCong xi_trCong xi_trCong xi_trCong (Lsyl orl xi_zeroLe)
				(eord
					(eord (exp @ orrd @ mpbid (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))
						(exp @ Lsyl orl @ sylc ordSuccBound anlr anr))
					(exp @ orrd @ Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll))))
		# List lengths
		(def F local xi_preP ((L Y N class) (dummy l r u x set)) wff
			#"A. l (bk_drop L N l -> paLT Y N -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u))")
		(theorem F xi_prePCong ((L Y N K class)) #"N = K -> (xi_preP L Y N <-> xi_preP L Y K)"
			(with-dummies (aux1 aux2 aux3) '(!! aleqd l @ imeqd xi_dropCongJ (imeq1d ordLtCongR))))
		(theorem F xi_pairRenU ((l m u set) (bound t x r set))
			#"u =s m -> E. t zOp t l m -> E. x E. r zOp x r u"
			'(Lcom12 @ !! eex t @ Lcom12 @ exp @ Lsyl ir_consRen (mpbird (Lsyl opCongP anl) anr)))
		(theorem F xi_preW ((L Y class) (l m set) (bound u x r t set))
			#"bk_drop L Y m -> E. t zOp t l m -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u)"
			'(exp @ !! put u @ exp @ iand (mpbird (Lsyl xi_dropCong anl) (Lsyl anl anr))
				(sylc xi_pairRenU anl (Lsyl anr anr))))
		(theorem F xi_ltSuccOr ((Y N class)) #"pNat Y -> pNat N -> paLT Y (ms N) -> Y = N \/ paLT Y N"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr)
				(orimd (bi1d (sylc pPeano2 anll anlr)) (bi1d (sylc ordSucc anll anlr)))))
		(theorem F xi_preInd ((L Y N class)) #"pNat Y -> pNat N -> xi_preP L Y N"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(begin (define A0 '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(define A1 '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (define A2 '(Lsyl anr (Lsyl anl anl)))
					(define CASES (list 'Lmpd 'anr (list 'sylc 'xi_ltSuccOr A0 A1)))
					(define EXM (list 'mpbid (list 'Lsyl 'xi_dropSucc A1) '(Lsyl anr anl)))
					(define INST '(get (exp (mpbid (imeq1d (Lsyl xi_dropCong anl)) anr))))
					(define C1b
						'(exp
							(Lmpd (Lsyl anr (Lsyl anr anl))
								(Lsyl xi_preW (mpbird (Lsyl xi_dropCongJ anr) (Lsyl anl (Lsyl anr anl)))))))
					(define C2
						(list 'exp
							(list 'Lmpd 'anr
								(list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lsyl INST (list 'Lsyl A2 '(Lsyl anl anl)))))))
					(list '!! 'interpIndD 'k 'y 'xi_prePCong 'xi_prePCong 'xi_prePCong 'xi_prePCong
						'(!! iald l (exp (exp (sylc absurd (Lsyl ordZeroLeast anll) anr))))
						(list 'exp
							(list '!! 'iald 'l2
								(list 'exp (list 'exp (list 'Lmpd EXM (list 'Lcom12 (list '!! 'eex 'm (list 'Lcom12 (list 'exp (list 'Lmpd (list 'Lsyl CASES 'anl) (list 'eord C1b C2)))))))))))))))
		(theorem F xi_pre ((L Y N class) (l set) (bound u x r set))
			#"pNat Y -> pNat N -> bk_drop L N l -> paLT Y N -> E. u (bk_drop L Y u /\ E. x E. r zOp x r u)"
			'(exp @ Lsyl (!! get aux1 @ exp @ mpbid (imeq1d (Lsyl xi_dropCong anl)) anr) (sylc xi_preInd anl anr)))
		(theorem F xi_exPairNE ((u set) (bound x r set)) #"E. x E. r zOp x r u -> ~ zEmpty u"
			'(!! eex x @ !! eex r opNonEmpty))
		(theorem F xi_preNo ((L Y N class) (l0 l1 set))
			#"pNat Y -> pNat N -> bk_drop L N l0 -> paLT Y N -> bk_drop L Y l1 -> ~ zEmpty l1"
			'(exp @ exp @ exp @ Lmpd (Lmpd anr @ Lmpd anlr @ sylc (!! xi_pre _ aux1 aux2) an3l anllr) @ Lcom12 @ !! eex u @
				Lcom12 @ exp @ exp @ mpbid
				(noteqd @ Lsyl emptyCong @ Lsyl (bi1i mSetEq) @ sylc xi_dropFun (Lsyl anl (Lsyl anr anl))
					anr) (Lsyl xi_exPairNE (Lsyl anr (Lsyl anr anl)))))
		(theorem F xi_lenAt ((L class) (y set) (bound n l set))
			#"finiteNat y -> (pEl y (pAb n (E. l (bk_drop L n l /\ zEmpty l))) <-> E. l (bk_drop L y l /\ zEmpty l))"
			'(syl5bb
				(bitr bElCv (!! mBeta n @ aneqd bFin (!! exeqd l @ aneq1d (Lsyl xi_dropCongJ (bi2i mSetEq)))))
				bian1))
		(theorem F xi_listLen ((L N class)) #"bk_list L N -> bk_len L = N"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(begin (define pN '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(define py '(Lsyl bNatCv (Lsyl anr (Lsyl anl anl))))
					(define C1
						(list 'exp
							(list 'sylc 'absurd
								(list 'Lmpd '(Lsyl anl (Lsyl anr (Lsyl anl anl))) (list 'Lmpd 'anr (list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'sylc 'xi_preNo (list 'Lsyl py 'anl) (list 'Lsyl pN 'anl)))))
								'(Lsyl anr (Lsyl anr (Lsyl anl anl))))))
					(define C2
						(list 'exp
							(list 'sylc 'absurd
								(list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lmpd 'anr (list 'Lmpd '(Lsyl anl (Lsyl anr (Lsyl anl anl))) (list 'sylc 'xi_preNo (list 'Lsyl pN 'anl) (list 'Lsyl py 'anl)))))
								'(Lsyl anr (Lsyl anr anl)))))
					(define FWD
						(list 'Lcom12
							(list '!! 'eex 'l1
								(list 'Lcom12 (list 'exp (list 'Lmpd '(Lsyl anr (Lsyl anl anl)) (list 'Lcom12 (list '!! 'eex 'l0 (list 'Lcom12 (list 'exp (list 'Lmpd (list 'sylc 'xi_tri pN py) (list 'eord (list 'eord 'idd C1) C2))))))))))))
					(define BWD
						'(exp (mpbird (exeqd (aneq1d (Lsyl xi_dropCongJ anr))) (Lsyl anr (Lsyl anl anl)))))
					(list 'sylc '(!! pTheid x) 'anl
						(list '!! 'iald 'y
							(list 'exp
								(list 'bitrd '(Lsyl xi_lenAt anr) (list 'bitrd (list 'ibid FWD BWD) '(bicomd (Lsyl bSingleAt anr))))))))))
		# De Bruijn numerals
		(theorem F xi_irsAt ((a b set)) #"iterEdge a b bk_irs <-> b = ir_s a"
			'(!! relationAt u v @ exp @ bitrd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anr))
				(Lsyl ir_eqeq2 (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) anl)))))
		(theorem F xi_irsFun () #"rightUnique bk_irs"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr4
				(Lsyl (bi1i xi_irsAt) anl) (Lsyl (bi1i xi_irsAt) anr)))
		(theorem F xi_irsTotal () #"totalEdge bk_irs"
			'(!! ax_gen v @ !! eximi aux1 (bi2i xi_irsAt) (ir_sIsSet ir_setIsSet)))
		(theorem F xi_numVal ((N class) (z n v set))
			#"z = cz -> n = N -> foldVal z bk_irs n v -> bk_num N = v"
			(begin (define ZZ '(opsSame (Lsyl anll anr) (Lsyl anll anl) (La1i mEqId)))
				(define NN '(opsSame (Lsyl anlr anr) (Lsyl anlr anl) (La1i mEqId)))
				(define VV
					`(sylc (xi_funR xi_irsFun)
						(mpbid (Lsyl foldL ,NN) (mpbid (Lsyl xi_foldBase ,ZZ) (Lsyl anl (Lsyl anr anr))))
						(Lsyl anr anl))) (define D '(Lsyl anr (Lsyl anr anr)))
				`(exp
					(exp
						(!! iald i
							(bitr4d (bitrd (La1i (!! mBeta y (!! exeqd z2 (!! exeqd n2 (!! exeqd v2 (aneq2d (aneq2d elemEq))))))) (ibid (Lcom12 (!! eex z2 (!! eex n2 (!! eex v2 (Lcom12 (exp (mpbid (Lsyl memREq ,VV) (Lsyl anr (Lsyl anr anr))))))))) (exp (!! put z2 (exp (!! put n2 (exp (!! put v2 (exp (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))) (Lsyl anll (Lsyl anl ,D))) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anlr (Lsyl anl ,D)))) (iand (mpbird (Lsyl xi_foldBase (Lsyl anl (Lsyl anr anr))) (mpbird (Lsyl foldL (Lsyl anl anr)) (mpbird (Lsyl foldR anl) (Lsyl anr (Lsyl anl ,D))))) (mpbird (Lsyl memREq anl) (Lsyl anr ,D))))))))))))) (La1i mMember)))))))
		(theorem F xi_numEx ((N class) (bound z n v set))
			#"pNat N -> E. z E. n E. v ((z = cz /\ n = N) /\ foldVal z bk_irs n v)"
			(begin (define C '(Lsyl anr (Lsyl anr anr)))
				`(!! eex n0
					(!! opsUse z0 (La1i emptySet)
						(Lmpd (Lsyl (ax_mp xi_irsTotal foldTotal) (Lsyl anl anl))
							(Lcom12 (!! eex v0 (Lcom12 (exp (!! put z (exp (!! put n (exp (!! put v (exp (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))) (Lsyl (bi1i ir_emptyCz) (Lsyl anr (Lsyl anl ,C)))) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl anr (Lsyl anl (Lsyl anl ,C))))) (mpbird (Lsyl xi_foldBase (Lsyl anl (Lsyl anr anr))) (mpbird (Lsyl foldL (Lsyl anl anr)) (mpbird (Lsyl foldR anl) (Lsyl anr ,C))))))))))))))))))))
		(theorem F xi_numValE ((N class) (z n v set))
			#"(z = cz /\ n = N) /\ foldVal z bk_irs n v -> bk_num N = v"
			'(Lmpd anr @ Lmpd anlr @ Lsyl xi_numVal anll))
		(theorem F xi_numZero () #"bk_num mz = cz"
			'(ax_mp emptySet @ !! eex e @ ax_mp emptySet @ !! eex e2 @ Lcom12 @ exp @ sylc ir_eqtr
				(Lmpd (Lsyl foldZero anr) @ Lmpd (Lsyl mZeroBridge anr) @ Lsyl xi_numVal
					(Lsyl (bi1i ir_emptyCz) anl)) (Lsyl (bi1i ir_emptyCz) anl)))
		(theorem F xi_numSucc ((N class)) #"pNat N -> bk_num (ms N) = ir_s (bk_num N)"
			(begin (define Q '(Lsyl anl anl))
				(define BW
					(list 'Lmpd
						(list 'Lmpd '(Lsyl (bi2i xi_irsAt) anr)
							(list 'Lmpd '(Lsyl anr anl) (list 'Lsyl 'xi_foldSuccR (list 'Lsyl 'anr Q))))
						(list 'Lmpd
							'(mEqTrd (Lsyl mSuccBridge (Lsyl anr anl)) (mSuccEqd (Lsyl anlr (Lsyl anl anl))))
							(list 'Lsyl 'xi_numVal (list 'Lsyl 'anll Q)))))
				(define BV (list 'Lsyl 'xi_numValE Q))
				(list 'Lsyl
					(list '!! 'eex 'z
						(list '!! 'eex 'n
							(list '!! 'eex 'v (list '!! 'opsUse 's '(La1i successorExists) (list '!! 'opsUse 'w '(La1i (ir_sIsSet ir_setIsSet)) (list 'mEqTrd BW (list 'mEqTrd 'anr (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'Lsyl 'ir_eqcom BV)))))))))
					'xi_numEx)))
		(theorem F xi_numCong ((M K class)) #"M = K -> bk_num M = bk_num K"
			'(!! mAbsCond y @ !! exeqd z @ !! exeqd n @ !! exeqd v @ aneq1d @ aneq2d ir_eqeq2))
		# Prefix sums: the fold state `<j, o>` steps to `<j + 1, o + F j>`
		(theorem F xi_addNat ((A B class)) #"pNat A -> pNat (pAdd A B)"
			'(casesd pAddNat
				(La1i
					(mpbird
						(Lsyl bNatCong
							(!! iald i @ binthd (ax_mp (Lsyl (!! eex a @ !! eex b @ !! eex c @ mpbid (Lsyl bNatCong (Lsyl anr anll)) (Lsyl bNatCv (Lsyl xi_foldFin anlr))) (bi1i (!! opsBit a b c))) con3) (La1i (mtbir mEmptyBit (notnot1 tru)))))
						(La1i bNatZero)))))
		(def F local xi_sLink ((F class) (u w set) (dummy j m o p set)) wff
			#"E. j E. o E. m E. p ((zOp j o u /\ zOp m p w) /\ (zSucc j m /\ p = pAdd o (x_at F j)))")
		(theorem F xi_sEdge ((F class) (u w set)) #"iterEdge u w (bk_sumStep F) <-> xi_sLink F u w"
			'(!! relationAt s t @ exp @ !! exeqd j @ !! exeqd o @ !! exeqd m @ !! exeqd p @ aneq1d @ aneqd
				(Lsyl opOut anl) (Lsyl opOut anr)))
		(theorem F xi_sEdgeIn ((F class) (v w set) (bound a o b p set))
			#"((zOp a o v /\ zOp b p w) /\ (zSucc a b /\ p = pAdd o (x_at F a))) -> iterEdge v w (bk_sumStep F)"
			'(sylibr xi_sEdge @ Lsyl (!! iex a) @ Lsyl (!! iex o) @ Lsyl (!! iex b) (!! iex p)))
		(theorem F xi_sFunCore ((F class) (x u v j o m p j2 o2 m2 p2 set))
			#"((zOp j o x /\ zOp m p u) /\ (zSucc j m /\ p = pAdd o (x_at F j))) -> ((zOp j2 o2 x /\ zOp m2 p2 v) /\ (zSucc j2 m2 /\ p2 = pAdd o2 (x_at F j2))) -> u =s v"
			(let* ((ji '(sylc opInject (anwl anll) (anwr anll))))
				`(exp
					(sylc opUnique (anwl anlr)
						(mpbird
							(bitrd
								(Lsyl fOpL (sylc zSuccUnique (anwl anrl) (mpbird (Lsyl suL (anld ,ji)) (anwr anrl))))
								(Lsyl fOpR (opsSame (anwl anrr) (anwr anrr) (sylc pAddEq (Lsyl (bi2i mSetEq) (anrd ,ji)) (Lsyl x_atCong (Lsyl (bi2i mSetEq) (anld ,ji)))))))
							(anwr anlr))))))
		(theorem F xi_sFun ((F class)) #"rightUnique (bk_sumStep F)"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i xi_sEdge) @ Lsyl
				(!! eex j @ !! eex o @ !! eex m @ !! eex p @ Lcom12 @ !! eex j2 @ !! eex o2 @ !! eex m2 @
					!! eex p2 @ Lcom12 xi_sFunCore) (bi1i xi_sEdge)))
		(theorem F xi_sVal ((F K class) (bound z e n v o set))
			#"((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v) -> bk_sum F K = o"
			(mm1-proof
				(let*
					((ee '(sylc zEmptyUnique (anwr (Lsyl anl anll)) (anwl (Lsyl anl anll))))
						(zz
							`(sylc opUnique
								(mpbid (bitrd (Lsyl fOpL ,ee) (Lsyl fOpR ,ee)) (anwr (Lsyl anr anll)))
								(anwl (Lsyl anr anll))))
						(nn '(opsSame (anwr (Lsyl anl anlr)) (anwl (Lsyl anr anlr)) (La1i mEqId)))
						(fv `(mpbid (bitrd (Lsyl xi_foldBase ,zz) (Lsyl foldL ,nn)) (anwr (Lsyl anr anlr))))
						(vv
							`(Lmpd (anwl (Lsyl anlr anr))
								(Lmpd ,fv (Lsyl (foldFunction xi_sFun) (anwl (Lsyl anl anlr))))))
						(on `(mpbid (bitrd (Lsyl fOpL ,nn) (Lsyl opOut ,vv)) (anwr (Lsyl anl anr))))
						(oo `(anrd (sylc opInject ,on (anwl (Lsyl anr anr))))))
					(refine
						`(!! iald i
							(syl6bbr mMember
								(ibid (syl5 (bi1i (!! mBeta x (!! exeqd z2 (!! exeqd e2 (!! exeqd n2 (!! exeqd v2 (!! exeqd o2 (aneq2d (aneq2d elemEq))))))))) (Lcom12 (!! eex z2 (!! eex e2 (!! eex n2 (!! eex v2 (!! eex o2 (Lcom12 (exp (mpbid (Lsyl memREq ,oo) (anwr (Lsyl anr anr)))))))))))) (syl6 (bi2i (!! mBeta x (!! exeqd z (!! exeqd e (!! exeqd n (!! exeqd v (!! exeqd o (aneq2d (aneq2d elemEq))))))))) (exp (Lsyl (!! iex z) (Lsyl (!! iex e) (Lsyl (!! iex n) (Lsyl (!! iex v) (Lsyl (!! iex o) (iand (iand (anwl anll) (iand (anwl (Lsyl anr anlr)) (anwl (Lsyl anlr anr)))) (iand (anwl (Lsyl anr anr)) anr))))))))))))))))
		(def F local xi_sReach ((z set) (F class) (n set) (dummy o v set)) wff
			#"E. v E. o ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v)")
		(def F local xi_sReachC ((z set) (F class) (dummy n set)) class #"{n | xi_sReach z F n}")
		(theorem F xi_sReachAt ((z set) (F class) (n set)) #"n ec. xi_sReachC z F <-> xi_sReach z F n"
			'(!! mBeta x @ !! exeqd v @ !! exeqd o @ aneqd (aneq2d foldL) fOpL))
		(theorem F xi_sReachBase ((F class) (z e set) (bound a set))
			#"(zOp e e z /\ zEmpty e) /\ zEmpty a -> xi_sReach z F a"
			(mm1-proof
				(let* ((ze '(anwr (anwr anlr))) (za '(anwr (anwr anr))))
					(refine
						`(!! put v
							(exp
								(!! put o (exp (iand (iand (Lsyl finiteZero (mpbird (Lsyl emptyEq anl) ,ze)) (mpbird (Lsyl foldR anrl) (Lsyl foldZero ,za))) (mpbird (bitrd (Lsyl fOpL (sylc zEmptyUnique ,za ,ze)) (bitrd (Lsyl fOpR anl) (Lsyl opOut anrl))) (anwr (anwr anll))))))))))))
		(def F local xi_sAfter ((z set) (F class) (m o n set) (dummy p w set)) wff
			#"E. w E. p (((finiteNat p /\ foldVal z (bk_sumStep F) m w) /\ zOp m p w) /\ p = pAdd o (x_at F n))")
		(theorem F xi_sNext ((F class) (z set) (bound n m v o set))
			#"zSucc n m -> ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v) -> xi_sAfter z F m o n"
			'(exp @ !! opsUseNat p (Lsyl xi_addNat (Lsyl bNatCv @ anwr anll)) @ !! opsUse w
				(La1i (! orderedPairExists m p w)) @ Lsyl (!! iex w) @ Lsyl (!! iex p) @ iand
				(iand
					(iand (anwl anrl)
						(Lmpd
							(Lsyl xi_sEdgeIn @ iand (iand (anwll @ anwr anr) anr) (iand (anwll anl) (anwl anrr)))
							@ Lmpd (anwll anl) (Lsyl foldSucc @ anwll @ anwr anlr))) anr) (anwl anrr)))
		(theorem F xi_sReachStep ((F class) (z set) (bound a b set))
			#"zSucc a b -> xi_sReach z F a -> xi_sReach z F b"
			'(Lcom12 @ !! eex v @ !! eex o @ Lcom12 @ syl6 (!! eximi w @ !! eximi p anl) xi_sNext))
		(theorem F xi_sInd ((F class) (z e set)) #"(zOp e e z /\ zEmpty e) -> zIndC (xi_sReachC z F)"
			'(iand (!! iald c @ exp @ Lsyl (bi2i xi_sReachAt) xi_sReachBase)
				(La1i @ !! ax_gen a @ !! ax_gen b @ Lcom12 @ syl6 (bi2i xi_sReachAt) @ syl5
					(bi1i xi_sReachAt) xi_sReachStep)))
		(theorem F xi_sExist ((F class) (z e set) (bound n set))
			#"(zOp e e z /\ zEmpty e) -> finiteNat n -> xi_sReach z F n"
			'(syl6 (bi1i xi_sReachAt) @ Lsyl finiteInduction xi_sInd))
		(theorem F xi_sCong ((F K L class)) #"K = L -> bk_sum F K = bk_sum F L"
			'(!! mAbsCond x @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
				aneq2d @ aneq1d @ Teqeqd (La1i mEqId) Lid))
		(theorem F xi_useTwo
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ !! opsElim x @ !! opsElim y @ exp h))
		(theorem F xi_sSuccCore ((F K class) (bound z e n m v o w p set))
			#"(((zEmpty e /\ zOp e e z) /\ (finiteNat n /\ n = K)) /\ ((finiteNat o /\ foldVal z (bk_sumStep F) n v) /\ zOp n o v)) /\ (zSucc n m /\ (((finiteNat p /\ foldVal z (bk_sumStep F) m w) /\ zOp m p w) /\ p = pAdd o (x_at F n))) -> bk_sum F (ms K) = pAdd (bk_sum F K) (x_at F K)"
			'(mEqTrd
				(Lsyl xi_sVal @ iand
					(iand (Lsyl anll anl)
						(iand (sylc finiteStep (Lsyl anl @ Lsyl anlr anl) (anwr anl))
							(opsSucTag (anwr anl) (Lsyl anr @ Lsyl anlr anl)))) (anwr @ Lsyl anl anr)) @
				mEqTrd (anwr anrr) @ sylc pAddEq (opsSym @ Lsyl xi_sVal anl)
				(Lsyl x_atCong @ Lsyl anr @ Lsyl anlr anl)))
		(theorem F xi_sumZero ((F class)) #"bk_sum F mz = mz"
			(mm1-proof
				(let*
					((vz '(mpbid (Lsyl foldZeroEq anlr) (Lsyl anlr anr)))
						(oe `(anrd (sylc opInject (mpbid (Lsyl opOut ,vz) (Lsyl anr anr)) anllr))))
					(refine
						`(!! eex e
							(!! opsUse z (La1i (! orderedPairExists e e z))
								(!! opsUseZero n (!! xi_useTwo v o (sylc xi_sExist (iand anlr anll) (Lsyl finiteZero anr)) (mEqTrd (Lsyl xi_sVal (iand (iand (iand an3l anllr) (iand (Lsyl finiteZero anlr) (Lsyl mZeroBridge anlr))) anr)) (Lsyl mZeroBridge (mpbird (Lsyl emptyEq ,oe) an3l))))))
							emptySet)))))
		(theorem F xi_sumSucc ((F N class)) #"pNat N -> bk_sum F (ms N) = pAdd (bk_sum F N) (x_at F N)"
			'(!! opsUseNat n Lid @ !! opsUseZero e @ !! opsUse z (La1i (! orderedPairExists e e z)) @ !!
				xi_useTwo v o (sylc xi_sExist (iand anr anlr) (anwll anrl)) @ ! opsUseSucc n m _ _ @ !!
				xi_useTwo w p (sylc xi_sNext anr anlr) @ Lsyl xi_sSuccCore @ iand
				(iand (iand (iand an4lr an3lr) an5lr) anllr) (iand anlr anr)))
		# `pThe` of a class with exactly one natural element, given its renaming `hs`
		(theorem F xi_the ((bound n y set) (P (wff n)) (Q (wff y)) (A class) (hs #"n =s y -> (P <-> Q)"))
			#"pNat A -> A. y (finiteNat y -> (Q <-> y = A)) -> pThe (pAb n P) = A"
			'(exp @ sylc (!! pTheid aux1) anl @ Lsyl
				(alimi @ exp @ bitrd (Lsyl (syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin hs)) bian1) anr) @
					bitrd (Lmpd anr anl) (bicomd (Lsyl bSingleAt anr))) anr))
		# The value of a relation with one value at `i`
		(theorem F xi_xatSet ((R V class) (i set) (bound c e set))
			#"E. e e = V -> A. c (bytes_at R i c <-> c = V) -> x_at R i = V"
			(mm1-proof
				(let*
					((gc '(!! get c (bi1d (bieqd edgeR (Lsyl Teqeq1 (bi2i mSetEq))))))
						(dv '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl (Lsyl anl anr)))))
					(refine
						`(!! eex e
							(exp
								(!! iald k (bitrd (La1i x_atEdge) (ibid (Lcom12 (!! eex d (Lcom12 (exp (mpbid (Lsyl (!! eal k) (mpbid (Lsyl ,gc (Lsyl anr anl)) (Lsyl anl anr))) (mpbird (La1i mMember) (Lsyl anr anr))))))) (exp (!! put d (exp (iand (mpbird (Lsyl ,gc (Lsyl anr (Lsyl anl anr))) ,dv) (mpbid (La1i mMember) (mpbird (Lsyl (!! eal k) ,dv) (Lsyl anr anr))))))))))))))))
		# Congruences of the definitions in each argument
		(define xic-tab (xic-lemma xic-tab 'x_at mm1-undef 'x_atCong))
		(define xic-tab (xic-lemma xic-tab 'bk_sum mm1-undef 'xi_sCong))
		(define xic-tab (xic-lemma xic-tab 'bk_num 'xi_numCong))
		(define xic-tab (xic-lemma xic-tab 'wr_le64 'wrCode_le64Cong))
		(define xic-tab (xic-lemma xic-tab 'wr_lo 'wrCode_loCong))
		(define xic-tab (xic-lemma xic-tab 'wr_hi 'wrCode_hiCong))
		(theorem F xi_k_ir_pair_0 ((B Xc Yc class)) #"Xc = Yc -> ir_pair Xc B = ir_pair Yc B"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'ir_pair 0))))
		(theorem F xi_k_ir_pair_1 ((A Xc Yc class)) #"Xc = Yc -> ir_pair A Xc = ir_pair A Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'ir_pair 1))))
		(define xic-tab (xic-lemma xic-tab 'ir_pair 'xi_k_ir_pair_0 'xi_k_ir_pair_1))
		(theorem F xi_k_pThe_0 ((Xc Yc class)) #"Xc = Yc -> pThe Xc = pThe Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'pThe 0))))
		(define xic-tab (xic-lemma xic-tab 'pThe 'xi_k_pThe_0))
		(theorem F xi_k_bytes_one_0 ((Xc Yc class)) #"Xc = Yc -> bytes_one Xc = bytes_one Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bytes_one 0))))
		(define xic-tab (xic-lemma xic-tab 'bytes_one 'xi_k_bytes_one_0))
		(theorem F xi_k_bytes_cat_0 ((N B Xc Yc class)) #"Xc = Yc -> bytes_cat Xc N B = bytes_cat Yc N B"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xic-cong xic-tab 'bytes_cat 0))))
		(theorem F xi_k_bytes_cat_1 ((A B Xc Yc class)) #"Xc = Yc -> bytes_cat A Xc B = bytes_cat A Yc B"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bytes_cat 1))))
		(theorem F xi_k_bytes_cat_2 ((A N Xc Yc class)) #"Xc = Yc -> bytes_cat A N Xc = bytes_cat A N Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xic-cong xic-tab 'bytes_cat 2))))
		(define xic-tab (xic-lemma xic-tab 'bytes_cat 'xi_k_bytes_cat_0 'xi_k_bytes_cat_1 'xi_k_bytes_cat_2))
		(theorem F xi_k_foldVal_1 ((Xc Yc class) (z n v set))
			#"Xc = Yc -> (foldVal z Xc n v <-> foldVal z Yc n v)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'foldVal 1))))
		(define xic-tab (xic-lemma xic-tab 'foldVal mm1-undef 'xi_k_foldVal_1 mm1-undef mm1-undef))
		(theorem F xi_k_bk_sum_0 ((N Xc Yc class)) #"Xc = Yc -> bk_sum Xc N = bk_sum Yc N"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
					(xic-cong xic-tab 'bk_sum 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_sum 'xi_k_bk_sum_0 'xi_sCong))
		(theorem F xi_k_bk_drop_0 ((J Xc Yc class) (l set)) #"Xc = Yc -> (bk_drop Xc J l <-> bk_drop Yc J l)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'bk_drop 0))))
		(theorem F xi_k_bk_drop_1 ((L Xc Yc class) (l set)) #"Xc = Yc -> (bk_drop L Xc l <-> bk_drop L Yc l)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'bk_drop 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_drop 'xi_k_bk_drop_0 'xi_k_bk_drop_1 mm1-undef))
		(theorem F xi_k_bk_nth_0 ((J X Xc Yc class)) #"Xc = Yc -> (bk_nth Xc J X <-> bk_nth Yc J X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_nth 0))))
		(theorem F xi_k_bk_nth_1 ((L X Xc Yc class)) #"Xc = Yc -> (bk_nth L Xc X <-> bk_nth L Yc X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_nth 1))))
		(theorem F xi_k_bk_nth_2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_nth L J Xc <-> bk_nth L J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_nth 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_nth 'xi_k_bk_nth_0 'xi_k_bk_nth_1 'xi_k_bk_nth_2))
		(theorem F xi_k_bk_at_0 ((J Xc Yc class)) #"Xc = Yc -> bk_at Xc J = bk_at Yc J"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_at 0))))
		(theorem F xi_k_bk_at_1 ((L Xc Yc class)) #"Xc = Yc -> bk_at L Xc = bk_at L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_at 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_at 'xi_k_bk_at_0 'xi_k_bk_at_1))
		(theorem F xi_k_bk_fst_0 ((Xc Yc class)) #"Xc = Yc -> bk_fst Xc = bk_fst Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xic-cong xic-tab 'bk_fst 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_fst 'xi_k_bk_fst_0))
		(theorem F xi_k_bk_snd_0 ((Xc Yc class)) #"Xc = Yc -> bk_snd Xc = bk_snd Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xic-cong xic-tab 'bk_snd 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_snd 'xi_k_bk_snd_0))
		(theorem F xi_k_bk_len_0 ((Xc Yc class)) #"Xc = Yc -> bk_len Xc = bk_len Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'bk_len 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_len 'xi_k_bk_len_0))
		(theorem F xi_k_bk_bv_1 ((L Xc Yc class)) #"Xc = Yc -> bk_bv L Xc = bk_bv L Yc"
			(mm1-proof (xic-cong xic-tab 'bk_bv 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_bv mm1-undef 'xi_k_bk_bv_1))
		(theorem F xi_k_bk_sig_1 ((L Xc Yc class)) #"Xc = Yc -> bk_sig L Xc = bk_sig L Yc"
			(mm1-proof (xic-cong xic-tab 'bk_sig 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_sig mm1-undef 'xi_k_bk_sig_1))
		(theorem F xi_k_bk_body_1 ((L Xc Yc class)) #"Xc = Yc -> bk_body L Xc = bk_body L Yc"
			(mm1-proof (xic-cong xic-tab 'bk_body 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_body mm1-undef 'xi_k_bk_body_1))
		(theorem F xi_k_bk_k_1 ((L Xc Yc class)) #"Xc = Yc -> bk_k L Xc = bk_k L Yc"
			(mm1-proof (xic-cong xic-tab 'bk_k 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_k mm1-undef 'xi_k_bk_k_1))
		(theorem F xi_k_bk_node_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_node L Xc M T = bk_node L Yc M T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'bk_node 1))))
		(theorem F xi_k_bk_node_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_node L J Xc T = bk_node L J Yc T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'bk_node 2))))
		(theorem F xi_k_bk_node_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_node L J M Xc = bk_node L J M Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'bk_node 3))))
		(define xic-tab (xic-lemma xic-tab 'bk_node mm1-undef 'xi_k_bk_node_1 'xi_k_bk_node_2 'xi_k_bk_node_3))
		(theorem F xi_k_bk_isOp_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isOp Xc <-> bk_isOp Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_isOp 0))))
		(theorem F xi_k_bk_isEff_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isEff Xc <-> bk_isEff Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_isEff 0))))
		(theorem F xi_k_bk_isBr_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isBr Xc <-> bk_isBr Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_isBr 0))))
		(theorem F xi_k_bk_isEnd_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isEnd Xc <-> bk_isEnd Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'bk_isEnd 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_isOp 'xi_k_bk_isOp_0))
		(define xic-tab (xic-lemma xic-tab 'bk_isEff 'xi_k_bk_isEff_0))
		(define xic-tab (xic-lemma xic-tab 'bk_isBr 'xi_k_bk_isBr_0))
		(define xic-tab (xic-lemma xic-tab 'bk_isEnd 'xi_k_bk_isEnd_0))
		(theorem F xi_k_bk_op1_0 ((Xc Yc class)) #"Xc = Yc -> bk_op1 Xc = bk_op1 Yc"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_op1 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_op1 'xi_k_bk_op1_0))
		(theorem F xi_k_bk_size_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_size L Xc M T = bk_size L Yc M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (xic-cong xic-tab 'bk_size 1))))
		(theorem F xi_k_bk_size_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_size L J Xc T = bk_size L J Yc T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (xic-cong xic-tab 'bk_size 2))))
		(theorem F xi_k_bk_size_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_size L J M Xc = bk_size L J M Yc"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (xic-cong xic-tab 'bk_size 3))))
		(define xic-tab (xic-lemma xic-tab 'bk_size mm1-undef 'xi_k_bk_size_1 'xi_k_bk_size_2 'xi_k_bk_size_3))
		(theorem F xi_k_bk_szG_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_szG L Xc M = bk_szG L Yc M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_szG 1))))
		(theorem F xi_k_bk_szG_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_szG L J Xc = bk_szG L J Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_szG 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_szG mm1-undef 'xi_k_bk_szG_1 'xi_k_bk_szG_2))
		(theorem F xi_k_bk_ns_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_ns L Xc M T = bk_ns L Yc M T"
			(mm1-proof (xic-cong xic-tab 'bk_ns 1)))
		(theorem F xi_k_bk_ns_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_ns L J Xc T = bk_ns L J Yc T"
			(mm1-proof (xic-cong xic-tab 'bk_ns 2)))
		(theorem F xi_k_bk_ns_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_ns L J M Xc = bk_ns L J M Yc"
			(mm1-proof (xic-cong xic-tab 'bk_ns 3)))
		(define xic-tab (xic-lemma xic-tab 'bk_ns mm1-undef 'xi_k_bk_ns_1 'xi_k_bk_ns_2 'xi_k_bk_ns_3))
		(theorem F xi_k_bk_glen_1 ((L M G Xc Yc class)) #"Xc = Yc -> (bk_glen L Xc M G <-> bk_glen L Yc M G)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_glen 1))))
		(theorem F xi_k_bk_glen_2 ((L J G Xc Yc class)) #"Xc = Yc -> (bk_glen L J Xc G <-> bk_glen L J Yc G)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_glen 2))))
		(theorem F xi_k_bk_glen_3 ((L J M Xc Yc class)) #"Xc = Yc -> (bk_glen L J M Xc <-> bk_glen L J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xic-cong xic-tab 'bk_glen 3))))
		(define xic-tab (xic-lemma xic-tab 'bk_glen mm1-undef 'xi_k_bk_glen_1 'xi_k_bk_glen_2 'xi_k_bk_glen_3))
		(theorem F xi_k_bk_gl_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_gl L Xc M = bk_gl L Yc M"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_gl 1))))
		(theorem F xi_k_bk_gl_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_gl L J Xc = bk_gl L J Yc"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_gl 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_gl mm1-undef 'xi_k_bk_gl_1 'xi_k_bk_gl_2))
		(theorem F xi_k_bk_gsz_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_gsz L Xc M = bk_gsz L Yc M"
			(mm1-proof (xic-cong xic-tab 'bk_gsz 1)))
		(theorem F xi_k_bk_gsz_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_gsz L J Xc = bk_gsz L J Yc"
			(mm1-proof (xic-cong xic-tab 'bk_gsz 2)))
		(define xic-tab (xic-lemma xic-tab 'bk_gsz mm1-undef 'xi_k_bk_gsz_1 'xi_k_bk_gsz_2))
		(theorem F xi_k_bk_gszG_1 ((L Xc Yc class)) #"Xc = Yc -> bk_gszG L Xc = bk_gszG L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_gszG 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_gszG mm1-undef 'xi_k_bk_gszG_1))
		(theorem F xi_k_bk_chain_1 ((L N Xc Yc class)) #"Xc = Yc -> (bk_chain L Xc N <-> bk_chain L Yc N)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_chain 1))))
		(theorem F xi_k_bk_chain_2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_chain L J Xc <-> bk_chain L J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_chain 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_chain mm1-undef 'xi_k_bk_chain_1 'xi_k_bk_chain_2))
		(theorem F xi_k_bk_n_1 ((L Xc Yc class)) #"Xc = Yc -> bk_n L Xc = bk_n L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_n 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_n mm1-undef 'xi_k_bk_n_1))
		(theorem F xi_k_bk_gs_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_gs L Xc M = bk_gs L Yc M"
			(mm1-proof (xic-cong xic-tab 'bk_gs 1)))
		(theorem F xi_k_bk_gs_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_gs L J Xc = bk_gs L J Yc"
			(mm1-proof (xic-cong xic-tab 'bk_gs 2)))
		(define xic-tab (xic-lemma xic-tab 'bk_gs mm1-undef 'xi_k_bk_gs_1 'xi_k_bk_gs_2))
		(theorem F xi_k_bk_sopG_1 ((L Xc Yc class)) #"Xc = Yc -> bk_sopG L Xc = bk_sopG L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_sopG 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_sopG mm1-undef 'xi_k_bk_sopG_1))
		(theorem F xi_k_bk_topG_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_topG L Xc M = bk_topG L Yc M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_topG 1))))
		(theorem F xi_k_bk_topG_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_topG L J Xc = bk_topG L J Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_topG 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_topG mm1-undef 'xi_k_bk_topG_1 'xi_k_bk_topG_2))
		(theorem F xi_k_bk_en_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_en L Xc M T = bk_en L Yc M T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bk_en 1))))
		(theorem F xi_k_bk_en_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_en L J Xc T = bk_en L J Yc T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bk_en 2))))
		(theorem F xi_k_bk_en_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_en L J M Xc = bk_en L J M Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xic-cong xic-tab 'bk_en 3))))
		(define xic-tab (xic-lemma xic-tab 'bk_en mm1-undef 'xi_k_bk_en_1 'xi_k_bk_en_2 'xi_k_bk_en_3))
		(theorem F xi_k_bk_bsz_1 ((L Xc Yc class)) #"Xc = Yc -> bk_bsz L Xc = bk_bsz L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_bsz 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_bsz mm1-undef 'xi_k_bk_bsz_1))
		(theorem F xi_k_bk_bs_1 ((L Xc Yc class)) #"Xc = Yc -> bk_bs L Xc = bk_bs L Yc"
			(mm1-proof (xic-cong xic-tab 'bk_bs 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_bs mm1-undef 'xi_k_bk_bs_1))
		(theorem F xi_k_bk_idx_1 ((L M T Q Xc Yc class)) #"Xc = Yc -> bk_idx L Xc M T Q = bk_idx L Yc M T Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xic-cong xic-tab 'bk_idx 1))))
		(theorem F xi_k_bk_idx_2 ((L J T Q Xc Yc class)) #"Xc = Yc -> bk_idx L J Xc T Q = bk_idx L J Yc T Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xic-cong xic-tab 'bk_idx 2))))
		(theorem F xi_k_bk_idx_3 ((L J M Q Xc Yc class)) #"Xc = Yc -> bk_idx L J M Xc Q = bk_idx L J M Yc Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xic-cong xic-tab 'bk_idx 3))))
		(theorem F xi_k_bk_idx_4 ((L J M T Xc Yc class)) #"Xc = Yc -> bk_idx L J M T Xc = bk_idx L J M T Yc"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xic-cong xic-tab 'bk_idx 4))))
		(define xic-tab
			(xic-lemma xic-tab 'bk_idx mm1-undef 'xi_k_bk_idx_1 'xi_k_bk_idx_2 'xi_k_bk_idx_3 'xi_k_bk_idx_4))
		(theorem F xi_k_bk_ca_1 ((L Xc Yc class)) #"Xc = Yc -> bk_ca L Xc = bk_ca L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bk_ca 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_ca mm1-undef 'xi_k_bk_ca_1))
		(theorem F xi_k_bk_xa_1 ((L X Xc Yc class)) #"Xc = Yc -> bk_xa L Xc X = bk_xa L Yc X"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'bk_xa 1))))
		(theorem F xi_k_bk_xa_2 ((L N Xc Yc class)) #"Xc = Yc -> bk_xa L N Xc = bk_xa L N Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'bk_xa 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_xa mm1-undef 'xi_k_bk_xa_1 'xi_k_bk_xa_2))
		(theorem F xi_k_bk_addr_0 ((Xc Yc class)) #"Xc = Yc -> bk_addr Xc = bk_addr Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bk_addr 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_addr 'xi_k_bk_addr_0))
		(theorem F xi_k_bk_eLd_0 ((A Xc Yc class)) #"Xc = Yc -> bk_eLd Xc A = bk_eLd Yc A"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bk_eLd 0))))
		(theorem F xi_k_bk_eLd_1 ((G Xc Yc class)) #"Xc = Yc -> bk_eLd G Xc = bk_eLd G Yc"
			(mm1-proof (xic-cong xic-tab 'bk_eLd 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_eLd 'xi_k_bk_eLd_0 'xi_k_bk_eLd_1))
		(theorem F xi_k_bk_eSt_0 ((A Xc Yc class)) #"Xc = Yc -> bk_eSt Xc A = bk_eSt Yc A"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bk_eSt 0))))
		(theorem F xi_k_bk_eSt_1 ((G Xc Yc class)) #"Xc = Yc -> bk_eSt G Xc = bk_eSt G Yc"
			(mm1-proof (xic-cong xic-tab 'bk_eSt 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_eSt 'xi_k_bk_eSt_0 'xi_k_bk_eSt_1))
		(theorem F xi_k_bk_eMovI_0 ((X Xc Yc class)) #"Xc = Yc -> bk_eMovI Xc X = bk_eMovI Yc X"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47)
					(xic-cong xic-tab 'bk_eMovI 0))))
		(theorem F xi_k_bk_eMovI_1 ((G Xc Yc class)) #"Xc = Yc -> bk_eMovI G Xc = bk_eMovI G Yc"
			(mm1-proof (xic-cong xic-tab 'bk_eMovI 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_eMovI 'xi_k_bk_eMovI_0 'xi_k_bk_eMovI_1))
		(theorem F xi_k_bk_eShr_0 ((Xc Yc class)) #"Xc = Yc -> bk_eShr Xc = bk_eShr Yc"
			(mm1-proof (xic-cong xic-tab 'bk_eShr 0)))
		(define xic-tab (xic-lemma xic-tab 'bk_eShr 'xi_k_bk_eShr_0))
		(theorem F xi_k_bk_cv_1 ((L Xc Yc class)) #"Xc = Yc -> bk_cv L Xc = bk_cv L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_cv 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_cv mm1-undef 'xi_k_bk_cv_1))
		(theorem F xi_k_bk_tix_1 ((D Xc Yc class)) #"Xc = Yc -> bk_tix D Xc = bk_tix D Yc"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_tix 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_tix mm1-undef 'xi_k_bk_tix_1))
		(theorem F xi_k_bk_ta_2 ((L D Xc Yc class)) #"Xc = Yc -> bk_ta L D Xc = bk_ta L D Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xic-cong xic-tab 'bk_ta 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_ta mm1-undef mm1-undef 'xi_k_bk_ta_2))
		(theorem F xi_k_bk_mcode_2 ((L D X Y Q E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D Xc X Y Q E <-> bk_mcode L D Yc X Y Q E)"
			(mm1-proof (xic-cong xic-tab 'bk_mcode 2)))
		(theorem F xi_k_bk_mcode_5 ((L D N X Y E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D N X Y Xc E <-> bk_mcode L D N X Y Yc E)"
			(mm1-proof (xic-cong xic-tab 'bk_mcode 5)))
		(define xic-tab
			(xic-lemma xic-tab 'bk_mcode mm1-undef mm1-undef 'xi_k_bk_mcode_2 mm1-undef mm1-undef 'xi_k_bk_mcode_5
				mm1-undef))
		(theorem F xi_k_bk_jcode_1 ((L A Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L Xc A Q E <-> bk_jcode L Yc A Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (xic-cong xic-tab 'bk_jcode 1))))
		(theorem F xi_k_bk_jcode_3 ((L N A E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L N A Xc E <-> bk_jcode L N A Yc E)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_jcode 3))))
		(define xic-tab (xic-lemma xic-tab 'bk_jcode mm1-undef 'xi_k_bk_jcode_1 mm1-undef 'xi_k_bk_jcode_3 mm1-undef))
		(theorem F xi_k_bk_ins_2 ((L D M T Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D Xc M T Q E <-> bk_ins L D Yc M T Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xic-cong xic-tab 'bk_ins 2))))
		(theorem F xi_k_bk_ins_3 ((L D J T Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D J Xc T Q E <-> bk_ins L D J Yc T Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xic-cong xic-tab 'bk_ins 3))))
		(theorem F xi_k_bk_ins_4 ((L D J M Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D J M Xc Q E <-> bk_ins L D J M Yc Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xic-cong xic-tab 'bk_ins 4))))
		(theorem F xi_k_bk_ins_5 ((L D J M T E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D J M T Xc E <-> bk_ins L D J M T Yc E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xic-cong xic-tab 'bk_ins 5))))
		(define xic-tab
			(xic-lemma xic-tab 'bk_ins mm1-undef mm1-undef 'xi_k_bk_ins_2 'xi_k_bk_ins_3 'xi_k_bk_ins_4
				'xi_k_bk_ins_5 mm1-undef))
		# Graphs `relationClass t s (s = F t)` at a numeral: `(xi-gat F)` proves `x_at G N = V` from `pNat N`, `pNat V`, `F N = V`
		(define (xi-gat f)
			(mm1-lazy
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call f '(cv t)) (lambda (%v77) (xic-c xic-tab %v77 '((t (Lsyl (bi2i mSetEq) anl)))))) (lambda (%v78) (tac-return (list 'Teqeqd '(Lsyl (bi2i mSetEq) anr) %v78)))) (lambda (%v79) (tac-return (list 'exp %v79)))) (lambda (%v80) (tac-return (list '!! 'relationAt 't 's %v80)))) (lambda (%v81) (tac-return (list 'La1i %v81)))) (lambda (%v85) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call f '(cv m)) (lambda (%v82) (xic-c xic-tab %v82 '((m (Lsyl anr anr)))))) (lambda (%v83) (tac-return (list 'mEqTrd %v83 '(La1i h))))) (lambda (%v84) (tac-return (list 'Teqeqd 'sem_ceqidd %v84)))) (lambda (%v86) (tac-return (list 'bitrd %v85 %v86)))))) (lambda (%v87) (tac-return (list '!! 'iald 'c %v87)))) (lambda (%v88) (tac-return (list 'sylc 'xi_xatSet '(La1i (xi_natSet nv)) %v88))))
								(lambda (%v89) (tac-return (list 'mEqTrd '(Lsyl x_atCong (opsSym (Lsyl anr anr))) %v89))))
							(lambda (%v90) (tac-return (list '!! 'opsUseNat 'm '(La1i nn) %v90))))
						(lambda (%v91) (tac-return (list 'ax_mp 'tru %v91)))))))
		(theorem F xi_gSop
			((L J N V class) (nn #"pNat N") (nv #"pNat V") (h #"bk_op1 (bk_node L J N mz) = V"))
			#"x_at (bk_sopG L J) N = V"
			(mm1-proof (xi-gat (lambda (x) (list 'bk_op1 (list 'bk_node 'L 'J x '(mz)))))))
		(theorem F xi_gTop
			((L J M N V class) (nn #"pNat N") (nv #"pNat V") (h #"bk_op1 (bk_node L J M N) = V"))
			#"x_at (bk_topG L J M) N = V"
			(mm1-proof (xi-gat (lambda (x) (list 'bk_op1 (list 'bk_node 'L 'J 'M x))))))
		(theorem F xi_gSz ((L J M N V class) (nn #"pNat N") (nv #"pNat V") (h #"bk_size L J M N = V"))
			#"x_at (bk_szG L J M) N = V"
			(mm1-proof (xi-gat (lambda (x) (list 'bk_size 'L 'J 'M x)))))
		(theorem F xi_gGsz ((L J N V class) (nn #"pNat N") (nv #"pNat V") (h #"bk_gsz L J N = V"))
			#"x_at (bk_gszG L J) N = V"
			(mm1-proof (xi-gat (lambda (x) (list 'bk_gsz 'L 'J x)))))
		(theorem F xi_gBsz ((L N V class) (nn #"pNat N") (nv #"pNat V") (h #"bk_bsz L N = V"))
			#"x_at (bk_bszG L) N = V"
			(mm1-proof (xi-gat (lambda (x) (list 'bk_bsz 'L x)))))
		# One prefix-sum step at numerals
		(theorem F xi_sumS
			((F N N2 P S Q class) (n #"pNat N") (e #"ms N = N2") (hp #"bk_sum F N = P") (hs #"x_at F N = S")
				(q #"pAdd P S = Q"))
			#"bk_sum F N2 = Q"
			'(Teqtr (Teqcom (xi_sCong e)) @ Teqtr (xi_sumSucc n) @ Teqtr (pAddEq hp hs) q))
		# Lists given as `ir_pair` chains: the drops, entries and lengths
		(theorem F xi_ex1 ((P class) (l set) (bound m x set))
			#"ir_isSet P -> (E. m (m = P /\ E. x zOp x l m) <-> E. x P = ir_pair x l)"
			'(ibid
				(La1i @ !! eex m @ imp @ !! eximd x @ exp @ mEqTrd (opsSym anl) (Lsyl (bi1i ir_pairOp) anr))
				(exp @ Lmpd anl @ !! eximd m @ exp @ iand anr @ Lmpd (anwl anr) @ Lsyl exim @ Lsyl
					(!! iald x @ exp @ Lsyl (bi2i ir_pairOp) @ mEqTrd anl anr) anr)))
		(theorem F xi_ex2 ((Y T class) (l set) (bound x set))
			#"ir_isSet Y -> ir_isSet T -> (E. x ir_pair Y T = ir_pair x l <-> l = T)"
			'(exp @ ibid
				(Lcom12 @ !! eex x @ Lcom12 @ exp @ Lsyl anr @ Lmpd (Lsyl ir_eqcom anr)
					(sylc ir_pairInjR (Lsyl anl anl) (Lsyl anr anl)))
				(exp @ Lmpd (Lsyl anl anl) @ !! eximd x @ exp @ sylc ir_pairEq (Lsyl ir_eqcom anr)
					(Lsyl ir_eqcom (anwl anr)))))
		(theorem F xi_drop0 ((L class) (bound l set)) #"A. l (bk_drop L mz l <-> l = L)"
			'(!! ax_gen l xi_dropZero))
		(theorem F xi_dropS
			((L N N2 Y T class) (bound l m set) (n #"pNat N") (e #"ms N = N2") (y #"ir_isSet Y")
				(t #"ir_isSet T") (h #"A. m (bk_drop L N m <-> m = ir_pair Y T)"))
			#"A. l (bk_drop L N2 l <-> l = T)"
			'(!! ax_gen l @ bitr3 (xi_dropCongJ e) @ bitr (!! xi_dropSucc m x n) @ bitr
				(exeqi @ aneq1i @ ax_mp h eal) @ bitr (xi_ex1 (ir_pairIsSet y t)) (xi_ex2 y t)))
		(theorem F xi_nth
			((L N Y T class) (bound l set) (h #"A. l (bk_drop L N l <-> l = ir_pair Y T)") (y #"ir_isSet Y")
				(t #"ir_isSet T"))
			#"bk_nth L N Y"
			'(ax_mp (ir_pairIsSet y t) @ eximi @ Lmpd (La1i t) @ !! eximd r @ exp @ Lmpd (La1i y) @ !!
				eximd x @ exp @ iand (iand (mpbird (La1i (ax_mp h eal)) anll) anr)
				(Lsyl (bi2i ir_pairOp) @ mEqTrd anll @ sylc ir_pairEq (Lsyl ir_eqcom anr)
					(Lsyl ir_eqcom anlr))))
		(theorem F xi_at
			((L N Y T class) (bound l set) (h #"A. l (bk_drop L N l <-> l = ir_pair Y T)") (y #"ir_isSet Y")
				(t #"ir_isSet T"))
			#"bk_at L N = Y"
			'(ax_mp y @ !! eex x @ mEqTrd (Lsyl xi_nthAt @ mpbird xi_nthCongX @ La1i @ xi_nth h y t) Lid))
		(theorem F xi_list ((L N class) (bound l set) (n #"pNat N") (h #"A. l (bk_drop L N l <-> l = cz)"))
			#"bk_list L N"
			'(iani n @ ax_mp ir_czIsSet @ eximi @ iand (mpbird (La1i (ax_mp h eal)) Lid)
				(Lsyl (bi2i ir_emptyCz) Lid)))
		(theorem F xi_len ((L N class) (bound l set) (n #"pNat N") (h #"A. l (bk_drop L N l <-> l = cz)"))
			#"bk_len L = N"
			'(xi_listLen (xi_list n h)))
		# Node steps: the spine `bk_sx` follows operations, effects and else-arms, `bk_tx` operations, effects and then-arms
		(theorem F xi_fOO ((x f a u f2 a2 v set)) #"x = ir_op f a u -> x = ir_op f2 a2 v -> u =s v"
			'(exp @ Lsyl eqcom @ Lsyl anr @ Lsyl sem_injO @ sylc ir_eqtr3 anl anr))
		(theorem F xi_fEE ((x f a u f2 a2 v set)) #"x = ir_eff f a u -> x = ir_eff f2 a2 v -> u =s v"
			'(exp @ Lsyl eqcom @ Lsyl anr @ Lsyl sem_injE @ sylc ir_eqtr3 anl anr))
		(theorem F xi_fBB3 ((x f a u f2 a2 v set)) #"x = ir_br f a u -> x = ir_br f2 a2 v -> u =s v"
			'(exp @ Lsyl eqcom @ Lsyl anr @ Lsyl sem_injB @ sylc ir_eqtr3 anl anr))
		(theorem F xi_fBB2 ((x f u c f2 v c2 set)) #"x = ir_br f u c -> x = ir_br f2 v c2 -> u =s v"
			'(exp @ Lsyl eqcom @ Lsyl anr @ Lsyl anl @ Lsyl sem_injB @ sylc ir_eqtr3 anl anr))
		(theorem F xi_fOE ((x f a u f2 a2 v set) (P wff)) #"x = ir_op f a u -> x = ir_eff f2 a2 v -> P"
			'(exp @ sylc absurd (La1i sem_neOE) (sylc ir_eqtr3 anl anr)))
		(theorem F xi_fEO ((x f a u f2 a2 v set) (P wff)) #"x = ir_eff f a u -> x = ir_op f2 a2 v -> P"
			'(exp @ sylc absurd (La1i (mt ir_eqcom sem_neOE)) (sylc ir_eqtr3 anl anr)))
		(theorem F xi_fOB ((x f a u f2 a2 v set) (P wff)) #"x = ir_op f a u -> x = ir_br f2 a2 v -> P"
			'(exp @ sylc absurd (La1i sem_neOB) (sylc ir_eqtr3 anl anr)))
		(theorem F xi_fBO ((x f a u f2 a2 v set) (P wff)) #"x = ir_br f a u -> x = ir_op f2 a2 v -> P"
			'(exp @ sylc absurd (La1i (mt ir_eqcom sem_neOB)) (sylc ir_eqtr3 anl anr)))
		(theorem F xi_fEB ((x f a u f2 a2 v set) (P wff)) #"x = ir_eff f a u -> x = ir_br f2 a2 v -> P"
			'(exp @ sylc absurd (La1i sem_neEB) (sylc ir_eqtr3 anl anr)))
		(theorem F xi_fBE ((x f a u f2 a2 v set) (P wff)) #"x = ir_br f a u -> x = ir_eff f2 a2 v -> P"
			'(exp @ sylc absurd (La1i (mt ir_eqcom sem_neEB)) (sylc ir_eqtr3 anl anr)))
		# Case split of two `bk_sx` / `bk_tx` edges out of `x`
		(define (xi-or2 p q) (list 'ax_mp 'tru (list 'eord (list 'La1i p) (list 'La1i q))))
		(define (xi-fn oo oe ob eo ee eb bo be bb)
			(xi-or2
				(list '!! 'eex 'f
					(list '!! 'eex 'a
						(xi-or2
							(list 'Lcom12
								(xi-or2 (list '!! 'eex 'f2 (list '!! 'eex 'a2 (xi-or2 (list 'Lcom12 oo) (list 'Lcom12 oe)))) (list '!! 'eex 'i2 (list '!! 'eex 'b2 (list 'Lcom12 ob)))))
							(list 'Lcom12
								(xi-or2 (list '!! 'eex 'f2 (list '!! 'eex 'a2 (xi-or2 (list 'Lcom12 eo) (list 'Lcom12 ee)))) (list '!! 'eex 'i2 (list '!! 'eex 'b2 (list 'Lcom12 eb))))))))
				(list '!! 'eex 'i
					(list '!! 'eex 'b
						(list 'Lcom12
							(xi-or2
								(list '!! 'eex 'f2 (list '!! 'eex 'a2 (xi-or2 (list 'Lcom12 bo) (list 'Lcom12 be))))
								(list '!! 'eex 'i2 (list '!! 'eex 'b2 (list 'Lcom12 bb)))))))))
		(theorem F xi_sxCore ((x u v set) (bound f a i b f2 a2 i2 b2 set))
			#"(E. f E. a (x = ir_op f a u \/ x = ir_eff f a u) \/ E. i E. b x = ir_br i b u) -> (E. f2 E. a2 (x = ir_op f2 a2 v \/ x = ir_eff f2 a2 v) \/ E. i2 E. b2 x = ir_br i2 b2 v) -> u =s v"
			(xi-fn 'xi_fOO 'xi_fOE 'xi_fOB 'xi_fEO 'xi_fEE 'xi_fEB 'xi_fBO 'xi_fBE 'xi_fBB3))
		(theorem F xi_txCore ((x u v set) (bound f a i b f2 a2 i2 b2 set))
			#"(E. f E. a (x = ir_op f a u \/ x = ir_eff f a u) \/ E. i E. b x = ir_br i u b) -> (E. f2 E. a2 (x = ir_op f2 a2 v \/ x = ir_eff f2 a2 v) \/ E. i2 E. b2 x = ir_br i2 v b2) -> u =s v"
			(xi-fn 'xi_fOO 'xi_fOE 'xi_fOB 'xi_fEO 'xi_fEE 'xi_fEB 'xi_fBO 'xi_fBE 'xi_fBB2))
		(theorem F xi_sxAt ((x y set) (bound f a i b set))
			#"iterEdge x y bk_sx <-> E. f E. a (x = ir_op f a y \/ x = ir_eff f a y) \/ E. i E. b x = ir_br i b y"
			(mm1-proof
				(tac-bind
					(tac-bind
						(xic-w xic-tab
							'(or (wex f (wex a (or (wceq (cv u) (ir_op (cv f) (cv a) (cv v))) (wceq (cv u) (ir_eff (cv f) (cv a) (cv v)))))) (wex i (wex b (wceq (cv u) (ir_br (cv i) (cv b) (cv v))))))
							'((u (Lsyl (bi2i mSetEq) anl)) (v (Lsyl (bi2i mSetEq) anr))))
						(lambda (%v93) (tac-return (list 'exp %v93))))
					(lambda (%v94) (tac-return (list '!! 'relationAt 'u 'v %v94))))))
		(theorem F xi_txAt ((x y set) (bound f a i c set))
			#"iterEdge x y bk_tx <-> E. f E. a (x = ir_op f a y \/ x = ir_eff f a y) \/ E. i E. c x = ir_br i y c"
			(mm1-proof
				(tac-bind
					(tac-bind
						(xic-w xic-tab
							'(or (wex f (wex a (or (wceq (cv u) (ir_op (cv f) (cv a) (cv v))) (wceq (cv u) (ir_eff (cv f) (cv a) (cv v)))))) (wex i (wex c (wceq (cv u) (ir_br (cv i) (cv v) (cv c))))))
							'((u (Lsyl (bi2i mSetEq) anl)) (v (Lsyl (bi2i mSetEq) anr))))
						(lambda (%v96) (tac-return (list 'exp %v96))))
					(lambda (%v97) (tac-return (list '!! 'relationAt 'u 'v %v97))))))
		(theorem F xi_sxFun () #"rightUnique bk_sx"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i xi_sxAt) @ Lsyl (!! xi_sxCore aux5 aux6 aux7 aux8 aux1 aux2 aux3 aux4)
				(bi1i xi_sxAt)))
		(theorem F xi_txFun () #"rightUnique bk_tx"
			'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ syl5 (bi1i xi_txAt) @ Lsyl (!! xi_txCore aux5 aux6 aux7 aux8 aux1 aux2 aux3 aux4)
				(bi1i xi_txAt)))
		# The node of the two folds
		(theorem F xi_nodeVal ((L J M T class) (bound b m s t u set))
			#"((b = bk_body L J /\ m = M) /\ ((foldVal b bk_sx m s /\ t = T) /\ foldVal s bk_tx t u)) -> bk_node L J M T = u"
			(mm1-proof
				(let*
					((bb
							'(Lsyl (bi1i mSetEq)
								(mEqTrd (Lsyl anl (Lsyl anl anr)) (opsSym (Lsyl anl (Lsyl anl anl))))))
						(mm
							'(Lsyl (bi1i mSetEq)
								(mEqTrd (Lsyl anr (Lsyl anl anr)) (opsSym (Lsyl anr (Lsyl anl anl))))))
						(tt
							'(Lsyl (bi1i mSetEq)
								(mEqTrd (Lsyl anr (Lsyl anl (Lsyl anr anr))) (opsSym (Lsyl anr (Lsyl anl (Lsyl anr anl))))))))
					(let*
						((fb2
								(list 'mpbid (list 'bitrd (list 'Lsyl 'xi_foldBase bb) (list 'Lsyl 'foldL mm)) '(Lsyl anl (Lsyl anl (Lsyl anr anr))))))
						(let*
							((ss (list 'sylc '(xi_funR xi_sxFun) fb2 '(Lsyl anl (Lsyl anl (Lsyl anr anl))))))
							(let*
								((fs2 (list 'mpbid (list 'bitrd (list 'Lsyl 'xi_foldBase ss) (list 'Lsyl 'foldL tt)) '(Lsyl anl (Lsyl anr (Lsyl anr anr))))))
								(let* ((uu (list 'sylc '(xi_funR xi_txFun) fs2 '(Lsyl anr (Lsyl anr anl))))) (refine (list '!! 'iald 'z (list 'syl6bbr 'mMember (list 'ibid (list 'syl5 '(bi1i (!! mBeta w (!! exeqd b2 (!! exeqd m2 (!! exeqd s2 (!! exeqd t2 (!! exeqd u2 (aneq2d (aneq2d (aneq2d elemEq)))))))))) (list 'Lcom12 (list '!! 'eex 'b2 (list '!! 'eex 'm2 (list '!! 'eex 's2 (list '!! 'eex 't2 (list '!! 'eex 'u2 (list 'Lcom12 (list 'exp (list 'mpbid (list 'Lsyl 'memREq uu) '(Lsyl anr (Lsyl anr (Lsyl anr anr))))))))))))) '(syl6 (bi2i (!! mBeta w (!! exeqd b (!! exeqd m (!! exeqd s (!! exeqd t (!! exeqd u (aneq2d (aneq2d (aneq2d elemEq)))))))))) (exp (Lsyl (!! iex b) (Lsyl (!! iex m) (Lsyl (!! iex s) (Lsyl (!! iex t) (Lsyl (!! iex u) (iand (Lsyl anl anl) (iand (Lsyl anl (Lsyl anr anl)) (iand (Lsyl anr (Lsyl anr anl)) anr)))))))))))))))))))))
		(theorem F xi_nodeNone ((L J M T class) (bound b m s t u set))
			#"~ E. b E. m E. s E. t E. u ((b = bk_body L J /\ m = M) /\ ((foldVal b bk_sx m s /\ t = T) /\ foldVal s bk_tx t u)) -> bk_node L J M T = mz"
			'(!! iald z @ binthd
				(ax_mp
					(Lsyl
						(!! eximi b @ !! eximi m @ !! eximi s @ !! eximi t @ !! eximi u @ iand anl
							(iand (Lsyl anl anr) (Lsyl anl (Lsyl anr anr))))
						(bi1i @ !! mBeta w @ !! exeqd b @ !! exeqd m @ !! exeqd s @ !! exeqd t @ !! exeqd
							u @ aneq2d @ aneq2d @ aneq2d elemEq)) con3) (La1i mNoBits)))
		(theorem F xi_node0 ((L J B class) (hb #"bk_body L J = B") (sb #"ir_isSet B"))
			#"bk_node L J mz mz = B"
			(mm1-proof
				(let*
					((pb '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
						(pe '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (pt '(Lsyl anr (Lsyl anl anl)))
						(ps '(Lsyl anr anl)) (pu 'anr))
					(let* ((zt (list 'mpbird (list 'Lsyl 'emptyEq pt) pe)))
						(refine
							(list 'ax_mp 'tru
								(list '!! 'opsUse 'b '(La1i sb) (list '!! 'opsUseZero 'e (list '!! 'opsUse 't '(La1i (! xi_cp e t)) (list '!! 'opsUse 's '(La1i (! xi_cp b s)) (list '!! 'opsUse 'u '(La1i (! xi_cp b u)) (list 'mEqTrd (list 'Lsyl 'xi_nodeVal (list 'iand (list 'iand (list 'mEqTrd pb '(La1i (Teqcom hb))) (list 'Lsyl 'mZeroBridge pe)) (list 'iand (list 'iand (list 'mpbird (list 'Lsyl 'foldR ps) (list 'Lsyl 'foldZero pe)) (list 'Lsyl 'mZeroBridge zt)) (list 'mpbird (list 'Lsyl 'foldR (list 'sylc 'eqtr pu (list 'Lsyl 'eqcom ps))) (list 'Lsyl 'foldZero zt))))) (list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) pu) pb)))))))))))))
		(theorem F xi_neP ((x set) (A B class)) #"ir_isSet A -> x = ir_pair A B -> ~ x = mz"
			'(exp @ Lmpd (Lsyl ir_pairNeCz anl) @ Lsyl con3 @ exp @ mEqTrd (opsSym (Lsyl anr anl))
				(mEqTrd anr (La1i xi_mzCz))))
		(theorem F xi_sxNe ((x k set)) #"iterEdge x k bk_sx -> ~ x = mz"
			'(Lsyl
				(ax_mp tru
					(eord
						(La1i
							(!! eex f @ !! eex a @ ax_mp tru (eord (La1i (ax_mp ir_czIsSet xi_neP)) (La1i (ax_mp ir_n1IsSet xi_neP)))))
						(La1i (!! eex i @ !! eex b (ax_mp ir_n2IsSet xi_neP))))) (bi1i xi_sxAt)))
		(theorem F xi_txNe ((x k set)) #"iterEdge x k bk_tx -> ~ x = mz"
			'(Lsyl
				(ax_mp tru
					(eord
						(La1i
							(!! eex f @ !! eex a @ ax_mp tru (eord (La1i (ax_mp ir_czIsSet xi_neP)) (La1i (ax_mp ir_n1IsSet xi_neP)))))
						(La1i (!! eex i @ !! eex b (ax_mp ir_n2IsSet xi_neP))))) (bi1i xi_txAt)))
		# One step of the spine or of a then-arm: an edge out of the node of `(M, 0)` or `(M, T)`
		# `p` read in a context with `n` more conjuncts on the right
		(define (xi-up p n) (if (= n 0) p (xi-up (list 'Lsyl p 'anl) (- n 1))))
		(define (xi-node-step spine)
			(mm1-lazy
				(let*
					((nx '(Lsyl anr (Lsyl anl anl))) (edge '(Lsyl anr anl)) (pb '(Lsyl anl (Lsyl anl anr)))
						(pm '(Lsyl anr (Lsyl anl anr))) (fb '(Lsyl anl (Lsyl anl (Lsyl anr anr))))
						(pt '(Lsyl anr (Lsyl anl (Lsyl anr anr)))) (fs '(Lsyl anr (Lsyl anr anr))))
					(let* ((ux (list 'mEqTrd '(opsSym (Lsyl xi_nodeVal anr)) nx)))
						(let* ((uk (list 'mpbird (list 'Lsyl 'edgeL (list 'Lsyl '(bi1i mSetEq) ux)) edge)))
							(let*
								((core (if (mm1-truthy spine) (let* ((zt (list 'Lsyl '(bi2i ir_emptyCz) (list 'mEqTrd pt '(La1i xi_mzCz))))) (let* ((us (list 'mpbid (list 'Lsyl 'foldZeroEq zt) fs))) (let* ((sk (list 'mpbid (list 'Lsyl 'edgeL us) uk))) (list '! 'opsUseSucc 'm 'm2 '_ '_ (list '!! 'opsUseZero 'e (list '!! 'opsUse 'k2 '(La1i (! xi_cp k k2)) (list '!! 'opsUse 'u2 '(La1i (! xi_cp k u2)) (list 'mEqTrd (list 'Lsyl 'xi_nodeVal (list 'iand (list 'iand (xi-up pb 4) (list 'opsSucTag (xi-up 'anr 3) (xi-up pm 4))) (list 'iand (list 'iand (list 'mpbird '(Lsyl foldR (Lsyl anr anl)) (list 'Lmpd (xi-up sk 4) (list 'Lmpd (xi-up 'anr 3) (list 'Lsyl 'xi_foldSuccR (xi-up fb 4))))) (list 'Lsyl 'mZeroBridge (xi-up 'anr 2))) (list 'mpbird '(Lsyl foldR (sylc eqtr anr (Lsyl eqcom (Lsyl anr anl)))) (list 'Lsyl 'foldZero (xi-up 'anr 2)))))) '(Lsyl (bi2i mSetEq) anr))))))))) (list '! 'opsUseSucc 't 't2 '_ '_ (list '!! 'opsUse 'u2 '(La1i (! xi_cp k u2)) (list 'mEqTrd (list 'Lsyl 'xi_nodeVal (list 'iand (xi-up '(Lsyl anl anr) 2) (list 'iand (list 'iand (xi-up fb 2) (list 'opsSucTag '(Lsyl anr anl) (xi-up pt 2))) (list 'mpbird '(Lsyl foldR anr) (list 'Lmpd (xi-up uk 2) (list 'Lmpd '(Lsyl anr anl) (list 'Lsyl 'xi_foldSuccR (xi-up fs 2)))))))) '(Lsyl (bi2i mSetEq) anr)))))))
								(refine (list 'exp (list 'exp (list 'casesd (list 'Lcom12 (list '!! 'eex 'b (list '!! 'eex 'm (list '!! 'eex 's (list '!! 'eex 't (list '!! 'eex 'u (list 'Lcom12 (list 'exp core)))))))) (list 'exp (list 'sylc 'absurd (list 'Lsyl (if (mm1-truthy spine) 'xi_sxNe 'xi_txNe) '(Lsyl anr anl)) '(mEqTrd (opsSym (Lsyl anr (Lsyl anl anl))) (Lsyl xi_nodeNone anr))))))))))))))
		(theorem F xi_nodeSc ((L J M class) (x k set))
			#"pNat M -> bk_node L J M mz = x -> iterEdge x k bk_sx -> bk_node L J (ms M) mz = k"
			(mm1-proof (xi-node-step #true)))
		(theorem F xi_nodeTc ((L J M T class) (x k set))
			#"pNat T -> bk_node L J M T = x -> iterEdge x k bk_tx -> bk_node L J M (ms T) = k"
			(mm1-proof (xi-node-step #false)))
		# Edges out of a node term
		# `(xi-edgeI at kind tail)`: from `x = ir_<kind> f a k` an edge to the continuation, `tail` selects the disjunct
		# `x = X p q k` gives the disjunct `w` (a deduction wrapper or `#f`) of `sel` (`orl` / `orr`), the bound names `n1 n2`
		(define (xi-edgeI at sel w n1 n2 cong)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(xic-c xic-tab cong
							'((p (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr))))
								(q (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)))))
						(lambda (%v100) (tac-return (list 'mEqTrd '(Lsyl anr anr) %v100))))
					(lambda (goal)
						(with-dummies (aux1 aux2)
							(list 'Lsyl (list 'bi2i at)
								(list 'Lsyl sel (list '!! 'put n1 (list 'exp (list '!! 'put n2 (list 'exp (if (mm1-truthy w) (list w goal) goal))))))))))))
		(theorem F xi_sxO ((x p q k set)) #"x = ir_op p q k -> iterEdge x k bk_sx"
			(mm1-proof (xi-edgeI 'xi_sxAt 'orl 'orld 'f 'a '(ir_op (cv p) (cv q) (cv k)))))
		(theorem F xi_sxE ((x p q k set)) #"x = ir_eff p q k -> iterEdge x k bk_sx"
			(mm1-proof (xi-edgeI 'xi_sxAt 'orl 'orrd 'f 'a '(ir_eff (cv p) (cv q) (cv k)))))
		(theorem F xi_sxB ((x p q k set)) #"x = ir_br p q k -> iterEdge x k bk_sx"
			(mm1-proof (xi-edgeI 'xi_sxAt 'orr #false 'i 'b '(ir_br (cv p) (cv q) (cv k)))))
		(theorem F xi_txO ((x p q k set)) #"x = ir_op p q k -> iterEdge x k bk_tx"
			(mm1-proof (xi-edgeI 'xi_txAt 'orl 'orld 'f 'a '(ir_op (cv p) (cv q) (cv k)))))
		(theorem F xi_txE ((x p q k set)) #"x = ir_eff p q k -> iterEdge x k bk_tx"
			(mm1-proof (xi-edgeI 'xi_txAt 'orl 'orrd 'f 'a '(ir_eff (cv p) (cv q) (cv k)))))
		(theorem F xi_txB ((x p k q set)) #"x = ir_br p k q -> iterEdge x k bk_tx"
			(mm1-proof (xi-edgeI 'xi_txAt 'orr #false 'i 'c '(ir_br (cv p) (cv k) (cv q)))))
		# Node steps at classes: the node is `X` built from sets `s1 s2 s3` (`s3` the continuation `K`)
		(define (xi-nstep stub cong edge hd sxp)
			(mm1-lazy
				(let
					((vs
							'((f (Lsyl anr (Lsyl anl (Lsyl anl anl)))) (a (Lsyl anr (Lsyl anl anl)))
								(k (Lsyl anr anl)))))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xic-c xic-tab hd vs) (lambda (%v113) (tac-return (list 'opsSym %v113)))) (lambda (%v114) (tac-return (list 'mEqTrd 'anr %v114)))) (lambda (%v115) (tac-return (list 'Lsyl edge %v115)))) (lambda (%v116) (tac-return (list 'Lmpd %v116 (list 'Lmpd '(mEqTrd (La1i h) (opsSym anr)) (list 'La1i (list 'ax_mp 'n stub))))))) (lambda (%v117) (tac-return (list 'mEqTrd %v117 '(Lsyl anr anl))))) (lambda (%v118) (tac-return (list 'mEqTrd (list 'La1i (list 'Teqcom (list cong 'e))) %v118)))) (lambda (%v119) (tac-return (list '!! 'ir_use 'x (list 'La1i sxp) %v119)))) (lambda (%v120) (tac-return (list '!! 'ir_use 'k '(La1i s3) %v120)))) (lambda (%v121) (tac-return (list '!! 'ir_use 'a '(La1i s2) %v121))))
								(lambda (%v122) (tac-return (list '!! 'ir_use 'f '(La1i s1) %v122))))
							(lambda (%v123) (tac-return (list 'ax_mp 'tru %v123))))
						(lambda (%v124) (refine %v124))))))
		(theorem F xi_nodeSO
			((L J M M2 F A K class) (n #"pNat M") (e #"ms M = M2") (s1 #"ir_isSet F") (s2 #"ir_isSet A")
				(s3 #"ir_isSet K") (h #"bk_node L J M mz = ir_op F A K"))
			#"bk_node L J M2 mz = K"
			(mm1-proof
				(xi-nstep 'xi_nodeSc 'xi_k_bk_node_2 'xi_sxO '(ir_op (cv f) (cv a) (cv k))
					'(ir_pairIsSet ir_czIsSet (ir_pairIsSet s1 (ir_pairIsSet s2 s3))))))
		(theorem F xi_nodeSE
			((L J M M2 F A K class) (n #"pNat M") (e #"ms M = M2") (s1 #"ir_isSet F") (s2 #"ir_isSet A")
				(s3 #"ir_isSet K") (h #"bk_node L J M mz = ir_eff F A K"))
			#"bk_node L J M2 mz = K"
			(mm1-proof
				(xi-nstep 'xi_nodeSc 'xi_k_bk_node_2 'xi_sxE '(ir_eff (cv f) (cv a) (cv k))
					'(ir_pairIsSet ir_n1IsSet (ir_pairIsSet s1 (ir_pairIsSet s2 s3))))))
		(theorem F xi_nodeSB
			((L J M M2 F A K class) (n #"pNat M") (e #"ms M = M2") (s1 #"ir_isSet F") (s2 #"ir_isSet A")
				(s3 #"ir_isSet K") (h #"bk_node L J M mz = ir_br F A K"))
			#"bk_node L J M2 mz = K"
			(mm1-proof
				(xi-nstep 'xi_nodeSc 'xi_k_bk_node_2 'xi_sxB '(ir_br (cv f) (cv a) (cv k))
					'(ir_pairIsSet ir_n2IsSet (ir_pairIsSet s1 (ir_pairIsSet s2 s3))))))
		(theorem F xi_nodeTO
			((L J M T T2 F A K class) (n #"pNat T") (e #"ms T = T2") (s1 #"ir_isSet F") (s2 #"ir_isSet A")
				(s3 #"ir_isSet K") (h #"bk_node L J M T = ir_op F A K"))
			#"bk_node L J M T2 = K"
			(mm1-proof
				(xi-nstep 'xi_nodeTc 'xi_k_bk_node_3 'xi_txO '(ir_op (cv f) (cv a) (cv k))
					'(ir_pairIsSet ir_czIsSet (ir_pairIsSet s1 (ir_pairIsSet s2 s3))))))
		(theorem F xi_nodeTE
			((L J M T T2 F A K class) (n #"pNat T") (e #"ms T = T2") (s1 #"ir_isSet F") (s2 #"ir_isSet A")
				(s3 #"ir_isSet K") (h #"bk_node L J M T = ir_eff F A K"))
			#"bk_node L J M T2 = K"
			(mm1-proof
				(xi-nstep 'xi_nodeTc 'xi_k_bk_node_3 'xi_txE '(ir_eff (cv f) (cv a) (cv k))
					'(ir_pairIsSet ir_n1IsSet (ir_pairIsSet s1 (ir_pairIsSet s2 s3))))))
		(theorem F xi_nodeTB
			((L J M T T2 F A K class) (n #"pNat T") (e #"ms T = T2") (s1 #"ir_isSet F") (s2 #"ir_isSet A")
				(s3 #"ir_isSet K") (h #"bk_node L J M T = ir_br F K A"))
			#"bk_node L J M T2 = K"
			(mm1-proof
				(xi-nstep 'xi_nodeTc 'xi_k_bk_node_3 'xi_txB '(ir_br (cv f) (cv k) (cv a))
					'(ir_pairIsSet ir_n2IsSet (ir_pairIsSet s1 (ir_pairIsSet s3 s2))))))
		# Node kinds at a node term built from sets
		(define (xi-kindI hd)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xic-c xic-tab hd '((f (Lsyl anr (Lsyl anl anl))) (a (Lsyl anr anl)) (k anr))) (lambda (%v134) (tac-return (list 'opsSym %v134)))) (lambda (%v135) (tac-return (list 'Lsyl '(!! iex k) %v135)))) (lambda (%v136) (tac-return (list 'Lsyl '(!! iex a) %v136)))) (lambda (%v137) (tac-return (list 'Lsyl '(!! iex f) %v137)))) (lambda (%v138) (tac-return (list '!! 'ir_use 'k '(La1i s3) %v138))))
								(lambda (%v139) (tac-return (list '!! 'ir_use 'a '(La1i s2) %v139))))
							(lambda (%v140) (tac-return (list '!! 'ir_use 'f '(La1i s1) %v140))))
						(lambda (%v141) (tac-return (list 'ax_mp 'tru %v141)))) (lambda (%v142) (refine %v142)))))
		(theorem F xi_isOpI ((F A K class) (s1 #"ir_isSet F") (s2 #"ir_isSet A") (s3 #"ir_isSet K"))
			#"bk_isOp (ir_op F A K)"
			(mm1-proof (xi-kindI '(ir_op (cv f) (cv a) (cv k)))))
		(theorem F xi_isEffI ((F A K class) (s1 #"ir_isSet F") (s2 #"ir_isSet A") (s3 #"ir_isSet K"))
			#"bk_isEff (ir_eff F A K)"
			(mm1-proof (xi-kindI '(ir_eff (cv f) (cv a) (cv k)))))
		(theorem F xi_isBrI ((F A K class) (s1 #"ir_isSet F") (s2 #"ir_isSet A") (s3 #"ir_isSet K"))
			#"bk_isBr (ir_br F A K)"
			(mm1-proof (xi-kindI '(ir_br (cv f) (cv a) (cv k)))))
		(theorem F xi_isJmpI ((X A class) (s1 #"ir_isSet X") (s2 #"ir_isSet A")) #"bk_isEnd (ir_jmp X A)"
			'(ax_mp tru @ !! ir_use f (La1i s1) @ !! ir_use a (La1i s2) @ Lsyl orl @ Lsyl (!! iex f) @
				Lsyl (!! iex a) @ opsSym @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (Lsyl anr anl) anr))
		(theorem F xi_isExitI ((X class) (s1 #"ir_isSet X")) #"bk_isEnd (ir_exit X)"
			(with-dummies (aux1)
				'(ax_mp tru @ !! ir_use f (La1i s1) @ Lsyl orr @ Lsyl (!! iex f) @ opsSym @ sylc ir_pairEq
					(La1i mEqId) anr)))
		# A node term is of one kind only: `xi_nX` proves `~ P (X ..)` at sets, `(xi-nkind ...)` lifts it to classes
		(theorem F xi_nOE ((x y z set)) #"~ bk_isOp (ir_eff x y z)"
			'(mt (!! eex f @ !! eex a @ !! eex k @ Lsyl (absurd sem_neOE) ir_eqcom) (notnot1 tru)))
		(theorem F xi_nOB ((x y z set)) #"~ bk_isOp (ir_br x y z)"
			'(mt (!! eex f @ !! eex a @ !! eex k @ Lsyl (absurd sem_neOB) ir_eqcom) (notnot1 tru)))
		(theorem F xi_nBO ((x y z set)) #"~ bk_isBr (ir_op x y z)"
			'(mt (!! eex f @ !! eex a @ !! eex k @ absurd sem_neOB) (notnot1 tru)))
		(theorem F xi_nBE ((x y z set)) #"~ bk_isBr (ir_eff x y z)"
			'(mt (!! eex f @ !! eex a @ !! eex k @ absurd sem_neEB) (notnot1 tru)))
		(theorem F xi_nBJ ((x y set)) #"~ bk_isBr (ir_jmp x y)"
			'(mt (!! eex f @ !! eex a @ !! eex k @ Lsyl (absurd sem_neBJ) ir_eqcom) (notnot1 tru)))
		(theorem F xi_nBX ((x set)) #"~ bk_isBr (ir_exit x)"
			'(mt (!! eex f @ !! eex a @ !! eex k @ Lsyl (absurd sem_neBX) ir_eqcom) (notnot1 tru)))
		(define (xi-len l) (if (mm1-null? l) 0 (+ 1 (xi-len (cdr l)))))
		# Hypothesis `i` of `n` in a context of `ir_use` steps, the uses of `s1 .. sn`, the projections of the variables
		(define (xi-pj n i) (if (= i n) 'anr (list 'Lsyl (xi-pj n (+ i 1)) 'anl)))
		(define (xi-uses n l body)
			(if (mm1-null? l) body
				(list '!! 'ir_use (car l)
					(list 'La1i (string->symbol (string-append "s" (mm1-string (+ (- n (xi-len l)) 1)))))
					(xi-uses n (cdr l) body))))
		(define (xi-pjs n l i)
			(if (mm1-null? l) '() (cons (list (car l) (xi-pj n i)) (xi-pjs n (cdr l) (+ i 1)))))
		(define (xi-nkind pred stub vs tm)
			(mm1-lazy
				(let ((n (xi-len vs)))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (xic-c xic-tab tm (xi-pjs n vs 1)) (lambda (%v149) (tac-return (list 'Lsyl pred %v149)))) (lambda (%v150) (tac-return (list 'noteqd %v150)))) (lambda (%v151) (tac-return (list 'mpbid %v151 (list 'La1i stub)))))
								(lambda (%v152) (tac-return (xi-uses n vs %v152))))
							(lambda (%v153) (tac-return (list 'ax_mp 'tru %v153))))
						(lambda (%v154) (refine %v154))))))
		(theorem F xi_nOpE ((F A K class) (s1 #"ir_isSet F") (s2 #"ir_isSet A") (s3 #"ir_isSet K"))
			#"~ bk_isOp (ir_eff F A K)"
			(mm1-proof (xi-nkind 'xi_k_bk_isOp_0 'xi_nOE '(x y z) '(ir_eff (cv x) (cv y) (cv z)))))
		(theorem F xi_nOpB ((F A K class) (s1 #"ir_isSet F") (s2 #"ir_isSet A") (s3 #"ir_isSet K"))
			#"~ bk_isOp (ir_br F A K)"
			(mm1-proof (xi-nkind 'xi_k_bk_isOp_0 'xi_nOB '(x y z) '(ir_br (cv x) (cv y) (cv z)))))
		(theorem F xi_nBrO ((F A K class) (s1 #"ir_isSet F") (s2 #"ir_isSet A") (s3 #"ir_isSet K"))
			#"~ bk_isBr (ir_op F A K)"
			(mm1-proof (xi-nkind 'xi_k_bk_isBr_0 'xi_nBO '(x y z) '(ir_op (cv x) (cv y) (cv z)))))
		(theorem F xi_nBrE ((F A K class) (s1 #"ir_isSet F") (s2 #"ir_isSet A") (s3 #"ir_isSet K"))
			#"~ bk_isBr (ir_eff F A K)"
			(mm1-proof (xi-nkind 'xi_k_bk_isBr_0 'xi_nBE '(x y z) '(ir_eff (cv x) (cv y) (cv z)))))
		(theorem F xi_nBrJ ((X A class) (s1 #"ir_isSet X") (s2 #"ir_isSet A")) #"~ bk_isBr (ir_jmp X A)"
			(mm1-proof (xi-nkind 'xi_k_bk_isBr_0 'xi_nBJ '(x y) '(ir_jmp (cv x) (cv y)))))
		(theorem F xi_nBrX ((X class) (s1 #"ir_isSet X")) #"~ bk_isBr (ir_exit X)"
			(mm1-proof (xi-nkind 'xi_k_bk_isBr_0 'xi_nBX '(x) '(ir_exit (cv x)))))
		# A terminator is no operation, effect or branch
		(theorem F xi_endNot ((T class) (P wff))
			#"bk_isEnd T -> ((bk_isOp T \/ bk_isEff T) \/ bk_isBr T) -> P"
			(mm1-proof
				(let*
					((cj
							(lambda (ne)
								(list 'exp (list 'sylc 'absurd (list 'La1i ne) '(sylc ir_eqtr3 anl anr))))))
					(refine
						(xi-or2
							(list '!! 'eex 'x
								(list '!! 'eex 'a (list 'Lcom12 (xi-or2 (xi-or2 (list '!! 'eex 'f2 (list '!! 'eex 'a2 (list '!! 'eex 'k2 (cj 'sem_neOJ)))) (list '!! 'eex 'f2 (list '!! 'eex 'a2 (list '!! 'eex 'k2 (cj 'sem_neEJ))))) (list '!! 'eex 'f2 (list '!! 'eex 'a2 (list '!! 'eex 'k2 (cj 'sem_neBJ))))))))
							(list '!! 'eex 'x
								(list 'Lcom12 (xi-or2 (xi-or2 (list '!! 'eex 'f2 (list '!! 'eex 'a2 (list '!! 'eex 'k2 (cj 'sem_neOX)))) (list '!! 'eex 'f2 (list '!! 'eex 'a2 (list '!! 'eex 'k2 (cj 'sem_neEX))))) (list '!! 'eex 'f2 (list '!! 'eex 'a2 (list '!! 'eex 'k2 (cj 'sem_neBX))))))))))))
		# The spine terminator position is unique
		(theorem F xi_chainAt ((L J B class) (y set) (bound i set))
			#"A. i (word_below B i -> (bk_isOp (bk_node L J i mz) \/ bk_isEff (bk_node L J i mz)) \/ bk_isBr (bk_node L J i mz)) -> word_below B y -> (bk_isOp (bk_node L J y mz) \/ bk_isEff (bk_node L J y mz)) \/ bk_isBr (bk_node L J y mz)"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(xic-w xic-tab '(or (or (bk_isOp (bk_node L J (cv i) (mz))) (bk_isEff (bk_node L J (cv i) (mz)))) (bk_isBr (bk_node L J (cv i) (mz)))) '((i (bi2i mSetEq))))
							(lambda (%v155) (tac-return (list 'imeqd 'xBelowIdx %v155))))
						(lambda (%v156) (tac-return (list 'bi1d %v156))))
					(lambda (%v157) (tac-return (list '!! 'get 'i %v157))))))
		(theorem F xi_chainLt1 ((L J B class) (y set)) #"bk_chain L J y -> bk_chain L J B -> ~ paLT y B"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ mtand (La1i (notnot1 tru)) @ sylc xi_endNot (Lsyl anrl (Lsyl anl anl))
					(Lmpd (iand (Lsyl xi_fin (Lsyl anl (Lsyl anl anl))) anr)
						(Lsyl xi_chainAt (Lsyl anrr (Lsyl anr anl)))))))
		(theorem F xi_chainLt2 ((L J B class) (y set)) #"bk_chain L J B -> bk_chain L J y -> ~ paLT B y"
			(with-dummies (aux1)
				'(exp @ !! opsUseNat n (Lsyl anl anl) @ mtbird (Lsyl word_ltCongL (opsSym (Lsyl anr anr))) @
					sylc xi_chainLt1 (mpbird (Lsyl xi_k_bk_chain_2 (Lsyl anr anr)) anll) anlr)))
		(theorem F xi_nUniq ((L J N class)) #"bk_chain L J N -> bk_n L J = N"
			(with-dummies (aux1 aux2 aux3)
				'(sylc (xi_the (Lsyl xi_k_bk_chain_2 (bi2i mSetEq))) anl @ !! iald y @ exp @ ibid
					(exp @ Lmpd (sylc xi_tri (Lsyl anl anll) (Lsyl bNatCv anlr)) @ eord
						(eord (exp @ anr) (exp @ sylc absurd (sylc xi_chainLt1 anlr (Lsyl anl anll)) anr))
						(exp @ sylc absurd (sylc xi_chainLt2 (Lsyl anl anll) anlr) anr))
					(exp @ mpbird (Lsyl xi_k_bk_chain_2 anr) anll))))
		# Elements of finite naturals are finite naturals
		(def F local xi_hf ((dummy n x set)) class #"{n | finiteNat n /\ A. x (x es. n -> finiteNat x)}")
		(theorem F xi_hfAt ((n set) (bound x set))
			#"n ec. xi_hf <-> finiteNat n /\ A. x (x es. n -> finiteNat x)"
			'(!! mBeta m @ aneqd finiteCEq (!! aleqd x @ imeq1d elemEq2)))
		(theorem F xi_hfInd () #"zIndC xi_hf"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i xi_hfAt) @ iand finiteZero
					(!! iald x @ exp @ sylc absurd (Lsyl (!! eal x) anl) anr))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i xi_hfAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! xi_hfAt aux1)) anl)) anr)
					(!! iald x @ exp @ Lmpd (mpbid (Lsyl (!! eal x) (Lsyl anr anl)) anr) @ eord
						(exp @ Lmpd anr
							(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i xi_hfAt) (Lsyl anl (Lsyl anl anl))))))
						(exp @ mpbird (Lsyl finiteCEq anr)
							(Lsyl anl (Lsyl (bi1i (!! xi_hfAt aux2)) (Lsyl anl (Lsyl anl anl)))))))))
		(theorem F xi_finElem ((bound n x set)) #"finiteNat n -> x es. n -> finiteNat x"
			'(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i xi_hfAt) (finiteInduction xi_hfInd)))))
		(theorem F xi_finPred ((bound t set) (Y class)) #"pNat Y -> ms t = Y -> finiteNat t"
			'(!! eex n @ exp @ sylc xi_finElem (Lsyl anl anl)
				(Lsyl (bi1i mMember)
					(mpbid (Lsyl bCEval (mEqTrd anr (opsSym (Lsyl anr anl))))
						(La1i (mpbir mSuccBit (orr eqid)))))))
		# The length of a branch group is unique
		(theorem F xi_pos ((T Y class)) #"pNat T -> ms T = Y -> paLT u1 Y -> paLT mz T"
			'(exp @ exp @ Lmpd (Lsyl xi_zeroLe (Lsyl anl anl)) @ eord
				(exp @ sylc absurd (La1i (ordIrrefl (gd1 pZeroNat))) @ mpbid
					(Lsyl ordLtCongR @ mEqTrd (opsSym (Lsyl anr (Lsyl anl anl)))
						(mEqTrd (mSuccEqd (opsSym anr)) (La1i (Teqcom Tb10)))) (Lsyl anr anl)) (exp anr)))
		(theorem F xi_glAt ((L J M G class) (y set) (bound t set))
			#"A. t (word_below G t -> paLT mz t -> ms t = G \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t)) -> word_below G y -> paLT mz y -> ms y = G \/ bk_isOp (bk_node L J M y) \/ bk_isEff (bk_node L J M y)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(tac-bind
						(tac-bind
							(tac-bind
								(xic-w xic-tab '(wi (paLT (mz) (cv t)) (or (or (wceq (ms (cv t)) G) (bk_isOp (bk_node L J M (cv t)))) (bk_isEff (bk_node L J M (cv t))))) '((t (bi2i mSetEq))))
								(lambda (%v159) (tac-return (list 'imeqd 'xBelowIdx %v159))))
							(lambda (%v160) (tac-return (list 'bi1d %v160))))
						(lambda (%v161) (tac-return (list '!! 'get 't %v161)))))))
		(theorem F xi_exEnd ((L J M Y class) (bound t t0 set))
			#"E. t (ms t = Y /\ bk_isEnd (bk_node L J M t)) -> E. t0 (ms t0 = Y /\ bk_isEnd (bk_node L J M t0))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (xic-w xic-tab '(wa (wceq (ms (cv t)) Y) (bk_isEnd (bk_node L J M (cv t)))) '((t (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))) (lambda (%v163) (tac-return (list 'mpbid %v163 'anr))))
								(lambda (%v164) (tac-return (list 'exp %v164))))
							(lambda (%v165) (tac-return (list '!! 'put 't0 %v165))))
						(lambda (%v166) (tac-return (list '!! 'eex 't %v166)))))))
		(theorem F xi_glLt ((L J M Y G class) (bound t set))
			#"(pNat Y /\ paLT u1 Y) /\ (E. t (ms t = Y /\ bk_isEnd (bk_node L J M t)) /\ A. t (word_below Y t -> paLT mz t -> ms t = Y \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t))) -> (pNat G /\ paLT u1 G) /\ (E. t (ms t = G /\ bk_isEnd (bk_node L J M t)) /\ A. t (word_below G t -> paLT mz t -> ms t = G \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t))) -> ~ paLT Y G"
			(mm1-proof
				(let*
					((mtY '(Lsyl anl anr)) (endT '(Lsyl anr anr))
						(nY '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
						(oY '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
						(allG '(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl anl))))) (yg '(Lsyl anr anl)))
					(let* ((finT (list 'sylc 'xi_finPred nY mtY)))
						(let* ((nT (list 'Lsyl 'bNatCv finT)))
							(let*
								((tY (list 'mpbid (list 'Lsyl 'ordLtCongR mtY) (list 'Lsyl 'ordLtSuccSelf nT))))
								(let* ((tG (list 'Lmpd yg (list 'Lmpd tY (list 'Lsyl 'ordTrans nT))))) (let* ((pos (list 'Lmpd oY (list 'Lmpd mtY (list 'Lsyl 'xi_pos nT))))) (let* ((disj (list 'Lmpd pos (list 'Lmpd (list 'iand finT tG) (list 'Lsyl 'xi_glAt allG))))) (refine (list 'exp (list 'mtand '(La1i (notnot1 tru)) (list '!! 'opsUse 't0 '(Lsyl xi_exEnd (Lsyl anl (Lsyl anr (Lsyl anl anl)))) (list 'Lmpd disj (list 'eord (list 'eord (list 'exp (list 'sylc 'absurd (list 'Lsyl 'ordIrrefl (xi-up nY 1)) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'mEqTrd '(opsSym anr) (xi-up mtY 1))) (xi-up yg 1)))) (list 'exp (list 'sylc 'xi_endNot (xi-up endT 1) '(Lsyl orl (Lsyl orl anr))))) (list 'exp (list 'sylc 'xi_endNot (xi-up endT 1) '(Lsyl orl (Lsyl orr anr)))))))))))))))))))
		(theorem F xi_glNat ((L J M G class)) #"bk_glen L J M G -> pNat G"
			(with-dummies (aux1)
				'(ax_mp tru @ eord (La1i @ mpbird (Lsyl bNatCong anr) (La1i (gd1 pZeroNat)))
					(La1i @ Lsyl anl (Lsyl anl anr)))))
		(theorem F xi_glUniq ((L J M G class)) #"bk_glen L J M G -> bk_gl L J M = G"
			(mm1-proof
				(let* ((z1 '(Lsyl anr (Lsyl anr anl))) (z2 '(Lsyl anr anr)))
					(let*
						((tri
								(list 'Lmpd (list 'sylc 'xi_tri (list 'Lsyl 'anl (list 'Lsyl 'anl z1)) (list 'Lsyl 'anl (list 'Lsyl 'anl z2))) (list 'eord (list 'eord '(exp anr) (list 'exp (list 'sylc 'absurd (list 'sylc 'xi_glLt (xi-up z2 1) (xi-up z1 1)) 'anr))) (list 'exp (list 'sylc 'absurd (list 'sylc 'xi_glLt (xi-up z1 1) (xi-up z2 1)) 'anr))))))
						(with-dummies (aux1 aux2 aux3)
							(list 'sylc '(xi_the (Lsyl xi_k_bk_glen_3 (bi2i mSetEq))) 'xi_glNat
								(list '!! 'iald 'y (list 'exp (list 'ibid (list 'exp (list 'Lmpd '(Lsyl anl anl) (list 'eord (list 'exp (list 'Lmpd '(Lsyl anr anl) (list 'eord '(exp (mEqTrd (Lsyl anr anr) (opsSym (Lsyl anr (Lsyl anr anl))))) '(exp (sylc absurd (Lsyl anl (Lsyl anr anl)) (Lsyl anl anr)))))) (list 'exp (list 'Lmpd '(Lsyl anr anl) (list 'eord '(exp (sylc absurd (Lsyl anl anr) (Lsyl anl (Lsyl anr anl)))) (list 'exp tri))))))) '(exp (mpbird (Lsyl xi_k_bk_glen_3 anr) (Lsyl anl anl))))))))))))
		# The slot table at numerals (agent L's `bk_EAt` at class indexes)
		(define xi-ej '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
		(define xi-em '(Lsyl anr (Lsyl anl anl)))
		(define xi-et '(Lsyl anr anl))
		(define xi-eq 'anr)
		(define (xi-eeq p) (list 'Lsyl 'anr p))
		(define (xi-efin p) (list 'Lsyl 'anl p))
		(define xi-evs
			(list (list 'j (xi-eeq xi-ej)) (list 'm (xi-eeq xi-em)) (list 't (xi-eeq xi-et))
				(list 'q (xi-eeq xi-eq))))
		(define (xi-wb p lt) (list 'iand (xi-efin p) (list 'mpbird (list 'Lsyl 'word_ltCongL (xi-eeq p)) lt)))
		(define (xi-wbr p e lt)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (xic-c xic-tab e xi-evs)
							(lambda (%v171) (tac-return (list 'Lsyl 'ordLtCongR %v171))))
						(lambda (%v172) (tac-return (list 'mpbird %v172 (list 'La1i lt)))))
					(lambda (%v173) (tac-return (xi-wb p %v173))))))
		(define (xi-app f ps) (foldl ps (list 'La1i f) (lambda (acc p) (list 'Lmpd p acc))))
		(theorem F xi_EAt
			((L D J M T Q E class) (src #"bk_src L D") (nj #"pNat J") (lj #"paLT J (bk_nb L)") (nm #"pNat M")
				(lm #"paLT M (ms (bk_n L J))") (nt #"pNat T") (lt #"paLT T (bk_gl L J M)") (nq #"pNat Q")
				(lq #"paLT Q (bk_size L J M T)") (h #"bk_ins L D J M T Q E"))
			#"x_at (bk_E L D) (bk_idx L J M T Q) = E"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xic-c xic-tab '(bk_idx L (cv j) (cv m) (cv t) (cv q)) xi-evs) (lambda (%v174) (tac-return (list 'opsSym %v174)))) (lambda (%v175) (tac-return (list 'Lsyl 'x_atCong %v175)))) (lambda (%v182) (tac-bind (tac-bind (tac-bind (xi-wbr xi-em '(ms (bk_n L (cv j))) 'lm) (lambda (%v177) (tac-bind (xi-wbr xi-et '(bk_gl L (cv j) (cv m)) 'lt) (lambda (%v178) (tac-bind (xi-wbr xi-eq '(bk_size L (cv j) (cv m) (cv t)) 'lq) (lambda (%v179) (tac-bind (tac-bind (xic-w xic-tab '(bk_ins L D (cv j) (cv m) (cv t) (cv q) E) xi-evs) (lambda (%v176) (tac-return (list 'mpbird %v176 '(La1i h))))) (lambda (%v180) (tac-return (list '(La1i src) (xi-wb xi-ej '(La1i lj)) %v177 %v178 %v179 %v180)))))))))) (lambda (%v181) (tac-return (xi-app 'bk_EAt %v181)))) (lambda (%v183) (tac-return (list 'mEqTrd %v182 %v183)))))) (lambda (%v184) (tac-return (list '!! 'opsUseNat 'q '(La1i nq) %v184)))) (lambda (%v185) (tac-return (list '!! 'opsUseNat 't '(La1i nt) %v185))))
								(lambda (%v186) (tac-return (list '!! 'opsUseNat 'm '(La1i nm) %v186))))
							(lambda (%v187) (tac-return (list '!! 'opsUseNat 'j '(La1i nj) %v187))))
						(lambda (%v188) (tac-return (list 'ax_mp 'tru %v188)))))))
		# Components of a pair of sets
		(theorem F xi_sndIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_snd X = b"
			'(!! iald z @ syl6bbr mMember @ ibid
				(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
					Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
					(Lsyl memREq @ anrd @ sylc opInject
						(mpbid
							(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
							(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
				(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
					Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr)))
		(theorem F xi_fstIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_fst X = a"
			'(!! iald z @ syl6bbr mMember @ ibid
				(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
					Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
					(Lsyl memREq @ anld @ sylc opInject
						(mpbid
							(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
							(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
				(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
					Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr)))
		(define (xi-pairPf is)
			(mm1-lazy
				(refine
					(list 'ax_mp 'tru
						(list '!! 'ir_use 'a '(La1i ha)
							(list '!! 'ir_use 'b '(La1i hb)
								(list '!! 'ir_use 'x '(La1i (ir_pairIsSet ha hb)) (list 'mEqTrd (list 'Lsyl is (list 'iand 'anr '(Lsyl (bi2i ir_pairOp) (mEqTrd anr (sylc ir_pairEq (Lsyl ir_eqcom anllr) (Lsyl ir_eqcom anlr)))))) (if (mm1-equal? is 'xi_fstIs) 'anllr 'anlr)))))))))
		(theorem F xi_fst ((A B class) (ha #"ir_isSet A") (hb #"ir_isSet B")) #"bk_fst (ir_pair A B) = A"
			(mm1-proof (xi-pairPf 'xi_fstIs)))
		(theorem F xi_snd ((A B class) (ha #"ir_isSet A") (hb #"ir_isSet B")) #"bk_snd (ir_pair A B) = B"
			(mm1-proof (xi-pairPf 'xi_sndIs)))))
