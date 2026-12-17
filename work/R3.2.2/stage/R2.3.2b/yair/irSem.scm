# Transpiled once from R3.2.2/stage/R2.3.2b/yair/irSem.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.3.2b yair irSem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.3.2b yair irWalk) F) R3.2.2/stage/R2.3.2b/yair/irWalk:)
		(only (R0.2b library logic) foldl))
	(export F sem-find sem-has sem-hasl sem-var sem-lemma sem-atom sem-directl sem-direct? sem-assq sem-subst sem-app sem-atoms sem-fresh-from sem-fresh sem-expand-from sem-expand sem-unfold-from sem-unfold sem-body sem-with sem-tab sem-cong sem-ccong sem-cong1 sem-sr sem-r1 sem-r2 sem-r3 sem-r4 sem-rn sem-ex5vs sem-ln sem-strip sem-vs5 sem-at sem-nS sem-S2 sem-S3 sem-tKO sem-tKE sem-tKJ sem-numne sem-flip sem-inj3 sem-injK sem-len sem-init sem-last sem-wrap sem-none sem-pick sem-order sem-idx sem-ne sem-bne sem-stepD sem-termD sem-ref sem-refs sem-dj sem-B sem-vsj sem-vsm sem-drop sem-sv sem-d1 sem-j sem-d1J sem-shape sem-noshape sem-step sem-term)
	(begin
		(define F (unit "R3.2.2/stage/R2.3.2b/yair/irSem"))
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irWalk:F)
		# Congruence generator: `(sem-cong e vs)` proves `G -> (e <-> e')` where `e'` changes the variables of `vs`,
		# a list of `(name proof-of-G->name=s-name')`. Atoms use the lemma table, other definitions are unfolded
		(define (sem-find v vs)
			(if (null? vs) #false (if (equal? (car (car vs)) v) (car (cdr (car vs))) (sem-find v (cdr vs)))))
		(define-values (sem-has sem-hasl)
			(letrec
				((sem-has
						(lambda (e vs)
							(if (mm1-atom? e) (if (sem-find e vs) #true #false)
								(if (pair? e) (sem-hasl e vs) #false))))
					(sem-hasl
						(lambda (l vs)
							(if (null? l) #false (if (sem-has (car l) vs) #true (sem-hasl (cdr l) vs))))))
				(values sem-has sem-hasl)))
		(define (sem-var a vs)
			(let ((%m0 a))
				(cond
					((and (pair? %m0) (equal? (car %m0) 'cv) (pair? (cdr %m0)) (null? (cdr (cdr %m0))))
						(let* ((v (car (cdr %m0)))) (sem-find v vs)))
					(#true (if (mm1-atom? a) (sem-find a vs) #false))
					(else (error "match: no arm matches" %m0)))))
		# A lemma table: an ff of a definition → its congruence lemmas by argument, #undef for none
		(define (sem-lemma tab f . ls) (put tab f ls))
		(define (sem-atom tab f args j vs acc)
			(mm1-lazy
				(if (null? args) (tac-return acc)
					(let ((pr (sem-var (car args) vs)))
						(tac-bind
							(if pr
								(tac-return (list 'Lsyl (mm1-nth j (get tab f mm1-undef)) pr))
								(tac-return #false))
							(lambda (step)
								(sem-atom tab f (cdr args) (+ j 1) vs (if step (if (null? acc) step (list 'bitrd acc step)) acc))))))))
		(define (sem-directl ls args j vs)
			(if (null? args) #true
				(if (if (sem-var (car args) vs) (mm1-def? (mm1-nth j ls)) (not (sem-has (car args) vs)))
					(sem-directl ls (cdr args) (+ j 1) vs) #false)))
		(define (sem-direct? tab f args vs)
			(let ((ls (get tab f mm1-undef))) (and (mm1-def? ls) (sem-directl ls args 0 vs))))
		(define (sem-assq k al)
			(if (null? al) mm1-undef (if (equal? (car (car al)) k) (car (cdr (car al))) (sem-assq k (cdr al)))))
		(define (sem-subst e al)
			(if (mm1-atom? e) (begin (define r (sem-assq e al)) (if (mm1-def? r) r e))
				(if (pair? e) (cons (car e) (map (lambda (x) (sem-subst x al)) (cdr e))) e)))
		(define (sem-app a b) (if (null? a) b (cons (car a) (sem-app (cdr a) b))))
		(define (sem-atoms e acc)
			(cond ((mm1-atom? e) (cons e acc)) ((pair? e) (sem-atoms (car e) (sem-atoms (cdr e) acc))) (else acc)))
		# Names for the dummies ds of an unfolding at args: _semN, _semN+1... from n but the atoms of args, and
		# the next n. sem-fresh starts at 1, so an unfolding inside another binds no name free in its arguments
		# but 2 unfoldings may bind the same name: MM1 counted one sequence through the whole run. A proof that
		# makes the bound names of several unfoldings dummies threads n (sem-unfold-from)
		(define (sem-fresh-from ds args n)
			(let ((used (sem-atoms args '())))
				(let loop ((ds ds) (n n) (acc '()))
					(if (null? ds) (values (reverse acc) n)
						(let ((x (string->symbol (string-append "_sem" (mm1-string n)))))
							(if (memq x used) (loop ds (+ n 1) acc) (loop (cdr ds) (+ n 1) (cons x acc))))))))
		(define (sem-fresh ds args) (receive (sem-fresh-from ds args 1) (lambda (xs n) xs)))
		# The value of decl, a def as get-decl gives it, at args, its dummies named from n; and the next n
		(define (sem-expand-from decl args n)
			(let ((bis (list-ref decl 2)) (ds (list-ref decl 5)))
				(receive (sem-fresh-from ds args n)
					(lambda (xs n)
						(values
							(sem-subst (list-ref decl 6)
								(sem-app (mm1-map-lists (lambda (bi a) (list (car bi) a)) bis args)
									(mm1-map-lists (lambda (dv x) (list (car dv) x)) ds xs)))
							n)))))
		(define (sem-expand decl args) (receive (sem-expand-from decl args 1) (lambda (e n) e)))
		# f := E. x g x and g a := E. x (a e. x): unfolding f, then g inside it, binds _sem1, then _sem2
		(let* ((f '(def f () wff () ((x set)) (wex x (g x))))
				(g '(def g ((a set)) wff () ((x set)) (wex x (wcel (cv a) (cv x)))))
				(outer (sem-expand f '()))
				(inner (sem-expand g (cdr (caddr outer)))))
			(if (not (and (equal? outer '(wex _sem1 (g _sem1))) (equal? inner '(wex _sem2 (wcel (cv _sem1) (cv _sem2))))))
				(error "irSem: a nested unfolding captures a name:" inner)))
		# 2 unfoldings of f with n threaded bind _sem1, then _sem2
		(receive (sem-expand-from '(def f () wff () ((x set)) (wex x (g x))) '() 1)
			(lambda (one n)
				(receive (sem-expand-from '(def f () wff () ((x set)) (wex x (g x))) '() n)
					(lambda (two n)
						(if (not (and (equal? one '(wex _sem1 (g _sem1))) (equal? two '(wex _sem2 (g _sem2))) (= n 3)))
							(error "irSem: threaded unfoldings reuse a name:" two))))))
		# f unfolded at args, its dummies named from n: (TERM NEXT-N)
		(define (sem-unfold-from f args n)
			(mm1-lazy
				(tac-bind (mm1-get-decl f)
					(lambda (decl)
						(if (and (pair? decl) (eq? (car decl) 'def) (= (length decl) 7))
							(tac-return (receive (sem-expand-from decl args n) (lambda (e n) (list e n))))
							(mm1-error (string-append "cannot unfold " (mm1-string f))))))))
		# f unfolded at args, its dummies named from _sem1
		(define (sem-unfold f args) (tac-bind (sem-unfold-from f args 1) (lambda (en) (tac-return (car en)))))
		(define (sem-body x)
			(mm1-lazy (tac-bind (mm1-get-decl x) (lambda (%v67) (tac-return (mm1-nth 6 %v67))))))
		# sem-cong, sem-ccong and sem-cong1 on the lemma table tab
		(define (sem-with tab)
			(letrec
				((sem-cong
						(lambda (e vs)
							(mm1-lazy
								(if (not (sem-has e vs)) (tac-return 'biidd) (let ((%m40 e)) (cond ((and (pair? %m40) (equal? (car %m40) 'wa) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr %m40))) (b (car (cdr (cdr %m40))))) (tac-bind (sem-cong a vs) (lambda (%v42) (tac-bind (sem-cong b vs) (lambda (%v43) (tac-return (list 'aneqd %v42 %v43)))))))) ((and (pair? %m40) (equal? (car %m40) 'or) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr %m40))) (b (car (cdr (cdr %m40))))) (tac-bind (sem-cong a vs) (lambda (%v44) (tac-bind (sem-cong b vs) (lambda (%v45) (tac-return (list 'oreqd %v44 %v45)))))))) ((and (pair? %m40) (equal? (car %m40) 'wi) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr %m40))) (b (car (cdr (cdr %m40))))) (tac-bind (sem-cong a vs) (lambda (%v46) (tac-bind (sem-cong b vs) (lambda (%v47) (tac-return (list 'imeqd %v46 %v47)))))))) ((and (pair? %m40) (equal? (car %m40) 'wb) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr %m40))) (b (car (cdr (cdr %m40))))) (tac-bind (sem-cong a vs) (lambda (%v48) (tac-bind (sem-cong b vs) (lambda (%v49) (tac-return (list 'bieqd %v48 %v49)))))))) ((and (pair? %m40) (equal? (car %m40) 'wn) (pair? (cdr %m40)) (null? (cdr (cdr %m40)))) (let* ((a (car (cdr %m40)))) (tac-bind (sem-cong a vs) (lambda (%v50) (tac-return (list 'noteqd %v50)))))) ((and (pair? %m40) (equal? (car %m40) 'wex) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr (cdr %m40))))) (tac-bind (sem-cong a vs) (lambda (%v51) (tac-return (list 'exeqd %v51)))))) ((and (pair? %m40) (equal? (car %m40) 'wal) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr (cdr %m40))))) (tac-bind (sem-cong a vs) (lambda (%v52) (tac-return (list 'aleqd %v52)))))) ((and (pair? %m40) (equal? (car %m40) 'wceq) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr %m40))) (b (car (cdr (cdr %m40))))) (tac-bind (sem-ccong a vs) (lambda (%v53) (tac-bind (sem-ccong b vs) (lambda (%v54) (tac-return (list 'sem_ceqd %v53 %v54)))))))) ((and (pair? %m40) (equal? (car %m40) 'wcel) (pair? (cdr %m40)) (pair? (cdr (cdr %m40))) (null? (cdr (cdr (cdr %m40))))) (let* ((a (car (cdr %m40))) (b (car (cdr (cdr %m40))))) (if (sem-has b vs) (mm1-error "variable in a membership class") (tac-bind (sem-ccong a vs) (lambda (%v55) (tac-return (list 'sem_celA %v55))))))) ((pair? %m40) (let* ((f (car %m40)) (args (cdr %m40))) (if (sem-direct? tab f args vs) (sem-atom tab f args 0 vs '()) (tac-bind (sem-unfold f args) (lambda (%v56) (sem-cong %v56 vs)))))) (else (mm1-error "match: no arm matches" %m40))))))))
					(sem-ccong
						(lambda (e vs)
							(mm1-lazy
								(if (not (sem-has e vs)) (tac-return 'sem_ceqidd) (let ((%m61 e)) (cond ((and (pair? %m61) (equal? (car %m61) 'cv) (pair? (cdr %m61)) (null? (cdr (cdr %m61)))) (let* ((v (car (cdr %m61)))) (tac-return (list 'Lsyl 'sem_cvEq (sem-find v vs))))) ((and (pair? %m61) (equal? (car %m61) 'ir_pair) (pair? (cdr %m61)) (pair? (cdr (cdr %m61))) (null? (cdr (cdr (cdr %m61))))) (let* ((a (car (cdr %m61))) (b (car (cdr (cdr %m61))))) (tac-bind (sem-ccong a vs) (lambda (%v63) (tac-bind (sem-ccong b vs) (lambda (%v64) (tac-return (list 'sem_pairEqd %v63 %v64)))))))) ((pair? %m61) (let* ((f (car %m61)) (args (cdr %m61))) (tac-bind (sem-unfold f args) (lambda (%v65) (sem-ccong %v65 vs))))) (else (mm1-error "match: no arm matches" %m61)))))))))
				(values sem-cong sem-ccong
					(lambda (x v)
						(mm1-lazy
							(tac-bind (sem-body x) (lambda (%v70) (sem-cong %v70 (list (list v 'Lid))))))))))
		(define sem-tab
			(list->ff
				(list
					(list 'zOp 'opCongA 'opCongB 'opCongP)
					(list 'zEmpty 'emptyCong)
					(list 'upair mm1-undef mm1-undef 'upCongU)
					(list 'yT1 'sem_t1C)
					(list 'ir_state 'sem_stCp 'sem_stCb 'sem_stCg 'sem_stCw 'sem_stCq 'sem_stCs)
					(list 'ir_look 'sem_lookCg 'sem_lookCi)
					(list 'yJmp mm1-undef mm1-undef 'sem_jmpCe)
					(list 'ir_opTy mm1-undef 'sem_opTyCf)
					(list 'ir_gate mm1-undef mm1-undef 'sem_gateCf)
					(list 'ir_opG mm1-undef 'sem_opGCf 'sem_opGCq)
					(list 'ir_opR mm1-undef 'sem_opRCf 'sem_opRCq)
					(list 'ir_effG mm1-undef mm1-undef 'sem_effGCf 'sem_effGCq)
					(list 'ir_effR mm1-undef 'sem_effRCf 'sem_effRCq))))
		(define-values (sem-cong sem-ccong sem-cong1) (sem-with sem-tab))
		(theorem F sem_cvEq ((a b set)) #"a =s b -> a = b"
			'(bi2i mSetEq))
		(theorem F sem_ceqidd ((G wff) (A class)) #"G -> A = A"
			'(La1i mEqId))
		(theorem F sem_pairEqd ((G wff) (A B C D class) (h1 #"G -> A = C") (h2 #"G -> B = D"))
			#"G -> ir_pair A B = ir_pair C D"
			'(sylc ir_pairEq h1 h2))
		(theorem F sem_ceqd ((G wff) (A B C D class) (h1 #"G -> A = C") (h2 #"G -> B = D"))
			#"G -> (A = B <-> C = D)"
			'(ibid (exp @ sylc ir_eqtr (sylc ir_eqtr (Lsyl ir_eqcom (Lsyl h1 anl)) anr) (Lsyl h2 anl))
				(exp @ sylc ir_eqtr (sylc ir_eqtr (Lsyl h1 anl) anr) (Lsyl ir_eqcom (Lsyl h2 anl)))))
		(theorem F sem_celA ((G wff) (A B C class) (h #"G -> A = B")) #"G -> (A e. C <-> B e. C)"
			'(!! exeqd aux1 @ aneq1d @ sem_ceqd sem_ceqidd h))
		(theorem F sem_t1C ((w w2 set)) #"w =s w2 -> (yT1 w <-> yT1 w2)"
			(mm1-proof (mm1-with-dummies (aux1) (sem-cong1 'yT1 'w))))
		(theorem F sem_stCp ((p b g w q s p2 set))
			#"p =s p2 -> (ir_state p b g w q s <-> ir_state p2 b g w q s)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sem-cong1 'ir_state 'p))))
		(theorem F sem_stCb ((p b g w q s b2 set))
			#"b =s b2 -> (ir_state p b g w q s <-> ir_state p b2 g w q s)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sem-cong1 'ir_state 'b))))
		(theorem F sem_stCg ((p b g w q s g2 set))
			#"g =s g2 -> (ir_state p b g w q s <-> ir_state p b g2 w q s)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sem-cong1 'ir_state 'g))))
		(theorem F sem_stCw ((p b g w q s w2 set))
			#"w =s w2 -> (ir_state p b g w q s <-> ir_state p b g w2 q s)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sem-cong1 'ir_state 'w))))
		(theorem F sem_stCq ((p b g w q s q2 set))
			#"q =s q2 -> (ir_state p b g w q s <-> ir_state p b g w q2 s)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sem-cong1 'ir_state 'q))))
		(theorem F sem_stCs ((p b g w q s s2 set))
			#"s =s s2 -> (ir_state p b g w q s <-> ir_state p b g w q s2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sem-cong1 'ir_state 's))))
		(theorem F sem_lookCg ((g i x g2 set)) #"g =s g2 -> (ir_look g i x <-> ir_look g2 i x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (sem-cong1 'ir_look 'g))))
		(theorem F sem_lookCi ((g i x i2 set)) #"i =s i2 -> (ir_look g i x <-> ir_look g i2 x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (sem-cong1 'ir_look 'i))))
		(theorem F sem_jmpCe ((o v e e2 set)) #"e =s e2 -> (yJmp o v e <-> yJmp o v e2)"
			(mm1-proof (mm1-with-dummies (aux1) (sem-cong1 'yJmp 'e))))
		(theorem F sem_opTyCf ((P class) (f q r f2 set)) #"f =s f2 -> (ir_opTy P f q r <-> ir_opTy P f2 q r)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (sem-cong1 'ir_opTy 'f))))
		(theorem F sem_gateCf ((V P class) (f x f2 set)) #"f =s f2 -> (ir_gate V P f x <-> ir_gate V P f2 x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (sem-cong1 'ir_gate 'f))))
		(theorem F sem_opGCf ((V class) (f q f2 set)) #"f =s f2 -> (ir_opG V f q <-> ir_opG V f2 q)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (sem-cong1 'ir_opG 'f))))
		(theorem F sem_opGCq ((V class) (f q q2 set)) #"q =s q2 -> (ir_opG V f q <-> ir_opG V f q2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (sem-cong1 'ir_opG 'q))))
		(theorem F sem_opRCf ((V class) (f q x f2 set)) #"f =s f2 -> (ir_opR V f q x <-> ir_opR V f2 q x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-cong1 'ir_opR 'f))))
		(theorem F sem_opRCq ((V class) (f q x q2 set)) #"q =s q2 -> (ir_opR V f q x <-> ir_opR V f q2 x)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-cong1 'ir_opR 'q))))
		(theorem F sem_effGCf ((V P class) (f q f2 set)) #"f =s f2 -> (ir_effG V P f q <-> ir_effG V P f2 q)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sem-cong1 'ir_effG 'f))))
		(theorem F sem_effGCq ((V P class) (f q q2 set)) #"q =s q2 -> (ir_effG V P f q <-> ir_effG V P f q2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sem-cong1 'ir_effG 'q))))
		(theorem F sem_effRCf ((V class) (f q d f2 set)) #"f =s f2 -> (ir_effR V f q d <-> ir_effR V f2 q d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-cong1 'ir_effR 'f))))
		(theorem F sem_effRCq ((V class) (f q d q2 set)) #"q =s q2 -> (ir_effR V f q d <-> ir_effR V f q2 d)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-cong1 'ir_effR 'q))))
		(theorem F sem_termCs ((V P class) (s o s2 set)) #"s =s s2 -> (ir_term V P s o <-> ir_term V P s2 o)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sem-cong1 'ir_term 's))))
		(theorem F sem_eexd ((bound x set) (G b wff) (a (wff x)) (h #"G -> a -> b")) #"G -> E. x a -> b"
			'(Lcom12 @ eex @ Lcom12 h))
		(theorem F sem_getd ((bound y set) (t set) (G wff) (p (wff y)) (q wff) (h #"y =s t -> G -> p -> q"))
			#"G -> A. y p -> q"
			'(Lcom12 @ get @ com23 h))
		(theorem F sem_exK ((bound x set) (a wff)) #"E. x a <-> a"
			'(ibii (eex Lid) iex))
		(theorem F sem_orF ((G a b wff) (h #"G -> ~ b")) #"G -> (a \/ b <-> a)"
			'(ibid (eord idd (Lsyl absurd h)) (La1i orl)))
		(theorem F sem_orFl ((G a b wff) (h #"G -> ~ a")) #"G -> (a \/ b <-> b)"
			'(ibid (eord (Lsyl absurd h) idd) (La1i orr)))
		(theorem F sem_orN ((G a b wff) (h1 #"G -> ~ a") (h2 #"G -> ~ b")) #"G -> ~ (a \/ b)"
			'(sylibr notor (iand h1 h2)))
		(theorem F sem_anTl ((G a b wff) (h #"G -> a")) #"G -> (a /\ b <-> b)"
			'(ibid (La1i anr) (exp @ iand (Lsyl h anl) anr)))
		(theorem F sem_nanl ((G a b wff) (h #"G -> ~ a")) #"G -> ~ (a /\ b)"
			'(Lsyl (con3 anl) h))
		(theorem F sem_nanr ((G a b wff) (h #"G -> ~ b")) #"G -> ~ (a /\ b)"
			'(Lsyl (con3 anr) h))
		(theorem F sem_refl ((G a b c wff) (h #"G -> ~ a")) #"G -> a /\ b -> c"
			'(syl5 anl (Lsyl absurd h)))
		(theorem F sem_opI ((a b c d p q set)) #"zOp a b p -> zOp c d q -> p =s q -> a =s c /\ b =s d"
			'(exp @ exp @ sylc opInject anll (mpbird (Lsyl opCongP anr) anlr)))
		(define (sem-sr k pf) (list 'Lmpd k (list 'sylc 'sem_opI (list 'Lsyl pf 'anl) (list 'Lsyl pf 'anr))))
		(define sem-r1 (sem-sr 'eqidd 'anr))
		(define sem-r2 (sem-sr (list 'Lsyl 'anr sem-r1) 'anlr))
		(define sem-r3 (sem-sr (list 'Lsyl 'anr sem-r2) 'anllr))
		(define sem-r4 (sem-sr (list 'Lsyl 'anr sem-r3) 'an3l))
		# States are determined by their components
		(theorem F ir_stateInj ((p b g w q s p2 b2 g2 w2 q2 set))
			#"ir_state p b g w q s -> ir_state p2 b2 g2 w2 q2 s -> p =s p2 /\ b =s b2 /\ g =s g2 /\ w =s w2 /\ q =s q2"
			`(!! eex aux5 @ !! eex aux3 @ !! eex aux1 @ !! sem_eexd aux6 @ !! sem_eexd aux4 @ !! sem_eexd aux2 @ exp @ iand
				(iand (iand (iand (Lsyl anl ,sem-r1) (Lsyl anl ,sem-r2)) (Lsyl anl ,sem-r3))
					(Lsyl anl ,sem-r4)) (Lsyl anr ,sem-r4)))
		(theorem F ir_stateExists ((bound s set) (p b g w q set)) #"E. s ir_state p b g w q s"
			'(!! eex aux1
				(mpi orderedPairExists @ !! sem_eexd aux2 @ exp @ mpi orderedPairExists @ !! sem_eexd aux3 @ exp @ mpi
					orderedPairExists @ !! sem_eexd aux4 @ exp @ Lsyl (put @ exp @ mpbird (Lsyl sem_stCs anl) anr)
					@ Lsyl iex @ Lsyl iex iex) orderedPairExists))
		(theorem F ir_startState ((bound z w n set) (b e s set))
			#"ir_start b e s <-> E. z E. w E. n (zEmpty z /\ zEmpty n /\ ir_last e w /\ ir_state z b e w n s)"
			'biid)
		# A formula over the components of a state `s` holds for the components of `s`
		(define (sem-rn k e) (if (= k 0) e (list 'Lsyl (sem-rn (- k 1) e) 'anr)))
		(define sem-ex5vs
			(list (list 'p2 (sem-rn 4 'anl)) (list 'b2 (sem-rn 3 'anl)) (list 'g2 (sem-rn 2 'anl))
				(list 'w2 (sem-rn 1 'anl)) (list 'q2 'anl)))
		(theorem F sem_ex5
			((bound p2 b2 g2 w2 q2 set) (p b g w q s set) (A (wff p2 b2 g2 w2 q2)) (B wff)
				(h #"p2 =s p /\ b2 =s b /\ g2 =s g /\ w2 =s w /\ q2 =s q -> (A <-> B)"))
			#"ir_state p b g w q s -> (E. p2 E. b2 E. g2 E. w2 E. q2 (ir_state p2 b2 g2 w2 q2 s /\ A) <-> B)"
			(mm1-proof
				(tac-bind (sem-cong '(ir_state p2 b2 g2 w2 q2 s) sem-ex5vs)
					(lambda (%u72)
						(tac-return
							`(ibid
								(sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ exp @ mpbid (Lsyl h @ sylc ir_stateInj anrl anl) anrr)
								(exp @ !! put p2 @ exp @ !! put b2 @ exp @ !! put g2 @ exp @ !! put w2 @ exp @ !! put q2 @ exp @ iand (mpbird ,%u72 (Lsyl anl ,(sem-rn 4 'anr))) (mpbird (Lsyl h @ iand (iand (iand (iand ,(sem-rn 4 'anl) ,(sem-rn 3 'anl)) ,(sem-rn 2 'anl)) ,(sem-rn 1 'anl)) anl) (Lsyl anr ,(sem-rn 4 'anr))))))))))
		(define (sem-ln k n) (if (= k (- n 1)) 'anr (if (= n 2) 'anl (list 'Lsyl (sem-ln k (- n 1)) 'anl))))
		(define (sem-strip k e) (if (= k 0) e (sem-strip (- k 1) (mm1-nth 2 e))))
		(define sem-vs5
			(list (list 'p (sem-ln 0 5)) (list 'b (sem-ln 1 5)) (list 'g (sem-ln 2 5)) (list 'w (sem-ln 3 5))
				(list 'q (sem-ln 4 5))))
		(define (sem-at x)
			(mm1-lazy
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tac-bind
							(tac-bind (tac-bind (sem-body x) (lambda (%v78) (tac-return (sem-strip 5 %v78))))
								(lambda (%v79) (tac-return (mm1-nth 2 %v79))))
							(lambda (%v80) (sem-cong %v80 sem-vs5)))
						(lambda (%v81) (tac-return (list 'sem_ex5 %v81)))))))
		(theorem F sem_stepAt ((bound f a k i x y c m n z h u v set) (V P class) (s d p b g w q set))
			#"ir_state p b g w q s -> (ir_step V P s d <-> ( zEmpty p /\ E. f E. a E. k E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ ir_state y c g w m d /\ (b = ir_op f a k /\ c = ir_pair a (ir_kOp f k) \/ b = ir_eff f a k /\ c = ir_pair a (ir_kEff f k) \/ b = ir_jmp f a /\ c = ir_pair a (ir_kJmp f))) \/ yT1 p /\ E. i E. a E. k E. x E. c E. m (b = ir_pair (ir_pair i a) k /\ ir_look g i x /\ c = ir_pair a k /\ zOp x q m /\ ir_state p c g w m d) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kOp f k) /\ ir_opG V f q /\ E. x (ir_opR V f q x /\ ir_gate V P f x /\ E. z E. h E. n (zEmpty z /\ zOp x g h /\ zEmpty n /\ ir_state z k h w n d))) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kEff f k) /\ ir_effG V P f q /\ E. u (ir_effR V f q u /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_state z k g u n d))) \/ zEmpty p /\ E. i E. a E. k E. v (b = ir_br i a k /\ ir_look g i v /\ (wNum V c1 c1 v /\ ir_state p a g w q d \/ wNum V c1 cz v /\ ir_state p k g w q d))))"
			(mm1-proof (sem-at 'ir_step)))
		(theorem F sem_termAt ((bound f k i a v x u set) (V P class) (s o p b g w q set))
			#"ir_state p b g w q s -> (ir_term V P s o <-> ( yT1 p /\ E. f E. k (b = ir_pair cz (ir_kOp f k) /\ ~ (ir_opG V f q /\ E. x (ir_opR V f q x /\ ir_gate V P f x)) /\ yU o) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kEff f k) /\ ~ (ir_effG V P f q /\ E. u ir_effR V f q u) /\ yU o) \/ zEmpty p /\ E. i E. a E. k E. v (b = ir_br i a k /\ ir_look g i v /\ ~ wNum V c1 c1 v /\ ~ wNum V c1 cz v /\ yU o) \/ yT1 p /\ E. i E. v (b = ir_pair cz (ir_kJmp i) /\ ir_look g i v /\ yJmp o v q) \/ zEmpty p /\ E. i E. v (b = ir_exit i /\ ir_look g i v /\ yExit V o v)))"
			(mm1-proof (sem-at 'ir_term)))
		(theorem F ir_intStep ((V P class) (s d set)) #"yStep (ir_int V P) s d <-> ir_step V P s d"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					(tac-bind
						(tac-bind
							(tac-bind (sem-body 'ir_step) (lambda (%v83) (sem-cong %v83 '((s anl) (d anr)))))
							(lambda (%v84) (tac-return (list 'exp %v84))))
						(lambda (%v85) (tac-return (list 'ir_relStep %v85)))))))
		(theorem F ir_outUnfold ((bound d set) (V P class) (s o set))
			#"ir_out V P s o <-> ir_term V P s o \/ E. d (ir_step V P s d /\ ir_out V P d o)"
			'(ibii
				(!! eex aux1 @ Lmpd (Lsyl ir_reachCases anl) @ eord
					(exp @ Lsyl orl @ mpbird (Lsyl sem_termCs anr) (Lsyl anr anl))
					(syl6 orr @ eximd @ exp @ iand (Lsyl (bi1i ir_intStep) anrl)
						(Lsyl iex (iand anrr (Lsyl anr anl)))))
				(eor
					(put @ exp @ iand (mpbird (Lsyl reachCongR anl) (La1i reachRefl))
						(mpbird (Lsyl sem_termCs anl) anr))
					(eex @ imp @ !! eximd aux2 @ exp @ iand (sylc reachCons (Lsyl (bi2i ir_intStep) anl) anrl)
						anrr))))
		(theorem F sem_graphRun
			((bound x y t set) (c o set) (F (wff x y)) (K wff) (h #"x =s c /\ y =s o -> (F <-> K)"))
			#"yRun {t | A. x A. y (zOp x y t -> F)} c o <-> K"
			'(ibii
				(!! eex aux1 @ Lmpd anl @ rsyl (Lsyl (bi1i (clabE @ aleqd @ aleqd @ imeq1d opCongP)) anr) @ get @
					sem_getd @ exp @ exp @ exp @ mpbid (Lsyl h @ iand (Lsyl anlr anl) (Lsyl anll anl))
					(Lmpd
						(mpbird (bitrd (Lsyl opCongA (Lsyl anlr anl)) (Lsyl opCongB (Lsyl anll anl))) anr)
						(Lsyl anr anl)))
				(mpi orderedPairExists @ !! eximd aux2 @ exp @ iand anr @ sylibr
					(clabE @ aleqd @ aleqd @ imeq1d opCongP) @ iald @ iald @ exp @ mpbird
					(Lsyl h @ iand (Lsyl eqcom (Lsyl anl (sylc opInject anlr anr)))
						(Lsyl eqcom (Lsyl anr (sylc opInject anlr anr)))) (Lsyl anl anl))))
		(theorem F ir_denRun ((bound v e q b s set) (V P class) (c o set))
			#"yRun (ir_den V P) c o <-> E. v E. e (zOp v e c /\ E. q E. b (ir_block v q b e. P /\ ir_typed V P e q /\ E. s (ir_start b e s /\ ir_out V P s o)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (sem-body 'ir_den) (lambda (%v87) (tac-return (mm1-nth 2 %v87)))) (lambda (%v88) (tac-return (mm1-nth 2 %v88)))) (lambda (%v89) (tac-return (mm1-nth 2 %v89))))
								(lambda (%v90) (tac-return (mm1-nth 2 %v90))))
							(lambda (%v91) (sem-cong %v91 '((c anl) (o anr)))))
						(lambda (%v92) (tac-return (list 'sem_graphRun %v92)))))))
		(theorem F sem_machMem ((V P class) (t set))
			#"t ec. ir_machine V P <-> ir_valid P /\ t ec. ir_den V P"
			'(!! clabE aux1 @ aneq2d clCong))
		(theorem F ir_machineRun ((V P class) (c o set))
			#"yRun (ir_machine V P) c o <-> ir_valid P /\ yRun (ir_den V P) c o"
			'(bitr (exeqi @ aneq2i sem_machMem) @ ibii
				(iand (!! eex aux1 @ Lsyl anl anr) (eximi @ iand anl (Lsyl anr anr)))
				(imp @ eximd @ exp @ iand anrl (iand anl anrr))))
		(theorem F ir_entMem ((bound v e q b set) (V P class) (c set))
			#"c ec. ir_ent V P <-> E. v E. e (zOp v e c /\ E. q E. b (ir_block v q b e. P /\ ir_typed V P e q))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind (tac-bind (sem-body 'ir_ent) (lambda (%v94) (tac-return (mm1-nth 2 %v94))))
							(lambda (%v95) (sem-cong %v95 '((c Lid)))))
						(lambda (%v96) (tac-return (list 'clabE %v96)))))))
		(theorem F ir_domMem ((bound q b set) (P class) (v set))
			#"v ec. ir_dom P <-> E. q E. b ir_block v q b e. P"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind (tac-bind (sem-body 'ir_dom) (lambda (%v98) (tac-return (mm1-nth 2 %v98))))
							(lambda (%v99) (sem-cong %v99 '((v Lid)))))
						(lambda (%v100) (tac-return (list 'clabE %v100)))))))
		(theorem F sem_bInj ((b set) (S T class)) #"b = S -> b = T -> S = T"
			'(exp @ sylc ir_eqtr (Lsyl ir_eqcom anl) anr))
		(theorem F sem_bNe ((b set) (S T class) (h #"~ S = T")) #"b = S -> ~ b = T"
			'(mtd (La1i h) sem_bInj))
		(theorem F sem_bNe2 ((b set) (S T class) (h #"~ T = S")) #"b = S -> ~ b = T"
			'(mtd (La1i h) (Lcom12 sem_bInj)))
		(theorem F sem_t1Ne ((p set)) #"yT1 p -> ~ zEmpty p"
			'(!! eex aux1 @ Lsyl (Lcon2 emptyNo) (Lsyl upLeft anr)))
		(theorem F sem_ph01 ((p set) (X wff)) #"zEmpty p -> ~ (yT1 p /\ X)"
			'(Lcon2 (Lsyl sem_t1Ne anl)))
		(theorem F sem_ph10 ((p set) (X wff)) #"yT1 p -> ~ (zEmpty p /\ X)"
			'(Lsyl (con3 anl) sem_t1Ne))
		# One-point transport of the quantified code components
		(theorem F sem_exT1
			((bound x set) (f set) (G wff) (B (wff x)) (T U wff) (hi #"G -> B -> x =s f")
				(hc #"x =s f -> (B <-> U)") (ht #"G -> (U <-> T)"))
			#"G -> (E. x B <-> T)"
			'(ibid (sem_eexd @ exp @ mpbid (Lsyl ht anl) (mpbid (Lsyl hc (sylc hi anl anr)) anr))
				(exp @ !! put x @ exp @ mpbird (Lsyl hc anl) (mpbird (Lsyl ht anrl) anrr))))
		(theorem F sem_exT2
			((bound x y set) (f k set) (G wff) (B (wff x y)) (T U wff) (hi #"G -> B -> x =s f /\ y =s k")
				(hc #"x =s f /\ y =s k -> (B <-> U)") (ht #"G -> (U <-> T)"))
			#"G -> (E. x E. y B <-> T)"
			'(ibid (sem_eexd @ sem_eexd @ exp @ mpbid (Lsyl ht anl) (mpbid (Lsyl hc (sylc hi anl anr)) anr))
				(exp @ !! put x @ exp @ !! put y @ exp @ mpbird (Lsyl hc (iand (Lsyl anl anr) anl))
					(mpbird (Lsyl ht (Lsyl anl (Lsyl anr anr))) (Lsyl anr (Lsyl anr anr))))))
		(theorem F sem_exT3
			((bound x y z set) (f a k set) (G wff) (B (wff x y z)) (T U wff)
				(hi #"G -> B -> x =s f /\ y =s a /\ z =s k") (hc #"x =s f /\ y =s a /\ z =s k -> (B <-> U)")
				(ht #"G -> (U <-> T)"))
			#"G -> (E. x E. y E. z B <-> T)"
			'(ibid
				(sem_eexd @ sem_eexd @ sem_eexd @ exp @ mpbid (Lsyl ht anl)
					(mpbid (Lsyl hc (sylc hi anl anr)) anr))
				(exp @ !! put x @ exp @ !! put y @ exp @ !! put z @ exp @ mpbird
					(Lsyl hc (iand (iand (Lsyl anl (Lsyl anr anr)) (Lsyl anl anr)) anl))
					(mpbird (Lsyl ht (Lsyl anl (Lsyl anr (Lsyl anr anr))))
						(Lsyl anr (Lsyl anr (Lsyl anr anr)))))))
		# Code data: distinct tags and injectivity
		(define (sem-nS k) (if (= k 0) 'ir_czIsSet (list 'ir_pairIsSet 'ir_czIsSet (sem-nS (- k 1)))))
		(define sem-S2 '(ir_pairIsSet ir_setIsSet ir_setIsSet))
		(define sem-S3 (list 'ir_pairIsSet 'ir_setIsSet sem-S2))
		(define sem-tKO (list 'ir_pairIsSet 'ir_czIsSet sem-S2))
		(define sem-tKE (list 'ir_pairIsSet (sem-nS 1) sem-S2))
		(define sem-tKJ (list 'ir_pairIsSet (sem-nS 2) 'ir_setIsSet))
		(define (sem-numne i j)
			(if (= i 0) '(mt ir_eqcom (ir_pairNeCz ir_czIsSet))
				(list 'sem_tlNe 'ir_czIsSet (sem-nS (- i 1)) 'ir_czIsSet (sem-nS (- j 1))
					(sem-numne (- i 1) (- j 1)))))
		(theorem F sem_hdNe
			((A B C D class) (ha #"ir_isSet A") (hb #"ir_isSet B") (hc #"ir_isSet C") (hd #"ir_isSet D")
				(h #"~ A = C"))
			#"~ ir_pair A B = ir_pair C D"
			'(mt (Lsyl anl (ir_pairInjC ha hb hc hd)) h))
		(theorem F sem_tlNe
			((A B C D class) (ha #"ir_isSet A") (hb #"ir_isSet B") (hc #"ir_isSet C") (hd #"ir_isSet D")
				(h #"~ B = D"))
			#"~ ir_pair A B = ir_pair C D"
			'(mt (Lsyl anr (ir_pairInjC ha hb hc hd)) h))
		(theorem F sem_n01 () #"~ cz = ir_n1"
			(sem-numne 0 1))
		(theorem F sem_n02 () #"~ cz = ir_n2"
			(sem-numne 0 2))
		(theorem F sem_n03 () #"~ cz = ir_n3"
			(sem-numne 0 3))
		(theorem F sem_n04 () #"~ cz = ir_n4"
			(sem-numne 0 4))
		(theorem F sem_n12 () #"~ ir_n1 = ir_n2"
			(sem-numne 1 2))
		(theorem F sem_n13 () #"~ ir_n1 = ir_n3"
			(sem-numne 1 3))
		(theorem F sem_n14 () #"~ ir_n1 = ir_n4"
			(sem-numne 1 4))
		(theorem F sem_n23 () #"~ ir_n2 = ir_n3"
			(sem-numne 2 3))
		(theorem F sem_n24 () #"~ ir_n2 = ir_n4"
			(sem-numne 2 4))
		(theorem F sem_n34 () #"~ ir_n3 = ir_n4"
			(sem-numne 3 4))
		(theorem F sem_neOE ((f a k x y z set)) #"~ ir_op f a k = ir_eff x y z"
			(list 'sem_hdNe (sem-nS 0) sem-S3 (sem-nS 1) sem-S3 'sem_n01))
		(theorem F sem_neOB ((f a k x y z set)) #"~ ir_op f a k = ir_br x y z"
			(list 'sem_hdNe (sem-nS 0) sem-S3 (sem-nS 2) sem-S3 'sem_n02))
		(theorem F sem_neOJ ((f a k x y set)) #"~ ir_op f a k = ir_jmp x y"
			(list 'sem_hdNe (sem-nS 0) sem-S3 (sem-nS 3) sem-S2 'sem_n03))
		(theorem F sem_neOX ((f a k x set)) #"~ ir_op f a k = ir_exit x"
			(list 'sem_hdNe (sem-nS 0) sem-S3 (sem-nS 4) 'ir_setIsSet 'sem_n04))
		(theorem F sem_neEB ((f a k x y z set)) #"~ ir_eff f a k = ir_br x y z"
			(list 'sem_hdNe (sem-nS 1) sem-S3 (sem-nS 2) sem-S3 'sem_n12))
		(theorem F sem_neEJ ((f a k x y set)) #"~ ir_eff f a k = ir_jmp x y"
			(list 'sem_hdNe (sem-nS 1) sem-S3 (sem-nS 3) sem-S2 'sem_n13))
		(theorem F sem_neEX ((f a k x set)) #"~ ir_eff f a k = ir_exit x"
			(list 'sem_hdNe (sem-nS 1) sem-S3 (sem-nS 4) 'ir_setIsSet 'sem_n14))
		(theorem F sem_neBJ ((f a k x y set)) #"~ ir_br f a k = ir_jmp x y"
			(list 'sem_hdNe (sem-nS 2) sem-S3 (sem-nS 3) sem-S2 'sem_n23))
		(theorem F sem_neBX ((f a k x set)) #"~ ir_br f a k = ir_exit x"
			(list 'sem_hdNe (sem-nS 2) sem-S3 (sem-nS 4) 'ir_setIsSet 'sem_n24))
		(theorem F sem_neJX ((f a x set)) #"~ ir_jmp f a = ir_exit x"
			(list 'sem_hdNe (sem-nS 3) sem-S2 (sem-nS 4) 'ir_setIsSet 'sem_n34))
		(theorem F sem_neAKO ((i a k f x set)) #"~ ir_pair (ir_pair i a) k = ir_pair cz (ir_kOp f x)"
			(list 'sem_hdNe sem-S2 'ir_setIsSet (sem-nS 0) sem-tKO '(ir_pairNeCz ir_setIsSet)))
		(theorem F sem_neAKE ((i a k f x set)) #"~ ir_pair (ir_pair i a) k = ir_pair cz (ir_kEff f x)"
			(list 'sem_hdNe sem-S2 'ir_setIsSet (sem-nS 0) sem-tKE '(ir_pairNeCz ir_setIsSet)))
		(theorem F sem_neAKJ ((i a k x set)) #"~ ir_pair (ir_pair i a) k = ir_pair cz (ir_kJmp x)"
			(list 'sem_hdNe sem-S2 'ir_setIsSet (sem-nS 0) sem-tKJ '(ir_pairNeCz ir_setIsSet)))
		(theorem F sem_neKOKE ((f k x y set)) #"~ ir_pair cz (ir_kOp f k) = ir_pair cz (ir_kEff x y)"
			(list 'sem_tlNe (sem-nS 0) sem-tKO (sem-nS 0) sem-tKE
				(list 'sem_hdNe (sem-nS 0) sem-S2 (sem-nS 1) sem-S2 'sem_n01)))
		(theorem F sem_neKOKJ ((f k x set)) #"~ ir_pair cz (ir_kOp f k) = ir_pair cz (ir_kJmp x)"
			(list 'sem_tlNe (sem-nS 0) sem-tKO (sem-nS 0) sem-tKJ
				(list 'sem_hdNe (sem-nS 0) sem-S2 (sem-nS 2) 'ir_setIsSet 'sem_n02)))
		(theorem F sem_neKEKJ ((f k x set)) #"~ ir_pair cz (ir_kEff f k) = ir_pair cz (ir_kJmp x)"
			(list 'sem_tlNe (sem-nS 0) sem-tKE (sem-nS 0) sem-tKJ
				(list 'sem_hdNe (sem-nS 1) sem-S2 (sem-nS 2) 'ir_setIsSet 'sem_n12)))
		(define (sem-flip pf) (list 'Lsyl 'eqcom pf))
		(define (sem-inj3 tS)
			(define s2
				(list 'Lsyl (list 'ir_pairInjC 'ir_setIsSet sem-S2 'ir_setIsSet sem-S2)
					(list 'Lsyl 'anr (list 'ir_pairInjC tS sem-S3 tS sem-S3))))
			(define s3 (list 'Lsyl 'ir_pairInj (list 'Lsyl 'anr s2)))
			(list 'iand
				(list 'iand (sem-flip (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anl s2)))
					(sem-flip (list 'Lsyl 'anl s3))) (sem-flip (list 'Lsyl 'anr s3))))
		(define (sem-injK tS iS)
			(define s3
				(list 'Lsyl 'ir_pairInj
					(list 'Lsyl 'anr
						(list 'Lsyl (list 'ir_pairInjC iS sem-S2 iS sem-S2)
							(list 'Lsyl 'anr (list 'ir_pairInjC 'ir_czIsSet tS 'ir_czIsSet tS))))))
			(list 'iand (sem-flip (list 'Lsyl 'anl s3)) (sem-flip (list 'Lsyl 'anr s3))))
		(theorem F sem_injO ((f a k x y z set)) #"ir_op f a k = ir_op x y z -> x =s f /\ y =s a /\ z =s k"
			(sem-inj3 (sem-nS 0)))
		(theorem F sem_injE ((f a k x y z set)) #"ir_eff f a k = ir_eff x y z -> x =s f /\ y =s a /\ z =s k"
			(sem-inj3 (sem-nS 1)))
		(theorem F sem_injB ((f a k x y z set)) #"ir_br f a k = ir_br x y z -> x =s f /\ y =s a /\ z =s k"
			(sem-inj3 (sem-nS 2)))
		(theorem F sem_injJ ((i a x y set)) #"ir_jmp i a = ir_jmp x y -> x =s i /\ y =s a"
			(begin
				(define s3
					(list 'Lsyl 'ir_pairInj
						(list 'Lsyl 'anr (list 'ir_pairInjC (sem-nS 3) sem-S2 (sem-nS 3) sem-S2))))
				(list 'iand (sem-flip (list 'Lsyl 'anl s3)) (sem-flip (list 'Lsyl 'anr s3)))))
		(theorem F sem_injX ((i x set)) #"ir_exit i = ir_exit x -> x =s i"
			(sem-flip
				(list 'Lsyl '(bi1i mSetEq)
					(list 'Lsyl 'anr (list 'ir_pairInjC (sem-nS 4) 'ir_setIsSet (sem-nS 4) 'ir_setIsSet)))))
		(theorem F sem_injA ((i a k x y z set))
			#"ir_pair (ir_pair i a) k = ir_pair (ir_pair x y) z -> x =s i /\ y =s a /\ z =s k"
			(begin (define s1 (list 'ir_pairInjC sem-S2 'ir_setIsSet sem-S2 'ir_setIsSet))
				(define s3 (list 'Lsyl 'ir_pairInj (list 'Lsyl 'anl s1)))
				(list 'iand (list 'iand (sem-flip (list 'Lsyl 'anl s3)) (sem-flip (list 'Lsyl 'anr s3)))
					(sem-flip (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anr s1))))))
		(theorem F sem_injKO ((f k x y set))
			#"ir_pair cz (ir_kOp f k) = ir_pair cz (ir_kOp x y) -> x =s f /\ y =s k"
			(sem-injK sem-tKO (sem-nS 0)))
		(theorem F sem_injKE ((f k x y set))
			#"ir_pair cz (ir_kEff f k) = ir_pair cz (ir_kEff x y) -> x =s f /\ y =s k"
			(sem-injK sem-tKE (sem-nS 1)))
		(theorem F sem_injKJ ((i x set)) #"ir_pair cz (ir_kJmp i) = ir_pair cz (ir_kJmp x) -> x =s i"
			(sem-flip
				(list 'Lsyl '(bi1i mSetEq)
					(list 'Lsyl 'anr
						(list 'Lsyl (list 'ir_pairInjC (sem-nS 2) 'ir_setIsSet (sem-nS 2) 'ir_setIsSet)
							(list 'Lsyl 'anr (list 'ir_pairInjC 'ir_czIsSet sem-tKJ 'ir_czIsSet sem-tKJ)))))))
		# Shape lemmas. The context is `(state /\ phase) /\ b = shape`; every other disjunct of `sem_stepAt`, `sem_termAt`
		# dies by the phase or by a tag, a disjunct is `(phase nEx depth shape)`, `d1` the first one of `ir_step`
		(define (sem-len l) (if (null? l) 0 (+ 1 (sem-len (cdr l)))))
		(define (sem-init l) (if (null? (cdr l)) '() (cons (car l) (sem-init (cdr l)))))
		(define (sem-last l) (if (null? (cdr l)) (car l) (sem-last (cdr l))))
		(define (sem-wrap n f p) (if (= n 0) p (list f (sem-wrap (- n 1) f p))))
		(define (sem-none rs) (foldl (cdr rs) (car rs) (lambda (acc r) (list 'sem_orN acc r))))
		(define (sem-pick rs k h) (define n (sem-len rs))
			(if (= n 1) h
				(if (= k (- n 1)) (list 'bitrd (list 'sem_orFl (sem-none (sem-init rs))) h)
					(list 'bitrd (list 'sem_orF (sem-last rs)) (sem-pick (sem-init rs) k h)))))
		(define sem-order '(O E B J X A KO KE KJ))
		(define (sem-idx s l) (if (equal? (car l) s) 0 (+ 1 (sem-idx s (cdr l)))))
		(define (sem-ne s t) (string->symbol (string-append "sem_ne" (mm1-string s) (mm1-string t))))
		(define (sem-bne s t)
			(if (< (sem-idx s sem-order) (sem-idx t sem-order)) (list 'Lsyl (list 'sem_bNe (sem-ne s t)) 'anr)
				(list 'Lsyl (list 'sem_bNe2 (sem-ne t s)) 'anr)))
		(define sem-stepD '((0 d1) (1 6 4 A) (1 2 2 KO) (1 2 2 KE) (0 4 2 B)))
		(define sem-termD '((1 2 2 KO) (1 2 2 KE) (0 4 4 B) (1 2 2 KJ) (0 2 2 X)))
		(define (sem-ref ph s d)
			(if (not (= (car d) ph)) (if (= ph 0) '(Lsyl sem_ph01 anlr) '(Lsyl sem_ph10 anlr))
				(if (equal? (mm1-nth 1 d) 'd1)
					(list 'sem_nanr
						(sem-wrap 7 'nexd
							(list 'sem_nanr
								(sem-none (map (lambda (t) (list 'sem_nanl (sem-bne s t))) '(O E J))))))
					(list 'sem_nanr
						(sem-wrap (mm1-nth 1 d) 'nexd
							(sem-wrap (mm1-nth 2 d) 'sem_nanl (sem-bne s (mm1-nth 3 d))))))))
		(define (sem-refs ph s ds) (map (lambda (d) (sem-ref ph s d)) ds))
		(define (sem-dj e n k)
			(if (= n 1) e (if (= k (- n 1)) (mm1-nth 2 e) (sem-dj (mm1-nth 1 e) (- n 1) k))))
		(define (sem-B x k m)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (sem-body x) (lambda (%v107) (tac-return (sem-strip 5 %v107))))
								(lambda (%v108) (tac-return (mm1-nth 2 %v108))))
							(lambda (%v109) (tac-return (sem-dj %v109 5 k))))
						(lambda (%v110) (tac-return (mm1-nth 2 %v110))))
					(lambda (%v111) (tac-return (sem-strip m %v111))))))
		(define (sem-vsj names j m)
			(if (null? names) '()
				(cons (list (car names) (if (= m 1) 'Lid (sem-ln j m))) (sem-vsj (cdr names) (+ j 1) m))))
		(define (sem-vsm names) (sem-vsj names 0 (sem-len names)))
		(define (sem-drop d h) (if (= d 1) (list 'sem_anTl h) (list 'aneq1d (sem-drop (- d 1) h))))
		# The surviving disjunct `k` of `x`: its code components `names`, `nIn` inner existentials, code atom at `depth`
		(define (sem-sv x k names nIn depth inj)
			(mm1-lazy
				(let ((m (sem-len names)))
					(tac-bind
						(tac-bind (tac-bind (sem-B x k m) (lambda (%v115) (sem-cong %v115 (sem-vsm names))))
							(lambda (%v116)
								(tac-return (list (mm1-nth m '(_ sem_exT1 sem_exT2 sem_exT3)) (sem-wrap nIn 'sem_eexd (list 'syl5 (sem-ln 0 (+ depth 1)) (list 'Lsyl (list 'syl6 inj 'sem_bInj) 'anr))) %v116 (sem-wrap nIn 'exeqd (sem-drop depth 'anr))))))
						(lambda (%v117) (tac-return (list 'bitrd '(sem_anTl anlr) %v117)))))))
		(define (sem-d1 s idx inj)
			(mm1-lazy
				(letrec
					((br
							(lambda (t)
								(if (equal? t s) (list 'syl5 'anl (list 'Lsyl (list 'syl6 inj 'sem_bInj) 'anr)) (list 'sem_refl (sem-bne s t))))))
					(let
						((or3
								(sem-pick (map (lambda (t) (list 'sem_nanl (sem-bne s t))) '(O E J)) idx '(sem_anTl anr))))
						(tac-bind
							(tac-bind
								(tac-bind (sem-B 'ir_step 0 3) (lambda (%v121) (sem-cong %v121 (sem-vsm '(f a k)))))
								(lambda (%v122) (tac-return (list 'sem_exT3 (sem-wrap 4 'sem_eexd (list 'syl5 'anr (list 'eord (list 'eord (br 'O) (br 'E)) (br 'J)))) %v122 (sem-wrap 4 'exeqd (list 'bitrd (list 'aneq2d or3) '(La1i anrass)))))))
							(lambda (%v123) (tac-return (list 'bitrd '(sem_anTl anlr) %v123))))))))
		# A jump has no third component: drop the dead branches, then the vacuous quantifier
		(define (sem-j B)
			(if (equal? (car B) 'wex) (list 'wex (mm1-nth 1 B) (sem-j (mm1-nth 2 B)))
				(list 'wa (mm1-nth 1 B) (mm1-nth 2 (mm1-nth 2 B)))))
		# a tactic, its value made where it is used
		(define sem-d1J
			(mm1-lazy
				(let
					((or3
							(sem-pick
								(list (list 'sem_nanl (sem-bne 'J 'O)) (list 'sem_nanl (sem-bne 'J 'E)) 'biidd)
								2 'biidd)))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (sem-B 'ir_step 0 3) (lambda (%v124) (tac-return (sem-j %v124)))) (lambda (%v125) (sem-cong %v125 (sem-vsm '(f a)))))
								(lambda (%v126) (tac-return (list 'sem_exT2 (sem-wrap 4 'sem_eexd '(syl5 anr (syl5 anl (Lsyl (syl6 sem_injJ sem_bInj) anr)))) %v126 (sem-wrap 4 'exeqd '(bitrd (aneq2d (sem_anTl anr)) (La1i anrass)))))))
							(lambda (%v127)
								(tac-return (list 'bitrd (sem-wrap 2 'exeqd (list 'bitrd (sem-wrap 5 'exeqd (list 'aneq2d or3)) '(La1i sem_exK))) %v127))))
						(lambda (%v128) (tac-return (list 'bitrd '(sem_anTl anlr) %v128)))))))
		(define (sem-shape at ds ph s k surv)
			(list 'exp
				(list 'exp (list 'bitrd (list 'Lsyl at 'anll) (sem-pick (sem-refs ph s ds) k surv)))))
		(define (sem-noshape at ds ph s)
			(list 'exp (list 'exp (list 'mtbird (list 'Lsyl at 'anll) (sem-none (sem-refs ph s ds))))))
		(define (sem-step ph s k surv) (sem-shape 'sem_stepAt sem-stepD ph s k surv))
		(define (sem-term ph s k surv) (sem-shape 'sem_termAt sem-termD ph s k surv))
		# Steps and ending outcomes by the shape of the code
		(theorem F ir_stepOp ((bound y c m n set) (V P class) (s d p b g w q f a k set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_op f a k -> (ir_step V P s d <-> E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ c = ir_pair a (ir_kOp f k) /\ ir_state y c g w m d))"
			(mm1-proof (tac-bind (sem-d1 'O 0 'sem_injO)
				(lambda (%v129) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sem-step 0 'O 0 %v129))))))
		(theorem F ir_stepEff ((bound y c m n set) (V P class) (s d p b g w q f a k set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_eff f a k -> (ir_step V P s d <-> E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ c = ir_pair a (ir_kEff f k) /\ ir_state y c g w m d))"
			(mm1-proof (tac-bind (sem-d1 'E 1 'sem_injE)
				(lambda (%v130) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sem-step 0 'E 0 %v130))))))
		(theorem F ir_stepJmp ((bound y c m n set) (V P class) (s d p b g w q i a set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_jmp i a -> (ir_step V P s d <-> E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ c = ir_pair a (ir_kJmp i) /\ ir_state y c g w m d))"
			(mm1-proof (tac-bind sem-d1J
				(lambda (%v131) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sem-step 0 'J 0 %v131))))))
		(theorem F ir_stepArg ((bound x c m set) (V P class) (s d p b g w q i a k set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair (ir_pair i a) k -> (ir_step V P s d <-> E. x E. c E. m (ir_look g i x /\ c = ir_pair a k /\ zOp x q m /\ ir_state p c g w m d))"
			(mm1-proof
				(tac-bind (sem-sv 'ir_step 1 '(i a k) 3 4 'sem_injA)
					(lambda (%v132) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (sem-step 1 'A 1 %v132))))))
		(theorem F ir_stepKOp ((bound x z h n set) (V P class) (s d p b g w q f k set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kOp f k) -> (ir_step V P s d <-> ir_opG V f q /\ E. x (ir_opR V f q x /\ ir_gate V P f x /\ E. z E. h E. n (zEmpty z /\ zOp x g h /\ zEmpty n /\ ir_state z k h w n d)))"
			(mm1-proof
				(tac-bind (sem-sv 'ir_step 2 '(f k) 0 2 'sem_injKO)
					(lambda (%v133) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sem-step 1 'KO 2 %v133))))))
		(theorem F ir_stepKEff ((bound u z n set) (V P class) (s d p b g w q f k set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kEff f k) -> (ir_step V P s d <-> ir_effG V P f q /\ E. u (ir_effR V f q u /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_state z k g u n d)))"
			(mm1-proof
				(tac-bind (sem-sv 'ir_step 3 '(f k) 0 2 'sem_injKE)
					(lambda (%v134) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (sem-step 1 'KE 3 %v134))))))
		(theorem F ir_stepBr ((bound v set) (V P class) (s d p b g w q i k1 k2 set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_br i k1 k2 -> (ir_step V P s d <-> E. v (ir_look g i v /\ (wNum V c1 c1 v /\ ir_state p k1 g w q d \/ wNum V c1 cz v /\ ir_state p k2 g w q d)))"
			(mm1-proof
				(tac-bind (sem-sv 'ir_step 4 '(i a k) 1 2 'sem_injB)
					(lambda (%v135) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (sem-step 0 'B 4 %v135))))))
		(theorem F ir_stepKJmp ((V P class) (s d p b g w q i set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kJmp i) -> ~ ir_step V P s d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
				(sem-noshape 'sem_stepAt sem-stepD 1 'KJ)))
		(theorem F ir_stepExit ((V P class) (s d p b g w q i set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_exit i -> ~ ir_step V P s d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
				(sem-noshape 'sem_stepAt sem-stepD 0 'X)))
		(theorem F ir_termOp ((V P class) (s o p b g w q f a k set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_op f a k -> ~ ir_term V P s o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sem-noshape 'sem_termAt sem-termD 0 'O)))
		(theorem F ir_termEff ((V P class) (s o p b g w q f a k set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_eff f a k -> ~ ir_term V P s o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sem-noshape 'sem_termAt sem-termD 0 'E)))
		(theorem F ir_termJmp ((V P class) (s o p b g w q i a set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_jmp i a -> ~ ir_term V P s o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sem-noshape 'sem_termAt sem-termD 0 'J)))
		(theorem F ir_termArg ((V P class) (s o p b g w q i a k set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair (ir_pair i a) k -> ~ ir_term V P s o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sem-noshape 'sem_termAt sem-termD 1 'A)))
		(theorem F ir_termKOp ((bound x set) (V P class) (s o p b g w q f k set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kOp f k) -> (ir_term V P s o <-> ~ (ir_opG V f q /\ E. x (ir_opR V f q x /\ ir_gate V P f x)) /\ yU o)"
			(mm1-proof
				(tac-bind (sem-sv 'ir_term 0 '(f k) 0 2 'sem_injKO)
					(lambda (%v136) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-term 1 'KO 0 %v136))))))
		(theorem F ir_termKEff ((bound u set) (V P class) (s o p b g w q f k set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kEff f k) -> (ir_term V P s o <-> ~ (ir_effG V P f q /\ E. u ir_effR V f q u) /\ yU o)"
			(mm1-proof
				(tac-bind (sem-sv 'ir_term 1 '(f k) 0 2 'sem_injKE)
					(lambda (%v137) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-term 1 'KE 1 %v137))))))
		(theorem F ir_termBr ((bound v set) (V P class) (s o p b g w q i k1 k2 set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_br i k1 k2 -> (ir_term V P s o <-> E. v (ir_look g i v /\ ~ wNum V c1 c1 v /\ ~ wNum V c1 cz v /\ yU o))"
			(mm1-proof
				(tac-bind (sem-sv 'ir_term 2 '(i a k) 1 4 'sem_injB)
					(lambda (%v138) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-term 0 'B 2 %v138))))))
		(theorem F ir_termKJmp ((bound v set) (V P class) (s o p b g w q i set))
			#"ir_state p b g w q s -> yT1 p -> b = ir_pair cz (ir_kJmp i) -> (ir_term V P s o <-> E. v (ir_look g i v /\ yJmp o v q))"
			(mm1-proof
				(tac-bind (sem-sv 'ir_term 3 '(i) 1 2 'sem_injKJ)
					(lambda (%v139) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-term 1 'KJ 3 %v139))))))
		(theorem F ir_termExit ((bound v set) (V P class) (s o p b g w q i set))
			#"ir_state p b g w q s -> zEmpty p -> b = ir_exit i -> (ir_term V P s o <-> E. v (ir_look g i v /\ yExit V o v))"
			(mm1-proof
				(tac-bind (sem-sv 'ir_term 4 '(i) 1 2 'sem_injX)
					(lambda (%v140) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sem-term 0 'X 4 %v140))))))))
