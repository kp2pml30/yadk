# What each form of state of machine.mm0 steps to: a theorem per form that these programs reach, both ways
(define-library (frontend lisp source steps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (frontend lisp source machine) F) frontend/lisp/source/machine:))
	(export F groups inst rule-of cong wits make unnamed from-next invert word)
	(begin
		(define F (unit "frontend/lisp/source/steps"))
		(import-unit F frontend/lisp/source/machine:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define F (congr-lemmas F '((pr 2 #f) (lm_clo 4 #f))))

		(define V 'xSetS)
		(define (wits xs body) (foldr (λ (x body) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,body)) body xs))
		(define (el-and k) (list 'xAnd k))

		# The rules of `lm_go` in their 3 groups, without the 1 for primitives and those of the runner: the names bound around the
		# group, then per rule its key, the names bound in it and its state
		(define groups
			'(((g k)
					(var (x a) (0 (0 . x) g . k)) (const (a) (0 (1 . a) g . k)) (lam (a b) (0 (2 a . b) g . k)) (rec (r b) (0 (3 r . b) g . k))
					(if (a b c) (0 (4 a b . c) g . k)) (call (a) (0 (5 . a) g . k)) (end () (0 (6 . 0) g . k)) (arg (a b) (0 (7 a . b) g . k))
					(seq (a b) (0 (8 a . b) g . k)))
				((v k)
					(rcall (f a) (1 (2 v 0 . 0) (0 . 0) . k)) (rif (b c g) (1 (2 v 0 . 0) (1 b c . g) . k))
					(rarg (b g) (1 (2 v 0 . 0) (2 b . g) . k)) (rrest (a) (1 (2 v 0 . 0) (3 . a) . k)) (rrecv (f) (1 v (4 . f) . k))
					(rseq (b g) (1 (2 v 0 . 0) (5 b . g) . k)) (rthen (f) (1 (2 v 0 . 0) (7 . f) . k)))
				((a k)
					(clo (q b r g h) (2 (3 (q . b) r . g) a . k)) (values () (2 (5 . 0) a . k)) (cwv (f b) (2 (5 . 1) (2 f 2 b 0 . 0) . k))
					(apply (f) (2 (5 . 2) (2 f 2 a 0 . 0) . k)))))
		(define (spot x l) (let loop ((l l) (i 0)) (if (eq? x (car l)) i (loop (cdr l) (+ i 1)))))
		(define (group-of key) (let loop ((gs groups)) (if (assq key (cdar gs)) (car gs) (loop (cdr gs)))))
		(define (rule-of key) (assq key (cdr (group-of key))))
		(define (inst t m)
			(cond ((number? t) t) ((symbol? t) (let ((x (assq t m))) (if x (cdr x) t))) (else (cons (inst (car t) m) (inst (cdr t) m)))))
		# G -> T = T' from the proofs F of it for the names of T
		(define (cong t f) (cond ((number? t) refl) ((symbol? t) (f t)) (else `(sylc xPairEq ,(cong (car t) f) ,(cong (cdr t) f)))))
		# G -> that what the name X stands for is X, from L, what `meet` gave
		(define (bound l) (λ (x) (sym (cdr (assq x l)))))

		# The symbol of a word, and the actions that the runner takes apart: key, names bound in the case, value
		(define (word s) (cons 10 (foldr (λ (c l) (ilist 2 (cons 8 c) l)) '(0 . 0) (string->list s))))
		(define actions
			`((pure (w) (11 ,(word "pure") . w)) (bind (m f) (11 ,(word "bind") 2 m . f)) (op (n a w) (11 ,(word "op") 2 n . a))))
		(define running '(1 (2 v 0 . 0) (6 . 0) . k))
		(define ending '(1 (2 v 0 . 0) . 0))

		# new names for those bound in the group of KEY that its rule does not bind
		(define (unnamed key)
			(lets ((g (group-of key)) (used (append (car g) (cadr (rule-of key)))))
				(map (λ (x) (string->symbol (str "d" x)))
					(remove (λ (x) (memq x used)) (fold (λ (all r) (union (cadr r) all)) '() (cdr g))))))
		# (s = ST /\ go) -> Q, by REAL for the 1 rule that has ST, of the equations and the rest of it; behind s = ST are 3 facts. By RUN
		# where the runner has ST, of an action too, with 3 facts; by END where that is the good end, with 2
		(define (inverted st real run end)
			(define (one r)
				(el-ex (cadr r)
					(leaf
						(let ((l (meet st (caddr r) (tr2 (up 3) (fst 'anr)))))
							(or (clashed l) (real (bound l) (snd 'anr)))))))
			(el 'anr
				(el-or
					(list
						(el-or
							(list
								(el-and (el-or (map (λ (g) (el-ex (car g) (el-or (map one (cdr g))))) groups)))
								(el-ex '(n a v k) (leaf (clashed (meet st '(2 (6 . n) a . k) (tr2 (up 2) (fst (fst 'anr)))))))))
						(el-or
							(list
								(el-ex '(v k)
									(el-and
										(el-or
											(map
												(λ (c)
													(el-ex (cadr c)
														(leaf (let ((l (meet st running (tr2 (up 3) (at 2 1))))) (or (clashed l) (run c (bound l)))))))
												actions))))
								(el-ex '(v)
									(leaf (let ((l (meet st ending (tr2 (up 2) (fst 'anr))))) (or (clashed l) (end (bound l) (snd 'anr))))))))))))
		(define (invert st real) (inverted st real #false #false))
		# (s = ST /\ (e = mz /\ u = NEXT)) -> go, by the rule KEY, whose names are as M says: BODY proves what it asks but for the state
		(define (make key m body)
			(lets ((g (group-of key)) (r (rule-of key)) (names (append (car g) (cadr r))) (d (+ 1 (length names)))
					(place (λ (x) (at d (+ 2 (spot x names))))) (i (spot g groups)) (j (spot r (cdr g))))
				`(orld (orld (iand ,(fst 'anr)
					,(wits (map (λ (x) (list x (tset (cdr (assq x m))))) names)
						(nth-or i 3 (ex (car g) (nth-or j (length (cdr g)) (ex (cadr r)
							`(iand ,(tr (up d) (cong (caddr r) (λ (x) (sym (place x)))))
								,(body place (snd (at d 1))))))))))))))
		# A form: the names of the rule KEY are as M says, the next state is NEXT over them, or over what F-IN and F-OUT prove equal.
		# IN gives the next state's equation from the rest of the rule, OUT the rest from it
		(define (form key m next in out)
			(let ((st (inst (caddr (rule-of key)) m)))
				(with-dummies ,(unnamed key)
					`(ibid
						(exp ,(invert st (λ (f rest) `(iand ,(at 3 2) ,(in f rest)))))
						(exp ,(make key m out))))))
		(define (to-next next f t=) (to t= (cong next f)))
		(define (from-next next place u=) (tr u= (cong next (λ (x) (sym (place x))))))
		(define (plain key m next)
			(form key m next (λ (f rest) (to-next next f rest)) (λ (place u=) (from-next next place u=))))
		(define (the x h) (list 'the x h))
		(define gk (list (cons 'g (the 'G 'hg)) (cons 'k (the 'K 'hk))))
		(define vk (list (cons 'v (the 'V 'hv)) (cons 'k (the 'K 'hk))))
		(define a (cons 'a (the 'A 'ha)))
		(define b (cons 'b (the 'B 'hb)))
		(define c (cons 'c (the 'C 'hc)))
		(define r (cons 'r (the 'R 'hr)))
		(define f (cons 'f (the 'F 'hf)))
		(define g (car gk))
		(define k (cadr gk))

		(theorem F lmRecC ((R S G H class)) #"R = S /\ G = H -> lm_recEnv R G = lm_recEnv S H" (proof (by congr)))
		(theorem F lmBindsC ((Q R A B G H J K class)) #"(Q = R /\ A = B) /\ (G = H /\ J = K) -> (lm_binds Q A G J <-> lm_binds R B H K)"
			`(Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,(fst 'anl) ,(snd 'anl)) (sylc xPairEq ,(fst 'anr) ,(snd 'anr)))))

		(theorem F lmVar ((bound a set) (P O X G K W class) (s e u set) (hx #"xSet X") (hg #"xSet G") (hk #"xSet K") (hw #"xSet W")
				(m #"pr X a e. G <-> a = W"))
			#"s = lm_ev (lm_var X) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_rt (lm_one W) K)"
			(let ((next '(1 (2 a 0 . 0) . k))
					(moved (λ (g= x= p) `(sylc xElR ,g= (sylc xElL (sylc xPairEq ,x= ,refl) ,p)))))
				(form 'var `((x . ,(the 'X 'hx)) (a . ,(the 'W 'hw)) . ,gk) next
					(λ (f rest)
						(to-next next
							(λ (x) (if (eq? x 'a) (sym `(Lsyl (bi1i m) ,(moved (sym (f 'g)) (sym (f 'x)) (fst rest)))) (f x)))
							(snd rest)))
					(λ (place u=) `(iand ,(moved (sym (place 'g)) (sym (place 'x)) `(Lsyl (bi2i m) ,(place 'a))) ,(from-next next place u=))))))
		(theorem F lmConst ((P O A G K class) (s e u set) (ha #"xSet A") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev (lm_const A) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_rt (lm_one A) K)"
			(plain 'const (cons a gk) '(1 (2 a 0 . 0) . k)))
		(theorem F lmLam ((P O A B G K class) (s e u set) (ha #"xSet A") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev (lm_lam A B) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_rt (lm_one (lm_clo A B mz G)) K)"
			(plain 'lam (ilist a b gk) '(1 (2 (3 (a . b) 0 . g) 0 . 0) . k)))
		(theorem F lmRec ((P O R B G K class) (s e u set) (hr #"xSet R") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev (lm_rec R B) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_ev B (lm_recEnv R G) K)"
			(lets ((next '(0 b env . k)) (more (λ (f) (λ (x) (if (eq? x 'env) `(Lsyl lmRecC (iand ,(f 'r) ,(f 'g))) (f x))))))
				(form 'rec (ilist r b gk) next
					(λ (f rest) (to-next next (more f) rest))
					(λ (place u=) (tr u= (cong next (more (λ (x) (sym (place x))))))))))
		(theorem F lmIf ((P O A B C G K class) (s e u set) (ha #"xSet A") (hb #"xSet B") (hc #"xSet C") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev (lm_if A B C) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_ev A G (pr (lm_kIf B C G) K))"
			(plain 'if (ilist a b c gk) '(0 a g (1 b c . g) . k)))
		(theorem F lmCall ((P O A G K class) (s e u set) (ha #"xSet A") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev (lm_call A) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_ev A G (pr lm_kCall K))"
			(plain 'call (cons a gk) '(0 a g (0 . 0) . k)))
		(theorem F lmEnd ((P O G K class) (s e u set) (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev lm_end G K -> (lm_go P O s e u <-> e = mz /\ u = lm_rt (lm_one lm_nil) K)"
			(plain 'end gk '(1 (2 (0 . 0) 0 . 0) . k)))
		(theorem F lmArg ((P O A B G K class) (s e u set) (ha #"xSet A") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev (lm_arg A B) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_ev A G (pr (lm_kArg B G) K))"
			(plain 'arg (ilist a b gk) '(0 a g (2 b . g) . k)))
		(theorem F lmSeq ((P O A B G K class) (s e u set) (ha #"xSet A") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_ev (lm_seq A B) G K -> (lm_go P O s e u <-> e = mz /\ u = lm_ev A G (pr (lm_kSeq B G) K))"
			(plain 'seq (ilist a b gk) '(0 a g (5 b . g) . k)))

		(theorem F lmRtArg ((P O V B G K class) (s e u set) (hv #"xSet V") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_rt (lm_one V) (pr (lm_kArg B G) K) -> (lm_go P O s e u <-> e = mz /\ u = lm_ev B G (pr (lm_kRest V) K))"
			(plain 'rarg (ilist b g vk) '(0 b g (3 . v) . k)))
		(theorem F lmRtRest ((P O A V K class) (s e u set) (ha #"xSet A") (hv #"xSet V") (hk #"xSet K"))
			#"s = lm_rt (lm_one V) (pr (lm_kRest A) K) -> (lm_go P O s e u <-> e = mz /\ u = lm_rt (lm_one (lm_pair A V)) K)"
			(plain 'rrest (cons a vk) '(1 (2 (2 a . v) 0 . 0) . k)))
		(theorem F lmRtSeq ((P O V B G K class) (s e u set) (hv #"xSet V") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_rt (lm_one V) (pr (lm_kSeq B G) K) -> (lm_go P O s e u <-> e = mz /\ u = lm_ev B G K)"
			(plain 'rseq (ilist b g vk) '(0 b g . k)))
		(theorem F lmRtThen ((P O V F K class) (s e u set) (hv #"xSet V") (hf #"xSet F") (hk #"xSet K"))
			#"s = lm_rt (lm_one V) (pr (lm_kThen F) K) -> (lm_go P O s e u <-> e = mz /\ u = lm_ap F (lm_one V) (pr lm_kRun K))"
			(plain 'rthen (cons f vk) '(2 f (2 v 0 . 0) (6 . 0) . k)))
		(theorem F lmRtCall ((P O F A K class) (s e u set) (hf #"xSet F") (ha #"xSet A") (hk #"xSet K"))
			#"s = lm_rt (lm_one (lm_pair F A)) (pr lm_kCall K) -> (lm_go P O s e u <-> e = mz /\ u = lm_ap F A K)"
			(lets ((next '(2 f a . k)) (v `(2 ,(cdr f) . ,(cdr a))) (m (list (cons 'v v) f a k)))
				(form 'rcall m next
					(λ (g rest)
						(let ((l (meet v '(2 f . a) (tr (g 'v) (fst rest)))))
							(to-next next (λ (x) (if (eq? x 'k) (g x) ((bound l) x))) (snd rest))))
					(λ (place u=)
						`(iand ,(tr (place 'v) (cong '(2 f . a) (λ (x) (sym (place x))))) ,(from-next next place u=))))))
		(define ifs (list b c g k))
		(theorem F lmTrue ((P O V B C G K class) (s e u set) (hv #"xSet V") (hb #"xSet B") (hc #"xSet C") (hg #"xSet G") (hk #"xSet K")
				(ne #"~ V = lm_false"))
			#"s = lm_rt (lm_one V) (pr (lm_kIf B C G) K) -> (lm_go P O s e u <-> e = mz /\ u = lm_ev B G K)"
			(let ((next '(0 b g . k)))
				(form 'rif (cons (car vk) ifs) next
					(λ (f rest)
						(cases* rest (to-next next (λ (x) (down (f x))) (snd 'anr)) `(sylc absurd (La1i ne) ,(tr (down (f 'v)) (fst 'anr)))))
					(λ (place u=) `(orld (iand (mpbird (noteqd (Lsyl Teqeq1 ,(place 'v))) (La1i ne)) ,(from-next next place u=)))))))
		(theorem F lmFalse ((P O B C G K class) (s e u set) (hb #"xSet B") (hc #"xSet C") (hg #"xSet G") (hk #"xSet K"))
			#"s = lm_rt (lm_one lm_false) (pr (lm_kIf B C G) K) -> (lm_go P O s e u <-> e = mz /\ u = lm_ev C G K)"
			(let ((next '(0 c g . k)))
				(form 'rif (cons '(v 1 . 0) ifs) next
					(λ (f rest)
						(cases* rest `(sylc absurd ,(fst 'anr) ,(sym (down (f 'v)))) (to-next next (λ (x) (down (f x))) (snd 'anr))))
					(λ (place u=) `(orrd (iand ,(place 'v) ,(from-next next place u=)))))))

		(theorem F lmClo ((bound h set) (P O Q B R G A K H class) (s e u set) (hq #"xSet Q") (hb #"xSet B") (hr #"xSet R") (hg #"xSet G")
				(ha #"xSet A") (hk #"xSet K") (hh #"xSet H") (m #"lm_binds Q A (lm_recEnv R G) h <-> h = H"))
			#"s = lm_ap (lm_clo Q B R G) A K -> (lm_go P O s e u <-> e = mz /\ u = lm_ev B H K)"
			(let ((next '(0 b h . k))
					(moved (λ (f p) `(mpbid (Lsyl lmBindsC (iand (iand ,(f 'q) ,(f 'a)) (iand (Lsyl lmRecC (iand ,(f 'r) ,(f 'g))) ,refl))) ,p))))
				(form 'clo (ilist (cons 'q (the 'Q 'hq)) (cons 'h (the 'H 'hh)) r a b gk) next
					(λ (f rest)
						(to-next next
							(λ (x) (if (eq? x 'h) (sym `(Lsyl (bi1i m) ,(moved (λ (x) (sym (f x))) (fst rest)))) (f x)))
							(snd rest)))
					(λ (place u=) `(iand ,(moved (λ (x) (sym (place x))) `(Lsyl (bi2i m) ,(place 'h))) ,(from-next next place u=))))))

		# -- The runner. The action KEY with the names as M says: IN proves the right side from the equations and the rest of the case,
		# OUT the rest from the places of the names, D facts behind s = ST /\ the right side, whose proof is (up D) of RIGHT
		(define (action key m in out)
			(lets ((c (assq key actions)) (v (inst (caddr c) m)) (st (inst running (cons (cons 'v v) m)))
					(names (remove (λ (x) (not (assq x (cons (cons 'v v) m)))) (append '(v k) (cadr c)))) (d (length names))
					(place (λ (x) (at d (+ 1 (spot x names))))) (is (λ (x) (sym (place x)))))
				(list
					(inverted st #false
						(λ (c f)
							(let ((l (meet v (caddr c) (tr (f 'v) (fst 'anr)))))
								(or (clashed l) (in (λ (x) (if (eq? x 'k) (f x) ((bound l) x))) (snd 'anr)))))
						#false)
					(λ (state)
						`(orrd (orld ,(wits (map (λ (x) (list x (tset (cdr (assq x (cons (cons 'v v) m)))))) names)
							(ex '(v k)
								`(iand ,(tr (downs d state) (cong running is))
									,(nth-or (spot c actions) 3 (ex (cadr c) `(iand ,(tr (place 'v) (cong (caddr c) is)) ,(out place d)))))))))))))
		(define (silent key m next)
			(let ((p (action key m
					(λ (f rest) `(iand ,(fst rest) ,(to-next next f (snd rest))))
					(λ (place d) `(iand ,(downs d (fst 'anr)) ,(from-next next place (downs d (snd 'anr))))))))
				(with-dummies ,(map (λ (x) (string->symbol (str "d" x))) (remove (λ (x) (assq x m)) '(w m f n a)))
					`(ibid (exp ,(car p)) (exp ,((cadr p) 'anl))))))
		(theorem F lmRunPure ((P O W K class) (s e u set) (hw #"xSet W") (hk #"xSet K"))
			#"s = lm_rt (lm_one (la_pure W)) (pr lm_kRun K) -> (lm_go P O s e u <-> e = mz /\ u = lm_rt (lm_one W) K)"
			(silent 'pure (list (cons 'w (the 'W 'hw)) k) '(1 (2 w 0 . 0) . k)))
		(theorem F lmRunBind ((P O M F K class) (s e u set) (hm #"xSet M") (hf #"xSet F") (hk #"xSet K"))
			#"s = lm_rt (lm_one (la_bind M F)) (pr lm_kRun K) -> (lm_go P O s e u <-> e = mz /\ u = lm_rt (lm_one M) (pr lm_kRun (pr (lm_kThen F) K)))"
			(silent 'bind (list (cons 'm (the 'M 'hm)) f k) '(1 (2 m 0 . 0) (6 . 0) (7 . f) . k)))
		(def F local lmAfter ((W K U class)) wff #"W = mz /\ U = mz \/ ~ W = mz /\ U = lm_rt W K")
		(theorem F lmAfterC ((V W J K U class)) #"V = W /\ J = K -> (lmAfter V J U <-> lmAfter W K U)" (proof (by congr)))
		(theorem F lmRunOp ((bound z set) (P O N A K class) (s e u set) (hn #"xSet N") (ha #"xSet A") (hk #"xSet K"))
			#"s = lm_rt (lm_one (la_op N A)) (pr lm_kRun K) -> (lm_go P O s e u <-> E. z (pr N (pr A (pr e z)) e. O /\ lmAfter z K u))"
			(lets ((row (λ (n= a= w= p) `(sylc xElL (sylc xPairEq ,n= (sylc xPairEq ,a= (sylc xPairEq ,refl ,w=))) ,p)))
					(goes (λ (w= k= p) `(mpbid (Lsyl lmAfterC (iand ,w= ,k=)) ,p)))
					(p (action 'op (list (cons 'n (the 'N 'hn)) a k '(w . z))
						(λ (f rest)
							`(!! xPut z xSetS
								(iand ,(row (down (sym (f 'n))) (down (sym (f 'a))) (sym 'anr) (down (fst rest)))
									,(goes (sym 'anr) (down (sym (f 'k))) (down (snd rest))))))
						(λ (place d)
							`(iand ,(row (sym (place 'n)) (sym (place 'a)) (sym (place 'w)) (downs d (fst 'anr)))
								,(goes (sym (place 'w)) (sym (place 'k)) (downs d (snd 'anr))))))))
				(with-dummies (dm df) `(ibid (exp ,(car p)) (Lcom12 ,(el-ex '(z) (leaf ((cadr p) 'anl))))))))
		(theorem F lmRtEnd ((P O V class) (s e u set) (hv #"xSet V")) #"s = lm_rt (lm_one V) mz -> (lm_go P O s e u <-> e = lm_ok /\ u = mz)"
			`(ibid
				(exp ,(inverted `(1 (2 ,(the 'V 'hv) 0 . 0) . 0) #false #false (λ (f rest) rest)))
				(exp (orrd (orrd ,(wits '((v hv)) (ex '(v) `(iand ,(tr (up 2) (cong ending (λ (_) (sym 'anr)))) ,(at 2 1)))))))))

		# A state that no rule takes
		(theorem F lmBadGo ((P O class) (s e t set) (Q wff)) #"s = lm_ap lm_nil lm_nil mz /\ lm_go P O s e t -> Q"
			(invert '(2 (0 . 0) (0 . 0) . 0) #false))

		# -- A step, an error, a silent step
		(def F local lmErr ((P O class) (s e t set) (dummy f u m n set)) wff
			#"(~ s = mz /\ ~ E. f E. u lm_go P O s f u) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz)")
		(theorem F lmGoC ((P O S E T S2 E2 T2 class)) #"(S = S2 /\ E = E2) /\ T = T2 -> (lm_go P O S E T <-> lm_go P O S2 E2 T2)" (proof (by congr)))
		(theorem F lmErrC ((P O class) (s e t s2 e2 t2 set)) #"(s = s2 /\ e = e2) /\ t = t2 -> (lmErr P O s e t <-> lmErr P O s2 e2 t2)" (proof (by congr)))
		(def F local lmStepP ((P O class) (s y set) (dummy e t set)) wff #"E. e E. t (y = pr e t /\ (lm_go P O s e t \/ lmErr P O s e t))")
		(theorem F lmStepEdge ((P O class) (s y set)) #"iterEdge s y (lm_step P O) <-> lmStepP P O s y"
			(let ((same `(iand (iand ,(eqs 'anl) ,refl) ,refl)))
				(with-dummies (d1 d2 d3 d4)
					`(!! relationAt a b @ exp @ !! exeqd e @ !! exeqd t @ aneqd (Lsyl Teqeq1 ,(eqs 'anr)) (oreqd (Lsyl lmGoC ,same) (Lsyl lmErrC ,same))))))
		(theorem F lmStepAt ((P O S class) (s e t set) (hs #"xSet S")) #"s = S -> (pr S (pr e t) e. lm_step P O <-> lm_go P O s e t \/ lmErr P O s e t)"
			`(ibid
				(exp
					,(wits `((y ,(tset '(e . t))))
						(el `(Lsyl (bi1i lmStepEdge) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,(sym (fst (up 1))) ,(sym 'anr)) ,(snd (up 1)))))
							(el-ex '(e1 t1)
								(leaf
									(lets ((l `(xInjD xSetS xSetS xSetS xSetS ,(tr2 (at 2 1) (fst 'anr)))) (same `(iand (iand ,refl ,(fst l)) ,(snd l))))
										`(mpbird (oreqd (Lsyl lmGoC ,same) (Lsyl lmErrC ,same)) ,(snd 'anr))))))))
				(exp
					,(wits `((y ,(tset '(e . t))) (e1 ,V) (t1 ,V))
						`(sylc xElL (sylc xPairEq ,(fst (up 3)) ,(at 3 1)) @ Lsyl (bi1i xEdge) @ Lsyl (bi2i lmStepEdge)
							,(ex '(e1 t1)
								(let ((same `(iand (iand ,refl ,(at 3 2)) ,(at 3 3))))
									`(iand ,(tr (at 3 1) `(sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3))))
										(mpbird (oreqd (Lsyl lmGoC ,same) (Lsyl lmErrC ,same)) ,(snd (up 3)))))))))))
		(theorem F lmInC ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid xElL (Lsyl xElL (opsSym Lid))))
		(theorem F lmQuietAt ((P class) (s t set) (bound e set)) #"iterEdge s t (lm_quiet P) <-> E. e (e = mz /\ lm_go P mz s e t)"
			(let ((edge `(!! relationAt a b (exp (Lsyl lmInC (sylc xPairEq ,(eqs 'anl) (sylc xPairEq ,refl ,(eqs 'anr))))))))
				(with-dummies (d1 d2) `(ibii
					(!! xPut e ,(num-set 0)
						(iand anr
							,(cases* `(mpbid (Lsyl (lmStepAt xSetS) (La1i mEqId)) (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) (Lsyl (bi1i ,edge) anl)))
								'anr
								(el '(Lsyl anl (Lsyl anr anr))
									(el-ex '(m n) (leaf `(sylc absurd (La1i (xPairNe ,(num-set 1))) ,(tr2 (snd 'anr) (snd (up 2))))))))))
					(!! eex e (Lsyl (bi2i ,edge) (sylc xElL (sylc xPairEq ,refl (sylc xPairEq anl ,refl))
						(mpbird (Lsyl (lmStepAt xSetS) (La1i mEqId)) (orld anr)))))))))
		(theorem F lmNext ((P S T class) (s t set) (bound e set) (h #"s = S -> (lm_go P mz s e t <-> e = mz /\ t = T)"))
			#"s = S -> (iterEdge s t (lm_quiet P) <-> t = T)"
			`(bitrd (La1i (!! lmQuietAt e))
				(ibid (Lcom12 ,(el-ex '(e) (leaf (snd '(mpbid (Lsyl h anl) (Lsyl anr anr))))))
					(exp (!! xPut e ,(num-set 0) (iand anr (mpbird (Lsyl h ,(up 2)) (iand anr ,(snd (up 1))))))))))
		(theorem F lmStop ((P V class) (s t set) (hv #"xSet V")) #"s = lm_rt (lm_one V) mz -> ~ iterEdge s t (lm_quiet P)"
			`(Lsyl inot (exp ,(el '(Lsyl (bi1i (!! lmQuietAt e1)) anr)
				(el-ex '(e1) (leaf `(sylc absurd (La1i (xPairNe ,(num-set 0))) ,(tr2 (fst `(mpbid (Lsyl (lmRtEnd hv) ,(up 2)) ,(snd 'anr))) (fst 'anr)))))))))))
