# The cut of a run of the free machine into that of an expression and what is done with its value: `lfcS K S T` says that the state T is
# S with K put behind all that waits in it, also in the states that a `lf_kLook` keeps
(define-library (frontend lisp source free-cut)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem add-lifted)
		(only (frontend lisp source once) grows)
		(prefix (only (frontend lisp source free-relation) F) frontend/lisp/source/free-relation:)
		(prefix (only (frontend lisp push recs) F) frontend/lisp/push/recs:)
		(prefix (only (model follow) F) model/follow:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-cut"))
		(import-unit F frontend/lisp/source/free-relation:F)
		(import-unit F frontend/lisp/push/recs:F)
		(import-unit F model/follow:F)

		# -- The rules. A frame is a waiting form but `lf_kLook`, behind which nothing waits
		(def F local lfcLow ((N class)) wff #"((N = mz \/ N = u1) \/ (N = u2 \/ N = Tb1 u1)) \/ ((N = u4 \/ N = Tb1 u2) \/ (N = Tb0 (Tb1 u1) \/ N = Tb1 (Tb1 u1)))")
		(def F local lfcFrame ((D class) (dummy n x set)) wff #"E. n E. x (D = pr n x /\ lfcLow n)")
		(def F local lfcEnd ((S class) (dummy a set)) wff #"E. a S = lm_rt a mz")
		(def F local lfcRow ((K class) (i y set) (dummy a d e f g r s t u w set)) wff
			(flat #"y = pr mz (pr mz K) \/ E. d E. u E. w ((pr mz (pr u w) e. i /\ lfcFrame d) /\ y = pr mz (pr (pr d u) (pr d w))) \/
				E. r E. s E. t ((pr u1 (pr s t) e. i /\ ~ lfcEnd s) /\ y = pr mz (pr (pr (lf_kLook r s) mz) (pr (lf_kLook r t) mz))) \/
				E. e E. g E. u E. w (pr mz (pr u w) e. i /\ y = pr u1 (pr (lm_ev e g u) (lm_ev e g w))) \/
				E. a E. u E. w (pr mz (pr u w) e. i /\ y = pr u1 (pr (lm_rt a u) (lm_rt a w))) \/
				E. f E. a E. u E. w (pr mz (pr u w) e. i /\ y = pr u1 (pr (lm_ap f a u) (lm_ap f a w)))"))
		(def F local lfcRule ((K class) (dummy i y set)) class #"relationClass i y (lfcRow K i y)")
		(theorem F lfcRowC ((K class) (i y j x set)) #"i = j /\ y = x -> (lfcRow K i y <-> lfcRow K j x)" (proof (by congr)))
		(theorem F lfcRowAt ((K class) (i y set)) #"iterEdge i y (lfcRule K) <-> lfcRow K i y" `(!! relationAt i1 y1 @ exp @ Lsyl lfcRowC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lfcFrameC ((D E class)) #"D = E -> (lfcFrame D <-> lfcFrame E)" (proof (by congr)))
		(theorem F lfcEndC ((D E class)) #"D = E -> (lfcEnd D <-> lfcEnd E)" (proof (by congr)))
		(theorem F lfcRowMore ((k r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lfcRow k r y -> lfcRow k s y"
			(proof (by decide lfcFrame lfcEnd (same lfcFrameC lfcEndC))))
		(theorem F lfcMono ((k set)) #"sx_mono (lfcRule k)" (grows 'lfcRowAt 'lfcRowMore))
		(def F local lfcK ((K U W class)) wff #"sx_ind (lfcRule K) (pr mz (pr U W))")
		(def F local lfcS ((K S T class)) wff #"sx_ind (lfcRule K) (pr u1 (pr S T))")
		(theorem F lfcKC ((K S T L U V class)) #"K = L /\ (S = U /\ T = V) -> (lfcK K S T <-> lfcK L U V)" (proof (by congr)))
		(theorem F lfcSC ((K S T L U V class)) #"K = L /\ (S = U /\ T = V) -> (lfcS K S T <-> lfcS L U V)" (proof (by congr)))

		# -- What the rules make
		(theorem F lfcLeaf ((G wff) (k set) (Y class) (bound y i set) (hy #"xSet Y") (h #"G /\ y = Y -> lfcRow k i y")) #"G -> sx_ind (lfcRule k) Y"
			'(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfcRowAt) h)))) Lid (La1i hy)))
		(define closed '(lfcFrame lfcEnd lfcK lfcS (same lfcFrameC lfcEndC lfcKC lfcSC)))
		(define F (add-theorem F 'lfcAtEmpty '((k y i set)) #"mz = mz /\ y = pr mz (pr mz k) -> lfcRow k i y" `(:steps (by decide ,@closed))))
		(theorem F lfcInEmpty ((k set)) #"lfcK k mz k" `(ax_mp mEqId (!! lfcLeaf y i ,(tset '(0 0 . k)) lfcAtEmpty)))
		# NAME: GIVEN -> what has the text Y and the tuple SET, from the one with the text NEAR, which FROM gets from GIVEN
		(define (add-in u name names given near from y set)
			(let ((at (string->symbol (str name "At"))))
				(add-theorem
					(add-theorem u at (list (append names '(k x1 z1 w1 y1 i1 set)))
						(str "((((((" given " /\\ x1 = " near ") /\\ z1 = " near ") /\\ w1 = " near ") /\\ y1 = " y ") /\\ x1 es. i1) /\\ z1 es. i1) /\\ w1 es. i1 -> lfcRow k i1 y1")
						`(:steps (by decide ,@closed)))
					name (list (append names '(k set))) (str given " -> sx_ind (lfcRule k) (" y ")")
					`(!! lfrCloseAny x1 z1 w1 y1 i1 ,(tset set) (iand ,from (iand ,from ,from)) (Lsyl (bi2i lfcRowAt) ,at)))))
		(define pr-uw "pr mz (pr u w)")
		(define F (add-in F 'lfcInFrame '(d u w) "(lfcK k u w /\\ lfcFrame d)" pr-uw 'anl "pr mz (pr (pr d u) (pr d w))" '(0 (d . u) d . w)))
		(define F
			(add-in F 'lfcInLook '(r s t) "(lfcS k s t /\\ ~ lfcEnd s)" "pr u1 (pr s t)" 'anl "pr mz (pr (pr (lf_kLook r s) mz) (pr (lf_kLook r t) mz))"
				'(0 ((8 r . s) . 0) (8 r . t) . 0)))
		(define F (add-in F 'lfcInEv '(e g u w) "lfcK k u w" pr-uw 'Lid "pr u1 (pr (lm_ev e g u) (lm_ev e g w))" '(1 (0 e g . u) 0 e g . w)))
		(define F (add-in F 'lfcInRt '(a u w) "lfcK k u w" pr-uw 'Lid "pr u1 (pr (lm_rt a u) (lm_rt a w))" '(1 (1 a . u) 1 a . w)))
		(define F (add-in F 'lfcInAp '(f a u w) "lfcK k u w" pr-uw 'Lid "pr u1 (pr (lm_ap f a u) (lm_ap f a w))" '(1 (2 f a . u) 2 f a . w)))

		# -- And what it was made of
		(define (by-inverse step) `(!! sxuInv x1 j1 z1 lfcMono (Lsyl (!! ,step z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfcRowAt) ,(snd 'anl))) anr))))
		(define (from-rules x) (str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf (lfcRule k)) /\\ lfcRow k j1 x1) /\\ x1 = " x " -> "))
		(def F local lfcOnes ((K S T class) (dummy a b c d e f g p q u w set)) wff
			(flat #"E. e E. g E. u E. w ((S = lm_ev e g u /\ T = lm_ev e g w) /\ lfcK K u w) \/ E. a E. b E. c ((S = lm_rt a b /\ T = lm_rt a c) /\ lfcK K b c) \/
				E. f E. d E. p E. q ((S = lm_ap f d p /\ T = lm_ap f d q) /\ lfcK K p q)"))
		(define F
			(add-theorem F 'lfcFromOnes '((k s t x1 j1 set) (bound z1 set)) (str (from-rules "pr u1 (pr s t)") "lfcOnes k s t") `(:steps (by decide ,@closed))))
		(theorem F lfcOfS ((k s t set)) #"lfcS k s t -> lfcOnes k s t" (by-inverse 'lfcFromOnes))
		(def F local lfcPushed ((K U D W class) (dummy r s t x set)) wff
			(flat #"(U = mz /\ K = pr D W) \/ E. x ((U = pr D x /\ lfcK K x W) /\ lfcFrame D) \/
				E. r E. s E. t ((U = pr (lf_kLook r s) mz /\ (D = lf_kLook r t /\ W = mz)) /\ (lfcS K s t /\ ~ lfcEnd s))"))
		(define F
			(add-theorem F 'lfcFromPushed '((k u d w x1 j1 set) (bound z1 set)) (str (from-rules "pr mz (pr u (pr d w))") "lfcPushed k u d w") `(:steps (by decide ,@closed))))
		(theorem F lfcOfPush ((k u d w set)) #"lfcK k u (pr d w) -> lfcPushed k u d w" (by-inverse 'lfcFromPushed))
		(define F
			(add-lifted F 'lfcByPush 'lfcOfPush '(k u d w) (λ (on) (str "lfcK " (on 'k) " " (on 'u) " (pr " (on 'd) " " (on 'w) ")"))
				(λ (on) (str "lfcPushed " (on 'k) " " (on 'u) " " (on 'd) " " (on 'w)))))

		# -- `lfcByNAME`: from the equation y = T, where T is a state behind which K was put, what y has without K. `lfcTo y` marks the y for `decide`
		(def F local lfcTo ((Y class)) wff #"Y = Y")
		(def F local lfcOver ((K X Y class) (dummy x set)) wff #"E. x (x = X /\ lfcS K x Y)")
		(theorem F lfcToC ((X Y class)) #"X = Y -> (lfcTo X <-> lfcTo Y)" (proof (by congr)))
		(define (upper x) (string->symbol (list->string (map (λ (c) (- c 32)) (string->list (symbol->string x))))))
		(define (and-all l) (cond ((null? (cdr l)) (car l)) (else (str "(" (car l) " /\\ " (and-all (cdr l)) ")"))))
		(define (raise names) (λ (t) (let loop ((t t)) (cond ((pair? t) (cons (loop (car t)) (loop (cdr t)))) ((memq t names) (upper t)) (else t)))))
		# as `add-lifted`, with that the classes are sets behind GIVEN, whose equation tells `decide` what they are
		(define (add-raised u name from names given made)
			(let ((low (string->symbol (str name "Low"))) (on (raise names)))
				(add-theorem (add-lifted u low from names given made) name (list (append (map upper names) '(class)))
					(str (given on) " /\\ " (and-all (map (λ (x) (str "xSet " (upper x))) names)) " -> " (made on))
					`(Lsyl ,low (iand anr anl)))))
		(define (text t) (if (pair? t) (str "(" (foldr (λ (x s) (if (equal? s "") x (str x " " s))) "" (map text t)) ")") (str t)))
		(define (all-sets ts)
			(let loop ((ps (map (λ (t) `(La1i ,(if (symbol? t) (list '! 'xSetS t) (tset t)))) ts))) (if (null? (cdr ps)) (car ps) `(iand ,(car ps) ,(loop (cdr ps))))))
		(define F
			(fold
				(λ (u row)
					(let ((name (car row)) (names (cadr row)) (state (caddr row)))
						(add-lifted u (string->symbol (str "lfcMk" name)) (string->symbol (str "lfcIn" name)) (append names '(u w k)) (λ (on) (str "lfcK " (on 'k) " " (on 'u) " " (on 'w)))
							(λ (on) (str "sx_ind (lfcRule " (on 'k) ") (pr u1 (pr " (text (on (append state '(u)))) " " (text (on (append state '(w)))) "))")))))
				(add-lifted F 'lfcMkFrame 'lfcInFrame '(d u w k) (λ (on) (str "(lfcK " (on 'k) " " (on 'u) " " (on 'w) " /\\ lfcFrame " (on 'd) ")"))
					(λ (on) (str "sx_ind (lfcRule " (on 'k) ") (pr mz (pr (pr " (on 'd) " " (on 'u) ") (pr " (on 'd) " " (on 'w) ")))")))
				'(("Ev" (e g) (lm_ev e g)) ("Rt" (a) (lm_rt a)) ("Ap" (f a) (lm_ap f a)))))
		(define tags '(mz u1 u2 (Tb1 u1) u4 (Tb1 u2) (Tb0 (Tb1 u1)) (Tb1 (Tb1 u1))))
		(define (tag-name what n) (string->symbol (str what n)))
		(define F
			(fold
				(λ (u n)
					(let ((says (λ (x) (str "mz = mz -> lfcFrame (pr " (text (lref tags n)) " " x ")"))))
						(add-theorem (add-theorem u (tag-name 'lfcFrame n) '((x set)) (says "x") '(:steps (by decide))) (tag-name 'lfcBare n) '() (says "mz") '(:steps (by decide)))))
				F (iota 0 1 8)))
		# NAME, the state FORM as a function of what waits, its tuple TUPLE, the lemma IN for it, its names NAMES and the frames before what waits, each a
		# tag with its content, a name or 0
		(define (add-over u name form tuple in names frames)
			(lets ((push (λ (last) (foldr (λ (d l) (list 'pr (list 'pr (lref tags (car d)) (if (number? (cdr d)) 'mz (cdr d))) l)) last frames)))
					(push-set (λ (last) (foldr cons last frames)))
					(all (append names (append (filter symbol? (map cdr frames)) '(k u w y)))) (from (string->symbol (str "lfcOf" name)))
					(given (λ (on) (str "((lfcTo " (on 'y) " /\\ lfcK " (on 'k) " " (on 'u) " " (on 'w) ") /\\ " (on 'y) " = " (text (on (form (push 'w)))) ")")))
					(made (λ (on) (str "lfcOver " (on 'k) " " (text (on (form (push 'u)))) " " (on 'y))))
					(frame (λ (d) `(La1i (ax_mp mEqId ,(tag-name (if (number? (cdr d)) 'lfcBare 'lfcFrame) (car d))))))
					(waits
						(let loop ((ds frames))
							(if (null? ds)
								(snd '(Lsyl anl anl))
								`(Lsyl lfcMkFrame (iand ,(all-sets (list (car ds) (foldr cons 'u (cdr ds)) (foldr cons 'w (cdr ds)) 'k)) (iand ,(loop (cdr ds)) ,(frame (car ds))))))))
					(u (add-theorem u from (list (append all '(set))) (str (given (λ (t) t)) " -> " (made (λ (t) t)))
							`(!! xPut x ,(tset (tuple (push-set 'u)))
								(iand anr (mpbird (Lsyl lfcSC (iand ,refl (iand anr ,(snd 'anl))))
									(Lsyl ,in (iand ,(all-sets (append names (list (push-set 'u) (push-set 'w) 'k))) ,waits))))))))
				(add-raised u (string->symbol (str "lfcBy" name)) from all given made)))
		(define (ev k) (list 'lm_ev 'e 'g k))
		(define (rt k) (list 'lm_rt 'a k))
		(define (ap k) (list 'lm_ap 'f 'a k))
		(define F
			(fold (λ (u row) (apply add-over (cons u row))) F
				(append
					(list (list "Ev" ev (λ (k) (ilist 0 'e 'g k)) 'lfcMkEv '(e g) '()) (list "Rt" rt (λ (k) (ilist 1 'a k)) 'lfcMkRt '(a) '())
						(list "RtRun" rt (λ (k) (ilist 1 'a k)) 'lfcMkRt '(a) '((6 . 0) (7 . b))) (list "Ap" ap (λ (k) (ilist 2 'f 'a k)) 'lfcMkAp '(f a) '())
						(list "ApRecv" ap (λ (k) (ilist 2 'f 'a k)) 'lfcMkAp '(f a) '((4 . b))) (list "ApRun" ap (λ (k) (ilist 2 'f 'a k)) 'lfcMkAp '(f a) '((6 . 0))))
					(map (λ (d) (list (str "Ev" (car d)) ev (λ (k) (ilist 0 'e 'g k)) 'lfcMkEv '(e g) (list d))) '((0 . 0) (1 . b) (2 . b) (3 . b) (5 . b))))))
		(theorem F lfcOfLook ((e g r s t k y set)) #"(lfcTo y /\ lfcS k s t) /\ (y = lm_ev e g (pr (lf_kLook r t) mz) /\ ~ lfcEnd s) -> lfcOver k (lm_ev e g (pr (lf_kLook r s) mz)) y"
			`(!! xPut x ,(tset '(0 e g (8 r . s) . 0))
				(iand anr (mpbird (Lsyl lfcSC (iand ,refl (iand anr ,(fst (snd 'anl)))))
					(Lsyl lfcMkEv (iand ,(all-sets '(e g ((8 r . s) . 0) ((8 r . t) . 0) k)) (Lsyl lfcInLook (iand ,(snd '(Lsyl anl anl)) ,(snd (snd 'anl))))))))))
		(define F
			(add-raised F 'lfcByLook 'lfcOfLook '(e g r s t k y)
				(λ (on) (str "((lfcTo " (on 'y) " /\\ lfcS " (on 'k) " " (on 's) " " (on 't) ") /\\ (" (on 'y) " = " (text (on '(lm_ev e g (pr (lf_kLook r t) mz)))) " /\\ ~ lfcEnd " (on 's) "))"))
				(λ (on) (str "lfcOver " (on 'k) " " (text (on '(lm_ev e g (pr (lf_kLook r s) mz)))) " " (on 'y)))))

		(theorem F lfcOfMarked ((k s t set)) #"lfcTo s /\ lfcS k s t -> lfcOnes k s t" '(Lsyl lfcOfS anr))

		(theorem F lfcRecSetC ((A B C D class)) #"A = C /\ B = D -> (xSet (lm_recEnv A B) <-> xSet (lm_recEnv C D))" (proof (by congr)))
		(theorem F lfcRecSet ((R G class) (hr #"xSet R") (hg #"xSet G")) #"xSet (lm_recEnv R G)"
			'(ax_mp tru (!! opsUse r (La1i hr) (!! opsUse g (La1i hg) (mpbid (Lsyl lfcRecSetC (iand (Lsyl anr anl) anr)) (La1i lpbSet))))))

		# -- A step of T, which is S with K put behind, is one of S, unless S has given its value
		(define (add-cut u name binders stmt . more)
			(let ((under (λ (tag) (foldr append '() (map cdr (filter (λ (x) (and (pair? x) (eq? (car x) tag))) more))))))
				(add-theorem u name binders stmt
					`(:steps (by decide lfcEnd lfcK lfcS lfcTo ,@(remove pair? more)
						(through lfcOfMarked lfcByPush lfcByEv lfcByEv0 lfcByEv1 lfcByEv2 lfcByEv3 lfcByEv5 lfcByRt lfcByRtRun lfcByAp lfcByApRecv lfcByApRun lfcByLook ,@(under 'through))
						(back ,@(under 'back)) (sets lfcRecSet) (same lfcEndC lfcKC lfcSC lfcToC ,@(under 'same)))))))
		(define (add-back u name binders params step . more)
			(lets ((ends (string->symbol (str name "To"))) (args (foldr (λ (x s) (str x " " s)) "" params)))
				(apply add-cut
					(ilist
						(put u 'decls
							(cons (list 'def ends 'local
								(def-text ends (append (if (null? params) '() (list (append params '(set)))) '((K S Y class) (dummy x set))) 'wff
									(str "E. x (" (step "S" "x") " /\\ lfcS K x Y)")) #false) (get u 'decls '())))
						name (list (append params (append binders '(k s t y set))))
						(str "((lfcS k s t /\\ (lfcTo s /\\ lfcTo y)) /\\ ~ lfcEnd s) /\\ " (step "t" "y") " -> " ends " " args "k s y") more))))
		(define F (add-back F 'lfcEv '() '() (λ (s t) (str "lm_evStep " s " " t))))
	))
