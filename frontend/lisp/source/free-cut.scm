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
		(prefix (only (frontend lisp source rec-set) F) frontend/lisp/source/rec-set:)
		(prefix (only (model follow) F) model/follow:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-cut"))
		(import-unit F frontend/lisp/source/free-relation:F)
		(import-unit F frontend/lisp/source/rec-set:F)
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
		# the rows for `add-over` and `add-under`
		(define ways
			(append
				(list (list "Ev" ev (λ (k) (ilist 0 'e 'g k)) 'lfcMkEv '(e g) '()) (list "Rt" rt (λ (k) (ilist 1 'a k)) 'lfcMkRt '(a) '())
					(list "RtRun" rt (λ (k) (ilist 1 'a k)) 'lfcMkRt '(a) '((6 . 0) (7 . b))) (list "Ap" ap (λ (k) (ilist 2 'f 'a k)) 'lfcMkAp '(f a) '())
					(list "RtRun0" rt (λ (k) (ilist 1 'a k)) 'lfcMkRt '(a) '((6 . 0)))
					(list "ApRecv" ap (λ (k) (ilist 2 'f 'a k)) 'lfcMkAp '(f a) '((4 . b))) (list "ApRun" ap (λ (k) (ilist 2 'f 'a k)) 'lfcMkAp '(f a) '((6 . 0))))
				(map (λ (d) (list (str "Ev" (car d)) ev (λ (k) (ilist 0 'e 'g k)) 'lfcMkEv '(e g) (list d))) '((0 . 0) (1 . b) (2 . b) (3 . b) (5 . b)))))
		(define F (fold (λ (u row) (apply add-over (cons u row))) F ways))
		(theorem F lfcOfLook ((e g r s t k y set)) #"(lfcTo y /\ lfcS k s t) /\ (y = lm_ev e g (pr (lf_kLook r t) mz) /\ ~ lfcEnd s) -> lfcOver k (lm_ev e g (pr (lf_kLook r s) mz)) y"
			`(!! xPut x ,(tset '(0 e g (8 r . s) . 0))
				(iand anr (mpbird (Lsyl lfcSC (iand ,refl (iand anr ,(fst (snd 'anl)))))
					(Lsyl lfcMkEv (iand ,(all-sets '(e g ((8 r . s) . 0) ((8 r . t) . 0) k)) (Lsyl lfcInLook (iand ,(snd '(Lsyl anl anl)) ,(snd (snd 'anl))))))))))
		(define F
			(add-raised F 'lfcByLook 'lfcOfLook '(e g r s t k y)
				(λ (on) (str "((lfcTo " (on 'y) " /\\ lfcS " (on 'k) " " (on 's) " " (on 't) ") /\\ (" (on 'y) " = " (text (on '(lm_ev e g (pr (lf_kLook r t) mz)))) " /\\ ~ lfcEnd " (on 's) "))"))
				(λ (on) (str "lfcOver " (on 'k) " " (text (on '(lm_ev e g (pr (lf_kLook r s) mz)))) " " (on 'y)))))

		(theorem F lfcOfMarked ((k s t set)) #"lfcTo s /\ lfcS k s t -> lfcOnes k s t" '(Lsyl lfcOfS anr))

		(theorem F lfcRtC ((A B K class)) #"A = B -> lm_rt A K = lm_rt B K" (proof (by congr)))
		(theorem F lfcRecSetC ((A B C D class)) #"A = C /\ B = D -> (xSet (lm_recEnv A B) <-> xSet (lm_recEnv C D))" (proof (by congr)))
		(theorem F lfcRecSet ((R G class) (hr #"xSet R") (hg #"xSet G")) #"xSet (lm_recEnv R G)"
			'(ax_mp tru (!! opsUse r (La1i hr) (!! opsUse g (La1i hg) (mpbid (Lsyl lfcRecSetC (iand (Lsyl anr anl) anr)) (La1i lrsSet))))))

		# -- A step of T, which is S with K put behind, is one of S, unless S has given its value
		(define (add-cut u name binders stmt . more)
			(let ((under (λ (tag) (foldr append '() (map cdr (filter (λ (x) (and (pair? x) (eq? (car x) tag))) more))))))
				(add-theorem u name binders stmt
					`(:steps (by decide lfcEnd lfcK lfcS lfcTo ,@(remove pair? more)
						(through lfcOfMarked lfcByPush lfcByEv lfcByEv0 lfcByEv1 lfcByEv2 lfcByEv3 lfcByEv5 lfcByRt lfcByRtRun lfcByRtRun0 lfcByAp lfcByApRecv lfcByApRun lfcByLook ,@(under 'through))
						(back ,@(under 'back)) (sets lfcRecSet) (same lfcEndC lfcKC lfcSC lfcToC ,@(under 'same)))))))
		(define (add-back u name binders params step . more)
			(lets ((ends (string->symbol (str name "To"))) (args (foldr (λ (x s) (str x " " s)) "" params)))
				(apply add-cut
					(ilist
						(put u 'decls
							(cons (list 'def ends 'local
								(def-text ends (append (if (null? params) '() (list (append (map upper params) '(class)))) '((K S Y class) (dummy x set))) 'wff
									(str "E. x (" (apply step (ilist "S" "x" (map upper params))) " /\\ lfcS K x Y)")) #false) (get u 'decls '())))
						name (list (append params (append binders '(k s t y set))))
						(str "((lfcS k s t /\\ (lfcTo s /\\ lfcTo y)) /\\ ~ lfcEnd s) /\\ " (apply step (ilist "t" "y" params)) " -> " ends " " args "k s y") more))))
		(define F (add-back F 'lfcEv '() '() (λ (s t) (str "lm_evStep " s " " t))))
		(theorem F lfcBackEnd ((s a set)) #"mz = mz /\ s = lm_rt a mz -> lfcEnd s" `(!! xPut x xSetS ,(tr (snd (up 1)) `(Lsyl lfcRtC ,(sym 'anr)))))
		(define F (add-back F 'lfcRt '() '() (λ (s t) (str "lm_rtStep " s " " t)) '(back lfcBackEnd)))
		(theorem F lfcListC ((A B class)) #"A = B -> (lm_isList A <-> lm_isList B)" (proof (by congr)))
		(define F (add-back F 'lfcAp '() '() (λ (s t) (str "lm_apStep " s " " t)) 'lm_binds 'lm_isList '(same lfrBindsC lfcListC)))
		(def F local lfcCalls ((S T class) (dummy n a v k set)) wff
			#"E. n E. a E. v E. k ((S = lm_ap (lm_prim n) a k /\ pr n (pr a (pr mz v)) e. lp_table) /\ (~ v = mz /\ T = lm_rt v k))")
		(define F (add-back F 'lfcCall '() '() (λ (s t) (str "lfcCalls " s " " t))))
		(def F local lfcActs ((S T class) (dummy v k w m f set)) wff
			(flat #"E. v E. k (S = lm_rt (lm_one v) (pr lm_kRun k) /\ (E. w (v = la_pure w /\ T = lm_rt (lm_one w) k) \/
				E. m E. f (v = la_bind m f /\ T = lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) k)))))"))
		(define F (add-back F 'lfcAct '() '() (λ (s t) (str "lfcActs " s " " t)) '(back lfcBackEnd)))
		(theorem F lfcInCallC ((F S V A B G T W C D class)) #"F = G /\ (S = T /\ (V = W /\ (A = C /\ B = D))) -> (lf_inCall F S V A B <-> lf_inCall G T W C D)" (proof (by congr)))
		(theorem F lfcInActionC ((S V A B T W C D class)) #"S = T /\ (V = W /\ (A = C /\ B = D)) -> (lf_inAction S V A B <-> lf_inAction T W C D)" (proof (by congr)))
		(define F
			(add-back F 'lfcLook '() '(r v) (λ (s t r v) (str "lf_looks " r " " v " " s " " t)) 'lf_inCall 'lf_inAction '(back lfcBackEnd) '(same lfcInCallC lfcInActionC)))
		(theorem F lfcOfTo ((s set)) #"lfcTo s" 'mEqId)
		(theorem F lfcLooks ((r v k s t y set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ lf_looks r v t y -> lfcLookTo r v k s y"
			'(Lsyl lfcLook (iand (iand (iand (Lsyl anl anl) (La1i (ax_mp lfcOfTo (ax_mp lfcOfTo ian)))) (Lsyl anr anl)) anr)))
		(define F
			(add-lifted F 'lfcByLooks 'lfcLooks '(r v k s t y) (λ (on) (str "((lfcS " (on 'k) " " (on 's) " " (on 't) " /\\ ~ lfcEnd " (on 's) ") /\\ lf_looks " (on 'r) " " (on 'v) " " (on 't) " " (on 'y) ")"))
				(λ (on) (str "lfcLookTo " (on 'r) " " (on 'v) " " (on 'k) " " (on 's) " " (on 'y)))))

		# -- What is behind a waiting form of S
		(def F local lfcPopped ((K D X W class) (dummy x r s t set)) wff
			(flat #"E. x ((W = pr D x /\ lfcK K X x) /\ lfcFrame D) \/ E. r E. s E. t ((X = mz /\ (D = lf_kLook r s /\ W = pr (lf_kLook r t) mz)) /\ (lfcS K s t /\ ~ lfcEnd s))"))
		(define F
			(add-theorem F 'lfcFromPopped '((k d x w x1 j1 set) (bound z1 set)) (str (from-rules "pr mz (pr (pr d x) w)") "lfcPopped k d x w") `(:steps (by decide ,@closed))))
		(theorem F lfcOfPop ((k d x w set)) #"lfcK k (pr d x) w -> lfcPopped k d x w" (by-inverse 'lfcFromPopped))
		(define F
			(add-lifted F 'lfcByPop 'lfcOfPop '(k d x w) (λ (on) (str "lfcK " (on 'k) " (pr " (on 'd) " " (on 'x) ") " (on 'w)))
				(λ (on) (str "lfcPopped " (on 'k) " " (on 'd) " " (on 'x) " " (on 'w)))))
		(theorem F lfcHoldsC ((A B class)) #"A = B -> (lf_holds A <-> lf_holds B)" (proof (by congr)))
		(def F local lfcOther ((N class)) wff #"~ (N = lp_cons \/ N = lp_type)")
		(theorem F lfcOtherC ((A B class)) #"A = B -> (lfcOther A <-> lfcOther B)" (proof (by congr)))
		# The parts of `lf_early`, with `lfcOther`, which `decide` leaves whole
		(def F local lfcTests ((S class) (dummy b c e g h k n set)) wff
			#"E. e E. g E. k (S = lm_rt (lm_one (lf_sus e g)) k /\ E. b E. c E. h E. n (k = pr (lm_kIf b c h) n \/ k = pr (lm_kSeq b h) n))")
		(def F local lfcTakes ((S class) (dummy a k n set)) wff #"E. n E. a E. k ((S = lm_ap (lm_prim n) a k /\ lfcOther n) /\ lf_holds a)")
		(def F local lfcDoes ((S class) (dummy a k n set)) wff #"E. n E. a E. k (S = lm_rt (lm_one (la_op n a)) (pr lm_kRun k) /\ lf_holds a)")
		(define F
			(fold
				(λ (u of)
					(add-theorem u (string->symbol (str of "To")) '((k s t set)) (str "(lfcS k s t /\\ lfcTo s) /\\ " of " s -> " of " t")
						'(:steps (by decide lfcEnd lfcK lfcS lfcTo lf_holds lfcOther (through lfcOfMarked lfcByPop) (same lfcEndC lfcKC lfcSC lfcToC lfcHoldsC lfcOtherC)))))
				F '("lfcTests" "lfcTakes" "lfcDoes")))
		(theorem F lfcEarlies ((k s t set)) #"lfcS k s t /\ (lfcTests s \/ lfcTakes s \/ lfcDoes s) -> lfcTests t \/ lfcTakes t \/ lfcDoes t"
			# D facts are between that of the state and the case
			(let ((by (λ (to d) `(Lsyl ,to (iand (iand ,(fst (up d)) (La1i lfcOfTo)) anr)))))
				(cases* 'anr `(orld ,(cases* 'anr `(orld ,(by 'lfcTestsTo 2)) `(orrd ,(by 'lfcTakesTo 2)))) `(orrd ,(by 'lfcDoesTo 1)))))
		(theorem F lfcEarly ((k s t set)) #"lfcS k s t /\ lf_early s -> lf_early t" 'lfcEarlies)

		# -- The steps of the free machine alone
		(def F local lfcHead ((V class) (dummy e g set)) wff #"~ E. e E. g V = lf_sus e g")
		(theorem F lfcHeadC ((A B class)) #"A = B -> (lfcHead A <-> lfcHead B)" (proof (by congr)))
		(def F local lfcPasses ((S T class) (dummy a b g k set)) wff
			#"E. a E. b E. g E. k (S = lm_ev (lm_arg a b) g k /\ T = lm_ev b g (pr (lm_kRest (lf_sus a g)) k))")
		(define F (add-back F 'lfcPass '() '() (λ (s t) (str "lfcPasses " s " " t))))
		(def F local lfcWakes ((S T class) (dummy e g k set)) wff #"E. e E. g E. k (S = lm_rt (lm_one (lf_sus e g)) k /\ T = lm_ev e g k)")
		(define F (add-back F 'lfcWake '() '() (λ (s t) (str "lfcWakes " s " " t)) '(back lfcBackEnd)))
		(def F local lfcAsks ((S T class) (dummy e g u set)) wff
			#"E. e E. g E. u (lf_looks (lf_sus e g) mz S u /\ T = lm_ev e g (pr (lf_kLook (lf_sus e g) S) mz))")
		(def F local lfcTold ((S T class) (dummy r t v set)) wff
			#"E. r E. t E. v (S = lm_rt (lm_one v) (pr (lf_kLook r t) mz) /\ (lfcHead v /\ lf_looks r v t T))")
		(theorem F lfcLooksC ((R V S T P U W X class)) #"R = P /\ (V = U /\ (S = W /\ T = X)) -> (lf_looks R V S T <-> lf_looks P U W X)" (proof (by congr)))
		(define F (add-back F 'lfcAsk '() '() (λ (s t) (str "lfcAsks " s " " t)) 'lf_looks '(back lfcBackEnd) '(through lfcByLooks) '(same lfcLooksC)))
		(define F (add-back F 'lfcTell '() '() (λ (s t) (str "lfcTold " s " " t)) 'lf_looks 'lfcHead '(back lfcBackEnd) '(through lfcByLooks) '(same lfcLooksC lfcHeadC)))

		# -- Any quiet step of the free machine
		(theorem F lfcOutPrim ((t e y set)) #"(e = mz /\ ~ y = mz) /\ lm_primStep lp_table t e y -> lfcCalls t y" (proof (by decide)))
		(theorem F lfcToPrim ((s e x set)) #"e = mz /\ lfcCalls s x -> lm_primStep lp_table s e x" (proof (by decide)))
		(theorem F lfcNoRow ((n a e w set)) #"pr n (pr a (pr e w)) e. mz -> mz = u1" '(sylc absurd (La1i lnNot0) Lid))
		(theorem F lfcOutRun ((t e y set)) #"e = mz /\ lm_runStep mz t e y -> lfcActs t y" (proof (by decide (through lfcNoRow))))
		# the parts of `lm_runStep`, for `decide`
		(def F local lfcPure ((V K E T class) (dummy w set)) wff #"E. w (V = la_pure w /\ (E = mz /\ T = lm_rt (lm_one w) K))")
		(def F local lfcBind ((V K E T class) (dummy m f set)) wff #"E. m E. f (V = la_bind m f /\ (E = mz /\ T = lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) K))))")
		(def F local lfcOther3 ((V K E T class) (dummy n a w set)) wff
			#"E. n E. a E. w (V = la_op n a /\ (pr n (pr a (pr E w)) e. mz /\ (w = mz /\ T = mz \/ ~ w = mz /\ T = lm_rt w K)))")
		(def F local lfcRuns ((S E T class) (dummy v k set)) wff
			(flat #"E. v E. k (S = lm_rt (lm_one v) (pr lm_kRun k) /\ (lfcPure v k E T \/ lfcBind v k E T \/ lfcOther3 v k E T))"))
		(theorem F lfcToRuns ((s e x set)) #"e = mz /\ lfcActs s x -> lfcRuns s e x" (proof (by decide lfcOther3)))
		(theorem F lfcToRun ((s e x set)) #"e = mz /\ lfcActs s x -> lm_runStep mz s e x" 'lfcToRuns)
		(def F local lfcLazy ((S T class)) wff #"lfcPasses S T \/ lfcWakes S T \/ lfcAsks S T \/ lfcTold S T")
		(theorem F lfcOutLazy ((s t set)) #"lf_lazyStep s t -> lfcLazy s t" 'Lid)
		(theorem F lfcToLazy ((s t set)) #"lfcLazy s t -> lf_lazyStep s t" 'Lid)
		(theorem F lfcNoEnd ((t e y set)) #"e = mz /\ lm_endStep t e y -> mz = u1" (proof (by decide)))
		(def F local lfcStepTo ((K S Y class) (dummy x set)) wff #"E. x (lfrFreeP S x /\ lfcS K x Y)")
		# the kinds of steps: the lemma, whether the step is the machine's own, how `lf_go` has it, given that `e = mz` is the last fact
		(define machine
			`((lfcEv . ,(λ (p) `(orld (orld (iand anr (orld (orld ,p))))))) (lfcRt . ,(λ (p) `(orld (orld (iand anr (orld (orrd ,p))))))) (lfcAp . ,(λ (p) `(orld (orld (iand anr (orrd ,p))))))
				(lfcCall . ,(λ (p) `(orld (orrd (Lsyl lfcToPrim (iand anr ,p)))))) (lfcAct . ,(λ (p) `(orrd (orld (Lsyl lfcToRun (iand anr ,p))))))))
		(define lazy
			`((lfcPass . ,(λ (p) `(orld (orld (orld ,p))))) (lfcWake . ,(λ (p) `(orld (orld (orrd ,p))))) (lfcAsk . ,(λ (p) `(orld (orrd ,p)))) (lfcTell . ,(λ (p) `(orrd ,p)))))
		(define (add-gos-to u go to made rows given has)
			(fold
				(λ (u row)
					(add-theorem u (string->symbol (str (car row) go)) '((k s y set)) (str given " /\\ " (car row) to " k s y -> " made " k s y")
						(open 'anr
							(list '(x1) `(Lsyl (!! iex x1) (iand (!! xPut e ,(num-set 0) (iand anr ,(has ((cdr row) (fst (at 2 1)))))) ,(snd 'anr)))))))
				u rows))
		(define (add-gos u rows given has) (add-gos-to u "Go" "To" "lfcStepTo" rows given has))
		(define F (add-gos F machine "~ lf_early s" (λ (p) `(orld (iand ,(fst (up 2)) ,p)))))
		(define F (add-gos F lazy "mz = mz" (λ (p) `(orrd (iand anr (Lsyl lfcToLazy ,p))))))
		(theorem F lfcLate ((k s t set)) #"lfcS k s t /\ ~ lf_early t -> ~ lf_early s" '(sylc con3 (Lsyl (exp lfcEarly) anl) anr))
		(theorem F lfcStep ((k s t y set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ (lfrFreeP t y /\ ~ y = mz) -> lfcStepTo k s y"
			(lets
				# the step P of T, D facts behind the premises, as 1 of S
				((back (λ (name d p) `(Lsyl ,name (iand (iand (iand ,(fst (fst (up d))) (La1i (ax_mp lfcOfTo (ax_mp lfcOfTo ian)))) ,(snd (fst (up d)))) ,p))))
					(late (λ (d of) `(Lsyl lfcLate (iand ,(fst (fst (up d))) ,(fst (at d 2))))))
					(own (λ (name d p) `(Lsyl ,(string->symbol (str name "Go")) (iand ,(late d 2) ,(back name d p)))))
					(free (λ (name d) `(Lsyl ,(string->symbol (str name "Go")) (iand (La1i mEqId) ,(back name d 'anr)))))
					(is0 (λ (d) (fst (at d 1)))))
				(open (fst 'anr)
					(list '(e1)
						(cases* (snd 'anr)
							(cases* (snd 'anr)
								(cases* 'anr
									(cases* (snd 'anr) (cases* 'anr (own 'lfcEv 6 'anr) (own 'lfcRt 6 'anr)) (own 'lfcAp 5 'anr))
									(own 'lfcCall 4 `(Lsyl lfcOutPrim (iand (iand ,(is0 4) ,(snd (snd (up 4)))) anr))))
								(cases* 'anr
									(own 'lfcAct 4 `(Lsyl lfcOutRun (iand ,(is0 4) anr)))
									`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfcNoEnd (iand ,(is0 4) anr)))))
							(cases* `(Lsyl lfcOutLazy ,(snd 'anr)) (cases* 'anr (cases* 'anr (free 'lfcPass 5) (free 'lfcWake 5)) (free 'lfcAsk 4)) (free 'lfcTell 3)))))))

		# -- The other direction: a step of S is one of T, which is S with K put behind
		(def F local lfcUnder ((K X Y class) (dummy y set)) wff #"E. y (y = Y /\ lfcS K X y)")
		# the mark of the state after the step, which is not to be taken apart
		(def F local lfcNew ((Y class)) wff #"Y = Y")
		(theorem F lfcNewC ((X Y class)) #"X = Y -> (lfcNew X <-> lfcNew Y)" (proof (by congr)))
		(define (add-under u name form tuple in names frames)
			(lets ((push (λ (last) (foldr (λ (d l) (list 'pr (list 'pr (lref tags (car d)) (if (number? (cdr d)) 'mz (cdr d))) l)) last frames)))
					(push-set (λ (last) (foldr cons last frames)))
					(all (append names (append (filter symbol? (map cdr frames)) '(k u w y)))) (from (string->symbol (str "lfcFor" name)))
					(given (λ (on) (str "((lfcNew " (on 'y) " /\\ lfcK " (on 'k) " " (on 'u) " " (on 'w) ") /\\ " (on 'y) " = " (text (on (form (push 'u)))) ")")))
					(made (λ (on) (str "lfcUnder " (on 'k) " " (on 'y) " " (text (on (form (push 'w)))))))
					(frame (λ (d) `(La1i (ax_mp mEqId ,(tag-name (if (number? (cdr d)) 'lfcBare 'lfcFrame) (car d))))))
					(waits
						(let loop ((ds frames))
							(if (null? ds)
								(snd '(Lsyl anl anl))
								`(Lsyl lfcMkFrame (iand ,(all-sets (list (car ds) (foldr cons 'u (cdr ds)) (foldr cons 'w (cdr ds)) 'k)) (iand ,(loop (cdr ds)) ,(frame (car ds))))))))
					(u (add-theorem u from (list (append all '(set))) (str (given (λ (t) t)) " -> " (made (λ (t) t)))
							`(!! xPut x ,(tset (tuple (push-set 'w)))
								(iand anr (mpbird (Lsyl lfcSC (iand ,refl (iand ,(snd 'anl) anr)))
									(Lsyl ,in (iand ,(all-sets (append names (list (push-set 'u) (push-set 'w) 'k))) ,waits))))))))
				(add-raised u (string->symbol (str "lfcTo" name)) from all given made)))
		(define F (fold (λ (u row) (apply add-under (cons u row))) F ways))
		(theorem F lfcForLook ((e g r s t k y set)) #"(lfcNew y /\ lfcS k s t) /\ (y = lm_ev e g (pr (lf_kLook r s) mz) /\ ~ lfcEnd s) -> lfcUnder k y (lm_ev e g (pr (lf_kLook r t) mz))"
			`(!! xPut x ,(tset '(0 e g (8 r . t) . 0))
				(iand anr (mpbird (Lsyl lfcSC (iand ,refl (iand ,(fst (snd 'anl)) anr)))
					(Lsyl lfcMkEv (iand ,(all-sets '(e g ((8 r . s) . 0) ((8 r . t) . 0) k)) (Lsyl lfcInLook (iand ,(snd '(Lsyl anl anl)) ,(snd (snd 'anl))))))))))
		(define F
			(add-raised F 'lfcToLook 'lfcForLook '(e g r s t k y)
				(λ (on) (str "((lfcNew " (on 'y) " /\\ lfcS " (on 'k) " " (on 's) " " (on 't) ") /\\ (" (on 'y) " = " (text (on '(lm_ev e g (pr (lf_kLook r s) mz)))) " /\\ ~ lfcEnd " (on 's) "))"))
				(λ (on) (str "lfcUnder " (on 'k) " " (on 'y) " " (text (on '(lm_ev e g (pr (lf_kLook r t) mz))))))))
		(define (add-forth-for u name params given step . more)
			(lets ((under (λ (tag) (foldr append '() (map cdr (filter (λ (x) (and (pair? x) (eq? (car x) tag))) more))))) (ends (string->symbol (str name "On")))
					(args (foldr (λ (x s) (str x " " s)) "" params)))
				(add-theorem
					(put u 'decls
						(cons (list 'def ends 'local
							(def-text ends (append (if (null? params) '() (list (append (map upper params) '(class)))) '((K T X class) (dummy y set))) 'wff
								(str "E. y (" (apply step (ilist "T" "y" (map upper params))) " /\\ lfcS K X y)")) #false) (get u 'decls '())))
					(string->symbol (str name "Forth")) (list (append params '(k s t x set)))
					(str "(lfcS k s t /\\ (lfcTo s /\\ lfcNew x)) /\\ " given (apply step (ilist "s" "x" params)) (if (equal? given "") "" ")") " -> " ends " " args "k t x")
					`(:steps (by decide lfcEnd lfcK lfcS lfcTo lfcNew ,@(remove pair? more)
						(through lfcOfMarked lfcByPop lfcToEv lfcToEv0 lfcToEv1 lfcToEv2 lfcToEv3 lfcToEv5 lfcToRt lfcToRtRun lfcToRtRun0 lfcToAp lfcToApRecv lfcToApRun lfcToLook ,@(under 'through))
						(back ,@(under 'back)) (sets lfcRecSet) (same lfcEndC lfcKC lfcSC lfcToC lfcNewC ,@(under 'same)))))))
		(define (add-forth u name step . more) (apply add-forth-for (ilist u name '() "" step more)))
		(define F (add-forth F 'lfcEv (λ (s t) (str "lm_evStep " s " " t))))
		(define F (add-forth F 'lfcRt (λ (s t) (str "lm_rtStep " s " " t))))
		(define F (add-forth F 'lfcAp (λ (s t) (str "lm_apStep " s " " t)) 'lm_binds 'lm_isList '(same lfrBindsC lfcListC)))
		(define F (add-forth F 'lfcCall (λ (s t) (str "lfcCalls " s " " t))))
		(define F (add-forth F 'lfcAct (λ (s t) (str "lfcActs " s " " t))))
		(define F (add-forth F 'lfcPass (λ (s t) (str "lfcPasses " s " " t))))
		(define F (add-forth F 'lfcWake (λ (s t) (str "lfcWakes " s " " t))))
		(define alive "(~ lfcEnd s /\\ ")
		(define F (add-forth-for F 'lfcLook '(r v) alive (λ (s t r v) (str "lf_looks " r " " v " " s " " t)) 'lf_inCall 'lf_inAction '(same lfcInCallC lfcInActionC)))
		(theorem F lfcLooksOn ((r v k s t x set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ lf_looks r v s x -> lfcLookOn r v k t x"
			'(Lsyl lfcLookForth (iand (iand (Lsyl anl anl) (La1i (ax_mp mEqId (ax_mp lfcOfTo ian)))) (iand (Lsyl anr anl) anr))))
		(define F
			(add-lifted F 'lfcToLooks 'lfcLooksOn '(r v k s t x)
				(λ (on) (str "((lfcS " (on 'k) " " (on 's) " " (on 't) " /\\ ~ lfcEnd " (on 's) ") /\\ lf_looks " (on 'r) " " (on 'v) " " (on 's) " " (on 'x) ")"))
				(λ (on) (str "lfcLookOn " (on 'r) " " (on 'v) " " (on 'k) " " (on 't) " " (on 'x)))))
		(define F (add-forth-for F 'lfcAsk '() alive (λ (s t) (str "lfcAsks " s " " t)) 'lf_looks '(through lfcToLooks) '(same lfcLooksC)))
		(define F (add-forth-for F 'lfcTell '() alive (λ (s t) (str "lfcTold " s " " t)) 'lf_looks 'lfcHead '(through lfcToLooks) '(same lfcLooksC lfcHeadC)))
		# The parts of `lf_early` from T to S
		(define F
			(fold
				(λ (u of)
					(add-theorem u (string->symbol (str of "Of")) '((k s t set)) (str "((lfcS k s t /\\ lfcTo s) /\\ ~ lfcEnd s) /\\ " of " t -> " of " s")
						'(:steps (by decide lfcEnd lfcK lfcS lfcTo lf_holds lfcOther (through lfcOfMarked lfcByPush) (back lfcBackEnd) (same lfcEndC lfcKC lfcSC lfcToC lfcHoldsC lfcOtherC)))))
				F '("lfcTests" "lfcTakes" "lfcDoes")))
		(theorem F lfcEarliesOf ((k s t set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ (lfcTests t \/ lfcTakes t \/ lfcDoes t) -> lfcTests s \/ lfcTakes s \/ lfcDoes s"
			(let ((by (λ (of d) `(Lsyl ,of (iand (iand (iand ,(fst (fst (up d))) (La1i lfcOfTo)) ,(snd (fst (up d)))) anr)))))
				(cases* 'anr `(orld ,(cases* 'anr `(orld ,(by 'lfcTestsOf 2)) `(orrd ,(by 'lfcTakesOf 2)))) `(orrd ,(by 'lfcDoesOf 1)))))
		(theorem F lfcEarlyOf ((k s t set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ lf_early t -> lf_early s" 'lfcEarliesOf)
		# A step of the machine itself, as in `lm_quiet`
		(def F local lfcMoves ((S T class) (dummy e set)) wff #"E. e (e = mz /\ lm_go lp_table mz S e T)")
		(def F local lfcMoveOn ((K T X class) (dummy y set)) wff #"E. y (lfcMoves T y /\ lfcS K X y)")
		(def F local lfcStepOn ((K T X class) (dummy y set)) wff #"E. y (lfrFreeP T y /\ lfcS K X y)")
		(define F (add-gos-to F "Move" "On" "lfcMoveOn" machine "mz = mz" (λ (p) p)))
		(define F (add-gos-to F "Step" "On" "lfcStepOn" lazy "mz = mz" (λ (p) `(orrd (iand anr (Lsyl lfcToLazy ,p))))))
		(theorem F lfcOwnC ((P O S A B T class)) #"A = B -> (lm_go P O S A T <-> lm_go P O S B T)" (proof (by congr)))
		(theorem F lfcGoC ((P O S A B T class)) #"A = B -> (lf_go P O S A T <-> lf_go P O S B T)" (proof (by congr)))
		(theorem F lfcMoveForth ((k s t x set)) #"lfcS k s t /\ (lfcMoves s x /\ ~ x = mz) -> lfcMoveOn k t x"
			(let ((is0 (λ (d) (fst (at d 1))))
					(own (λ (name d p) `(Lsyl ,(string->symbol (str name "Move")) (iand (La1i mEqId)
									(Lsyl ,(string->symbol (str name "Forth")) (iand (iand ,(fst (up d)) (La1i (ax_mp mEqId (ax_mp lfcOfTo ian)))) ,p)))))))
				(open (fst 'anr)
					(list '(e1)
						(cases* (snd 'anr)
							(cases* 'anr
								(cases* (snd 'anr) (cases* 'anr (own 'lfcEv 5 'anr) (own 'lfcRt 5 'anr)) (own 'lfcAp 4 'anr))
								(own 'lfcCall 3 `(Lsyl lfcOutPrim (iand (iand ,(is0 3) ,(snd (snd (up 3)))) anr))))
							(cases* 'anr
								(own 'lfcAct 3 `(Lsyl lfcOutRun (iand ,(is0 3) anr)))
								`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfcNoEnd (iand ,(is0 3) anr)))))))))
		(def F local lfcMoveTo ((K S Y class) (dummy x set)) wff #"E. x (lfcMoves S x /\ lfcS K x Y)")
		(define F (add-gos-to F "Back" "To" "lfcMoveTo" machine "mz = mz" (λ (p) p)))
		(theorem F lfcMoveBack ((k s t y set)) #"(lfcS k s t /\ ~ lfcEnd s) /\ (lfcMoves t y /\ ~ y = mz) -> lfcMoveTo k s y"
			(let ((is0 (λ (d) (fst (at d 1))))
					(own (λ (name d p) `(Lsyl ,(string->symbol (str name "Back")) (iand (La1i mEqId)
									(Lsyl ,name (iand (iand (iand ,(fst (fst (up d))) (La1i (ax_mp lfcOfTo (ax_mp lfcOfTo ian)))) ,(snd (fst (up d)))) ,p)))))))
				(open (fst 'anr)
					(list '(e1)
						(cases* (snd 'anr)
							(cases* 'anr
								(cases* (snd 'anr) (cases* 'anr (own 'lfcEv 5 'anr) (own 'lfcRt 5 'anr)) (own 'lfcAp 4 'anr))
								(own 'lfcCall 3 `(Lsyl lfcOutPrim (iand (iand ,(is0 3) ,(snd (snd (up 3)))) anr))))
							(cases* 'anr
								(own 'lfcAct 3 `(Lsyl lfcOutRun (iand ,(is0 3) anr)))
								`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfcNoEnd (iand ,(is0 3) anr)))))))))
		(theorem F lfcMoveFree((k t x set)) #"~ lf_early t /\ lfcMoveOn k t x -> lfcStepOn k t x"
			(open 'anr
				(list '(y1)
					(open (fst 'anr)
						(list '(e1)
							`(Lsyl (!! iex y1) (iand (!! xPut e xSetS (iand ,(tr 'anr (fst (at 2 1)))
								(mpbird (Lsyl lfcGoC anr) (orld (iand ,(fst (up 3)) ,(snd (at 2 1))))))) ,(snd (at 2 1)))))))))
		(theorem F lfcEndWakes ((s x set)) #"lfcEnd s /\ lfrFreeP s x -> lfcWakes s x" (proof (by decide lf_early lm_binds lm_isList lf_inCall lf_inAction)))
		(theorem F lfcForth ((k s t x set)) #"lfcS k s t /\ (lfrFreeP s x /\ ~ x = mz) -> lfcStepOn k t x"
			(let ((free (λ (name d p) `(Lsyl ,(string->symbol (str name "Step")) (iand (La1i mEqId)
									(Lsyl ,(string->symbol (str name "Forth")) (iand (iand ,(fst (up d)) (La1i (ax_mp mEqId (ax_mp lfcOfTo ian)))) ,p)))))))
				(cases* '(La1i (! em (lfcEnd s)))
					(free 'lfcWake 1 `(Lsyl lfcEndWakes (iand anr ,(fst (snd (up 1))))))
					(open (fst (snd (up 1)))
						(list '(e1)
							(cases* (snd 'anr)
								`(Lsyl lfcMoveFree (iand
										(sylc con3 (Lsyl (exp lfcEarlyOf) (iand ,(fst (up 3)) ,(at 3 1))) ,(fst 'anr))
										(Lsyl lfcMoveForth (iand ,(fst (up 3)) (iand (!! xPut e xSetS (iand ,(tr 'anr (fst (at 3 1))) (mpbird (Lsyl lfcOwnC anr) ,(snd (at 2 1))))) ,(snd (snd (up 3))))))))
								(cases* `(Lsyl lfcOutLazy ,(snd 'anr))
									(cases* 'anr (cases* 'anr (free 'lfcPass 6 'anr) (free 'lfcWake 6 'anr)) (free 'lfcAsk 5 `(iand ,(at 5 1) anr)))
									(free 'lfcTell 4 `(iand ,(at 4 1) anr)))))))))

		# -- The cut.An endless run of T is one of S alone, or S gives a value after which what waits goes on without an end
		(theorem F lfcDead ((s y set)) #"s = mz /\ lfrFreeP s y -> mz = u1" (proof (by decide lf_early lm_binds lm_isList lf_inCall lf_inAction)))
		(theorem F lfcNext ((R class) (z w set) (bound x set)) #"run_on R z /\ w es. z -> E. x (x es. z /\ iterEdge w x R)"
			(inst '(y1) '(w) 'anl
				(λ (p) `(mpbid (!! exeqd x (aneq2d (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)))) (Lmpd (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)),(snd (up 1))) ,p)))))
		(theorem F lfcAlive ((s y z set)) #"run_on lfrFree z /\ (y es. z /\ lfrFreeP s y) -> ~ y = mz"
			(let ((next `(Lsyl lfcNext (iand ,(fst 'anl) ,(fst (snd 'anl))))))
				`(Lsyl inot (exp ,(open next (list '(x1) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfcDead (iand ,(at 2 1) (Lsyl (bi1i lfrFreeAt) ,(snd 'anr)))))))))))
		(theorem F lfcOfEmpty ((k w x1 j1 set) (bound z1 set)) (str (from-rules "pr mz (pr mz w)") "w = k") (proof (by decide lfcFrame lfcEnd (same lfcFrameC lfcEndC))))
		(theorem F lfcEmptied ((k u w set)) #"lfcK k u w /\ u = mz -> w = k"
			`(Lsyl ,(by-inverse 'lfcOfEmpty) (mpbid (Lsyl lfcKC (iand ,refl (iand anr ,refl))) anl)))
		(theorem F lfcAtEnd ((k v w a set)) #"(lfcTo v /\ lfcS k v w) /\ v = lm_rt a mz -> w = lm_rt a k"
			(proof (by decide lfcK lfcS lfcTo (through lfcOfMarked lfcEmptied) (same lfcKC lfcSC lfcToC))))
		# S comes to V, and V with K behind is a state of the run z
		(def F local lfcHere ((k s z v set) (dummy w set)) wff #"io_chain s lfrFree v /\ E. w (w es. z /\ lfcS k v w)")
		(theorem F lfcChain ((k s z v set)) #"lfcHere k s z v -> io_chain s lfrFree v" (with-dummies (d1) 'anl))
		(theorem F lfcHereC ((k s z a b set) (bound w set)) #"a =s b -> (lfcHere k s z a <-> lfcHere k s z b)"
			`(aneqd ioRC (!! exeqd w (aneq2d (Lsyl lfcSC (iand ,refl (iand (Lsyl (bi2i mSetEq) Lid) ,refl)))))))
		(def F local lfcSoFar ((k s z set) (dummy v set)) class #"{v | lfcHere k s z v}")
		(theorem F lfcSoFarAt ((k s z v set) (bound a b w set)) #"v ec. lfcSoFar k s z <-> lfcHere k s z v" '(!! lvBeta a b (!! lfcHereC w)))
		(def F local lfcMore ((k s z v set) (dummy x set)) wff #"E. x (x ec. lfcSoFar k s z /\ iterEdge v x lfrFree)")
		(theorem F lfcGoes ((k s z v set) (bound a b c set)) #"run_on lfrFree z /\ (lfcHere k s z v /\ ~ lfcEnd v) -> lfcMore k s z v"
			(open (snd (fst 'anr))
				(list '(w1)
					(open `(Lsyl lfcNext (iand ,(fst (up 1)) ,(fst 'anr)))
						(list '(y1)
							(let ((free `(Lsyl (bi1i lfrFreeAt) ,(snd 'anr))))
								(open `(Lsyl lfcStep (iand (iand ,(snd (at 2 1)) ,(snd (snd (up 2)))) (iand ,free (Lsyl lfcAlive (iand ,(fst (up 2)) (iand ,(fst 'anr) ,free))))))
									(list '(x1)
										(let ((edge `(Lsyl (bi2i lfrFreeAt) ,(fst 'anr))))
											`(Lsyl (!! iex x1) (iand (Lsyl (bi2i (!! lfcSoFarAt a b c)) (iand (Lsyl ioRS (iand (Lsyl lfcChain ,(fst (snd (up 3)))) ,edge))
															,(ex '(y1) `(iand ,(fst (at 3 2)) ,(snd 'anr))))) ,edge)))))))))))
		(def F local lfcOnRun ((x set) (dummy z set)) wff #"E. z (x es. z /\ run_on lfrFree z)")
		(theorem F lfcOutOn ((x set)) #"run_endless lfrFree x -> lfcOnRun x" 'Lid)
		(theorem F lfcToOn ((x set) (bound z set)) #"x es. z /\ run_on lfrFree z -> run_endless lfrFree x" '(!! iex z))
		# S gives the value a, and K goes on with it without an end
		(def F local lfcAfter ((k s set) (dummy a v w set)) wff
			#"E. a E. v E. w ((io_chain s lfrFree v /\ v = lm_rt a mz) /\ (w = lm_rt a k /\ run_endless lfrFree w))")
		(def F local lfcGaveIt ((k s z set) (dummy v set)) wff #"E. v (lfcHere k s z v /\ lfcEnd v)")
		(theorem F lfcThen ((k s set) (bound z set)) #"run_on lfrFree z /\ lfcGaveIt k s z -> lfcAfter k s"
			(open 'anr
				(list '(v1)
					(open (snd (fst 'anr))
						(list '(w1)
							(open (snd (at 2 1))
								(list '(a1)
									(ex '(a1 v1 w1)
										`(iand (iand (Lsyl lfcChain ,(fst (at 3 1))) anr)
											(iand (Lsyl lfcAtEnd (iand (iand (La1i lfcOfTo) ,(snd (at 3 2))) anr)) (Lsyl (!! lfcToOn z) (iand ,(fst (at 3 2)) ,(fst (up 3))))))))))))))
		(theorem F lfcStart ((k s t z set)) #"t es. z /\ lfcS k s t -> lfcHere k s z s"
			`(iand (La1i (ax_mp mEqId ioR0)) (!! xPut w1 xSetS (iand (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(fst (up 1)))
						(mpbird (Lsyl lfcSC (iand ,refl (iand ,refl anr))) ,(snd (up 1)))))))
		(theorem F lfcNotBoth ((a b wff)) #"~ (a /\ b) /\ a -> ~ b" '(sylc con3 (Lsyl ian anr) anl))
		(theorem F lfcCut ((k s t set) (bound a b c set)) #"lfcS k s t /\ run_endless lfrFree t -> run_endless lfrFree s \/ lfcAfter k s"
			(open '(Lsyl lfcOutOn anr)
				(list '(z1)
					(cases* '(La1i (! em (lfcGaveIt k s z1)))
						`(orrd (Lsyl (!! lfcThen z1) (iand ,(snd (at 2 1)) anr)))
						`(orld (Lsyl (!! run_endlessIn v1 x1)
								(iand (Lsyl (bi2i (!! lfcSoFarAt a b c)) (Lsyl lfcStart (iand ,(fst (at 2 1)) ,(fst (up 2)))))
									(!! iald v1 (exp
										(Lsyl (!! lfcGoes a b c) (iand ,(snd (at 3 1))
											,(note '(Lsyl (bi1i (!! lfcSoFarAt a b c)) anr)
												`(iand anr (Lsyl lfcNotBoth (iand (sylc con3 (La1i (!! iex v1)) ,(at 4 2)) anr)))))))))))))))
		(theorem F lfcOnC ((x y set)) #"x =s y -> (run_endless lfrFree x <-> run_endless lfrFree y)" (with-dummies (d1 d2) '(!! exeqd z (aneq1d elemEq))))
		# So where the relation of free-relation.scm has a suspension, an endless run of it before K is one of K after its value
		(theorem F lfcGives ((e g k s t set)) #"(lfrStops e g /\ (s = lm_ev e g mz /\ t = lm_ev e g k)) /\ run_endless lfrFree t -> lfcAfter k s"
			(let ((is-s (fst (snd 'anl))) (is-t (snd (snd 'anl))))
				(cases*
					`(Lsyl (!! lfcCut a b c)
						(iand (mpbird (Lsyl lfcSC (iand ,refl (iand ,is-s ,is-t))) (Lsyl lfcMkEv (iand ,(all-sets '(e g 0 k k)) (La1i lfcInEmpty)))) anr))
					`(sylc absurd ,(inst '(s1) '(s) (fst (fst (up 1))) (λ (p) `(mpbid (Lsyl noteq (Lsyl lfcOnC (Lsyl (bi1i mSetEq) anr))) (Lmpd ,(tr 'anr (downs 2 is-s)) ,p)))) anr)
					'anr)))
	))
