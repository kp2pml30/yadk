# What waits while a quoted datum becomes constants. If each turn of the loop leads on to what `W` has, so does the datum of a whole node
(define-library (frontend lisp reader proof data)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof rounds) add-def)
		(prefix (only (frontend lisp source rows) F) frontend/lisp/source/rows:)
		(prefix (only (frontend lisp lower proof names) F) frontend/lisp/lower/proof/names:)
		(prefix (only (frontend lisp reader proof nodes) F) frontend/lisp/reader/proof/nodes:)
		(prefix (only (frontend lisp reader proof grows) F) frontend/lisp/reader/proof/grows:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/data"))
		(import-unit F frontend/lisp/source/rows:F)
		(import-unit F frontend/lisp/lower/proof/names:F)
		(import-unit F frontend/lisp/reader/proof/nodes:F)
		(import-unit F frontend/lisp/reader/proof/grows:F)

		# -- 2 places: in front of `next-item` with the items T, and in front of `wait-elements` with the nodes from P on of a list of the kind K
		(def F lrc_item ((K X T class)) class "pr (pr K X) T")
		(def F lrc_at ((W T G S Z N class)) wff "pr mz (pr T (pr (pr G S) (pr Z N))) e. W")
		(def F lrc_loop ((W K P T G S N class)) wff "pr u1 (pr (pr K P) (pr T (pr (pr G S) N))) e. W")
		(def F lrc_more ((G S H R class)) wff #"lrc_less G H /\ ((pNat S /\ pNat R) /\ ~ paLT R S)")
		(def F lrc_after ((W T G S D N class) (dummy g s z set)) wff #"A. g A. s A. z ((lrc_more G S g s /\ pr z D e. g) -> lrc_at W T g s z N)")
		(def F lrc_fits ((N M class)) wff #"(pNat N /\ pNat M) /\ paLT N M")

		# -- The turns of the loop, 1 step each
		(define datum "(Tb1 (Tb1 u2))")
		(define element "(Tb0 (Tb0 (Tb1 u1)))")
		(define a-pair "(Tb1 (Tb0 (Tb1 u1)))")
		(define (item k x) (str "(lrc_item " k " " x " t)"))
		(define node-at (str "lrc_at W " (item datum "x") " g s z m"))
		(define rules
			(list
				(list "Leaf" '(k v q d x t g s z n m)
					(str #"((pr k (pr v (pr q d)) e. Q /\ (lrn_slot M B x mz k /\ (lrn_slot M B x u1 v /\ lrn_slot M B x (Tb1 u1) q))) /\ (lrc_after W t g s d n /\ lrc_fits n m)) -> " node-at))
				(list "List" '(w p x t g s z n m)
					(str #"((lrn_listed w /\ (lrn_slot M B x mz w /\ lrn_slot M B x u1 p)) /\ (lrc_loop W w p t g s n /\ lrc_fits n m)) -> " node-at))
				(list "Octets" '(p i e d c x t g s z n m)
					(str #"((lp_octets d c /\ ((lrn_slot M B x mz (Tb1 u2) /\ lrn_slot M B x u1 p) /\ lrn_list M B Q (Tb1 u1) p i e d)) /\ "
						#"(lrc_after W t g s (lp_bytes c) n /\ ((pNat n /\ pNat m) /\ paLT (pAdd n e) (pAdd m i)))) -> " node-at))
				(list "End" '(w t g s z n m) #"((z = u1 /\ lrc_at W t g s z n) /\ lrc_fits n m) -> lrc_loop W w mz t g s m")
				(list "Step" '(w a r t g s n m)
					(str #"((lrn_slot M B a u2 r /\ (w = u4 -> ~ r = mz)) /\ (lrc_loop W w r " (item element "a") #" g s n /\ lrc_fits n m)) -> lrc_loop W w (lrn_at B a) t g s m"))
				(list "Last" '(a t g s n m)
					(str #"(lrn_slot M B a u2 mz /\ (lrc_loop W u4 mz " (item datum "a") #" g s n /\ lrc_fits n m)) -> lrc_loop W u4 (lrn_at B a) t g s m"))
				(list "Element" '(a t g s z n m)
					(str "(lrc_at W (lrc_item " datum " a " (item a-pair "z") #") g s z n /\ lrc_fits n m) -> lrc_at W " (item element "a") " g s z m"))
				(list "Pair" '(y c d t g s z n m)
					(str #"((pr z c e. g /\ pr y d e. g) /\ (lrc_after W t g s (lm_pair c d) n /\ lrc_fits n m)) -> lrc_at W " (item a-pair "y") " g s z m"))))
		(define (text-of name) (let ((r (assoc name rules))) (str (foldr (λ (v s) (str "A. " v " " s)) "" (cadr r)) "(" (caddr r) ")")))
		(def F lrc_doesLeaf ((M B Q W class) (dummy k v q d x t g s z n m set)) wff (text-of "Leaf"))
		(def F lrc_doesList ((M B Q W class) (dummy w p x t g s z n m set)) wff (text-of "List"))
		(def F lrc_doesOctets ((M B Q W class) (dummy p i e d c x t g s z n m set)) wff (text-of "Octets"))
		(def F lrc_doesEnd ((M B Q W class) (dummy w t g s z n m set)) wff (text-of "End"))
		(def F lrc_doesStep ((M B Q W class) (dummy w a r t g s n m set)) wff (text-of "Step"))
		(def F lrc_doesLast ((M B Q W class) (dummy a t g s n m set)) wff (text-of "Last"))
		(def F lrc_doesElement ((M B Q W class) (dummy a t g s z n m set)) wff (text-of "Element"))
		(def F lrc_doesPair ((M B Q W class) (dummy y c d t g s z n m set)) wff (text-of "Pair"))
		(def F lrc_turns ((M B Q W class)) wff
			(flat #"((lrc_doesLeaf M B Q W /\ (lrc_doesList M B Q W /\ lrc_doesOctets M B Q W)) /\ (lrc_doesEnd M B Q W /\ (lrc_doesStep M B Q W /\ lrc_doesLast M B Q W))) /\
				((lrc_doesElement M B Q W /\ lrc_doesPair M B Q W) /\ (pNat B /\ ~ B = mz))"))
		# S with the names FROM as TO
		(define (renamed s from to)
			(define (name cs)
				(let ((w (list->string (reverse cs))))
					(let loop ((f from) (t to)) (cond ((null? f) w) ((equal? (str (car f)) w) (str (car t))) (else (loop (cdr f) (cdr t)))))))
			(let loop ((cs (string->list s)) (w '()))
				(cond
					((null? cs) (name w))
					((memq (car cs) '(#\space #\( #\))) (str (name w) (list->string (list (car cs))) (loop (cdr cs) '())))
					(else (loop (cdr cs) (cons (car cs) w))))))
		(define (numbered prefix vs) (map (λ (i) (string->symbol (str prefix i))) (iota 1 1 (+ 1 (length vs)))))
		(define (joined sep xs) (foldr (λ (x s) (if s (str x sep s) x)) #f xs))
		(define F
			(fold
				(λ (u rule)
					(let* ((name (car rule)) (vs (cadr rule)) (as (numbered "A" vs)) (bs (numbered "C" vs)) (ds (numbered "o" vs)) (cat (λ (s) (string->symbol (str "lrcTurn" name s))))
							(app (λ (xs) (str "lrcTurn" name "One M B Q W " (joined " " (map str xs)))))
							(u (add-def u (cat "One") `((M B Q W ,@as class)) 'wff (renamed (caddr rule) vs as)))
							(u (add-theorem u (cat "C") `((M B Q W ,@as ,@bs class))
								(str (foldr (λ (e s) (if s (str "(" e " /\\ " s ")") e)) #f (map (λ (i) (str (list-ref as i) " = " (list-ref bs i))) (iota 0 1 (length vs))))
									" -> (" (app as) " <-> " (app bs) ")") '(:steps (by congr)))))
						(add-theorem u (cat "Use") `((M B Q W class) (,@vs set)) (str "lrc_does" name " M B Q W -> " (app vs)) (use-all ds vs (cat "C")))))
				F rules))

		# -- What comes after
		(def F local lrcAfterOne ((W T G S D N H R Z class)) wff #"(lrc_more G S H R /\ pr Z D e. H) -> lrc_at W T H R Z N")
		(theorem F lrcAfterOneC ((W T G S D N H R Z I V X class)) #"H = I /\ (R = V /\ Z = X) -> (lrcAfterOne W T G S D N H R Z <-> lrcAfterOne W T G S D N I V X)" (proof (by congr)))
		(theorem F lrcAfterUse ((W T G S D N class) (g s z set)) "lrc_after W T G S D N -> lrcAfterOne W T G S D N g s z" (use-all '(g1 s1 z1) '(g s z) 'lrcAfterOneC))
		(theorem F lrcFartherOn ((S R V class)) #"((pNat S /\ pNat R) /\ ~ paLT R S) /\ ((pNat R /\ pNat V) /\ ~ paLT V R) -> (pNat S /\ pNat V) /\ ~ paLT V S" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F pub lrc_moreTrans ((G S H R I V class)) #"lrc_more G S H R /\ lrc_more H R I V -> lrc_more G S I V"
			`(iand (Lsyl lrc_lessTrans (iand ,(fst 'anl) ,(fst 'anr))) (Lsyl lrcFartherOn (iand ,(snd 'anl) ,(snd 'anr)))))
		(theorem F lrcNotUnder ((S class)) #"pNat S -> (pNat S /\ pNat S) /\ ~ paLT S S" (proof (by lia)))
		(theorem F pub lrc_moreSame ((G S class)) "pNat S -> lrc_more G S G S" '(iand (La1i (!! ax_gen s (!! ax_gen y Lid))) lrcNotUnder))
		(define (after-all p) `(!! iald g2 (!! iald s2 (!! iald z2 (exp ,p)))))
		(theorem F lrcAfterOn ((W T G S D N H R class)) #"lrc_after W T G S D N /\ lrc_more G S H R -> lrc_after W T H R D N"
			(after-all `(Lmpd (iand (Lsyl lrc_moreTrans (iand ,(snd (up 1)) ,(fst 'anr))) ,(snd 'anr)) (Lsyl lrcAfterUse ,(fst (up 1))))))

		# -- 5 steps for each node: a node in a list has 1 in `wait-elements`, 2 in front of it, 1 of its own and 1 behind it
		(define (nats xs) (if (null? (cdr xs)) (str "pNat " (car xs)) (str "(pNat " (car xs) #" /\ " (nats (cdr xs)) ")")))
		(define (node-room x e n m) (str "~ paLT (pAdd (pAdd " m " (pMul (Tb1 u2) " x ")) (Tb1 u1)) (pAdd " n " (pMul (Tb1 u2) " e "))"))
		(define (row-room i e n m) (str "~ paLT (pAdd " m " (pMul (Tb1 u2) " i ")) (ms (pAdd " n " (pMul (Tb1 u2) " e ")))"))
		(define (fits n m) (str "((pNat " n #" /\ pNat " m #") /\ paLT " n " " m ")"))
		(define (both-nat n m p) (str "((pNat " n #" /\ pNat " m #") /\ " p ")"))
		(define (between a b more) (str "(" (nats (cons a (cons b '()))) #" /\ " more ")"))
		(define go-given #"((pr u1 lm_nil e. G /\ pNat S) /\ lrc_after W T G S D N)")
		(def F local lrcNodeOne ((W X E D T G S Z N M class)) wff
			(str "(" go-given #" /\ " (both-nat "N" "M" (node-room "X" "E" "N" "M")) ") -> lrc_at W (lrc_item " datum " X T) G S Z M"))
		(def F local lrcRowOne ((W K P I E D T G S N M class)) wff
			(str "(" go-given #" /\ " (both-nat "N" "M" (row-room "I" "E" "N" "M")) ") -> lrc_loop W K P T G S M"))
		(def F local lrcNodeAll ((W X E D class) (dummy t g s z n m set)) wff "A. t A. g A. s A. z A. n A. m lrcNodeOne W X E D t g s z n m")
		(def F local lrcRowAll ((W K P I E D class) (dummy t g s n m set)) wff "A. t A. g A. s A. n A. m lrcRowOne W K P I E D t g s n m")
		(theorem F lrcNodeOneC ((W X E D T G S Z N M A B C F H I class))
			#"T = A /\ (G = B /\ (S = C /\ (Z = F /\ (N = H /\ M = I)))) -> (lrcNodeOne W X E D T G S Z N M <-> lrcNodeOne W X E D A B C F H I)" (proof (by congr)))
		(theorem F lrcRowOneC ((W K P I E D T G S N M A B C H F class))
			#"T = A /\ (G = B /\ (S = C /\ (N = H /\ M = F))) -> (lrcRowOne W K P I E D T G S N M <-> lrcRowOne W K P I E D A B C H F)" (proof (by congr)))
		(theorem F lrcNodeUse ((W X E D class) (t g s z n m set)) "lrcNodeAll W X E D -> lrcNodeOne W X E D t g s z n m" (use-all '(t1 g1 s1 z1 n1 m1) '(t g s z n m) 'lrcNodeOneC))
		(theorem F lrcRowUse ((W K P I E D class) (t g s n m set)) "lrcRowAll W K P I E D -> lrcRowOne W K P I E D t g s n m" (use-all '(t1 g1 s1 n1 m1) '(t g s n m) 'lrcRowOneC))
		(theorem F lrcNodeOn ((W X E D T Z class) (g s n m set) (ht #"xSet T") (hz #"xSet Z")) "lrcNodeAll W X E D -> lrcNodeOne W X E D T g s Z n m"
			`(!! opsUse t (La1i ht) (!! opsUse z (La1i hz)
				(mpbid (Lsyl lrcNodeOneC (iand ,(at 2 1) (iand ,refl (iand ,refl (iand anr (iand ,refl ,refl)))))) (Lsyl lrcNodeUse ,(up 2))))))
		(theorem F lrcRowOn ((W K P I E D T class) (g s n m set) (ht #"xSet T")) "lrcRowAll W K P I E D -> lrcRowOne W K P I E D T g s n m"
			`(!! opsUse t (La1i ht) (mpbid (Lsyl lrcRowOneC (iand anr (iand ,refl (iand ,refl (iand ,refl ,refl))))) (Lsyl lrcRowUse anl))))
		(define (for-all names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))
		(define (node-all p) (for-all '(t3 g3 s3 z3 n3 m3) p))
		(define (row-all p) (for-all '(t3 g3 s3 n3 m3) p))
		(define under (λ (a b) (between a b (str "paLT " a " " b))))
		(define up-to (λ (a b) (between a b (str "~ paLT " b " " a))))
		(def F local lrcNodeGo ((M B Q W X E D class)) wff (str (under "X" "E") #" /\ (lrn_is M B Q X E D /\ lrcNodeAll W X E D)"))
		(def F local lrcRowGo ((M B Q W K P I E D class)) wff (str (up-to "I" "E") #" /\ ((K = u4 -> ~ P = mz) /\ (lrn_list M B Q K P I E D /\ lrcRowAll W K P I E D))"))
		(def F local lrcNodeClaim ((M B Q W X E D class)) wff "lrc_turns M B Q W -> lrcNodeGo M B Q W X E D")
		(def F local lrcRowClaim ((M B Q W K P I E D class)) wff "lrc_turns M B Q W -> lrcRowGo M B Q W K P I E D")

		# -- The parts of `lrc_turns`
		(define (turn-of name p)
			(define of (case name ((Leaf) (λ (p) (fst (fst (fst p))))) ((List) (λ (p) (fst (snd (fst (fst p)))))) ((Octets) (λ (p) (snd (snd (fst (fst p))))))
				((End) (λ (p) (fst (snd (fst p))))) ((Step) (λ (p) (fst (snd (snd (fst p)))))) ((Last) (λ (p) (snd (snd (snd (fst p))))))
				((Element) (λ (p) (fst (fst (snd p))))) (else (λ (p) (snd (fst (snd p)))))))
			`(Lsyl ,(string->symbol (str "lrcTurn" name "Use")) ,(of p)))
		(define (base-of p) (snd (snd p)))

		# -- Room
		(theorem F lrcSucAdd ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ pAdd (ms A) B = C -> C = ms (pAdd A B)" (proof (by lia :cert ((0 -1)))))
		(theorem F lrcNextAdd ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ pAdd (ms A) B = ms C -> C = pAdd A B" (proof (by lia :cert ((0 -1)))))
		(theorem F lrcUnderNext ((A C class)) (str (up-to "A" "C") " -> paLT A (ms C)") (proof (by lia :cert ((0 1)))))
		(def F local lrcGapUnder ((A C class) (dummy d set)) wff #"E. d (pNat d /\ C = ms (pAdd A d))")
		(def F local lrcGapTo ((A C class) (dummy d set)) wff #"E. d (pNat d /\ C = pAdd A d)")
		(define (by-difference p lemma)
			(open p (list '(y) (let ((nat `(Lsyl indNatCv ,(fst 'anr))))
				(ex '(y) `(iand ,nat (Lsyl ,lemma (iand (iand (iand ,(fst (fst (up 1))) ,nat) ,(snd (fst (up 1)))) ,(snd 'anr)))))))))
		(theorem F lrcHowFarUnder ((A C class)) (str (under "A" "C") " -> lrcGapUnder A C") (by-difference (snd 'Lid) 'lrcSucAdd))
		(theorem F lrcHowFarTo ((A C class)) (str (up-to "A" "C") " -> lrcGapTo A C") (by-difference 'lrcUnderNext 'lrcNextAdd))
		(define (put-sum k p) `(!! xPut ,k lqaAddSet ,p))
		(theorem F lrcLeafRoom ((x e n m set)) (str (under "x" "e") #" /\ " (both-nat "n" "m" (node-room "x" "e" "n" "m")) " -> " (fits "n" "m")) (proof (by lia :cert (#false ((1 1) (0 5))))))
		(theorem F lrcOctetsRoom ((x i e n m set))
			(str #"((pNat x /\ paLT x i) /\ " (up-to "i" "e") #") /\ " (both-nat "n" "m" (node-room "x" "e" "n" "m")) #" -> (pNat n /\ pNat m) /\ paLT (pAdd n e) (pAdd m i)")
			(proof (by lia :cert (#false ((2 1) (0 5) (1 4))))))
		(define list-room-given (str #"((pNat x /\ paLT x i) /\ " (up-to "i" "e") #") /\ " (both-nat "n" "m" (node-room "x" "e" "n" "m"))))
		(define list-room (str (both-nat "n" "k" (row-room "i" "e" "n" "k")) #" /\ " (fits "k" "m")))
		(theorem F lrcListSum ((x i e n m y k set)) (str "((" list-room-given #") /\ (pNat y /\ e = pAdd i y)) /\ k = pAdd n (ms (pMul (Tb1 u2) y)) -> " list-room)
			(proof (by lia :cert ((#false ((1 -1) (0 5))) (#false ((1 1) (0 -5) (4 1) (2 5)))))))
		(theorem F lrcListRoom ((x i e n m set) (bound k set)) (str list-room-given " -> E. k (" list-room ")")
			(open `(Lsyl lrcHowFarTo ,(snd 'anl)) (list '(y) (put-sum 'k 'lrcListSum))))
		(define last-room-given (str "((" (under "a" "b") #" /\ (pNat e /\ ~ paLT e b)) /\ (pNat i /\ ~ paLT a i)) /\ " (both-nat "n" "m" (row-room "i" "e" "n" "m"))))
		(define last-room (str (both-nat "n" "k" (node-room "a" "b" "n" "k")) #" /\ (" (fits "k" "o") #" /\ " (fits "o" "m") ")"))
		(define last-far "~ paLT m (pAdd n (pAdd (pMul (Tb1 u2) y) (Tb0 (Tb1 u1))))")
		(theorem F lrcLastFar ((a b i e n m y set)) (str "(" last-room-given #") /\ (pNat y /\ b = ms (pAdd a y)) -> " last-far) (proof (by lia :cert ((0 -5) (4 1) (2 5) (3 5)))))
		(theorem F lrcLastSum ((a b n m y k o set))
			(str #"((((pNat n /\ pNat m) /\ (pNat a /\ pNat y)) /\ " last-far #") /\ b = ms (pAdd a y)) /\ (k = pAdd n (pAdd (pMul (Tb1 u2) y) u2) /\ o = ms k) -> " last-room)
			(proof (by lia :cert ((#false ((1 -1) (0 5))) ((#false ((2 -1))) (#false ((2 1) (1 1) (3 1))))))))
		(theorem F lrcLastRoom ((a b i e n m set) (bound k o set)) (str last-room-given " -> E. k E. o (" last-room ")")
			(open `(Lsyl lrcHowFarUnder ,(fst (fst 'anl))) (list '(y) (put-sum 'k `(!! xPut o smMsSet
				(Lsyl lrcLastSum (iand (iand (iand (iand ,(fst (snd (up 3))) (iand ,(fst (fst (fst (fst (fst (up 3)))))) ,(fst (snd (up 2))))) (Lsyl lrcLastFar ,(up 2))) ,(snd (snd (up 2)))) (iand ,(at 2 1) ,(at 2 2)))))))))
		(define more-room-given (str "((" (under "a" "b") #" /\ " (up-to "b" "e") #") /\ (pNat i /\ ~ paLT a i)) /\ " (both-nat "n" "m" (row-room "i" "e" "n" "m"))))
		(define more-room (str "((" (fits "n" "j") #" /\ " (both-nat "j" "k" (node-room "a" "b" "j" "k")) #") /\ " (fits "k" "o") #") /\ (" (both-nat "o" "q" (row-room "b" "e" "o" "q")) #" /\ " (fits "q" "m") ")"))
		(define more-far "~ paLT m (pAdd n (pAdd (pAdd (pMul (Tb1 u2) y) (pMul (Tb1 u2) x)) (Tb0 (Tb1 u1))))")
		(define sizes #"((pNat y /\ b = ms (pAdd a y)) /\ (pNat x /\ e = pAdd b x))")
		(theorem F lrcMoreFar ((a b i e n m y x set)) (str "(" more-room-given #") /\ " sizes " -> " more-far) (proof (by lia :cert ((0 -5) (1 -5) (5 1) (4 5)))))
		(theorem F lrcMoreSum ((a b e n m y x j k o q set))
			(str #"((((pNat n /\ pNat m) /\ pNat a) /\ " more-far #") /\ " sizes #") /\ ((j = ms n /\ k = pAdd n (pAdd (pMul (Tb1 u2) y) (Tb1 u1))) /\ (o = ms k /\ q = pAdd o (ms (pMul (Tb1 u2) x)))) -> "
				more-room)
			(proof (by lia :cert ((((#false ((2 -1))) (#false ((2 1) (0 5) (3 -1)))) (#false ((4 -1)))) ((#false ((5 -1) (1 5))) (#false ((5 1) (6 1) (4 1) (3 1))))))))
		(theorem F lrcMoreRoom ((a b i e n m set) (bound j k o q set)) (str more-room-given " -> E. j E. k E. o E. q (" more-room ")")
			(open `(Lsyl lrcHowFarUnder ,(fst (fst 'anl))) (list '(y)
				(open `(Lsyl lrcHowFarTo ,(snd (fst (fst (up 1))))) (list '(x)
					(let ((sizes `(iand ,(snd (up 5)) ,(snd (up 4)))))
						`(!! xPut j smMsSet ,(put-sum 'k `(!! xPut o smMsSet ,(put-sum 'q
							`(Lsyl lrcMoreSum (iand (iand (iand (iand ,(fst (snd (up 6))) ,(fst (fst (fst (fst (fst (up 6))))))) (Lsyl lrcMoreFar (iand ,(up 6) ,sizes))) ,sizes)
								(iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))))))))))))))

		# -- 1 turn after another
		(define (is-in p eq) `(mpbird (Lsyl lnInC (iand (sylc xPairEq ,eq ,refl) ,refl)) ,p))
		(define (less p g) `(Lmpd ,p (Lsyl lrcLessUse ,(fst g))))
		(theorem F lrcLessNil ((L K class)) #"lrc_less L K /\ pr u1 lm_nil e. L -> pr u1 lm_nil e. K" `(lrcLessAll ,(num-set 1) ,(tset '(0 . 0))))
		(theorem F lrcPairAfter ((M B Q W class) (y c d t g s n m set))
			(str #"lrc_turns M B Q W /\ ((pr y d e. g /\ lrc_after W t g s (lm_pair c d) n) /\ lrc_fits n m) -> lrc_after W " (item a-pair "y") " g s c m")
			(after-all `(Lmpd (iand (iand ,(snd 'anr) ,(less (fst (fst (snd (up 1)))) (fst 'anr)))
				(iand (Lsyl lrcAfterOn (iand ,(snd (fst (snd (up 1)))) ,(fst 'anr))) ,(snd (snd (up 1))))) ,(turn-of 'Pair (fst (up 1))))))
		(theorem F lrcElementAfter ((M B Q W class) (a b c d t g s n j k m set))
			(str #"(lrc_turns M B Q W /\ lrcNodeAll W a b c) /\ (((pr u1 lm_nil e. g /\ pNat s) /\ lrc_after W t g s (lm_pair c d) n) /\ ((lrc_fits n j /\ "
				(both-nat "j" "k" (node-room "a" "b" "j" "k")) #") /\ lrc_fits k m)) -> lrc_after W " (item element "a") " g s d m")
			(let* ((h (up 1)) (go (fst (snd h))) (room (snd (snd h))) (grown (fst 'anr)))
				(after-all `(Lmpd (iand
					(Lmpd (iand (iand (iand (Lsyl lrcLessNil (iand ,(fst grown) ,(fst (fst go)))) ,(snd (fst (snd grown))))
						(Lsyl lrcPairAfter (iand ,(fst (fst h)) (iand (iand ,(snd 'anr) (Lsyl lrcAfterOn (iand ,(snd go) ,grown))) ,(fst (fst room))))))
						,(snd (fst room))) (Lsyl (lrcNodeOn ,(tset '((13 . z2) . t)) xSetS),(snd (fst h))))
					,(snd room)) ,(turn-of 'Element (fst (fst h)))))))

		# -- A node from its parts. In the context of a proof there are the parts, `lrc_turns` and what goes on behind it
		(define (given k) (if (= k 0) 'anr (snd (up k))))
		(define (go-of k) (fst (given k)))
		(define (room-of k) (snd (given k)))
		(define leaf-facts
			(flat #"(pr k (pr v (pr q d)) e. Q /\ ((pNat x /\ pNat e) /\ paLT x e)) /\ (lrn_slot M B x mz k /\ (lrn_slot M B x u1 v /\ lrn_slot M B x (Tb1 u1) q))"))
		(theorem F lrcNodeLeaf ((M B Q W class) (x e d k v q set)) (str leaf-facts " -> lrcNodeClaim M B Q W x e d")
			`(exp (iand ,(snd (fst 'anl)) (iand (Lsyl lrn_leaf anl) ,(node-all
				`(Lmpd (iand (iand ,(fst (fst (up 2))) ,(snd (up 2))) (iand ,(snd (go-of 0)) (Lsyl lrcLeafRoom (iand ,(snd (fst (up 2))) ,(room-of 0))))) ,(turn-of 'Leaf (snd (up 1)))))))))
		(define row-of '(Lmpd anr (Lsyl anr anl)))
		(theorem F lrcNodeOver ((x i e set)) (str #"(pNat x /\ paLT x i) /\ " (up-to "i" "e") " -> " (under "x" "e")) (proof (by lia :cert (#false ((0 1) (1 1))))))
		(define list-facts #"(lrn_listing w d /\ (pNat x /\ paLT x i)) /\ (lrn_slot M B x mz w /\ lrn_slot M B x u1 p)")
		(theorem F lrcNodeList ((M B Q W class) (x e d w p i set)) (str "(" list-facts #") /\ lrcRowClaim M B Q W w p i e d -> lrcNodeClaim M B Q W x e d")
			`(exp ,(note row-of
				(let* ((facts (fst (fst (up 1)))) (row 'anr) (x-i (snd (fst facts))))
					`(iand (Lsyl lrcNodeOver (iand ,x-i ,(fst row))) (iand (Lsyl lrn_listNode (iand ,facts ,(fst (snd (snd row))))) ,(node-all
						(open `(Lsyl (!! lrcListRoom k) (iand (iand ,(down x-i) ,(down (fst row))) ,(room-of 0))) (list '(k)
							`(Lmpd (iand (iand ,(downs 2 (fst (fst (fst facts)))) ,(downs 2 (snd facts)))
								(iand (Lmpd (iand ,(go-of 1) ,(fst 'anr)) (Lsyl lrcRowUse ,(downs 2 (snd (snd (snd row)))))) ,(snd 'anr)))
								,(turn-of 'List (snd (up 3)))))))))))))
		(define octets-facts #"(lp_octets d c /\ (pNat x /\ paLT x i)) /\ (lrn_slot M B x mz (Tb1 u2) /\ lrn_slot M B x u1 p)")
		(theorem F lrcNodeOctets ((M B Q W class) (x e d c p i set)) (str "(" octets-facts #") /\ lrcRowClaim M B Q W (Tb1 u1) p i e d -> lrcNodeClaim M B Q W x e (lp_bytes c)")
			`(exp ,(note row-of
				(let* ((facts (fst (fst (up 1)))) (row 'anr) (x-i (snd (fst facts))) (listed (fst (snd (snd row)))))
					`(iand (Lsyl lrcNodeOver (iand ,x-i ,(fst row))) (iand (Lsyl lrn_octetsNode (iand ,facts ,listed)) ,(node-all
						`(Lmpd (iand (iand ,(down (fst (fst facts))) (iand ,(down (snd facts)) ,(down listed)))
							(iand ,(snd (go-of 0)) (Lsyl lrcOctetsRoom (iand (iand ,(down x-i) ,(down (fst row))) ,(room-of 0))))) ,(turn-of 'Octets (snd (up 2)))))))))))

		# -- A list from its parts
		(theorem F lrcLoopC ((W K P T G S N C D X class)) #"K = C /\ (P = D /\ T = X) -> (lrc_loop W K P T G S N <-> lrc_loop W C D X G S N)" (proof (by congr)))
		(theorem F lrcPlaceC ((W T G S Z N X Y class)) #"T = X /\ Z = Y -> (lrc_at W T G S Z N <-> lrc_at W X G S Y N)" (proof (by congr)))
		(theorem F lrcEndOn ((M B Q W K T class) (g s n m set) (hk #"xSet K") (ht #"xSet T"))
			#"lrc_doesEnd M B Q W /\ (lrc_at W T g s u1 n /\ lrc_fits n m) -> lrc_loop W K mz T g s m"
			`(!! opsUse w (La1i hk) (!! opsUse t (La1i ht) (!! opsUse z (La1i ,(num-set 1)) (mpbid (Lsyl lrcLoopC (iand ,(at 3 1) (iand ,refl ,(at 3 2))))
				(Lmpd (iand (iand anr (mpbird (Lsyl lrcPlaceC (iand ,(at 3 2) anr)) ,(fst (snd (up 3))))) ,(snd (snd (up 3)))) (Lsyl lrcTurnEndUse ,(fst (up 3)))))))))
		(theorem F lrcNoneRoom ((i e n m set)) (str (up-to "i" "e") #" /\ " (both-nat "n" "m" (row-room "i" "e" "n" "m")) " -> " (fits "n" "m")) (proof (by lia :cert (#false ((1 1) (0 5))))))
		(theorem F lrcSlotSame ((G Z N class)) #"Z = N -> (pr Z lm_nil e. G <-> pr N lm_nil e. G)" (proof (by congr)))
		(theorem F lrcFinished ((W T N class) (g s set)) #"(pr u1 lm_nil e. g /\ pNat s) /\ lrc_after W T g s lm_nil N -> lrc_at W T g s u1 N"
			`(!! opsUse z (La1i ,(num-set 1)) (mpbid (Lsyl lrcPlaceC (iand ,refl anr))
				(Lmpd (iand (Lsyl lrc_moreSame ,(snd (fst (up 1)))) (mpbird (Lsyl lrcSlotSame anr) ,(fst (fst (up 1))))) (Lsyl lrcAfterUse ,(snd (up 1)))))))
		(theorem F lrcRowNone ((M B Q W class) (i e set)) (str (up-to "i" "e") " -> lrcRowClaim M B Q W (Tb1 u1) mz i e lm_nil")
			`(exp (iand anl (iand (exp (sylc absurd (La1i ,(ne 3 4)) anr)) (iand (Lsyl lrn_none anl) ,(row-all
				`(Lsyl (lrcEndOn ,(num-set 3) xSetS) (iand ,(fst (snd (fst (snd (up 1))))) (iand (Lsyl lrcFinished ,(go-of 0)) (Lsyl lrcNoneRoom (iand ,(fst (up 1)) ,(room-of 0))))))))))))
		(theorem F lrcTimesNat ((a set)) "pNat a -> pNat (pMul u20 a)" (proof (by lia)))
		(theorem F lrcAtNot0 ((B class) (a p set)) #"((pNat B /\ ~ B = mz) /\ pNat a) /\ p = lrn_at B a -> ~ p = mz"
			`(mtand ,(snd (fst 'anl)) (Lsyl rwAddsNone (iand (iand ,(fst (fst (fst (up 1)))) (Lsyl lrcTimesNat ,(snd (fst (up 1))))) ,(tr (sym 'anr) (snd (up 1)))))))
		# that a node isn't at 0, K facts behind `lrc_turns`
		(define (somewhere k node is-at) `(Lsyl lrcAtNot0 (iand (iand ,(base-of (snd (up k))) ,(fst (fst (fst node)))) ,is-at)))
		(theorem F lrcRowOver ((a b i e set)) (str "(" (under "a" "b") #" /\ (pNat e /\ ~ paLT e b)) /\ (pNat i /\ ~ paLT a i) -> " (up-to "i" "e"))
			(proof (by lia :cert (#false ((2 1) (0 1) (1 1))))))
		(define last-facts #"(p = lrn_at B a /\ (pNat i /\ ~ paLT a i)) /\ ((pNat e /\ ~ paLT e b) /\ lrn_slot M B a u2 mz)")
		(theorem F lrcRowLast ((M B Q W class) (i e p a b d set)) (str "(" last-facts #") /\ lrcNodeClaim M B Q W a b d -> lrcRowClaim M B Q W u4 p i e d")
			`(exp ,(note row-of
				(let* ((facts (fst (fst (up 1)))) (node 'anr) (is-at (fst (fst facts))) (sizes `(iand (iand ,(fst node) ,(fst (snd facts))) ,(snd (fst facts)))))
					`(iand (Lsyl lrcRowOver ,sizes) (iand (Lsyl ax_1 ,(somewhere 1 node is-at)) (iand (Lsyl lrn_last (iand ,facts ,(fst (snd node)))) ,(row-all
						(open `(Lsyl (!! lrcLastRoom k o) (iand ,(down sizes) ,(room-of 0))) (list '(k o)
							`(mpbird (Lsyl lrcLoopC (iand ,refl (iand ,(downs 2 is-at) ,refl))) (Lmpd (iand ,(downs 2 (snd (snd facts)))
								(iand (Lsyl (lrcEndOn ,(num-set 4) ,(tset '((11 . a) . t3))) (iand ,(fst (snd (fst (snd (up 3))))) (iand
									(Lmpd (iand ,(go-of 1) ,(fst 'anr)) (Lsyl (lrcNodeOn xSetS ,(num-set 1)) ,(downs 2 (snd (snd node))))) ,(fst (snd 'anr))))) ,(snd (snd 'anr))))
								,(turn-of 'Last (snd (up 3)))))))))))))))
		(define more-facts #"(p = lrn_at B a /\ (pNat i /\ ~ paLT a i)) /\ lrn_slot M B a u2 r")
		(theorem F lrcRowMore ((M B Q W class) (w i e p r a b c d set))
			(str "(" more-facts #") /\ (lrcNodeClaim M B Q W a b c /\ lrcRowClaim M B Q W w r b e d) -> lrcRowClaim M B Q W w p i e (lm_pair c d)")
			`(exp ,(note `(Lmpd anr ,(fst (snd 'anl))) (note `(Lmpd ,(down 'anr) ,(snd (snd (up 2))))
				(let* ((facts (fst (fst (up 2)))) (node (snd (up 1))) (row 'anr) (is-at (fst (fst facts))) (from (snd (fst facts))) (h 2))
					`(iand (Lsyl lrcRowOver (iand (iand ,(fst node) (iand ,(snd (fst (fst row))) ,(snd (fst row)))) ,from)) (iand (Lsyl ax_1 ,(somewhere 2 node is-at))
						(iand (Lsyl lrn_more (iand ,facts (iand ,(fst (snd node)) ,(fst (snd (snd row)))))) ,(row-all
							(open `(Lsyl (!! lrcMoreRoom j k o q) (iand (iand (iand ,(down (fst node)) ,(down (fst row))) ,(down from)) ,(room-of 0))) (list '(j k o q)
								`(mpbird (Lsyl lrcLoopC (iand ,refl (iand ,(downs h is-at) ,refl))) (Lmpd
									(iand (iand ,(downs h (snd facts)) ,(downs h (fst (snd row)))) (iand
										(Lmpd (iand (iand ,(fst (go-of 1)) (Lsyl lrcElementAfter (iand (iand ,(snd (up 4)) ,(downs h (snd (snd node)))) (iand ,(go-of 1) ,(fst 'anr))))) ,(fst (snd 'anr)))
											(Lsyl (lrcRowOn ,(tset '((12 . a) . t3))) ,(downs h (snd (snd (snd row))))))
										,(snd (snd 'anr))))
									,(turn-of 'Step (snd (up 4))))))))))))))))

		# -- By induction all nodes, and all lists of nodes
		(theorem F lrcNodeClaimC ((M B Q W X E D Y F C class)) #"X = Y /\ (E = F /\ D = C) -> (lrcNodeClaim M B Q W X E D <-> lrcNodeClaim M B Q W Y F C)" (proof (by congr)))
		(theorem F lrcRowClaimC ((M B Q W K P I E D L O J F C class))
			#"K = L /\ (P = O /\ (I = J /\ (E = F /\ D = C))) -> (lrcRowClaim M B Q W K P I E D <-> lrcRowClaim M B Q W L O J F C)" (proof (by congr)))
		(def F local lrcNodeIf ((M B Q W V X E D class)) wff "V = lrn_node X E D -> lrcNodeClaim M B Q W X E D")
		(def F local lrcRowIf ((M B Q W V K P I E D class)) wff "V = lrn_row K P I E D -> lrcRowClaim M B Q W K P I E D")
		(def F local lrcNodesIf ((M B Q W V class) (dummy x e d set)) wff "A. x A. e A. d lrcNodeIf M B Q W V x e d")
		(def F local lrcRowsIf ((M B Q W V class) (dummy k p i e d set)) wff "A. k A. p A. i A. e A. d lrcRowIf M B Q W V k p i e d")
		(def F local lrcClaim ((M B Q W V class)) wff #"lrcNodesIf M B Q W V /\ lrcRowsIf M B Q W V")
		(def F local lrcClaims ((M B Q W class) (dummy y set)) class "{y | lrcClaim M B Q W y}")
		(theorem F lrcNodeIfC ((M B Q W V X E D Y F C class)) #"X = Y /\ (E = F /\ D = C) -> (lrcNodeIf M B Q W V X E D <-> lrcNodeIf M B Q W V Y F C)" (proof (by congr)))
		(theorem F lrcRowIfC ((M B Q W V K P I E D L O J F C class))
			#"K = L /\ (P = O /\ (I = J /\ (E = F /\ D = C))) -> (lrcRowIf M B Q W V K P I E D <-> lrcRowIf M B Q W V L O J F C)" (proof (by congr)))
		(theorem F lrcClaimC ((M B Q W X Y class)) "X = Y -> (lrcClaim M B Q W X <-> lrcClaim M B Q W Y)" (proof (by congr)))
		(theorem F lrcClaimsAt ((M B Q W class) (y set)) "y ec. lrcClaims M B Q W <-> lrcClaim M B Q W y" '(!! mBeta y1 (Lsyl lrcClaimC (bi2i mSetEq))))
		(theorem F lrcNodesUse ((M B Q W class) (y x e d set)) "lrcNodesIf M B Q W y -> lrcNodeIf M B Q W y x e d" (use-all '(x1 e1 d1) '(x e d) 'lrcNodeIfC))
		(theorem F lrcRowsUse ((M B Q W class) (y k p i e d set)) "lrcRowsIf M B Q W y -> lrcRowIf M B Q W y k p i e d" (use-all '(k1 p1 i1 e1 d1) '(k p i e d) 'lrcRowIfC))
		(define (claim-in tree all part)
			`(!! opsUse y1 (La1i ,(tset tree)) (Lmpd anr (Lsyl ,all (Lsyl ,part (Lsyl (bi1i lrcClaimsAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl))))))))
		(theorem F lrcClaimsNode ((M B Q W class) (x e d set)) "lrn_node x e d e. lrcClaims M B Q W -> lrcNodeClaim M B Q W x e d" (claim-in '(0 x e . d) 'lrcNodesUse 'anl))
		(theorem F lrcClaimsRow ((M B Q W class) (k p i e d set)) "lrn_row k p i e d e. lrcClaims M B Q W -> lrcRowClaim M B Q W k p i e d" (claim-in '(1 k p i e . d) 'lrcRowsUse 'anr))
		(theorem F lrcClaimsPlain ((M B Q W class) (p i e d set)) "lrn_row (Tb1 u1) p i e d e. lrcClaims M B Q W -> lrcRowClaim M B Q W (Tb1 u1) p i e d"
			`(!! opsUse k (La1i ,(num-set 3)) (mpbid (Lsyl lrcRowClaimC (iand anr (iand ,refl (iand ,refl (iand ,refl ,refl)))))
				(Lsyl lrcClaimsRow (mpbird (Lsyl lnInC (iand (sylc xPairEq ,refl (sylc xPairEq anr ,refl)) ,refl)) anl)))))
		# that a list has 1 more, or its last node, from the edge of the rule: `decide` has no set for the place of a node
		(def F local lrcHold ((M B Q W class) (i set) (dummy z set)) wff "A. z (z es. i -> z ec. lrcClaims M B Q W)")
		(theorem F lrcHoldIn ((M B Q W T class) (i set)) #"lrcHold M B Q W i /\ T e. i -> T e. lrcClaims M B Q W"
			(open '(Lsyl (bi1i (!! df_clel u)) anr)
				(list '(u) `(sylc xElL ,(fst 'anr) (Lsyl sx_elOf (sylc (!! sx_hypAt z1) ,(down 'anl) (Lsyl (bi1i mMember) ,(snd 'anr))))))))
		(theorem F lrcHoldNode ((M B Q W class) (i x e d set)) #"lrcHold M B Q W i /\ lrn_node x e d e. i -> lrcNodeClaim M B Q W x e d" '(Lsyl lrcClaimsNode lrcHoldIn))
		(theorem F lrcHoldRow ((M B Q W class) (i k p j e d set)) #"lrcHold M B Q W i /\ lrn_row k p j e d e. i -> lrcRowClaim M B Q W k p j e d" '(Lsyl lrcClaimsRow lrcHoldIn))
		(theorem F lrcRowMove ((M B Q W K D class) (q s f k p j e d set) (hk #"xSet K") (hd #"xSet D"))
			#"lrcRowClaim M B Q W K q s f D /\ lrn_row K q s f D = lrn_row k p j e d -> lrcRowClaim M B Q W k p j e d"
			(let* ((rest (λ (n) (let loop ((n n)) (if (= n 0) 'hd `(xSetP xSetS ,(loop (- n 1))))))) (rests (λ (n) (let loop ((n n)) (if (= n 0) 'xSetS `(xSetP xSetS ,(loop (- n 1)))))))
					(all (snd `(Lsyl (xInjD ,(num-set 1) (xSetP hk ,(rest 3)) ,(num-set 1) ,(rests 4) Lid) anr)))
					(ks `(Lsyl (xInjD hk ,(rest 3) xSetS ,(rests 3) Lid) ,all)) (next (λ (n p) `(Lsyl (xInjD xSetS ,(rest n) xSetS ,(rests n) Lid) ,(snd p))))
					(ps (next 2 ks)) (js (next 1 ps)) (es (next 0 js)))
				`(mpbid (Lsyl lrcRowClaimC (iand ,(fst ks) (iand ,(fst ps) (iand ,(fst js) ,es)))) anl)))
		(define hyp #"(A. z (z es. i -> z ec. lrcClaims M B Q W) /\ lrnStep M B Q i y) /\ y = ")
		(define (by-parts . lemmas)
			`(:steps (by decide lrn_slot lrn_listing lp_octets lrcNodeClaim lrcRowClaim lrcClaims (through lrcClaimsNode lrcClaimsRow lrcClaimsPlain ,@lemmas) (back lrcRowNone)
				(same lrnSlotC lrnAtC lrnListingC lrnOctetsC lrcNodeClaimC lrcRowClaimC))))
		(theorem F lrcNodeStep ((M B Q W class) (i y x e d set) (bound z set)) (str hyp "lrn_node x e d -> lrcNodeClaim M B Q W x e d") (by-parts 'lrcNodeLeaf 'lrcNodeList 'lrcNodeOctets))
		(theorem F lrcNotNode ((M B Q W class) (i y k p j e d set)) #"lrn_nodeEdge M B Q i y /\ y = lrn_row k p j e d -> lrcRowClaim M B Q W k p j e d" (by-parts))
		(def F local lrcIsNone ((y set) (dummy s e set)) wff #"E. s E. e (((pNat s /\ pNat e) /\ ~ paLT e s) /\ y = lrn_row (Tb1 u1) mz s e lm_nil)")
		(def F local lrcIsMore ((M B class) (i y set) (dummy w s e p r a b c d set)) wff
			(flat #"E. w E. s E. e E. p E. r E. a E. b E. c E. d (((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\
				(lrn_slot M B a u2 r /\ (lrn_node a b c e. i /\ lrn_row w r b e d e. i))) /\ y = lrn_row w p s e (lm_pair c d))"))
		(def F local lrcIsLast ((M B class) (i y set) (dummy s e p a b d set)) wff
			(flat #"E. s E. e E. p E. a E. b E. d (((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ ((pNat e /\ ~ paLT e b) /\
				(lrn_slot M B a u2 mz /\ lrn_node a b d e. i))) /\ y = lrn_row u4 p s e d)"))
		(theorem F lrcRowCases ((M B class) (i y set)) #"lrn_rowEdge M B i y -> (lrcIsNone y \/ (lrcIsMore M B i y \/ lrcIsLast M B i y))" 'Lid)
		(theorem F lrcRowEmpty ((M B Q W class) (s f y k p j e d set))
			#"(((pNat s /\ pNat f) /\ ~ paLT f s) /\ y = lrn_row (Tb1 u1) mz s f lm_nil) /\ y = lrn_row k p j e d -> lrcRowClaim M B Q W k p j e d" (by-parts))
		(theorem F lrcRowStep ((M B Q W class) (i y k p j e d set) (bound z set)) (str hyp "lrn_row k p j e d -> lrcRowClaim M B Q W k p j e d")
			(let* ((hold (λ (n) (fst (fst (up n))))) (move (λ (n k d p) `(Lsyl (lrcRowMove ,k ,d) (iand ,p ,(tr (sym (snd 'anr)) (snd (up n))))))))
				(cases* (snd 'anl) `(Lsyl lrcNotNode (iand anr ,(snd (up 1))))
					(cases* '(Lsyl lrcRowCases anr)
						(open 'anr (list '(s2 e2) `(Lsyl lrcRowEmpty (iand anr ,(snd (up 3))))))
						(cases* 'anr
							(open 'anr (list '(w2 s2 e2 p2 r2 a2 b2 c2 d2) (move 4 'xSetS (tset '(2 c2 . d2))
								`(Lsyl lrcRowMore (iand (iand ,(fst (fst 'anr)) ,(fst (snd (fst 'anr))))
									(iand (Lsyl lrcHoldNode (iand ,(hold 4) ,(fst (snd (snd (fst 'anr)))))) (Lsyl lrcHoldRow (iand ,(hold 4) ,(snd (snd (snd (fst 'anr))))))))))))
							(open 'anr (list '(s2 e2 p2 a2 b2 d2) (move 4 (num-set 4) 'xSetS
								`(Lsyl lrcRowLast (iand (iand ,(fst (fst 'anr)) (iand ,(fst (snd (fst 'anr))) ,(fst (snd (snd (fst 'anr))))))
									(Lsyl lrcHoldNode (iand ,(hold 4) ,(snd (snd (snd (fst 'anr))))))))))))))))
		(theorem F lrcClaimsAll ((M B Q W X class)) "sx_ind (lrn_rule M B Q) X -> X e. lrcClaims M B Q W"
			`(!! sx_indInd2 i y z (exp (Lsyl (bi2i lrcClaimsAt) (Lsyl (iand
				(!! iald x1 (!! iald e1 (!! iald d1 (exp (!! lrcNodeStep z)))))
				(!! iald k1 (!! iald p1 (!! iald j1 (!! iald e1 (!! iald d1 (exp (!! lrcRowStep z)))))))) (anim2 (bi1i lrnAt)))))))
		(theorem F pub lrc_walk ((M B Q W class) (x e d t g s z n m set))
			(flat #"(lrc_turns M B Q W /\ lrn_is M B Q x e d) /\ (((pr u1 lm_nil e. g /\ pNat s) /\ lrc_after W t g s d n) /\
				((pNat n /\ pNat m) /\ ~ paLT (pAdd (pAdd m (pMul (Tb1 u2) x)) (Tb1 u1)) (pAdd n (pMul (Tb1 u2) e)))) -> lrc_at W (lrc_item (Tb1 (Tb1 u2)) x t) g s z m")
			`(Lmpd anr (Lsyl lrcNodeUse ,(snd (snd `(Lmpd ,(fst 'anl) (Lsyl lrcClaimsNode (Lsyl lrcClaimsAll ,(snd 'anl)))))))))
))
