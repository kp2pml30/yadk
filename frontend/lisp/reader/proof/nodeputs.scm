# What `add` wrote is `lrn_adds`: the new node e, and the link to it, in the list o itself or in its last node z
(define-library (frontend lisp reader proof nodeputs)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(only (frontend lisp reader proof arena) by-parts part-at)
		(prefix (only (backend baseline proof marks) F) backend/baseline/proof/marks:)
		(prefix (only (frontend lisp reader proof loopstays) F) frontend/lisp/reader/proof/loopstays:))
	(export F shapes shape-given shape-changes shape-loads)
	(begin
		(define F (unit "frontend/lisp/reader/proof/nodeputs"))
		(import-unit F backend/baseline/proof/marks:F)
		(import-unit F frontend/lisp/reader/proof/loopstays:F)
		(define str string-append)
		(define (cat . xs) (string->symbol (apply str xs)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x #" /\ " r ")") x)) #false xs))
		(define (iands ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))
		(define (lift d p) (if (= d 0) p `(Lsyl ,p ,(up d))))

		# -- The word j of the node i against the word f of the node k, and against the struct
		(define cell "(pAdd (pAdd B (pMul u20 i)) (pMul u8 j))")
		(define (word-at k n) (str "(pAdd (pAdd B (pMul u20 " k ")) " (number-text n) ")"))
		(define cells #"((pNat B /\ (pNat i /\ pNat k)) /\ (pNat j /\ paLT j u4))")
		(define (cell-name name f) (cat "lrwCell" name (number->string f)))
		(define (word-lemmas F f)
			(let* ((t (number-text f)) (low (word-at "k" (* 8 f))) (high (word-at "k" (+ 8 (* 8 f)))) (cells-at (on 'anl 'anl 'anl))
					(lemma (λ (F name given goal cert) (add-theorem F (cell-name name f) '((B i k j class)) (str cells #" /\ " given " -> ~ paLT " goal) `(:steps (by lia :cert ,cert)))))
					(F (lemma F "Before" "paLT i k" (str low " (pAdd " cell " u8)") '((0 8) (1 32))))
					(F (lemma F "Behind" "paLT k i" (str cell " " high) '((1 32))))
					(F (lemma F "Low" (str "(i = k /\\ paLT j " t ")") (str low " (pAdd " cell " u8)") (if (= f 0) '((1 8) (0 32) (2 32)) '((2 8) (0 32)))))
					(F (lemma F "High" (str "(i = k /\\ paLT " t " j)") (str cell " " high) '((0 -32) (2 8))))
					# 2 numbers that differ by DIFFER, and a lemma for each order of them
					(sides (λ (nats differ given below above)
						`(Lmpd (Lsyl blk_twoNames (iand ,nats ,differ)) (eord (exp (orrd (Lsyl ,(cell-name below f) ,given))) (exp (orld (Lsyl ,(cell-name above f) ,given))))))))
				(add-theorem F (cell-name "Clear" f) '((B i k j class)) (str cells #" /\ (~ i = k \/ ~ j = " t ") -> blm_clear " cell " (blm_span " low " " high ")")
					`(Lsyl blk_clear (Lmpd anr (eord
						(exp ,(sides (on 'anl 'anl 'anl 'anr) 'anr `(iand ,cells-at anr) "Before" "Behind"))
						(exp (Lmpd (La1i em) (eord
							(exp ,(sides `(iand ,(on 'anl 'anl 'anl 'anr 'anl) (La1i ,(bkM-nat f))) 'anlr `(iand (Lsyl ,cells-at anl) (iand anlr anr)) "Low" "High"))
							(exp ,(sides (on 'anl 'anl 'anl 'anl 'anr) 'anr `(iand (Lsyl ,cells-at anl) anr) "Before" "Behind")))))))))))
		(define F (fold word-lemmas F '(0 1 2)))
		(theorem F lrwCellNode ((B i k j class)) (str cells #" /\ paLT i k -> blm_clear " cell " (blm_span " (word-at "k" 0) " " (word-at "k" 32) ")") '(Lsyl blk_clear (orrd lrwCellBefore0)))
		(define cell-nats #"((pNat B /\ pNat i) /\ pNat j)")
		(theorem F lrwCellUp ((B i j Y class)) (str cell-nats #" /\ (pNat Y /\ ~ paLT B Y) -> ~ paLT " cell " Y") (proof (by lia :cert ((0 1)))))
		(theorem F lrwCellStruct ((B i j X Y class)) (str cell-nats #" /\ (pNat Y /\ ~ paLT B Y) -> blm_clear " cell " (blm_span X Y)") '(Lsyl blk_clear (orld lrwCellUp)))
		(theorem F lrwCellNat ((B i j class)) (str cell-nats " -> pNat " cell) (proof (by lia)))
		(define (slot-of f) (cat "lrwSlotOf" (number->string f)))
		(define F
			(fold (λ (F f)
				(add-theorem F (slot-of f) '((M B I X class)) (str #"(pNat B /\ pNat I) /\ mem_raw_loadRel M " (if (= f 0) "(lrn_at B I)" (str "(pAdd (lrn_at B I) " (number-text (* 8 f)) ")")) " u8 X -> lrn_slot M B I " (number-text f) " X")
					(let ((times `(La1i (Taddeq2 ,(bkM-mul 8 f)))))
						`(mpbird ,(congr 'congr_mem_raw_loadRel same (if (= f 0) `(mEqTrd ,times (opsSym (Lsyl blm_zero (Lsyl lrwAtNat anl)))) times) same same) anr))))
				(add-theorem F 'lrwAtNat '((B I class)) #"pNat B /\ pNat I -> pNat (lrn_at B I)" '(:steps (by lia))) '(0 1 2 3)))

		# -- Numbers of nodes
		(theorem F lrwNeBefore ((i k class)) #"(pNat i /\ pNat k) /\ paLT i k -> ~ i = k" '(mtand (Lsyl ordIrrefl anlr) (mpbid (Lsyl word_ltCongL anr) anlr)))
		(theorem F lrwNeBehind ((i k class)) #"(pNat i /\ pNat k) /\ paLT k i -> ~ i = k" '(mtand (Lsyl ordIrrefl anlr) (mpbid (Lsyl ordLtCongR anr) anlr)))
		(theorem F lrwLtTrans ((i o e class)) #"((pNat i /\ pNat o) /\ pNat e) /\ (paLT i o /\ paLT o e) -> paLT i e" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrwLtUp ((i o z class)) #"((pNat i /\ pNat o) /\ pNat z) /\ (paLT i o /\ ~ paLT z (ms o)) -> paLT i z" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrwUpLt ((o z class)) #"(pNat o /\ pNat z) /\ ~ paLT z (ms o) -> paLT o z" (proof (by lia :cert ((0 1)))))
		(theorem F lrwAtNe ((B z y class)) #"(pNat B /\ (pNat z /\ pNat y)) /\ paLT z y -> ~ lrn_at B z = lrn_at B y" (proof (by lia :cert (lt ((0 32))))))
		(theorem F lrwAtSame ((B z y class)) #"((pNat B /\ pNat z) /\ pNat y) /\ lrn_at B z = lrn_at B y -> z = y"
			(let* ((b (on 'anl 'anl 'anl 'anl 'anl)) (z (on 'anl 'anl 'anl 'anl 'anr)) (y (on 'anl 'anl 'anl 'anr)) (same-at (on 'anl 'anl 'anr)))
				`(Lmpd (La1i em) (eord (exp anr) (exp (Lmpd (Lsyl blk_twoNames (iand (iand ,(on 'anl 'anl 'anl 'anr) ,(on 'anl 'anl 'anr)) anr)) (eord
					(exp (sylc absurd (Lsyl lrwAtNe (iand (iand ,b (iand ,z ,y)) anr)) ,same-at)) (exp (sylc absurd (Lsyl lrwAtNe (iand (iand ,b (iand ,y ,z)) anr)) (opsSym ,same-at))))))))))
		(define struct (number-text (offset "blc_size_reader")))
		(theorem F lrwNot0 ((A B class)) (str #"(pNat A /\ pNat B) /\ ~ paLT B (pAdd A " struct ") -> ~ B = mz") (proof (by lia :cert (gt ((0 1))))))
		(theorem F lrwNodesNot0 ((A Q class)) #"pNat A /\ pNat Q -> pNat (lrc_nodes A Q) /\ ~ lrc_nodes A Q = mz"
			`(iand lrc_nat_nodes (Lsyl lrwNot0 (iand (iand anl lrc_nat_nodes) ,((by-parts 'order) 'Lid "reader" 'nodes)))))

		# -- The 3 shapes: where the link goes, as (NODE FIELD), and whether the list has a dot, so that its kind changes
		(define shapes '(("First" #false #false) ("Next" #true #false) ("Tail" #true #true)))
		(define (links shape) (append (if (cadr shape) '((z 2)) '((o 1))) (if (caddr shape) '((o 0)) '())))
		(define (node k) (str "(lrn_at (lrc_nodes A Q) " k ")"))
		(define (field f) (str "(pAdd A " (number-text (offset (str "blf_reader_" f))) ")"))
		(define (plus n k) (str "(pAdd " (node n) " " (number-text k) ")"))
		(define list-and-new #"((pNat A /\ pNat Q) /\ ((pNat o /\ pNat e) /\ paLT o e))")
		(define (shape-given shape) (if (cadr shape) (str "(" list-and-new #" /\ ((pNat z /\ ~ paLT z (ms o)) /\ paLT z e))") list-and-new))
		(define (shape-changes shape)
			(foldr (λ (s r) (let ((t (str "(blm_span " (car s) " " (cadr s) ")"))) (if r (str "(blm_and " t " " r ")") t))) #false
				`((,(field "node") ,(field "nodes-end")) (,(plus "e" 0) ,(plus "e" 32))
					,@(map (λ (l) (let ((n (symbol->string (car l))) (k (* 8 (cadr l)))) (list (plus n k) (plus n (+ k 8))))) (links shape)) (,(field "last") ,(field "root")))))
		(define (shape-loads shape m k v t)
			(define (load at x) (str "mem_raw_loadRel " m " " at " u8 " x))
			(conj `(,(load (field "node") (plus "e" 32)) ,(load (node "e") k) ,(load (plus "e" 8) v) ,(load (plus "e" 16) "mz") ,(load (plus "e" 24) t)
				,(load (if (cadr shape) (plus "z" 16) (plus "o" 8)) (node "e")) ,@(if (caddr shape) (list (load (node "o") "u4")) '()) ,(load (field "last") (node "e")))))

		# from G, that of `shape-given`: the numbers and their order
		(define (facts-of shape)
			(define z? (cadr shape))
			(λ (g what)
				(let* ((base (if z? (fst g) g)) (last (snd g)))
					(case what
						((sizes) (fst base)) ((nodes) `(Lsyl lrwNodesNot0 ,(fst base))) ((o) (pth base 'anr 'anl 'anl)) ((e) (pth base 'anr 'anl 'anr)) ((o-e) (pth base 'anr 'anr))
						((z) (pth last 'anl 'anl)) ((o-z) (pth last 'anl 'anr)) ((z-e) (snd last)) (else (error "nodeputs: no" what))))))

		# -- Each word of a node before e stays, but for the links
		(define (keeps-lemma F shape)
			(let* ((fact (facts-of shape)) (g (λ (what) (fact (on 'anl 'anl 'anl) what))) (i (on 'anl 'anr 'anl 'anl)) (j (on 'anl 'anr 'anr)) (cells (λ (k) `(iand (iand ,(fst (g 'nodes)) (iand ,i ,(g k))) ,j)))
					(struct (λ (end) `(Lsyl lrwCellStruct (iand (iand (iand ,(fst (g 'nodes)) ,i) ,(fst j)) (iand ,((by-parts 'nat) (g 'sizes) end) ,((by-parts 'order) (g 'sizes) end 'nodes))))))
					(n (length (links shape)))
					(linked (zip (λ (l k) `(Lsyl ,(cell-name "Clear" (cadr l)) (iand ,(cells (car l)) ,(if (= n 1) 'anr (on 'anr (if (= k 0) 'anl 'anr)))))) (links shape) (iota 0 1 n)))
					(clear (foldr (λ (p r) (if r `(Lsyl blh_clearBoth (iand ,p ,r)) p)) #false
						`(,(struct "nodes-end") (Lsyl lrwCellNode (iand ,(cells 'e) ,(on 'anl 'anr 'anl 'anr))) ,@linked ,(struct "root")))))
				(add-theorem F (cat "lrwKeeps" (car shape)) `((M N A Q i j class) ,(if (cadr shape) '(o e z x set) '(o e x set)))
					(str "((" (shape-given shape) #" /\ blm_same " (shape-changes shape) #" M N) /\ ((pNat i /\ paLT i e) /\ (pNat j /\ paLT j u4))) /\ "
						(conj (map (λ (l) (str "(~ i = " (symbol->string (car l)) #" \/ ~ j = " (number-text (cadr l)) ")")) (links shape)))
						" -> lrn_slot M (lrc_nodes A Q) i j x -> lrn_slot N (lrc_nodes A Q) i j x")
					`(Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(on 'anl 'anl 'anr) (iand (Lsyl lrwCellNat (iand (iand ,(fst (g 'nodes)) ,i) ,(fst j))) ,clear))))))
		(define F (fold keeps-lemma F shapes))

		# -- A leaf of the kind K with the value V and the place T
		(define (adds-lemma F shape)
			(define z? (cadr shape)) (define tail? (caddr shape))
			(define fact (facts-of shape))
			(define (g d what) (lift d (fact (on 'anl 'anl) what)))
			(define seven (on 'anl 'anr))
			(define (load k) (let loop ((k k) (p (on 'anr 'anr))) (if (= k 0) (fst p) (loop (- k 1) (snd p)))))
			(define (slot f n k) `(Lsyl ,(slot-of f) (iand (iand ,(fst (g 0 'nodes)) ,(g 0 n)) ,(load k))))
			# the word J of the node I, below e by I-E, with D facts behind; APART has for each link that this is another word
			(define (keep d i i-e j apart old)
				`(Lmpd ,old (Lsyl ,(cat "lrwKeeps" (car shape)) (iand (iand (iand ,(lift d (on 'anl 'anl)) ,(lift d (on 'anr 'anl))) (iand (iand ,i ,i-e) ,j)) ,(iands (map apart (links shape)))))))
			(define (o-below-z d) `(Lsyl lrwUpLt (iand (iand ,(g d 'o) ,(g d 'z)) ,(g d 'o-z))))
			(define (stays f)
				`(!! iald p (exp ,(keep 1 (g 1 'o) (g 1 'o-e) `(La1i (iani ,(bkM-nat f) ,(bkM-lt f 4)))
					(λ (l) (if (eq? (car l) 'o) `(orrd (La1i ,(ne f (cadr l)))) `(orld (Lsyl lrwNeBefore (iand (iand ,(g 1 'o) ,(g 1 'z)) ,(o-below-z 1)))))) 'anr))))
			(define before
				(let ((i (on 'anr 'anl 'anl 'anl 'anl)) (i-o (on 'anr 'anl 'anl 'anr)))
					`(!! iald i (!! iald j (!! iald x (exp (orrd
						,(keep 1 i `(Lsyl lrwLtTrans (iand (iand (iand ,i ,(g 1 'o)) ,(g 1 'e)) (iand ,i-o ,(g 1 'o-e)))) (on 'anr 'anl 'anr)
							(λ (l) `(orld (Lsyl lrwNeBefore
								,(if (eq? (car l) 'o) `(iand (iand ,i ,(g 1 'o)) ,i-o) `(iand (iand ,i ,(g 1 'z)) (Lsyl lrwLtUp (iand (iand (iand ,i ,(g 1 'o)) ,(g 1 'z)) (iand ,i-o ,(g 1 'o-z)))))))))
							(on 'anr 'anr)))))))))
			(define (not-0 d p) `(Lsyl lrnAtNot0 (iand ,(g d 'nodes) ,p)))
			(define behind
				(if (not z?) `(!! iald y (exp (sylc absurd ,(not-0 1 'anrl) (opsSym anrr))))
					(let* ((z-y (λ (d) (lift d `(Lsyl lrwAtSame (iand (iand (iand ,(fst (g 1 'nodes)) ,(g 1 'z)) anrl) anrr))))) (i (on 'anl 'anr 'anl 'anl 'anl 'anl)) (from (on 'anl 'anr 'anl 'anl 'anl 'anr)))
						`(!! iald y (exp (iand
							(!! iald i (!! iald j (!! iald x (exp (Lmpd (La1i em) (eord
								(exp (orld (iand (mEqTrd anrl ,(z-y 2)) anrr)))
								(exp (orrd ,(keep 3 i (on 'anl 'anr 'anl 'anl 'anr) (on 'anl 'anr 'anl 'anr)
									(λ (l) (if (eq? (car l) 'z) '(Lsyl (bi1i notan) anr) `(orld (Lsyl lrwNeBehind (iand (iand ,i ,(g 3 'o)) (Lsyl lrwUpLt (iand (iand ,(g 3 'o) ,i) ,from)))))))
									(on 'anl 'anr 'anr))))))))))
							(mpbid (Lsyl lrnSlotC (iand ,same (iand ,same (iand ,(z-y 0) (iand ,same ,same))))) ,(lift 1 (slot 2 'z 5)))))))))
			(add-theorem F (cat "lrwAdds" (car shape)) `((M N A Q K V T class) ,(if z? '(o e z set) '(o e set)))
				(str "(" (shape-given shape) #" /\ " (if tail? "" "~ ") #"lrn_slot M (lrc_nodes A Q) o mz (Tb1 (Tb1 u1))) /\ (blm_same " (shape-changes shape) #" M N /\ " (shape-loads shape "N" "K" "V" "T") ") -> lrn_adds M N (lrc_nodes A Q) o "
					(if z? (node "z") "mz") " e K V T")
				(named `(iand
					(iand (iand ,before ,(stays 2))
						(iand ,(if tail? `(iand (exp (sylc absurd anr (Lsyl ,seven anl))) (exp ,(lift 1 (slot 0 'o 6)))) `(iand (exp (Lsyl ,(stays 0) anl)) (exp (sylc absurd (Lsyl ,seven anl) anr))))
							(iand ,(if z? `(iand (exp (sylc absurd ,(not-0 1 (g 1 'z)) anr)) (exp (Lsyl ,(stays 1) anl))) `(iand (exp ,(lift 1 (slot 1 'o 5))) (exp (sylc absurd anr (La1i mEqId)))))
								,behind)))
					(iand (iand ,(slot 0 'e 1) ,(slot 1 'e 2)) (iand ,(slot 2 'e 3) ,(slot 3 'e 4)))))))
		(define F (fold adds-lemma F shapes))
))
