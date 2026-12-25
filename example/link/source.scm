# The client linked with the module, written out as 1 program for the compiler
(define-library (example link source)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-suc)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(model yair link tac)
		(prefix (only (example link main) F) example/link/main:))
	(export F prog show)
	(begin
		(define F (unit "example/link/source"))
		(import-unit F example/link/main:F)
		(define (str . xs) (foldr string-append "" xs))
		(define V 'xSetS)

		# -- The text

		(define obj '(oAny oAny))
		(define none '(oAny))
		(define val '(oAny (oBv 64) oAny))
		(define blocks
			`((oBlock () (oLet 1 (oAddr 1) (oLet 2 (oAddr 4) (oLet 3 (oToAny 1) (oJump 5 (1 2 3))))))
				(oBlock ,obj (oLet 3 (oB (bConst 64 3)) (oLet 4 (oAddr 2) (oJump 8 (1 3 4 2)))))
				(oBlock ,obj (oLet 3 (oAddr 3) (oLet 4 (oAddr 4) (oJump 5 (3 4 1)))))
				(oBlock ,obj (oLet 3 (oB (bConst 64 1)) (oLet 4 (oAddr 10) (oJump 8 (1 3 4 2)))))
				(oBlock ,none (oLet 2 (oB (bConst 64 1)) (oExit 2)))
				(oBlock ((oCodeOf ,obj) (oCodeOf ,none) oAny)
					(oLet 4 (oB (bConst 64 0)) (oLet 5 (oB (bConst 64 8)) (oNew 4 5 6 (1 3) 7 (2 3)))))
				(oBlock (oAny (oCodeOf ,obj) oAny) (oJumpInd 2 (1 3)))
				(oBlock ((oCodeOf ,none) oAny) (oJumpInd 1 (2)))
				(oBlock (oAny (oBv 64) (oCodeOf ,obj) oAny)
					(oLet 5 (oB (bConst 64 0)) (oLet 6 (oLoad 8 1 5) (oLet 7 (oB (bAdd 64 6 2)) (oDo (oStore 8 1 5 7) (oJumpInd 3 (1 4)))))))
				(oBlock (oAny (oCodeOf ,val) oAny) (oLet 4 (oB (bConst 64 0)) (oLet 5 (oLoad 8 1 4) (oJumpInd 2 (1 5 3)))))
				(oBlock ,obj (oLet 3 (oAddr 11) (oJump 9 (2 3 1))))
				(oBlock ,val (oExit 2))))
		(define (sx-num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (sx-num (quotient n 2)))))
		(define (sx x)
			(cond ((integer? x) (sx-num x))
				((symbol? x) (list (string->symbol (string-append "sx_" (symbol->string x)))))
				((and (pair? x) (symbol? (car x)) (not (eq? (car x) 'oAny))) (cons (car (sx (car x))) (map sx (cdr x))))
				(else (foldr (λ (a r) `(sx_Cons ,(sx a) ,r)) '(sx_Nil) x))))
		(define prog (sx blocks))
		(define (show t)
			(let ((name (symbol->string (car t))))
				(if (null? (cdr t)) name (str "(" name (foldr (λ (x r) (str " " (show x) r)) ")" (cdr t))))))
		(def F pub ma_source () class (show prog))

		# -- What it decodes to: (P . Q), P proves the type of a part and Q its value

		(define (mp* f ps) (fold (λ (acc p) `(ax_mp ,p ,acc)) f ps))
		(define (tuple ps) (if (null? (cdr ps)) (car ps) `(sylc xPairEq ,(car ps) ,(tuple (cdr ps)))))
		(define (nat n) (cons (sxb-isnat n) (sxb-natv n)))
		(define (types l)
			(define (ty t)
				(cond ((eq? t 'oAny) '(sx_isOTy_oAny . (La1i yod_tyAny)))
					((eq? (car t) 'oBv)
						(let ((n (nat (cadr t)))) (cons (mp* 'sx_isOTy_oBv (list (car n))) `(mEqTrd (La1i ,(mp* 'yod_tyBv (list (car n)))) (sylc xPairEq ,same ,(cdr n))))))
					(else
						(let ((l (types (cadr t))))
							(cons (mp* 'sx_isOTy_oCodeOf (list (car l)))
								`(mEqTrd (La1i ,(mp* 'yod_tyCodeOf (list (car l)))) (sylc xPairEq ,same (Lsyl sxd_from1Eq ,(cdr l)))))))))
			(if (null? l) '(sx_isList__OTy_Nil . (La1i yod_tyNil))
				(let ((h (ty (car l))) (r (types (cdr l))))
					(cons (mp* 'sx_isList__OTy_Cons (list (car h) (car r)))
						`(mEqTrd (La1i ,(mp* 'yod_tyCons (list (car h) (car r)))) (sylc sxd_consEq ,(cdr h) ,(cdr r)))))))
		(define (nats l)
			(if (null? l) '(sx_isList_Nil . (La1i sxd_natsNil))
				(let ((h (nat (car l))) (r (nats (cdr l))))
					(cons (mp* 'sx_isList_Cons (list `(ax_mp ,(car h) sx_isNat_el) (car r)))
						`(mEqTrd (La1i ,(mp* 'sxd_natsCons (list (car h) (car r)))) (sylc sxd_consEq ,(cdr h) ,(cdr r)))))))
		(define (args l) (let ((r (nats l))) (cons (car r) `(Lsyl sxd_from1Eq ,(cdr r)))))
		# an op or a body with TAGS numbers before its parts, whose values are in ORDER
		(define (node is value tags parts) (cons (mp* is (map car parts)) `(mEqTrd (La1i ,value) ,(tuple (append (map (λ (_) same) (iota 0 1 tags)) (map cdr parts))))))
		(define (op t)
			(let ((ns (map (λ (x) (if (integer? x) (nat x) (op x))) (cdr t))))
				(case (car t)
					((oB) (cons (mp* 'sx_isOOp_oB (list (caar ns))) `(mEqTrd (La1i yod_opB) ,(cdar ns))))
					((bConst) (node 'sx_isBOp_bConst 'sxd_opConst 2 ns))
					((bAdd) (cons (mp* 'sx_isBOp_bAdd (map car ns)) (cdr (node 'sx_isBOp_bAdd 'sxd_opAdd 2 (cdr ns)))))
					((oAddr) (node 'sx_isOOp_oAddr 'yod_opAddr 2 ns))
					((oToAny) (node 'sx_isOOp_oToAny 'yod_opToAny 2 ns))
					((oLoad) (node 'sx_isOOp_oLoad 'yod_opLoad 2 ns))
					((oStore) (node 'sx_isOOp_oStore 'yod_opStore 2 ns))
					(else (error "op: not here" t)))))
		(define (body t)
			(define (typed is value parts) (node is (mp* value (map car parts)) 1 parts))
			(case (car t)
				((oLet) (typed 'sx_isOTerm_oLet 'yod_termLet (list (nat (cadr t)) (op (caddr t)) (body (cadddr t)))))
				((oDo) (typed 'sx_isOTerm_oDo 'yod_termDo (list (op (cadr t)) (body (caddr t)))))
				((oJump) (typed 'sx_isOTerm_oJump 'yod_termJump (list (nat (cadr t)) (args (caddr t)))))
				((oJumpInd) (typed 'sx_isOTerm_oJumpInd 'yod_termJumpInd (list (nat (cadr t)) (args (caddr t)))))
				((oExit) (let ((n (nat (cadr t)))) (node 'sx_isOTerm_oExit (mp* 'yod_termExit (list (car n))) 2 (list n))))
				((oNew)
					(let* ((ps (map (λ (x) (if (integer? x) (nat x) (args x))) (cdr t))) (is (λ (i) (car (list-ref ps i)))) (value (λ (i) (cdr (list-ref ps i)))))
						(cons (mp* 'sx_isOTerm_oNew (map car ps))
							`(mEqTrd (La1i (ax_mp (iani (iani (iani ,(is 0) ,(is 1)) (iani ,(is 2) ,(is 3))) (iani ,(is 4) ,(is 5))) yod_termNew))
								,(tuple (list same (value 0) (value 1) `(sylc xPairEq ,(value 2) (Lsyl sxd_from1Eq ,(value 3))) `(sylc xPairEq ,(value 4) ,(value 5))))))))
				(else (error "body: not here" t))))
		(define (block t)
			(let* ((s (types (cadr t))) (k (body (caddr t))) (from1 `(Lsyl sxd_from1Eq ,(cdr s))))
				(cons (mp* 'sx_isOBlock_oBlock (list `(ax_mp ,(car s) sx_isList__OTyInst) (car k)))
					`(mEqTrd (La1i yod_blockBlock) (sylc xPairEq ,(if (null? (cadr t)) `(mEqTrd ,from1 (La1i sxd_from1Z)) from1) ,(cdr k))))))

		# -- A program as its blocks one by one: a list and a map both become this

		(def F local so_ins ((E M class) (dummy x set)) class #"{x | x = E \/ x ec. M}")
		(theorem F so_insAt ((E M class) (x set)) #"x ec. so_ins E M <-> x = E \/ x ec. M"
			'(!! mBeta y (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) xClel)))
		(define F (own-congr F '((so_ins 2 #f))))
		(define rel '(bi1i relationBit))
		(define (rel-in p) `(Lsyl (bi2i relationBit) (Lsyl (!! iex i) (Lsyl (!! iex w) ,p))))
		(define (is-pair p) `(Lsyl (bi1i xOp) ,p))
		(define (at-pair p) `(Lsyl (bi2i xOp) ,p))
		(define (or-of p a b) `(Lmpd ,p (eord (exp ,a) (exp ,b))))
		# x is the pair of I and W, which are equal to what P and Q say
		(define (of-pair d p q) (at-pair `(mEqTrd ,(up d) (opsSym (sylc xPairEq ,p ,q)))))
		(theorem F so_mem ((C M class) (bound y set)) #"y = C /\ y ec. M -> C e. M" '(Lsyl (bi2i (!! df_clel y)) (!! iex y)))
		(theorem F so_memE ((C M class) (x set) (bound y set)) #"x = C /\ C e. M -> x ec. M"
			`(Lmpd anr (Lcom12 (Lsyl (!! eex y (Lcom12 (exp (mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) (mEqTrd ,(fst 'anr) (opsSym ,(fst 'anl))))) ,(snd 'anr))))) (bi1i (!! df_clel y))))))
		(theorem F so_insOut ((C E M class) (bound y set)) #"C e. so_ins E M -> C = E \/ C e. M"
			`(Lsyl (!! eex y ,(or-of '(Lsyl (bi1i so_insAt) anr) '(orld (mEqTrd (opsSym anll) anr)) '(orrd (Lsyl (!! so_mem y) (iand anll anr))))) (bi1i (!! df_clel y))))
		(theorem F so_insNew ((C E M class) (bound y set) (h #"xSet C")) #"C = E -> C e. so_ins E M"
			`(!! opsUse y (La1i h) (Lsyl (!! so_mem y)(iand anr (Lsyl (bi2i so_insAt) (orld (mEqTrd anr anl)))))))
		(theorem F so_insOld ((C E M class) (bound y set)) #"C e. M -> C e. so_ins E M"
			`(Lsyl (!! eex y (Lsyl (!! so_mem y) (iand anl (Lsyl (bi2i so_insAt) (orrd anr))))) (bi1i (!! df_clel y))))

		(theorem F so_cons1 ((V M class) (x set) (bound i w j set) (hV #"xSet V")) #"x ec. sxd_cons V M <-> x = pr mz V \/ x ec. sxd_from1 M"
			(named `(ibii
				(Lsyl (!! eex i (!! eex w ,(or-of 'anr
					`(orld (mEqTrd ,(is-pair 'anll) (sylc xPairEq ,(fst 'anr) ,(snd 'anr))))
					`(orrd ,(rel-in '(iand anll anr)))))) ,rel)
				(eori
					,(wits `((i ,(num 0)) (w hV)) (rel-in `(iand ,(of-pair 2 (at 2 1) (at 2 2)) (orld (iand ,(at 2 1) ,(at 2 2))))))
					(Lsyl (!! eex i (!! eex w ,(rel-in '(iand anl (orrd anr))))) ,rel)))))
		(theorem F so_up1 ((A B V M class) (x set) (bound i w j set) (hA #"xSet A") (hB #"xSet B") (hV #"xSet V") (e #"ms A = B"))
			#"x ec. sxd_from1 (so_ins (pr A V) M) <-> x = pr B V \/ x ec. sxd_from1 M"
			(named `(ibii
				(Lsyl (!! eex i (!! eex w (imp (Lcom12 (!! eex j (Lcom12 (exp ,(or-of `(Lsyl (!! so_insOut y) ,(snd 'anr))
					(let ((parts `(xInjD ,V ,V hA hV anr)))
						`(orld (mEqTrd ,(is-pair (up 2)) (sylc xPairEq (mEqTrd ,(fst (at 2 1)) (mEqTrd (Lsyl Tsuceq ,(fst parts)) (La1i e))) ,(snd parts)))))
					`(orrd ,(rel-in `(iand ,(up 2) (Lsyl (!! iex j) (iand ,(fst (at 2 1)) anr))))))))))))) ,rel)
				(eori
					,(wits '((i hB) (w hV) (j hA)) (rel-in `(iand ,(of-pair 3 (at 3 1) (at 3 2))
						(Lsyl (!! iex j) (iand (mEqTrd ,(at 3 1) (opsSym (mEqTrd (Lsyl Tsuceq ,(at 3 3)) (La1i e))))
							(Lsyl (!! so_insNew y (xSetP ,V ,V)) (sylc xPairEq ,(at 3 3) ,(at 3 2))))))))
					(Lsyl (!! eex i (!! eex w ,(rel-in '(iand anl (Lsyl (!! eximi j (iand anl (Lsyl (!! so_insOld y) anr))) anr))))) ,rel)))))
		(theorem F so_cons ((V M class) (bound x set) (hV #"xSet V")) #"sxd_cons V M = so_ins (pr mz V) (sxd_from1 M)"
			(named '(!! ax_gen x (bitr (!! so_cons1 i w j hV) (ibii (bi2i so_insAt) (bi1i so_insAt))))))
		(theorem F so_up ((A B V M class) (bound x set) (hA #"xSet A") (hB #"xSet B") (hV #"xSet V") (e #"ms A = B"))
			#"sxd_from1 (so_ins (pr A V) M) = so_ins (pr B V) (sxd_from1 M)"
			(named '(!! ax_gen x (bitr (!! so_up1 i w j hA hB hV e) (ibii (bi2i so_insAt) (bi1i so_insAt))))))

		# A map, from its last entry
		(theorem F so_setOut ((G A W class) (x set) (bound i w set)) #"x ec. yb_set G A W -> x = pr A W \/ x ec. G"
			(named `(Lsyl (!! eex i (!! eex w ,(or-of 'anr
				`(orld (mEqTrd ,(is-pair 'anll) (sylc xPairEq ,(fst 'anr) ,(snd 'anr))))
				`(orrd (Lsyl (!! so_memE y) (iand ,(is-pair 'anll) ,(snd 'anr))))))) ,rel)))
		(theorem F so_setHere ((G A W class) (x set) (bound i w set) (hA #"xSet A") (hW #"xSet W")) #"x = pr A W -> x ec. yb_set G A W"
			(wits '((i hA) (w hW)) (rel-in `(iand ,(of-pair 2 (at 2 1) (at 2 2)) (orld (iand ,(at 2 1) ,(at 2 2)))))))
		(theorem F so_setThere ((G A B U W class) (bound x i w set) (hA #"xSet A") (hW #"xSet W") (ne #"~ A = B") (h #"x = pr A W -> x ec. G"))
			#"x = pr A W -> x ec. yb_set G B U"
			(let ((is (of-pair 2 (at 2 1) (at 2 2))))
				(wits '((i hA) (w hW)) (rel-in `(iand ,is (orrd (iand
					(mpbird (noteqd (Lsyl Teqeq1 ,(at 2 1))) (La1i ne))
					(Lsyl (!! so_mem x) (iand ,(is-pair is) (Lsyl h ,(up 2)))))))))))
		(theorem F so_orAt ((A B class) (x set)) #"x ec. yl_or A B <-> x ec. A \/ x ec. B" '(!! mBeta y (oreqd xClel xClel)))

		# -- The blocks of the 2 programs

		(define (tb n) (cond ((= n 0) "mz") ((= n 1) "u1") (else (str (if (even? n) "(Tb0 " "(Tb1 ") (tb (quotient n 2)) ")"))))
		(define of-client '((11 "ac_tVal" "ma_11") (10 "ac_tObj" "ma_10") (4 "ac_tNone" "ma_4") (3 "ac_tObj" "ma_3") (2 "ac_tObj" "ma_2") (1 "ac_tObj" "ma_1") (0 "mz" "ma_0")))
		(define of-module '((9 "ac_tGet" "ac_get") (8 "ac_tAdd" "ac_add") (7 "ac_tFull" "ac_full") (6 "ac_tMade" "ac_made") (5 "ac_tNew" "ac_new")))
		(define (value-text n) (let ((v (cdr (assq n (append of-client of-module))))) (str "(pr " (car v) " " (cadr v) ")")))
		(define (the name n) (string->symbol (str "so_" name (number->string n))))
		(theorem F so_setOf ((A B class) (bound x set) (e #"A = B") (h #"xSet A")) #"xSet B" '(ax_mp h (!! eximi x (mEqTrd Lid (La1i e)))))
		(define (lemma F name stmt p) (put F 'decls (cons (list 'theorem name 'local (assert-text "theorem" name '() stmt) (list p)) (get F 'decls '()))))
		(define numbers (iota 0 1 12))
		(define F
			(fold
				(λ (F n)
					(let ((b (list-ref blocks n)))
						(lemma (lemma F (the "is" n) (str "yod_block " (show (sx b)) " = " (value-text n)) `(ax_mp tru ,(cdr (block b))))
							(the "val" n) (str "xSet " (value-text n)) `(!! so_setOf x ,(the "is" n) yod_blockSet))))
				F numbers))
		# the text from block N on, as entries from K on
		(define (rest n) (list-tail blocks n))
		(define (entries n k) (foldr (λ (i r) (str "(so_ins (pr " (tb (+ (- i n) k)) " " (value-text i) ") " r ")")) "mz" (iota n 1 12)))
		(define (type-of l) (if (null? l) 'sx_isList_Nil (mp* 'sx_isList_Cons (list `(ax_mp ,(car (block (car l))) sx_isOBlock_el) (type-of (cdr l))))))
		(define (moved n k)
			(if (= n 12) 'sxd_from1Z
				`(Teqtr (!! so_up x ,(num k) ,(num (+ k 1)) ,(the "val" n) ,(bkM-suc k)) (ax_mp (iani mEqId ,(moved (+ n 1) (+ k 1))) ylc_so_ins))))
		(theorem F so_from12 () #"yod_prog sx_Nil = mz" 'yod_progNil)
		(define F
			(fold
				(λ (F n)
					(lemma F (the "from" n) (str "yod_prog " (show (sx (rest n))) " = " (entries n 0))
						`(Teqtr ,(mp* 'yod_progCons (list (car (block (list-ref blocks n))) (type-of (rest (+ n 1)))))
							(Teqtr (ax_mp tru (sylc sxd_consEq (La1i ,(the "is" n)) (La1i ,(the "from" (+ n 1)))))
								(Teqtr (!! so_cons x ,(the "val" n)) (ax_mp (iani mEqId ,(moved (+ n 1) 0)) ylc_so_ins))))))
				F (reverse numbers)))
		(theorem F pub ma_sourceTy () #"sx_isList sxt_OBlock ma_source" (type-of blocks))

		# -- Both have the same ones

		(define linked "(yl_or ma_prog ac_prog)")
		(theorem F so_none ((x set) (Q wff) (bound y set)) #"x ec. mz -> Q"
			'(!! opsUse y (La1i xSetS) (Lsyl ylInNone (Lsyl (!! so_mem y) (iand anr (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) anl))))))
		# block N in the text, after N others
		(define (in-text n) `(Lsyl (bi2i so_insAt) ,(if (= n 0) '(orld Lid) `(orrd ,(in-text (- n 1))))))
		(define (out-of rows) (if (null? rows) '(!! so_none y) `(Lsyl (eori ,(in-text (caar rows)) ,(out-of (cdr rows))) (!! so_setOut i w))))
		(define (in-map rows n)
			(if (= (caar rows) n) `(!! so_setHere i w ,(num n) ,(the "val" n)) `(!! so_setThere x i w ,(num n) ,(the "val" n) ,(ne n (caar rows)) ,(in-map (cdr rows) n))))
		(define (in-linked n)
			(let ((row? (λ (rows) (assq n rows))))
				`(Lsyl (bi2i so_orAt) ,(if (row? of-client) `(orld ,(in-map of-client n)) `(orrd ,(in-map of-module n))))))
		(define (each n) (if (= n 12) '(!! so_none y) `(Lsyl (eori ,(in-linked n) ,(each (+ n 1))) (bi1i so_insAt))))
		(theorem F pub ma_sourceIs () (str "yod_prog ma_source = " linked)
			(named `(Teqtr so_from0 (!! ax_gen x (ibii ,(each 0) (Lsyl (eori ,(out-of of-client) ,(out-of of-module)) (bi1i so_orAt)))))))
))
