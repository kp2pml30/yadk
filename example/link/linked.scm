(define-library (example link linked)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) uses im-ex map-ex renamed with-sets up at fst snd pth ex same pS num ne named note split wits put-as cong2 to tr2 all-of)
		(frontend sx baseline proof exec)
		(only (model yair link tac) el el-ex el-and el-or leaf own-congr)
		(only (model yair link step) V vars inj iands state-eq)
		(only (example link acc) ac-sets)
		(only (example link does) ac-prog ac-blocks)
		(only (example link main) ma-prog ma-blocks)
		(prefix (only (example link main) F) example/link/main:)
		(prefix (only (backend amd64-bootstrap proof scmem) F) backend/amd64-bootstrap/proof/scmem:))
	(export F)
	(begin
		(define F (unit "example/link/linked"))
		(import-unit F example/link/main:F)
		(import-unit F backend/amd64-bootstrap/proof/scmem:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		# The names: 0 to 4, 10 and 11 are blocks of the client, 5 to 9 of the module
		(define MA '(11 10 4 3 2 1 0))
		(define AC '(9 8 7 6 5))
		(define (ors ns) (foldr (λ (n r) (str "(b = " n (if r (str " \\/ " r) "") ")")) #f ns))
		(define ma-names (ors '("Tb1 (Tb1 u2)" "Tb0 (Tb1 u2)" "u4" "Tb1 u1" "u2" "u1" "mz")))
		(define ac-names (ors '("Tb1 u4" "u8" "Tb1 (Tb1 u1)" "Tb0 (Tb1 u1)" "Tb1 u2")))
		# `yl_has` of the sets of the names MS
		(define (has-names ms)
			(if (null? (cdr ms)) '(Lsyl (eori Lid maHasNone) (!! maSetE x xSetS))
				`(Lsyl (eori orl (Lsyl orr ,(has-names (cdr ms)))) (!! maSetE x xSetS))))
		(theorem F maNames ((b set)) (str "yl_has ma_prog b -> " ma-names) (has-names MA))
		(theorem F acNames ((b set)) (str "yl_has ac_prog b -> " ac-names) (has-names AC))
		(define (cases ns arm) (if (null? (cdr ns)) (arm (car ns)) (el-or (arm (car ns)) (cases (cdr ns) arm))))
		(theorem F maApartP ((b set) (Q wff)) #"yl_has ma_prog b /\ yl_has ac_prog b -> Q"
			(named (el '(Lsyl maNames anl) (cases MA (λ (n) (leaf
				(el '(Lsyl acNames (Lsyl anr anl)) (cases AC (λ (m) (leaf `(sylc absurd (La1i ,(ne n m)) ,(tr2 (at 2 1) 'anr))))))))))))
		(define (fun-of ps) (if (null? ps) 'ac_funNil `(ax_mp ,(fun-of (cdr ps)) yl_funSet)))
		(theorem F acFun () #"yl_fun ac_prog" (fun-of AC))
		(theorem F acRows ((b s c set) (bound k set)) #"pr b (pr s c) e. ac_N -> E. k pr b (pr s k) e. ac_prog"
			(let ((arm (λ (n) (leaf (put-as 'k (set-of-body (caddr (assq n ac-blocks)))
								`(sylc xElL ,(cong2 `(opsSym ,(fst (fst (at 2 1)))) (cong2 `(opsSym ,(snd (fst (at 2 1)))) '(opsSym anr))) (Lsyl skv_val ,(look ac-prog n))))))))
				(named (uses '(t1) '(Lsyl (!! acNOut t1 xSetS) Lid) (el 'anr (el-or (el-or (arm 5) (arm 8)) (arm 9)))))))
		(theorem F maFits () #"yl_fits ma_prog ac_prog ac_N mz"
			(named `(ax_mp tru (Lsyl (bi2i (!! ylFitsAt b s c k)) (iand
				(iand
					(!! iald b (iand
						(La1i (ax_mp (Lsyl maApartP (iand anl (Lsyl (eori Lid maHasNone) anr))) inot))
						(La1i (ax_mp (Lsyl maHasNone anr) inot))))
					(La1i acFun))
				(iand (!! iald b (!! iald s (!! iald c (exp (Lsyl (!! acRows k) anr)))))
					,(put-as 'k (set-of-body (caddr (assq 0 ma-blocks)))
						`(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) (Lsyl (Lsyl skv_val ,(look ma-prog 0)) anl)))))))))

		# No body of the client is a call by itself
		(def F local maSub ((K J class) (dummy v k j set)) class #"{v | v = K \/ E. j (j = J /\ io_chain j yl_sub v)}")
		(theorem F maSubAt ((K J class) (v set) (bound j set)) #"v ec. maSub K J <-> v = K \/ E. j (j = J /\ io_chain j yl_sub v)"
			(named '(!! mBeta x (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (!! exeqd j (aneq2d ioRC))))))
		(theorem F maSubS ((X H J class) (k set) (bound v w set) (hX #"xSet X") (hH #"xSet H") (hJ #"xSet J"))
			#"(k = yb_let X H J /\ v ec. maSub k J) /\ iterEdge v w yl_sub -> w ec. maSub k J"
			(named (el '(Lsyl (bi1i (!! maSubAt j)) (Lsyl anr anl)) (el-or
				(leaf `(Lsyl (bi2i (!! maSubAt j)) (orrd ,(put-as 'j 'hJ
					(uses '(a f i) `(Lsyl (bi1i (!! yoSubAt a f i)) ,(snd (up 2)))
						(let*
							((k-is `(mEqTrd ,(at 4 1) ,(fst (fst (up 4)))))
								(clash (λ (n set) (leaf `(sylc absurd (La1i ,(ne 5 n)) ,(fst (inj (num 5) (pS 'hX 'hH 'hJ) (num n) set (tr2 k-is 'anr))))))))
							(el 'anr (el-or
								(el-or
									(el-or
										(leaf (let* ((e (inj (num 5) (pS 'hX 'hH 'hJ) (num 5) (vars 3) (tr2 k-is 'anr))) (f (inj 'hX (pS 'hH 'hJ) V (vars 2) (snd e))) (g (inj 'hH 'hJ V V (snd f))))
												`(iand ,(at 4 2) (Lsyl ioR0 ,(tr2 (snd g) `(opsSym ,(at 4 2)))))))
										(clash 6 (vars 2)))
									(clash 7 (vars 3)))
								(clash 7 (vars 3))))))))))
				(el-ex '(j) (leaf `(Lsyl (bi2i (!! maSubAt j)) (orrd
					,(ex '(j) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1))))))))))))))
		(theorem F maBodyI ((k set) (bound i c set)) #"A. i A. c (io_chain k yl_sub i -> ~ (i = yl_out c \/ i = yl_wait c)) -> yl_body k" 'Lid)
		(theorem F maBodyE ((k set) (bound i c set)) #"yl_body k -> A. i A. c (io_chain k yl_sub i -> ~ (i = yl_out c \/ i = yl_wait c))" 'Lid)
		(define (no-call n set)
			(let ((clash (λ (m) `(sylc absurd (La1i ,(ne n m)) ,(fst (inj (num n) set (num m) V (tr2 (up 2) 'anr)))))))
				`(Lmpd (exp ,(split 'anr (clash 13) (clash 14))) (La1i inot))))
		(theorem F maNoCall5 ((c i set) (B class) (hB #"xSet B")) #"i = pr (Tb1 u2) B -> ~ (i = yl_out c \/ i = yl_wait c)" (no-call 5 'hB))
		(theorem F maNoCall8 ((c i set) (B class) (hB #"xSet B")) #"i = pr u8 B -> ~ (i = yl_out c \/ i = yl_wait c)" (no-call 8 'hB))
		(theorem F maNoCall4 ((c i set) (B class) (hB #"xSet B")) #"i = pr u4 B -> ~ (i = yl_out c \/ i = yl_wait c)" (no-call 4 'hB))
		(theorem F maBodyLet ((X H class) (k j set) (hX #"xSet X") (hH #"xSet H")) #"yl_body j /\ k = yb_let X H j -> yl_body k"
			(named `(Lsyl (!! maBodyI i c) (!! iald i (!! iald c (exp
				,(el `(Lsyl (bi1i (!! maSubAt j1)) (Lsyl (!! ioInd v w (maSubS hX hH ,V)) (iand (iand ,(snd (up 1)) (Lsyl (bi2i (!! maSubAt j1)) (orld ,same))) anr)))
					(el-or
						(leaf `(Lsyl (maNoCall5 ,(pS 'hX 'hH V)) (mEqTrd anr ,(snd (up 2)))))
						(el-ex '(j1) (leaf
							`(Lmpd (mpbid (Lsyl ylChainL (Lsyl (bi1i mSetEq) ,(fst 'anr))) ,(snd 'anr)) ,(all-of '(i c) `(Lsyl (!! maBodyE i c) ,(fst (up 2)))))))))))))))

		(define (sub-end n)
			(let ((clash (λ (m set) (leaf `(sylc absurd (La1i ,(ne n m)) ,(fst (inj (num n) 'hB (num m) set (tr2 `(mEqTrd ,(snd (fst (up 2))) ,(fst (fst (up 2)))) 'anr))))))))
				(named (uses '(a f i) '(Lsyl (bi1i (!! yoSubAt a f i)) anr)
					(el 'anr (el-or (el-or (el-or (clash 5 (vars 3)) (clash 6 (vars 2))) (clash 7 (vars 3))) (clash 7 (vars 3))))))))

		(define (end-stmt t) (str "(k = pr " t " B /\\ v = k) /\\ iterEdge v w yl_sub -> w = k"))
		(theorem F maEndS4 ((k v w set) (B class) (hB #"xSet B")) (end-stmt "u4") (sub-end 4))
		(theorem F maEndS8 ((k v w set) (B class) (hB #"xSet B")) (end-stmt "u8") (sub-end 8))
		(def F local maOne ((K class) (dummy v set)) class #"{v | v = K}")
		(theorem F maOneAt ((K class) (v set)) #"v ec. maOne K <-> v = K" (named '(!! mBeta x (Lsyl Teqeq1 (bi2i mSetEq)))))
		(theorem F maOneS ((K class) (v w set) (P wff) (h #"(P /\ v = K) /\ iterEdge v w yl_sub -> w = K")) #"(P /\ v ec. maOne K) /\ iterEdge v w yl_sub -> w ec. maOne K"
			'(Lsyl (bi2i maOneAt) (Lsyl h (iand (iand (Lsyl anl anl) (Lsyl (bi1i maOneAt) (Lsyl anr anl))) anr))))
		(define (body-end step no)
			(named `(Lsyl (!! maBodyI i c) (!! iald i (!! iald c (exp
				(Lsyl (,no hB) (mEqTrd (Lsyl (bi1i maOneAt) (Lsyl (!! ioInd v w (maOneS (,step hB))) (iand (iand anl (Lsyl (bi2i maOneAt) ,same)) anr))) anl))))))))
		(theorem F maBodyEnd4 ((k set) (B class) (hB #"xSet B")) #"k = pr u4 B -> yl_body k" (body-end 'maEndS4 'maNoCall4))
		(theorem F maBodyEnd8 ((k set) (B class) (hB #"xSet B")) #"k = pr u8 B -> yl_body k" (body-end 'maEndS8 'maNoCall8))
		# `yl_body` of the variable that EQ proves to be the literal K
		(define (body-is k eq names)
			(case (car k)
				((oLet) (wits (list (list (car names) (set-of-body (cadddr k))))
						`(Lsyl (maBodyLet ,(num (cadr k)) ,(set-of-op (caddr k)))
							(iand ,(body-is (cadddr k) 'anr (cdr names)) (mEqTrd (Lsyl ,eq anl) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (opsSym anr)))))))))
				((oJump) `(Lsyl (maBodyEnd8 ,(pS (num (cadr k)) (set-of-args (caddr k)))) ,eq))
				((oExit) `(Lsyl (maBodyEnd4 ,(pS (num 3) (num (cadr k)))) ,eq))))
		(define (body-n n) (named (body-is (caddr (assq n ma-blocks)) 'Lid '(j1 j2 j3))))
		(theorem F maBody0 ((k set)) #"k = ma_0 -> yl_body k" (body-n 0))
		(theorem F maBody1 ((k set)) #"k = ma_1 -> yl_body k" (body-n 1))
		(theorem F maBody2 ((k set)) #"k = ma_2 -> yl_body k" (body-n 2))
		(theorem F maBody3 ((k set)) #"k = ma_3 -> yl_body k" (body-n 3))
		(theorem F maBody4 ((k set)) #"k = ma_4 -> yl_body k" (body-n 4))
		(theorem F maBody10 ((k set)) #"k = ma_10 -> yl_body k" (body-n 10))
		(theorem F maBody11 ((k set)) #"k = ma_11 -> yl_body k" (body-n 11))
		(define (rows-of ns)
			(if (null? ns) '(Lsyl xNone (iand (La1i mEqId) Lid))
				(let ((b (assq (car ns) ma-blocks)))
					`(Lsyl (eori (Lsyl ,(cdr (assq (car ns) '((0 . maBody0) (1 . maBody1) (2 . maBody2) (3 . maBody3) (4 . maBody4) (10 . maBody10) (11 . maBody11)))) ,(snd (inj V V (cadr b) (set-of-body (caddr b)) 'anr))) (Lsyl ,(rows-of (cdr ns)) anr))
						(ylSetE ,V ,(vars 2))))))
		(theorem F maRows ((b s k set)) #"pr b (pr s k) e. ma_prog -> yl_body k" (named (rows-of MA)))
		(theorem F maPlain () #"yl_plain ma_prog" (named '(!! ax_gen b (!! ax_gen s (!! ax_gen k maRows)))))

		# The interface speaks of its own contracts, and its events have the number 16. A row of Q or R is a tuple whose parts are at P
		(define AT (pS (pS V V) V))
		(define (ev-set a b) (pS (num 16) a b))
		(define NEW (pS (num 16) Z Z))
		(define (one k) (pS (num 16) (num k) V))
		(define (qrow e) (pS AT e))
		(define (rrow e k g) (pS AT e (num k) (pS (pS V V) (ac-sets g))))
		# (THEOREM NAMES CONDITION? CONTRACT REST EVENT)
		(define q-pieces
			(list (list '(!! acNewQAt h1 m1 g1) '(h1 m1 g1) #f NEW (qrow (ev-set Z Z)) (ev-set Z Z))
				(list '(!! acAddQAt h1 m1 g1 t1 a1 n1) '(h1 m1 g1 t1 a1 n1) #t (one 1) (qrow (ev-set (num 1) V)) (ev-set (num 1) V))
				(list '(!! acGetQAt h1 m1 g1 t1 a1) '(h1 m1 g1 t1 a1) #t (one 2) (qrow (ev-set (num 2) Z)) (ev-set (num 2) Z))))
		(define r-pieces
			(list (list '(!! acMadeAt h1 m1 g1 i1 x1 t1) '(h1 m1 g1 i1 x1 t1) #t NEW (rrow (ev-set (num 3) (num 1)) 1 'objs) (ev-set (num 3) (num 1)))
				(list '(!! acFullAt h1 m1 g1 x1) '(h1 m1 g1 x1) #t NEW (rrow (ev-set (num 3) Z) 2 'nones) (ev-set (num 3) Z))
				(list '(!! acAddRAt h1 m1 g1 i1 x1 t1 n1) '(h1 m1 g1 i1 x1 t1 n1) #t (one 1) (rrow (ev-set (num 4) Z) 3 'objs) (ev-set (num 4) Z))
				(list '(!! acGetRAt h1 m1 g1 x1 t1 z1) '(h1 m1 g1 x1 t1 z1) #t (one 2) (rrow (ev-set (num 5) V) 2 'vals) (ev-set (num 5) V))))
		# BODY gets the equation of the pair w1 and the piece, 2 deep after the piece's row
		(define (piece p body)
			(leaf (uses (cadr p) `(Lsyl (bi1i ,(car p)) (Lsyl ylMem (iand ,(at 2 1) anr)))
					(body (tr2 (at 3 1) (if (caddr p) (fst 'anr) 'anr)) p))))
		(define (or-of set k) (list 'Lsyl k (list 'bi1i (list '!! 'ylOrAt 'z9 'x9 set))))
		(define (in-q set body) (let ((p (map (λ (p) (piece p body)) q-pieces))) (or-of set (el-or (car p) (or-of set (el-or (cadr p) (caddr p)))))))
		(define (in-r set body)
			(let ((p (map (λ (p) (piece p body)) r-pieces))) (or-of set (el-or (or-of set (el-or (car p) (cadr p))) (or-of set (el-or (caddr p) (cadddr p)))))))
		(define CONTRACTS " -> (c = ac_cNew \\/ E. t c = ac_cAdd t) \\/ E. t c = ac_cGet t")
		(define (contract-of eq p)
			(let ((c-is (fst (inj V V (cadddr p) (car (cddddr p)) eq))) (some (λ (e) (put-as 't V `(mEqTrd (Lsyl ,e anl) (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))))))))
				(cond
					((equal? (cadddr p) NEW) `(orld (orld ,c-is)))
					((equal? (cadddr p) (one 1)) `(orld (orrd ,(some c-is))))
					(else `(orrd ,(some c-is))))))
		(define (cddddr p) (cdr (cdddr p)))
		(theorem F maQC ((J class) (c x set) (bound t set)) (str "pr c x e. ac_Q J" CONTRACTS)
			(named (wits `((w1 ,(vars 2))) (el (up 1) (in-q (vars 2) contract-of)))))
		(theorem F maRC ((J F class) (c x set) (bound t set)) (str "pr c x e. ac_R J F" CONTRACTS)
			(named (wits `((w1 ,(vars 2))) (el (up 1) (in-r (vars 2) contract-of)))))
		(define EVENT " -> E. y e = pr u10 y")
		(define (event-of c-set)
			(λ (eq p)
				(let* ((rest (car (cddddr p))) (ev (cadr (cddddr p))) (tail (cddr rest)))
					(let* ((a (inj V (pS V c-set) (cadddr p) rest eq)) (b (inj V c-set (cadr rest) (caddr rest) (snd a))))
						(put-as 'y (caddr ev) `(mEqTrd ,(list 'Lsyl (if (eq? c-set V) (snd b) (fst (inj V V (cadr (caddr rest)) (caddr (caddr rest)) (snd b)))) 'anl)
								(Lsyl xEq2 (opsSym anr))))))))
		(theorem F maQEv ((J class) (c x e set) (bound y set)) (str "pr c (pr x e) e. ac_Q J" EVENT)
			(named (wits `((w1 ,(vars 3))) (el (up 1) (in-q (vars 3) (event-of V))))))
		(theorem F maREv ((J F class) (c x e v set) (bound y set)) (str "pr c (pr x (pr e v)) e. ac_R J F" EVENT)
			(named (wits `((w1 ,(vars 4))) (el (up 1) (in-r (vars 4) (event-of (vars 2)))))))

		(theorem F maContract ((c set) (bound b s t set)) #"(c = ac_cNew \/ E. t c = ac_cAdd t) \/ E. t c = ac_cGet t -> E. b E. s pr b (pr s c) e. ac_N"
			(let ((arm (λ (n key row) (put-as 'b (num n) (put-as 's (ac-sets key)
								`(sylc xElL ,(cong2 `(opsSym ,(at 2 1)) (cong2 '(opsSym anr) `(opsSym ,(up 2)))) (La1i ,row)))))))
				(named `(eori (eori ,(arm 5 'new '(!! acNNew t)) (!! eex t ,(arm 8 'add '(!! acNAdd t)))) (!! eex t ,(arm 9 'get '(!! acNGet t)))))))
		(define (no-mz p) `(Lsyl xNone (iand (La1i mEqId) ,p)))
		(theorem F maInNone ((c set) (Q wff)) #"c ec. mz -> Q" '(Lsyl lkNoneS Lid))
		(theorem F maOwn ((J F class)) #"yl_own ac_N mz (ac_Q J) (ac_R J F)"
			(named `(!! ax_gen c (iani
				(Lsyl (!! maContract b s t) (eori (eori maInNone ,(uses '(x) '(Lsyl (!! ylHasE x) Lid) '(Lsyl (!! maQC t) anr))) ,(uses '(x) '(Lsyl (!! ylHasE x) Lid) '(Lsyl (!! maRC t) anr))))
				(ax_mp (Lsyl maInNone anl) inot)))))
		(theorem F maOwn0 () #"yl_own mz mz mz mz"
			(named '(!! ax_gen c (iani (eori (eori maInNone maHasNone) maHasNone) (ax_mp (Lsyl maInNone anl) inot)))))
		(theorem F maNoRow ((N class) (Q wff) (bound b d s r c set)) #"E. b E. d E. s E. r E. c (pr b (pr s c) e. N /\ pr d (pr r c) e. mz) -> Q"
			(foldr (λ (x p) `(!! eex ,x ,p)) (no-mz 'anr) '(b d s r c)))
		(theorem F maApart ((N class)) #"yl_apart N mz" (named `(mt (!! maNoRow b d s r c) ,(ne 1 0))))

		# None of its events is one of the linked program
		(theorem F maEvent ((J F class) (e set) (bound y c x v set)) (str "yl_eventOf (ac_Q J) (ac_R J F) e" EVENT)
			(named (el 'Lid (el-ex '(c x) (el-or (leaf '(Lsyl (!! maQEv y) anr)) (el-ex '(v) (leaf '(Lsyl (!! maREv y) anr))))))))
		(theorem F maReadEv ((K F B L R N E class) (bound d w set)) #"linux_amd64_readRel K F B L R N E -> E. d E = linux_amd64_readEvent F L R d"
			(named (el 'anr (el-ex '(w) (list 'Lcom12 (im-ex '(d) (pth 'anr 'anr 'anl)))))))
		(theorem F maRead ((K F B L R N E D class) (y set) (Q wff) (hD #"xSet D") (n0 #"~ D = mz") (hF #"xSet F") (hL #"xSet L") (hR #"xSet R")) #"E = pr D y /\ linux_amd64_readRel K F B L R N E -> Q"
			(named (uses '(d) '(Lsyl (!! maReadEv d) anr)
				`(sylc absurd (La1i n0) ,(fst (inj 'hD V Z (pS 'hF 'hL 'hR V) (tr2 (fst 'anl) 'anr)))))))
		(theorem F maWrite ((K F B L R E D class) (y set) (Q wff) (hD #"xSet D") (n1 #"~ D = u1") (hF #"xSet F") (hR #"xSet R")) #"E = pr D y /\ linux_amd64_writeRel K F B L R E -> Q"
			(named `(!! opsUse z (Lsyl abp_scSliceSet (Lsyl anl anr))
				(sylc absurd (La1i n1) ,(fst (inj 'hD V (num 1) (pS 'hF V 'hR)
						(tr2 (fst 'anl) `(mEqTrd ,(pth 'anl 'anr 'anr 'anl) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))))))))))))
		(theorem F maOp ((O G M V N e y set) (D class) (Q wff) (bound n c r f a x p k j u d set) (hD #"xSet D") (n0 #"~ D = mz") (n1 #"~ D = u1") (n8 #"~ D = u8")
				(n217 #"~ D = Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))))")) #"e = pr D y /\ linux_amd64_op O G M V N e -> Q"
			(named (el 'anr (el-ex '(n c r) (el-and (el-or
				(el-ex '(f a x p) (el-and (el-or
					(el-or
						(leaf `(Lsyl (maRead hD n0 ,V ,V ,V) (iand ,(fst (up 3)) ,(snd 'anr))))
						(leaf `(Lsyl (maWrite hD n1 ,V ,V) (iand ,(fst (up 3)) ,(fst (snd 'anr))))))
					(el-or
						(leaf (el (snd 'anr) (el-ex '(d) (leaf `(sylc absurd (La1i n217)
							,(fst (inj 'hD V (num 217) (pS V V V V) (tr2 (fst (up 4)) (snd 'anr)))))))))
						(el-ex '(k j u) (el-and (leaf (el (snd (fst (snd 'anr))) (el-ex '(d) (leaf `(sylc absurd (La1i n8)
							,(fst (inj 'hD V (num 8) (pS V V V) (tr2 (fst (up 5)) (fst 'anr)))))))))))))))
				(leaf `(sylc absurd (La1i (xPairNe hD)) ,(tr2 (fst (up 2)) (snd (snd 'anr)))))))))))
		(theorem F maSliceBit ((A S K class) (t set) (bound i b j set))
			#"t ec. bytes_slice A S K -> E. i E. b (zOp i b t /\ (word_below K i /\ E. j (pAdd S i = j /\ bytes_at A j b)))"
			'(bi1i relationBit))
		(theorem F maSliceSet ((K class) (w set) (bound s t i b j set)) #"xSet (bytes_slice w mz K)"
			`(ax_mp (!! ax_gen t ,(el '(!! maSliceBit i b j) (el-ex '(i b) (el-and (el-and (el-ex '(j) (leaf
					`(Lsyl (bi1i mMember) (sylc bsAtMember ,(at 3 1)
						(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) (mEqTrd (opsSym ,(fst 'anr)) (Dadd01 (word_belowNat ,(at 3 2)))))) ,(snd 'anr)))))))))))
				(!! bsSep s t)))
		# An event of a call of WASIp1 has 1 of 4 tags. P proves that it is a pair of TAG and a set REST, D facts behind the goal's
		(define (tagged d no tag rest p) `(sylc absurd (La1i ,no) ,(fst (inj 'hD V (num tag) rest (tr2 (fst (up d)) p)))))
		(theorem F maGot ((f w n s l y set) (D class) (Q wff) (hD #"xSet D") (n0 #"~ D = mz")) #"l = pr D y /\ wp1_event mz f w n s l -> Q"
			(named (el (snd 'anr) (el-or
				(leaf (tagged 1 'n0 0 (pS V V V 'maSliceSet) (snd 'anr)))
				(leaf `(sylc absurd (La1i ,(ne 0 1)) ,(fst 'anr)))))))
		(theorem F maPut ((m f a n s l y set) (D class) (Q wff) (hD #"xSet D") (n1 #"~ D = u1"))
			#"l = pr D y /\ (mem_raw_readable m a n /\ wp1_event u1 f (bytes_slice m a n) n s l) -> Q"
			(named (el (snd (snd 'anr)) (el-or
				(leaf `(sylc absurd (La1i ,(ne 1 0)) ,(fst 'anr)))
				(leaf `(!! opsUse z (Lsyl abp_scSliceSet ,(fst (snd (up 1))))
					,(tagged 2 'n1 1 (pS V V V) `(mEqTrd ,(snd (at 2 1)) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))))))))))))
		(theorem F maWasi ((o g m v k e y set) (D class) (Q wff) (bound f a n x p c r z w s l set)
				(hD #"xSet D") (n0 #"~ D = mz") (n1 #"~ D = u1") (n3 #"~ D = Tb1 u1") (n5 #"~ D = Tb1 u2"))
			#"e = pr D y /\ wasip1_op o g m v k e -> Q"
			(let
				((refused (λ (dir p) (el-ex '(z) (leaf (tagged 4 'n3 3 (pS (num dir) V V) p)))))
					# REPLY proves the reply, and P what LEMMA needs beside the transfer's own event
					(moved (λ (reply lemma p) (el reply (el-or
									(leaf `(Lsyl ,lemma (iand (mEqTrd (opsSym ,(snd 'anr)) ,(fst (up 5))) ,p)))
									(el-ex '(z) (leaf (tagged 5 'n5 5 (pS V V) (snd 'anr)))))))))
				(named (el 'anr (el-ex '(f a n x p c r) (el-and (el-or
					(el-and (el-and (el-or
						(refused 0 (snd (snd 'anr)))
						(el-ex '(w s l) (leaf (moved (snd (snd 'anr)) '(maGot hD n0) (fst (snd (at 5 4)))))))))
					(el-and (leaf (el (snd (fst 'anr)) (el-or
						(refused 1 (snd 'anr))
						(el-ex '(s l) (leaf (moved (snd 'anr) '(maPut hD n1) `(iand ,(snd (fst (fst (at 5 3)))) ,(fst (at 5 4)))))))))))))))))
		(theorem F maSys ((e y set) (D class) (Q wff) (hD #"xSet D") (n0 #"~ D = mz") (n1 #"~ D = u1") (n3 #"~ D = Tb1 u1") (n5 #"~ D = Tb1 u2")
				(n60 #"~ D = Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))") (n8 #"~ D = u8") (n217 #"~ D = Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))))")) #"e = pr D y /\ (e = mz \/ yl_sys e) -> Q"
			(named (el 'anr (el-or
				(leaf `(sylc absurd (La1i (xPairNe hD)) ,(tr2 (fst (up 1)) 'anr)))
				(el-or
					(el-ex '(f g m v n) (el-or
						(leaf `(Lsyl (!! maOp n1 c1 r1 f1 a1 x1 p1 k1 j1 u1 d1 hD n0 n1 n8 n217) (iand ,(fst (up 1)) anr)))
						(leaf `(Lsyl (maWasi hD n0 n1 n3 n5) (iand ,(fst (up 1)) anr)))))
					(el-ex '(w) (leaf `(sylc absurd (La1i n60) ,(fst (inj 'hD V (num 60) V (tr2 (fst (up 1)) 'anr)))))))))))
		(theorem F maLow ((e y set) (Q wff)) #"e = pr u10 y /\ yl_low mz mz e -> Q"
			(named (el 'anr (el-or
				(leaf `(Lsyl (maSys ,(num 16) ,(ne 16 0) ,(ne 16 1) ,(ne 16 3) ,(ne 16 5) ,(ne 16 60) ,(ne 16 8) ,(ne 16 217)) (iand ,(fst (up 1)) anr)))
				(el-ex '(c x) (el-or (leaf (no-mz 'anr)) (el-ex '(v) (leaf (no-mz 'anr)))))))))
		(theorem F maOwnEvents ((J F class)) #"yl_ownEvents (ac_Q J) (ac_R J F) mz mz"
			(named `(!! ax_gen e ,(uses '(y) '(Lsyl (!! maEvent y c x v) Lid) '(Lmpd (exp (Lsyl maLow (iand (Lsyl anr anl) anr))) (La1i inot))))))

		(theorem F pub ma_links () #"yl_links ma_prog ac_prog ac_N mz (ac_Q ac_J) (ac_R ac_J ac_F) mz mz mz mz mz"
			'(iani (iani (iani maFits maPlain) (iani maApart (iani maOwn maOwn0))) (iani maOwnEvents (ac_does maFits))))

		# Without other open names the linked machine is that of the whole program
		(define F (own-congr F '((yl_start 2 #f) (yl_step 5 #f) (yl_safe 2 #t))))
		(define part '(ax_mp (ax_mp ma_links anl) yl_partLeft))
		(theorem F maLoStart ((P class)) #"yl_start P mz = yo_start P" '(ax_mp yoOpen0 ylc_yo_start))
		(theorem F pub ma_linked () #"yl_safe (yo_start (yl_or ma_prog ac_prog)) (yo_step (yl_or ma_prog ac_prog))"
			`(ax_mp (yl_linkSafe ma_links ,part (ma_safe ac_lawful)) (bi1i (ax_mp (iani maLoStart yoStep0) ylc_yl_safe))))
		(theorem F maInEq ((A B class) (h set)) #"A = B -> h ec. A -> h ec. B" '(bi1d (Lsyl bCEval Lid)))
		(theorem F pub ma_linkedExits ((h e c set)) #"h ec. yo_traces (yl_or ma_prog ac_prog) /\ (io_has h e /\ e = linux_amd64_exitEvent c) -> c = Tb1 u1 \/ c = u1"
			(named (uses '(u)
				`(Lsyl (bi1i (!! ylImgAt u)) (Lsyl (ax_mp (yl_link ma_links ,part (ma_safe ac_lawful)) refines_at)
						(Lsyl (ax_mp (Teqcom yl_closed) maInEq) anl)))
				`(Lsyl (ma_exits ac_lawful) (iand ,(fst 'anr) (iand (Lsyl yl_causeNone (iand ,(snd 'anr) ,(fst (snd 'anl)))) ,(snd (snd 'anl))))))))
))
