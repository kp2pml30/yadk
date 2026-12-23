(define-library (example link ships)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) uses im-ex map-ex renamed with-sets up at fst snd pth ex same pS num ne named note split wits put-as cong2 to tr2 all-of)
		(frontend sx baseline proof exec)
		(only (model yair link tac) el el-ex el-and el-or leaf)
		(only (model yair link step) V vars inj iands state-eq)
		(only (example link acc) ac-sets)
		(only (example link does) ac-prog ac-blocks)
		(only (example link twice) tw-prog tw-blocks)
		(prefix (only (example link forward) F) example/link/forward:)
		(prefix (only (model yair link below) F) model/yair/link/below:))
	(export F)
	(begin
		(define F (unit "example/link/ships"))
		(import-unit F example/link/forward:F)
		(import-unit F model/yair/link/below:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		(define AT (pS (pS V V) V))
		(define (of s) (pS (num 17) s))
		(define NEW (pS (num 16) Z Z))
		(define (one k) (pS (num 16) (num k) V))
		(define (out-of at) `(Lsyl (bi1i ,at) (Lsyl ylMem (iand anr anl))))

		# The names of the library, 12 to 14, are none of `acc`, 5 to 9
		(define TW '(14 13 12))
		(define AC '(9 8 7 6 5))
		(define (has-names ms)
			(if (null? (cdr ms)) '(Lsyl (eori Lid maHasNone) (!! maSetE x xSetS))
				`(Lsyl (eori orl (Lsyl orr ,(has-names (cdr ms)))) (!! maSetE x xSetS))))
		(theorem F twNames ((b set)) #"yl_has tw_prog b -> b = Tb0 (Tb1 (Tb1 u1)) \/ (b = Tb1 (Tb0 (Tb1 u1)) \/ b = Tb0 (Tb0 (Tb1 u1)))" (has-names TW))
		(define (cases ns arm) (if (null? (cdr ns)) (arm (car ns)) (el-or (arm (car ns)) (cases (cdr ns) arm))))
		(theorem F twApart ((b set) (Q wff)) #"yl_has tw_prog b /\ yl_has ac_prog b -> Q"
			(named (el '(Lsyl twNames anl) (cases TW (λ (n) (leaf
				(el '(Lsyl acNames (Lsyl anr anl)) (cases AC (λ (m) (leaf `(sylc absurd (La1i ,(ne n m)) ,(tr2 (at 2 1) 'anr))))))))))))
		(theorem F twFun () #"yl_fun tw_prog" '(ax_mp (ax_mp (ax_mp ac_funNil yl_funSet) yl_funSet) yl_funSet))
		(theorem F twRows ((b s c set) (bound k set)) #"pr b (pr s c) e. tw_N -> E. k pr b (pr s k) e. tw_prog"
			(let ((arm (λ (n) (leaf (put-as 'k (set-of-body (caddr (assq n tw-blocks)))
								`(sylc xElL ,(cong2 `(opsSym ,(fst (fst (at 2 1)))) (cong2 `(opsSym ,(snd (fst (at 2 1)))) '(opsSym anr))) (Lsyl skv_val ,(look tw-prog n))))))))
				(named (uses '(t1) '(Lsyl (!! twNOut t1 xSetS) Lid) (el 'anr (el-or (el-or (arm 12) (arm 13)) (arm 14)))))))
		(theorem F twAcRows ((bound b s c set)) #"A. b (yl_has ac_N b -> E. s E. c pr b (pr s c) e. ac_N)"
			(named (let ((arm (λ (n key c row) (leaf (put-as 's (ac-sets key) (put-as 'c c
								`(sylc xElL ,(cong2 `(opsSym ,(at 3 1)) (cong2 `(opsSym ,(at 2 1)) '(opsSym anr))) (La1i ,row))))))))
				`(!! ax_gen b ,(el '(Lsyl (maHasN xSetS) Lid) (el-or (el-or (arm 5 'new NEW '(!! acNNew t1)) (arm 8 'add (one 1) '(!! acNAdd t1))) (arm 9 'get (one 2) '(!! acNGet t1))))))))

		(theorem F twNamed ((b set)) #"yl_has ac_N b -> yl_has ac_prog b"
			(let ((arm (λ (n) (leaf (let ((r (assq n ac-blocks)))
								`(mpbird (Lsyl congr_yl_has (iand ,same anr)) (Lsyl (yoHasI ,(pS (cadr r) (set-of-body (caddr r)))) (Lsyl skv_val ,(look ac-prog n)))))))))
				(named (el '(Lsyl (maHasN xSetS) Lid) (el-or (el-or (arm 5) (arm 8)) (arm 9))))))

		# The names of a client that fits the 2 linked libraries fit one after the other
		(define (no-both p) `(ax_mp ,p inot))
		(define (fits-by b1 b2 fun rows start)
			(named `(ax_mp tru (Lsyl (bi2i (!! ylFitsAt b s c k)) (iand
				(iand (!! iald b (iand (La1i ,(no-both b1)) (La1i ,(no-both b2)))) (La1i ,fun))
				(iand (!! iald b (!! iald s (!! iald c (exp (Lsyl ,rows anr))))) (La1i ,start)))))))
		# P1 has no name of the library: P proves that one of its sides has the name of MINE
		(define (clash mine side p) `(Lmpd (Lsyl (!! ylHasMono x (!! ax_gen x (Lsyl (bi2i ylOrC) ,side))) ,p) (sylc ylFits12 (La1i fits) ,mine)))
		(theorem F twFits ((P1 class) (fits #"yl_fits P1 (yl_or tw_prog ac_prog) tw_N mz")) #"yl_fits P1 tw_prog tw_N ac_N"
			(fits-by
				(split 'anr (clash (fst 'anl) 'orl 'anr) (clash (fst 'anl) 'orr '(Lsyl twNamed anr)))
				'(Lsyl twApart (iand anl (Lsyl twNamed anr)))
				'twFun '(!! twRows k) '(ax_mp fits (!! ylFits0 k))))
		(theorem F twAccFits ((P1 class) (fits #"yl_fits P1 (yl_or tw_prog ac_prog) tw_N mz")) #"yl_fits (yl_or P1 tw_prog) ac_prog ac_N mz"
			(fits-by
				(split 'anr
					(split '(Lsyl ylHasOr (Lsyl anl anl)) (clash 'anr 'orr '(Lsyl anr anl)) '(Lsyl twApart (iand anr (Lsyl anr anl))))
					'(Lsyl maHasNone anr))
				'(Lsyl maHasNone anr)
				'acFun '(!! acRows k)
				`(ax_mp (ax_mp fits (!! ylFits0 k)) (!! eximi k (!! ylSubE x (!! ax_gen x (Lsyl (bi2i ylOrC) orl)) ,(pS Z Z V))))))

		# No body is a call by itself. Those of `acc` end with ref_new or a jump to a value, and one has a store
		(define (sub-end n)
			(let ((clash (λ (m set) (leaf `(sylc absurd (La1i ,(ne n m)) ,(fst (inj (num n) 'hB (num m) set (tr2 `(mEqTrd ,(snd (fst (up 2))) ,(fst (fst (up 2)))) 'anr))))))))
				(named (uses '(a f i) '(Lsyl (bi1i (!! yoSubAt a f i)) anr)
					(el 'anr (el-or (el-or (el-or (clash 5 (vars 3)) (clash 6 (vars 2))) (clash 7 (vars 3))) (clash 7 (vars 3))))))))
		(define (end-stmt t) (str "(k = pr " t " B /\\ v = k) /\\ iterEdge v w yl_sub -> w = k"))
		(define (no-call n set)
			(let ((clash (λ (m) `(sylc absurd (La1i ,(ne n m)) ,(fst (inj (num n) set (num m) V (tr2 (up 2) 'anr)))))))
				`(Lmpd (exp ,(split 'anr (clash 13) (clash 14))) (La1i inot))))
		(define (body-end step no)
			(named `(Lsyl (!! maBodyI i c) (!! iald i (!! iald c (exp
				(Lsyl (,no hB) (mEqTrd (Lsyl (bi1i maOneAt) (Lsyl (!! ioInd v w (maOneS (,step hB))) (iand (iand anl (Lsyl (bi2i maOneAt) ,same)) anr))) anl))))))))
		(theorem F twEndS9 ((k v w set) (B class) (hB #"xSet B")) (end-stmt "(Tb1 u4)") (sub-end 9))
		(theorem F twEndS12 ((k v w set) (B class) (hB #"xSet B")) (end-stmt "(Tb0 (Tb0 (Tb1 u1)))") (sub-end 12))
		(theorem F twNoCall6 ((c i set) (B class) (hB #"xSet B")) #"i = pr (Tb0 (Tb1 u1)) B -> ~ (i = yl_out c \/ i = yl_wait c)" (no-call 6 'hB))
		(theorem F twNoCall9 ((c i set) (B class) (hB #"xSet B")) #"i = pr (Tb1 u4) B -> ~ (i = yl_out c \/ i = yl_wait c)" (no-call 9 'hB))
		(theorem F twNoCall12 ((c i set) (B class) (hB #"xSet B")) #"i = pr (Tb0 (Tb0 (Tb1 u1))) B -> ~ (i = yl_out c \/ i = yl_wait c)" (no-call 12 'hB))
		(theorem F twBodyEnd9 ((k set) (B class) (hB #"xSet B")) #"k = pr (Tb1 u4) B -> yl_body k" (body-end 'twEndS9 'twNoCall9))
		(theorem F twBodyEnd12 ((k set) (B class) (hB #"xSet B")) #"k = pr (Tb0 (Tb0 (Tb1 u1))) B -> yl_body k" (body-end 'twEndS12 'twNoCall12))
		(theorem F twDoS ((H J class) (k set) (bound v w set) (hH #"xSet H") (hJ #"xSet J"))
			#"(k = yb_do H J /\ v ec. maSub k J) /\ iterEdge v w yl_sub -> w ec. maSub k J"
			(named (el '(Lsyl (bi1i (!! maSubAt j)) (Lsyl anr anl)) (el-or
				(leaf `(Lsyl (bi2i (!! maSubAt j)) (orrd ,(put-as 'j 'hJ
					(uses '(a f i) `(Lsyl (bi1i (!! yoSubAt a f i)) ,(snd (up 2)))
						(let*
							((k-is `(mEqTrd ,(at 4 1) ,(fst (fst (up 4)))))
								(clash (λ (n set) (leaf `(sylc absurd (La1i ,(ne 6 n)) ,(fst (inj (num 6) (pS 'hH 'hJ) (num n) set (tr2 k-is 'anr))))))))
							(el 'anr (el-or
								(el-or
									(el-or
										(clash 5 (vars 3))
										(leaf (let* ((e (inj (num 6) (pS 'hH 'hJ) (num 6) (vars 2) (tr2 k-is 'anr))) (f (inj 'hH 'hJ V V (snd e))))
												`(iand ,(at 4 2) (Lsyl ioR0 ,(tr2 (snd f) `(opsSym ,(at 4 2))))))))
									(clash 7 (vars 3)))
								(clash 7 (vars 3))))))))))
				(el-ex '(j) (leaf `(Lsyl (bi2i (!! maSubAt j)) (orrd
					,(ex '(j) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1))))))))))))))
		(theorem F twBodyDo ((H class) (k j set) (hH #"xSet H")) #"yl_body j /\ k = yb_do H j -> yl_body k"
			(named `(Lsyl (!! maBodyI i c) (!! iald i (!! iald c (exp
				,(el `(Lsyl (bi1i (!! maSubAt j1)) (Lsyl (!! ioInd v w (twDoS hH ,V)) (iand (iand ,(snd (up 1)) (Lsyl (bi2i (!! maSubAt j1)) (orld ,same))) anr)))
					(el-or
						(leaf `(Lsyl (twNoCall6 ,(pS 'hH V)) (mEqTrd anr ,(snd (up 2)))))
						(el-ex '(j1) (leaf
							`(Lmpd (mpbid (Lsyl ylChainL (Lsyl (bi1i mSetEq) ,(fst 'anr))) ,(snd 'anr)) ,(all-of '(i c) `(Lsyl (!! maBodyE i c) ,(fst (up 2)))))))))))))))
		(define (body-is k eq names)
			(define rest (caddr (set-of-body k)))
			(define (after rule step j)
				(wits (list (list (car names) (set-of-body j)))
					`(Lsyl ,rule (iand ,(body-is j 'anr (cdr names)) (mEqTrd (Lsyl ,eq anl) ,(step '(opsSym anr)))))))
			(define (in p) `(Lsyl xEq2 ,p))
			(case (car k)
				((oLet) (after `(maBodyLet ,(num (cadr k)) ,(set-of-op (caddr k))) (λ (p) (in (in (in p)))) (cadddr k)))
				((oDo) (after `(twBodyDo ,(set-of-op (cadr k))) (λ (p) (in (in p))) (caddr k)))
				((oJump) `(Lsyl (maBodyEnd8 ,rest) ,eq))
				((oJumpInd) `(Lsyl (twBodyEnd9 ,rest) ,eq))
				((oNew) `(Lsyl (twBodyEnd12 ,rest) ,eq))))
		(define (plain blocks)
			(named `(!! ax_gen b (!! ax_gen s (!! ax_gen k ,(foldr (λ (b rest)
				`(Lsyl (eori (Lsyl ,(body-is (caddr b) 'Lid '(j1 j2 j3 j4 j5)) ,(snd (inj V V (cadr b) (set-of-body (caddr b)) 'anr))) (Lsyl ,rest anr)) (ylSetE ,V ,(vars 2))))
				'(Lsyl xNone (iand (La1i mEqId) Lid)) blocks))))))
		(theorem F twPlain () #"yl_plain tw_prog" (plain tw-blocks))
		(theorem F twAccPlain () #"yl_plain ac_prog" (plain ac-blocks))

		# The answers of the library
		(define TUPLE `(xSetP ,V (xSetP hX (xSetP ,V hY))))
		(theorem F twROut ((J F X Y class) (c f set) (bound d f2 t set) (hX #"xSet X") (hY #"xSet Y"))
			#"pr c (pr X (pr f Y)) e. tw_R J F -> E. d E. f2 ((c = tw_of d /\ f = tw_of f2) /\ (pr d (pr X (pr f2 Y)) e. ac_R J F /\ ~ E. t d = ac_cAdd t)) \/ E. t (c = tw_of (ac_cAdd t) /\ f = tw_of (ac_ev u4 mz))"
			(named (wits `((w1 ,TUPLE))
				(el `(Lsyl (bi1i (!! ylOrAt z9 x9 (xSetP ,V (xSetP hX (xSetP ,V hY))))) anl) (el-or
					(leaf (uses '(c1 y1 e1 z1) `(Lsyl (bi1i (!! twSameAt c1 y1 e1 z1 t)) (Lsyl ylMem (iand ,(at 2 1) anr)))
						(let* ((p (inj V `(xSetP hX (xSetP ,V hY)) (of V) (pS V (of V) V) (tr2 (at 3 1) (fst 'anr)))) (q (inj 'hX `(xSetP ,V hY) V (pS (of V) V) (snd p))) (r (inj V 'hY (of V) V (snd q))))
							`(orld ,(put-as 'd V (put-as 'f2 V
								(let ((l (λ (p) (list 'Lsyl p (up 2)))) (d-is `(opsSym ,(at 2 1))) (f-is '(opsSym anr)))
									`(iand (iand (mEqTrd ,(l (fst p)) (Lsyl xEq2 ,d-is)) (mEqTrd ,(l (fst r)) (Lsyl xEq2 ,f-is)))
										(iand (sylc xElL ,(cong2 d-is (cong2 (l `(opsSym ,(fst q))) (cong2 f-is (l `(opsSym ,(snd r)))))) ,(l (fst (snd 'anr))))
											(mpbid (Lsyl twNotAddC ,d-is) ,(l (snd (snd 'anr)))))))))))))
					(leaf (uses '(h1 m1 g1 i1 x1 t1 n1 d1) `(Lsyl (bi1i (!! twAddAt h1 m1 g1 i1 x1 t1 n1 d1)) (Lsyl ylMem (iand ,(at 2 1) anr)))
						(let* ((e (of (pS (num 16) (num 4) Z))) (y (pS (num 3) (pS V V) (ac-sets 'objs))) (p (inj V `(xSetP hX (xSetP ,V hY)) (of (one 1)) (pS AT e y) (tr2 (at 3 1) (fst 'anr)))) (q (inj 'hX `(xSetP ,V hY) AT (pS e y) (snd p))) (r (inj V 'hY e y (snd q))))
							`(orrd ,(put-as 't V `(iand (mEqTrd (Lsyl ,(fst p) anl) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))))) (Lsyl ,(fst r) anl))))))))))))
		(define EVENT " -> E. y e = tw_of y")
		(theorem F twQEv ((J class) (c x e set) (bound y set)) (str "pr c (pr x e) e. tw_Q J" EVENT)
			(named (uses '(c2 e2) `(Lsyl (!! twQOut c2 e2 ,V) Lid) (put-as 'y V `(mEqTrd ,(list 'Lsyl (snd (fst 'anr)) 'anl) (Lsyl xEq2 (opsSym anr)))))))
		(theorem F twREv ((J F class) (c x e v set) (bound y set)) (str "pr c (pr x (pr e v)) e. tw_R J F" EVENT)
			(named (el `(Lsyl (!! twROut d f2 t ,V ,V) Lid) (el-or
				(el-ex '(d f2) (leaf (put-as 'y V `(mEqTrd ,(list 'Lsyl (snd (fst 'anr)) 'anl) (Lsyl xEq2 (opsSym anr))))))
				(el-ex '(t) (leaf (put-as 'y (pS (num 16) (num 4) Z) `(mEqTrd ,(list 'Lsyl (snd 'anr) 'anl) (Lsyl xEq2 (opsSym anr))))))))))
		(theorem F twEvent ((J F class) (e set) (bound y c x v set)) (str "yl_eventOf (tw_Q J) (tw_R J F) e" EVENT)
			(named (el 'Lid (el-ex '(c x) (el-or (leaf '(Lsyl (!! twQEv y) anr)) (el-ex '(v) (leaf '(Lsyl (!! twREv y) anr))))))))
		(theorem F twOwnEvents ((J F class)) #"yl_ownEvents (tw_Q J) (tw_R J F) (ac_Q J) (ac_R J F)"
			(named `(!! ax_gen e ,(uses '(y) '(Lsyl (!! twEvent y c x v) Lid)
				`(Lmpd (exp ,(split 'anr
					`(Lsyl (maSys ,(num 17) ,(ne 17 0) ,(ne 17 1) ,(ne 17 60)) (iand ,(snd (up 2)) anr))
					(uses '(y1) '(Lsyl (!! maEvent y1 c x v) anr) `(sylc absurd (La1i ,(ne 17 16)) ,(fst (inj (num 17) V (num 16) V (tr2 (snd (up 3)) 'anr)))))))
					(La1i inot))))))

		# The contracts
		(theorem F twRowC ((B S C D class)) #"C = D -> (pr B (pr S C) e. tw_N <-> pr B (pr S D) e. tw_N)" (proof (by congr)))
		(theorem F twRowUp ((d a r set) (bound b s set)) #"pr a (pr r d) e. ac_N -> E. b E. s pr b (pr s (tw_of d)) e. tw_N"
			(let ((arm (λ (n key row) (leaf (put-as 'b (num n) (put-as 's (ac-sets key)
								`(sylc xElL ,(cong2 `(opsSym ,(at 2 1)) (cong2 '(opsSym anr) `(Lsyl xEq2 (opsSym ,(list 'Lsyl (snd 'anr) (up 2)))))) (La1i ,row))))))))
				(named (el '(Lsyl (!! acNOut t1 xSetS) Lid) (el-ex '(t1) (el-or (el-or (arm 12 'new '(!! twNNew t1)) (arm 13 'add '(!! twNAdd t1))) (arm 14 'get '(!! twNGet t1))))))))
		(theorem F twAcRow ((J F class) (d set) (bound c b s set) (hF #"xSet F")) #"yl_has (ac_Q J) d \/ yl_has (ac_R J F) d -> E. b E. s pr b (pr s d) e. ac_N"
			'(Lsyl (ax_mp (ax_mp maOwn (!! ylOwnE c b s)) anl) (eori (Lsyl orl orr) orr)))
		(theorem F twAcRowQ ((J class) (d set) (bound c b s set)) #"yl_has (ac_Q J) d -> E. b E. s pr b (pr s d) e. ac_N"
			`(Lsyl (!! twAcRow c b s ,Z) orl))
		(theorem F twAcRowR ((J F class) (d set) (bound c b s set)) #"yl_has (ac_R J F) d -> E. b E. s pr b (pr s d) e. ac_N"
			'(Lsyl (ax_mp (ax_mp maOwn (!! ylOwnE c b s)) anl) orr))
		# the row of C from that of the contract of `acc` that `acc` allows, P
		(define (up-row c-is row set p)
			(uses '(a1 r1) `(Lsyl (!! ,row c0 a1 r1) (Lsyl (yoHasI ,set) ,p))
				`(mpbird (!! exeqd b (!! exeqd s (Lsyl twRowC ,(list 'Lsyl c-is 'anl)))) (Lsyl (!! twRowUp b s) anr))))
		(define PAIR (vars 2))
		# the contract of the row that is 1 of the last ROW, with the first part C and the rest Y
		(define (first-is c y d eq) (fst (inj V V c y (tr2 (at d 1) eq))))
		(theorem F twOwnQ ((J class) (c x set) (bound b s set)) #"pr c x e. tw_Q J -> E. b E. s pr b (pr s c) e. tw_N"
			(named (wits `((w1 ,PAIR))
				(uses '(c1 y1 e1) (out-of '(!! twQAt c1 y1 e1))
					(up-row (first-is (of V) (pS V (of V)) 2 (fst 'anr)) 'twAcRowQ PAIR (snd 'anr))))))
		(theorem F twOwnR ((J F class) (c x set) (bound b s set)) #"pr c x e. tw_R J F -> E. b E. s pr b (pr s c) e. tw_N"
			(named (wits `((w1 ,PAIR))
				(el `(Lsyl (bi1i (!! ylOrAt z9 x9 ,PAIR)) anl) (el-or
					(leaf (uses '(c1 y1 e1 z1) `(Lsyl (bi1i (!! twSameAt c1 y1 e1 z1 t)) (Lsyl ylMem (iand ,(at 2 1) anr)))
						(up-row (first-is (of V) (pS V (of V) V) 3 (fst 'anr)) 'twAcRowR (vars 3) (fst (snd 'anr)))))
					(leaf (uses '(h1 m1 g1 i1 x1 t1 n1 d1) `(Lsyl (bi1i (!! twAddAt h1 m1 g1 i1 x1 t1 n1 d1)) (Lsyl ylMem (iand ,(at 2 1) anr)))
						(let ((c-is (first-is (of (one 1)) (pS AT (of (pS (num 16) (num 4) Z)) (num 3) (pS V V) (ac-sets 'objs)) 3 (fst 'anr))))
							(put-as 'b (num 13) (put-as 's (ac-sets 'add)
								`(sylc xElL ,(cong2 `(opsSym ,(at 2 1)) (cong2 '(opsSym anr) `(opsSym ,(list 'Lsyl c-is (up 2))))) (La1i (!! twNAdd t1)))))))))))))
		(theorem F twOwn ((J F class)) #"yl_own tw_N mz (tw_Q J) (tw_R J F)"
			(named `(!! ax_gen c (iani
				(eori (eori maInNone
					,(uses '(x) '(Lsyl (!! ylHasE x) Lid) '(Lsyl (!! twOwnQ b s) anr)))
					,(uses '(x) '(Lsyl (!! ylHasE x) Lid) '(Lsyl (!! twOwnR b s) anr)))
				(ax_mp (Lsyl maInNone anl) inot)))))
		(define (number-of n rows) (named (el rows (el-ex '(t1) (let ((arm (λ (c) (leaf (put-as 'y c `(mEqTrd ,(list 'Lsyl (snd 'anr) 'anl) (Lsyl xEq2 (opsSym anr))))))) (c-of (λ (c) (if (= n 17) c (caddr c)))))
			(el-or (el-or (arm (c-of NEW)) (arm (c-of (one 1)))) (arm (c-of (one 2)))))))))
		(theorem F twNumber ((b s c set) (bound y set)) #"pr b (pr s c) e. tw_N -> E. y c = pr (Tb1 u8) y" (number-of 17 '(Lsyl (!! twNOut t1 xSetS) Lid)))
		(theorem F twAcNumber ((b s c set) (bound y set)) #"pr b (pr s c) e. ac_N -> E. y c = pr u10 y" (number-of 16 '(Lsyl (!! acNOut t1 xSetS) Lid)))
		(theorem F twNoRow ((Q wff) (bound b d s r c set)) #"E. b E. d E. s E. r E. c (pr b (pr s c) e. tw_N /\ pr d (pr r c) e. ac_N) -> Q"
			(named (el-ex '(b d s r c)
				(uses '(y) '(Lsyl (!! twNumber y) anl) (uses '(z) `(Lsyl (!! twAcNumber z) ,(snd (up 1)))
					`(sylc absurd (La1i ,(ne 17 16)) ,(fst (inj (num 17) V (num 16) V (tr2 (at 2 1) 'anr)))))))))
		(theorem F twContracts () #"yl_apart tw_N ac_N" (named `(mt (!! twNoRow b d s r c) ,(ne 1 0))))

		# The links. The interface that stays open is that of `acc` with the empty one
		(theorem F twOrNil ((A class)) #"yl_or A mz = A" (named '(ax_mp (!! ax_gen x (ibii (Lsyl (eori Lid maInNone) (bi1i ylOrC)) (Lsyl (bi2i ylOrC) orl))) (!! ylSetsEq x))))
		(theorem F twNamesC ((P1 P2 N1 X1 Q1 R1 N X Q R M Y O S class)) #"(N = M /\ X = Y) /\ (Q = O /\ R = S) -> (yl_names P1 P2 N1 X1 Q1 R1 N X Q R <-> yl_names P1 P2 N1 X1 Q1 R1 M Y O S)" (proof (by congr)))
		(theorem F twEventsC ((Q1 R1 Q R O S class)) #"Q = O /\ R = S -> (yl_ownEvents Q1 R1 Q R <-> yl_ownEvents Q1 R1 O S)" (proof (by congr)))
		(theorem F twFitsC ((P1 P2 N1 N M class)) #"N = M -> (yl_fits P1 P2 N1 N <-> yl_fits P1 P2 N1 M)" (proof (by congr)))
		(theorem F twOpenC ((A N M class)) #"N = M -> yl_open A N = yl_open A M" (proof (by congr)))
		(theorem F twStepC ((A N X Q R M Y O S class)) #"(N = M /\ X = Y) /\ (Q = O /\ R = S) -> yl_step A N X Q R = yl_step A M Y O S" (proof (by congr)))
		(define both '(iani twOrNil twOrNil))
		(define all (list 'iani both both))
		(theorem F twNames1 ((P1 J F class) (fits #"yl_fits P1 (yl_or tw_prog ac_prog) tw_N mz") (plain #"yl_plain P1"))
			#"yl_names P1 tw_prog tw_N mz (tw_Q J) (tw_R J F) ac_N mz (ac_Q J) (ac_R J F)"
			'(iani (iani (twFits fits) plain) (iani twContracts (iani twOwn maOwn))))
		(theorem F pub tw_links ((P1 class) (fits #"yl_fits P1 (yl_or tw_prog ac_prog) tw_N mz") (plain #"yl_plain P1"))
			#"yl_links P1 tw_prog tw_N mz (tw_Q ac_J) (tw_R ac_J ac_F) (tw_C ac_J ac_F) ac_N mz (ac_Q ac_J) (ac_R ac_J ac_F)"
			'(iani (twNames1 fits plain) (iani twOwnEvents (tw_does ac_lawful (twFits fits)))))
		(theorem F pub tw_accLinks ((P1 class) (fits #"yl_fits P1 (yl_or tw_prog ac_prog) tw_N mz") (plain #"yl_plain P1"))
			#"yl_links (yl_or P1 tw_prog) ac_prog ac_N mz (ac_Q ac_J) (ac_R ac_J ac_F) mz mz mz mz mz"
			'(iani (iani (iani (twAccFits fits) (ax_mp (iani plain twPlain) ylPlainOr)) (iani maApart (iani maOwn maOwn0))) (iani maOwnEvents (ac_does (twAccFits fits)))))
		(theorem F pub tw_ships ((P1 class) (fits #"yl_fits P1 (yl_or tw_prog ac_prog) tw_N mz") (plain #"yl_plain P1"))
			#"yl_links P1 (yl_or tw_prog ac_prog) tw_N mz (tw_Q ac_J) (tw_R ac_J ac_F) (yl_via (tw_C ac_J ac_F) (ac_Q ac_J) (ac_R ac_J ac_F) mz) mz mz mz mz"
			(named `(!! yl_linksBelowOf b s c
				(ax_mp (twNames1 fits plain) (bi2i (ax_mp ,all twNamesC)))
				(ax_mp twOwnEvents (bi2i (ax_mp ,both twEventsC)))
				(!! twAcRows b s c) twAccPlain
				(ax_mp
					(tw_does ac_lawful (ax_mp (!! yl_belowFits b s c (!! twAcRows b s c) (ax_mp (twFits fits) (bi2i (ax_mp twOrNil twFitsC))) (twAccFits fits)) (bi1i (ax_mp twOrNil twFitsC))))
					(bi2i (ax_mp (iani (ax_mp twOrNil twOpenC) (ax_mp ,all twStepC)) ylDoesPT)))
				(tw_accLinks fits plain))))
		(theorem F twViaAt ((C1 Q R C class) (w set) (bound f e g set))
			#"w ec. yl_via C1 Q R C <-> E. f E. e (w = pr f e /\ (pr f e e. C1 /\ ~ yl_eventOf Q R e \/ E. g ((pr f g e. C1 /\ yl_eventOf Q R g) /\ pr g e e. C)))"
			'(!! mBeta x (!! exeqd f (!! exeqd e (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F twCOut ((J F class) (f e set)) #"pr f e e. tw_C J F -> yl_eventOf (ac_Q J) (ac_R J F) e"
			(named (wits `((w1 ,PAIR))
				(uses '(a1 b1) (out-of '(!! twCAt a1 b1))
					`(mpbird (Lsyl twEvC ,(snd (inj V V (of V) V (tr2 (at 2 1) (fst 'anr))))) ,(snd 'anr))))))
		(theorem F twNoVia ((C1 Q R class) (e f set) (W wff) (bound g set)) #"E. g ((pr f g e. C1 /\ yl_eventOf Q R g) /\ pr g e e. mz) -> W"
			'(!! eex g (Lsyl xNone (iand (La1i mEqId) anr))))
		(theorem F pub tw_quiet ((J F class) (f e set)) #"~ pr f e e. yl_via (tw_C J F) (ac_Q J) (ac_R J F) mz"
			(named `(ax_mp ,(wits `((w1 ,PAIR))
				(uses '(f1 e1) (out-of '(!! twViaAt f1 e1 g))
					(split (snd 'anr)
						`(sylc absurd ,(snd 'anr) (Lsyl twCOut ,(fst 'anr)))
						'(Lsyl (!! twNoVia g) anr)))) inot)))
))
