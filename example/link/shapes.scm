(define-library (example link shapes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) uses im-ex map-ex renamed with-sets up at fst snd pth ex same pS num ne named note split wits put-as cong2 to tr2 all-of)
		(frontend sx baseline proof exec)
		(only (model yair link tac) el el-ex el-and el-or leaf)
		(only (model yair link step) V vars inj iands state-eq)
		(only (example link acc) ac-sets)
		(prefix (only (example link acc) F) example/link/acc:)
		(prefix (only (example link ask) F) example/link/ask:))
	(export F)
	(begin
		(define F (unit "example/link/shapes"))
		(import-unit F example/link/ask:F)
		(import-unit F example/link/acc:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		(define AT (pS (pS V V) V))
		(define (ev-set a b) (pS (num 16) a b))
		(define NEW (pS Z Z))
		(define (one k) (pS (num k) V))
		(define ANS "pr c (pr (yl_at h m g) (pr f (pr k (yl_at i n a)))) e. ")

		# What the equation P of w1, as an answer, and as one of the sets C, F, K and G says of each part
		(define (answer-is p c f k g)
			(let*
				((p0 (inj V (pS AT V V AT) c (pS AT f k (pS (pS V V) g)) p)) (p1 (inj AT (pS V V AT) AT (pS f k (pS (pS V V) g)) (snd p0)))
					(a (inj (vars 2) V (vars 2) V (fst p1))) (b (inj V V V V (fst a)))
					(p2 (inj V (pS V AT) f (pS k (pS (pS V V) g)) (snd p1))) (p3 (inj V AT k (pS (pS V V) g) (snd p2)))
					(p4 (inj (vars 2) V (vars 2) g (snd p3))) (p5 (inj V V V V (fst p4))))
				(list (cons 'c (fst p0)) (cons 'h (fst b)) (cons 'm (snd b)) (cons 'g (snd a)) (cons 'f (fst p2)) (cons 'k (fst p3))
					(cons 'a (snd p4)) (cons 'i (fst p5)) (cons 'n (snd p5)))))
		(define (part is x) (cdr (assq x is)))
		(define (head is) `(iand (iand ,(part is 'f) ,(part is 'k)) (iand ,(to (part is 'n) (part is 'm)) ,(part is 'a))))
		(define (names is . xs) (map (λ (x) (assq x is)) xs))
		(define W `((w1 ,(pS V AT V V AT))))
		(define (out at) `(Lsyl (bi1i ,at) (Lsyl ylMem (iand anr anl))))
		(theorem F acMadeOut ((J F class) (c h m g f k i n a set) (bound t set))
			(str ANS "ac_madeR J F -> c = ac_cNew /\\ E. t (((f = ac_ev (Tb1 u1) u1 /\\ k = u1) /\\ (n = m /\\ a = ac_vObj t)) /\\ (pr t (pr mz i) e. J /\\ (yl_only F t h i /\\ yl_fresh F t h)))")
			(named (wits W
				(el (out '(!! acMadeAt h1 m1 g1 i1 t1)) (el-ex '(h1 m1 g1 i1 t1) (leaf
					(let ((is (answer-is (tr2 (at 2 1) (fst 'anr)) NEW (ev-set (num 3) (num 1)) (num 1) (ac-sets 'objs))))
						`(iand ,(part is 'c) ,(put-as 't V
							(let ((u (λ (p) `(Lsyl ,p anl))))
								`(iand (iand ,(fst (u (head is))) (iand ,(fst (u (snd (head is)))) (mEqTrd ,(snd (snd (u (head is)))) (Lsyl congr_ac_vObj (opsSym anr)))))
									,(renamed (list (cons 't 'anr) (cons 'h (u (part is 'h))) (cons 'i (u (part is 'i))))
										(λ (lf rl eq) (rl '(and (wcel (pr t (pr mz i)) J) (and (yl_only F t h i) (yl_fresh F t h))) (u (snd 'anr))))))))))))))))
		(theorem F acFullOut ((c h m g f k i n a set))
			(str ANS "ac_fullR -> c = ac_cNew /\\ ((f = ac_ev (Tb1 u1) mz /\\ k = u2) /\\ (n = m /\\ a = sxd_from1 mz))")
			(named (wits W
				(el (out '(!! acFullAt h1 m1 g1)) (el-ex '(h1 m1 g1) (leaf
					(let ((is (answer-is (tr2 (at 2 1) 'anr) NEW (ev-set (num 3) Z) (num 2) (ac-sets 'none))))
						`(iand ,(part is 'c) ,(head is)))))))))
		(theorem F acAddROut ((J F class) (c h m g f k i n a set) (bound t d set))
			(str ANS "ac_addR J F -> E. t E. d ((c = ac_cAdd t /\\ ((f = ac_ev u4 mz /\\ k = Tb1 u1) /\\ (n = m /\\ a = ac_vObj t))) /\\ (yb_at g u2 (yb_bv u40) d /\\ ac_sum J F t d h i))")
			(named (wits W
				(el (out '(!! acAddRAt h1 m1 g1 i1 t d)) (el-ex '(h1 m1 g1 i1) (list 'Lcom12 (im-ex '(t d)
					(let ((is (answer-is (tr2 (at 2 1) (fst 'anr)) (one 1) (ev-set (num 4) Z) (num 3) (ac-sets 'objs))))
						`(iand (iand ,(part is 'c) ,(head is))
							,(renamed (names is 'h 'g 'i) (λ (lf rl eq) (rl '(and (yb_at g u2 (yb_bv u40) d) (ac_sum J F t d h i)) (snd 'anr)))))))))))))
		(theorem F acGetROut ((J class) (c h m g f k i n a set) (bound t z set))
			(str ANS "ac_getR J -> E. t E. z ((c = ac_cGet t /\\ ((f = ac_ev (Tb1 u2) z /\\ k = u2) /\\ (n = m /\\ a = ac_vVal t z))) /\\ pr t (pr z h) e. J)")
			(named (wits W
				(el (out '(!! acGetRAt h1 m1 g1 t z)) (el-ex '(h1 m1 g1) (list 'Lcom12 (im-ex '(t z)
					(let ((is (answer-is (tr2 (at 2 1) (fst 'anr)) (one 2) (ev-set (num 5) V) (num 2) (ac-sets 'vals))))
						`(iand (iand ,(part is 'c) ,(head is))
							,(renamed (names is 'h) (λ (lf rl eq) (rl '(wcel (pr t (pr z h)) J) (snd 'anr)))))))))))))
		# contracts with different tags
		(define tags (list (cons Z Z) (cons (num 1) V) (cons (num 2) V)))
		(define (clash i k p q)
			(let ((a (list-ref tags i)) (b (list-ref tags k)))
				`(sylc absurd (La1i ,(ne i k)) ,(fst (inj (car a) (cdr a) (car b) (cdr b) (tr2 p q))))))
		(define RSET (pS V AT V V AT))
		(define (four p a b c d)
			(define (or-at p) `(Lsyl (bi1i (!! ylOrAt z1 x1 ,RSET)) ,p))
			(el (or-at p) (el-or
				(list 'Lsyl (el-or a b) (list 'bi1i (list '!! 'ylOrAt 'z1 'x1 RSET)))
				(list 'Lsyl (el-or c d) (list 'bi1i (list '!! 'ylOrAt 'z1 'x1 RSET))))))
		(theorem F pub ac_answersNew ((J F class) (c h m g f k i n a set) (bound t set))
			(str "c = ac_cNew /\\ " ANS "ac_R J F -> E. t (((f = ac_ev (Tb1 u1) u1 /\\ k = u1) /\\ (n = m /\\ a = ac_vObj t)) /\\ (pr t (pr mz i) e. J /\\ (yl_only F t h i /\\ yl_fresh F t h))) \\/ (f = ac_ev (Tb1 u1) mz /\\ k = u2) /\\ (n = m /\\ a = sxd_from1 mz)")
			(named (four 'anr
				(leaf `(orld ,(snd '(Lsyl (!! acMadeOut t) anr))))
				(leaf `(orrd ,(snd '(Lsyl acFullOut anr))))
				(leaf (uses '(t2 d2) '(Lsyl (!! acAddROut t2 d2) anr) (clash 0 1 (fst (up 2)) (fst (fst 'anr)))))
				(leaf (uses '(t2 d2) '(Lsyl (!! acGetROut t2 d2) anr) (clash 0 2 (fst (up 2)) (fst (fst 'anr))))))))
		# T is that of the contract
		(define (same-t k p q) (snd (inj (num k) V (num k) V (tr2 p q))))
		(theorem F pub ac_answersAdd ((J F class) (c h m g f k i n a t set) (bound d set))
			(str "c = ac_cAdd t /\\ " ANS "ac_R J F -> E. d (((f = ac_ev u4 mz /\\ k = Tb1 u1) /\\ (n = m /\\ a = ac_vObj t)) /\\ (yb_at g u2 (yb_bv u40) d /\\ ac_sum J F t d h i))")
			(named (four 'anr
				(leaf (clash 1 0 (fst (up 1)) (fst '(Lsyl (!! acMadeOut t2) anr))))
				(leaf (clash 1 0 (fst (up 1)) (fst '(Lsyl acFullOut anr))))
				(leaf (el '(Lsyl (!! acAddROut t2 d) anr) (el-ex '(t2) (list 'Lcom12 (im-ex '(d)
					(let ((e (same-t 1 (fst (up 2)) (fst (fst 'anr)))) (hd (snd (fst 'anr))))
						`(iand (iand ,(fst hd) (iand ,(fst (snd hd)) (mEqTrd ,(snd (snd hd)) (Lsyl congr_ac_vObj (opsSym ,e)))))
							,(renamed `((t . ,e)) (λ (lf rl eq) (rl '(and (yb_at g u2 (yb_bv u40) d) (ac_sum J F t d h i)) (snd 'anr)))))))))))
				(leaf (uses '(t2 d2) '(Lsyl (!! acGetROut t2 d2) anr) (clash 1 2 (fst (up 2)) (fst (fst 'anr))))))))
		(theorem F pub ac_answersGet ((J F class) (c h m g f k i n a t set) (bound z set))
			(str "c = ac_cGet t /\\ " ANS "ac_R J F -> E. z (((f = ac_ev (Tb1 u2) z /\\ k = u2) /\\ (n = m /\\ a = ac_vVal t z)) /\\ pr t (pr z h) e. J)")
			(named (four 'anr
				(leaf (clash 2 0 (fst (up 1)) (fst '(Lsyl (!! acMadeOut t2) anr))))
				(leaf (clash 2 0 (fst (up 1)) (fst '(Lsyl acFullOut anr))))
				(leaf (uses '(t2 d2) '(Lsyl (!! acAddROut t2 d2) anr) (clash 2 1 (fst (up 2)) (fst (fst 'anr)))))
				(leaf (el '(Lsyl (!! acGetROut t2 z) anr) (el-ex '(t2) (list 'Lcom12 (im-ex '(z)
					(let ((e (same-t 2 (fst (up 2)) (fst (fst 'anr)))) (hd (snd (fst 'anr))))
						`(iand (iand ,(fst hd) (iand ,(fst (snd hd)) (mEqTrd ,(snd (snd hd)) (Lsyl congr_ac_vVal (iand (opsSym ,e) ,same)))))
							(sylc xElL (Lsyl xEq1 (opsSym ,e)) ,(snd 'anr))))))))))))

		(define QSET (pS V AT V))
		(define (three p a b c) (el `(Lsyl (bi1i (!! ylOrAt z1 x1 ,QSET)) ,p) (el-or a (list 'Lsyl (el-or b c) (list 'bi1i (list '!! 'ylOrAt 'z1 'x1 QSET))))))
		(theorem F pub ac_eventQ ((J class) (c h m g e set) (bound x set)) #"pr c (pr (yl_at h m g) e) e. ac_Q J -> E. x e = pr u10 x"
			(named (three 'Lid
				(leaf (put-as 'x NEW `(mEqTrd (Lsyl ,(snd '(Lsyl acNewQOut anr)) anl) (Lsyl xEq2 (opsSym anr)))))
				(leaf (uses '(t a n) '(Lsyl (!! acAddQOut t a n) anr) (put-as 'x (pS (num 1) V) `(mEqTrd ,(snd (fst (at 3 2))) (Lsyl xEq2 (opsSym anr))))))
				(leaf (uses '(t a) '(Lsyl (!! acGetQOut t a) anr) (put-as 'x (pS (num 2) Z) `(mEqTrd ,(snd (fst (at 3 2))) (Lsyl xEq2 (opsSym anr)))))))))

		# the row of N that the name b of the call has
		(define (rows b arms)
			(define (arm k)
				(if (procedure? (list-ref arms k)) (leaf ((list-ref arms k) (snd 'anr)))
					(leaf `(sylc absurd (La1i ,(ne (list-ref arms k) b)) ,(tr2 (fst (fst 'anr)) (if (= b 5) (fst (fst (up 1))) (fst (fst (fst (up 1))))))))))
			(named (el `(Lsyl (!! acNOut t1 (yoTypesSetC xSetS)) ,(if (= b 5) 'anr (fst 'anr))) (el-ex '(t1) (el-or (el-or (arm 0) (arm 1)) (arm 2))))))
		(theorem F acSameT ((g t s set)) #"(yl_fun g /\ yb_at g u1 yo_any t) /\ yb_at g u1 yo_any s -> s = t"
			(snd (inj ANY V ANY V `(Lsyl (ylFunE ,(num 1) (xSetP ,ANY ,V) (xSetP ,ANY ,V)) (iand ,(fst 'anl) (iand anr ,(snd 'anl)))))))
		# with the call D that Q allows, which is one of T2, the object given is the T of the contract C
		(define (allowed k out arg)
			(λ (p)
				(let ((base (λ (q) `(Lsyl ,q anl))) (d (λ (i) (at i 1))))
					(define (no j rule) (leaf (rule (λ (q) (clash k j (snd (d 2)) q)))))
					(define yes
						(leaf (out (λ (n t-at d-is)
							`(mEqTrd ,d-is ,(to `(Lsyl xEq2 (Lsyl acSameT (iand ,(snd (fst (fst (up n)))) ,t-at))) (snd (fst (up n)))))))))
					(three (snd (snd (up 1)))
						(no 0 (λ (go) (go (fst '(Lsyl acNewQOut anr)))))
						(if (= k 1) yes (leaf (uses '(t2 a2 n2) '(Lsyl (!! acAddQOut t2 a2 n2) anr) (clash k 1 (snd (at 3 1)) (fst (fst 'anr))))))
						(if (= k 2) yes (leaf (uses '(t2 a2) '(Lsyl (!! acGetQOut t2 a2) anr) (clash k 2 (snd (at 3 1)) (fst (fst 'anr))))))))))
		(define ONE " /\\ (pr b (pr (yb_types g) d) e. ac_N /\\ pr d (pr (yl_at h m g) e) e. ac_Q J) -> d = c")
		(theorem F pub ac_oneAdd ((J class) (h m g b c d e t set)) (str "((b = u8 /\\ (yl_fun g /\\ yb_at g u1 yo_any t)) /\\ c = ac_cAdd t)" ONE)
			(rows 8 (list 5 (allowed 1 (λ (go) (uses '(t2 a2 n2) '(Lsyl (!! acAddQOut t2 a2 n2) anr) (go 3 (fst (snd (snd 'anr))) (fst (fst 'anr))))) #f) 9)))
		(theorem F pub ac_oneGet ((J class) (h m g b c d e t set)) (str "((b = Tb1 u4 /\\ (yl_fun g /\\ yb_at g u1 yo_any t)) /\\ c = ac_cGet t)" ONE)
			(rows 9 (list 5 8 (allowed 2 (λ (go) (uses '(t2 a2) '(Lsyl (!! acGetQOut t2 a2) anr) (go 3 (snd (snd 'anr)) (fst (fst 'anr))))) #f))))
		(theorem F pub ac_oneNew ((b c d g set)) #"(b = Tb1 u2 /\ c = ac_cNew) /\ pr b (pr (yb_types g) d) e. ac_N -> d = c"
			(rows 5 (list (λ (p) (to p (snd (fst (up 1))))) 8 9)))

		# functions
		(theorem F pub ac_funNil () #"yl_fun mz" '(ax_mp tru (Lsyl (bi2i (!! ylFunAt i x y)) (!! iald i (!! iald x (!! iald y (exp (Lsyl xNone (iand (La1i mEqId) anr)))))))) )
		(define (fun-by rule both)
			`(Lsyl (bi2i (!! ylFunAt i x y)) (!! iald i (!! iald x (!! iald y (exp (exp
				,(both `(Lsyl (bi1i (!! ,rule j1)) ,(at 2 1)) `(Lsyl (bi1i (!! ,rule j2)) ,(at 2 2))))))))))
		(define (tail-is d1 d2 d fun)
			`(Lmpd (sylc xElL (Lsyl xEq1 (Lsyl (bi1i skvMsInj) ,(tr2 (fst (at d d2)) (fst (at d d1))))) ,(snd (at d d2)))
				(Lmpd ,(snd (at d d1)) (Lsyl ylFunS ,fun))))
		(theorem F pub ac_funCons ((V M class)) #"yl_fun M -> yl_fun (sxd_cons V M)"
			(fun-by 'sxd_consAt (λ (p q)
				(el p (el-or
					(leaf (el `(Lsyl ,q anl) (el-or
						(leaf (to (snd (at 4 3)) (snd 'anr)))
						(el-ex '(j2) (leaf `(sylc absurd (La1i skvMsNe) ,(tr2 (fst 'anr) (fst (at 4 3)))))))))
					(el-ex '(j1) (leaf (el `(Lsyl ,q anl) (el-or
						(leaf `(sylc absurd (La1i skvMsNe) ,(tr2 (fst (at 4 3)) (fst 'anr))))
						(el-ex '(j2) (leaf (tail-is 3 4 4 (up 4)))))))))))))
		(theorem F pub ac_funFrom ((M class)) #"yl_fun M -> yl_fun (sxd_from1 M)"
			(fun-by 'sxd_from1At (λ (p q) (uses '(j1) p (uses '(j2) `(Lsyl ,q anl) (tail-is 3 4 4 (up 4)))))))
))
