(define-library (model yair bottom example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair bottom machine) F) model/yair/bottom/machine:)
		(prefix (only (logic seq ops) F) logic/seq/ops:)
		(prefix (only (logic word power-law) F) logic/word/power-law:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/example"))
		(import-unit F model/yair/bottom/machine:F)
		(import-unit F logic/seq/ops:F)
		(import-unit F logic/word/power-law:F)

		# A context is G /\ P1 /\ ... /\ Pd; `(at d i)` proves Pi in it, `(up k)` drops the last k
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define (note p body) (list 'Lmpd p (list 'exp body)))
		# Eliminations prove X -> G -> Q, so that no context has X, whose bound names are then in use. The last
		# step is `leaf`, which adds a hypothesis P to G, as `el-and` does with A; `el` is for a proof of X in G
		(theorem F xAnd ((A B G Q wff) (h #"B -> G /\ A -> Q")) #"A /\ B -> G -> Q"
			'(exp @ sylc h (Lsyl anr anl) (iand anr (Lsyl anl anl))))
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-and k) (list 'xAnd k))
		(define (el-note p k) (list 'Lcom12 (list 'Lmpd p (list 'exp (list 'Lcom12 k)))))
		(define (el-or . ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		(define (uses names p body) (el p (el-ex names (leaf body))))
		(define (split p l r) (list 'Lmpd p (list 'eord (list 'exp l) (list 'exp r))))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body)
			(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (tr2 a b) (list 'sylc 'Teqtr3 a b))
		(define (cong2 a b) (list 'sylc 'xPairEq a b))
		(define (cong1 a) (list 'Lsyl 'xEq2 a))
		(define (to a b) (list 'mEqTrd a (list 'opsSym b)))

		# Numerals
		(define (nat n)
			(if (= n 0) 'pZeroNat (list (if (= (modulo n 2) 0) 'gd0 'gd1) (nat (quotient n 2)))))
		(define (suc n)
			(let ((h (quotient n 2)))
				(cond
					((= n 0) '(Teqcom Tb10))
					((= (modulo n 2) 0) (list 'Tsucb0 (nat h)))
					(else (list 'Teqtr (list 'Tsucb1 (nat h)) (list 'Tb0eq (suc h)))))))
		(define (add a b)
			(lets ((x (quotient a 2)) (y (quotient b 2)) (nx (nat x)) (ny (nat y)) (i (modulo a 2)) (j (modulo b 2)))
				(cond
					((= a 0) (list 'Tadd01 (nat b)))
					((= b 0) (list 'Tadd0 (nat a)))
					((= (+ i j) 0) (list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (add x y))))
					((= i 0) (list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (add x y))))
					((= j 0) (list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (add x y))))
					(else
						(list 'Teqtr (list 'Taddb11 nx ny)
							(list 'Tb0eq (list 'Teqtr (list 'Tsuceq (add x y)) (suc (+ x y)))))))))
		(define (lt a b)
			(let ((d (- (- b a) 1)))
				(list 'gLt (nat d) (list 'Teqtr (list 'Taddeq1 (suc a)) (add (+ a 1) d)))))
		(theorem F xLtNe ((A B class) (n #"pNat A") (l #"paLT A B")) #"~ A = B"
			'(mt (mpbird ordLtCongR (La1i l)) (ordIrrefl n)))
		(define (ne a b)
			(if (< a b) (list 'xLtNe (nat a) (lt a b)) (list 'mt 'Teqcom (list 'xLtNe (nat b) (lt b a)))))

		# Pairs
		(def F xSet ((A class) (dummy a set)) wff #"E. a a = A")
		(theorem F pub xSetS ((a set)) #"xSet a"
			'(!! put x (a1d (bi2i mSetEq)) (! mEqId (cv a))))
		(theorem F xSetN ((A class) (h #"pNat A")) #"xSet A"
			'(ax_mp h (!! eximi a anr)))
		(theorem F xElem2 ((a b c set)) #"a =s b -> (c es. a <-> c es. b)"
			'(ibid ax_9 (Lsyl ax_9 eqcom)))
		(theorem F xClel ((a b set) (C class)) #"a =s b -> (a ec. C <-> b ec. C)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F xSingleAt ((a x set) (bound y set)) #"upair a a x <-> A. y (y es. x <-> y = a)"
			'(aleqi @ bieq2 @ bitr oridm (bicom mSetEq)))
		(theorem F xDoubleAt ((a b x set) (bound y set)) #"upair a b x <-> A. y (y es. x <-> (y = a \/ y = b))"
			'(aleqi @ bieq2 @ oreqi (bicom mSetEq) (bicom mSetEq)))
		(theorem F xMemC ((bound y set) (A B class) (s set))
			#"s ec. pr A B <-> A. y (y es. s <-> y = A) \/ A. y (y es. s <-> (y = A \/ y = B))"
			'(!! mBeta aux1 @ oreqd (!! aleqd y @ bieq1d xElem2) (!! aleqd y @ bieq1d xElem2)))
		(theorem F xMem ((a b x set)) #"x ec. pr a b <-> upair a a x \/ upair a b x"
			'(bitr xMemC @ oreqi (bicom (!! xSingleAt aux1)) (bicom xDoubleAt)))
		(theorem F xUpCong ((a b u w set)) #"u =s w -> (upair a b u <-> upair a b w)"
			'(!! aleqd z @ bieq1d xElem2))
		(theorem F xUpIs ((a b s x set)) #"upair a b s -> (x =s s <-> upair a b x)"
			'(ibid (Lcom12 @ bi2d xUpCong) (Lcom12 upUnique)))
		(theorem F xUpQ ((a b s t p set) (bound x set))
			#"upair a a s /\ upair a b t -> (upair s t p <-> A. x (x es. p <-> upair a a x \/ upair a b x))"
			'(!! aleqd x @ bieq2d @ bitrd (oreq1d (Lsyl xUpIs anl)) (oreq2d (Lsyl xUpIs anr))))
		(theorem F xOp ((a b p set)) #"zOp a b p <-> p = pr a b"
			'(bitr4
				(ibii (!! eex s @ !! eex t @ impbi xUpQ)
					(Lmpd (La1i pairExists) @ !! eximd s @ exp @ Lmpd (La1i pairExists) @ !! eximd t @ exp
						@ iand (iand anlr anr) (mpbird (Lsyl xUpQ (iand anlr anr)) anll)))
				(bitr df_cleq @ !! aleqi aux1 @ bieq mMember xMem)))
		(theorem F xPairEq ((A B C D class)) #"A = C -> B = D -> pr A B = pr C D"
			'(exp @ !! mAbsCond aux1 @ oreqd (!! aleqd y @ bieq2d @ Lsyl Teqeq2 anl)
				(!! aleqd y @ bieq2d @ oreqd (Lsyl Teqeq2 anl) (Lsyl Teqeq2 anr))))
		(theorem F xEq1 ((A B C class)) #"A = B -> pr A C = pr B C"
			'(Lcom12 xPairEq mEqId))
		(theorem F xEq2 ((A B C class)) #"B = C -> pr A B = pr A C"
			'(ax_mp mEqId xPairEq))
		(theorem F xInj ((a b c d set)) #"pr a b = pr c d -> a =s c /\ b =s d"
			'(!! opsUse p (La1i orderedPairExists) @ sylc opInject anr
				(Lsyl (bi2i xOp) @ mEqTrd (Lsyl (bi1i xOp) anr) anl)))
		(theorem F pub xSetP ((A B class) (ha #"xSet A") (hb #"xSet B")) #"xSet (pr A B)"
			'(ax_mp tru @ !! opsUse a (La1i ha) @ !! opsUse b (La1i hb) @ !! opsUse p (La1i orderedPairExists)
				@ Lsyl (!! iex p) @ mEqTrd (Lsyl (bi1i xOp) anr) @ sylc xPairEq anllr anlr))
		(theorem F pub xInjD
			((G wff) (A B C D class) (ha #"xSet A") (hb #"xSet B") (hc #"xSet C") (hd #"xSet D")
				(e #"G -> pr A B = pr C D"))
			#"G -> A = C /\ B = D"
			(wits '((a ha) (b hb) (c hc) (d hd))
				`(Lmpd
					(Lsyl xInj @ mEqTrd ,(cong2 (at 4 1) (at 4 2)) ,(to `(Lsyl e ,(up 4)) (cong2 (at 4 3) (at 4 4)))) @
					exp @ iand
					(mEqTrd (opsSym ,(at 5 1)) @ mEqTrd (Lsyl (bi2i mSetEq) anrl) ,(at 5 3))
					(mEqTrd (opsSym ,(at 5 2)) @ mEqTrd (Lsyl (bi2i mSetEq) anrr) ,(at 5 4)))))
		(theorem F xSingleC ((A class) (c s set) (bound y set)) #"A. y (y es. s <-> y = A) -> (c es. s <-> c = A)"
			'(!! get y @ bi1d @ bieqd elemEq (Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F xDoubleC ((A B class) (c s set) (bound y set))
			#"A. y (y es. s <-> (y = A \/ y = B)) -> (c es. s <-> (c = A \/ c = B))"
			'(!! get y @ bi1d @ bieqd elemEq (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (Lsyl Teqeq1 (bi2i mSetEq)))))
		# The 1st components are equal even where the 2nd are no sets
		(theorem F xFst ((A B C D class) (ha #"xSet A") (hc #"xSet C")) #"pr A B = pr C D -> A = C"
			(wits '((a ha) (c hc) (s pairExists))
				(note `(mpbid (!! aleqd y @ bieq2d @ Lsyl Teqeq2 ,(at 3 1)) (Lsyl (bi1i (!! xSingleAt y)) ,(at 3 3)))
					(note
						`(Lsyl (bi1i (!! xMemC y)) @ mpbid (Lsyl (!! eal s) ,(up 4)) @ Lsyl (bi2i (!! xMemC y)) (orld anr))
						`(mEqTrd
							(opsSym @ mpbid (Lsyl (!! xSingleC y) ,(at 5 4))
								,(split (at 5 5) `(mpbird (Lsyl (!! xSingleC y) anr) ,(at 6 2))
									`(mpbird (Lsyl (!! xDoubleC y) anr) (orld ,(at 6 2)))))
							,(at 5 2))))))
		(theorem F xTag
			((G Q wff) (A B C D X class) (ha #"xSet A") (hc #"xSet C") (ne #"~ A = C") (e #"G -> X = pr A B")
				(f #"G -> X = pr C D"))
			#"G -> Q"
			'(sylc absurd (La1i ne) (Lsyl (xFst ha hc) (sylc Teqtr3 e f))))
		(theorem F xInNe ((bound s set) (C class)) #"s ec. C -> ~ C = mz"
			'(mpi mNoBits (Lsyl con3 (Lcom12 (bi1d (!! eal s))))))
		(theorem F pub xPairNe ((A B class) (ha #"xSet A")) #"~ pr A B = mz"
			`(ax_mp tru ,(wits '((a ha) (s pairExists))
					`(Lsyl (!! xInNe s) @ Lsyl (bi2i (!! xMemC y)) @ orld @ mpbid
						(!! aleqd y @ bieq2d @ Lsyl Teqeq2 ,(at 2 1)) (Lsyl (bi1i (!! xSingleAt y)) anr)))))
		(theorem F xNone ((G A class) (Q wff)) #"G = mz /\ A e. G -> Q"
			'(!! opsUse x (Lsyl (bi1i (!! df_clel x)) anr) @ sylc absurd (La1i mNoBits)
				(mpbid (Lsyl (!! eal x) anll) anrr)))
		(theorem F xElR ((A B C class)) #"A = B -> C e. A -> C e. B"
			'(!! eximd x @ anim2d @ bi1d @ !! eal x))
		(theorem F xElL ((A B C class)) #"A = B -> A e. C -> B e. C"
			'(!! eximd x @ anim1d @ bi1d Teqeq2))
		(theorem F xEdge ((a b set) (R class)) #"iterEdge a b R <-> pr a b e. R"
			'(!! exeqi p @ aneq1i xOp))
		(theorem F pub xRelE ((bound a b set) (A B class) (P (wff a b)) (ha #"xSet A") (hb #"xSet B"))
			#"pr A B e. relationClass a b P -> E. a E. b ((a = A /\ b = B) /\ P)"
			'(!! eex x @ imp @ syl5 (bi1i relationBit) @ !! eximd a @ !! eximd b @ exp @ iand
				(xInjD xSetS xSetS ha hb (mEqTrd (opsSym (Lsyl (bi1i xOp) @ Lsyl anl anr)) anl)) anrr))
		(theorem F pub xRelI ((bound a b set) (A B class) (P (wff a b)) (ha #"xSet A") (hb #"xSet B"))
			#"E. a E. b ((a = A /\ b = B) /\ P) -> pr A B e. relationClass a b P"
			`(!! opsUse x (La1i (xSetP ha hb)) @ Lsyl (bi2i (!! df_clel x)) @ Lsyl (!! iex x) @ iand anr @ Lsyl
				(bi2i relationBit) @ Lmpd anl @ Lsyl
				(!! eximd a @ !! eximd b @ exp @ iand
					(Lsyl (bi2i xOp) ,(to 'anl (cong2 (fst (fst 'anr)) (snd (fst 'anr))))) anrr) anr))
		(theorem F xPut ((G wff) (bound x set) (A class) (P (wff x)) (ha #"xSet A") (h #"G /\ x = A -> P"))
			#"G -> E. x P"
			'(Lmpd (La1i ha) @ !! eximd x @ exp h))

		# Maps with 1 entry, at 0
		(theorem F xOneE ((A B V class) (ha #"xSet A") (hb #"xSet B")) #"pr A B e. bytes_one V -> A = mz /\ B = V"
			'(Lsyl (!! eex i @ !! eex b @ iand (mEqTrd (opsSym anll) anrl) (mEqTrd (opsSym anlr) anrr))
				(!! xRelE i b ha hb)))
		(theorem F xOneI ((A B V class) (ha #"xSet A") (hb #"xSet B")) #"A = mz /\ B = V -> pr A B e. bytes_one V"
			(wits '((i ha) (b hb))
				`(Lsyl (!! xRelI i b ha hb) ,(ex '(i b)
						`(iand (iand ,(at 2 1) ,(at 2 2)) (iand (mEqTrd ,(at 2 1) ,(fst (up 2))) (mEqTrd ,(at 2 2) ,(snd (up 2)))))))))
		(theorem F xOneSet ((V class) (hv #"xSet V")) #"xSet (bytes_one V)"
			`(ax_mp tru ,(wits '((z (xSetN pZeroNat)) (v hv) (p orderedPairExists) (q pairExists))
					`(Lsyl (!! iex q) @ !! iald y @ bitrd (La1i mMember) @ bitrd (Lsyl upAt ,(at 4 4)) @ bitrd (La1i oridm)
						@ ibid
						(exp @ Lsyl (bi2i relationBit)
							,(ex '(z v) `(iand (mpbird (Lsyl pairEqOut ,(at 5 5)) ,(at 5 3)) (iand ,(at 5 1) ,(at 5 2)))))
						(exp ,(uses '(a b) '(Lsyl (bi1i relationBit) anr)
								`(Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl (bi1i xOp) anrl)
									,(to (cong2 (fst '(Lsyl anr anr)) (snd '(Lsyl anr anr)))
										`(mEqTrd (Lsyl (bi1i xOp) ,(at 6 3)) ,(cong2 (at 6 1) (at 6 2)))))))))))
		(theorem F xSetOne ((G A V W class)) #"(G = mz /\ A = mz) /\ V = W -> yb_set G A V = bytes_one W"
			'(!! mAbsCond p @ !! exeqd a @ !! exeqd v @ aneq2d @ ibid
				(eord (exp @ iand (mEqTrd anrl (Lsyl anr anll)) (mEqTrd anrr anlr))
					(exp @ Lsyl xNone @ iand (Lsyl anl anll) anrr))
				(exp @ orld @ iand (mEqTrd anrl (opsSym (Lsyl anr anll))) (mEqTrd anrr (opsSym anlr)))))

		# That the terms below are sets
		(define (pS . xs)
			(let ((r (reverse xs))) (fold (λ (t x) (list 'xSetP x t)) (car r) (cdr r))))
		(define (n n) (list 'xSetN (nat n)))
		(define V 'xSetS)
		(define Z (n 0))
		(define TS (pS Z (n 64)))
		(define FS (pS Z Z (n 64) V))
		(define JS (pS (n 4) (n 3) Z))
		(define KS (pS (n 5) Z FS JS))
		(define VS (pS TS V))
		(define GS (list 'xOneSet VS))
		(define S0 (pS Z Z KS))
		(define S1 (pS Z GS JS))
		(define ES (pS (n 60) V))
		(define (inj a b c d e) (list 'xInjD a b c d e))
		(define (clash a b e f) (list 'xTag (n a) (n b) (ne a b) e f))

		# A constant is no other op
		(define (other tag d) (leaf (clash 0 tag (fst (up d)) (fst 'anr))))
		(theorem F xNoInt ((F G V Y class) (Q wff)) #"F = pr mz Y /\ yb_int F G V -> Q"
			(let ((o (other 1 3)))
				(with-dummies (i m)
					(el 'anr
						(el-ex '(n z)
							(el-and
								(el-or (el-ex '(a b w x y) (el-and (el-or o o o o o o o))) (el-ex '(a k w x) (el-and (el-or o o o o)))
									(el-ex '(a b w x y) (el-and (el-or o o o o o o o o o))) (el-ex '(a k w x) (el-and (el-or o o))))))))))
		(theorem F xNoCptr ((P L F G V Y class) (Q wff)) #"F = pr mz Y /\ code_ptr_op P L F G V -> Q"
			(with-dummies (k) (el 'anr (el-ex '(a s w) (el-or (other 3 1) (other 3 1))))))
		(theorem F xNoMem ((F G M V M2 Y class) (Q wff)) #"F = pr mz Y /\ mem_raw_op F G M V M2 -> Q"
			(let ((o (other 2 2))) (el 'anr (el-ex '(a p k b x) (el-and (el-or o o o))))))
		(theorem F xNoSys ((F G M V M2 E Y class) (Q wff)) #"F = pr mz Y /\ linux_amd64_op F G M V M2 E -> Q"
			(el 'anr
				(el-ex '(n c r) (el-and (el-or (el-ex '(f a x p) (el-and (el-or (el-or (other 4 3) (other 4 3))
					(el-or (other 4 3) (el-ex '(k j y) (el-and (other 4 4))))))) (other 4 2))))))
		(theorem F xNoWasi ((F G M V M2 E Y class) (Q wff)) #"F = pr mz Y /\ wasip1_op F G M V M2 E -> Q"
			(let ((o (other 16 2))) (el 'anr (el-ex '(f a n x p c r) (el-and (el-or o o))))))
		(theorem F xConstV((P L F G V class) (c set)) #"F = yb_const u40 c /\ yb_core P L F G V -> V = pr (yb_bv u40) c"
			(el 'anr
				(el-or
					(el-ex '(n1 x1)
						(leaf
							(note
								(inj (n 64) V V V
									(snd
										(inj Z (pS (n 64) V) Z (pS V V)
											(snd (inj Z (pS Z (n 64) V) Z (pS Z V V) (tr2 (fst (up 1)) '(Lsyl anl anr)))))))
								`(mEqTrd ,(snd (snd (at 2 1))) ,(cong2 (cong1 `(opsSym ,(fst 'anr))) `(opsSym ,(snd 'anr)))))))
					(el-ex '(b1 s1 k1 w1)
						(leaf
							(clash 0 1 '(La1i mEqId)
								(snd (inj Z (pS Z (n 64) V) Z (pS (n 1) V) (tr2 (fst (up 1)) '(Lsyl anl anr))))))))))
		(theorem F xOpConst ((P L F G M V M2 E class) (c set))
			#"F = yb_const u40 c /\ yb_op P L F G M V M2 E -> V = pr (yb_bv u40) c /\ (M2 = M /\ E = mz)"
			(split 'anr
				(split 'anr
					`(iand
						,(split (fst 'anr)
							(split 'anr `(Lsyl xConstV (iand ,(fst (up 4)) anr)) `(Lsyl xNoInt (iand ,(fst (up 4)) anr)))
							`(Lsyl xNoCptr (iand ,(fst (up 3)) anr)))
						,(snd 'anr))
					`(Lsyl xNoMem (iand ,(fst (up 2)) ,(fst 'anr))))
				(split 'anr `(Lsyl xNoSys (iand ,(fst (up 2)) anr)) `(Lsyl xNoWasi (iand ,(fst (up 2)) anr)))))

		(def F ex_exit ((c set)) class #"bytes_one (pr mz (yb_let mz (yb_const u40 c) (linux_amd64_exit mz)))")
		(def F local xBody ((c set)) class #"yb_let mz (yb_const u40 c) (linux_amd64_exit mz)")
		(def F local xS0 ((c set)) class #"yb_state mz mz (xBody c)")
		(def F local xS1 ((c set)) class #"yb_state mz (bytes_one (pr (yb_bv u40) c)) (linux_amd64_exit mz)")

		# The steps from each state. A context has 1 s and t, 2 s and t by their parts, 3 m, 4 g and k
		(define (k-is d) (list 'opsSym (snd (at d 4))))
		(define (p-is d) (list 'mEqTrd (list 'opsSym (snd (at d 1))) (snd (at d 2))))
		(define (step-from sS gS kS tag c1 c2)
			(define (no d other) (leaf (clash tag other (k-is d) (fst 'anr))))
			(el `(!! xRelE s t ,sS hp)
				(el-ex '(s t)
					(el-and
						(el-ex '(m g k e r)
							(el-and
								(el-note (inj Z (pS gS kS) V (pS V V) (tr2 (fst (at 2 1)) (fst (at 2 2))))
									(el-note (inj gS kS V V (snd 'anr))
										(el-or c1 c2
											(el-and
												(el-or (el-ex '(c1 i j) (no 6 7))
													(el-ex '(a j)
														(el-and (el-or (el-ex '(b) (no 7 8)) (el-ex '(c1 w1) (no 7 9))))))))))))))))
		(theorem F xStep0 ((P L p class) (c set) (hp #"xSet p")) #"pr (xS0 c) p e. yb_step P L -> p = pr mz (xS1 c)"
			(step-from S0 Z KS 5
				(el-ex '(x f j v n)
					(el-and
						(el-or
							(leaf
								(note (inj (n 5) (pS Z FS JS) (n 5) (pS V V V) `(mEqTrd ,(snd (at 6 4)) ,(fst 'anr)))
									(note (inj Z (pS FS JS) V (pS V V) (snd 'anr))
										(note (inj FS JS V V (snd 'anr))
											(note `(Lsyl xOpConst (iand (opsSym ,(fst 'anr)) ,(at 9 5)))
												`(mEqTrd ,(p-is 10)
													,(cong2 (snd (snd 'anr))
														`(mEqTrd ,(snd (snd (at 10 6)))
															,(cong2 (to (fst (snd 'anr)) (fst (at 10 3)))
																(cong2
																	`(Lsyl xSetOne
																		(iand (iand (opsSym ,(fst (at 10 4))) (opsSym ,(fst (at 10 8)))) ,(fst 'anr)))
																	`(opsSym ,(snd (at 10 9)))))))))))))
							(leaf (clash 5 6 (k-is 6) (fst 'anr))))))
				(el-ex '(c1 w1) (leaf (clash 5 4 (k-is 5) (fst 'anr))))))
		(theorem F xStep1 ((P L p class) (c set) (hp #"xSet p"))
			#"pr (xS1 c) p e. yb_step P L -> p = pr (linux_amd64_exitEvent c) mz"
			(step-from S1 GS JS 4
				(el-ex '(x f j v n)
					(el-and (el-or (leaf (clash 4 5 (k-is 6) (fst 'anr))) (leaf (clash 4 6 (k-is 6) (fst 'anr))))))
				(el-ex '(c1 w1)
					(leaf
						(note
							(inj TS V TS V
								(snd `(Lsyl (xOneE xSetS ,(pS TS V)) (sylc xElR (opsSym ,(fst (at 5 4))) ,(fst (snd 'anr))))))
							`(mEqTrd ,(p-is 6)
								,(cong2 `(mEqTrd ,(fst (snd (snd (at 6 5)))) ,(cong1 (snd 'anr))) (snd (snd (snd (at 6 5)))))))))))
		(theorem F xStepEnd ((P L p class) (Q wff) (hp #"xSet p")) #"pr mz p e. yb_step P L -> Q"
			(with-dummies (x f j v n c w i a b)
				(el`(!! xRelE s t ,Z hp)
					(el-ex '(s t)
						(el-and
							(el-ex '(m g k e r)
								(leaf `(sylc absurd (La1i (xPairNe xSetS)) (opsSym ,(tr2 (fst (at 2 1)) (fst (fst (at 2 2)))))))))))))

		# And that there is one
		(theorem F xThe ((C D class)) #"C = D -> pThe C = pThe D"
			'(!! mAbsCond aux1 @ !! exeqd y @ aneq1d @ aneq2d @ !! aleqd x @ imeq2d @ bieq1d @ !! exeqd z @ aneq2d
				bCEval))
		(theorem F xPow ((N K class)) #"N = K -> pow2 N = pow2 K"
			'(Lsyl xThe @ !! mAbsCond r @ aneq2d @ !! exeqd n @ aneq1d Teqeq2))
		(theorem F xBits ((N K X Y class)) #"N = K /\ X = Y -> (yb_bits N X <-> yb_bits K Y)"
			'(aneqd (Lsyl (aneqd (aneqd bNatCong ordLtCongR) (noteqd ordLtCongR)) anl)
				(aneqd (Lsyl bNatCong anr) (bitrd (Lsyl word_ltCongL anr) (Lsyl ordLtCongR (Lsyl xPow anl))))))
		(theorem F xStep0I ((P L class) (c set)) #"yb_bits u40 c -> pr (xS0 c) (pr mz (xS1 c)) e. yb_step P L"
			(let ((h (λ (i) (at 14 i))))
				(with-dummies (c1 w1 i a b b2 s2 k2 w2) (wits
					`((s ,S0) (t ,(pS Z S1)) (m ,Z) (g ,Z) (k ,KS) (e ,Z) (r ,S1) (x ,Z) (f ,FS) (j ,JS) (v ,VS) (n ,Z)
						(n1 ,(n 64)) (x1 xSetS))
					`(Lsyl (!! xRelI s t ,S0 ,(pS Z S1))
						,(ex '(s t)
							`(iand (iand ,(h 1) ,(h 2))
								,(ex '(m g k e r)
									`(iand
										(iand ,(to (h 1) (cong2 (h 3) (cong2 (h 4) (h 5)))) ,(to (h 2) (cong2 (h 6) (h 7))))
										(orld @ orld
											,(ex '(x f j v n)
												`(iand
													(orld @ orld @ iand
														(orld @ orld @ orld
															,(ex '(n1 x1)
																`(iand ,(to (h 9) (cong1 (cong1 (cong2 (h 13) (h 14)))))
																	(iand (mpbird (Lsyl xBits (iand ,(h 13) ,(h 14))) ,(up 14))
																		,(to (h 11) (cong2 (cong1 (h 13)) (h 14)))))))
														(iand ,(to (h 12) (h 3)) ,(h 6)))
													(orld @ iand
														,(to (h 5) (cong1 (cong2 (h 8) (cong2 (h 9) (h 10)))))
														(iand (mpbird (noteqd (Lsyl Teqeq1 ,(h 11))) (La1i (xPairNe ,TS)))
															,(to (h 7)
																(cong2 (h 12)
																	(cong2 `(Lsyl xSetOne (iand (iand ,(h 4) ,(h 8)) ,(h 11))) (h 10))))))))))))))))))
		(theorem F xStep1I ((P L class) (c set))
			#"yb_bits u40 c -> pr (xS1 c) (pr (linux_amd64_exitEvent c) mz) e. yb_step P L"
			(let ((h (λ (i) (at 9 i))))
				(with-dummies (x f j v n i a b) (wits
					`((s ,S1) (t ,(pS ES Z)) (m ,Z) (g ,GS) (k ,JS) (e ,ES) (r ,Z) (c1 ,Z) (w1 xSetS))
					`(Lsyl (!! xRelI s t ,S1 ,(pS ES Z))
						,(ex '(s t)
							`(iand (iand ,(h 1) ,(h 2))
								,(ex '(m g k e r)
									`(iand
										(iand ,(to (h 1) (cong2 (h 3) (cong2 (h 4) (h 5)))) ,(to (h 2) (cong2 (h 6) (h 7))))
										(orld @ orrd
											,(ex '(c1 w1)
												`(iand ,(to (h 5) (cong1 (cong1 (h 8))))
													(iand
														(sylc xElR (opsSym ,(h 4))
															(Lsyl (xOneI xSetS ,(pS TS V)) (iand ,(h 8) ,(cong1 (h 9)))))
														(iand ,(to (h 6) (cong1 (h 9))) ,(h 7)))))))))))))))

		# Runs
		(def F local xIn ((P class) (dummy n v set)) class #"relationClass n v (v ec. P)")
		(theorem F xInAt ((P class) (n v set)) #"iterEdge n v (xIn P) <-> v ec. P"
			'(!! relationAt aux1 aux2 @ a1i xClel))
		(theorem F xReach
			((G wff) (bound v w set) (R P class) (x n y set) (step #"(G /\ v ec. P) /\ iterEdge v w R -> w ec. P"))
			#"(G /\ x ec. P) /\ foldVal x R n y -> y ec. P"
			`(Lsyl (bi1i xInAt) @ sylc foldInduction
				(iand (!! iald e @ exp @ Lsyl (bi2i xInAt) ,(snd (up 2)))
					(!! iald i @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i xInAt) @ Lsyl step @ iand
						(iand ,(fst (up 4)) (Lsyl (bi1i xInAt) ,(at 3 1))) anr)) anr))
		(theorem F xRunI ((S A B E C D class) (ha #"xSet A") (hb #"xSet B") (he #"xSet E") (hc #"xSet C") (hd #"xSet D"))
			#"pr A (pr E C) e. S /\ (E = mz /\ D = B \/ ~ E = mz /\ D = pr E B) -> pr (pr A B) (pr C D) e. run_step S"
			(let ((h (λ (i) (at 7 i))) (g (λ (i) (at 8 i))))
				(wits '((x (xSetP ha hb)) (y (xSetP hc hd)) (s ha) (i hb) (e he) (s2 hc) (j hd))
					`(Lsyl (!! xRelI x y (xSetP ha hb) (xSetP hc hd))
						,(ex '(x y)
							`(iand (iand ,(h 1) ,(h 2))
								,(ex '(s i e s2 j)
									`(iand (iand ,(to (h 1) (cong2 (h 3) (h 4))) ,(to (h 2) (cong2 (h 6) (h 7))))
										(orld @ iand
											(sylc xElL (opsSym ,(cong2 (h 3) (cong2 (h 5) (h 6)))) ,(fst (up 7)))
											,(split (snd (up 7))
												`(orld @ iand (mEqTrd ,(g 5) ,(fst 'anr)) ,(to `(mEqTrd ,(g 7) ,(snd 'anr)) (g 4)))
												`(orrd @ iand (mpbird (noteqd (Lsyl Teqeq1 ,(g 5))) ,(fst 'anr))
													,(to `(mEqTrd ,(g 7) ,(snd 'anr)) (cong2 (g 5) (g 4))))))))))))))
		# The states with their histories
		(def F local xHist ((c set) (dummy x set)) class
			#"{x | (x = pr (xS0 c) mz \/ x = pr (xS1 c) mz) \/ x = pr mz (pr (linux_amd64_exitEvent c) mz)}")
		(theorem F xHistAt ((c v set))
			#"v ec. xHist c <-> (v = pr (xS0 c) mz \/ v = pr (xS1 c) mz) \/ v = pr mz (pr (linux_amd64_exitEvent c) mz)"
			(let ((t '(Lsyl Teqeq1 (bi2i mSetEq)))) `(!! mBeta x @ oreqd (oreqd ,t ,t) ,t)))
		# In a context: 1 to d what v is, then x and y, x and y by their parts, what the parts of x are
		(define (stable-case d sS hS real ub)
			(el `(Lsyl (!! xRelE x y xSetS xSetS) (Lsyl (bi1i xEdge) ,(snd (up d))))
				(el-ex '(x y)
					(el-and
						(el-ex '(s i e s2 j)
							(el-and
								(el-note
									(inj V V sS hS (tr2 (tr2 (fst (at (+ d 2) (+ d 1))) (fst 'anr)) (at (+ d 2) d)))
									(el-or (leaf real) (leaf ub)))))))))
		(define (w-is d i) (list 'mEqTrd (list 'opsSym (snd (at d i))) (snd (at d (+ i 1)))))
		(define (stuck sS step)
			`(sylc absurd ,(snd (fst 'anr))
				(!! xPut p ,sS @ sylc xElL (opsSym ,(cong2 (fst (at 7 5)) 'anr)) (Lsyl ,step ,(fst (fst (up 7)))))))
		(theorem F xStable ((P L class) (c v w set))
			#"(yb_bits u40 c /\ v ec. xHist c) /\ iterEdge v w (run_step (yb_step P L)) -> w ec. xHist c"
			(with-dummies (q) `(Lsyl (bi2i xHistAt)
				,(split '(Lsyl (bi1i xHistAt) (Lsyl anr anl))
					(split 'anr
						(stable-case 2 S0 Z
							(note
								(inj V V Z S1
									`(Lsyl (xStep0 (xSetP xSetS xSetS)) (sylc xElL (Lsyl xEq1 ,(fst (at 6 5))) ,(fst 'anr))))
								(split (snd (at 7 6))
									`(orld @ orrd @ mEqTrd ,(w-is 8 3)
										,(cong2 (snd (at 8 7)) `(mEqTrd ,(snd 'anr) ,(snd (at 8 5)))))
									`(sylc absurd ,(fst 'anr) ,(fst (at 8 7)))))
							(stuck (pS Z S1) 'xStep0I))
						(stable-case 2 S1 Z
							(note
								(inj V V ES Z
									`(Lsyl (xStep1 (xSetP xSetS xSetS)) (sylc xElL (Lsyl xEq1 ,(fst (at 6 5))) ,(fst 'anr))))
								(split (snd (at 7 6))
									`(sylc absurd (La1i (xPairNe ,(n 60))) ,(tr2 (fst (at 8 7)) (fst 'anr)))
									`(orrd @ mEqTrd ,(w-is 8 3)
										,(cong2 (snd (at 8 7)) `(mEqTrd ,(snd 'anr) ,(cong2 (fst (at 8 7)) (snd (at 8 5))))))))
							(stuck (pS ES Z) 'xStep1I)))
					(stable-case 1 Z (pS ES Z)
						`(Lsyl (xStepEnd (xSetP xSetS xSetS)) (sylc xElL (Lsyl xEq1 ,(fst (at 5 4))) ,(fst 'anr)))
						`(sylc absurd ,(fst (fst 'anr)) ,(fst (at 5 4))))))))

		# Traces
		(theorem F xTracesAt ((I S class) (h set) (bound s t x y n set))
			#"h ec. traces I S <-> E. s E. t E. x E. y E. n ((s ec. I /\ (x = pr s mz /\ y = pr t h)) /\ foldVal x (run_step S) n y)"
			'(!! mBeta i @ !! exeqd s @ !! exeqd t @ !! exeqd x @ !! exeqd y @ !! exeqd n @ aneq1d @ aneq2d @ aneq2d @
				Lsyl Teqeq2 (Lsyl xEq2 (bi2i mSetEq))))
		(theorem F xProgramAt ((P class) (h set) (bound l set))
			#"h ec. yb_traces P <-> E. l (yb_layout P l /\ h ec. traces (yb_start P) (yb_step P l))"
			'(!! mBeta i @ !! exeqd l @ aneq2d xClel))
		(theorem F xStartAt ((c s set)) #"s ec. yb_start (ex_exit c) <-> s = xS0 c"
			`(bitr (!! mBeta x @ !! exeqd k @ aneq2d (Lsyl Teqeq1 (bi2i mSetEq))) @ ibii
				(!! eex k @ mEqTrd anr
					,(cong1 (cong1 (snd (inj Z V Z KS (snd `(Lsyl (xOneE ,Z ,(pS Z V)) anl)))))))
				(!! xPut k ,KS @ iand (Lsyl (xOneI ,Z ,(pS Z V)) (iand (La1i mEqId) ,(cong1 'anr)))
					,(to 'anl (cong1 (cong1 'anr))))))
		(theorem F xOnly ((c h set))
			#"yb_bits u40 c /\ h ec. yb_traces (ex_exit c) -> h = mz \/ h = pr (linux_amd64_exitEvent c) mz"
			(uses '(l) '(Lsyl (bi1i xProgramAt) anr)
				(uses '(s t x y n) (list 'Lsyl '(bi1i xTracesAt) (snd 'anr))
					(note
						`(Lsyl (!! xReach v w xStable) @ iand
							(iand ,(fst (up 2))
								(Lsyl (bi2i xHistAt) @ orld @ orld @ mEqTrd ,(fst (snd (fst 'anr)))
									(Lsyl xEq1 @ Lsyl (bi1i xStartAt) ,(fst (fst 'anr))))) ,(snd 'anr))
						(let ((case (λ (d hS sS) (snd (inj V V sS hS (tr2 (snd (snd (fst (at d 2)))) 'anr))))))
							(split '(Lsyl (bi1i xHistAt) anr)
								(split 'anr `(orld ,(case 5 Z S0)) `(orld ,(case 5 Z S1)))
								`(orrd ,(case 4 (pS ES Z) Z))))))))
		(theorem F xM64 () #"paLT mz word_mod64" (lt 0 (expt 2 64)))
		(theorem F xLayout ((c set) (L class)) #"L = bytes_one mz -> yb_layout (ex_exit c) L"
			(let ((in-l (λ (p) `(Lsyl (xOneE xSetS xSetS) (sylc xElR ,(up 2) ,p)))))
				`(iand
					(iand
						(!! iald b @ !! iald d @ exp @ Lmpd (La1i pZeroNat) @ !! eximd w @ exp @ iand
							(sylc xElR (opsSym ,(up 2)) @ Lsyl (xOneI xSetS xSetS) @ iand
								,(fst `(Lsyl (xOneE xSetS xSetS) ,(at 2 1))) ,(snd 'anr))
							(iand ,(fst 'anr) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) (La1i xM64))))
						(!! iald b @ !! iald c1 @ !! iald d @ exp @ exp ,(to (snd (in-l (at 2 1))) (snd (in-l 'anr)))))
					(!! iald b @ !! iald c1 @ !! iald w @ !! iald d @ !! iald e @ exp @ exp @ exp @ exp
						,(to (snd `(Lsyl (xOneE xSetS xSetS) ,(at 4 3))) (snd '(Lsyl (xOneE xSetS xSetS) anr)))))))
		(theorem F xTrace0 ((I S class) (s h set)) #"s ec. I /\ h = mz -> h ec. traces I S"
			(wits '((s1 xSetS) (t xSetS) (x (xSetP xSetS (xSetN pZeroNat))) (y xSetS) (n emptySet))
				`(Lsyl (bi2i xTracesAt)
					,(ex '(s1 t x y n)
						`(iand
							(iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 5 1))) ,(fst (up 5)))
								(iand ,(to (at 5 3) `(Lsyl xEq1 ,(at 5 1)))
									,(to `(mEqTrd ,(at 5 4) ,(at 5 3)) (cong2 (at 5 2) (snd (up 5))))))
							(mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) ,(at 5 4))) (Lsyl foldZero anr)))))))
		(theorem F xTrace2 ((I S A E class) (s h set) (ha #"xSet A") (he #"xSet E") (ne #"~ E = mz"))
			#"((s ec. I /\ h = pr E mz) /\ pr s (pr mz A) e. S) /\ pr A (pr E mz) e. S -> h ec. traces I S"
			(lets
				((h (λ (i) (at 9 i)))
					(edge (λ (a b p) `(Lsyl (bi2i xEdge) @ sylc xElL (opsSym ,(cong2 (h a) (h b))) ,p))))
				(wits
					`((s1 xSetS) (t ,Z) (x (xSetP xSetS ,Z)) (x1 (xSetP xSetS ,Z)) (x2 (xSetP ha ,Z))
						(y (xSetP ,Z (xSetP he ,Z))) (n emptySet) (n1 successorExists) (n2 successorExists))
					`(Lsyl (bi2i xTracesAt)
						,(ex '(s1 t x y n2)
							`(iand
								(iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(h 1))) ,(fst (fst (fst (up 9)))))
									(iand ,(to (h 3) `(Lsyl xEq1 ,(h 1)))
										,(to (h 6) (cong2 (h 2) (snd (fst (fst (up 9))))))))
								(Lmpd
									,(edge 5 6
										`(Lsyl (xRunI ha ,Z he ,Z (xSetP he ,Z)) @ iand ,(snd (up 9))
											(orrd @ iand (La1i ne) (La1i mEqId)))) @
									sylc foldSucc
									(Lmpd
										,(edge 4 5
											`(Lsyl (xRunI xSetS ,Z ,Z ha ,Z) @ iand ,(snd (fst (up 9)))
												(orld @ iand (La1i mEqId) (La1i mEqId)))) @
										sylc foldSucc
										(mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) ,(to (h 4) (h 3)))) (Lsyl foldZero ,(h 7)))
										,(h 8)) ,(h 9))))))))
		(theorem F xAll ((c h set))
			#"yb_bits u40 c /\ (h = mz \/ h = pr (linux_amd64_exitEvent c) mz) -> h ec. yb_traces (ex_exit c)"
			(wits `((l (xOneSet ,Z)) (s ,S0))
				`(Lsyl (bi2i xProgramAt)
					,(ex '(l)
						`(iand (Lsyl xLayout ,(at 2 1))
							,(split (snd (up 2)) `(Lsyl xTrace0 (iand (Lsyl (bi2i xStartAt) ,(at 3 2)) anr))
								`(Lsyl (xTrace2 ,S1 ,ES (xPairNe ,(n 60))) @ iand
									(iand (iand (Lsyl (bi2i xStartAt) ,(at 3 2)) anr)
										(sylc xElL (opsSym (Lsyl xEq1 ,(at 3 2))) (Lsyl xStep0I ,(fst (up 3)))))
									(Lsyl xStep1I ,(fst (up 3))))))))))
		(theorem F pub ex_exitTraces ((c h set))
			#"yb_bits u40 c -> (h ec. yb_traces (ex_exit c) <-> h = mz \/ h = pr (linux_amd64_exitEvent c) mz)"
			'(ibid (exp xOnly) (exp xAll)))

		(theorem F xOneWord ((P L class) (bound b c w d e set))
			#"yb_layout P L -> pr b w e. L -> pr c w e. L -> pr b d e. P -> pr c e e. P -> d = e"
			'(Lsyl (!! eal e) @ Lsyl (!! eal d) @ Lsyl (!! eal w) @ Lsyl (!! eal c) @ Lsyl (!! eal b) anr))
		(theorem F pub yb_blockAtOne ((P L class) (s w k t j set))
			#"yb_layout P L -> yb_blockAt P L s w k -> yb_blockAt P L t w j -> s = t /\ k = j"
			`(exp @ exp
				,(uses '(b) '(Lsyl anr anl)
					(uses '(c) (snd (up 1))
						(wits `((w1 xSetS) (d ,(pS V V)) (e ,(pS V V)))
							(let
								((in-l (λ (i) `(sylc xElL ,(cong1 `(opsSym ,(at 5 3))) ,(fst (at 5 i)))))
									(in-p (λ (i eq) `(sylc xElL ,(cong1 `(opsSym ,(at 5 eq))) ,(snd (at 5 i))))))
								(inj V V V V
									`(mEqTrd (opsSym ,(at 5 4)) @ mEqTrd
										(Lmpd ,(in-p 2 5) @ Lmpd ,(in-p 1 4) @ Lmpd ,(in-l 2) @ sylc xOneWord ,(fst (fst (up 5)))
											,(in-l 1)) ,(at 5 5)))))))))

		# A power of 256 is positive
		(def F local xPos ((dummy v set)) class #"{v | finiteNat v /\ paLT mz v}")
		(theorem F xPosAt ((v set)) #"v ec. xPos <-> finiteNat v /\ paLT mz v"
			'(!! mBeta x @ aneqd bFin (Lsyl ordLtCongR (bi2i mSetEq))))
		(theorem F xPos8 () #"paLT mz word_mod8" (lt 0 256))
		(theorem F xPosMul ((B class) (v w set) (hn #"pNat B") (hp #"paLT mz B"))
			#"v ec. xPos /\ w = pMul v B -> w ec. xPos"
			`(Lsyl (bi2i xPosAt) @ iand
				(bytes_catFin (sylc pMulNat (Lsyl indNatCv ,(fst '(Lsyl (bi1i xPosAt) anl))) (La1i hn)) (opsSym anr))
				(mpbird (Lsyl ordLtCongR anr) @ !! opsUse d ,(snd '(Lsyl (bi1i xPosAt) anl)) @ !! opsUse f (La1i hp) @
					word_ltI
					(sylc pAddNat (Lsyl indNatCv ,(fst 'anr)) (sylc pMulNat (Lsyl indNatCv ,(fst (at 2 1))) (La1i hn))) @
					mEqTrd
					(opsSym
						(Daddass (La1i (ax_mp pZeroNat pSuccNat)) (Lsyl indNatCv ,(fst 'anr))
							(sylc pMulNat (Lsyl indNatCv ,(fst (at 2 1))) (La1i hn)))) @ mEqTrd
					(Lsyl Taddeq1 @ mEqTrd ,(snd 'anr) (opsSym (Dmul11 (La1i hn)))) @ mEqTrd
					(opsSym (Daddmul (La1i (ax_mp pZeroNat pSuccNat)) (Lsyl indNatCv ,(fst (at 2 1))) (La1i hn)))
					(Lsyl Tmuleq1 ,(snd (at 2 1))))))
		(theorem F xPosPow ((i k set)) #"word_power word_mod8 i k -> paLT mz k"
			`(!! eex u @ Lsyl ,(snd '(bi1i xPosAt)) @ Lsyl
				(!! xReach v w (Lsyl (xPosMul word_mod8Nat xPos8) @ iand (Lsyl anr anl) (Lsyl (bi1i word_scaleEdge) anr))) @
				iand
				(iand (La1i tru)
					(Lsyl (bi2i xPosAt) @ iand (bytes_catFin (La1i (ax_mp pZeroNat pSuccNat)) (opsSym anl))
						(mpbird (Lsyl ordLtCongR anl) (La1i (ax_mp pZeroNat ordLtSuccSelf))))) anr))

		# There is exactly 1 octet at each place of a number
		(theorem F xCarry
			((G H wff) (M Q R B C class) (nm #"G -> pNat M") (nq #"G -> pNat Q") (nb #"G -> pNat B")
				(nc #"G -> pNat C") (lt #"G -> paLT Q R") (bm #"G -> paLT B M")
				(e #"G -> pAdd (pMul Q M) B = pAdd (pMul R M) C"))
			#"G -> H"
			'(!! opsUse d lt @ word_noUp (anwl nb)
				(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc)) (anwl bm) @ opsSym
				@ Lmpd
				(mEqTrd (anwl e) @ mEqTrd (Lsyl Taddeq1 @ Lsyl Tmuleq1 @ opsSym anrr) @ mEqTrd
					(Lsyl Taddeq1 @ Daddmul (Lsyl pSuccNat @ anwl nq) (Lsyl indNatCv anrl) (anwl nm)) @
					mEqTrd (Lsyl Taddeq1 @ Lsyl Taddeq1 @ DmulS1 (anwl nq) (anwl nm)) @ mEqTrd
					(Daddass (sylc pAddNat (sylc pMulNat (anwl nq) (anwl nm)) (anwl nm))
						(sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc))
					(Daddass (sylc pMulNat (anwl nq) (anwl nm)) (anwl nm)
						(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc)))) @ Lmpd
				(sylc pMulNat (anwl nq) (anwl nm)) @ sylc word_cancel (anwl nb)
				(sylc pAddNat (anwl nm)
					(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc)))))
		(theorem F xQuo ((x k q p set))
			#"(finiteNat k /\ (finiteNat q /\ finiteNat p)) /\ (word_div x k q /\ word_div x k p) -> q =s p"
			(let ((nat-of (λ (p) (list 'Lsyl 'indNatCv p))))
				(uses '(r) (fst 'anr)
					(uses '(s) (snd (snd (up 1)))
						(let
							((nk (nat-of (fst (fst (up 2))))) (nq (nat-of (fst (snd (fst (up 2)))))) (np (nat-of (snd (snd (fst (up 2))))))
								(nr (nat-of (fst (fst (at 2 1))))) (ns (nat-of (fst (fst 'anr))))
								(lr (snd (fst (at 2 1)))) (ls (snd (fst 'anr)))
								(e `(mEqTrd ,(snd (at 2 1)) (opsSym ,(snd 'anr)))))
							`(Lsyl (bi1i mSetEq) @ Lmpd (sylc word_compare ,nq ,np) @ eord
								(exp @ Lmpd (bytes_leCases (anwl ,np) anr) @ eord (exp @ opsSym anr)
									(exp @ xCarry (anwll ,nk) (anwll ,np) (anwll ,ns) (anwll ,nr) anr (anwll ,ls) (opsSym @ anwll ,e)))
								(exp @ xCarry (anwl ,nk) (anwl ,nq) (anwl ,nr) (anwl ,ns) anr (anwl ,lr) (anwl ,e))))))))
		(theorem F xDivK ((X K M Q class)) #"K = M -> (word_div X K Q <-> word_div X M Q)"
			'(!! exeqd r @ aneqd (aneq2d ordLtCongR) (Teqeq1d (Lsyl Taddeq1 Tmuleq2))))
		(theorem F xOctet ((x set) (bound i b set)) #"finiteNat x /\ finiteNat i -> E. b word_octet x i b"
			(with-dummies (l p) `(casesd
				(exp @ Lmpd (Lmpd (Lsyl indNatCv ,(fst 'anl)) (La1i (ax_mp xPos8 (ax_mp word_mod8Nat word_remTotal)))) @
					!! eximd b @ exp @ iand (iand ,(up 2) ,(fst 'anr)) (orld (iand ,(at 2 1) ,(snd 'anr))))
				(exp
					,(uses '(k) `(Lsyl (ax_mp word_mod8Nat word_powerFiniteTotal) ,(snd 'anl))
						(uses '(r)
							`(Lmpd (Lsyl indNatCv ,(fst (up 2))) @ sylc word_remTotal (Lsyl indNatCv ,(fst 'anr))
								(Lsyl xPosPow ,(snd 'anr)))
							(uses '(q) (snd (snd 'anr))
								`(Lmpd (Lmpd (Lsyl indNatCv ,(fst 'anr)) (La1i (ax_mp xPos8 (ax_mp word_mod8Nat word_remTotal)))) @
									!! eximd b @ exp @ iand (iand ,(up 5) ,(fst 'anr)) @ orrd @ iand ,(at 5 1)
									,(ex '(k q)
										`(iand
											(iand
												(iand (iand ,(fst (at 5 2)) ,(fst (at 5 4))) ,(snd (at 5 2)))
												(Lsyl (!! iex r) (iand (iand ,(fst (at 5 3)) ,(fst (snd (at 5 3)))) ,(snd (at 5 4)))))
											,(snd 'anr)))))))))))
		(theorem F xOctetBelow ((x b set) (bound i set)) #"word_octet x i b -> word_below word_mod8 b"
			(with-dummies (l p) `(iand ,(snd 'anl)
				,(el 'anr
					(el-or (leaf (fst (snd 'anr))) (el-and (el-ex '(k q) (leaf (fst (snd 'anr))))))))))
		(theorem F xOctetOne ((x b c set) (bound i set)) #"word_octet x i b /\ word_octet x i c -> b =s c"
			(lets
				((nb (λ (d) `(Lsyl indNatCv ,(snd (fst (fst (up d)))))))
					(nc (λ (d) `(Lsyl indNatCv ,(snd (fst (snd (up d))))))))
				(with-dummies (k1 q1 k2 q2 k3 q3 k4 q4 k5 q5) (el '(Lsyl anr anl)
					(el-or
						(leaf
							(el (snd (snd (up 1)))
								(el-or
									(leaf `(Lsyl (bi1i mSetEq) @ word_uniqueD (La1i word_mod8Nat) ,(nb 2) ,(nc 2) ,(snd (at 2 1)) ,(snd 'anr)))
									(el-and (el-ex '(k q) (leaf `(sylc absurd ,(at 3 2) ,(fst (at 3 1)))))))))
						(el-and
							(el-ex '(k q)
								(leaf
									(el (snd (snd (up 2)))
										(el-or (leaf `(sylc absurd ,(at 3 1) ,(fst 'anr)))
											(el-and
												(el-ex '(l p)
													(leaf
														(lets
															((h (λ (d i . path) (fold (λ (p s) (list 'Lsyl s p)) (at d i) path)))
																(fin (λ (p) (list 'Lsyl 'indNatCv p))))
															(note
																`(Lmpd ,(h 4 4 'anl 'anl 'anr) @ Lmpd ,(h 4 2 'anl 'anl 'anr) @ Lsyl word_powerUnique
																	,(snd (fst (fst (fst (up 4))))))
																(note
																	`(Lsyl xQuo @ iand
																		(iand ,(h 5 2 'anl 'anl 'anl 'anl) (iand ,(h 5 2 'anl 'anl 'anl 'anr) ,(h 5 4 'anl 'anl 'anl 'anr)))
																		(iand ,(h 5 2 'anl 'anr)
																			(mpbird (Lsyl xDivK (Lsyl (bi2i mSetEq) anr)) ,(h 5 4 'anl 'anr))))
																	`(Lsyl (bi1i mSetEq) @ word_uniqueD (La1i word_mod8Nat) ,(nb 6) ,(nc 6) ,(h 6 2 'anr)
																		(mpbird (Lsyl word_remCongT (Lsyl (bi2i mSetEq) anr)) ,(h 6 4 'anr)))))))))))))))))))
		(theorem F xLeRaw ((K X class) (i b set) (bound x set))
			#"iterEdge i b (mem_raw_le K X) <-> word_below K i /\ E. x (x = X /\ word_octet x i b)"
			'(!! relationAt aux1 aux2 @ exp @ aneqd (Lsyl seq_belowCong anl)
				(!! exeqd x @ aneq2d (word_octetCong (La1i eqid) anl anr))))
		(theorem F xLeAt ((K X class) (y i b set))
			#"y = X -> (iterEdge i b (mem_raw_le K X) <-> word_below K i /\ word_octet y i b)"
			'(bitrd (La1i (!! xLeRaw x)) @ aneq2d @ ibid
				(Lcom12 @ !! eex x @ Lcom12 @ exp @ mpbid
					(word_octetCong (Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anl anr) (opsSym anl)) (La1i eqid) (La1i eqid)) anrr)
				(exp @ !! xPut x xSetS @ iand (mEqTrd anr anll)
					(mpbird (word_octetCong (Lsyl (bi1i mSetEq) anr) (La1i eqid) (La1i eqid)) anlr))))
		(theorem F xLeSeq ((K X class) (y set)) #"(pNat K /\ finiteNat y) /\ y = X -> bytes_seq (mem_raw_le K X) K"
			(lets
				((le (λ (d p) `(mpbid (Lsyl xLeAt ,(snd (up d))) ,p))))
				(with-dummies (x)
					`(iand
						(iand
							(iand
								(iand ,(fst 'anl)
									(!! iald t @ exp @ Lsyl (!! eximi i @ !! eximi b anl) (Lsyl (bi1i relationBit) anr)))
								(!! iald i @ exp @ Lmpd (Lsyl (!! xOctet i b) (iand ,(snd (fst (up 1))) ,(fst 'anr))) @ !! eximd b @
									exp @ mpbird (Lsyl xLeAt ,(snd (up 2))) (iand ,(at 2 1) anr)))
							(!! iald i @ !! iald b @ exp @ iand ,(fst (le 1 'anr)) (Lsyl xOctetBelow ,(snd (le 1 'anr)))))
						(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ Lsyl xOctetOne
							(iand ,(snd (le 2 (at 2 1))) ,(snd (le 2 'anr))))))))

		(theorem F xEdgeC ((A B class) (i b set)) #"A = B -> (iterEdge i b A <-> iterEdge i b B)"
			'(!! exeqd p @ aneq2d @ !! eal p))
		(theorem F xSliceC ((M N A K class)) #"M = N -> bytes_slice M A K = bytes_slice N A K"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d @ !! exeqd j @ aneq2d xEdgeC))
		(theorem F xSeqC ((B C N class)) #"B = C -> (bytes_seq B N <-> bytes_seq C N)"
			'(syl5bb seq_bytes (syl6bbr seq_bytes seq_ofCong)))
		(theorem F xSliceWrite ((M A K X class))
			#"pNat A /\ bytes_seq (mem_raw_le K X) K -> bytes_slice (seq_write M A (mem_raw_le K X) K) A K = mem_raw_le K X"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(seq_writeSliceAt (Lsyl (bi1i seq_bytes) anr) anl) (La1i (!! xLeRaw x))))
		(theorem F pub mem_raw_storeLoad ((M A K X M2 class))
			#"pNat A -> mem_raw_storeRel M A K X M2 -> mem_raw_loadRel M2 A K X"
			`(exp @ !! opsUseNat y ,(fst (snd (fst (snd 'anr))))
				,(note
					`(Lsyl xLeSeq @ iand
						(iand (Lsyl (eori (mpbird bNatCong (La1i tu1)) (mpbird bNatCong (La1i tu8))) ,(fst (fst (at 2 1))))
							,(fst 'anr)) ,(snd 'anr))
					(note
						`(mEqTrd (Lsyl xSliceC ,(snd (snd (at 3 1)))) (Lsyl xSliceWrite (iand ,(up 3) anr)))
						`(iand (iand ,(fst (fst (at 4 1))) (mpbird (Lsyl xSeqC anr) ,(at 4 3)))
							(iand ,(fst (snd (at 4 1))) anr))))))))
