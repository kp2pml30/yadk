# The numeric instructions that the backend emits: each has 1 result
(define-library (backend wasm proof nums)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (model wasm wasm32 example hi_program) hi-suc hi-lt)
		(only (backend object proof tac) up at pth pS ne num named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof only) F) backend/wasm/proof/only:)
		(prefix (only (logic word arith unique) F) logic/word/arith/unique:))
	(export F evaluated compared no-trap only-zero dis-n with-names)
	(begin
		(define F (unit "backend/wasm/proof/nums"))
		(import-unit F backend/wasm/proof/only:F)
		(import-unit F logic/word/arith/unique:F)
		(define F (congr-lemmas F '((w32_evalBinary 5 #t) (w32_evalRel 5 #t) (w32_evalUnary 5 #t) (w32_intTrap 4 #t))))
		(theorem F bwd_remEq ((A B C D E G class)) #"A = B /\ (C = D /\ E = G) -> (paRem A C E <-> paRem B D G)" (proof (by congr)))
		(theorem F bwd_divEq ((A B C D E G class)) #"A = B /\ (C = D /\ E = G) -> (word_div A C E <-> word_div B D G)" (proof (by congr)))

		(theorem F bwd_putD ((G wff) (bound x set) (A class) (P (wff x)) (ha #"G -> ws_isSet A") (h #"G /\ x = A -> P")) #"G -> E. x P"
			'(Lmpd ha (!! eximd x (exp h))))
		(theorem F bwd_neBy ((A B C D class) (a #"A = C") (b #"B = D") (n #"~ C = D")) #"~ A = B"
			'(mt (mEqTrd (La1i (Teqcom a)) (mEqTrd Lid (La1i b))) n))

		# The groups of the numeric family
		(define g-const 'mz) (define g-un 'u1) (define g-bin 'u2) (define g-rel '(ms u2)) (define g-wrap 'u4) (define g-ext '(ms u4))
		(define g-low '(Tb0 (ms u2)))
		(define (clash fact s x p t y) (tag-clash 'mz fact s x p t y))
		(define (payload fact s x p y) (tag-payload 'mz fact s x p y))

		# `w32_numAt`
		(theorem F bwd_valInj ((N X K Y class)) #"((pNat N /\ pNat X) /\ (pNat K /\ pNat Y)) /\ pr N X = pr K Y -> N = K /\ X = Y"
			`(!! opsUse n (Lsyl ws_natSet ,(pth 'anl 'anl 'anl)) (!! opsUse x (Lsyl ws_natSet ,(pth (up 1) 'anl 'anl 'anr))
				(!! opsUse k (Lsyl ws_natSet ,(pth (up 2) 'anl 'anr 'anl)) (!! opsUse y (Lsyl ws_natSet ,(pth (up 3) 'anl 'anr 'anr))
					,(lets ((inj `(xInjD ,V ,V ,V ,V (mEqTrd (sylc xPairEq ,(at 4 1) ,(at 4 2)) (mEqTrd ,(pth (up 4) 'anr) (opsSym (sylc xPairEq ,(at 4 3) ,(at 4 4))))))))
						`(iand (mEqTrd (opsSym ,(at 4 1)) (mEqTrd (Lsyl anl ,inj) ,(at 4 3))) (mEqTrd (opsSym ,(at 4 2)) (mEqTrd (Lsyl anr ,inj) ,(at 4 4))))))))))
		(define (nats p) `(iand ,(pth p 'anl 'anr 'anl 'anl 'anl) ,(pth p 'anl 'anr 'anr 'anl)))
		(theorem F bwd_hasOne ((V I A B class)) #"w32_vec V /\ (w32_hasAt V I A /\ w32_hasAt V I B) -> A = B"
			`(Lsyl ,(ex '(i b) `(mEqTrd (opsSym (Lmpd ,(item 'anr 0 3) (Lmpd ,(item 'anr 2 3) (sylc w32ex_atUnique ,(pth 'anl 'anl) ,(pth 'anl 'anr))))) ,(item 'anr 1 3)))
				(iand (iand anl ,first) ,rest)))
		(theorem F pub bwd_numAtOne ((V I N X K Y class)) #"w32_vec V /\ (w32_numAt V I N X /\ w32_numAt V I K Y) -> N = K /\ X = Y"
			`(Lsyl bwd_valInj (iand (iand ,(nats (pth 'anr 'anl)) ,(nats (pth 'anr 'anr)))
				(Lsyl bwd_hasOne (iand anl (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr 'anr)))))))

		# What `w32_numResult` says of the instruction of group S and payload X: OWN is the proof for the case of this group, in the
		# context of the instruction, the operands and the case. No other case is possible
		(define (inverted s x own)
			(lets ((is (λ (t) (equal? t s))) (case-of (λ (fact p t y) (if (is t) own (clash fact s x p t y))))
					(two (pS V V)) (f1 (pth 'anl 'anl)) (f2 (pth 'anl 'anl 'anl))
					(operands (λ (k) `(Lsyl ,k (iand (iand anl ,first) ,rest))))
					(head (λ (own? k) (if own? `(iand ,first ,k) k))))
				(named `(exp ,(into rest (alts
					(case-of 'anl first g-const two)
					(head (or (is g-un) (is g-wrap) (is g-ext)) (into rest (ex '(n1 x1) (operands (alts
						(ex '(o1) (case-of f1 first g-un two))
						(alts
							(case-of f1 first g-wrap Z)
							(operands (alts
								(case-of f2 first g-ext Z)
								(if (is g-ext) `(sylc absurd (La1i ,(ne 0 1)) ,(payload f2 s x first (set-of 'u1))) (clash f2 s x first g-ext (set-of 'u1)))))
							(into rest (ex '(m1) (clash f1 s x (item 'anr 0 3) g-low two)))))))))
					(head (or (is g-bin) (is g-rel)) (into rest (ex '(n1 x1 y1 o1) (operands (alts
						(case-of f1 first g-bin two) (case-of f1 first g-rel two))))))))))))
		(define f1 (pth 'anl 'anl))
		(define number (pth 'anl 'anr))
		(define (back lemma es p) `(mpbird (Lsyl ,lemma ,(apply eqs es)) (Lsyl ,p ,(up 1))))

		(theorem F bwd_invConst ((O N X V class) (c k z set) (n #"xSet N") (x #"xSet X")) #"O = w32_const N X -> w32_numResult O V c k z -> (c = mz /\ k = N) /\ z = X"
			(let ((pay `(xInjD n x ,V ,V ,(payload 'anl g-const '(xSetP n x) first (pS V V)))))
				(inverted g-const '(xSetP n x) `(iand (iand ,rest (opsSym (Lsyl anl ,pay))) (opsSym (Lsyl anr ,pay))))))
		# the tag and the width of an instruction with both
		(define (tagged s) `(xInjD t n ,V ,V ,(payload f1 s '(xSetP t n) first (pS V V))))
		(define (tag-eq s) `(Lsyl anl (Lsyl ,(tagged s) anl)))
		(define (width-eq s) `(Lsyl anr (Lsyl ,(tagged s) anl)))
		(theorem F bwd_invUn ((O T N V class) (c k z set) (bound x set) (t #"xSet T") (n #"xSet N"))
			#"O = w32_unop T N -> w32_numResult O V c k z -> c = u1 /\ E. x (w32_numAt V mz N x /\ w32_evalUnary T N x k z)"
			(inverted g-un '(xSetP t n) `(!! xPut x ,V (iand
				,(back 'congr_w32_numAt (list same same (width-eq g-un) 'anr) number)
				,(back 'congr_w32_evalUnary (list (tag-eq g-un) (width-eq g-un) 'anr same same) rest)))))
		(theorem F bwd_invWrap ((O V class) (c k z set) (bound x set))
			#"O = w32_wrap -> w32_numResult O V c k z -> c = u1 /\ E. x (w32_numAt V mz u40 x /\ (k = u20 /\ paRem x (pow2 u20) z))"
			(inverted g-wrap Z `(!! xPut x ,V (iand
				,(back 'congr_w32_numAt (list same same `(opsSym (Lsyl ,(pth 'anr 'anr 'anl 'anl) anl)) 'anr) number)
				(iand (Lsyl ,(pth 'anr 'anr 'anl 'anr) anl) ,(back 'bwd_remEq (list 'anr same same) (pth 'anr 'anr 'anr)))))))
		(theorem F bwd_invExtend ((O V class) (c k z set) (bound x set))
			#"O = w32_extendI32 mz -> w32_numResult O V c k z -> c = u1 /\ E. x (w32_numAt V mz u20 x /\ (k = u40 /\ z = x))"
			(inverted g-ext Z `(!! xPut x ,V (iand
				,(back 'congr_w32_numAt (list same same `(opsSym (Lsyl ,(pth 'anl 'anr 'anl) anl)) 'anr) (pth 'anl 'anl 'anr))
				(iand (Lsyl ,(pth 'anl 'anr 'anr) anl) (mEqTrd (Lsyl ,rest anl) (opsSym anr)))))))
		(define (two-of s eval k-eq)
			(lets ((over (λ (p) `(Lsyl ,p ,(up 2)))) (w (over `(Lsyl anr ,(tagged s)))) (t (over `(Lsyl anl ,(tagged s)))))
				(inverted s '(xSetP t n) `(!! xPut x ,V (!! xPut y ,V (iand
					(iand (mpbird (Lsyl congr_w32_numAt ,(eqs same same w 'anr)) ,(over (pth 'anl 'anr 'anl)))
						(mpbird (Lsyl congr_w32_numAt ,(eqs same same w 'anlr)) ,(over (pth 'anl 'anr 'anr))))
					(iand ,(k-eq w (over (pth 'anr 'anr 'anl)))
						(mpbird (Lsyl ,eval ,(eqs t w 'anlr 'anr same)) ,(over (pth 'anr 'anr 'anr))))))))))
		(theorem F bwd_invBin ((O T N V class) (c k z set) (bound x y set) (t #"xSet T") (n #"xSet N"))
			#"O = w32_binop T N -> w32_numResult O V c k z -> c = u2 /\ E. x E. y ((w32_numAt V mz N y /\ w32_numAt V u1 N x) /\ (k = N /\ w32_evalBinary T N x y z))"
			(two-of g-bin 'congr_w32_evalBinary (λ (w p) `(mEqTrd ,p (opsSym ,w)))))
		(theorem F bwd_invRel ((O T N V class) (c k z set) (bound x y set) (t #"xSet T") (n #"xSet N"))
			#"O = w32_relop T N -> w32_numResult O V c k z -> c = u2 /\ E. x E. y ((w32_numAt V mz N y /\ w32_numAt V u1 N x) /\ (k = u20 /\ w32_evalRel T N x y z))"
			(two-of g-rel 'congr_w32_evalRel (λ (w p) p)))

		# What the evaluation says for the op tag T: OWN is the proof for its case. The case of a shift keeps the facts of the count, and
		# for a division with signs or an op of bits OWN gets all that is said of these, at 'anr
		(define (own-case t own) (λ (p s) (if (equal? s t) own `(sylc absurd (La1i ,(tag-ne t s)) ,p))))
		(define t-add 'mz) (define t-sub 'u1) (define t-shl '(Tb0 (ms u4))) (define t-shr '(Tb0 (Tb0 (ms u2))))
		(define t-eq 'mz) (define t-ltu '(ms u2))
		(define divisions '((ms u2) u4 (ms u4) (Tb0 (ms u2))))
		(define (evaluated t own)
			(let ((is (own-case t own)))
				(named (alone (into 'anr `(Lsyl ,(alts (is first t-add) (is first t-sub) (is first 'u2) (is first 'u4) (is first '(Tb0 (ms u2)))
					(if (member t '((ms u2) (ms u4))) own
						(ex '(a1 b1 v1) (into rest (alts (is (item 'anr 0 3) '(ms u2)) (is (item 'anr 0 3) '(ms u4))))))
					(if (member t '((Tb1 (ms u2)) u8 (ms u8))) own
						(into first (alts (is 'anr '(Tb1 (ms u2))) (is 'anr 'u8) (is 'anr '(ms u8)))))
					(ex '(k1 h1) `(Lsyl ,(alts (is first t-shl) (is first t-shr) (is first '(Tb1 (ms u4))) (is first '(Tb1 (Tb0 (ms u2)))) (is first '(Tb0 (Tb1 (ms u2)))))
						(iand (iand anl ,first) ,rest)))) (iand anl ,rest)))))))
		(define (compared t own)
			(let ((is (own-case t own)))
				(alone (apply alts (map (λ (s) (is first s)) (list t-eq 'u1 t-ltu 'u2 '(ms u4) 'u4 '(Tb1 (ms u2)) '(Tb0 (ms u2)) '(ms u8) 'u8))))))
		(define (no-trap t)
			(let ((bad (map (λ (s) `(sylc absurd (La1i ,(tag-ne t s)) anr)) divisions)))
				`(ax_mp tru (inotda ,(alts (into first (apply alts bad)) (into (item 'anr 0 3) (car bad)))))))
		(define (counted by) `(!! xPut k ,V (iand
			(iand (mpbird (Lsyl bNatCong anr) (Lsyl ,(pth 'anl 'anr 'anl 'anl 'anl) anl)) (mpbird (Lsyl bwd_remEq ,(eqs same same 'anr)) (Lsyl ,(pth 'anl 'anr 'anl 'anl 'anr) anl)))
			(mpbird ,by (Lsyl ,rest anl)))))
		(define by-shl `(Lsyl bwd_remEq ,(eqs '(Lsyl bwd_mulTo (Lsyl xPow anr)) same same)))
		(define by-shr `(Lsyl bwd_divEq ,(eqs same '(Lsyl xPow anr) same)))
		(theorem F bwd_divOne ((A K Q R class) (bound r s set)) #"pNat K -> pNat Q -> pNat R -> word_div A K Q -> word_div A K R -> Q = R"
			`(exp (exp (exp (exp (!! word_quoUniqueD r s ,(up 4) ,(at 4 1) ,(at 4 2) ,(at 4 3) ,(at 4 4)))))))
		(theorem F bwd_mulTo((A B C class)) #"A = B -> pMul C A = pMul C B" (proof (by congr)))
		(theorem F bwd_evalAdd ((N X Y W class)) #"w32_evalBinary w32_op_add N X Y W -> paRem (pAdd X Y) (pow2 N) W" (evaluated t-add rest))
		(theorem F bwd_evalSub ((N X Y W class)) #"w32_evalBinary w32_op_sub N X Y W -> paRem (pAdd W Y) (pow2 N) X" (evaluated t-sub rest))
		(define t-remu '(Tb0 (ms u2)))
		(theorem F bwd_evalMul ((N X Y W class)) #"w32_evalBinary w32_op_mul N X Y W -> paRem (pMul X Y) (pow2 N) W" (evaluated 'u2 rest))
		(theorem F bwd_evalDivu ((N X Y W class)) #"w32_evalBinary w32_op_div_u N X Y W -> word_div X Y W" (evaluated 'u4 rest))
		(theorem F bwd_evalRemu ((N X Y W class)) #"w32_evalBinary w32_op_rem_u N X Y W -> paRem X Y W" (evaluated t-remu rest))
		(define (only-zero t) `(inotda ,(alts `(sylc absurd ,(pth 'anl) ,rest) (into (item 'anr 0 3) `(sylc absurd (La1i ,(tag-ne t '(ms u2))) anr)))))
		(theorem F bwd_divuFree ((N X Y class)) #"~ Y = mz -> ~ w32_intTrap w32_op_div_u N X Y" (only-zero 'u4))
		(theorem F bwd_remuFree ((N X Y class)) #"~ Y = mz -> ~ w32_intTrap w32_op_rem_u N X Y" (only-zero t-remu))
		(theorem F bwd_ltNz ((A B class)) #"pNat A /\ paLT A B -> ~ B = mz" '(inotda (sylc absurd (Lsyl ordZeroLeast (Lsyl anl anl)) (mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl)))))
		(theorem F bwd_divNz ((X Y Z class) (bound r set)) #"word_div X Y Z -> ~ Y = mz"
			(named (alone (ex '(r) `(Lsyl bwd_ltNz (iand (Lsyl indNatCv ,(item 'anr 0 3)) ,(item 'anr 1 3)))))))
		(theorem F bwd_evalShl ((N X Y W class) (bound k set))
			#"w32_evalBinary w32_op_shl N X Y W -> E. k ((pNat k /\ paRem Y N k) /\ paRem (pMul X (pow2 k)) (pow2 N) W)" (evaluated t-shl (counted by-shl)))
		(theorem F bwd_evalShr ((N X Y W class) (bound k set))
			#"w32_evalBinary w32_op_shr_u N X Y W -> E. k ((pNat k /\ paRem Y N k) /\ word_div X (pow2 k) W)" (evaluated t-shr (counted by-shr)))
		(theorem F bwd_evalEq ((N X Y W class)) #"w32_evalRel w32_op_eq N X Y W -> w32_numBool (X = Y) W" (compared t-eq rest))
		(theorem F bwd_evalLtu ((N X Y W class)) #"w32_evalRel w32_op_lt_u N X Y W -> w32_numBool (paLT X Y) W" (compared t-ltu rest))
		(theorem F bwd_evalEqz ((N X R W class)) #"w32_evalUnary w32_op_eqz N X R W -> R = u20 /\ w32_numBool (X = mz) W"
			(let ((bad (λ (s) `(sylc absurd (La1i ,(tag-ne 'mz s)) ,first))))
				(alone (alts rest (into rest (alts (bad 'u1) (bad 'u2) (bad '(ms u2))))))))
		(theorem F bwd_boolOne ((P wff) (W K class)) #"w32_numBool P W /\ w32_numBool P K -> W = K"
			(let ((other (λ (p q) `(sylc absurd ,p ,q))) (l (pth 'anl 'anr 'anl)) (r (pth 'anr 'anl)) (same-value `(mEqTrd ,(pth 'anl 'anr 'anr) (opsSym ,rest))))
				`(Lsyl ,(alts
					`(Lsyl ,(alts same-value (other r l)) (iand (iand (La1i tru) anr) ,(pth 'anl 'anr)))
					`(Lsyl ,(alts (other l r) same-value) (iand (iand (La1i tru) anr) ,(pth 'anl 'anr))))
					(iand (iand (La1i tru) anr) anl))))
		(theorem F bwd_boolBits ((P wff) (W class)) #"w32_numBool P W -> yb_bits u20 W"
			(let ((is (λ (p) `(mpbird (Lsyl xBits (iand ,same ,rest)) (La1i ,p)))))
				(alone (alts (is 'w32ex_bitsOne) (is 'w32ex_bitsZero)))))

		# A numeric instruction from what its evaluation gives
		(define N40 '(xSetN bwd_nat40))
		(define N20 '(xSetN bwd_nat20))
		(theorem F bwd_nat40 () #"pNat u40" (cadr (num 64)))
		(theorem F bwd_nat20 () #"pNat u20" (cadr (num 32)))
		(define (nat-at p) `(Lsyl ws_natSet ,(pth p 'anl 'anr 'anr 'anl)))
		(define (fam s x) `(La1i (ax_mp (iani mEqId mEqId) (bwd_famI (xSetP ,(set-of s) ,x)))))
		(define (is-ins . es) `(sylc xPairEq ,same (sylc xPairEq ,same ,(let ((r (reverse es))) (fold (λ (t e) `(sylc xPairEq ,e ,t)) (car r) (cdr r))))))
		(define (num-of family count result unique no-trap)
			`(iand (iand ,family (iand (La1i ,count) ,result))
				(iand (!! iald c (!! iald n (!! iald z (exp ,unique)))) (!! iald o (!! iald n (!! iald x (!! iald y (exp ,no-trap))))))))
		(def F bwd_num ((O V C N Z class) (dummy c n z o x y set)) wff
			(string-append #"(bwd_fam mz O /\ (ws_isSet C /\ w32_numResult O V C N Z)) /\ (A. c A. n A. z (w32_numResult O V c n z -> (c = C /\ n = N) /\ z = Z) /\ "
				#"A. o A. n A. x A. y (O = w32_binop o n /\ (w32_numAt V mz n y /\ w32_numAt V u1 n x) -> ~ w32_intTrap o n x y))"))
		(define F (congr-lemmas F '((bwd_num 5 #t))))
		(theorem F bwd_widthEq ((A B class)) #"A = B -> (w32_width A <-> w32_width B)" (proof (by congr)))
		# no binop, by the clash of its group with S
		(define (none s x) (clash same s x first g-bin (pS V V)))
		(theorem F bwd_numConstS ((A class) (m w set)) #"w32_width m /\ yb_bits m w -> bwd_num (w32_const m w) A mz m w"
			(let ((s (pS V V)))
				(named (num-of (fam g-const s) Z '(iand Lid (orld (orld (La1i (iani mEqId mEqId)))))
					`(sylc (bwd_invConst ,V ,V) ,same anr) (none g-const s)))))
		(theorem F pub bwd_numConst ((A N X class)) #"w32_width N /\ yb_bits N X -> bwd_num (w32_const N X) A mz N X"
			`(!! opsUse m (Lsyl ws_natSet ,(pth 'anr 'anl 'anl 'anl)) (!! opsUse w (Lsyl ws_natSet ,(pth 'anl 'anr 'anr 'anl))
				(mpbid (Lsyl congr_bwd_num ,(eqs (is-ins 'anlr 'anr) same same 'anlr 'anr))
					(Lsyl bwd_numConstS (iand (mpbird (Lsyl bwd_widthEq anlr) ,(pth 'anl 'anl 'anl)) (mpbird (Lsyl xBits (iand anlr anr)) ,(pth 'anl 'anl 'anr))))))))
		(def F bwd_two ((V X Y class)) wff #"w32_vec V /\ (w32_numAt V mz u40 Y /\ w32_numAt V u1 u40 X)")
		(def F bwd_twoAt ((M V X Y class)) wff #"w32_vec V /\ (w32_numAt V mz M Y /\ w32_numAt V u1 M X)")
		# binop and relop at the width M: WHERE the disjunct of the group is, WIDE the widths of the result
		(define (two-operands group inv eval wide where wide-is no-trap)
			(lets ((s '(xSetP t m)) (up4 (λ (p) `(Lsyl ,p ,(up 4))))
					(inv `(sylc (!! ,inv x y t m) ,same anr))
					(eq (λ (n) `(Lsyl anr (Lsyl bwd_numAtOne (iand (Lsyl ,(pth 'two 'anl) ,(pth 'anl 'anl)) (iand ,(pth 'anr 'anl n) (Lsyl ,(pth 'two 'anr n) ,(pth 'anl 'anl)))))))))
				(num-of (fam group s) (set-of 'u2)
					`(iand (iand (La1i ,wide) b) (orrd (iand ,same
						(!! xPut n m (!! bwd_putD x (Lsyl ,(nat-at (pth 'two 'anr 'anr)) ,(up 1)) (!! bwd_putD y (Lsyl ,(nat-at (pth 'two 'anr 'anl)) ,(up 2)) (!! xPut o t (iand
							(iand (mpbird (Lsyl congr_w32_numAt ,(eqs same same (at 4 1) (at 4 3))) ,(up4 (pth 'two 'anr 'anl)))
								(mpbird (Lsyl congr_w32_numAt ,(eqs same same (at 4 1) (at 4 2))) ,(up4 (pth 'two 'anr 'anr))))
							(,where (iand (opsSym ,(is-ins (at 4 4) (at 4 1))) (iand ,wide-is
								(mpbird (Lsyl ,eval ,(eqs (at 4 4) (at 4 1) (at 4 2) (at 4 3) same)) ,(up4 'ev)))))))))))))
					`(Lsyl (iand
							(iand ,first ,(into rest (ex '(x y) (pth 'anr 'anr 'anl))))
							,(into rest (ex '(x y) `(Lsyl un (iand ,(pth 'anl 'anl) (iand
								(mpbid (Lsyl xBits (iand ,(pth 'anr 'anr 'anl) ,same)) ,(pth 'anl 'anr))
								(mpbid (Lsyl ,eval ,(eqs same same (eq 'anr) (eq 'anl) same)) ,(pth 'anr 'anr 'anr))))))))
						(iand (iand anl ,(pth 'anr 'anl 'anr)) ,inv))
					(no-trap s))))
		(theorem F bwd_numBinAt ((G wff) (T M A B Y W class) (bound c z o n x y set) (t #"xSet T") (m #"xSet M") (wide #"w32_width M")
				(nt #"G /\ (w32_numAt A mz n y /\ w32_numAt A u1 n x) -> ~ w32_intTrap T n x y")
				(two #"G -> bwd_twoAt M A B Y") (b #"G -> yb_bits M W") (ev #"G -> w32_evalBinary T M B Y W")
				(un #"G /\ (yb_bits M z /\ w32_evalBinary T M B Y z) -> z = W"))
			#"G -> bwd_num (w32_binop T M) A u2 M W"
			(named (two-operands g-bin 'bwd_invBin 'congr_w32_evalBinary 'wide 'orld `(opsSym ,(at 4 1)) (λ (s)
				`(mpbird (noteqd (Lsyl congr_w32_intTrap ,(eqs `(opsSym (Lsyl anl (xInjD t m ,V ,V ,(payload same g-bin s first (pS V V))))) same same same))) (Lsyl nt (iand anl ,rest)))))))
		(theorem F bwd_numRelAt ((G wff) (T M A B Y W class) (bound c z o n x y set) (t #"xSet T") (m #"xSet M")
				(two #"G -> bwd_twoAt M A B Y") (b #"G -> yb_bits u20 W") (ev #"G -> w32_evalRel T M B Y W")
				(un #"G /\ (yb_bits u20 z /\ w32_evalRel T M B Y z) -> z = W"))
			#"G -> bwd_num (w32_relop T M) A u2 u20 W"
			(named (two-operands g-rel 'bwd_invRel 'congr_w32_evalRel '(orl mEqId) 'orrd same (λ (s) (none g-rel s)))))
		(theorem F bwd_numBin ((G wff) (T A B Y W class) (bound c z o n x y set) (t #"xSet T")
				(nt #"G /\ (w32_numAt A mz n y /\ w32_numAt A u1 n x) -> ~ w32_intTrap T n x y")
				(two #"G -> bwd_two A B Y") (b #"G -> yb_bits u40 W") (ev #"G -> w32_evalBinary T u40 B Y W")
				(un #"G /\ (yb_bits u40 z /\ w32_evalBinary T u40 B Y z) -> z = W"))
			#"G -> bwd_num (w32_binop T u40) A u2 u40 W"
			`(!! bwd_numBinAt c z o n x y t ,N40 (orr mEqId) nt two b ev un))
		(theorem F bwd_numRel ((G wff) (T A B Y W class) (bound c z o n x y set) (t #"xSet T")
				(two #"G -> bwd_two A B Y") (b #"G -> yb_bits u20 W") (ev #"G -> w32_evalRel T u40 B Y W")
				(un #"G /\ (yb_bits u20 z /\ w32_evalRel T u40 B Y z) -> z = W"))
			#"G -> bwd_num (w32_relop T u40) A u2 u20 W"
			`(!! bwd_numRelAt c z o n x y t ,N40 two b ev un))

		# The ops, from the equations with the result `Z`
		(define dis-n (λ (k p) (fold (λ (p _) `(orld ,p)) p (iota 0 1 k))))
		(define nat-pow '(La1i word_powNat))
		(define (nat-of-at p) (pth p 'anl 'anr 'anr 'anl))
		(define z-nat (pth 'anr 'anl 'anr 'anl))
		(define z-low (pth 'anr 'anl 'anr 'anr))
		# in G = the operands /\ (the bits of Z /\ its equation)
		(define (old p) `(Lsyl ,p anl))
		(define (curried f . ps) (fold (λ (f p) `(Lmpd ,p ,f)) `(Lsyl ,f ,(car ps)) (cdr ps)))
		(define (with-names f . ps) (named (append (list '!! f 'c 'z 'o 'n 'x 'y) ps)))
		(theorem F pub bwd_numAdd ((V X Y Z class)) #"bwd_two V X Y /\ (yb_bits u40 Z /\ paRem (pAdd X Y) (pow2 u40) Z) -> bwd_num (w32_binop w32_op_add u40) V u2 u40 Z"
			(with-names 'bwd_numBin (set-of t-add) `(La1i ,(no-trap t-add)) 'anl first `(iand (La1i ,(no-trap t-add)) ,(dis-n 7 `(iand ,same ,rest)))
				(curried 'word_remUnique nat-pow z-nat (old z-nat) `(Lsyl bwd_evalAdd ,rest) (old rest))))
		(theorem F pub bwd_numSub ((V X Y Z class)) #"bwd_two V X Y /\ (yb_bits u40 Z /\ paRem (pAdd Z Y) (pow2 u40) X) -> bwd_num (w32_binop w32_op_sub u40) V u2 u40 Z"
			(with-names 'bwd_numBin (set-of t-sub) `(La1i ,(no-trap t-sub)) 'anl first `(iand (La1i ,(no-trap t-sub)) ,(dis-n 6 `(orrd (iand ,same ,rest))))
				`(word_subUniqueD ,nat-pow ,(old (nat-of-at (pth 'anl 'anr 'anr))) ,z-nat ,(old z-nat) ,(old (nat-of-at (pth 'anl 'anr 'anl)))
					,z-low ,(old z-low) (Lsyl bwd_evalSub ,rest) ,(old rest))))
		(theorem F pub bwd_numMul ((V X Y Z class)) #"bwd_two V X Y /\ (yb_bits u40 Z /\ paRem (pMul X Y) (pow2 u40) Z) -> bwd_num (w32_binop w32_op_mul u40) V u2 u40 Z"
			(with-names 'bwd_numBin (set-of 'u2) `(La1i ,(no-trap 'u2)) 'anl first `(iand (La1i ,(no-trap 'u2)) ,(dis-n 5 `(orrd (iand ,same ,rest))))
				(curried 'word_remUnique nat-pow z-nat (old z-nat) `(Lsyl bwd_evalMul ,rest) (old rest))))
		# A division, with a divisor above 0 by NZ
		(define y-of (pth 'anl 'anr 'anl))
		(define (division t free nz disjuncts unique)
			(with-names 'bwd_numBin (set-of t)
				`(Lsyl ,free (mpbird (noteqd (Lsyl Teqeq1 (Lsyl anr (Lsyl bwd_numAtOne (iand ,(pth 'anl 'anl 'anl) (iand ,first ,(old y-of))))))) (Lsyl ,nz ,(pth 'anl 'anr))))
				'anl first `(iand (Lsyl ,free (Lsyl ,nz anr)) ,(dis-n disjuncts `(orrd (iand ,same ,rest)))) unique))
		(theorem F pub bwd_numDivu ((V X Y Z class)) #"bwd_two V X Y /\ (yb_bits u40 Z /\ word_div X Y Z) -> bwd_num (w32_binop w32_op_div_u u40) V u2 u40 Z"
			(division 'u4 'bwd_divuFree '(Lsyl (!! bwd_divNz r) anr) 4
				(curried 'bwd_divOne (old (nat-of-at y-of)) z-nat (old z-nat) `(Lsyl bwd_evalDivu ,rest) (old rest))))
		(theorem F pub bwd_numRemu ((V X Y Z class)) #"bwd_two V X Y /\ (yb_bits u40 Z /\ paRem X Y Z) -> bwd_num (w32_binop w32_op_rem_u u40) V u2 u40 Z"
			(division t-remu 'bwd_remuFree `(Lsyl bwd_ltNz (iand ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anl))) 3
				(curried 'word_remUnique (old (nat-of-at y-of)) z-nat (old z-nat) `(Lsyl bwd_evalRemu ,rest) (old rest))))
		# A count below 64 is what is left of it
		(theorem F bwd_countIs ((Y K class)) #"(pNat Y /\ paLT Y u40) /\ (pNat K /\ paRem Y u40 K) -> K = Y"
			(curried 'word_remUnique '(La1i bwd_nat40) first (pth 'anl 'anl) rest
				(curried 'word_remSmall '(La1i bwd_nat40) (pth 'anl 'anl) (pth 'anl 'anr))))
		(theorem F bwd_countRest ((M Y class) (bound h set)) #"pNat Y /\ paLT Y M -> E. h (pNat h /\ pAdd Y h = M)"
			`(!! opsUse d anr (!! bwd_putD h (Lsyl ws_natSet (Lsyl pSuccNat (Lsyl indNatCv ,first)))
				(iand (mpbird (Lsyl bNatCong anr) (Lsyl (Lsyl pSuccNat (Lsyl indNatCv ,first)) anl))
					(mEqTrd (sylc pAddEq ,same anr)(Lsyl (mEqTrd (DaddS2 ,(pth 'anl 'anl) (Lsyl indNatCv ,first))
						(mEqTrd (opsSym (DaddS1 ,(pth 'anl 'anl) (Lsyl indNatCv ,first))) ,rest)) anl))))))
		# in G = (the operands /\ the count is below 64) /\ (the bits of Z /\ its equation)
		(define y-nat (nat-of-at (pth 'anl 'anl 'anr 'anl)))
		(define (shifted t own)
			`(iand (La1i ,(no-trap t)) (orrd (!! opsUse h (Lsyl (!! bwd_countRest h) (iand ,y-nat ,(pth 'anl 'anr)))
				(!! bwd_putD k (Lsyl ws_natSet (Lsyl ,y-nat anl)) (!! xPut h1 ,V (iand
					(iand (iand (iand (mpbird (Lsyl bNatCong anlr) (Lsyl ,y-nat ,(up 3)))
						(mpbird (Lsyl bwd_remEq ,(eqs same same 'anlr)) (Lsyl ,(curried 'word_remSmall '(La1i bwd_nat40) y-nat (pth 'anl 'anr)) ,(up 3))))
						(mpbird (Lsyl bNatCong anr) ,(pth (up 2) 'anr 'anl)))
						(mEqTrd (sylc pAddEq anlr anr) ,(pth (up 2) 'anr 'anr)))
					,own)))))))
		# the unique result: K is the count, in the context G /\ (the bits of z /\ what it is evaluated to) /\ the evaluation
		(define (shift-one eval by one)
			`(!! opsUse k (Lsyl (!! ,eval k) ,rest) (Lsyl ,one (iand anl (mpbid ,(by `(Lsyl bwd_countIs (iand (iand (Lsyl ,y-nat ,(up 2)) (Lsyl ,(pth 'anl 'anr) ,(up 2))) ,first))) ,rest)))))
		(define (shl-by e) `(Lsyl bwd_remEq ,(eqs `(Lsyl bwd_mulTo (Lsyl xPow ,e)) same same)))
		(define (shr-by e) `(Lsyl bwd_divEq ,(eqs same `(Lsyl xPow ,e) same)))
		(theorem F pub bwd_numShl ((V X Y Z class)) #"(bwd_two V X Y /\ paLT Y u40) /\ (yb_bits u40 Z /\ paRem (pMul X (pow2 Y)) (pow2 u40) Z) -> bwd_num (w32_binop w32_op_shl u40) V u2 u40 Z"
			(with-names 'bwd_numBin (set-of t-shl) `(La1i ,(no-trap t-shl)) (pth 'anl 'anl) first
				(shifted t-shl (dis-n 4 `(iand ,same (mpbird ,(shl-by 'anlr) (Lsyl ,rest ,(up 3))))))
				(shift-one 'bwd_evalShl shl-by (curried 'word_remUnique nat-pow (pth 'anl 'anr 'anl 'anr 'anl) (pth 'anl 'anl 'anr 'anl 'anr 'anl) 'anr (pth 'anl 'anl 'anr 'anr)))))
		(theorem F pub bwd_numShr ((V X Y Z class)) #"(bwd_two V X Y /\ paLT Y u40) /\ (yb_bits u40 Z /\ word_div X (pow2 Y) Z) -> bwd_num (w32_binop w32_op_shr_u u40) V u2 u40 Z"
			(with-names 'bwd_numBin (set-of t-shr) `(La1i ,(no-trap t-shr)) (pth 'anl 'anl) first
				(shifted t-shr (dis-n 3 `(orrd (iand ,same (mpbird ,(shr-by 'anlr) (Lsyl ,rest ,(up 3)))))))
				(shift-one 'bwd_evalShr shr-by (curried 'bwd_divOne nat-pow (pth 'anl 'anr 'anl 'anr 'anl) (pth 'anl 'anl 'anr 'anl 'anr 'anl) 'anr (pth 'anl 'anl 'anr 'anr)))))
		(define (relation t dis eval)
			(with-names 'bwd_numRel (set-of t) 'anl `(Lsyl bwd_boolBits anr) (dis `(iand ,same anr))
				`(Lsyl bwd_boolOne (iand (Lsyl ,eval ,rest) ,(pth 'anl 'anr)))))
		(theorem F pub bwd_numEq ((V X Y Z class)) #"bwd_two V X Y /\ w32_numBool (X = Y) Z -> bwd_num (w32_relop w32_op_eq u40) V u2 u20 Z"
			(relation t-eq (λ (p) (dis-n 9 p)) 'bwd_evalEq))
		(theorem F pub bwd_numLtu ((V X Y Z class)) #"bwd_two V X Y /\ w32_numBool (paLT X Y) Z -> bwd_num (w32_relop w32_op_lt_u u40) V u2 u20 Z"
			(relation t-ltu (λ (p) (dis-n 7 `(orrd ,p))) 'bwd_evalLtu))

		# 1 operand of the width WIDTH, which the context has at NUM. EQ-N and EQ-Z are in the context ((G /\ the bits of z) /\ (the
		# operand x /\ what INV says of it)) and get the proof of x = X
		(define (one-operand family width vec num result holds inv eq-n eq-z no-trap)
			(let ((is `(Lsyl anr (Lsyl bwd_numAtOne (iand (Lsyl ,vec ,(pth 'anl 'anl)) (iand ,first (Lsyl ,num ,(pth 'anl 'anl))))))))
				(named (num-of family (set-of 'u1)
					`(iand ,result (orld (orrd (iand ,same (!! xPut n ,width (!! bwd_putD x (Lsyl ,(nat-at num) ,(up 1))
						(iand (mpbird (Lsyl congr_w32_numAt ,(eqs same same (at 2 1) (at 2 2))) (Lsyl ,num ,(up 2))) ,holds)))))))
					`(Lsyl (iand (iand ,first ,(into rest (ex '(x) eq-n))) ,(into rest (ex '(x) (eq-z is))))
						(iand (iand anl ,(pth 'anr 'anl 'anr)) (sylc ,inv ,same anr)))
					no-trap))))
		(theorem F bwd_boolZero ((A B W class)) #"A = B -> (w32_numBool (A = mz) W <-> w32_numBool (B = mz) W)" (proof (by congr)))
		(theorem F pub bwd_numEqz ((V X Z class)) #"(w32_vec V /\ w32_numAt V mz u20 X) /\ w32_numBool (X = mz) Z -> bwd_num (w32_unop w32_op_eqz u20) V u1 u20 Z"
			(let ((s `(xSetP ,(set-of 'mz) ,N20)))
				(one-operand (fam g-un s) N20 (pth 'anl 'anl) (pth 'anl 'anr) `(iand (La1i (orl mEqId)) (Lsyl bwd_boolBits anr))
					`(orld (!! xPut o ,(set-of 'mz) (iand (opsSym ,(is-ins (at 3 3) (at 3 1)))
						(mpbird (Lsyl congr_w32_evalUnary ,(eqs (at 3 3) (at 3 1) (at 3 2) same same)) (Lsyl (orld (iand ,same (iand ,same anr))) ,(up 3))))))
					`(!! bwd_invUn x ,(set-of 'mz) ,N20)
					`(Lsyl anl (Lsyl bwd_evalEqz ,rest))
					(λ (is) `(Lsyl bwd_boolOne (iand (mpbid (Lsyl bwd_boolZero ,is) (Lsyl anr (Lsyl bwd_evalEqz ,rest))) ,(pth 'anl 'anl 'anr))))
					(none g-un s))))
		(theorem F pub bwd_numWrap ((V X Z class)) #"(w32_vec V /\ w32_numAt V mz u40 X) /\ (yb_bits u20 Z /\ paRem X (pow2 u20) Z) -> bwd_num w32_wrap V u1 u20 Z"
			(one-operand (fam g-wrap Z) N40 (pth 'anl 'anl) (pth 'anl 'anr) `(iand (La1i (orl mEqId)) ,(pth 'anr 'anl))
				`(orrd (orld (orld (iand ,same (iand (iand ,(at 2 1) ,same) (mpbird (Lsyl bwd_remEq ,(eqs 'anr same same)) ,(pth (up 2) 'anr 'anr)))))))
				'(!! bwd_invWrap x)
				(pth 'anr 'anr 'anl)
				(λ (is) (curried 'word_remUnique nat-pow (pth 'anl 'anr 'anr 'anl) (pth 'anl 'anl 'anr 'anl 'anr 'anl)
					`(mpbid (Lsyl bwd_remEq ,(eqs is same same)) ,(pth 'anr 'anr 'anr)) (pth 'anl 'anl 'anr 'anr)))
				(none g-wrap Z)))
		(theorem F bwd_pow64 () #"pow2 u40 = word_mod64"
			`(Teqtr (word_powAdd ,(lia-nat 2) ,(lia-nat 32) ,(lia-nat 32))
				(Teqtr (Tmuleq1 w32ex_pow32) (Teqtr (Tmuleq2 w32ex_pow32) ,(lia-mul 4294967296 4294967296)))))
		(theorem F bwd_pow32Lt () #"paLT (pow2 u20) (pow2 u40)"
			(let ((k (- (expt 2 64) (expt 2 32) 1)))
				`(mpbir (ordLtCongR bwd_pow64) (mpbir (word_ltCongL w32ex_pow32)
					(gLt ,(lia-nat k) (Teqtr (Taddeq1 ,(hi-suc (expt 2 32))) ,(lia-add (+ (expt 2 32) 1) k)))))))
		(theorem F bwd_bitsWide ((X class)) #"yb_bits u20 X -> yb_bits u40 X"
			`(iand (La1i (iani (iani ,(lia-nat 64) ,(hi-lt 0 64)) (ordIrrefl ,(lia-nat 64))))
				(iand ,(pth 'anr 'anl) ,(curried 'ordTrans (pth 'anr 'anl) (pth 'anr 'anr) '(La1i bwd_pow32Lt)))))
		(theorem F pub bwd_numExtend ((V X class)) #"w32_vec V /\ w32_numAt V mz u20 X -> bwd_num (w32_extendI32 mz) V u1 u40 X"
			(one-operand (fam g-ext Z) N20 'anl 'anr `(iand (La1i (orr mEqId)) (Lsyl bwd_bitsWide ,(pth 'anr 'anl 'anr)))
				`(orrd (orld (orrd (iand (iand ,(at 2 1) ,same) (orld (iand ,same (opsSym anr)))))))
				'(!! bwd_invExtend x)
				(pth 'anr 'anr 'anl)
				(λ (is) `(mEqTrd ,(pth 'anr 'anr 'anr) ,is))
				(none g-ext Z)))

		# The step
		(theorem F bwd_pushEq ((N X V C K Y U D class))
			#"(N = K /\ X = Y) /\ (V = U /\ C = D) -> seq_cons (w32_val N X) (seq_drop V C) = seq_cons (w32_val K Y) (seq_drop U D)" (proof (by congr)))
		(theorem F bwd_runNe ((G C V L B R class)) #"~ w32_run G C V L B R = mz" `(xPairNe ,Z))
		(theorem F bwd_eqNe ((A B class)) #"A = B -> (A = mz <-> B = mz)" 'Teqeq1)
		(define (part d . steps) (apply pth (cons (up d) steps)))
		(theorem F bwd_runSet((G K W L B R class))
			#"((ws_isSet G /\ ws_isSet K) /\ (ws_isSet W /\ ws_isSet L)) /\ (ws_isSet B /\ ws_isSet R) -> ws_isSet (w32_run G K W L B R)"
			`(!! opsUse g ,(part 0 'anl 'anl 'anl) (!! opsUse k ,(part 1 'anl 'anl 'anr) (!! opsUse w ,(part 2 'anl 'anr 'anl)
				(!! opsUse l ,(part 3 'anl 'anr 'anr) (!! opsUse b ,(part 4 'anr 'anl) (!! opsUse r ,(part 5 'anr 'anr)
					(!! opsUse s (La1i ,(pS Z V V V V V V)) (Lsyl (!! iex s) (mEqTrd anr
						(Lsyl congr_w32_run ,(eqs (at 7 1) (at 7 2) (at 7 3) (at 7 4) (at 7 5) (at 7 6)))))))))))))
		(theorem F bwd_numIs ((O V C N Z class)) #"bwd_num O V C N Z -> bwd_fam mz O /\ (ws_isSet C /\ w32_numResult O V C N Z)" (named 'anl))
		(theorem F bwd_numOne ((O V C N Z class) (bound c n z set)) #"bwd_num O V C N Z -> w32_numResult O V c n z -> (c = C /\ n = N) /\ z = Z"
			(named `(Lsyl (Lsyl (Lsyl (!! eal z) (!! eal n)) (!! eal c)) ,(pth 'anr 'anl))))
		(theorem F bwd_numNoTrap ((O V C N Z class) (bound o n x y set)) 
			#"bwd_num O V C N Z -> O = w32_binop o n /\ (w32_numAt V mz n y /\ w32_numAt V u1 n x) -> ~ w32_intTrap o n x y"
			(named `(Lsyl (Lsyl (Lsyl (Lsyl (!! eal y) (!! eal x)) (!! eal n)) (!! eal o)) ,(pth 'anr 'anr))))
		(theorem F bwd_numSets ((O V C N Z class)) #"w32_numResult O V C N Z -> ws_isSet N /\ ws_isSet Z"
			(named `(iand (Lsyl ws_natSet ,(pth 'anl 'anr 'anl 'anl 'anl)) (Lsyl ws_natSet ,(pth 'anl 'anr 'anr 'anl)))))
		# In the context of `bwd_onlyNum`
		(define on (pth 'anl 'anl))
		(define num (pth 'anl 'anr))
		(define num-is `(Lsyl bwd_numIs ,num))
		(define num-sets `(Lsyl bwd_numSets ,(pth num-is 'anr 'anr)))
		(theorem F bwd_numHappens ((M S O K G V L B R C N Z W class))
			#"(bwd_on S O K G V L B R /\ bwd_num O V C N Z) /\ (ws_isSet W /\ W = seq_cons (w32_val N Z) (seq_drop V C)) -> w32_numericStep M S mz (w32_run G K W L B R)"
			(named (fetched on (λ (fetch) `(iand ,fetch (orld
				(!! bwd_putD c (Lsyl ,(pth num-is 'anr 'anl) ,(up 7)) (!! bwd_putD n (Lsyl ,(pth num-sets 'anl) ,(up 8)) (!! bwd_putD z (Lsyl ,(pth num-sets 'anr) ,(up 9)) (iand
					(iand (mpbird (Lsyl congr_w32_numResult ,(eqs (at 10 1) (at 10 4) (at 10 8) (at 10 9) (at 10 10))) (Lsyl ,(pth num-is 'anr 'anr) ,(up 10))) ,same)
					(opsSym (Lsyl congr_w32_run ,(eqs (at 10 2) (at 10 3)
						`(mEqTrd (Lsyl bwd_pushEq (iand (iand ,(at 10 9) ,(at 10 10)) (iand ,(at 10 4) ,(at 10 8)))) (opsSym (Lsyl ,rest ,(up 10))))
						(at 10 5) (at 10 6) (at 10 7))))))))))))))
		(theorem F pub bwd_onlyNum ((M S O K G V L B R C N Z W class))
			#"(bwd_on S O K G V L B R /\ bwd_num O V C N Z) /\ (ws_isSet W /\ W = seq_cons (w32_val N Z) (seq_drop V C)) -> bwd_only M S (w32_run G K W L B R)"
			(lets ((old (λ (p) (pth 'anl 'anl p)))
					(is (λ (steps) (apply pth (cons (pth 'anl 'anr) steps))))
					(one `(Lmpd (mpbid (Lsyl congr_w32_numResult ,(eqs (is '(anl anl)) (is '(anr anl anl anr)) same same same)) ,(pth 'anr 'anl 'anl))
						(Lsyl bwd_numOne ,(old num))))
					(operand (λ (i) `(mpbid (Lsyl congr_w32_numAt ,(eqs (is '(anr anl anl anr)) same same same)) ,(item 'anr i 5)))))
				(named `(iand
					(iand (Lsyl bwd_runSet (iand (iand (iand ,(on-store on) ,(on-code on)) (iand ,(pth 'anr 'anl) ,(on-locals on))) (iand ,(on-labels on) ,(on-calls on))))
						(iand (mpbird (Lsyl (noteqd bwd_eqNe) ,(pth on 'anl)) (La1i bwd_runNe)) ,(dis-n 8 'bwd_numHappens)))
					(!! iald e (!! iald t (exp (Lsyl
						,(ex '(i h k w m a q) `(Lsyl
							,(alts
								(ex '(c n z) `(iand ,(pth 'anr 'anl 'anr) (mEqTrd ,rest (Lsyl congr_w32_run ,(eqs (is '(anr anl anl anl)) (is '(anl anr))
									`(mEqTrd (Lsyl bwd_pushEq (iand (iand ,(pth one 'anl 'anr) ,(pth one 'anr)) (iand ,(is '(anr anl anl anr)) ,(pth one 'anl 'anl)))) (opsSym ,(old rest)))
									(is '(anr anl anr anl)) (is '(anr anl anr anr)) (is '(anr anr)))))))
								(ex '(o n x y) `(sylc absurd
									(Lmpd (iand (mEqTrd (opsSym ,(is '(anl anl))) ,(item 'anr 0 5)) (iand ,(operand 1) ,(operand 2))) (Lsyl bwd_numNoTrap ,(old num)))
									,(item 'anr 3 5))))
							(iand (iand anl (sylc bwd_onFetch ,(pth 'anl on) ,first)) ,rest)))
						(iand anl (Lmpd anr (Lsyl bwd_onNumeric (iand ,(pth 'anl on) ,(pth 'anl num-is 'anl)))))))))))))
	))