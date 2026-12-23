# Small texts that are in the grammar, and one that is not
(define-library (frontend sx text example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend sx text grammar) F) frontend/sx/text/grammar:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/example"))
		(import-unit F frontend/sx/text/grammar:F)

		# As in model/yair/bottom/example.scm: `(at d i)` proves Pi in A /\ P1 /\ ... /\ Pd, `(up d)` proves A
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-or ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body) (foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (tr2 a b) (list 'sylc 'Teqtr3 a b))
		(define (sym p) (list 'opsSym p))
		(define (to a b) (list 'mEqTrd a (sym b)))
		(define (eqs p) (list 'Lsyl '(bi2i mSetEq) p))
		(define (pair a b) (list 'sylc 'xPairEq a b))
		(define (nth-or i n p)
			(if (= n 1) p (if (= i (- n 1)) (list 'orrd p) (list 'orld (nth-or i (- n 1) p)))))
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
		(define (ne a b)
			(if (< a b) (list 'xLtNe (nat a) (lt a b)) (list 'mt 'Teqcom (list 'xLtNe (nat b) (lt b a)))))
		(define (n k) (list 'xSetN (nat k)))
		(define refl '(La1i mEqId))

		(theorem F sxeElC ((A B C class)) #"A = B -> (C e. A <-> C e. B)"
			'(ibid xElR (Lsyl xElR (opsSym Lid))))
		(theorem F sxeMem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i"
			`(Lsyl (bi2i (!! df_clel u)) (! put u x _ _ @ Lcom12 @ exp @ Lmpd ,(eqs 'anr) @ exp
				(iand (mEqTrd anr ,(fst (up 2))) (mpbird (Lsyl xClel ,(at 2 1)) (Lsyl (bi2i mMember) ,(snd (up 2))))))))

		# Sequences
		(def F local sxeSeq ((S class) (dummy n set)) wff #"E. n seq_of S n seq_univ")
		(theorem F sxeSeqC ((S T class)) #"S = T -> (sxeSeq S <-> sxeSeq T)" '(!! exeqd n seq_ofCong))
		(theorem F sxeSeqN ((S N M V class)) #"N = M -> (seq_of S N V <-> seq_of S M V)"
			(with-dummies (t c)
				(let ((wb '(aneq2d @ !! exeqd p @ aneq2d Teqeq2)))
					`(aneqd (aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d ,wb)) (!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d ,wb))
						biidd))))
		(theorem F sxeSeqI ((S N class)) #"seq_of S N seq_univ -> sxeSeq S"
			'(!! opsUseNat m seq_nat @ Lsyl (!! iex m) (mpbird (Lsyl sxeSeqN (Lsyl anr anr)) anl)))
		(theorem F sxeSeq0 () #"sxeSeq bytes_empty" '(ax_mp seq_emptySeq sxeSeqI))
		(theorem F sxeSeqS ((X S class) (hx #"xSet X") (h #"sxeSeq S")) #"sxeSeq (seq_cons X S)"
			'(ax_mp h @ !! eex n @ !! opsUse x (La1i hx) @ Lsyl sxeSeqI @ mpbid (Lsyl seq_ofCong (Lsyl seq_consCongX anr))
				(sylc seq_consSeq anl (La1i seq_univAt))))
		(theorem F sxeSet ((S class) (h #"sxeSeq S")) #"xSet S" '(ax_mp h (!! eex n (!! seq_materialize s))))
		# The 1st octet is that of the sequence, whatever is behind it
		(theorem F sxeHead ((c set) (K S X class) (h #"sxeSeq S")) #"seq_cons c K = seq_cons X S -> c = X"
			`(!! opsUse n (La1i h) @ !! opsUse e (La1i emptySet) @ mpbid
				(sylc seq_consHead (Lsyl anr anl) (Lsyl mZeroBridge anr))
				(mpbid (Lsyl seq_edgeCong ,(up 2)) @ Lsyl bytes_catL @ Lsyl (bi2i bytes_oneAt) @ iand (Lsyl mZeroBridge anr) ,refl)))
		(theorem F sxeConsNe ((X S class) (h #"xSet X")) #"~ seq_cons X S = bytes_empty"
			`(ax_mp tru @ !! opsUse x (La1i h) @ !! opsUse e (La1i emptySet) @ mtd (La1i bytes_emptyAt) @ exp @ mpbid
				(Lsyl seq_edgeCong anr) @ Lsyl bytes_catL @ Lsyl (bi2i bytes_oneAt) @ iand (Lsyl mZeroBridge ,(at 3 2)) ,(at 3 1)))

		# The rules of the datums
		(define (all names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		(define in `(Lsyl sxeElC ,(eqs 'anl)))
		(define eqy `(Lsyl Teqeq1 ,(eqs 'anr)))
		(theorem F sxeDatumsAt ((bound c d e i j k n x set) (r y set))
			#"iterEdge r y sxt_datumsRule <-> (E. i (E. n seq_of i n seq_univ /\ y = pr i (pr sx_dNil i)) \/ E. c E. i E. d E. j ((pr i (pr d j) e. r /\ (c = sxt_tab \/ (c = sxt_space \/ sxt_lineEnd c))) /\ y = pr (seq_cons c i) (pr d j)) \/ E. k E. i E. d E. j ((pr i (pr d j) e. r /\ sxt_note k i) /\ y = pr (seq_cons sxt_hash k) (pr d j)) \/ E. k E. x E. i E. d E. j ((pr i (pr d j) e. r /\ sxt_atom k x i) /\ y = pr k (pr (sx_dPair x d) j)) \/ E. k E. e E. i E. d E. j ((pr k (pr e (seq_cons sxt_close i)) e. r /\ pr i (pr d j) e. r) /\ y = pr (seq_cons sxt_open k) (pr (sx_dPair e d) j)) \/ E. c E. x E. i E. e E. d E. j ((pr i (pr (sx_dPair e d) j) e. r /\ sxt_mark c x) /\ y = pr (seq_cons c i) (pr (sx_dPair (sx_dPair x (sx_dPair e sx_dNil)) d) j)))"
			(let ((one (λ (names) (all names `(aneqd (aneq1d ,in) ,eqy)))))
				`(!! relationAt r1 y1 @ exp @
					oreqd (oreqd (oreqd (oreqd (oreqd ,(all '(i) `(aneq2d ,eqy)) ,(one '(c i d j))) ,(one '(k i d j))) ,(one '(k x i d j)))
						,(all '(k e i d j) `(aneqd (aneqd ,in ,in) ,eqy))) ,(one '(c x i e d j)))))
		(define datums-at '(!! sxeDatumsAt c1 d1 e1 i1 j1 k1 n1 x1))
		(theorem F sxeNone ((I class) (h #"sxeSeq I")) #"sxt_datums I sx_dNil I"
			`(ax_mp (xSetP (sxeSet h) (xSetP (ax_mp sx_dNil_set Lid) (sxeSet h)))
				(ax_mp tru (!! sx_indI0c y @ exp @ !! iald i
					,(wits '((i1 (sxeSet h)))
						`(Lsyl (bi2i ,datums-at) ,(nth-or 0 6 (ex '(i1)
							`(iand (mpbird (Lsyl sxeSeqC anr) (La1i h)) ,(to (at 2 1) (pair 'anr (pair refl 'anr))))))))))))
		# The premises Pi of a rule that are derived, each as X with x = X at K and x es. i at M of a context of D, its T by the
		# equation E : X = T
		(define (mem d k m e) `(sylc xElL ,e (Lsyl sxeMem (iand ,(at d k) ,(at d m)))))
		(theorem F sxeNoteC ((I J K L class)) #"I = K /\ J = L -> (sxt_note I J <-> sxt_note K L)"
			'(aneqd (Lsyl sx_indCong (sylc xPairEq anl anr)) (!! aleqd c @ !! aleqd k @ imeq1d @ Lsyl Teqeq1 anl)))
		(theorem F sxeComment ((K I D J class) (hk #"xSet K") (hs #"xSet (seq_cons sxt_hash K)") (hi #"xSet I") (hd #"xSet D") (hj #"xSet J")
				(h #"sxt_datums I D J") (g #"sxt_note K I"))
			#"sxt_datums (seq_cons sxt_hash K) D J"
			`(ax_mp (xSetP hs (xSetP hd hj)) (ax_mp h (ax_mp tru (!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp
				,(wits '((k1 hk) (i1 hi) (d1 hd) (j1 hj))
					`(Lsyl (bi2i ,datums-at) ,(nth-or 2 6 (ex '(k1 i1 d1 j1)
						`(iand (iand ,(mem 7 1 3 (pair (sym (at 7 5)) (pair (sym (at 7 6)) (sym (at 7 7)))))
								(mpbird (Lsyl sxeNoteC (iand ,(at 7 4) ,(at 7 5))) (La1i g)))
							,(to (at 7 2) (pair `(Lsyl seq_consCong ,(at 7 4)) (pair (at 7 6) (at 7 7))))))))))))))
		(theorem F sxeAtomC ((I X J K Y L class)) #"(I = K /\ X = Y) /\ J = L -> (sxt_atom I X J <-> sxt_atom K Y L)"
			(lets ((i '(Lsyl Teqeq1 anll)) (x '(Lsyl Teqeq1 anlr)) (run `(Lsyl sx_indCong ,(pair refl (pair refl (pair refl 'anr)))))
					(num `(aneqd (!! exeqd v (aneq2d ,run)) ,x)))
				(all '(c k n x)
					`(aneq2d (oreqd (oreqd (aneqd ,i (aneq2d (aneqd ,run ,x))) (aneqd ,i (aneq2d ,num))) (aneqd ,i ,num))))))
		(theorem F sxeAtomIn ((K X I D J class) (hk #"xSet K") (hx #"xSet X") (hi #"xSet I") (hd #"xSet D") (hj #"xSet J")
				(hp #"xSet (sx_dPair X D)") (h #"sxt_datums I D J") (g #"sxt_atom K X I"))
			#"sxt_datums K (sx_dPair X D) J"
			`(ax_mp (xSetP hk (xSetP hp hj)) (ax_mp h (ax_mp tru (!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp
				,(wits '((k1 hk) (x1 hx) (i1 hi) (d1 hd) (j1 hj))
					`(Lsyl (bi2i ,datums-at) ,(nth-or 3 6 (ex '(k1 x1 i1 d1 j1)
						`(iand (iand ,(mem 8 1 3 (pair (sym (at 8 6)) (pair (sym (at 8 7)) (sym (at 8 8)))))
								(mpbird (Lsyl sxeAtomC (iand (iand ,(at 8 4) ,(at 8 5)) ,(at 8 6))) (La1i g)))
							,(to (at 8 2) (pair (at 8 4) (pair `(sylc sx_dPair_eq ,(at 8 5) ,(at 8 7)) (at 8 8))))))))))))))
		(theorem F sxeList ((K E I D J class) (hk #"xSet K") (hs #"xSet (seq_cons sxt_open K)") (he #"xSet E") (hi #"xSet I") (hd #"xSet D")
				(hj #"xSet J") (hp #"xSet (sx_dPair E D)") (g #"sxt_datums K E (seq_cons sxt_close I)") (h #"sxt_datums I D J"))
			#"sxt_datums (seq_cons sxt_open K) (sx_dPair E D) J"
			`(ax_mp (xSetP hs (xSetP hp hj)) (ax_mp h (ax_mp g (ax_mp tru (!! sx_indI2c x z y @ exp @ exp @ exp @ !! iald i @ exp @ exp
				,(wits '((k1 hk) (e1 he) (i1 hi) (d1 hd) (j1 hj))
					`(Lsyl (bi2i ,datums-at) ,(nth-or 4 6 (ex '(k1 e1 i1 d1 j1)
						`(iand (iand ,(mem 10 1 4 (pair (sym (at 10 6)) (pair (sym (at 10 7)) `(Lsyl seq_consCong ,(sym (at 10 8))))))
								,(mem 10 2 5 (pair (sym (at 10 8)) (pair (sym (at 10 9)) (sym (at 10 10))))))
							,(to (at 10 3) (pair `(Lsyl seq_consCong ,(at 10 6)) (pair `(sylc sx_dPair_eq ,(at 10 7) ,(at 10 9)) (at 10 10)))))))))))))))

		# A comment at the end of the text
		(theorem F sxeNoteAt ((bound c i j set) (r y set))
			#"iterEdge r y sxt_noteRule <-> (y = pr bytes_empty bytes_empty \/ E. c E. i (sxt_lineEnd c /\ y = pr (seq_cons c i) i) \/ E. c E. i E. j ((pr i j e. r /\ ~ sxt_lineEnd c) /\ y = pr (seq_cons c i) j))"
			`(!! relationAt r1 y1 @ exp @ oreqd (oreqd ,eqy ,(all '(c i) `(aneq2d ,eqy))) ,(all '(c i j) `(aneqd (aneq1d ,in) ,eqy))))
		(theorem F sxeNoteEnd () #"sxt_note bytes_empty bytes_empty"
			'(ax_mp tru @ iand
				(La1i (ax_mp (xSetP (sxeSet sxeSeq0) (sxeSet sxeSeq0)) (ax_mp tru (!! sx_indI0c y @ exp @ !! iald i @
					Lsyl (bi2i (!! sxeNoteAt c1 i1 j1)) @ orld @ orld anr))))
				(La1i (!! ax_gen c @ !! ax_gen k @ sylc absurd (La1i (sxeConsNe xSetS)) Teqcom))))

		# `)` is not in a name, so the name before it ends there
		(theorem F sxeLtAsym ((A B class) (hb #"pNat B") (h #"paLT B A")) #"~ paLT A B"
			'(mt (ax_mp h (ax_mp hb ordTrans)) (ordIrrefl hb)))
		# Anything, from C = the octet a, by P, and C = b or C in b .. e, by Q
		(define (not= a b p q) `(sylc absurd (La1i ,(ne a b)) ,(tr2 p q)))
		(define (below a b p q)
			`(sylc absurd (La1i (sxeLtAsym ,(nat (+ a 1)) ,(lt (+ a 1) b))) (mpbid (Lsyl ordLtCongR (mEqTrd (Lsyl Tsuceq ,p) (La1i ,(suc a)))) (Lsyl anl ,q))))
		(theorem F sxeCloseLetter ((C class) (Q wff)) #"sxt_letter C -> C = sxt_close -> Q"
			`(eori (eori ,(leaf (below 41 97 'anl 'anr)) ,(leaf (below 41 65 'anl 'anr))) ,(leaf (not= 41 95 'anl 'anr))))
		(theorem F sxeCloseDecimal ((C class) (Q wff)) #"sxt_decimal C -> C = sxt_close -> Q"
			(leaf (below 41 48 'anl 'anr)))
		(theorem F sxeCloseInner ((C class) (Q wff)) #"sxt_inner C -> C = sxt_close -> Q"
			(let ((is (λ (b) (leaf (not= 41 b 'anl 'anr)))))
				`(eori (eori sxeCloseLetter sxeCloseDecimal) (eori (eori ,(is 42) ,(is 43)) (eori ,(is 45) (eori ,(is 62) ,(is 63)))))))
		(theorem F sxeStop ((S class) (bound c k set) (h #"sxeSeq S")) #"~ E. c E. k (seq_cons sxt_close S = seq_cons c k /\ sxt_inner c)"
			'(!! nexi c @ !! nexi k @ ax_mp (sylc sxeCloseInner anr (Lsyl (sxeHead h) (opsSym anl))) inot))
		(theorem F sxeRunAt ((bound b n m c v i j k set) (r y set))
			#"iterEdge r y sxt_runRule <-> (E. b E. n E. i (~ E. c E. k (i = seq_cons c k /\ sxt_inner c) /\ y = pr (pr b n) (pr i (pr n i))) \/ E. b E. n E. c E. v E. i E. m E. j ((pr (pr b (pAdd (pMul b n) v)) (pr i (pr m j)) e. r /\ sxt_digit b c v) /\ y = pr (pr b n) (pr (seq_cons c i) (pr m j))))"
			`(!! relationAt r1 y1 @ exp @ oreqd ,(all '(b n i) `(aneq2d ,eqy)) ,(all '(b n c v i m j) `(aneqd (aneq1d ,in) ,eqy))))
		(theorem F sxeRunStop ((bound c k set) (B N I class) (hb #"xSet B") (hn #"xSet N") (hi #"xSet I")
				(h #"~ E. c E. k (I = seq_cons c k /\ sxt_inner c)"))
			#"sxt_run B N I N I"
			`(ax_mp (xSetP (xSetP hb hn) (xSetP hi (xSetP hn hi))) (ax_mp tru (!! sx_indI0c y @ exp @ !! iald i
				,(wits '((b1 hb) (n1 hn) (i1 hi))
					`(Lsyl (bi2i (!! sxeRunAt b1 n1 m1 c v1 i1 j1 k)) @ orld ,(ex '(b1 n1 i1)
						`(iand (mpbird (Lsyl (noteqd @ !! exeqd c @ !! exeqd k @ aneq1d Teqeq1) anr) (La1i h))
							,(to (at 4 1) (pair (pair (at 4 2) (at 4 3)) (pair (at 4 4) (pair (at 4 3) (at 4 4)))))))))))))
		(theorem F sxeNatC ((X Y class)) #"X = Y -> (sx_isNat X <-> sx_isNat Y)" 'sx_indCong)
		(theorem F sxeEqC ((A B C D class)) #"A = C -> B = D -> (A = B <-> C = D)" '(exp @ bitrd (Lsyl Teqeq1 anl) (Lsyl Teqeq2 anr)))
		(theorem F sxeLetterC ((C D class)) #"C = D -> (sxt_letter C <-> sxt_letter D)"
			(let ((from '(aneqd (Lsyl ordLtCongR Tsuceq) word_ltCongL)))
				`(oreqd (oreqd ,from ,from) Teqeq1)))
		(theorem F sxeAtomAt ((bound c v k n x set) (I X J class))
			#"sxt_atom I X J <-> E. c E. k E. n E. x ((sx_isNat x /\ natv x = n) /\ ((I = seq_cons c k /\ (sxt_letter c /\ (sxt_run u100 c k n J /\ X = sx_dName x))) \/ (I = seq_cons c k /\ (sxt_decimal c /\ (E. v (sxt_digit (Tb0 (Tb1 (Tb0 u1))) c v /\ sxt_run (Tb0 (Tb1 (Tb0 u1))) v k n J) /\ X = sx_dNumber x))) \/ (I = seq_cons sxt_hash (seq_cons sxt_x (seq_cons c k)) /\ (E. v (sxt_digit u10 c v /\ sxt_run u10 v k n J) /\ X = sx_dNumber x))))"
			'biid)
		(define atom-at '(!! sxeAtomAt c1 v1 k1 n1 x1))
		(theorem F sxeAtomName ((C K N X J class) (hc #"xSet C") (hk #"xSet K") (hn #"xSet N") (hx #"xSet X") (l #"sxt_letter C")
				(v #"sx_isNat X /\ natv X = N") (r #"sxt_run u100 C K N J"))
			#"sxt_atom (seq_cons C K) (sx_dName X) J"
			`(ax_mp tru
				,(wits '((c1 hc) (k1 hk) (n1 hn) (x1 hx))
					`(Lsyl (bi2i ,atom-at) ,(ex '(c1 k1 n1 x1)
						`(iand (mpbird (aneqd (Lsyl sxeNatC ,(at 4 4)) (sylc sxeEqC (Lsyl natvEq ,(at 4 4)) ,(at 4 3))) (La1i v)) @
							orld @ orld @ iand ,(sym `(mEqTrd (Lsyl seq_consCong ,(at 4 2)) (Lsyl seq_consCongX ,(at 4 1)))) @
							iand (mpbird (Lsyl sxeLetterC ,(at 4 1)) (La1i l)) @
							iand (mpbird (Lsyl sx_indCong ,(pair (pair refl (at 4 1)) (pair (at 4 2) (pair (at 4 3) refl)))) (La1i r))
								(opsSym (Lsyl sx_dName_eq ,(at 4 4)))))))))

		# The number 97, the name `a`
		(theorem F sxeNz ((X N class) (h #"sx_isNat X /\ natv X = N") (g #"~ N = mz")) #"~ X = sx_Z"
			'(mt (mEqTrd (opsSym (La1i (ax_mp h anr))) (mEqTrd natvEq (La1i natv_Z))) g))
		(theorem F sxeNatZ () #"sx_isNat sx_Z /\ natv sx_Z = mz" '(ax_mp tru (iand (La1i sx_isNat_Z) (La1i natv_Z))))
		(theorem F sxeNat0 ((X N class) (h #"sx_isNat X /\ natv X = N") (g #"~ N = mz")) #"sx_isNat (sx_B0 X) /\ natv (sx_B0 X) = Tb0 N"
			'(ax_mp h @ iand (sylc sx_isNat_B0 anl (La1i (sxeNz h g))) (mEqTrd (sylc natv_B0 anl (La1i (sxeNz h g))) (Lsyl Tb0eq anr))))
		(theorem F sxeNat1 ((X N class) (h #"sx_isNat X /\ natv X = N")) #"sx_isNat (sx_B1 X) /\ natv (sx_B1 X) = Tb1 N"
			'(ax_mp h @ iand (Lsyl sx_isNat_B1 anl) (mEqTrd (Lsyl natv_B1 anl) (Lsyl Tb1eq anr))))
		(define (num k)
			(cond
				((= k 0) 'sxeNatZ)
				((= (modulo k 2) 1) (list 'sxeNat1 (num (quotient k 2))))
				(else (list 'sxeNat0 (num (quotient k 2)) (ne (quotient k 2) 0)))))
		(theorem F sxeNat97 () #"sx_isNat (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))) /\ natv (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))) = sxt_a"
			(num 97))
		(theorem F sxeLetterA () #"sxt_letter sxt_a"
			(let ((in (λ (a b) `(mpbir (ax_mp ,(suc b) ordLtCongR) ,(lt a (+ b 1))))))
				`(ax_mp (ax_mp tru (iand (La1i ,(in 97 97)) (La1i ,(in 97 122)))) (Lsyl orl orl))))

		# The texts
		(define (text cs) (if (null? cs) 'sxeSeq0 (list 'sxeSeqS (n (car cs)) (text (cdr cs)))))
		(define (tset cs) (list 'sxeSet (text cs)))
		(define nil '(ax_mp sx_dNil_set Lid))
		(define (cell a d) `(ax_mp ,d (ax_mp ,a sx_dPair_set)))
		(define a-set '(ax_mp (ax_mp (ax_mp sxeNat97 anl) sx_indSet) sx_dName_set))
		(theorem F pub sxe_empty () #"sxt_text bytes_empty sx_dNil" '(sxeNone sxeSeq0))
		(theorem F pub sxe_unit () #"sxt_text (seq_cons sxt_open (seq_cons sxt_close bytes_empty)) (sx_dPair sx_dNil sx_dNil)"
			`(sxeList ,(tset '(41)) ,(tset '(40 41)) ,nil ,(tset '()) ,nil ,(tset '()) ,(cell nil nil) (sxeNone ,(text '(41))) sxe_empty))
		(theorem F pub sxe_list ()
			#"sxt_text (seq_cons sxt_open (seq_cons sxt_a (seq_cons sxt_close (seq_cons sxt_hash bytes_empty)))) (sx_dPair (sx_dPair (sx_dName (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z)))))))) sx_dNil) sx_dNil)"
			`(sxeList ,(tset '(97 41 35)) ,(tset '(40 97 41 35)) ,(cell a-set nil) ,(tset '(35)) ,nil ,(tset '())
				,(cell (cell a-set nil) nil)
				(sxeAtomIn ,(tset '(97 41 35)) ,a-set ,(tset '(41 35)) ,nil ,(tset '(41 35)) ,(cell a-set nil) (sxeNone ,(text '(41 35)))
					(sxeAtomName ,(n 97) ,(tset '(41 35)) ,(n 97) (ax_mp (ax_mp sxeNat97 anl) sx_indSet) sxeLetterA sxeNat97
						(!! sxeRunStop c k ,(n 256) ,(n 97) ,(tset '(41 35)) (!! sxeStop c k ,(text '(35))))))
				(sxeComment ,(tset '()) ,(tset '(35)) ,(tset '()) ,nil ,(tset '()) sxe_empty sxeNoteEnd)))

		# `)` is no text: no rule has it as the start of a text that is read to its end
		(theorem F sxeIsSet ((bound y set) (A class)) #"y = A -> xSet A" '(!! iex y))
		(theorem F sxeFstSet ((A B C D class) (hc #"xSet C")) #"xSet A -> pr A B = pr C D -> A = C"
			'(exp @ !! opsUse b anl @ mEqTrd (opsSym anr) (Lsyl (xFst xSetS hc) (mEqTrd (Lsyl xEq1 anr) anlr))))
		(theorem F sxeFstNone ((A B C D class) (hc #"xSet C")) #"~ xSet A -> pr A B = pr C D -> A = C"
			(lets ((none (λ (x d member) `(sylc absurd (Lsyl (!! xInNe ,x) (Lsyl (bi2i mMember) ,member)) (Lsyl mZeroBridge ,(at d 1)))))
					(empty `(Lsyl (bi2i (!! xMemC y)) @ orld @ !! iald y @ ibid (exp ,(none 'y 3 'anr)) (exp @ sylc absurd ,(fst (up 3)) (Lsyl sxeIsSet anr))))
					(one `(Lmpd (Lsyl (bi1i (!! xMemC y)) (mpbid (Lsyl (!! eal e) ,(snd (up 2))) ,empty)) (eord
						(exp @ mpbird (Lsyl (!! xSingleC y) anr) ,(at 3 2)) (exp @ mpbird (Lsyl (!! xDoubleC y) anr) (orld ,(at 3 2)))))))
				`(exp @ !! opsUse e (La1i emptySet) @ !! opsUse c (La1i hc) ,(none 'c 2 one))))
		(theorem F sxeFst ((A B C D class) (hc #"xSet C")) #"pr A B = pr C D -> A = C" '(cases (sxeFstSet hc) (sxeFstNone hc)))
		(define close '(sxeHead sxeSeq0))
		(theorem F sxeCloseIs ((X K class) (Q wff) (hx #"xSet X") (h #"~ X = sxt_close")) #"seq_cons X K = seq_cons sxt_close bytes_empty -> Q"
			`(!! opsUse c (La1i hx) @ sylc absurd (La1i h) @ mEqTrd (opsSym anr) (Lsyl ,close (mEqTrd (Lsyl seq_consCongX anr) anl))))
		(theorem F sxeCloseAtom ((K X J class) (Q wff)) #"sxt_atom K X J -> K = seq_cons sxt_close bytes_empty -> Q"
			(let ((e (tr2 (fst 'anr) 'anl)))
				`(Lsyl
					,(el-ex '(c1 k1 n1 x1)
						`(Lsyl (eori (eori ,(leaf `(sylc sxeCloseLetter ,(fst (snd 'anr)) (Lsyl ,close ,e)))
								,(leaf `(sylc sxeCloseDecimal ,(fst (snd 'anr)) (Lsyl ,close ,e))))
							,(leaf `(Lsyl (sxeCloseIs ,(n 35) ,(ne 35 41)) ,e))) anr))
					(bi1i ,atom-at))))
		(theorem F sxeCloseBlank ((C class) (Q wff)) #"C = sxt_tab \/ (C = sxt_space \/ sxt_lineEnd C) -> C = sxt_close -> Q"
			(let ((is (λ (b) (leaf (not= 41 b 'anl 'anr)))))
				`(eori ,(is 9) (eori ,(is 32) (eori ,(is 10) ,(is 13))))))
		(theorem F sxeCloseMark ((C W class) (Q wff)) #"sxt_mark C W -> C = sxt_close -> Q"
			(let ((is (λ (b) (leaf (not= 41 b 'anl (fst 'anr))))))
				`(eori ,(is 39) (eori ,(is 44) ,(is 96)))))
		(theorem F sxeCloseStep ((bound x i z set) (d y set) (Q wff))
			#"iterEdge i y sxt_datumsRule -> y = pr (seq_cons sxt_close bytes_empty) (pr d bytes_empty) -> Q"
			# the context of a case is y = <`)`, ..> and the case, where P proves y = <X, ..>: that X = `)`
			(let ((start (λ (p) `(Lsyl (sxeFst ,(tset '(41))) ,(tr2 p 'anl)))))
				`(Lsyl
					(eori (eori (eori (eori (eori
						,(el-ex '(i1) (leaf
							`(sylc absurd (La1i (sxeConsNe ,(n 41))) (mEqTrd (opsSym ,(start (snd 'anr)))
								,(snd (list 'xInjD '(ax_mp sx_dNil_set Lid) 'xSetS 'xSetS (tset '())
									(snd (list 'xInjD 'xSetS (list 'xSetP nil 'xSetS) (tset '(41)) (list 'xSetP 'xSetS (tset '())) (tr2 (snd 'anr) 'anl)))))))))
						,(el-ex '(c1 i1 d1 j1) (leaf `(sylc sxeCloseBlank ,(snd (fst 'anr)) (Lsyl ,close ,(start (snd 'anr)))))))
						,(el-ex '(k1 i1 d1 j1) (leaf `(Lsyl (sxeCloseIs ,(n 35) ,(ne 35 41)) ,(start (snd 'anr))))))
						,(el-ex '(k1 x1 i1 d1 j1) (leaf `(sylc sxeCloseAtom ,(snd (fst 'anr)) ,(start (snd 'anr))))))
						,(el-ex '(k1 e1 i1 d1 j1) (leaf `(Lsyl (sxeCloseIs ,(n 40) ,(ne 40 41)) ,(start (snd 'anr))))))
						,(el-ex '(c1 x1 i1 e1 d1 j1) (leaf `(sylc sxeCloseMark ,(snd (fst 'anr)) (Lsyl ,close ,(start (snd 'anr)))))))
					(bi1i ,datums-at))))
		(theorem F sxeCloseInd ((d set) (bound x set) (X class))
			#"sx_ind sxt_datumsRule X -> X e. {x | ~ x = pr (seq_cons sxt_close bytes_empty) (pr d bytes_empty)}"
			'(!! sx_indInd2 i y z @ La1i @ Lsyl (bi2i (!! mBeta x @ noteqd @ Lsyl Teqeq1 (bi2i mSetEq))) @ Lsyl inot @ !! sxeCloseStep x i z))
		(theorem F pub sxe_close ((d set)) #"~ sxt_text (seq_cons sxt_close bytes_empty) d"
			`(ax_mp (sylc absurd (Lsyl (!! sx_abE x w (noteqd Teqeq1)) (!! sxeCloseInd x)) (La1i mEqId)) inot))))


