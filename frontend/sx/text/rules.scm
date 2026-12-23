# The relations of grammar.mm0: an edge of each rule, the congruences, and each rule as a theorem. `G` is any context
(define-library (frontend sx text rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend sx text grammar) F) frontend/sx/text/grammar:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/rules"))
		(import-unit F frontend/sx/text/grammar:F)
		(import-unit F logic/word/lia:F)

		(theorem F sxrElC ((A B C class)) #"A = B -> (C e. A <-> C e. B)"
			'(ibid xElR (Lsyl xElR (opsSym Lid))))
		(theorem F sxrMem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i"
			`(Lsyl (bi2i (!! df_clel u)) (! put u x _ _ @ Lcom12 @ exp @ Lmpd ,(eqs 'anr) @ exp
				(iand (mEqTrd anr ,(fst (up 2))) (mpbird (Lsyl xClel ,(at 2 1)) (Lsyl (bi2i mMember) ,(snd (up 2))))))))
		(theorem F sxrEqC ((A B C D class)) #"A = C -> B = D -> (A = B <-> C = D)" '(exp @ bitrd (Lsyl Teqeq1 anl) (Lsyl Teqeq2 anr)))
		(theorem F sxrLtAsym ((A B class) (hb #"pNat B") (h #"paLT B A")) #"~ paLT A B"
			'(mt (ax_mp h (ax_mp hb ordTrans)) (ordIrrefl hb)))
		(theorem F sxrPut ((G wff) (bound x set) (A class) (P (wff x)) (ha #"G -> xSet A") (h #"G /\ x = A -> P")) #"G -> E. x P"
			'(Lmpd ha @ !! eximd x @ exp h))
		(theorem F sxrSetC ((A B class)) #"A = B -> (xSet A <-> xSet B)" '(!! exeqd a Teqeq2))
		(theorem F sxrSetP ((A B class)) #"xSet A -> xSet B -> xSet (pr A B)"
			`(exp @ !! opsUse a anl @ !! opsUse b ,(at 2 1) @ mpbid (Lsyl sxrSetC ,(pair (at 2 1) (at 2 2))) (La1i (xSetP xSetS xSetS))))

		# Of equal pairs the 1st components are equal if 1 of them is a set, as `pr A B` has an empty element where A is none
		(theorem F sxrIsSet ((bound y set) (A class)) #"y = A -> xSet A" '(!! iex y))
		(theorem F sxrFstSet ((A B D class) (c set)) #"xSet A -> pr A B = pr c D -> A = c"
			'(exp @ !! opsUse b anl @ mEqTrd (opsSym anr) (Lsyl (xFst xSetS xSetS) (mEqTrd (Lsyl xEq1 anr) anlr))))
		(theorem F sxrFstNone ((A B D class) (c set)) #"~ xSet A -> pr A B = pr c D -> A = c"
			(lets ((none (λ (x d member) `(sylc absurd (Lsyl (!! xInNe ,x) (Lsyl (bi2i mMember) ,member)) (Lsyl mZeroBridge ,(at d 1)))))
					(empty `(Lsyl (bi2i (!! xMemC y)) @ orld @ !! iald y @ ibid (exp ,(none 'y 3 'anr)) (exp @ sylc absurd ,(fst (up 3)) (Lsyl sxrIsSet anr))))
					(one `(Lmpd (Lsyl (bi1i (!! xMemC y)) (mpbid (Lsyl (!! eal e) ,(snd (up 2))) ,empty)) (eord
						(exp @ mpbird (Lsyl (!! xSingleC y) anr) ,(at 3 2)) (exp @ mpbird (Lsyl (!! xDoubleC y) anr) (orld ,(at 3 2)))))))
				`(exp @ !! opsUse e (La1i emptySet) @ !! opsUse z (La1i xSetS) ,(none 'z 2 one))))
		(theorem F sxrFst ((A B C D class)) #"xSet C -> pr A B = pr C D -> A = C"
			`(exp @ !! opsUse c anl @ mEqTrd
				(Lsyl (cases sxrFstSet sxrFstNone) (mEqTrd ,(snd 'anl) (Lsyl xEq1 (opsSym anr)))) anr))
		(theorem F sxrInj ((G wff) (A B C D class) (hc #"G -> xSet C") (hb #"G -> xSet B") (hd #"G -> xSet D") (e #"G -> pr A B = pr C D"))
			#"G -> A = C /\ B = D"
			`(iand (sylc sxrFst hc e)
				,(gets 0 '((c hc) (b hb) (d hd))
					`(mEqTrd ,(sym (at 3 2)) (mEqTrd
						,(snd `(xInjD xSetS xSetS xSetS xSetS (mEqTrd ,(pair (at 3 1) (at 3 2)) (mEqTrd
							(Lsyl xEq1 ,(sym `(Lsyl (sylc sxrFst hc e) ,(up 3)))) ,(to `(Lsyl e ,(up 3)) (pair (at 3 1) (at 3 3)))))))
						,(at 3 3))))))

		# -- Sequences

		(def F local sxrSeq ((S class) (dummy n set)) wff #"E. n seq_of S n seq_univ")
		(theorem F sxrSeqC ((S T class)) #"S = T -> (sxrSeq S <-> sxrSeq T)" '(!! exeqd n seq_ofCong))
		(theorem F sxrSeqN ((S N M V class)) #"N = M -> (seq_of S N V <-> seq_of S M V)"
			(with-dummies (t c)
				(let ((wb '(aneq2d @ !! exeqd p @ aneq2d Teqeq2)))
					`(aneqd (aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d ,wb)) (!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d ,wb))
						biidd))))
		(theorem F sxrSeqI ((S N class)) #"seq_of S N seq_univ -> sxrSeq S"
			'(!! opsUseNat m seq_nat @ Lsyl (!! iex m) (mpbird (Lsyl sxrSeqN (Lsyl anr anr)) anl)))
		(theorem F sxrSeq0 () #"sxrSeq bytes_empty" '(ax_mp seq_emptySeq sxrSeqI))
		(theorem F sxrSeqCons ((X S class)) #"xSet X -> sxrSeq S -> sxrSeq (seq_cons X S)"
			'(exp @ !! opsUse x anl @ !! opsUse n (Lsyl anr anl) @ Lsyl sxrSeqI @ mpbid (Lsyl seq_ofCong (Lsyl seq_consCongX (Lsyl anr anl)))
				(sylc seq_consSeq anr (La1i seq_univAt))))
		(theorem F sxrSeqSet ((S class)) #"sxrSeq S -> xSet S" '(!! eex n (!! seq_materialize s)))
		(theorem F sxrSetCons ((X S class)) #"xSet X -> sxrSeq S -> xSet (seq_cons X S)"
			'(exp @ Lsyl sxrSeqSet @ sylc sxrSeqCons anl anr))
		# The 1st octet is that of the sequence, whatever is behind it
		(theorem F sxrHead ((c set) (K S X class)) #"sxrSeq S -> seq_cons c K = seq_cons X S -> c = X"
			`(exp @ !! opsUse n anl @ !! opsUse e (La1i emptySet) @ mpbid
				(sylc seq_consHead ,(at 2 1) (Lsyl mZeroBridge anr))
				(mpbid (Lsyl seq_edgeCong ,(snd (up 2))) @ Lsyl bytes_catL @ Lsyl (bi2i bytes_oneAt) @ iand (Lsyl mZeroBridge anr) ,refl)))
		(theorem F sxrConsNe ((X S class) (h #"xSet X")) #"~ seq_cons X S = bytes_empty"
			`(ax_mp tru @ !! opsUse x (La1i h) @ !! opsUse e (La1i emptySet) @ mtd (La1i bytes_emptyAt) @ exp @ mpbid
				(Lsyl seq_edgeCong anr) @ Lsyl bytes_catL @ Lsyl (bi2i bytes_oneAt) @ iand (Lsyl mZeroBridge ,(at 3 2)) ,(at 3 1)))

		# -- The edges

		(define in `(Lsyl sxrElC ,(eqs 'anl)))
		(define eqy `(Lsyl Teqeq1 ,(eqs 'anr)))
		(define (one names) (all names `(aneqd (aneq1d ,in) ,eqy)))
		(theorem F sxrRunAt ((bound b n m c v i j k set) (r y set))
			#"iterEdge r y sxt_runRule <-> (E. b E. n E. i (~ E. c E. k (i = seq_cons c k /\ sxt_inner c) /\ y = pr i (pr (pr b n) (pr n i))) \/ E. b E. n E. c E. v E. i E. m E. j ((pr i (pr (pr b (pAdd (pMul b n) v)) (pr m j)) e. r /\ sxt_digit b c v) /\ y = pr (seq_cons c i) (pr (pr b n) (pr m j))))"
			`(!! relationAt r1 y1 @ exp @ oreqd ,(all '(b n i) `(aneq2d ,eqy)) ,(one '(b n c v i m j))))
		(theorem F sxrNoteAt ((bound c i j set) (r y set))
			#"iterEdge r y sxt_noteRule <-> (y = pr bytes_empty bytes_empty \/ E. c E. i (sxt_lineEnd c /\ y = pr (seq_cons c i) i) \/ E. c E. i E. j ((pr i j e. r /\ ~ sxt_lineEnd c) /\ y = pr (seq_cons c i) j))"
			`(!! relationAt r1 y1 @ exp @ oreqd (oreqd ,eqy ,(all '(c i) `(aneq2d ,eqy))) ,(one '(c i j))))
		(theorem F sxrDatumsAt ((bound c d e i j k n x set) (r y set))
			#"iterEdge r y sxt_datumsRule <-> (E. i (E. n seq_of i n seq_univ /\ y = pr i (pr sx_dNil i)) \/ E. c E. i E. d E. j ((pr i (pr d j) e. r /\ (c = sxt_tab \/ (c = sxt_space \/ sxt_lineEnd c))) /\ y = pr (seq_cons c i) (pr d j)) \/ E. k E. i E. d E. j ((pr i (pr d j) e. r /\ sxt_note k i) /\ y = pr (seq_cons sxt_hash k) (pr d j)) \/ E. k E. x E. i E. d E. j ((pr i (pr d j) e. r /\ sxt_atom k x i) /\ y = pr k (pr (sx_dPair x d) j)) \/ E. k E. e E. i E. d E. j ((pr k (pr e (seq_cons sxt_close i)) e. r /\ pr i (pr d j) e. r) /\ y = pr (seq_cons sxt_open k) (pr (sx_dPair e d) j)) \/ E. c E. x E. i E. e E. d E. j ((pr i (pr (sx_dPair e d) j) e. r /\ sxt_mark c x) /\ y = pr (seq_cons c i) (pr (sx_dPair (sx_dPair x (sx_dPair e sx_dNil)) d) j)))"
			`(!! relationAt r1 y1 @ exp @
				oreqd (oreqd (oreqd (oreqd (oreqd ,(all '(i) `(aneq2d ,eqy)) ,(one '(c i d j))) ,(one '(k i d j))) ,(one '(k x i d j)))
					,(all '(k e i d j) `(aneqd (aneqd ,in ,in) ,eqy))) ,(one '(c x i e d j))))
		(theorem F sxrAtomAt ((bound c v k n x set) (I X J class))
			#"sxt_atom I X J <-> E. c E. k E. n E. x ((sx_isNat x /\ natv x = n) /\ ((I = seq_cons c k /\ (sxt_letter c /\ (sxt_run u100 c k n J /\ X = sx_dName x))) \/ (I = seq_cons c k /\ (sxt_decimal c /\ (E. v (sxt_digit (Tb0 (Tb1 (Tb0 u1))) c v /\ sxt_run (Tb0 (Tb1 (Tb0 u1))) v k n J) /\ X = sx_dNumber x))) \/ (I = seq_cons sxt_hash (seq_cons sxt_x (seq_cons c k)) /\ (E. v (sxt_digit u10 c v /\ sxt_run u10 v k n J) /\ X = sx_dNumber x))))"
			'biid)

		# -- Congruences

		(define from '(aneqd (Lsyl ordLtCongR Tsuceq) word_ltCongL))
		(theorem F sxrLetterC ((C D class)) #"C = D -> (sxt_letter C <-> sxt_letter D)" `(oreqd (oreqd ,from ,from) Teqeq1))
		(theorem F sxrDecimalC ((C D class)) #"C = D -> (sxt_decimal C <-> sxt_decimal D)" from)
		(theorem F sxrInnerC ((C D class)) #"C = D -> (sxt_inner C <-> sxt_inner D)"
			'(oreqd (oreqd sxrLetterC sxrDecimalC) (oreqd (oreqd Teqeq1 Teqeq1) (oreqd Teqeq1 (oreqd Teqeq1 Teqeq1)))))
		(theorem F sxrDigitC ((B C V A D W class)) #"(B = A /\ C = D) /\ V = W -> (sxt_digit B C V <-> sxt_digit A D W)"
			(lets ((b '(Lsyl Teqeq1 anll)) (range `(Lsyl ,from anlr)) (up (λ (k) `(aneqd ,range (sylc sxrEqC (Lsyl Taddeq1 anlr) (Lsyl Taddeq1 anr))))))
				`(oreqd (oreqd (aneqd ,b (aneqd (Lsyl sxrInnerC anlr) (sylc sxrEqC anr anlr)))
						(aneqd (oreqd ,b ,b) (aneqd ,range (sylc sxrEqC anlr (Lsyl Taddeq1 anr)))))
					(aneqd ,b (oreqd ,(up 0) ,(up 1))))))
		(theorem F sxrLineEndC ((C D class)) #"C = D -> (sxt_lineEnd C <-> sxt_lineEnd D)" '(oreqd Teqeq1 Teqeq1))
		(theorem F sxrBlankC ((C D class))
			#"C = D -> ((C = sxt_tab \/ (C = sxt_space \/ sxt_lineEnd C)) <-> (D = sxt_tab \/ (D = sxt_space \/ sxt_lineEnd D)))"
			'(oreqd Teqeq1 (oreqd Teqeq1 sxrLineEndC)))
		(theorem F sxrNoteC ((I J K L class)) #"I = K /\ J = L -> (sxt_note I J <-> sxt_note K L)"
			'(aneqd (Lsyl sx_indCong (sylc xPairEq anl anr)) (!! aleqd c @ !! aleqd k @ imeq1d @ Lsyl Teqeq1 anl)))
		(theorem F sxrAtomC ((I X J K Y L class)) #"(I = K /\ X = Y) /\ J = L -> (sxt_atom I X J <-> sxt_atom K Y L)"
			(lets ((i '(Lsyl Teqeq1 anll)) (x '(Lsyl Teqeq1 anlr)) (run `(Lsyl sx_indCong ,(pair* refl refl refl 'anr)))
					(num `(aneqd (!! exeqd v (aneq2d ,run)) ,x)))
				(all '(c k n x)
					`(aneq2d (oreqd (oreqd (aneqd ,i (aneq2d (aneqd ,run ,x))) (aneqd ,i (aneq2d ,num))) (aneqd ,i ,num))))))
		(theorem F sxrMarkC ((C W D X class)) #"C = D /\ W = X -> (sxt_mark C W <-> sxt_mark D X)"
			(let ((m `(aneqd (Lsyl Teqeq1 anl) (Lsyl sxrAtomC (iand (iand ,refl anr) ,refl)))))
				`(oreqd ,m (oreqd ,m ,m))))
		(theorem F sxrNatC ((X Y class)) #"X = Y -> (sx_isNat X <-> sx_isNat Y)" 'sx_indCong)

		# -- The rules as theorems. Rule I of the N at RULE, with the premises PREMS derived and the conclusion a set by SET.
		# BODY proves its conditions from: of a bound name, that it is its class; of the premise K and an equation of it, that it
		# is there; of an equation, that of the conclusion; and a proof from G in this context
		(define (intro i n rule prems set names body)
			(lets ((p (length prems)) (b (+ p p 1)) (d (+ b (length names)))
					(place (λ (x) (let loop ((ns names) (k (+ b 1))) (if (eq? x (caar ns)) (at d k) (loop (cdr ns) (+ k 1))))))
					(mem (λ (k e) `(sylc xElL ,e (Lsyl sxrMem (iand ,(at d k) ,(at d (+ p (+ k 1))))))))
					(exps (λ (k x) (fold (λ (x _) (list 'exp x)) x (iota 0 1 k))))
					(proof
						(exps (+ p 1) `(!! iald i ,(exps p
							(gets b names `(Lsyl (bi2i ,rule) ,(nth-or i n
								(ex (map car names) (body place mem (λ (e) (to (at d (+ p 1)) e)) (λ (h) `(Lsyl ,h ,(up d)))))))))))))
				`(Lmpd ,set
					,(fold (λ (l h) (list 'Lmpd h l))
						(append (cdr (assv p '((0 !! sx_indI0c y) (1 !! sx_indI1c x y) (2 !! sx_indI2c x z y)))) (list proof))
						prems))))
		(define (cons-of c k) `(mEqTrd (Lsyl seq_consCongX ,c) (Lsyl seq_consCong ,k)))
		(define seq-set '(Lsyl sxrSeqSet hi))
		(define (tuple . xs) (let ((r (reverse xs))) (fold (λ (t x) `(sylc sxrSetP ,x ,t)) (car r) (cdr r))))

		(define run-at '(!! sxrRunAt b1 n1 m1 c1 v1 i1 j1 k1))
		(theorem F sxrStop ((G wff) (bound c k set) (B N I class) (hb #"G -> xSet B") (hn #"G -> xSet N") (hi #"G -> sxrSeq I")
				(h #"G -> ~ E. c E. k (I = seq_cons c k /\ sxt_inner c)"))
			#"G -> sxt_run B N I N I"
			(intro 0 2 '(!! sxrRunAt b1 n1 m1 c v1 i1 j1 k) '() (tuple seq-set (tuple 'hb 'hn) 'hn seq-set) `((b1 hb) (n1 hn) (i1 ,seq-set))
				(λ (is mem y g)
					`(iand (mpbird (Lsyl (noteqd @ !! exeqd c @ !! exeqd k @ aneq1d Teqeq1) ,(is 'i1)) ,(g 'h))
						,(y (pair* (is 'i1) (pair (is 'b1) (is 'n1)) (is 'n1) (is 'i1)))))))
		(theorem F sxrMore ((G wff) (B N C V L I M J class) (hb #"G -> xSet B") (hn #"G -> xSet N") (hc #"G -> xSet C") (hv #"G -> xSet V")
				(hi #"G -> sxrSeq I") (hm #"G -> xSet M") (hj #"G -> xSet J") (e #"G -> pAdd (pMul B N) V = L") (t #"G -> sxt_digit B C V")
				(h #"G -> sxt_run B L I M J"))
			#"G -> sxt_run B N (seq_cons C I) M J"
			(intro 1 2 run-at '(h) (tuple '(sylc sxrSetCons hc hi) (tuple 'hb 'hn) 'hm 'hj)
				`((b1 hb) (n1 hn) (c1 hc) (v1 hv) (i1 ,seq-set) (m1 hm) (j1 hj))
				(λ (is mem y g)
					`(iand
						(iand
							,(mem 1
								(pair* (sym (is 'i1))
									(pair (sym (is 'b1)) (sym `(mEqTrd (sylc pAddEq (sylc pMulEq ,(is 'b1) ,(is 'n1)) ,(is 'v1)) ,(g 'e))))
									(sym (is 'm1)) (sym (is 'j1))))
							(mpbird (Lsyl sxrDigitC (iand (iand ,(is 'b1) ,(is 'c1)) ,(is 'v1))) ,(g 't)))
						,(y (pair* (cons-of (is 'c1) (is 'i1)) (pair (is 'b1) (is 'n1)) (is 'm1) (is 'j1)))))))

		(define note-at '(!! sxrNoteAt c1 i1 j1))
		(theorem F sxrNote0 () #"sx_ind sxt_noteRule (pr bytes_empty bytes_empty)"
			`(ax_mp tru ,(intro 0 3 note-at '() '(La1i (ax_mp (ax_mp sxrSeq0 sxrSeqSet) (ax_mp (ax_mp sxrSeq0 sxrSeqSet) sxrSetP))) '()
				(λ (is mem y g) (y refl)))))
		(theorem F sxrNoteLine ((G wff) (C I class) (hc #"G -> xSet C") (hi #"G -> sxrSeq I") (t #"G -> sxt_lineEnd C"))
			#"G -> sx_ind sxt_noteRule (pr (seq_cons C I) I)"
			(intro 1 3 note-at '() (tuple '(sylc sxrSetCons hc hi) seq-set) `((c1 hc) (i1 ,seq-set))
				(λ (is mem y g) `(iand (mpbird (Lsyl sxrLineEndC ,(is 'c1)) ,(g 't)) ,(y (pair (cons-of (is 'c1) (is 'i1)) (is 'i1)))))))
		(theorem F sxrNoteMore ((G wff) (C I J class) (hc #"G -> xSet C") (hi #"G -> sxrSeq I") (hj #"G -> xSet J") (t #"G -> ~ sxt_lineEnd C")
				(h #"G -> sx_ind sxt_noteRule (pr I J)"))
			#"G -> sx_ind sxt_noteRule (pr (seq_cons C I) J)"
			(intro 2 3 note-at '(h) (tuple '(sylc sxrSetCons hc hi) 'hj) `((c1 hc) (i1 ,seq-set) (j1 hj))
				(λ (is mem y g)
					`(iand (iand ,(mem 1 (pair (sym (is 'i1)) (sym (is 'j1)))) (mpbird (Lsyl (noteqd sxrLineEndC) ,(is 'c1)) ,(g 't)))
						,(y (pair (cons-of (is 'c1) (is 'i1)) (is 'j1)))))))
		(theorem F sxrNoteEmpty () #"sxt_note bytes_empty bytes_empty"
			'(ax_mp tru @ iand (La1i sxrNote0) (La1i (!! ax_gen c @ !! ax_gen k @ sylc absurd (La1i (sxrConsNe xSetS)) Teqcom))))
		(theorem F sxrNoteStart ((G wff) (C I J class) (hi #"G -> sxrSeq I") (t #"G -> (C = sxt_space \/ sxt_lineEnd C)")
				(h #"G -> sx_ind sxt_noteRule (pr (seq_cons C I) J)"))
			#"G -> sxt_note (seq_cons C I) J"
			`(iand h (!! iald c @ !! iald k @ exp @ mpbird
				(Lsyl (oreqd Teqeq1 sxrLineEndC) (sylc sxrHead (Lsyl hi anl) (opsSym anr))) (Lsyl t anl))))

		(define atom-at '(!! sxrAtomAt c1 v1 k1 n1 x1))
		# the atom rule I, from the proof BODY of what it asks of the octet and the run
		(define (atom-rule i text body name)
			(lets ((names '((c1 hc) (k1 hk) (n1 hn) (x1 hx))) (is (λ (k) (at 4 k))) (g (λ (h) `(Lsyl ,h ,(up 4))))
					(run (λ (n) `(mpbird (Lsyl sx_indCong ,(pair* (is 2) (pair refl n) (is 3) refl)) ,(g 'r)))))
				(gets 0 names
					`(Lsyl (bi2i ,atom-at) ,(ex (map car names)
						`(iand (mpbird (aneqd (Lsyl sxrNatC ,(is 4)) (sylc sxrEqC (Lsyl natvEq ,(is 4)) ,(is 3))) ,(g 'w))
							,(nth-or i 3 `(iand ,(sym (text (cons-of (is 1) (is 2)))) ,(body is g run (sym `(Lsyl ,name ,(is 4))))))))))))
		(theorem F sxrAtomName ((G wff) (C K N X J class) (hc #"G -> xSet C") (hk #"G -> xSet K") (hn #"G -> xSet N") (hx #"G -> xSet X")
				(t #"G -> sxt_letter C") (w #"G -> sx_isNat X /\ natv X = N") (r #"G -> sxt_run u100 C K N J"))
			#"G -> sxt_atom (seq_cons C K) (sx_dName X) J"
			(atom-rule 0 (λ (e) e) (λ (is g run x) `(iand (mpbird (Lsyl sxrLetterC ,(is 1)) ,(g 't)) (iand ,(run (is 1)) ,x))) 'sx_dName_eq))
		# the value V of the 1st digit is a further witness
		(define (value is g run)
			(let ((is (λ (k) `(Lsyl ,(is k) anl))) (g2 (λ (h) `(Lsyl ,(g h) anl))))
				`(!! sxrPut v1 ,(g 'hv) (iand
					(mpbird (Lsyl sxrDigitC (iand (iand ,refl ,(is 1)) anr)) ,(g2 't))
					(mpbird (Lsyl sx_indCong ,(pair* (is 2) (pair refl 'anr) (is 3) refl)) ,(g2 'r))))))
		(theorem F sxrAtomDecimal ((G wff) (C K V N X J class) (hc #"G -> xSet C") (hk #"G -> xSet K") (hv #"G -> xSet V") (hn #"G -> xSet N")
				(hx #"G -> xSet X") (t #"G -> sxt_digit (Tb0 (Tb1 (Tb0 u1))) C V") (l #"G -> sxt_decimal C")
				(w #"G -> sx_isNat X /\ natv X = N") (r #"G -> sxt_run (Tb0 (Tb1 (Tb0 u1))) V K N J"))
			#"G -> sxt_atom (seq_cons C K) (sx_dNumber X) J"
			(atom-rule 1 (λ (e) e) (λ (is g run x) `(iand (mpbird (Lsyl sxrDecimalC ,(is 1)) ,(g 'l)) (iand ,(value is g run) ,x))) 'sx_dNumber_eq))
		(theorem F sxrAtomHex ((G wff) (C K V N X J class) (hc #"G -> xSet C") (hk #"G -> xSet K") (hv #"G -> xSet V") (hn #"G -> xSet N")
				(hx #"G -> xSet X") (t #"G -> sxt_digit u10 C V") (w #"G -> sx_isNat X /\ natv X = N") (r #"G -> sxt_run u10 V K N J"))
			#"G -> sxt_atom (seq_cons sxt_hash (seq_cons sxt_x (seq_cons C K))) (sx_dNumber X) J"
			(atom-rule 2 (λ (e) `(Lsyl seq_consCong (Lsyl seq_consCong ,e))) (λ (is g run x) `(iand ,(value is g run) ,x)) 'sx_dNumber_eq))

		(define datums-at '(!! sxrDatumsAt c1 d1 e1 i1 j1 k1 n1 x1))
		(define nil-set '(La1i (ax_mp sx_dNil_set Lid)))
		(define (cell a d) `(sylc sx_dPair_set ,a ,d))
		(theorem F sxrNone ((G wff) (I class) (hi #"G -> sxrSeq I")) #"G -> sxt_datums I sx_dNil I"
			(intro 0 6 datums-at '() (tuple seq-set nil-set seq-set) `((i1 ,seq-set))
				(λ (is mem y g) `(iand (mpbird (Lsyl sxrSeqC ,(is 'i1)) ,(g 'hi)) ,(y (pair* (is 'i1) refl (is 'i1)))))))
		(theorem F sxrBlank ((G wff) (C I D J class) (hc #"G -> xSet C") (hi #"G -> sxrSeq I") (hd #"G -> xSet D") (hj #"G -> xSet J")
				(t #"G -> (C = sxt_tab \/ (C = sxt_space \/ sxt_lineEnd C))") (h #"G -> sxt_datums I D J"))
			#"G -> sxt_datums (seq_cons C I) D J"
			(intro 1 6 datums-at '(h) (tuple '(sylc sxrSetCons hc hi) 'hd 'hj) `((c1 hc) (i1 ,seq-set) (d1 hd) (j1 hj))
				(λ (is mem y g)
					`(iand (iand ,(mem 1 (pair* (sym (is 'i1)) (sym (is 'd1)) (sym (is 'j1)))) (mpbird (Lsyl sxrBlankC ,(is 'c1)) ,(g 't)))
						,(y (pair* (cons-of (is 'c1) (is 'i1)) (is 'd1) (is 'j1)))))))
		(define hash-set `(La1i ,(num-set 35)))
		(theorem F sxrComment ((G wff) (K I D J class) (hk #"G -> sxrSeq K") (hi #"G -> xSet I") (hd #"G -> xSet D") (hj #"G -> xSet J")
				(t #"G -> sxt_note K I") (h #"G -> sxt_datums I D J"))
			#"G -> sxt_datums (seq_cons sxt_hash K) D J"
			(intro 2 6 datums-at '(h) (tuple `(sylc sxrSetCons ,hash-set hk) 'hd 'hj) '((k1 (Lsyl sxrSeqSet hk)) (i1 hi) (d1 hd) (j1 hj))
				(λ (is mem y g)
					`(iand (iand ,(mem 1 (pair* (sym (is 'i1)) (sym (is 'd1)) (sym (is 'j1))))
							(mpbird (Lsyl sxrNoteC (iand ,(is 'k1) ,(is 'i1))) ,(g 't)))
						,(y (pair* `(Lsyl seq_consCong ,(is 'k1)) (is 'd1) (is 'j1)))))))
		(theorem F sxrAtom ((G wff) (K X I D J class) (hk #"G -> xSet K") (hx #"G -> xSet X") (hi #"G -> xSet I") (hd #"G -> xSet D")
				(hj #"G -> xSet J") (t #"G -> sxt_atom K X I") (h #"G -> sxt_datums I D J"))
			#"G -> sxt_datums K (sx_dPair X D) J"
			(intro 3 6 datums-at '(h) (tuple 'hk (cell 'hx 'hd) 'hj) '((k1 hk) (x1 hx) (i1 hi) (d1 hd) (j1 hj))
				(λ (is mem y g)
					`(iand (iand ,(mem 1 (pair* (sym (is 'i1)) (sym (is 'd1)) (sym (is 'j1))))
							(mpbird (Lsyl sxrAtomC (iand (iand ,(is 'k1) ,(is 'x1)) ,(is 'i1))) ,(g 't)))
						,(y (pair* (is 'k1) `(sylc sx_dPair_eq ,(is 'x1) ,(is 'd1)) (is 'j1)))))))
		(theorem F sxrList ((G wff) (K E I D J class) (hk #"G -> sxrSeq K") (he #"G -> xSet E") (hi #"G -> xSet I") (hd #"G -> xSet D")
				(hj #"G -> xSet J") (t #"G -> sxt_datums K E (seq_cons sxt_close I)") (h #"G -> sxt_datums I D J"))
			#"G -> sxt_datums (seq_cons sxt_open K) (sx_dPair E D) J"
			(intro 4 6 datums-at '(t h) (tuple `(sylc sxrSetCons (La1i ,(num-set 40)) hk) (cell 'he 'hd) 'hj)
				'((k1 (Lsyl sxrSeqSet hk)) (e1 he) (i1 hi) (d1 hd) (j1 hj))
				(λ (is mem y g)
					`(iand
						(iand ,(mem 1 (pair* (sym (is 'k1)) (sym (is 'e1)) `(Lsyl seq_consCong ,(sym (is 'i1)))))
							,(mem 2 (pair* (sym (is 'i1)) (sym (is 'd1)) (sym (is 'j1)))))
						,(y (pair* `(Lsyl seq_consCong ,(is 'k1)) `(sylc sx_dPair_eq ,(is 'e1) ,(is 'd1)) (is 'j1)))))))
		(theorem F sxrMark ((G wff) (C W I E D J class) (hc #"G -> xSet C") (hw #"G -> xSet W") (hi #"G -> sxrSeq I") (he #"G -> xSet E")
				(hd #"G -> xSet D") (hj #"G -> xSet J") (t #"G -> sxt_mark C W") (h #"G -> sxt_datums I (sx_dPair E D) J"))
			#"G -> sxt_datums (seq_cons C I) (sx_dPair (sx_dPair W (sx_dPair E sx_dNil)) D) J"
			(intro 5 6 datums-at '(h) (tuple '(sylc sxrSetCons hc hi) (cell (cell 'hw (cell 'he nil-set)) 'hd) 'hj)
				`((c1 hc) (x1 hw) (i1 ,seq-set) (e1 he) (d1 hd) (j1 hj))
				(λ (is mem y g)
					(let ((dp (λ (a d) `(sylc sx_dPair_eq ,a ,d))))
						`(iand (iand ,(mem 1 (pair* (sym (is 'i1)) (dp (sym (is 'e1)) (sym (is 'd1))) (sym (is 'j1))))
								(mpbird (Lsyl sxrMarkC (iand ,(is 'c1) ,(is 'x1))) ,(g 't)))
							,(y (pair* (cons-of (is 'c1) (is 'i1)) (dp (dp (is 'x1) (dp (is 'e1) refl)) (is 'd1)) (is 'j1))))))))))
