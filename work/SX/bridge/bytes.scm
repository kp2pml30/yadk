# `(List Nat)` decoded to R1.2.1's byte strings: `bytes_cat` laws, lookup, injectivity, append, flattening tactics
(define-library (SX bridge bytes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX bridge bridge) sxb-isnat sxb-natv)
		(prefix (only (SX bridge bridge) F) SX/bridge/bridge:))
	(export F sxb-numv sxb-num-nat sxb-flat sxb-sx-chain sxb-sx-numv sxb-proj sxb-exps sxb-decl-value sxb-bridge sxb-lit-elem sxb-sx-list num-add)
	(begin
		(define F (unit "SX/bridge/bytes"))
		(import-unit F SX/bridge/bridge:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		# numerals: the value of a canonical `Tb0`/`Tb1` term over `mz` or `u1 u2 u4 u8`; `pNat` of the canonical term
		(define (sxb-numv t)
			(cond
				((equal? t '(mz)) 0)
				((and (pair? t) (eq? (car t) 'Tb0))
					(let ((v (sxb-numv (cadr t)))) (if (= v 0) (error "sxb-numv: Tb0 of zero:" t) (* 2 v))))
				((and (pair? t) (eq? (car t) 'Tb1)) (+ 1 (* 2 (sxb-numv (cadr t)))))
				((assoc t '(((u1) . 1) ((u2) . 2) ((u4) . 4) ((u8) . 8))) => cdr)
				(else (error "sxb-numv: not a numeral:" t))))
		(define (sxb-num-nat n)
			(cond ((= n 0) 'pZeroNat)
				((odd? n) `(ax_mp ,(sxb-num-nat (quotient n 2)) sxn_b1NatI))
				(else `(ax_mp ,(sxb-num-nat (quotient n 2)) Tb0Nat))))
		# `ms M = M'` for the canonical terms of m and m + 1
		(define (num-suc m)
			(let ((k (quotient m 2)))
				(cond ((= m 0) '(ax_mp Tb10 Teqcom))
					((even? m) `(Tsucb0 ,(sxb-num-nat k)))
					(else `(mEqTr (Tsucb1 ,(sxb-num-nat k)) (ax_mp ,(num-suc k) Tb0eq))))))
		# the value of an SX `Nat` literal term
		(define (sxb-sx-numv t)
			(cond
				((equal? t '(sx_Z)) 0)
				((and (pair? t) (eq? (car t) 'sx_B0)) (* 2 (sxb-sx-numv (cadr t))))
				((and (pair? t) (eq? (car t) 'sx_B1)) (+ 1 (* 2 (sxb-sx-numv (cadr t)))))
				(else (error "sxb-sx-numv: not a literal:" t))))
		# premise k (from 1) of n, in the context `((p1 /\ p2) /\ ..) /\ pn`
		(define (anls m) (if (= m 1) 'anl `(Lsyl ,(anls (- m 1)) anl)))
		(define (sxb-proj k n)
			(cond ((or (< k 1) (> k n)) (error "sxb-proj: no premise" k n))
				((= n 1) 'Lid) ((= k n) 'anr) ((= k 1) (anls (- n 1))) (else `(Lsyl anr ,(anls (- n k))))))
		# P in the context of m + 1 premises as a proof of their implication chain
		(define (sxb-exps m p) (if (= m 0) p `(exp ,(sxb-exps (- m 1) p))))
		# the leaves of an old `bytes_cat`/`bytes_one` tree, each label checked to be the left part's length; a tail block
		# BLK `(TERM . SEQ)`, SEQ proving `G -> seq_of TERM N seq_univ`, may end the tree and adds no leaf
		(define (blk? t blk) (and blk (equal? t (car blk))))
		# `(LEAVES ++ ACC . COUNT)` of T, in 1 pass
		(define (leaves-acc t blk acc)
			(cond
				((blk? t blk) (cons acc 0))
				((and (pair? t) (eq? (car t) 'bytes_one)) (cons (cons (cadr t) acc) 1))
				((and (pair? t) (eq? (car t) 'bytes_cat))
					(lets ((r (leaves-acc (cadddr t) blk acc)) (l (leaves-acc (cadr t) #f (car r))))
						(if (= (sxb-numv (caddr t)) (cdr l)) (cons (car l) (+ (cdr l) (cdr r)))
							(error "sxb-flat: a label is not the length:" t))))
				(else (error "sxb-flat: not a bytes_cat tree:" t))))
		(define (leaves-of t blk) (car (leaves-acc t blk '())))
		(define (ends-in? t blk)
			(or (blk? t blk) (and (pair? t) (eq? (car t) 'bytes_cat) (ends-in? (cadddr t) blk))))
		# the right part's sequence proof SQ enters once, as a premise of the n steps
		(define (push n sq)
			`(Lmpd ,sq (exp ,(let step ((n n))
				(if (= n 0) '(Lsyl sxb_catNil anr)
					`(mEqTrd (sxn_syl3 ws_catEq ,refl (La1i (ax_mp ,(num-suc (- n 1)) Teqcom)) ,refl)
						(mEqTrd (sylc (!! sxb_catCons i b j k m w) (La1i ,(sxb-num-nat (- n 1))) anr)
							(sylc ws_consEq2 ,refl ,(step (- n 1))))))))))
		# `pAdd A B = C` for the canonical terms of a, b and a + b
		(define (num-add a b)
			(cond ((= a 0) `(Tadd01 ,(sxb-num-nat b)))
				((= b 0) `(Tadd02 ,(sxb-num-nat a)))
				(else
					(lets ((a2 (quotient a 2)) (b2 (quotient b 2)) (pa (sxb-num-nat a2)) (pb (sxb-num-nat b2)) (s (num-add a2 b2)))
						(cond
							((and (even? a) (even? b)) `(mEqTr (Taddb00 ,pa ,pb) (ax_mp ,s Tb0eq)))
							((even? a) `(mEqTr (Taddb01 ,pa ,pb) (ax_mp ,s Tb1eq)))
							((even? b) `(mEqTr (Taddb10 ,pa ,pb) (ax_mp ,s Tb1eq)))
							(else `(mEqTr (Taddb11 ,pa ,pb) (ax_mp (mEqTr (ax_mp ,s Tsuceq) ,(num-suc (+ a2 b2))) Tb0eq))))))))
		# `G -> T = seq_cons X1 (.. E)`, E `bytes_empty` or BLK's term; SETP of leaf k (from 0) proves its
		# `G -> ws_isSet X`. Every part is a proof of `G /\ S -> EQ /\ S'`, S and S' the sequences after and from it,
		# used once and composed by `Lmpd`, so the proof is linear in T's size
		(define (sxb-flat t setp . blk)
			(lets ((blk (if (pair? blk) (car blk) #f))
					(cons-sq (λ (k) `(sylc ws_consSeq (Lsyl ws_univ (Lsyl ,(setp k) anl)) anr)))
					# PB then PA in the context of B's result, EQ by MK from the 2 equations and S in context
					(node (λ (pb pa mk)
						`(Lmpd ,pb (exp (Lmpd (Lsyl ,pa (iand anll (Lsyl anr anr)))
							(exp (iand ,(mk '(Lsyl anl anlr) '(Lsyl anl anr) '(Lsyl anr anll)) (Lsyl anr anr)))))))))
				(leaves-of t blk)
				(letrec
					# EQ `bytes_cat T L R = seq_cons ..R`, L = |T|; K the index of T's first leaf
					((go (λ (t l k)
							(if (eq? (car t) 'bytes_one)
								`(iand (mEqTrd (sxn_syl3 ws_catEq (La1i (!! sxb_oneCons i b j)) ,refl ,refl) ,(push 1 'anr)) ,(cons-sq k))
								(lets ((n (sxb-numv (caddr t))) (m (- l n)))
									(node (go (cadddr t) m (+ k n)) (go (cadr t) n k)
										(λ (eb ea sq)
											(tr `(sxn_syl3 ws_catEq ,refl (La1i (ax_mp ,(num-add n m) Teqcom)) ,refl)
												`(sxn_syl3 (!! sxb_catAss i b j k m w) (La1i ,(sxb-num-nat n)) (La1i ,(sxb-num-nat m)) ,sq)
												`(sxn_syl3 ws_catEq ,refl ,refl ,eb) ea)))))))
						# EQ `T = seq_cons ..E`
						(top (λ (t k)
							(cond
								((blk? t blk) `(iand ,refl anr))
								((eq? (car t) 'bytes_one) `(iand (La1i (!! sxb_oneCons i b j)) ,(cons-sq k)))
								(else
									(let ((n (sxb-numv (caddr t))))
										(node (top (cadddr t) (+ k n)) (go (cadr t) n k)
											(λ (eb ea sq) `(mEqTrd (sxn_syl3 ws_catEq ,refl ,refl ,eb) ,ea)))))))))
					`(Lsyl anl (Lmpd ,(if blk (cdr blk) '(La1i seq_emptySeq)) (exp ,(top t 0)))))))
		# `G -> sx_isList sxt_Nat L /\ sxb_bytes L = seq_cons ..` for ELEMS `(TP . EP)` of L and BASE that of its tail,
		# each step using the last once
		(define (sx-chain elems base)
			(if (null? elems) base
				(lets ((tp `(Lsyl ,(caar elems) anl)) (ep `(Lsyl ,(cdar elems) anl)))
					`(Lmpd ,(sx-chain (cdr elems) base)
						(exp (iand (sylc sx_isList_Cons (Lsyl sx_isNat_el ,tp) (Lsyl anl anr))
							(mEqTrd (sylc (!! sxb_bytesNCons i y z b a c d x l w v) ,tp (Lsyl anl anr)) (sylc ws_consEq2 ,ep (Lsyl anr anr)))))))))
		# `(TYPING . PROOF)`, `G -> sx_isList sxt_Nat L` and `G -> sxb_bytes L = seq_cons ..`, for ELEMS and BASE the
		# pair of the tail
		(define (sxb-sx-chain elems . base)
			(let ((c (sx-chain elems (if (pair? base) `(iand ,(caar base) ,(cdar base)) '(iand (La1i sx_isList_Nil) (La1i sxb_bytesNil))))))
				(cons `(Lsyl anl ,c) `(Lsyl anr ,c))))
		# a bridge `G -> sxb_bytes L = T`: the SX side by ELEMS, the old tree T flattened, leaves' sethood from ELEMS;
		# TAIL `(TYPING BYTES TERM SEQ)` for an L ending in a block whose bytes are TERM, the end of T
		(define (sxb-bridge elems t . tail)
			(lets ((tail (if (pair? tail) (car tail) #f))
					(sx (if tail (sxb-sx-chain elems (cons (car tail) (cadr tail))) (sxb-sx-chain elems)))
					(blk (if tail (cons (caddr tail) (cadddr tail)) #f))
					(leaves (leaves-of t blk))
					(tbl (if (= (length leaves) (length elems))
						(list->vector (map (λ (e) `(sylc sxb_setEq ,(cdr e) (Lsyl ws_natSet (Lsyl natvNat ,(car e))))) elems))
						(error "sxb-bridge: lengths differ:" (length leaves) (length elems))))
					(fl (sxb-flat t (λ (k) (vector-ref tbl k)) blk)))
				(if (and blk (not (ends-in? t blk))) (error "sxb-bridge: the tree does not end in the tail block:" t))
				`(mEqTrd ,(cdr sx) ,(sym fl))))
		# an element that is the literal n, and the literals of an SX list term
		(define (sxb-lit-elem n) (cons `(La1i ,(sxb-isnat n)) (sxb-natv n)))
		(define (sxb-sx-list t)
			(cond ((equal? t '(sx_Nil)) '())
				((and (pair? t) (eq? (car t) 'sx_Cons)) (cons (cadr t) (sxb-sx-list (caddr t))))
				(else (error "sxb-sx-list: not a list literal:" t))))
		# the value of def NAME at ARGS, as a tactic; a def with dummies or no value is refused
		(define (sxb-decl-value name args)
			(mm1-lazy
				(tac-bind (mm1-get-decl name)
					(λ (d)
						(let ((ps (map car (mm1-nth 2 d))))
							(cond
								((not (and (pair? d) (eq? (car d) 'def) (= (length d) 7) (pair? (mm1-nth 6 d))))
									(mm1-error (string-append "sxb-decl-value: no value: " (mm1-string name))))
								((not (null? (mm1-nth 5 d))) (mm1-error (string-append "sxb-decl-value: dummies: " (mm1-string name))))
								((not (= (length ps) (length args))) (mm1-error (string-append "sxb-decl-value: arity: " (mm1-string name))))
								(else
									(tac-return
										(let sub ((t (mm1-nth 6 d)))
											(cond ((and (symbol? t) (memq t ps)) (list-ref args (- (length ps) (length (memq t ps)))))
												((pair? t) (cons (car t) (map sub (cdr t))))
												(else t)))))))))))
		(theorem F pub sxb_seqN ((S N M V class)) #"N = M -> (seq_of S N V <-> seq_of S M V)"
			(with-dummies (t c)
				(lets ((wb '(aneq2d @ !! exeqd p @ aneq2d Teqeq2)))
					`(aneqd (aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d ,wb)) (!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d ,wb))
						biidd))))
		# the decoder: a cons is `seq_cons` where that is a set, else `mz` (never on typed values)
		(def F sxb_scG ((A D class)) class #"ws_if (ws_isSet (seq_cons A D)) (seq_cons A D) mz")
		(theorem F sxb_scGEq ((A D C E class)) #"A = C -> D = E -> sxb_scG A D = sxb_scG C E"
			(lets ((e '(sylc ws_consEq2 anl anr)))
				`(exp @ sxn_syl3 ws_ifEq (ibid (Lsyl sxb_setEq ,e) (Lsyl sxb_setEq ,(sym e))) ,e ,refl)))
		(theorem F sxb_scGSet ((A D class)) #"ws_isSet (sxb_scG A D)"
			'(cases (sylc sxb_setEq (Lsyl Teqcom ws_ifT) Lid) (sylc sxb_setEq (Lsyl Teqcom ws_ifF) (La1i sx_nilSet))))
		(def F sxb_byK ((dummy a d set)) class #"sxb_fn2 a d (sxb_scG a d)")
		(def F sxb_bytes ((X class)) class #"sxb_lst sym_Nil sxb_natE sxb_byK bytes_empty X")
		(theorem F pub sxb_bytesEq ((X Y class)) #"X = Y -> sxb_bytes X = sxb_bytes Y" 'sxb_spEq)
		(theorem F sxb_byKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxb_byK (ws_pr A D) = sxb_scG A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc sxb_scGEq anl anr)) anl anr (La1i sxb_scGSet))))
		(theorem F sxb_byKs ((bound a d set)) #"ws_isSet (sxb_ap sxb_byK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxb_byKAt Lid (La1i ws_setSet))) (La1i sxb_scGSet)))
		(theorem F pub sxb_bytesNil () #"sxb_bytes sx_Nil = bytes_empty"
			'(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxb_elT ((T H class) (bound a set) (hT #"a ec. T -> sx_isNat a")) #"H e. T -> sx_isNat H"
			'(Lsyl (!! eex a @ mpbid (Lsyl sx_indCong anl) (Lsyl hT anr)) (bi1i (!! df_clel a))))
		(theorem F pub sxb_elV ((T V H class) (bound a set) (hV #"a ec. T -> natv a e. V")) #"H e. T -> natv H e. V"
			'(Lsyl (!! eex a @ mpbid (Lsyl sxb_elEq (Lsyl natvEq anl)) (Lsyl hV anr)) (bi1i (!! df_clel a))))
		(theorem F sxb_byE ((T class) (bound a set) (hT #"a ec. T -> sx_isNat a")) #"a ec. T -> ws_isSet (sxb_ap sxb_natE a)"
			'(Lsyl (sylc sxb_setEq (Lsyl Teqcom sxb_natEAt) (Lsyl ws_natSet natvNat)) hT))
		(theorem F sxb_bytesConsG ((T H L class) (bound i y z b a c d set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> sxb_bytes (sx_Cons H L) = sxb_scG (natv H) (sxb_bytes L)"
			(lets ((hE '(!! sxb_byE a hT))
					(lc `(!! sxb_lstCons i y z b a c d ,hE sxb_byKs sx_nilSet))
					(setV `(Lsyl (!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d ,hE sxb_byKs) sx_nilSet) anr)))
				`(exp ,(tr `(Lmpd anr (Lmpd anl (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet)) (La1i ,lc)))))
					`(sylc sxb_byKAt (Lsyl (sxb_apSet1T ,hE) anl) ,setV)
					`(sylc sxb_scGEq (Lsyl sxb_natEAt (Lsyl (!! sxb_elT a hT) anl)) ,refl)))))
		# a typed list decodes to a sequence of its length, the elements in `V`
		(def F sxbr_ok ((V X class)) wff #"seq_of (sxb_bytes X) (ws_len (sxb_bytes X)) V")
		(theorem F sxbr_okCong ((V X Y class)) #"X = Y -> (sxbr_ok V X <-> sxbr_ok V Y)"
			'(bitrd (Lsyl seq_ofCong sxb_bytesEq) (Lsyl sxb_seqN (Lsyl ws_lenEq sxb_bytesEq))))
		(theorem F sxbr_okPAt ((V class) (t set) (bound w set)) #"t ec. {w | sxbr_ok V w} <-> sxbr_ok V t"
			'(!! mBeta w @ Lsyl sxbr_okCong (bi2i mSetEq)))
		(theorem F sxbr_okNil ((V class)) #"sxbr_ok V sx_Nil"
			'(mpbir (ax_mp (mEqTr (ax_mp sxb_bytesNil ws_lenEq) ws_lenEmpty) sxb_seqN)
				(mpbir (ax_mp sxb_bytesNil seq_ofCong) seq_emptySeq)))
		(define consG '(sylc (!! sxb_bytesConsG i y z b a c d hT) an3l anllr))
		(define consSq '(sylc ws_consSeq anlr anr))
		(theorem F sxbr_okConsEq ((T V H L class) (bound i y z b a c d set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> natv H e. V -> sxbr_ok V L -> sxb_bytes (sx_Cons H L) = seq_cons (natv H) (sxb_bytes L)"
			`(exp @ exp @ exp @ mEqTrd ,consG (Lsyl ws_ifT (Lsyl ws_seqSet ,consSq))))
		(theorem F sxbr_okCons ((T V H L class) (bound i y z b a c d set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> natv H e. V -> sxbr_ok V L -> sxbr_ok V (sx_Cons H L)"
			(lets ((s1 `(mpbird (Lsyl seq_ofCong (imp @ imp @ imp @ !! sxbr_okConsEq i y z b a c d hT)) ,consSq)))
				`(exp @ exp @ exp @ mpbird (Lsyl sxb_seqN (Lsyl ws_lenOf ,s1)) ,s1)))
		(theorem F pub sxb_bytesSeq ((T V X class) (bound i y z b a c d x l w v set)
				(hT #"a ec. T -> sx_isNat a") (hV #"a ec. T -> natv a e. V"))
			#"sx_isList T X -> seq_of (sxb_bytes X) (ws_len (sxb_bytes X)) V"
			(lets ((okl '(Lsyl (bi1i (!! sxbr_okPAt w)) anr))
					(okc `(Lmpd ,okl (Lmpd (Lsyl (!! sxb_elV a hV) (Lsyl sx_elOf anll)) (sylc (!! sxbr_okCons i y z b a c d hT) (Lsyl sx_elOf anll) anlr))))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))))
				`(Lsyl (!! sx_abE w v sxbr_okCong) @ !! sx_isListInd x l
					(ax_mp sxbr_okNil (ax_mp sx_Nil_set (!! sx_abI w v sxbr_okCong)))
					(exp @ exp @ sylc (!! sx_abI w v sxbr_okCong) ,set ,okc))))
		(theorem F sxb_univV ((T class) (bound a set) (hT #"a ec. T -> sx_isNat a")) #"a ec. T -> natv a e. seq_univ"
			'(Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat hT))))
		(define univ '(!! sxb_bytesSeq i y z b a c d x l w v hT (!! sxb_univV a hT)))
		(theorem F pub sxb_bytesCons ((T H L class) (bound i y z b a c d x l w v set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> sxb_bytes (sx_Cons H L) = seq_cons (natv H) (sxb_bytes L)"
			`(exp @ Lmpd (Lsyl ,univ anr) @ Lmpd (Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat (Lsyl (!! sxb_elT a hT) anl))))
				(sylc (!! sxbr_okConsEq i y z b a c d hT) anl anr)))
		(theorem F pub sxb_bytesSet ((T X class) (bound i y z b a c d x l w v set) (hT #"a ec. T -> sx_isNat a"))
			#"sx_isList T X -> ws_isSet (sxb_bytes X)"
			`(Lsyl ws_seqSet ,univ))
		(theorem F pub sxb_bytesLenNil () #"ws_len (sxb_bytes sx_Nil) = mz" '(mEqTr (ax_mp sxb_bytesNil ws_lenEq) ws_lenEmpty))
		(theorem F pub sxb_bytesLen ((T H L class) (bound i y z b a c d x l w v set) (hT #"a ec. T -> sx_isNat a"))
			#"H e. T -> sx_isList T L -> ws_len (sxb_bytes (sx_Cons H L)) = ms (ws_len (sxb_bytes L))"
			`(exp @ mEqTrd (Lsyl ws_lenEq (sylc (!! sxb_bytesCons i y z b a c d x l w v hT) anl anr))
				(Lsyl ws_lenOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat (Lsyl (!! sxb_elT a hT) anl))))
					(Lsyl ,univ anr)))))
		# the SX type `(List Nat)`
		(theorem F pub sxb_natTE ((bound a set)) #"a ec. sxt_Nat -> sx_isNat a" '(Lsyl sx_isNat_elE sx_elOf))
		(theorem F pub sxb_bytesNCons ((H L class) (bound i y z b a c d x l w v set))
			#"sx_isNat H -> sx_isList sxt_Nat L -> sxb_bytes (sx_Cons H L) = seq_cons (natv H) (sxb_bytes L)"
			'(Lsyl (!! sxb_bytesCons i y z b a c d x l w v sxb_natTE) sx_isNat_el))
		# `bytes_cat`: units and associativity (the right part's indices natural)
		(theorem F pub sxb_catNil ((B M V class)) #"seq_of B M V -> bytes_cat bytes_empty mz B = B"
			'(mEqTrd (La1i (ax_mp mEqId (ax_mp (ax_mp ws_lenEmpty Teqcom) (ax_mp mEqId ws_catEq)))) ws_appEmptyL))
		(theorem F pub sxb_catNilR ((A N V class)) #"seq_of A N V -> bytes_cat A N bytes_empty = A"
			`(mEqTrd (sxn_syl3 ws_catEq ,refl (Lsyl Teqcom ws_lenOf) ,refl) ws_appEmptyR))
		(theorem F sxbr_catC ((N M C K V class) (i b set) (bound j k m w set))
			#"pNat N -> pNat M -> seq_of C K V -> (E. k (bytes_at C k b /\ pAdd (pAdd N M) k = i) <-> E. j (E. m (bytes_at C m b /\ pAdd M m = j) /\ pAdd N j = i))"
			(lets ((nat (λ (seq at) `(Lsyl bNatCv (Lsyl anl (Lsyl anl (sylc seq_bound ,seq ,at))))))
					# `x =s t -> (at C t b /\ A + t = Y) -> (at C x b /\ A + x = Y)`, renaming the index
					(hx '(exp @ iand (mpbird (Lsyl edgeL anl) (Lsyl anl anr)) (mEqTrd (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl anr anr))))
					(hj '(exp @ iand (mpbird (Lsyl (!! exeqd m @ aneq2d @ Lsyl Teqeq2 (bi2i mSetEq)) anl) (Lsyl anl anr))
						(mpbird (Lsyl Teqeq1 (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl))) (Lsyl anr anr))))
					# forward, context `((G /\ phi) /\ w = M + k)`, `G` = `(pNat N /\ pNat M) /\ seq_of C K V`
					(pN '(Lsyl anl anll)) (pM '(Lsyl anr anll)) (nk (nat 'anlr '(Lsyl anl anr)))
					(mk `(sylc pAddNat ,pM ,nk))
					(p1 `(Lsyl (!! put m ,hx) (iand (Lsyl anl (Lsyl anr anl)) (Lsyl Teqcom anr))))
					(p2 (tr '(Lsyl Taddeq2 anr) (sym `(Daddass (Lsyl ,pN anl) (Lsyl ,pM anl) (Lsyl ,nk anl))) '(Lsyl anr (Lsyl anr anl))))
					(fwd `(Lcom12 @ !! eex k @ Lcom12 @ exp @ !! opsUse w (Lsyl (!! sxb_setE w) (Lsyl ws_natSet ,mk))
						(Lsyl (!! put j ,hj) (iand ,p1 ,p2))))
					# backward, context `((psi /\ N + j = i) /\ G)`
					(at '(Lsyl anl anll)) (qN '(Lsyl anll anr)) (qM '(Lsyl anlr anr)) (qm (nat '(Lsyl anr anr) at))
					(q2 (tr `(Daddass ,qN ,qM ,qm) '(Lsyl Taddeq2 (Lsyl anr anll)) 'anlr))
					(bwd `(Lcom12 @ !! eex j @ imp @ !! eex m @ exp @ exp @ Lsyl (!! put k ,hx) (iand ,at ,q2))))
				`(exp @ exp @ ibid ,fwd ,bwd)))
		(theorem F pub sxb_catAss ((A N B M C K V class) (bound i b j k m w set))
			#"pNat N -> pNat M -> seq_of C K V -> bytes_cat (bytes_cat A N B) (pAdd N M) C = bytes_cat A N (bytes_cat B M C)"
			(lets ((lhs '(bitrd (La1i (oreq1i (!! bytes_catAt j))) (La1i orass)))
					(rhs '(oreq2d (bitrd (bitrd (!! exeqd j @ aneq1d @ La1i @ !! bytes_catAt m) (!! exeqd j @ La1i andir)) (La1i exor))))
					(cp '(sxn_syl3 (!! sxbr_catC j k m w) anll anlr anr)))
				`(exp @ exp @ !! wrCode_relCong i b @ bitrd ,lhs (bicomd (bitrd ,rhs (oreq2d (oreq2d (bicomd ,cp))))))))
		(theorem F pub sxb_catCons ((X S N T M V class) (bound i b j k m w set))
			#"pNat N -> seq_of T M V -> bytes_cat (seq_cons X S) (ms N) T = seq_cons X (bytes_cat S N T)"
			`(exp @ mEqTrd (sxn_syl3 ws_catEq ,refl ,(sym '(Dadd11 anl)) ,refl)
				(sxn_syl3 (!! sxb_catAss i b j k m w) (La1i (ax_mp pZeroNat pSuccNat)) anl anr)))
		(theorem F pub sxb_oneCons ((X class) (bound i b j set)) #"bytes_one X = seq_cons X bytes_empty"
			'(ax_mp tru @ !! wrCode_relCong i b @ La1i @ bicom @
				bitr (ax_mp (mt (!! eex j (sylc absurd (La1i bytes_emptyAt) anl)) (ax_mp (! mEqId (mz)) notnot1)) bior2) bytes_oneAt))
		# `seq_rep`: a sequence of one value, additive in its length
		(theorem F sxb_natFin ((y set)) #"pNat y -> finiteNat y" '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F sxb_ltI ((A B D class)) #"pNat D -> pAdd (ms A) D = B -> paLT A B"
			'(!! eex d @ exp @ Lsyl (!! iex d) @ iand (Lsyl anl anl) @ mEqTrd (sylc pAddEq (La1i mEqId) (Lsyl anr anl)) anr))
		(theorem F sxb_ltAdd ((A B C class)) #"pNat A -> pNat C -> paLT A B -> paLT A (pAdd B C)"
			(lets ((pd '(Lsyl bNatCv (Lsyl anl anl))) (pA '(Lsyl anl anr)) (pC '(Lsyl anr anr)))
				`(exp @ Lcom12 @ !! eex d @ exp @ sylc sxb_ltI (sylc pAddNat ,pd ,pC)
					,(tr (sym `(Daddass (Lsyl pSuccNat ,pA) ,pd ,pC)) `(sylc pAddEq (Lsyl anr anl) ,refl)))))
		(theorem F sxb_ltAddL ((N J M class)) #"pNat N -> pNat J -> paLT J M -> paLT (pAdd N J) (pAdd N M)"
			(lets ((pd '(Lsyl bNatCv (Lsyl anl anl))) (pN '(Lsyl anl anr)) (pJ '(Lsyl anr anr)))
				`(exp @ Lcom12 @ !! eex d @ exp @ sylc sxb_ltI ,pd
					,(tr `(sylc pAddEq ,(sym `(DaddS2 ,pN ,pJ)) ,refl) `(Daddass ,pN (Lsyl pSuccNat ,pJ) ,pd) '(Lsyl Taddeq2 (Lsyl anr anl))))))
		(theorem F sxb_seqIncl ((A N V B W class) (bound i b c set))
			#"seq_of A N V -> seq_of B N W -> A. i A. b (bytes_at A i b -> bytes_at B i b) -> A = B"
			# the inclusion at fresh `p q`, by renaming its quantified `i b`
			(lets ((inst '(Lsyl (!! get b (bi1d (imeqd edgeR edgeR))) (!! get i (bi1d (!! aleqd b (imeqd edgeL edgeL))))))
					(sB '(Lsyl anlr anl)) (atB 'anr)
					(wb `(Lsyl anl (sylc seq_bound ,sB ,atB)))
					(atBc `(Lmpd anr (Lsyl ,inst (Lsyl anr anll))))
					(uniq `(sxn_syl3 seq_unique (Lsyl ,sB anl) (Lsyl ,atB anl) ,atBc))
					(bwd `(exp @ !! opsUse c (sylc (!! seq_total c) (Lsyl anll anl) ,wb) (mpbird (Lsyl edgeR ,uniq) anr))))
				`(exp @ exp @ sxn_syl3 (!! seq_ext p q) anll anlr (!! iald p @ !! iald q @ ibid (Lsyl ,inst anr) ,bwd))))
		(theorem F pub sxb_repX ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			'(!! wrCode_relCong i b (aneq2d Teqeq2)))
		(theorem F pub sxb_repSeq ((X N class)) #"pNat N -> ws_isSet X -> seq_of (seq_rep X N) N seq_univ"
			'(exp @ !! opsUse w (Lsyl (!! sxb_setE w) anr)
				(mpbid (Lsyl seq_ofCong (Lsyl sxb_repX anr)) (sylc seq_repSeq (Lsyl anl anl) (La1i seq_univAt)))))
		(theorem F pub sxb_repOne ((X class)) #"seq_rep X (ms mz) = bytes_one X"
			(lets ((fwd '(sylc ordLtOne (Lsyl bNatCv anl) anr))
					(bwd '(iand (Lsyl sxb_natFin (mpbird (Lsyl bNatCong Lid) (La1i pZeroNat)))
						(mpbird (Lsyl word_ltCongL Lid) (La1i (ax_mp pZeroNat ordLtSuccSelf))))))
				`(ax_mp tru @ !! wrCode_relCong i b @ La1i @ aneq1i @ ibii ,fwd ,bwd)))
		(theorem F pub sxb_repAdd ((X N M class))
			#"pNat N -> pNat M -> ws_isSet X -> bytes_cat (seq_rep X N) N (seq_rep X M) = seq_rep X (pAdd N M)"
			(begin
				(lets ((seqR (λ (n) `(sylc sxb_repSeq ,n anr)))
						(up (λ (p) `(Lsyl ,p (Lsyl anl anl))))
						(at '(bi2i seq_repAt))
						# case contexts `(C /\ at cat i b) /\ ..`, C the premises
						(r1 '(Lsyl (bi1i seq_repAt) anr))
						(c1 `(exp @ Lsyl ,at @ iand (iand (Lsyl anl (Lsyl anl ,r1))
							(sxn_syl3 sxb_ltAdd (Lsyl bNatCv (Lsyl anl (Lsyl anl ,r1))) ,(up 'anlr) (Lsyl anr (Lsyl anl ,r1)))) (Lsyl anr ,r1)))
						(r2 '(Lsyl (bi1i seq_repAt) (Lsyl anl anr))) (eqi '(Lsyl anr anr))
						(pj `(Lsyl bNatCv (Lsyl anl (Lsyl anl ,r2))))
						(lti `(mpbid (Lsyl word_ltCongL ,eqi) (sxn_syl3 sxb_ltAddL ,(up 'anll) ,pj (Lsyl anr (Lsyl anl ,r2)))))
						(fin `(Lsyl sxb_natFin (mpbid (Lsyl bNatCong ,eqi) (sylc pAddNat ,(up 'anll) ,pj))))
						(c2 `(Lcom12 @ !! eex j @ Lcom12 @ exp @ Lsyl ,at @ iand (iand ,fin ,lti) (Lsyl anr ,r2)))
						(incl `(!! iald i @ !! iald b @ exp @ Lmpd (Lsyl (bi1i (!! bytes_catAt j)) anr) (eord ,c1 ,c2))))
					`(exp @ exp @ sxn_syl3 (!! sxb_seqIncl i b c) (sylc seq_catSeq ,(seqR 'anll) ,(seqR 'anlr))
						,(seqR '(sylc pAddNat anll anlr)) ,incl))))
		# extensionality of byte graphs: classes of pairs with the same `bytes_at` are equal
		(def F sxb_rel ((A class) (dummy t i b set)) wff #"A. t (t ec. A -> E. i E. b zOp i b t)")
		(theorem F sxb_relAt ((A class) (bound t i b set)) #"sxb_rel A -> t ec. A -> E. i E. b zOp i b t" '(!! eal t))
		(theorem F sxb_relIncl
			((bound t set) (G (wff t)) (A B class) (r #"G -> sxb_rel A") (ag #"G -> bsAgrees A B") (hm #"G -> t ec. A"))
			#"G -> t ec. B"
			'(Lmpd (sylc (!! sxb_relAt t i b) r hm) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ sylc
				bsAtMember anr
				(mpbid (Lsyl bsAgreesAt (Lsyl ag anl)) (Lsyl bsEdge (iand anr (Lsyl hm anl))))))
		(theorem F pub sxb_relExt ((A B class) (bound i b set))
			#"sxb_rel A -> sxb_rel B -> A. i A. b (bytes_at A i b <-> bytes_at B i b) -> A = B"
			'(exp @ exp @ !! iald t @ ibid (exp @ sxb_relIncl an3l anlr anr)
				(exp @ sxb_relIncl anllr (Lsyl bsAgreesCom anlr) anr)))
		(theorem F sxb_opRen ((bound x y i b set) (t set)) #"E. x E. y zOp x y t -> E. i E. b zOp i b t"
			'(!! eex x @ !! eex y @ !! put i @ exp @ !! put b @ exp @
				mpbird (bitrd (Lsyl fOpL anrl) (Lsyl fOpR anl)) anrr))
		(theorem F pub sxb_graphRel ((bound x y set) (P (wff x y))) #"sxb_rel (relationClass x y P)"
			'(!! ax_gen t @ Lsyl (!! sxb_opRen x y i b) bytes_cleanRel))
		(theorem F pub sxb_seqRel ((S N V class)) #"seq_of S N V -> sxb_rel S" '(!! iald t @ !! seq_shape t i b))
		(theorem F pub sxb_graphExt ((bound x y i b set) (P Q (wff x y)))
			#"A. i A. b (bytes_at (relationClass x y P) i b <-> bytes_at (relationClass x y Q) i b) -> relationClass x y P = relationClass x y Q"
			'(sxn_syl3 sxb_relExt (La1i sxb_graphRel) (La1i sxb_graphRel) Lid))
		# lookup: a typed list decodes to the index graph `sxb_ix` of its `ir_pair` chain
		(theorem F pub sxb_nthEqY ((L J Y Z class)) #"Y = Z -> (bk_nth L J Y <-> bk_nth L J Z)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq2d Teqeq2))
		(theorem F pub sxb_ixEq ((L M class)) #"L = M -> sxb_ix L = sxb_ix M" '(!! wrCode_relCong i b sxb_nthEq))
		(theorem F pub sxb_atIx ((R class) (i b set)) #"bytes_at (sxb_ix R) i b <-> bk_nth R i b"
			'(!! relationAt p q @ exp @ bitrd (Lsyl sxb_nthEqJ (Lsyl (bi2i mSetEq) anl)) (Lsyl sxb_nthEqY (Lsyl (bi2i mSetEq) anr))))
		(theorem F pub sxb_ixNil () #"sxb_ix cz = mz"
			(lets ((nin '(mtbir (!! relationBit p q) (!! nexi p @ !! nexi q @ mt anr sxb_nthNil))))
				`(ax_mp (!! ax_gen x @ ibii (ax_mp ,nin absurd) (ax_mp mNoBits absurd)) (bi2i (!! df_cleq x)))))
		# the tail of `seq_cons` at `ms k`, in a context with `G -> seq_of S N V` as SEQ
		(define (cons-tail seq)
			(lets ((fin `(Lsyl anl (Lsyl anl (sylc seq_bound (Lsyl ,seq anl) (Lsyl anl anr)))))
					(fwd `(exp @ iand ,fin (iand ,(tr (sym '(Lsyl anr anr)) `(Dadd11 (Lsyl bNatCv ,fin))) (Lsyl anl anr))))
					(bwd `(exp @ iand (Lsyl anr (Lsyl anr anr)) ,(tr '(Dadd11 (Lsyl bNatCv (Lsyl anl anr))) (sym '(Lsyl anl (Lsyl anr anr)))))))
				`(!! exeqd k (ibid ,fwd ,bwd))))
		(theorem F pub sxb_consAt ((X S N V class) (i b set) (bound k set))
			#"seq_of S N V -> (bytes_at (seq_cons X S) i b <-> (i = mz /\ b = X) \/ E. k (finiteNat k /\ (i = ms k /\ bytes_at S k b)))"
			`(bitrd (La1i (!! bytes_catAt k)) (bitrd (La1i (oreq1i bytes_oneAt)) (oreq2d ,(cons-tail 'Lid)))))
		(theorem F sxb_consIx ((X S N V R class) (bound i b k set))
			#"ws_isSet X -> ir_isSet R -> seq_of S N V -> S = sxb_ix R -> seq_cons X S = sxb_ix (ir_pair X R)"
			(lets ((p (λ (k) (sxb-proj k 4)))
					(atR `(bitrd (Lsyl seq_edgeCong ,(p 4)) (La1i sxb_atIx)))
					(lhs `(bitrd (La1i (oreq1i bytes_oneAt)) (bitrd (oreq2d ,(cons-tail (p 3))) (oreq2d (!! exeqd k @ aneq2d @ aneq2d ,atR))))))
				`(exp @ exp @ exp @ !! wrCode_relCong i b @ bitrd ,lhs (bicomd (sylc (!! sxb_slot k) ,(p 1) ,(p 2))))))
		(def F sxbr_ix ((X class)) wff #"sxb_bytes X = sxb_ix (sxb_natl X) /\ ir_isSet (sxb_natl X)")
		(theorem F sxbr_ixCong ((X Y class)) #"X = Y -> (sxbr_ix X <-> sxbr_ix Y)"
			'(aneqd (bitrd (Lsyl Teqeq1 sxb_bytesEq) (Lsyl Teqeq2 (Lsyl sxb_ixEq sxb_spEq)))
				(ibid (Lsyl sxb_setEq sxb_spEq) (Lsyl sxb_setEq (Lsyl sxb_spEq Teqcom)))))
		(theorem F sxbr_ixPAt ((t set) (bound w set)) #"t ec. {w | sxbr_ix w} <-> sxbr_ix t"
			'(!! mBeta w @ Lsyl sxbr_ixCong (bi2i mSetEq)))
		(theorem F sxbr_ixNil () #"sxbr_ix sx_Nil"
			(lets ((nl '(ax_mp sxb_natlNil Teqcom)))
				`(iani (mEqTr sxb_bytesNil (mEqTr (ax_mp sxb_ixNil Teqcom) (ax_mp ,nl sxb_ixEq)))
					(ax_mp ir_czIsSet (ax_mp ,nl sxb_setEq)))))
		(theorem F sxbr_ixCons ((H L class) (bound i y z b a c d x l w v k set))
			#"sx_isNat H -> sx_isList sxt_Nat L -> sxbr_ix L -> sxbr_ix (sx_Cons H L)"
			(lets ((nl '(sylc sxb_natlCons anll anlr))
					(setv '(Lsyl ws_natSet (Lsyl natvNat anll)))
					(setR '(Lsyl anr anr))
					(seqL '(Lsyl (!! sxb_bytesSeq i y z b a c d x l w v sxb_natTE (!! sxb_univV a sxb_natTE)) anlr))
					(ci `(Lmpd (Lsyl anl anr) (Lmpd ,seqL (sylc (!! sxb_consIx i b k) ,setv ,setR)))))
				`(exp @ exp @ iand ,(tr '(sylc (!! sxb_bytesNCons i y z b a c d x l w v) anll anlr) ci `(Lsyl sxb_ixEq ,(sym nl)))
					(sylc sxb_setEq ,(sym nl) (sylc ir_pairIsSet ,setv ,setR)))))
		(theorem F pub sxb_bytesIx ((X class) (bound i y z b a c d x l w v k set))
			#"sx_isList sxt_Nat X -> sxb_bytes X = sxb_ix (sxb_natl X)"
			(lets ((okl '(Lsyl (bi1i (!! sxbr_ixPAt w)) anr))
					(okc `(sxn_syl3 (!! sxbr_ixCons i y z b a c d e1 e2 e3 e4 k) (Lsyl sxb_natTE anll) anlr ,okl))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))))
				`(Lsyl anl @ Lsyl (!! sx_abE w v sxbr_ixCong) @ !! sx_isListInd x l
					(ax_mp sxbr_ixNil (ax_mp sx_Nil_set (!! sx_abI w v sxbr_ixCong)))
					(exp @ exp @ sylc (!! sx_abI w v sxbr_ixCong) ,set ,okc))))
		(theorem F pub sxb_bytesAt ((X class) (i b set))
			#"sx_isList sxt_Nat X -> (bytes_at (sxb_bytes X) i b <-> bk_nth (sxb_natl X) i b)"
			'(bitrd (Lsyl seq_edgeCong (!! sxb_bytesIx e1 y z e2 a c d x l w v k)) (La1i sxb_atIx)))
		# injectivity on `(List Nat)`, by induction on the left list and, inside, on the right one
		(theorem F pub sxb_consInj ((X S N V Y T M W class) (bound x y set))
			#"ws_isSet X -> ws_isSet Y -> seq_of S N V -> seq_of T M W -> seq_cons X S = seq_cons Y T -> X = Y /\ S = T"
			(lets ((g (λ (k) `(Lsyl ,(sxb-proj k 5) anll)))
					(eq (tr '(Lsyl seq_consCongX anlr) (g 5) (sym '(Lsyl seq_consCongX anr))))
					(hx `(sxn_syl3 seq_consInjX ,(g 3) ,(g 4) ,eq))
					(hs `(sxn_syl3 seq_consInjS ,(g 3) ,(g 4) ,eq)))
				`(exp @ exp @ exp @ exp @ !! opsUse x (Lsyl (!! sxb_setE x) ,(sxb-proj 1 5)) @
					!! opsUse y (Lsyl (!! sxb_setE y) (Lsyl ,(sxb-proj 2 5) anl)) @
					iand ,(tr (sym '(Lsyl anr anl)) hx 'anr) ,hs)))
		(define (n-cons h l) `(sylc (!! sxb_bytesNCons f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11) ,h ,l))
		(define (n-seq l) `(Lsyl (!! sxb_bytesSeq f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 sxb_natTE (!! sxb_univV f5 sxb_natTE)) ,l))
		(define (n-set h) `(Lsyl ws_natSet (Lsyl natvNat ,h)))
		(theorem F pub sxb_bytesNe ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> ~ sxb_bytes (sx_Cons H L) = bytes_empty"
			`(exp @ mtbird (Lsyl Teqeq1 ,(n-cons 'anl 'anr)) (Lsyl ws_consNe ,(n-set 'anl))))
		(def F sxbr_inj ((X class) (dummy y set)) wff #"A. y (sx_isList sxt_Nat y -> sxb_bytes X = sxb_bytes y -> X = y)")
		(def F sxbr_inj1 ((X Y class)) wff #"sxb_bytes X = sxb_bytes Y -> X = Y")
		(def F sxbr_inj2 ((H L Y class)) wff #"(sx_isNat H /\ sx_isList sxt_Nat L) /\ sxbr_inj L -> sxbr_inj1 (sx_Cons H L) Y")
		(theorem F sxbr_injCong ((X Y class)) #"X = Y -> (sxbr_inj X <-> sxbr_inj Y)"
			'(!! aleqd y @ imeq2d @ imeqd (Lsyl Teqeq1 sxb_bytesEq) Teqeq1))
		(theorem F sxbr_injPAt ((t set) (bound w set)) #"t ec. {w | sxbr_inj w} <-> sxbr_inj t"
			'(!! mBeta w @ Lsyl sxbr_injCong (bi2i mSetEq)))
		(theorem F sxbr_inj1Cong ((X Y Z class)) #"Y = Z -> (sxbr_inj1 X Y <-> sxbr_inj1 X Z)"
			'(imeqd (Lsyl Teqeq2 sxb_bytesEq) Teqeq2))
		(theorem F sxbr_inj2Cong ((H L Y Z class)) #"Y = Z -> (sxbr_inj2 H L Y <-> sxbr_inj2 H L Z)"
			'(imeq2d sxbr_inj1Cong))
		(define cons-set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr)))
		# `G -> ~ sxb_bytes A = sxb_bytes B` for `G -> ~ sxb_bytes C = bytes_empty`, A or B the `sx_Nil`
		(define (ne-nil ne nil-left)
			`(mtd ,ne (La1i ,(if nil-left '(mEqTrd Teqcom (La1i sxb_bytesNil)) '(mEqTrd Lid (La1i sxb_bytesNil))))))
		(theorem F sxbr_injNil () #"sxbr_inj sx_Nil"
			(lets ((ne (ne-nil '(sylc sxb_bytesNe (Lsyl sxb_natTE anll) anlr) #t)))
				`(!! ax_gen y @ Lsyl (!! sx_abE w v sxbr_inj1Cong) @ !! sx_isListInd x l
					(ax_mp (ax_mp mEqId ax_1) (ax_mp sx_Nil_set (!! sx_abI w v sxbr_inj1Cong)))
					(exp @ exp @ sylc (!! sx_abI w v sxbr_inj1Cong) ,cons-set (Lsyl absurd ,ne)))))
		# `y =s t -> (sx_isList sxt_Nat y -> sxb_bytes X = sxb_bytes y -> X = y) -> (.. t ..)`, for `get`
		(define inst-h '(exp @ mpbid (Lsyl (imeqd sx_indCong (imeqd (Lsyl Teqeq2 sxb_bytesEq) Teqeq2)) (Lsyl (bi2i mSetEq) anl)) anr))
		(theorem F sxbr_injCons ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> sxbr_inj L -> sxbr_inj (sx_Cons H L)"
			(lets ((hn `(ax_mp (Lsyl absurd ,(ne-nil '(sylc sxb_bytesNe anll anlr) #f)) (ax_mp sx_Nil_set (!! sx_abI w v sxbr_inj2Cong))))
					# context `((D /\ C0) /\ eq)`, D the step's `((x ec. T /\ sx_isList T l) /\ l ec. Q)`, C0 the lemma's
					(c0 (λ (k) `(Lsyl ,(sxb-proj k 3) anlr))) (d (λ (k) `(Lsyl ,(sxb-proj k 3) anll)))
					(nx `(Lsyl sxb_natTE ,(d 1)))
					(eq (tr (sym (n-cons (c0 1) (c0 2))) 'anr (n-cons nx (d 2))))
					(ci `(Lmpd ,eq (Lmpd ,(n-seq (d 2)) (Lmpd ,(n-seq (c0 2)) (sylc (!! sxb_consInj e1 e2) ,(n-set (c0 1)) ,(n-set nx))))))
					(hd `(sxn_syl3 natvInj ,(c0 1) ,nx (Lsyl anl ,ci)))
					(tl `(sxn_syl3 (!! get y2 ,inst-h) ,(c0 3) ,(d 2) (Lsyl anr ,ci)))
					(hc `(exp @ exp @ sylc (!! sx_abI w v sxbr_inj2Cong) ,cons-set (exp @ exp @ sylc sx_Cons_eq ,hd ,tl))))
				`(exp @ exp @ !! iald y @ Lcom12 @ Lsyl (!! sx_abE w v sxbr_inj2Cong) @ !! sx_isListInd x l ,hn ,hc)))
		(theorem F sxb_bytesInjA ((X class)) #"sx_isList sxt_Nat X -> sxbr_inj X"
			(lets ((okc '(sxn_syl3 sxbr_injCons (Lsyl sxb_natTE anll) anlr (Lsyl (bi1i (!! sxbr_injPAt w)) anr))))
				`(Lsyl (!! sx_abE w v sxbr_injCong) @ !! sx_isListInd x l
					(ax_mp sxbr_injNil (ax_mp sx_Nil_set (!! sx_abI w v sxbr_injCong)))
					(exp @ exp @ sylc (!! sx_abI w v sxbr_injCong) ,cons-set ,okc))))
		(theorem F pub sxb_bytesInj ((X Y class))
			#"sx_isList sxt_Nat X -> sx_isList sxt_Nat Y -> sxb_bytes X = sxb_bytes Y -> X = Y"
			(lets ((lu '(mpbird (Lsyl sx_indCong anr) (Lsyl anlr anl)))
					(bu (tr '(Lsyl anr anl) (sym '(Lsyl sxb_bytesEq anr)))))
				`(exp @ exp @ !! opsUse u (Lsyl (!! sxb_setE u) (Lsyl sx_indSet anlr)) @
					mEqTrd (sxn_syl3 (!! get y2 ,inst-h) (Lsyl sxb_bytesInjA (Lsyl anll anl)) ,lu ,bu) anr)))
		# append mirrored (SX `list-append` is not exported): the fold with `Cons` ending in the right list decodes to `ws_app`
		(def F sxb_idE ((dummy x set)) class #"sxb_fn x x")
		(def F sxb_consK ((dummy a d set)) class #"sxb_fn2 a d (sx_Cons a d)")
		(def F sxb_app ((A B class)) class #"sxb_lst sym_Nil sxb_idE sxb_consK (sxb_sg B) A")
		(theorem F sxb_idAt ((X class)) #"ws_isSet X -> sxb_ap sxb_idE X = X" (with-dummies (x) '(sylc (sxb_apFn Lid) Lid Lid)))
		(theorem F sxb_idEs ((T class) (bound a set)) #"a ec. T -> ws_isSet (sxb_ap sxb_idE a)"
			'(La1i (ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom sxb_idAt) Lid))))
		(theorem F sxb_consKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxb_consK (ws_pr A D) = sx_Cons A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc sx_Cons_eq anl anr)) anl anr (sylc sx_Cons_set anl anr))))
		(theorem F sxb_consKs ((bound a d set)) #"ws_isSet (sxb_ap sxb_consK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxb_consKAt Lid (La1i ws_setSet))) (sylc sx_Cons_set Lid (La1i ws_setSet))))
		(theorem F pub sxb_appEq ((X Y B class)) #"X = Y -> sxb_app X B = sxb_app Y B" 'sxb_spEq)
		(theorem F pub sxb_appNil ((B class)) #"ws_isSet B -> sxb_app sx_Nil B = B"
			'(mEqTrd (La1i (ax_mp sxb_sgSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil))) ws_ifT))
		(theorem F pub sxb_appCons ((T H L B class) (bound i y z b a c d set))
			#"H e. T -> sx_isList T L -> sxb_app (sx_Cons H L) B = sx_Cons H (sxb_app L B)"
			(lets ((hE '(!! sxb_idEs a)) (hK '(!! sxb_consKs a d))
					(lc `(!! sxb_lstCons i y z b a c d ,hE ,hK sxb_sgSet))
					(setV `(Lsyl (!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d ,hE ,hK) sxb_sgSet) anr)))
				`(exp ,(tr `(Lmpd anr (Lmpd anl (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet)) (La1i ,lc)))))
					`(sylc sxb_consKAt (Lsyl (sxb_apSet1T ,hE) anl) ,setV)
					`(sylc sx_Cons_eq (Lsyl sxb_idAt (Lsyl sx_elSet anl)) ,refl)))))
		(theorem F pub sxb_wsAppEq1 ((X Y B class)) #"X = Y -> ws_app X B = ws_app Y B"
			`(sxn_syl3 ws_catEq Lid (Lsyl ws_lenEq Lid) ,refl))
		(theorem F pub sxb_appConsS ((X S N V T M W class) (bound i b j k m w set))
			#"X e. V -> seq_of S N V -> seq_of T M W -> ws_app (seq_cons X S) T = seq_cons X (ws_app S T)"
			`(exp @ exp ,(tr `(sxn_syl3 ws_catEq ,refl (Lsyl ws_lenOf (sylc ws_consSeq anll anlr)) ,refl)
				'(sylc (!! sxb_catCons i b j k m w) (Lsyl seq_nat anlr) anr)
				`(sylc ws_consEq2 ,refl (sxn_syl3 ws_catEq ,refl ,(sym '(Lsyl ws_lenOf anlr)) ,refl)))))
		(def F sxbr_ap ((A B class)) wff
			#"sx_isList sxt_Nat B -> sx_isList sxt_Nat (sxb_app A B) /\ sxb_bytes (sxb_app A B) = ws_app (sxb_bytes A) (sxb_bytes B)")
		(theorem F sxbr_apCong ((X Y B class)) #"X = Y -> (sxbr_ap X B <-> sxbr_ap Y B)"
			'(imeq2d (aneqd (Lsyl sx_indCong sxb_appEq)
				(bitrd (Lsyl Teqeq1 (Lsyl sxb_bytesEq sxb_appEq)) (Lsyl Teqeq2 (Lsyl sxb_wsAppEq1 sxb_bytesEq))))))
		(theorem F sxbr_apPAt ((B class) (t set) (bound w set)) #"t ec. {w | sxbr_ap w B} <-> sxbr_ap t B"
			'(!! mBeta w @ Lsyl sxbr_apCong (bi2i mSetEq)))
		(theorem F sxbr_apNil ((B class)) #"sxbr_ap sx_Nil B"
			(lets ((an '(Lsyl sxb_appNil sx_indSet)))
				`(iand (mpbird (Lsyl sx_indCong ,an) Lid)
					,(tr `(Lsyl sxb_bytesEq ,an) (sym (tr '(La1i (ax_mp sxb_bytesNil sxb_wsAppEq1)) `(Lsyl ws_appEmptyL ,(n-seq 'Lid))))))))
		(theorem F sxb_appInd ((A B class)) #"sx_isList sxt_Nat A -> sxbr_ap A B"
			(lets ((xT '(Lsyl anll anl)) (ll '(Lsyl anlr anl))
					(ih '(Lmpd anr (Lsyl (bi1i (!! sxbr_apPAt w)) (Lsyl anr anl))))
					(nx `(Lsyl sxb_natTE ,xT))
					(ac `(sylc (!! sxb_appCons i y z b a c d) (Lsyl sx_elOf ,xT) ,ll))
					(typ `(mpbird (Lsyl sx_indCong ,ac) (sylc sx_isList_Cons (Lsyl sx_elOf ,xT) (Lsyl anl ,ih))))
					(byt (tr `(Lsyl sxb_bytesEq ,ac) (n-cons nx `(Lsyl anl ,ih)) `(sylc ws_consEq2 ,refl (Lsyl anr ,ih))
						(sym `(sxn_syl3 (!! sxb_appConsS i b j k m w) (Lsyl ws_univ ,(n-set nx)) ,(n-seq ll) ,(n-seq 'anr)))
						`(Lsyl sxb_wsAppEq1 ,(sym (n-cons nx ll))))))
				`(Lsyl (!! sx_abE w v sxbr_apCong) @ !! sx_isListInd x l
					(ax_mp sxbr_apNil (ax_mp sx_Nil_set (!! sx_abI w v sxbr_apCong)))
					(exp @ exp @ sylc (!! sx_abI w v sxbr_apCong) ,cons-set (exp @ iand ,typ ,byt)))))
		(theorem F pub sxb_appT ((A B class)) #"sx_isList sxt_Nat A -> sx_isList sxt_Nat B -> sx_isList sxt_Nat (sxb_app A B)"
			'(exp @ Lsyl anl (Lmpd anr (Lsyl sxb_appInd anl))))
		(theorem F pub sxb_bytesApp ((A B class))
			#"sx_isList sxt_Nat A -> sx_isList sxt_Nat B -> sxb_bytes (sxb_app A B) = ws_app (sxb_bytes A) (sxb_bytes B)"
			'(exp @ Lsyl anr (Lmpd anr (Lsyl sxb_appInd anl))))))
