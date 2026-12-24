# The typing rules of the model on judgments with a certificate
(define-library (backend wasm proof rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth num pS)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof stack) F) backend/wasm/proof/stack:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/rules"))
		(import-unit F backend/wasm/proof/stack:F)

		(def F bwv_step ((M L B I A Z class) (dummy n u k set)) wff #"E. n E. u E. k (w32_effect M L B I n u /\ w32_pop A n k /\ Z = w32_cat u k)")
		# what a row of code C says
		(def F local bwv_by ((M L R W H B C A Z class) (dummy i set)) wff
			#"(C = mz /\ w32_sub A Z) \/ w32_frameOk W H B C A Z \/ E. i (w32_hasAt C mz i /\ w32_suffixOk M L R W H B i (seq_drop C u1) A Z)")
		(define F (congr-lemmas F '((w32_vec 1 #t) (w32_blockType 3 #t) (w32_if 3 #f) (w32_sig 2 #f) (w32_rev 1 #f) (seq_cons 2 #f))))

		(define mzSet '(La1i (xSetN pZeroNat)))
		(theorem F bwv_stackSet ((A class)) "w32_stack A -> xSet A" 'w32ex_stackSet)
		(theorem F bwv_jdgSet0 ((b c a z set)) "xSet (w32_jdg b c a z)" '(xSetP xSetS (xSetP xSetS (xSetP xSetS xSetS))))
		(theorem F bwv_jdgSet ((B C A Z class)) #"(w32_vec B /\ w32_vec C) /\ (w32_stack A /\ w32_stack Z) -> xSet (w32_jdg B C A Z)"
			(uses `((b (Lsyl ws_seqSet ,(pth 'anl 'anl))) (c (Lsyl ws_seqSet ,(pth 'anl 'anr))) (a (Lsyl bwv_stackSet ,(pth 'anr 'anl))) (z (Lsyl bwv_stackSet ,(pth 'anr 'anr))))
				'(xSet (w32_jdg b c a z)) 'bwv_jdgSet0))
		(theorem F bwv_rowIs ((M L R W H J class) (bound b c a z i set))
			#"w32_rowOk M L R W H J <-> E. b E. c E. a E. z (J = w32_jdg b c a z /\ w32_vec b /\ w32_vec c /\ w32_stack a /\ w32_stack z /\ ((c = mz /\ w32_sub a z) \/ w32_frameOk W H b c a z \/ E. i (w32_hasAt c mz i /\ w32_suffixOk M L R W H b i (seq_drop c u1) a z)))"
			'biid)
		(theorem F bwv_byIs ((M L R W H B C A Z class) (bound i set))
			#"bwv_by M L R W H B C A Z <-> (C = mz /\ w32_sub A Z) \/ w32_frameOk W H B C A Z \/ E. i (w32_hasAt C mz i /\ w32_suffixOk M L R W H B i (seq_drop C u1) A Z)"
			'biid)
		(theorem F bwv_rowI ((M L R W H B C A Z class) (bound b c a z i set))
			#"((w32_vec B /\ w32_vec C) /\ (w32_stack A /\ w32_stack Z)) /\ bwv_by M L R W H B C A Z -> w32_rowOk M L R W H (w32_jdg B C A Z)"
			(let ((hb (pth 'anl 'anl 'anl)) (hc (pth 'anl 'anl 'anr)) (ha (pth 'anl 'anr 'anl)) (hz (pth 'anl 'anr 'anr)))
				`(Lsyl (bi2i (!! bwv_rowIs b c a z i))
					,(puts `((b (Lsyl ws_seqSet ,hb)) (c (Lsyl ws_seqSet ,hc)) (a (Lsyl bwv_stackSet ,ha)) (z (Lsyl bwv_stackSet ,hz)))
						(λ (lf eqs) (lf '(and (and (and (and (and (= (w32_jdg B C A Z) (w32_jdg b c a z)) (w32_vec b)) (w32_vec c)) (w32_stack a)) (w32_stack z))
								(or (or (and (= c (mz)) (w32_sub a z)) (w32_frameOk W H b c a z)) (ex i (and (w32_hasAt c (mz) i) (w32_suffixOk M L R W H b i (seq_drop c (u1)) a z)))))
							`(iand (iand (iand (iand (iand ,same ,hb) ,hc) ,ha) ,hz) (Lsyl (bi1i (!! bwv_byIs i)) anr))))))))
		(theorem F bwv_byNil ((M L R W H B A Z class) (bound i set)) "w32_sub A Z -> bwv_by M L R W H B mz A Z"
			`(Lsyl (bi2i (!! bwv_byIs i)) (orld (orld (iand ,same Lid)))))
		(theorem F pub bwv_end ((M L R B A class)) #"w32_vec B /\ w32_stack A -> bwv_has M L R (w32_jdg B mz A A)"
			(let ((g '(iand (iand anl (La1i (w32ex_vecOf (! seq_emptySeq seq_univ)))) (iand anr anr))))
				`(Lsyl bwv_rule0 (iand (Lsyl bwv_jdgSet ,g) (Lsyl (!! bwv_rowI b c a z i) (iand ,g (Lsyl (!! bwv_byNil i) (Lsyl w32ex_subRefl anr))))))))

		# -- Code with a 1st instruction

		(theorem F bwv_consVec ((I C class)) #"xSet I /\ w32_vec C -> w32_vec (seq_cons I C)" '(Lsyl w32ex_vecOf (sylc ws_consSeq (Lsyl ws_univ anl) anr)))
		(theorem F bwv_headAt ((I C class) (bound i x set)) #"xSet I /\ w32_vec C -> E. i E. x (i = mz /\ x = I /\ bytes_at (seq_cons I C) i x)"
			`(!! bwv_put i ,mzSet (!! bwv_put x (Lsyl anl anl) (iand (iand (Lsyl anr anl) anr)
				(mpbird (sylc seq_consHead ,(pth 'anl 'anl 'anr) (Lsyl anr anl)) anr)))))
		(theorem F bwv_byIns ((M L R W H B I C A Z class) (bound i set)) #"(xSet I /\ w32_vec C) /\ w32_suffixOk M L R W H B I C A Z -> bwv_by M L R W H B (seq_cons I C) A Z"
			`(Lsyl (bi2i (!! bwv_byIs i)) (orrd (!! bwv_put i (Lsyl anl anl)
				(mpbird ,(rw `((i . anr) (D . (Lsyl w32ex_dropCons ,(pth 'anl 'anl 'anr)))) '(and (w32_hasAt E (mz) i) (w32_suffixOk M L R W H B i D A Z)) #f)
					(iand (Lsyl (!! bwv_headAt j x) (Lsyl anl anl)) (Lsyl anr anl)))))))
		# a rule for 1 instruction: 3 judgments X, Y and T that its row needs
		(theorem F bwv_insRule ((G wff) (M L R B I C A Z X Y T class) (bound w n set)
				(g #"G -> ((xSet I /\ w32_vec C) /\ w32_vec B) /\ (w32_stack A /\ w32_stack Z)")
				(x #"G -> bwv_has M L R X") (y #"G -> bwv_has M L R Y") (t #"G -> bwv_has M L R T")
				(r #"G /\ ((bwv_in w n X /\ bwv_in w n Y) /\ bwv_in w n T) -> w32_suffixOk M L R w n B I C A Z"))
			#"G -> bwv_has M L R (w32_jdg B (seq_cons I C) A Z)"
			(let ((all `(iand (iand (Lsyl ,(pth 'anl 'anr) g) (Lsyl bwv_consVec (Lsyl ,(pth 'anl 'anl) g))) (Lsyl anr g))))
				`(!! bwv_rule w n (Lsyl bwv_jdgSet ,all) x y t
					(Lsyl (!! bwv_rowI b c a z i) (iand (Lsyl ,all anl) (Lsyl (!! bwv_byIns i) (iand (Lsyl ,(pth 'anl 'anl) (Lsyl g anl)) r)))))))
		(theorem F bwv_sufIs ((M L R W H B I C A Z class) (bound n u k set))
			#"w32_suffixOk M L R W H B I C A Z <-> E. n E. u E. k (w32_effect M L B I n u /\ w32_pop A n k /\ w32_prior W H B C (w32_cat u k) Z) \/ (w32_transferOk M R I B A /\ E. u (w32_stack u /\ w32_prior W H B C u Z)) \/ w32_structured M W H I B C A Z"
			'biid)

		(theorem F bwv_goEx ((M L W H B I C A S Z class) (bound n u k set))
			#"w32_prior W H B C S Z -> E. n E. u E. k (w32_effect M L B I n u /\ w32_pop A n k /\ S = w32_cat u k) -> E. n E. u E. k (w32_effect M L B I n u /\ w32_pop A n k /\ w32_prior W H B C (w32_cat u k) Z)"
			`(!! eximd n (!! eximd u (!! eximd k (exp (iand (Lsyl anl anr) (mpbid ,(rw '((s . (Lsyl anr anr))) '(w32_prior W H B C s Z) #f) anl)))))))
		(theorem F bwv_goSuffix ((M L R W H B I C A S Z class) (bound n u k set)) #"bwv_step M L B I A S /\ w32_prior W H B C S Z -> w32_suffixOk M L R W H B I C A Z"
			'(Lsyl (bi2i (!! bwv_sufIs n u k)) (orld (orld (Lmpd anl (Lsyl (!! bwv_goEx n u k) anr))))))
		(theorem F pub bwv_goOn ((M L R B I C A S Z class))
			#"(((xSet I /\ w32_vec C) /\ w32_vec B) /\ (w32_stack A /\ w32_stack Z)) /\ (bwv_step M L B I A S /\ bwv_has M L R (w32_jdg B C S Z)) -> bwv_has M L R (w32_jdg B (seq_cons I C) A Z)"
			(let ((h '(Lsyl anr anr))) `(!! bwv_insRule w n anl ,h ,h ,h (Lsyl (!! bwv_goSuffix a b c) (iand ,(pth 'anl 'anr 'anl) (Lsyl anr anr))))))
		(theorem F bwv_leaveSuffix ((M L R W H B I C A S Z class) (bound n u k set))
			#"(w32_transferOk M R I B A /\ w32_stack S) /\ w32_prior W H B C S Z -> w32_suffixOk M L R W H B I C A Z"
			`(Lsyl (bi2i (!! bwv_sufIs n u k)) (orld (orrd (iand (Lsyl anl anl)
				,(puts '((u (Lsyl bwv_stackSet (Lsyl anr anl)))) (λ (lf eqs) (lf '(and (w32_stack u) (w32_prior W H B C u Z)) '(iand (Lsyl anr anl) anr)))))))))
		(theorem F pub bwv_leave ((M L R B I C A S Z class))
			#"(((xSet I /\ w32_vec C) /\ w32_vec B) /\ (w32_stack A /\ w32_stack Z)) /\ ((w32_transferOk M R I B A /\ w32_stack S) /\ bwv_has M L R (w32_jdg B C S Z)) -> bwv_has M L R (w32_jdg B (seq_cons I C) A Z)"
			(let ((h '(Lsyl anr anr))) `(!! bwv_insRule w n anl ,h ,h ,h (Lsyl (!! bwv_leaveSuffix a b c) (iand ,(pth 'anl 'anr 'anl) (Lsyl anr anr))))))

		# -- An `if` without a type

		(define zn '(xSetN pZeroNat))
		(theorem F bwv_revNil () "w32_rev mz = mz" '(mEqTr (ws_revEqN mEqId ws_lenEmpty) (mEqTr (Teqcom (ws_takeAll (seq_revSeq (! seq_emptySeq seq_univ)))) ws_takeZero)))
		(theorem F bwv_ifSet0 ((d e set)) "xSet (w32_if (w32_sig mz mz) d e)" (pS (num 2) (num 4) (pS zn zn) 'xSetS 'xSetS))
		(theorem F bwv_blockEmpty ((M class)) "w32_blockType M mz mz" (with-dummies (i t) '(iani w32ex_emptySig (orl (iani mEqId (orl mEqId))))))
		(theorem F bwv_oneFits () "paLT (ms mz) u10000" (proof (by lia)))
		(theorem F bwv_boolStack () "w32_stack (seq_cons u20 mz)"
			'(ax_mp (iani (ax_mp (iani (orl (! mEqId u20)) bwv_tysNil) bwv_tysCons) bwv_oneFits) bwv_stackOf))
		(theorem F bwv_popOne ((K class)) "w32_stack K -> w32_pop (seq_cons u20 K) (seq_cons u20 mz) K"
			`(mpbid ,(rw `((C . (mEqTrd (Lsyl bwv_catCons (iand (La1i (iani ,(num 32) w32ex_emptyStack)) Lid)) (Lsyl congr_seq_cons (iand ,same bwv_catNil))))) '(w32_pop C N K) #f)
				(Lsyl bwv_popCat (iand (La1i bwv_boolStack) Lid))))
		(theorem F bwv_strIs ((M W H I B C A Z class) (bound p r n u k q c d y set))
			#"w32_structured M W H I B C A Z <-> E. p E. r E. n E. u E. k E. q E. c E. y (y = w32_sig p r /\ w32_blockType M p r /\ u = w32_rev r /\ w32_prior W H (seq_cons q B) c (w32_rev p) u /\ w32_pop A n k /\ w32_prior W H B C (w32_cat u k) Z /\ ((I = w32_block y c /\ q = u /\ n = w32_rev p) \/ (I = w32_loop y c /\ q = w32_rev p /\ n = q) \/ E. d (I = w32_if y c d /\ q = u /\ n = seq_cons u20 (w32_rev p) /\ w32_prior W H (seq_cons q B) d (w32_rev p) u)))"
			'biid)
		(define rev '(La1i bwv_revNil))
		(define (arm p) `(mpbird ,(rw `((R . ,rev)) '(w32_prior W H Q D R (mz)) #f) ,p))
		(theorem F bwv_ifSuffix ((M W H B D E C K Z class) (bound p r n u k q c d y set))
			#"((w32_vec D /\ w32_vec E) /\ w32_stack K) /\ ((w32_prior W H (seq_cons mz B) D mz mz /\ w32_prior W H (seq_cons mz B) E mz mz) /\ w32_prior W H B C K Z) -> w32_structured M W H (w32_if (w32_sig mz mz) D E) B C (seq_cons u20 K) Z"
			(let ((k (pth 'anl 'anr)) (vd (pth 'anl 'anl 'anl)) (ve (pth 'anl 'anl 'anr)))
				`(Lsyl (bi2i (!! bwv_strIs p r n u k q c d y))
					,(puts `((p ,mzSet) (r ,mzSet) (n (La1i (ax_mp bwv_boolStack bwv_stackSet))) (u ,mzSet) (k (Lsyl bwv_stackSet ,k)) (q ,mzSet) (c (Lsyl ws_seqSet ,vd)) (y (La1i (xSetP ,zn ,zn))))
						(λ (lf eqs)
							`(iand ,(lf '(and (and (and (and (and (= y (w32_sig p r)) (w32_blockType M p r)) (= u (w32_rev r))) (w32_prior W H (seq_cons q B) c (w32_rev p) u)) (w32_pop A n k)) (w32_prior W H B C (w32_cat u k) Z))
									`(iand (iand (iand (iand (iand ,same (La1i bwv_blockEmpty)) (opsSym ,rev)) ,(arm (pth 'anr 'anl 'anl))) (Lsyl bwv_popOne ,k))
										(mpbird ,(rw `((c . (Lsyl bwv_catNil ,k))) '(w32_prior W H B C c Z) #f) (Lsyl anr anr))))
								(orrd ,(lf '(ex d (and (and (and (= I (w32_if y c d)) (= q u)) (= n (seq_cons (u20) (w32_rev p)))) (w32_prior W H (seq_cons q B) d (w32_rev p) u)))
									`(!! bwv_put d (Lsyl ws_seqSet ,ve) (mpbird ,(rw '((d . anr)) '(and (and (and (= I (w32_if y c d)) (= q u)) N) (w32_prior W H Q d R (mz))) #f)
										(Lsyl (iand (iand (iand ,same ,same) (Lsyl congr_seq_cons (iand ,same (opsSym ,rev)))) ,(arm (pth 'anr 'anl 'anr))) anl)))))))))))
		(theorem F pub bwv_ifRule ((M L R B D E C K Z class))
			#"(((w32_vec D /\ w32_vec E) /\ w32_vec C) /\ w32_vec B) /\ ((w32_stack K /\ w32_stack (seq_cons u20 K)) /\ w32_stack Z) -> (bwv_has M L R (w32_jdg (seq_cons mz B) D mz mz) /\ bwv_has M L R (w32_jdg (seq_cons mz B) E mz mz)) /\ bwv_has M L R (w32_jdg B C K Z) -> bwv_has M L R (w32_jdg B (seq_cons (w32_if (w32_sig mz mz) D E) C) (seq_cons u20 K) Z)"
			(let ((g (λ (p) `(Lsyl ,p anl))) (vs (pth 'anl 'anl 'anl)))
				`(exp (!! bwv_insRule w n
					(iand (iand (iand ,(uses `((d (Lsyl ws_seqSet (Lsyl anl ,(g vs)))) (e (Lsyl ws_seqSet (Lsyl anr ,(g vs))))) '(xSet (w32_if S d e)) 'bwv_ifSet0)
							,(g (pth 'anl 'anl 'anr))) ,(g (pth 'anl 'anr))) (iand ,(g (pth 'anr 'anl 'anr)) ,(g (pth 'anr 'anr))))
					,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr)
					(Lsyl (bi2i (!! bwv_sufIs a b c)) (orrd (Lsyl (!! bwv_ifSuffix p r n1 u k q c1 d y) (iand (iand ,(g (g vs)) ,(g (g (pth 'anr 'anl 'anl)))) anr))))))))

		# -- Bodies

		(theorem F bwv_widthsVec ((P class)) "w32_widths P -> seq_of P (w32_len P) seq_univ" (with-dummies (t) '(Lsyl ws_univSeq anl)))
		(theorem F bwv_rowsCast ((M X C class) (w r l set) (bound i j set))
			#"r = mz /\ l = X -> (E. i w32_hasAt w i (w32_jdg (bytes_one mz) C mz mz) /\ A. i A. j (bytes_at w i j -> w32_rowOk M X mz w i j)) -> (E. i w32_hasAt w i (w32_jdg (bytes_one r) C mz r) /\ A. i A. j (bytes_at w i j -> w32_rowOk M l r w i j))"
			`(Lsyl Lbi2 ,(rw '((r . anl) (l . anr))
				'(and (ex i (w32_hasAt w i (w32_jdg (bytes_one r) C (mz) r))) (all i (all j (imp (bytes_at w i j) (w32_rowOk M l r w i j))))) #f)))
		(theorem F bwv_bodyRows ((M P L C class) (bound w r l i j set))
			#"(w32_widths P /\ w32_widths L) /\ bwv_has M (w32_cat P L) mz (w32_jdg (bytes_one mz) C mz mz) -> E. w E. r E. l (r = w32_rev mz /\ l = w32_cat P L /\ w32_vec w /\ E. i (w32_hasAt w i (w32_jdg (bytes_one r) C mz r)) /\ A. i A. j (bytes_at w i j -> w32_rowOk M l r w i j))"
			`(Lmpd (Lsyl (!! bwv_hasRows w i j) anr) (!! eximd w (exp
				,(puts `((r ,mzSet) (l (Lsyl ws_seqSet (sylc ws_appSeq (Lsyl bwv_widthsVec ,(pth 'anl 'anl 'anl)) (Lsyl bwv_widthsVec ,(pth 'anl 'anl 'anr))))))
					(λ (lf eqs)
						(let ((rows `(Lmpd (Lsyl (iand ,(pth 'anr 'anl 'anr) (Lsyl anr anr)) ,(up 2)) (Lsyl (!! bwv_rowsCast i j) (iand ,(at 2 1) anr)))))
							`(iand (iand ,(lf '(and (and (= r (w32_rev (mz))) (= l (w32_cat P L))) (w32_vec w))
									`(iand (iand (opsSym ,rev) ,same) ,(pth 'anr 'anl 'anl))) (Lsyl anl ,rows)) (Lsyl anr ,rows)))))))))
		(theorem F pub bwv_body ((M P L C class))
			#"(w32_widths P /\ w32_widths L) /\ bwv_has M (w32_cat P L) mz (w32_jdg (bytes_one mz) C mz mz) -> w32_bodyOk M P mz L C"
			'(iand (iand (iand (Lsyl anl anl) (La1i w32ex_emptyWidths)) (Lsyl anr anl)) (!! bwv_bodyRows w r l i j)))
))
