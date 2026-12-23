# Small texts that are in the grammar, and one that is not
(define-library (frontend sx text example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic word lia) lia-add lia-mul)
		(prefix (only (frontend sx text rules) F) frontend/sx/text/rules:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/example"))
		(import-unit F frontend/sx/text/rules:F)

		# -- The numbers of SX, from the bits up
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
				((odd? k) (list 'sxeNat1 (num (quotient k 2))))
				(else (list 'sxeNat0 (num (quotient k 2)) (ne (quotient k 2) 0)))))

		# -- Texts as lists of octets. All proofs are of G -> .., for any G
		(define (n k) (list 'La1i (num-set k)))
		(define (text cs) (foldr (λ (c r) `(sylc sxrSeqCons ,(n c) ,r)) '(La1i sxrSeq0) cs))
		(define (tset cs) (list 'Lsyl 'sxrSeqSet (text cs)))
		# the octets that end a name here: a space and `)`
		(define (inner-cases d)
			(lets ((is (λ (b) (leaf (not= d b 'anl 'anr)))) (in (λ (b e) (leaf (outside d b e 'anl 'anr)))))
				`(eori (eori (eori (eori ,(in 97 122) ,(in 65 90)) ,(is 95)) ,(in 48 57))
					(eori (eori ,(is 42) ,(is 43)) (eori ,(is 45) (eori ,(is 62) ,(is 63)))))))
		(theorem F sxeInner41 ((C class) (Q wff)) #"sxt_inner C -> C = sxt_close -> Q" (inner-cases 41))
		(theorem F sxeInner32 ((C class) (Q wff)) #"sxt_inner C -> C = sxt_space -> Q" (inner-cases 32))
		(define (stop cs)
			(if (null? cs) '(La1i (!! nexi c @ !! nexi k @ mt (opsSym anl) (sxrConsNe xSetS)))
				`(La1i (!! nexi c @ !! nexi k @ ax_mp
					(sylc ,(if (= (car cs) 41) 'sxeInner41 'sxeInner32) anr (sylc sxrHead ,(text (cdr cs)) (opsSym anl))) inot))))
		# the value of a digit, and that it is one
		(define (value b c) (cond ((= b 256) c) ((< c 58) (- c 48)) (else (- c 87))))
		(define (letter c) `(orld (orld ,(within 97 c 122))))
		(define (digit b c)
			(cond
				((= b 256) (nth-or 0 3 `(iand ,refl (iand (orld (orld ,(letter c))) ,refl))))
				((< c 58)
					(nth-or 1 3 `(iand ,(list (if (= b 10) 'orld 'orrd) refl) (iand ,(within 48 c 57) (opsSym (La1i ,(lia-add (- c 48) 48)))))))
				(else
					(nth-or 2 3 `(iand ,refl (orld (iand ,(within 97 c 102) ,(to `(La1i ,(lia-add c 10)) `(La1i ,(lia-add (- c 87) 97))))))))))
		(define (number b n cs) (fold (λ (n c) (+ (* b n) (value b c))) n cs))
		# the digits CS behind the number K, then REST
		(define (run b k cs rest)
			(if (null? cs) `(!! sxrStop c k ,(n b) ,(n k) ,(text rest) ,(stop rest))
				(lets ((c (car cs)) (v (value b c)) (l (+ (* b k) v)))
					`(sxrMore ,(n b) ,(n k) ,(n c) ,(n v) ,(text (append (cdr cs) rest)) ,(n (number b l (cdr cs))) ,(tset rest)
						(La1i (Teqtr (Taddeq1 ,(lia-mul b k)) ,(lia-add (* b k) v))) ,(digit b c) ,(run b l (cdr cs) rest)))))
		(define (nat-set k) `(La1i (ax_mp (ax_mp ,(num k) anl) sx_indSet)))
		(define (name cs rest)
			(let ((k (number 256 0 cs)))
				`(sxrAtomName ,(n (car cs)) ,(tset (append (cdr cs) rest)) ,(n k) ,(nat-set k) ,(letter (car cs)) (La1i ,(num k))
					,(run 256 (car cs) (cdr cs) rest))))
		(define (numeral b cs rest)
			(lets ((k (number b 0 cs)) (c (car cs)) (v (value b c)))
				`(,(if (= b 10) 'sxrAtomDecimal 'sxrAtomHex) ,(n c) ,(tset (append (cdr cs) rest)) ,(n v) ,(n k) ,(nat-set k) ,(digit b c)
					,@(if (= b 10) (list (within 48 c 57)) '()) (La1i ,(num k)) ,(run b v (cdr cs) rest))))

		(define nil '(La1i (ax_mp sx_dNil_set Lid)))
		(define (cell a d) `(sylc sx_dPair_set ,a ,d))
		(define (dname k) `(Lsyl sx_dName_set ,(nat-set k)))
		(define (dnumber k) `(Lsyl sx_dNumber_set ,(nat-set k)))
		(define none `(sxrNone ,(text '())))
		(theorem F pub sxe_empty () #"sxt_text bytes_empty sx_dNil" `(ax_mp tru ,none))
		(theorem F pub sxe_unit () #"sxt_text (seq_cons sxt_open (seq_cons sxt_close bytes_empty)) (sx_dPair sx_dNil sx_dNil)"
			`(ax_mp tru (sxrList ,(text '(41)) ,nil ,(tset '()) ,nil ,(tset '()) (sxrNone ,(text '(41))) ,none)))
		(theorem F pub sxe_list ()
			#"sxt_text (seq_cons sxt_open (seq_cons sxt_a (seq_cons sxt_close (seq_cons sxt_hash bytes_empty)))) (sx_dPair (sx_dPair (sx_dName (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z)))))))) sx_dNil) sx_dNil)"
			`(ax_mp tru (sxrList ,(text '(97 41 35)) ,(cell (dname 97) nil) ,(tset '(35)) ,nil ,(tset '())
				(sxrAtom ,(tset '(97 41 35)) ,(dname 97) ,(tset '(41 35)) ,nil ,(tset '(41 35)) ,(name '(97) '(41 35)) (sxrNone ,(text '(41 35))))
				(sxrComment ,(text '()) ,(tset '()) ,nil ,(tset '()) (La1i sxrNoteEmpty) ,none))))

		(def F sxe_quote () class
			#"sx_dName (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))))))))))))))))))))))))))))))))))))")
		(def F sxe_1 () class #"Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1))))")
		(def F sxe_2 () class #"Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))")
		(theorem F sxeQuote () #"sxt_atom sxt_quote sxe_quote bytes_empty" `(ax_mp tru ,(name '(113 117 111 116 101) '())))
		(theorem F pub sxe_marked ()
			#"sxt_text (seq_cons sxt_tick (seq_cons sxe_1 (seq_cons sxe_2 (seq_cons sxt_space (seq_cons sxt_hash (seq_cons sxt_space (seq_cons sxt_lf (seq_cons sxt_hash (seq_cons sxt_x (seq_cons sxe_1 (seq_cons sxt_f bytes_empty))))))))))) (sx_dPair (sx_dPair sxe_quote (sx_dPair (sx_dNumber (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) sx_dNil)) (sx_dPair (sx_dNumber (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))) sx_dNil))"
			(lets ((hex '(35 120 49 102)) (line (cons 32 (cons 10 hex))) (rest (cons 32 (cons 35 line))) (d31 (cell (dnumber 31) nil)) (end (tset '())))
				`(ax_mp tru (sxrMark ,(n 39) ,(dname #x71756f7465) ,(text (cons 49 (cons 50 rest))) ,(dnumber 12) ,d31 ,end
					(orld (iand ,refl (La1i sxeQuote)))
					(sxrAtom ,(tset (cons 49 (cons 50 rest))) ,(dnumber 12) ,(tset rest) ,d31 ,end ,(numeral 10 '(49 50) rest)
						(sxrBlank ,(n 32) ,(text (cdr rest)) ,d31 ,end (orrd (orld ,refl))
							(sxrComment ,(text line) ,(tset hex) ,d31 ,end
								(sxrNoteStart ,(text (cdr line)) (orld ,refl)
									(sxrNoteMore ,(n 32) ,(text (cdr line)) ,(tset hex) (La1i (ax_mp (eori ,(not= 32 10 refl 'Lid) ,(not= 32 13 refl 'Lid)) inot))
										(sxrNoteLine ,(n 10) ,(text hex) (orld ,refl))))
								(sxrAtom ,(tset hex) ,(dnumber 31) ,end ,nil ,end ,(numeral 16 '(49 102) '()) ,none))))))))

		# -- `)` is no text: no rule has it as the start of a text that is read to its end
		(theorem F sxeCloseIs ((X K class) (Q wff) (hx #"xSet X") (h #"~ X = sxt_close")) #"seq_cons X K = seq_cons sxt_close bytes_empty -> Q"
			`(!! opsUse c (La1i hx) @ sylc absurd (La1i h) @ mEqTrd (opsSym anr) (sylc sxrHead (La1i sxrSeq0) (mEqTrd (Lsyl seq_consCongX anr) anl))))
		(define (close e) `(sylc sxrHead (La1i sxrSeq0) ,e))
		(theorem F sxeCloseAtom ((K X J class) (Q wff)) #"sxt_atom K X J -> K = seq_cons sxt_close bytes_empty -> Q"
			(let ((e (tr2 (fst 'anr) 'anl)))
				`(Lsyl
					,(el-ex '(c1 k1 n1 x1)
						`(Lsyl (eori (eori ,(leaf `(sylc sxeInner41 (orld (orld ,(fst (snd 'anr)))) ,(close e)))
								,(leaf `(sylc sxeInner41 (orld (orrd ,(fst (snd 'anr)))) ,(close e))))
							,(leaf `(Lsyl (sxeCloseIs ,(num-set 35) ,(ne 35 41)) ,e))) anr))
					(bi1i (!! sxrAtomAt c1 v1 k1 n1 x1)))))
		(theorem F sxeCloseBlank ((C class) (Q wff)) #"C = sxt_tab \/ (C = sxt_space \/ sxt_lineEnd C) -> C = sxt_close -> Q"
			(let ((is (λ (b) (leaf (not= 41 b 'anl 'anr)))))
				`(eori ,(is 9) (eori ,(is 32) (eori ,(is 10) ,(is 13))))))
		(theorem F sxeCloseMark ((C W class) (Q wff)) #"sxt_mark C W -> C = sxt_close -> Q"
			(let ((is (λ (b) (leaf (not= 41 b 'anl (fst 'anr))))))
				`(eori ,(is 39) (eori ,(is 44) ,(is 96)))))
		(theorem F sxeCloseStep ((bound x i z set) (d y set) (Q wff))
			#"iterEdge i y sxt_datumsRule -> y = pr (seq_cons sxt_close bytes_empty) (pr d bytes_empty) -> Q"
			# the context of a case is y = <`)`, ..> and the case, where P proves y = <X, ..>: that X = `)`
			(lets ((end '(ax_mp sxrSeq0 sxrSeqSet)) (nil '(ax_mp sx_dNil_set Lid))
					(text `(ax_mp (ax_mp sxrSeq0 (ax_mp ,(num-set 41) sxrSeqCons)) sxrSeqSet))
					(start (λ (p) `(sylc sxrFst (La1i ,text) ,(tr2 p 'anl)))))
				`(Lsyl
					(eori (eori (eori (eori (eori
						,(el-ex '(i1) (leaf
							`(sylc absurd (La1i (sxrConsNe ,(num-set 41))) (mEqTrd (opsSym ,(start (snd 'anr)))
								,(snd (list 'xInjD nil 'xSetS 'xSetS end
									(snd (list 'xInjD 'xSetS (list 'xSetP nil 'xSetS) text (list 'xSetP 'xSetS end) (tr2 (snd 'anr) 'anl)))))))))
						,(el-ex '(c1 i1 d1 j1) (leaf `(sylc sxeCloseBlank ,(snd (fst 'anr)) ,(close (start (snd 'anr)))))))
						,(el-ex '(k1 i1 d1 j1) (leaf `(Lsyl (sxeCloseIs ,(num-set 35) ,(ne 35 41)) ,(start (snd 'anr))))))
						,(el-ex '(k1 x1 i1 d1 j1) (leaf `(sylc sxeCloseAtom ,(snd (fst 'anr)) ,(start (snd 'anr))))))
						,(el-ex '(k1 e1 i1 d1 j1) (leaf `(Lsyl (sxeCloseIs ,(num-set 40) ,(ne 40 41)) ,(start (snd 'anr))))))
						,(el-ex '(c1 x1 i1 e1 d1 j1) (leaf `(sylc sxeCloseMark ,(snd (fst 'anr)) ,(close (start (snd 'anr)))))))
					(bi1i (!! sxrDatumsAt c1 d1 e1 i1 j1 k1 n1 x1)))))
		(theorem F sxeCloseInd ((d set) (bound x set) (X class))
			#"sx_ind sxt_datumsRule X -> X e. {x | ~ x = pr (seq_cons sxt_close bytes_empty) (pr d bytes_empty)}"
			'(!! sx_indInd2 i y z @ La1i @ Lsyl (bi2i (!! mBeta x @ noteqd @ Lsyl Teqeq1 (bi2i mSetEq))) @ Lsyl inot @ !! sxeCloseStep x i z))
		(theorem F pub sxe_close ((d set)) #"~ sxt_text (seq_cons sxt_close bytes_empty) d"
			`(ax_mp (sylc absurd (Lsyl (!! sx_abE x w (noteqd Teqeq1)) (!! sxeCloseInd x)) (La1i mEqId)) inot))))
