# Small texts that are in the grammar, and one that is not
(define-library (frontend sx text example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx text literal) n text tset name numeral nat-set)
		(prefix (only (frontend sx text literal) F) frontend/sx/text/literal:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/example"))
		(import-unit F frontend/sx/text/literal:F)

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
						`(Lsyl (eori (eori ,(leaf `(sylc sxlInner41 (orld (orld ,(fst (snd 'anr)))) ,(close e)))
								,(leaf `(sylc sxlInner41 (orld (orrd ,(fst (snd 'anr)))) ,(close e))))
							,(leaf `(Lsyl (sxeCloseIs ,(num-set 35) ,(ne 35 41)) ,e))) anr))
					(bi1i (!! sxrAtomAt c1 v1 k1 n1 x1)))))
		(theorem F sxeCloseBlank ((C class) (Q wff)) #"C = sxt_tab \/ (C = sxt_space \/ sxt_lineEnd C) -> C = sxt_close -> Q"
			(let ((is (λ (b) (leaf (not= 41 b 'anl 'anr)))))
				`(eori ,(is 9) (eori ,(is 32) (eori ,(is 10) ,(is 13))))))
		(theorem F sxeCloseMark ((C W class) (Q wff)) #"sxt_mark C W -> C = sxt_close -> Q"
			(let ((is (λ (b) (leaf (not= 41 b 'anl (fst 'anr))))))
				`(eori ,(is 39) (eori ,(is 44) ,(is 96)))))
		(theorem F sxeCloseStep ((bound x i z set) (d y set) (Q wff))
			#"iterEdge i y sxt_datumsRule -> y = ws_pr (seq_cons sxt_close bytes_empty) (ws_pr d bytes_empty) -> Q"
			# the context of a case is y = <`)`, ..> and the case, where P proves y = <X, ..>: that X = `)`
			(let ((start (λ (p) (fst `(Lsyl ws_prInj ,(tr2 p 'anl))))))
				`(Lsyl
					(eori (eori (eori (eori (eori
						,(el-ex '(i1) (leaf
							`(sylc absurd (La1i (sxrConsNe ,(num-set 41))) (mEqTrd (opsSym ,(start (snd 'anr)))
								,(snd `(Lsyl ws_prInj ,(snd `(Lsyl ws_prInj ,(tr2 (snd 'anr) 'anl)))))))))
						,(el-ex '(c1 i1 d1 j1) (leaf `(sylc sxeCloseBlank ,(snd (fst 'anr)) ,(close (start (snd 'anr)))))))
						,(el-ex '(k1 i1 d1 j1) (leaf `(Lsyl (sxeCloseIs ,(num-set 35) ,(ne 35 41)) ,(start (snd 'anr))))))
						,(el-ex '(k1 x1 i1 d1 j1) (leaf `(sylc sxeCloseAtom ,(snd (fst 'anr)) ,(start (snd 'anr))))))
						,(el-ex '(k1 e1 i1 d1 j1) (leaf `(Lsyl (sxeCloseIs ,(num-set 40) ,(ne 40 41)) ,(start (snd 'anr))))))
						,(el-ex '(c1 x1 i1 e1 d1 j1) (leaf `(sylc sxeCloseMark ,(snd (fst 'anr)) ,(close (start (snd 'anr)))))))
					(bi1i (!! sxrDatumsAt c1 d1 e1 i1 j1 k1 n1 x1)))))
		(theorem F sxeCloseInd ((d set) (bound x set) (X class))
			#"sx_ind sxt_datumsRule X -> X e. {x | ~ x = ws_pr (seq_cons sxt_close bytes_empty) (ws_pr d bytes_empty)}"
			'(!! sx_indInd2 i y z @ La1i @ Lsyl (bi2i (!! mBeta x @ noteqd @ Lsyl Teqeq1 (bi2i mSetEq))) @ Lsyl inot @ !! sxeCloseStep x i z))
		(theorem F pub sxe_close ((d set)) #"~ sxt_text (seq_cons sxt_close bytes_empty) d"
			`(ax_mp (sylc absurd (Lsyl (!! sx_abE x w (noteqd Teqeq1)) (!! sxeCloseInd x)) (La1i mEqId)) inot))))
