# Transpiled once from R3.1.3/yair/irCat.mm1 at 2e9842bb916d; this is the source
(define-library (model yair irCat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair irData) F) model/yair/irData:))
	(export F catS catNe nexN catNegF catNegF2 catNegD catNegAll catNegAll%m catSel catSel%m ei pq tyTab tyNeg tyProof catH2 catDec catH3f vTab valNeg anlN gAt eqAt seqAt eexN catLen catExN catEiN orIn dF dF2 dQ lcong qP fP fP2 bS gTab rTab nSem semNeg semNeg%m gNeg rNeg semSingle semPair bsL3 semArith semFin semUnary psS gW)
	(begin
		(define F (unit "model/yair/irCat"))
		(import-unit F model/yair/irData:F)
		(theorem F ir_catS1 () #"ir_isSet ir_n1"
			'(ax_mp ir_czIsSet @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS2 () #"ir_isSet ir_n2"
			'(ax_mp ir_catS1 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS3 () #"ir_isSet ir_n3"
			'(ax_mp ir_catS2 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS4 () #"ir_isSet ir_n4"
			'(ax_mp ir_catS3 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS5 () #"ir_isSet ir_n5"
			'(ax_mp ir_catS4 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS6 () #"ir_isSet ir_n6"
			'(ax_mp ir_catS5 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS7 () #"ir_isSet ir_n7"
			'(ax_mp ir_catS6 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS8 () #"ir_isSet ir_n8"
			'(ax_mp ir_catS7 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS9 () #"ir_isSet ir_n9"
			'(ax_mp ir_catS8 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS10 () #"ir_isSet ir_n10"
			'(ax_mp ir_catS9 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS14 () #"ir_isSet ir_n14"
			'(ir_sIsSet ir_n13IsSet))
		(theorem F ir_catS15 () #"ir_isSet ir_n15"
			'(ir_sIsSet ir_catS14))
		(theorem F ir_catPS ((a b set)) #"ir_isSet (ir_pair a b)"
			'(ax_mp ir_setIsSet @ ax_mp ir_setIsSet ir_pairIsSet))
		(theorem F ir_catZNe ((A class)) #"~ cz = ir_s A"
			'(mt ir_eqcom @ ax_mp ir_czIsSet ir_pairNeCz))
		(theorem F ir_catSNe ((A B class) (h #"~ A = B") (hA #"ir_isSet A") (hB #"ir_isSet B"))
			#"~ ir_s A = ir_s B"
			'(mt (Lsyl anr @ ax_mp hB @ ax_mp ir_czIsSet @ ax_mp hA @ ax_mp ir_czIsSet ir_pairInjC) h))
		(theorem F ir_catEqR ((A B C class)) #"A = B -> (C = A <-> C = B)"
			'(ibid (Lcom12 ir_eqtr) (exp @ sylc ir_eqtr anr (Lsyl ir_eqcom anl))))
		(theorem F ir_catElCong ((A B P class)) #"A = B -> (A e. P <-> B e. P)"
			'(!! exeqd aux1 @ aneq1d ir_catEqR))
		(theorem F ir_catRe ((f set) (T B D class)) #"f = ir_pair T B -> D = B -> f = ir_pair T D"
			'(exp @ sylc ir_eqtr anl @ sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))
		# Two pairs with distinct heads
		(theorem F ir_catNe ((A B C D class) (f set) (h #"~ A = C") (hA #"ir_isSet A") (hC #"ir_isSet C"))
			#"ir_isSet B -> ir_isSet D -> f = ir_pair A B -> ~ f = ir_pair C D"
			'(exp @ exp @ mtd (La1i h) @ exp @ Lsyl anl @ Lmpd (sylc ir_eqtr (Lsyl ir_eqcom anlr) anr) @ Lmpd
				(Lsyl anlr anl) @ Lmpd (La1i hC) @ Lmpd (Lsyl anll anl) @ La1i @ ax_mp hA ir_pairInjC))
		# Two pairs with distinct tails
		(theorem F ir_catNe2 ((A B C D class) (f set) (h #"~ B = D") (hB #"ir_isSet B") (hD #"ir_isSet D"))
			#"ir_isSet A -> ir_isSet C -> f = ir_pair A B -> ~ f = ir_pair C D"
			'(exp @ exp @ mtd (La1i h) @ exp @ Lsyl anr @ Lmpd (sylc ir_eqtr (Lsyl ir_eqcom anlr) anr) @ Lmpd
				(La1i hD) @ Lmpd (Lsyl anlr anl) @ Lmpd (La1i hB) @ Lmpd (Lsyl anll anl) @ La1i ir_pairInjC))
		(theorem F ir_catArg ((T B D class) (f set) (hT #"ir_isSet T"))
			#"ir_isSet B -> ir_isSet D -> f = ir_pair T B -> f = ir_pair T D -> D = B"
			'(exp @ exp @ exp @ Lsyl anr @ Lmpd (sylc ir_eqtr (Lsyl ir_eqcom anr) anlr) @ Lmpd (Lsyl anll anl)
				@ Lmpd (La1i hT) @ Lmpd (Lsyl anlr anl) @ La1i @ ax_mp hT ir_pairInjC))
		(theorem F ir_catExd
			((bound x set) (G wff) (A class) (p (wff x)) (t wff) (h1 #"G -> ir_isSet A")
				(h2 #"G -> p -> x = A") (h3 #"G /\ x = A -> (p <-> t)"))
			#"G -> (E. x p <-> t)"
			'(ibid (Lcom12 @ eex @ Lcom12 @ exp @ mpbid (Lsyl h3 @ iand anl (imp h2)) anr)
				(exp @ Lmpd (Lsyl h1 anl) @ eximd @ exp @ mpbird (Lsyl h3 @ iand anll anr) anlr)))
		(define (catS k)
			(mm1-nth k
				'(ir_czIsSet ir_catS1 ir_catS2 ir_catS3 ir_catS4 ir_catS5 ir_catS6 ir_catS7 ir_catS8 ir_catS9
					ir_catS10 ir_n11IsSet ir_n12IsSet ir_n13IsSet ir_catS14 ir_catS15)))
		# proof of `~ n_i = n_j`, with `n_0 = cz`
		(define (catNe i j)
			(if (< i j)
				(if (= i 0) 'ir_catZNe `(ir_catSNe ,(catNe (- i 1) (- j 1)) ,(catS (- i 1)) ,(catS (- j 1))))
				`(mt ir_eqcom ,(catNe j i))))
		(define (nexN k p) (if (= k 0) p `(nexd ,(nexN (- k 1) p))))
		# `G -> ~ f = ir_pair n_j D` from `gF: G -> f = ir_pair n_i B`, `gB: G -> ir_isSet B`
		(define (catNegF gF gB i j sD)
			`(Lmpd ,gF (Lmpd (La1i ,sD) (Lmpd ,gB (La1i (ir_catNe ,(catNe i j) ,(catS i) ,(catS j)))))))
		# the same for a tail mismatch under the head `n_a`, tails `n_i`, `n_j`
		(define (catNegF2 gF a i j)
			`(Lmpd ,gF
				(Lmpd (La1i ,(catS a))
					(Lmpd (La1i ,(catS a)) (La1i (ir_catNe2 ,(catNe i j) ,(catS i) ,(catS j)))))))
		# a disjunct `E. x1 .. xk C` whose projection `C -> f = ..` is `proj` (or none)
		(define (catNegD k proj negF) (nexN k (if proj `(mtd ,negF (La1i ,proj)) negF)))
		(define (catNegAll neg k)
			(if (= k 1) (neg 1) `(sylibr notor (iand ,(catNegAll neg (- k 1)) ,(neg k)))))
		(define (catNegAll%m neg k)
			(mm1-lazy
				(if (= k 1) (mm1-call neg 1)
					(tac-bind (catNegAll%m neg (- k 1))
						(lambda (%u1)
							(tac-bind (mm1-call neg k)
								(lambda (%u2) (tac-return `(sylibr notor (iand ,%u1 ,%u2))))))))))
		# `G -> (D1 \/ .. \/ Dn <-> R)` from `G -> ~ Dj` (j /= i) and `pos: G -> (Di <-> R)`
		(define (catSel neg n i pos)
			(if (= n i) (if (= n 1) pos `(bitrd (Lsyl bior1 ,(catNegAll neg (- n 1))) ,pos))
				`(bitrd (Lsyl bior2 ,(neg n)) ,(catSel neg (- n 1) i pos))))
		(define (catSel%m neg n i pos)
			(mm1-lazy
				(if (= n i)
					(if (= n 1) (tac-return pos)
						(tac-bind (catNegAll%m neg (- n 1))
							(lambda (%u3) (tac-return `(bitrd (Lsyl bior1 ,%u3) ,pos)))))
					(tac-bind (mm1-call neg n)
						(lambda (%u4)
							(tac-bind (catSel%m neg (- n 1) i pos)
								(lambda (%u5) (tac-return `(bitrd (Lsyl bior2 ,%u4) ,%u5)))))))))
		(define ei '(La1i mEqId))
		(define (pq a b) `(sylc ir_pairEq ,a ,b))
		# opTy rows: tag, binders, projection to the `f` equation, setness of the tail
		(define tyTab
			'((0 1 anll ir_setIsSet) (1 1 anll ir_setIsSet) (2 0 anll ir_czIsSet) (3 0 anll ir_czIsSet)
				(4 0 anll ir_czIsSet) (5 0 anll ir_czIsSet) (6 0 anll ir_czIsSet) (7 1 anll ir_setIsSet)
				(11 0 anll ir_czIsSet) (8 2 an3l ir_catPS) (9 1 anll ir_setIsSet) (10 2 anll ir_catPS)
				(12 0 anll ir_czIsSet) (13 0 anll ir_czIsSet) (14 0 anll ir_czIsSet) (15 0 anll ir_czIsSet)))
		(define (tyNeg gF gB i)
			(lambda (j)
				(let ((%m5 (mm1-nth (- j 1) tyTab)))
					(cond
						((and (pair? %m5) (pair? (cdr %m5)) (pair? (cdr (cdr %m5)))
								(pair? (cdr (cdr (cdr %m5)))) (null? (cdr (cdr (cdr (cdr %m5))))))
							(let*
								((t (car %m5)) (k (car (cdr %m5))) (p (car (cdr (cdr %m5)))) (s (car (cdr (cdr (cdr %m5))))))
								(catNegD k p (catNegF gF gB i t s))))
						(else (error "match: no arm matches" %m5))))))
		(define (tyProof gF gB i pos)
			(mm1-lazy
				(catSel%m (tyNeg gF gB i) 16
					(if (= i 11) 9 (if (< i 8) (+ i 1) (if (< i 11) (+ i 2) (+ i 1)))) pos)))
		# `G -> C -> x = B` for a disjunct conjunction `C` with `f` projection `p`
		(define (catH2 gF gB p t sD)
			`(exp
				(Lmpd (Lsyl ,p anr)
					(Lmpd (Lsyl ,gF anl) (Lmpd (La1i ,sD) (Lmpd (Lsyl ,gB anl) (La1i (ir_catArg ,(catS t)))))))))
		(theorem F ir_catArg2 ((T B C D E class) (f set) (hT #"ir_isSet T"))
			#"ir_isSet B -> ir_isSet C -> ir_isSet D -> ir_isSet E -> f = ir_pair T (ir_pair B C) -> f = ir_pair T (ir_pair D E) -> D = B /\ E = C"
			'(exp @ exp @ exp @ exp @ exp @ Lmpd
				(Lmpd anr @ Lmpd anlr @ Lmpd (sylc ir_pairIsSet (Lsyl anllr anl) (Lsyl anlr anl)) @ Lmpd
					(sylc ir_pairIsSet (Lsyl an4l anl) (Lsyl an3lr anl)) @ La1i (ir_catArg hT)) @ Lmpd
				(Lsyl an3lr anl) @ Lmpd (Lsyl an4l anl) @ Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ La1i
				ir_pairInjC))
		# `G -> v' = v /\ s' = S` for a pair tail, from the two `f` equations and setness of `S`
		(define (catDec f1 f2 sC t)
			`(Lmpd ,f2
				(Lmpd ,f1
					(Lmpd (La1i ir_setIsSet)
						(Lmpd (La1i ir_setIsSet)
							(Lmpd ,sC (Lmpd (La1i ir_setIsSet) (La1i (ir_catArg2 ,(catS t))))))))))
		(define (catH3f fG) `(sylc ir_catRe (Lsyl ,fG anl) anr))
		# Static signatures of the catalog entries
		(theorem F ir_tyConst1 ((P L class) (f q r set))
			#"ir_isSet L -> f = ir_fConst1 L -> (ir_opTy P f q r <-> q = cz /\ r = ir_tWord ir_w1)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr 'anl 0
							`(ir_catExd anl ,(catH2 'anr 'anl 'anll 0 'ir_setIsSet)
								(bitrd (La1i anass) (Lsyl bian1 ,(catH3f 'anr)))))
						(lambda (%u7) (tac-return `(exp ,%u7)))))))
		(theorem F ir_tyConst64 ((P L class) (f q r set))
			#"ir_isSet L -> f = ir_fConst64 L -> (ir_opTy P f q r <-> q = cz /\ r = ir_tWord ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr 'anl 1
							`(ir_catExd anl ,(catH2 'anr 'anl 'anll 1 'ir_setIsSet)
								(bitrd (La1i anass) (Lsyl bian1 ,(catH3f 'anr)))))
						(lambda (%u9) (tac-return `(exp ,%u9)))))))
		(theorem F ir_tyEq64 ((P class) (f q r set))
			#"f = ir_fEq64 -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w1)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 2 '(bitrd (La1i anass) bian1)))))
		(theorem F ir_tyAdd64 ((P class) (f q r set))
			#"f = ir_fAdd64 -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 3 '(bitrd (La1i anass) bian1)))))
		(theorem F ir_tySub64 ((P class) (f q r set))
			#"f = ir_fSub64 -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 4 '(bitrd (La1i anass) bian1)))))
		(theorem F ir_tyZext8 ((P class) (f q r set))
			#"f = ir_fZext8 -> (ir_opTy P f q r <-> q = ir_l1 (ir_tWord ir_w8) /\ r = ir_tWord ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 5 '(bitrd (La1i anass) bian1)))))
		(theorem F ir_tyLoad8 ((P class) (f q r set))
			#"f = ir_fLoad8 -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tMem ir_w64) /\ r = ir_tWord ir_w8)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 6 '(bitrd (La1i anass) bian1)))))
		(theorem F pub ir_tyLtU64 ((P class) (f q r set))
			#"f = ir_fLtU64 -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w1)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 11 '(bitrd (La1i anass) bian1)))))
		(theorem F pub ir_tyTrunc8 ((P class) (f q r set))
			#"f = ir_fTrunc8 -> (ir_opTy P f q r <-> q = ir_l1 (ir_tWord ir_w64) /\ r = ir_tWord ir_w8)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 12 '(bitrd (La1i anass) bian1)))))
		(theorem F pub ir_tyShr32 ((P class) (f q r set))
			#"f = ir_fShr32 -> (ir_opTy P f q r <-> q = ir_l1 (ir_tWord ir_w64) /\ r = ir_tWord ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 13 '(bitrd (La1i anass) bian1)))))
		(theorem F pub ir_tyShl32 ((P class) (f q r set))
			#"f = ir_fShl32 -> (ir_opTy P f q r <-> q = ir_l1 (ir_tWord ir_w64) /\ r = ir_tWord ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 14 '(bitrd (La1i anass) bian1)))))
		(theorem F ir_tyLoad64 ((P class) (f q r set))
			#"f = ir_fLoad64 -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tMem ir_w64) /\ r = ir_tWord ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 15 '(bitrd (La1i anass) bian1)))))
		(theorem F ir_tyGet ((P E class) (f q r set))
			#"ir_isSet E -> f = ir_fGet E -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tTable ir_w64 E) /\ r = E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr 'anl 7
							`(ir_catExd anl ,(catH2 'anr 'anl 'anll 7 'ir_setIsSet)
								(bitrd (La1i anass) (bitrd (Lsyl bian1 ,(catH3f 'anr)) (aneqd (Lsyl ir_catEqR ,(pq ei (pq (pq ei (pq ei 'anr)) ei))) (Lsyl ir_catEqR anr))))))
						(lambda (%u20) (tac-return `(exp ,%u20)))))))
		(theorem F ir_tyAddr ((bound b set) (P S class) (f q r v set))
			#"ir_isSet S -> f = ir_fAddr v S -> (ir_opTy P f q r <-> q = cz /\ r = ir_tCode S /\ E. b ir_block v S b e. P)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind
						(tyProof 'anr '(Lsyl (ax_mp ir_setIsSet ir_pairIsSet) anl) 8
							`(ir_catExd (La1i ir_setIsSet)
								(Lcom12 (eex (Lcom12 (exp (Lsyl anl ,(catDec '(Lsyl anr anl) '(Lsyl an3l anr) '(Lsyl anl anl) 8))))))
								(ir_catExd (Lsyl anl anl) (exp (Lsyl anr ,(catDec '(Lsyl anr anll) '(Lsyl an3l anr) '(Lsyl anl anll) 8))) (bitrd (La1i (bitr (aneq1i anass) anass)) (bitrd (Lsyl bian1 (sylc ir_catRe (Lsyl anr anll) ,(pq 'anlr 'anr))) (aneqd (aneq2d (Lsyl ir_catEqR ,(pq ei 'anr))) (exeqd (Lsyl ir_catElCong ,(pq 'anlr (pq 'anr ei))))))))))
						(lambda (%u22) (tac-return `(exp ,%u22)))))))
		(theorem F ir_tyMem ((P class) (f q r h set))
			#"f = ir_fMem h -> (ir_opTy P f q r <-> q = cz /\ r = ir_tMem ir_w64)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tyProof 'Lid '(La1i ir_setIsSet) 9
						`(ir_catExd (La1i ir_setIsSet) ,(catH2 'Lid '(La1i ir_setIsSet) 'anll 9 'ir_setIsSet)
							(bitrd (La1i anass) (Lsyl bian1 ,(catH3f 'Lid))))))))
		(theorem F ir_tyTable ((P E class) (f q r h set))
			#"ir_isSet E -> f = ir_fTable h E -> (ir_opTy P f q r <-> q = cz /\ r = ir_tTable ir_w64 E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr '(Lsyl (ax_mp ir_setIsSet ir_pairIsSet) anl) 10
							`(ir_catExd (La1i ir_setIsSet)
								(Lcom12 (eex (Lcom12 (exp (Lsyl anl ,(catDec '(Lsyl anr anl) '(Lsyl anll anr) '(Lsyl anl anl) 10))))))
								(ir_catExd (Lsyl anl anl) (exp (Lsyl anr ,(catDec '(Lsyl anr anll) '(Lsyl anll anr) '(Lsyl anl anll) 10))) (bitrd (La1i anass) (bitrd (Lsyl bian1 (sylc ir_catRe (Lsyl anr anll) ,(pq 'anlr 'anr))) (aneq2d (Lsyl ir_catEqR ,(pq ei (pq ei 'anr)))))))))
						(lambda (%u25) (tac-return `(exp ,%u25)))))))
		# effTy rows: tag, binders, setness of the tail
		(define (effNeg gF gB i)
			(lambda (j)
				(let ((row (mm1-nth (- j 1) '((0 0 ir_czIsSet) (1 1 ir_setIsSet) (2 0 ir_czIsSet)))))
					(catNegD (cadr row) 'anl (catNegF gF gB i (car row) (caddr row))))))
		(theorem F ir_tyStore8 ((f q set))
			#"f = ir_eStore8 -> (ir_effTy f q <-> q = ir_l3 (ir_tWord ir_w8) (ir_tWord ir_w64) (ir_tMem ir_w64))"
			(with-dummies (aux1) (catSel (effNeg 'Lid '(La1i ir_czIsSet) 0) 3 1 'bian1)))
		(theorem F ir_tySet ((E class) (f q set))
			#"ir_isSet E -> f = ir_eSet E -> (ir_effTy f q <-> q = ir_l3 E (ir_tWord ir_w64) (ir_tTable ir_w64 E))"
			(with-dummies (aux1)
				`(exp
					,(catSel (effNeg 'anr 'anl 1) 3 2
						`(ir_catExd anl ,(catH2 'anr 'anl 'anl 1 'ir_setIsSet)
							(bitrd (Lsyl bian1 ,(catH3f 'anr))
								(Lsyl ir_catEqR ,(pq 'anr (pq ei (pq (pq ei (pq ei 'anr)) ei))))))))))
		(theorem F ir_tyStore64 ((f q set))
			#"f = ir_eStore64 -> (ir_effTy f q <-> q = ir_l3 (ir_tWord ir_w64) (ir_tWord ir_w64) (ir_tMem ir_w64))"
			(with-dummies (aux1) (catSel (effNeg 'Lid '(La1i ir_czIsSet) 2) 3 3 'bian1)))
		# ir_val rows: head, word tail (or none), binders, projection, setness of the tail
		(define vTab
			'((0 0 0 anl ir_czIsSet) (0 1 0 anl ir_catS1) (0 2 0 anl ir_catS2) (1 #false 1 anl ir_setIsSet)
				(2 #false 1 #false ir_setIsSet) (3 #false 2 #false ir_catPS)))
		(define (valNeg gF gB hi ti)
			(lambda (j)
				(let ((%m26 (mm1-nth (- j 1) vTab)))
					(cond
						((and (pair? %m26) (pair? (cdr %m26)) (pair? (cdr (cdr %m26)))
								(pair? (cdr (cdr (cdr %m26)))) (pair? (cdr (cdr (cdr (cdr %m26)))))
								(null? (cdr (cdr (cdr (cdr (cdr %m26)))))))
							(let*
								((h (car %m26)) (t (car (cdr %m26))) (k (car (cdr (cdr %m26)))) (p (car (cdr (cdr (cdr %m26))))) (s (car (cdr (cdr (cdr (cdr %m26)))))))
								(catNegD k p (if (= h hi) (catNegF2 gF h ti t) (catNegF gF gB hi h s)))))
						(else (error "match: no arm matches" %m26))))))
		# Types denote
		(theorem F ir_valW1 ((V P class) (t x set)) #"t = ir_tWord ir_w1 -> (ir_val V P t x <-> wW V c1 x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (catSel%m (valNeg 'Lid '(La1i ir_czIsSet) 0 0) 6 1 'bian1))))
		(theorem F ir_valW8 ((V P class) (t x set)) #"t = ir_tWord ir_w8 -> (ir_val V P t x <-> wW V c8 x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (catSel%m (valNeg 'Lid '(La1i ir_catS1) 0 1) 6 2 'bian1))))
		(theorem F ir_valW64 ((V P class) (t x set)) #"t = ir_tWord ir_w64 -> (ir_val V P t x <-> wW V c64 x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (catSel%m (valNeg 'Lid '(La1i ir_catS2) 0 2) 6 3 'bian1))))
		(theorem F ir_valCode ((bound b set) (V P S class) (t x set))
			#"ir_isSet S -> t = ir_tCode S -> (ir_val V P t x <-> E. b ir_block x S b e. P)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind
						(catSel%m (valNeg 'anr 'anl 1 #false) 6 4
							`(ir_catExd anl ,(catH2 'anr 'anl 'anl 1 'ir_setIsSet)
								(bitrd (Lsyl bian1 ,(catH3f 'anr)) (exeqd (Lsyl ir_catElCong ,(pq ei (pq 'anr ei)))))))
						(lambda (%u31) (tac-return `(exp ,%u31)))))))
		(theorem F ir_valMem ((V P W class) (t x set)) #"ir_isSet W -> t = ir_tMem W -> ir_val V P t x"
			(with-dummies (aux1 aux2 aux3 aux4) '(exp @ orld @ orrd @ Lmpd anl @ eximd @ exp @ sylc ir_catRe (Lsyl anr anl) anr)))
		(theorem F ir_valTable ((V P W E class) (t x set))
			#"ir_isSet W -> ir_isSet E -> t = ir_tTable W E -> ir_val V P t x"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(exp @ exp @ orrd @ Lmpd anll @ eximd @ exp @ Lmpd (Lsyl anlr anl) @ eximd @ exp @ sylc
					ir_catRe (Lsyl anr anll) ,(pq 'anlr 'anr))))
		(theorem F ir_catL1S ((w set)) #"ir_isSet (ir_l1 w)"
			'(ax_mp ir_czIsSet @ ax_mp ir_setIsSet ir_pairIsSet))
		(theorem F ir_catL2S ((a w set)) #"ir_isSet (ir_l2 a w)"
			'(ax_mp ir_catL1S @ ax_mp ir_setIsSet ir_pairIsSet))
		(theorem F ir_catL1E ((w w2 set)) #"ir_l1 w2 = ir_l1 w -> w2 = w"
			'(Lsyl anl @ ax_mp ir_czIsSet @ ax_mp ir_setIsSet @ ax_mp ir_czIsSet @ ax_mp ir_setIsSet
				ir_pairInjC))
		(theorem F ir_catL2E ((a a2 w w2 set)) #"ir_l2 a2 w2 = ir_l2 a w -> a2 = a /\ w2 = w"
			'(iand
				(Lsyl anl @ ax_mp ir_catL1S @ ax_mp ir_setIsSet @ ax_mp ir_catL1S @ ax_mp ir_setIsSet
					ir_pairInjC)
				(Lsyl ir_catL1E @ Lsyl anr @ ax_mp ir_catL1S @ ax_mp ir_setIsSet @ ax_mp ir_catL1S @ ax_mp
					ir_setIsSet ir_pairInjC)))
		(theorem F ir_catL3E ((b b2 a a2 w w2 set))
			#"ir_l3 b2 a2 w2 = ir_l3 b a w -> b2 = b /\ a2 = a /\ w2 = w"
			'(iand
				(iand
					(Lsyl anl @ ax_mp ir_catL2S @ ax_mp ir_setIsSet @ ax_mp ir_catL2S @ ax_mp ir_setIsSet
						ir_pairInjC)
					(Lsyl anl @ Lsyl ir_catL2E @ Lsyl anr @ ax_mp ir_catL2S @ ax_mp ir_setIsSet @ ax_mp
						ir_catL2S @ ax_mp ir_setIsSet ir_pairInjC))
				(Lsyl anr @ Lsyl ir_catL2E @ Lsyl anr @ ax_mp ir_catL2S @ ax_mp ir_setIsSet @ ax_mp ir_catL2S
					@ ax_mp ir_setIsSet ir_pairInjC)))
		(theorem F ir_catL1 ((q w w2 set)) #"q = ir_l1 w -> q = ir_l1 w2 -> w2 = w"
			'(exp @ Lsyl ir_catL1E @ sylc ir_eqtr (Lsyl ir_eqcom anr) anl))
		(theorem F ir_catL2 ((q a w a2 w2 set)) #"q = ir_l2 a w -> q = ir_l2 a2 w2 -> a2 = a /\ w2 = w"
			'(exp @ Lsyl ir_catL2E @ sylc ir_eqtr (Lsyl ir_eqcom anr) anl))
		(theorem F ir_catL3 ((q b a w b2 a2 w2 set))
			#"q = ir_l3 b a w -> q = ir_l3 b2 a2 w2 -> b2 = b /\ a2 = a /\ w2 = w"
			'(exp @ Lsyl ir_catL3E @ sylc ir_eqtr (Lsyl ir_eqcom anr) anl))
		(theorem F ir_catNumL ((V N A B class) (x set)) #"A = B -> (wNum V N A x <-> wNum V N B x)"
			(with-dummies (aux1 aux2) '(exeqd @ aneq1d ir_catEqR)))
		(theorem F ir_catAddCong1 ((V N class) (a a2 b c set))
			#"a =s a2 -> (wAdd V N a b c <-> wAdd V N a2 b c)"
			'(!! exeqd aux1 @ aneq2d @ !! exeqd aux2 @ aneq1d opCongA))
		(theorem F ir_catZextCong ((V W N class) (a a2 b set))
			#"a =s a2 -> (wZext V W N a b <-> wZext V W N a2 b)"
			'(!! exeqd aux1 @ aneq1d opCongA))
		(theorem F ir_catRdCong ((V N class) (s s2 h h2 a a2 k set))
			#"s =s s2 -> h =s h2 -> a =s a2 -> (state_readable V N s h a k <-> state_readable V N s2 h2 a2 k)"
			'(exp @ exp @ !! exeqd aux1 @ aneqd (bitrd (Lsyl state_memCongS anll) (Lsyl state_memCongH anlr))
				(Lmpd (La1i eqid) @ Lmpd anr @ Lmpd (La1i eqid) @ La1i readCong)))
		(theorem F ir_catLdCong ((V N W class) (s s2 h h2 a a2 k x set))
			#"s =s s2 -> h =s h2 -> a =s a2 -> (state_loadV V N W s h a k x <-> state_loadV V N W s2 h2 a2 k x)"
			'(exp @ exp @ !! exeqd aux1 @ aneqd (bitrd (Lsyl state_memCongS anll) (Lsyl state_memCongH anlr))
				(Lsyl (aneq2d @ !! aleqd aux3 @ imeq2d @ !! exeqd aux4 @ !! exeqd aux2 @ aneq1d @ aneq1d ir_catAddCong1) anr)))
		(theorem F ir_catCellCong ((s s2 h h2 i i2 x set))
			#"s =s s2 -> h =s h2 -> i =s i2 -> (table_cell s h i x <-> table_cell s2 h2 i2 x)"
			'(exp @ exp @ !! exeqd aux3 @ aneqd
				(Lsyl (!! exeqd aux1 @ !! exeqd aux2 @ aneqd (Lsyl opCongP anl) (Lsyl state_atCongH anr)) anl)
				(Lsyl state_atCongH anr)))
		(define (anlN k) (if (= k 0) 'Lid (if (= k 1) 'anl `(Lsyl anl ,(anlN (- k 1))))))
		(define (gAt k p) (if (= k 0) p `(Lsyl ,p ,(anlN k))))
		# the equation of binder `m` in the context of depth `k`, as a class and as a set equation
		(define (eqAt k m) (if (= k m) 'anr `(Lsyl anr ,(anlN (- k m)))))
		(define (seqAt k m) `(Lsyl (bi1i mSetEq) ,(eqAt k m)))
		(define (eexN k p) (if (= k 0) p `(eex ,(eexN (- k 1) p))))
		(define (catLen l) (if (null? l) 0 (+ 1 (catLen (cdr l)))))
		# nested `ir_catExd`; each binder is `(fn (m) (list h1 d))`, `d` decoding it in `ctx_(m-1) /\ C`
		(define (catExN bs m final)
			(mm1-lazy
				(if (null? bs) (tac-return final)
					(tac-bind (mm1-call (car bs) m)
						(lambda (%m34)
							(cond
								((and (pair? %m34) (pair? (cdr %m34)) (null? (cdr (cdr %m34)))) (let* ((h1 (car %m34)) (d (car (cdr %m34)))) (tac-bind (catExN (cdr bs) (+ m 1) final) (lambda (%u36) (tac-return `(ir_catExd ,h1 (Lcom12 ,(eexN (- (catLen bs) 1) `(Lcom12 (exp ,d)))) ,%u36))))))
								(else (mm1-error "match: no arm matches" %m34))))))))
		(define (catEiN hs final)
			(if (null? hs) final `(Lmpd ,(car hs) (eximd (exp ,(catEiN (cdr hs) final))))))
		(define (orIn n i p) (if (= n i) (if (= n 1) p `(orrd ,p)) `(orld ,(orIn (- n 1) i p))))
		# decoders at depth `m`: an `f` tail, a pair `f` tail, an argument list
		(define (dF m gF gB pF t)
			`(Lmpd (Lsyl ,pF anr)
				(Lmpd ,(gAt m gF) (Lmpd (La1i ir_setIsSet) (Lmpd ,(gAt m gB) (La1i (ir_catArg ,(catS t))))))))
		(define (dF2 m gF gS pF t sel) `(Lsyl ,sel ,(catDec (gAt m gF) `(Lsyl ,pF anr) (gAt m gS) t)))
		(define (dQ m gQ pQ lem sel) `(Lsyl ,sel (sylc ,lem ,(gAt m gQ) (Lsyl ,pQ anr))))
		(define (lcong k ms) (if (null? ms) ei (pq `(Lsyl ir_eqcom ,(eqAt k (car ms))) (lcong k (cdr ms)))))
		(define (qP k gQ ms) `(sylc ir_eqtr ,(gAt k gQ) ,(lcong k ms)))
		(define (fP k gF m) `(sylc ir_catRe ,(gAt k gF) ,(eqAt k m)))
		(define (fP2 k gF m) `(sylc ir_catRe ,(gAt k gF) ,(pq (eqAt k m) (eqAt k (+ m 1)))))
		(define bS '(La1i ir_setIsSet))
		# opG and opR rows: tag, binders, projection to the `f` equation, setness of the tail; row 3 is the arithmetic one
		(define gTab
			'((0 2 anl ir_setIsSet) (1 2 anl ir_setIsSet) #false (5 2 anll ir_czIsSet) (6 3 anll ir_czIsSet)
				(7 4 anll ir_setIsSet) (8 3 anl ir_catPS) (9 2 anl ir_setIsSet) (10 3 anl ir_catPS)
				(11 3 anll ir_czIsSet) (12 2 anll ir_czIsSet) (13 2 anll ir_czIsSet) (14 2 anll ir_czIsSet)
				(15 3 anll ir_czIsSet)))
		(define rTab
			'((0 2 anll ir_setIsSet) (1 2 anll ir_setIsSet) #false (5 2 anll ir_czIsSet) (6 3 anll ir_czIsSet)
				(7 4 anll ir_setIsSet) (8 3 anll ir_catPS) (9 2 anll ir_setIsSet) (10 3 anll ir_catPS)
				(11 3 anll ir_czIsSet) (12 2 anll ir_czIsSet) (13 2 anll ir_czIsSet) (14 2 anll ir_czIsSet)
				(15 3 anll ir_czIsSet)))
		# number of opG / opR rows
		(define nSem 14)
		(define (semNeg tab wrap p3 gF gB i)
			(lambda (j) (define row (mm1-nth (- j 1) tab))
				(if row
					(let ((%m36 row))
						(cond
							((and (pair? %m36) (pair? (cdr %m36)) (pair? (cdr (cdr %m36))) (pair? (cdr (cdr (cdr %m36)))) (null? (cdr (cdr (cdr (cdr %m36))))))
								(let* ((t (car %m36)) (k (car (cdr %m36))) (p (car (cdr (cdr %m36)))) (s (car (cdr (cdr (cdr %m36)))))) (catNegD k p (catNegF gF gB i t s))))
							(else (error "match: no arm matches" %m36))))
					(nexN 3
						`(mtd ,(catNegAll (lambda (n) (wrap (catNegF gF gB i (+ n 1) 'ir_czIsSet))) 3)
							(La1i ,p3))))))
		(define (semNeg%m tab wrap p3 gF gB i)
			(mm1-lazy
				(tac-return
					(mm1-efn
						(lambda (j)
							(mm1-lazy
								(let ((row (mm1-nth (- j 1) tab))) (if row (tac-return (let ((%m37 row)) (cond ((and (pair? %m37) (pair? (cdr %m37)) (pair? (cdr (cdr %m37))) (pair? (cdr (cdr (cdr %m37)))) (null? (cdr (cdr (cdr (cdr %m37)))))) (let* ((t (car %m37)) (k (car (cdr %m37))) (p (car (cdr (cdr %m37)))) (s (car (cdr (cdr (cdr %m37)))))) (catNegD k p (catNegF gF gB i t s)))) (else (error "match: no arm matches" %m37))))) (tac-bind (tac-bind (catNegAll%m (mm1-efn (lambda (n) (mm1-lazy (mm1-call wrap (catNegF gF gB i (+ n 1) 'ir_czIsSet))))) 3) (lambda (%u39) (tac-return `(mtd ,%u39 (La1i ,p3))))) (lambda (%v40) (tac-return (nexN 3 %v40))))))))))))
		(define (gNeg gF gB i) (semNeg gTab (lambda (n) n) '(Lsyl anr anll) gF gB i))
		(define (rNeg gF gB i) (semNeg rTab (lambda (n) `(mtd ,n (La1i anl))) 'anr gF gB i))
		(define (semSingle gF gB gQ i row h1l congR)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(catExN
							(list (lambda (m) (list h1l (dF m gF gB 'anll i)))
								(lambda (m) (list bS (dQ m gQ 'anlr 'ir_catL1 'Lid)))) 1
							`(bitrd (Lsyl bian1 (iand ,(fP 2 gF 1) ,(qP 2 gQ '(2)))) ,congR))
						(lambda (%v43) (catSel%m (rNeg gF gB i) nSem row %v43)))
					(lambda (%v44)
						(tac-return
							(list (orIn nSem row (catEiN (list h1l bS) `(iand ,(fP 2 gF 1) ,(qP 2 gQ '(2)))))
								%v44))))))
		(define (semPair i row)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(catExN
							(list (lambda (m) (list bS (dF2 m 'anlr 'anll 'anll i 'anl)))
								(lambda (m) (list (gAt (- m 1) 'anll) (dF2 m 'anlr 'anll 'anll i 'anr)))
								(lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL1 'Lid)))) 1
							`(bitrd (Lsyl bian1 (iand ,(fP2 3 'anlr 1) ,(qP 3 'anr '(3))))
								(Lsyl eqeq2 ,(seqAt 3 1))))
						(lambda (%v47)
							(catSel%m (rNeg 'anlr '(Lsyl (ax_mp ir_setIsSet ir_pairIsSet) anll) i) nSem row
								%v47)))
					(lambda (%v48)
						(tac-return
							(list
								(orIn nSem row (catEiN (list bS (gAt 1 'anll) bS) `(iand ,(fP2 3 'anlr 1) ,(qP 3 'anr '(3)))))
								%v48))))))
		(define (bsL3 m0 gQ p)
			(list (lambda (m) (list bS (dQ m gQ p 'ir_catL3 'anll)))
				(lambda (m) (list bS (dQ m gQ p 'ir_catL3 'anlr)))
				(lambda (m) (list bS (dQ m gQ p 'ir_catL3 'anr)))))
		(define (semArith i oP congX)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(catExN (bsL3 1 'anr 'an3l) 1
							`(bitrd (La1i anass)
								(bitrd (Lsyl bian1 (iand ,(qP 3 'anr '(1 2 3)) ,oP)) (aneqd (Lsyl wWCong ,(seqAt 3 2)) (Lsyl wWCong ,(seqAt 3 1))))))
						(lambda (%v53) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) i) nSem 3 %v53)))
					(lambda (%v55)
						(tac-bind
							(tac-bind
								(catExN (bsL3 1 'anr 'anl) 1 `(bitrd (Lsyl bian1 ,(qP 3 'anr '(1 2 3))) (bitrd ,(catSel (lambda (j) `(mtd ,(catNegF (gAt 3 'anl) (gAt 3 '(La1i ir_czIsSet)) i (+ j 1) 'ir_czIsSet) (La1i anl))) 3 (- i 1) `(Lsyl bian1 ,(gAt 3 'anl))) ,congX)))
								(lambda (%v54) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) i) nSem 3 %v54)))
							(lambda (%v56) (tac-return (list %v55 %v56))))))))
		(define (semFin pair%)
			(let ((%m56 pair%))
				(cond
					((and (pair? %m56) (pair? (cdr %m56)) (null? (cdr (cdr %m56))))
						(let* ((g (car %m56)) (r (car (cdr %m56)))) `(iand ,g ,r)))
					(else (error "match: no arm matches" %m56)))))
		# Run-time semantics of the catalog entries on a decoded argument list
		(theorem F ir_semConst1 ((V L class) (f q w x set))
			#"ir_isSet L -> f = ir_fConst1 L -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> wNum V c1 L x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind (semSingle 'anlr 'anll 'anr 0 1 'anll `(Lsyl ir_catNumL ,(eqAt 2 1)))
							(lambda (%v58) (tac-return (semFin %v58))))
						(lambda (%u59) (tac-return `(exp @ exp ,%u59)))))))
		(theorem F ir_semConst64 ((V L class) (f q w x set))
			#"ir_isSet L -> f = ir_fConst64 L -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> wNum V c64 L x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind (semSingle 'anlr 'anll 'anr 1 2 'anll `(Lsyl ir_catNumL ,(eqAt 2 1)))
							(lambda (%v61) (tac-return (semFin %v61))))
						(lambda (%u62) (tac-return `(exp @ exp ,%u62)))))))
		(theorem F ir_semEq64 ((V class) (f q b a w x set))
			#"f = ir_fEq64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> a =s b /\ wNum V c1 c1 x \/ ~ a =s b /\ wNum V c1 cz x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(semArith 2 `(orld (orld ,(gAt 3 'anl)))
								`(oreqd (aneq1d (sylc eqeq ,(seqAt 3 2) ,(seqAt 3 1))) (aneq1d (noteqd (sylc eqeq ,(seqAt 3 2) ,(seqAt 3 1))))))
							(lambda (%v64) (tac-return (semFin %v64))))
						(lambda (%u65) (tac-return `(exp ,%u65)))))))
		(theorem F ir_semAdd64 ((V class) (f q b a w x set))
			#"f = ir_fAdd64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> wAdd V c64 a b x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(semArith 3 `(orld (orrd ,(gAt 3 'anl)))
								`(bitrd (Lsyl ir_catAddCong1 ,(seqAt 3 2)) (Lsyl wAddCong2 ,(seqAt 3 1))))
							(lambda (%v67) (tac-return (semFin %v67))))
						(lambda (%u68) (tac-return `(exp ,%u68)))))))
		(theorem F ir_semSub64 ((V class) (f q b a w x set))
			#"f = ir_fSub64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> wSub V c64 a b x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(semArith 4 `(orrd ,(gAt 3 'anl))
								`(bitrd (Lsyl wSubCong1 ,(seqAt 3 2)) (Lsyl wSubCong2 ,(seqAt 3 1))))
							(lambda (%v70) (tac-return (semFin %v70))))
						(lambda (%u71) (tac-return `(exp ,%u71)))))))
		(theorem F ir_semZext8 ((V class) (f q a w x set))
			#"f = ir_fZext8 -> q = ir_l2 a w -> ((ir_opG V f q <-> wW V c8 a) /\ (ir_opR V f q x <-> wZext V c8 c64 a x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(catExN
								(list (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anl))) (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anr))))
								1
								`(bitrd (Lsyl bian1 (iand ,(gAt 2 'anl) ,(qP 2 'anr '(1 2)))) (Lsyl wWCong ,(seqAt 2 1))))
							(lambda (%v73) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 5) nSem 4 %v73)))
						(lambda (%u74)
							(tac-bind
								(tac-bind (catExN (list (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anl))) (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anr)))) 1 `(bitrd (Lsyl bian1 (iand ,(gAt 2 'anl) ,(qP 2 'anr '(1 2)))) (Lsyl ir_catZextCong ,(seqAt 2 1)))) (lambda (%v75) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 5) nSem 4 %v75)))
								(lambda (%u76) (tac-return `(exp @ iand ,%u74 ,%u76)))))))))
		(theorem F ir_semLoad8 ((bound k set) (V class) (f q b a w x set))
			#"f = ir_fLoad8 -> q = ir_l3 b a w -> ((ir_opG V f q <-> E. k (wNum V c64 c1 k /\ state_readable V c64 w a b k)) /\ (ir_opR V f q x <-> E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(tac-bind
						(tac-bind
							(catExN (bsL3 1 'anr 'anlr) 1
								`(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (exeqd (aneq2d (Lmpd ,(seqAt 3 1) (Lmpd ,(seqAt 3 2) (Lmpd ,(seqAt 3 3) (La1i ir_catRdCong))))))))
							(lambda (%v78) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 6) nSem 5 %v78)))
						(lambda (%u79)
							(tac-bind
								(tac-bind (catExN (bsL3 1 'anr 'anlr) 1 `(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (exeqd (aneq2d (Lmpd ,(seqAt 3 1) (Lmpd ,(seqAt 3 2) (Lmpd ,(seqAt 3 3) (La1i ir_catLdCong)))))))) (lambda (%v80) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 6) nSem 5 %v80)))
								(lambda (%u81) (tac-return `(exp @ iand ,%u79 ,%u81)))))))))
		(theorem F ir_semLoad64 ((bound k set) (V class) (f q b a w x set))
			#"f = ir_fLoad64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> E. k (wNum V c64 c8 k /\ state_readable V c64 w a b k)) /\ (ir_opR V f q x <-> E. k (wNum V c64 c8 k /\ state_loadV V c64 c64 w a b k x)))"
			(let ((row (λ (cong)
							(catExN (bsL3 1 'anr 'anlr) 1
								`(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3))))
									(exeqd (aneq2d (Lmpd ,(seqAt 3 1) (Lmpd ,(seqAt 3 2) (Lmpd ,(seqAt 3 3) (La1i ,cong)))))))))))
				(mm1-proof
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
						(tac-bind (tac-bind (row 'ir_catRdCong) (lambda (g) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 15) nSem 14 g)))
							(lambda (g)
								(tac-bind (tac-bind (row 'ir_catLdCong) (lambda (r) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 15) nSem 14 r)))
									(lambda (r) (tac-return `(exp @ iand ,g ,r))))))))))
		(theorem F ir_semGet ((V E class) (f q b a w x set))
			#"ir_isSet E -> f = ir_fGet E -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 b) /\ (ir_opR V f q x <-> table_cell w a b x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(catExN
								(cons (lambda (m) (list (gAt (- m 1) 'anll) (dF m 'anlr 'anll 'anll 7))) (bsL3 2 'anr 'anlr))
								1
								`(bitrd (Lsyl bian1 (iand ,(fP 4 'anlr 1) ,(qP 4 'anr '(2 3 4)))) (Lsyl wWCong ,(seqAt 4 2))))
							(lambda (%v83) (catSel%m (gNeg 'anlr 'anll 7) nSem 6 %v83)))
						(lambda (%u84)
							(tac-bind
								(tac-bind (catExN (cons (lambda (m) (list (gAt (- m 1) 'anll) (dF m 'anlr 'anll 'anll 7))) (bsL3 2 'anr 'anlr)) 1 `(bitrd (Lsyl bian1 (iand ,(fP 4 'anlr 1) ,(qP 4 'anr '(2 3 4)))) (Lmpd ,(seqAt 4 2) (Lmpd ,(seqAt 4 3) (Lmpd ,(seqAt 4 4) (La1i ir_catCellCong)))))) (lambda (%v85) (catSel%m (rNeg 'anlr 'anll 7) nSem 6 %v85)))
								(lambda (%u86) (tac-return `(exp @ exp @ iand ,%u84 ,%u86)))))))))
		(theorem F ir_semAddr ((V S class) (f q v w x set))
			#"ir_isSet S -> f = ir_fAddr v S -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> x =s v))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind (tac-bind (semPair 8 7) (lambda (%v88) (tac-return (semFin %v88))))
						(lambda (%u89) (tac-return `(exp @ exp ,%u89)))))))
		(theorem F ir_semMem ((V class) (f q h w x set))
			#"f = ir_fMem h -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> x =s h))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind (semSingle 'anl bS 'anr 9 8 bS `(Lsyl eqeq2 ,(seqAt 2 1)))
							(lambda (%v91) (tac-return (semFin %v91))))
						(lambda (%u92) (tac-return `(exp ,%u92)))))))
		(theorem F ir_semTable ((V E class) (f q h w x set))
			#"ir_isSet E -> f = ir_fTable h E -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> x =s h))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind (tac-bind (semPair 10 9) (lambda (%v94) (tac-return (semFin %v94))))
						(lambda (%u95) (tac-return `(exp @ exp ,%u95)))))))
		# Run-time semantics of `ltu64`: total on two 64-bit words, the 1-bit word 1 iff `a < b` unsigned, else 0
		(theorem F pub ir_semLtU64 ((V class) (f q b a w x set))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> wLt V c64 a b /\ wNum V c1 c1 x \/ ~ wLt V c64 a b /\ wNum V c1 cz x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(catExN (bsL3 1 'anr 'anlr) 1
								`(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (aneqd (Lsyl wWCong ,(seqAt 3 2)) (Lsyl wWCong ,(seqAt 3 1)))))
							(lambda (%v97) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 11) nSem 10 %v97)))
						(lambda (%u98)
							(tac-bind
								(tac-bind (catExN (bsL3 1 'anr 'anlr) 1 `(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (oreqd (aneq1d (bitrd (Lsyl wLtCong1 ,(seqAt 3 2)) (Lsyl wLtCong2 ,(seqAt 3 1)))) (aneq1d (noteqd (bitrd (Lsyl wLtCong1 ,(seqAt 3 2)) (Lsyl wLtCong2 ,(seqAt 3 1)))))))) (lambda (%v99) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 11) nSem 10 %v99)))
								(lambda (%u100) (tac-return `(exp @ iand ,%u98 ,%u100)))))))))
		(theorem F ir_catByteCong1 ((V N class) (x x2 i b set))
			#"x =s x2 -> (wByte V N x i b <-> wByte V N x2 i b)"
			'(!! exeqd s @ aneq2d @ !! exeqd t @ aneq1d opCongA))
		# guard and result of a total one-argument op on a 64-bit word: tag, row, result congruence in the argument
		(define (semUnary tag row congR)
			(mm1-lazy
				(letrec
					((bs2
							(lambda (m)
								(list (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anl))) (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anr)))))))
					(tac-bind
						(tac-bind
							(catExN (bs2 1) 1
								`(bitrd (Lsyl bian1 (iand ,(gAt 2 'anl) ,(qP 2 'anr '(1 2)))) (Lsyl wWCong ,(seqAt 2 1))))
							(lambda (%v106) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) tag) nSem row %v106)))
						(lambda (%u107)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (mm1-call congR (seqAt 2 1)) (lambda (%u108) (tac-return `(bitrd (Lsyl bian1 (iand ,(gAt 2 'anl) ,(qP 2 'anr '(1 2)))) ,%u108)))) (lambda (%v109) (catExN (bs2 1) 1 %v109))) (lambda (%v110) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) tag) nSem row %v110)))
								(lambda (%u111) (tac-return `(exp (iand ,%u107 ,%u111))))))))))
		# Run-time semantics of `trunc8`: total on a 64-bit word, the result is its octet 0
		(theorem F pub ir_semTrunc8 ((bound k set) (V class) (f q a w x set))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> ((ir_opG V f q <-> wW V c64 a) /\ (ir_opR V f q x <-> E. k (wNum V c64 cz k /\ wByte V c64 a k x)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (semUnary 12 11 (lambda (e) `(exeqd (aneq2d (Lsyl ir_catByteCong1 ,e))))))))
		# Run-time semantics of `shr32`: total on a 64-bit word, the result has the value of the argument's divided by `2^32`
		(theorem F pub ir_semShr32 ((bound l k set) (V class) (f q a w x set))
			#"f = ir_fShr32 -> q = ir_l2 a w -> ((ir_opG V f q <-> wW V c64 a) /\ (ir_opR V f q x <-> E. l E. k (wNum V c64 l a /\ wNum V c64 k x /\ word_div l u100000000 k)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (semUnary 13 12 (lambda (e) `(exeqd (exeqd (aneq1d (aneq1d (Lsyl wNumCong ,e))))))))))
		# Run-time semantics of `shl32`: total on a 64-bit word, the result has the value of the argument's times `2^32`
		# modulo `2^64`
		(theorem F pub ir_semShl32 ((bound l k set) (V class) (f q a w x set))
			#"f = ir_fShl32 -> q = ir_l2 a w -> ((ir_opG V f q <-> wW V c64 a) /\ (ir_opR V f q x <-> E. l E. k (wNum V c64 l a /\ wNum V c64 k x /\ paRem (pMul l u100000000) word_mod64 k)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (semUnary 14 13 (lambda (e) `(exeqd (exeqd (aneq1d (aneq1d (Lsyl wNumCong ,e))))))))))
		(theorem F ir_catEx2 ((bound q r set) (a b (wff q r)) (u wff))
			#"E. q E. r a -> A. q A. r (a -> b -> u) -> A. q A. r b -> u"
			'(exp @ exp @ Lsyl (Lsyl (bi1i exbi) (eximi (bi1i exbi))) @ sylc (Lsyl exim (alimi exim))
				(sylc (al2imi (al2imi (com23 Lid))) anlr anr) anll))
		(theorem F ir_catGateC
			((bound q r set) (G c u wff) (Q R class) (p (wff q r)) (s (wff r)) (hQ #"G -> ir_isSet Q")
				(hR #"G -> ir_isSet R") (h1 #"G -> (p <-> q = Q /\ r = R /\ c)")
				(h2 #"G /\ r = R -> (s <-> u)"))
			#"G -> (A. q A. r (p -> s) <-> (c -> u))"
			'(ibid
				(com23 @ exp @ Lmpd
					(iald @ iald @ exp @ exp @ mpbid (Lsyl h2 @ iand (Lsyl anl anll) (Lsyl anr anlr)) @ Lmpd
						(mpbird (Lsyl h1 @ Lsyl anl anll) @ iand anlr (Lsyl anr anll)) anr) @ Lmpd
					(Lmpd (Lsyl hQ anl) @ eximd @ exp @ Lmpd (Lsyl hR @ Lsyl anl anl) @ eximd @ exp @ iand
						anlr anr) @ La1i ir_catEx2)
				(exp @ iald @ iald @ exp @ mpbird (Lsyl h2 @ iand anll @ Lsyl anlr @ mpbid (Lsyl h1 anll) anr)
					@ Lmpd (Lsyl anr @ mpbid (Lsyl h1 anll) anr) anlr)))
		(theorem F ir_catGate
			((bound q r set) (G u wff) (Q R class) (p (wff q r)) (s (wff r)) (hQ #"G -> ir_isSet Q")
				(hR #"G -> ir_isSet R") (h1 #"G -> (p <-> q = Q /\ r = R)") (h2 #"G /\ r = R -> (s <-> u)"))
			#"G -> (A. q A. r (p -> s) <-> u)"
			'(bitrd (ir_catGateC hQ hR (bitrd h1 @ La1i @ bicom @ bian2 tru) h2) (La1i @ biim1 tru)))
		(define (psS a b) `(ax_mp ,b (ax_mp ,a ir_pairIsSet)))
		(define (gW Q R ty val) `(ir_catGate (La1i ,Q) (La1i ,R) ,ty (Lsyl ,val anr)))
		# Run-time result typing of the catalog entries
		(theorem F ir_gateConst1 ((V P L class) (f x set))
			#"ir_isSet L -> f = ir_fConst1 L -> (ir_gate V P f x <-> wW V c1 x)"
			(with-dummies (aux1 aux2) `(exp ,(gW 'ir_czIsSet 'ir_catS1 '(imp ir_tyConst1) 'ir_valW1))))
		(theorem F ir_gateConst64 ((V P L class) (f x set))
			#"ir_isSet L -> f = ir_fConst64 L -> (ir_gate V P f x <-> wW V c64 x)"
			(with-dummies (aux1 aux2) `(exp ,(gW 'ir_czIsSet 'ir_catS3 '(imp ir_tyConst64) 'ir_valW64))))
		(theorem F ir_gateEq64 ((V P class) (f x set)) #"f = ir_fEq64 -> (ir_gate V P f x <-> wW V c1 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 (psS 'ir_catS3 'ir_czIsSet)) 'ir_catS1 'ir_tyEq64 'ir_valW1)))
		(theorem F ir_gateAdd64 ((V P class) (f x set)) #"f = ir_fAdd64 -> (ir_gate V P f x <-> wW V c64 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 (psS 'ir_catS3 'ir_czIsSet)) 'ir_catS3 'ir_tyAdd64 'ir_valW64)))
		(theorem F ir_gateSub64 ((V P class) (f x set)) #"f = ir_fSub64 -> (ir_gate V P f x <-> wW V c64 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 (psS 'ir_catS3 'ir_czIsSet)) 'ir_catS3 'ir_tySub64 'ir_valW64)))
		(theorem F ir_gateZext8 ((V P class) (f x set)) #"f = ir_fZext8 -> (ir_gate V P f x <-> wW V c64 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS2 'ir_czIsSet) 'ir_catS3 'ir_tyZext8 'ir_valW64)))
		(theorem F ir_gateLoad8 ((V P class) (f x set)) #"f = ir_fLoad8 -> (ir_gate V P f x <-> wW V c8 x)"
			(with-dummies (aux1 aux2)
				(gW (psS 'ir_catS3 (psS (psS 'ir_catS2 'ir_catS2) 'ir_czIsSet)) 'ir_catS2 'ir_tyLoad8
					'ir_valW8)))
		(theorem F ir_gateLoad64 ((V P class) (f x set)) #"f = ir_fLoad64 -> (ir_gate V P f x <-> wW V c64 x)"
			(with-dummies (aux1 aux2)
				(gW (psS 'ir_catS3 (psS (psS 'ir_catS2 'ir_catS2) 'ir_czIsSet)) 'ir_catS3 'ir_tyLoad64
					'ir_valW64)))
		(theorem F ir_gateAddr ((bound b set) (V P S class) (f v x set))
			#"ir_isSet S -> f = ir_fAddr v S -> (ir_gate V P f x <-> (E. b ir_block v S b e. P -> E. b ir_block x S b e. P))"
			'(exp @ !! ir_catGateC aux1 aux2 (La1i ir_czIsSet) (Lsyl (ax_mp ir_catS1 ir_pairIsSet) anl) (imp ir_tyAddr)
				(sylc ir_valCode (Lsyl anl anl) anr)))
		(theorem F ir_gateMem ((V P class) (f h x set)) #"f = ir_fMem h -> ir_gate V P f x"
			'(!! iald aux1 @ !! iald aux2 @ exp @ Lsyl (ax_mp ir_catS2 ir_valMem) @ Lsyl anr @ mpbid (Lsyl ir_tyMem anl)
				anr))
		(theorem F pub ir_gateLtU64 ((V P class) (f x set))
			#"f = ir_fLtU64 -> (ir_gate V P f x <-> wW V c1 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 (psS 'ir_catS3 'ir_czIsSet)) 'ir_catS1 'ir_tyLtU64 'ir_valW1)))
		(theorem F pub ir_gateTrunc8 ((V P class) (f x set))
			#"f = ir_fTrunc8 -> (ir_gate V P f x <-> wW V c8 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 'ir_czIsSet) 'ir_catS2 'ir_tyTrunc8 'ir_valW8)))
		(theorem F pub ir_gateShr32 ((V P class) (f x set))
			#"f = ir_fShr32 -> (ir_gate V P f x <-> wW V c64 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 'ir_czIsSet) 'ir_catS3 'ir_tyShr32 'ir_valW64)))
		(theorem F pub ir_gateShl32 ((V P class) (f x set))
			#"f = ir_fShl32 -> (ir_gate V P f x <-> wW V c64 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 'ir_czIsSet) 'ir_catS3 'ir_tyShl32 'ir_valW64)))
		(theorem F ir_cmpLtuR ((V class) (f q b a w x set))
			#"f = ir_fLtU64 /\ q = ir_l3 b a w -> (ir_opR V f q x <-> wLt V c64 a b /\ wNum V c1 c1 x \/ ~ wLt V c64 a b /\ wNum V c1 cz x)"
			'(Lsyl anr @ imp ir_semLtU64))
		# The `ltu64` result is a 1-bit word
		(theorem F pub ir_ltuWord
			((bound x set) (V class) (f q b a w set) (h1 #"wLawNum V c1 c1") (h0 #"wLawNum V c1 cz"))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> ir_opR V f q x -> wW V c1 x"
			'(exp @ syl6 (eori (Lsyl (eal @ anr h1) anr) (Lsyl (eal @ anr h0) anr)) (bi1d ir_cmpLtuR)))
		# `ltu64` has a result on any two 64-bit words
		(theorem F pub ir_ltuTotal
			((bound x set) (V class) (f q b a w set) (h1 #"wLawNum V c1 c1") (h0 #"wLawNum V c1 cz"))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> E. x ir_opR V f q x"
			'(exp @ mpbird (exeqd ir_cmpLtuR) @ La1i @ cases (mpi (anl h1) @ eximd @ exp @ orld Lid)
				(mpi (anl h0) @ eximd @ exp @ orrd Lid)))
		# The `ltu64` result is the 1-bit word 1 exactly when `a < b` unsigned
		(theorem F pub ir_ltuOne ((bound x set) (V class) (f q b a w set) (hb #"wLawBool V"))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> ir_opR V f q x -> (wNum V c1 c1 x <-> wLt V c64 a b)"
			'(exp @ syl6
				(eori (ibida (Lsyl anl anl) (Lsyl anr anl))
					(ibida (sylc absurd (La1i @ eal hb) (iand anr (Lsyl anr anl)))
						(sylc absurd (Lsyl anl anl) anr))) (bi1d ir_cmpLtuR)))
		# The `ltu64` result is the 1-bit word 0 exactly when `a < b` fails
		(theorem F pub ir_ltuZero ((bound x set) (V class) (f q b a w set) (hb #"wLawBool V"))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> ir_opR V f q x -> (wNum V c1 cz x <-> ~ wLt V c64 a b)"
			'(exp @ syl6
				(eori
					(ibida (sylc absurd (La1i @ eal hb) (iand (Lsyl anr anl) anr))
						(sylc absurd anr (Lsyl anl anl))) (ibida (Lsyl anl anl) (Lsyl anr anl)))
				(bi1d ir_cmpLtuR)))))
