# Transpiled once from R2.3.4/yair/irCat.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any irCat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any irData) F) model/yair/any/irData:))
	(export F catS catNe nexN catNegF catNegF2 catNegD catNegAll catNegAll%m catSel catSel%m ei pq tyTab tyNeg tyProof catH2 catDec catH3f vTab valNeg anlN gAt eqAt seqAt eexN catLen catExN catEiN orIn dF dF2 dQ lcong qP fP fP2 bS gTab rTab nSem semNeg semNeg%m gNeg rNeg semSingle semPair bsL3 semArith semFin psS gW bsAny anyR anyG anyTag)
	(begin
		(define F (unit "model/yair/any/irCat"))
		(import-unit F model/yair/any/irData:F)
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
		(theorem F ir_catS11 () #"ir_isSet ir_n11"
			'(ax_mp ir_catS10 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS12 () #"ir_isSet ir_n12"
			'(ax_mp ir_catS11 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS13 () #"ir_isSet ir_n13"
			'(ax_mp ir_catS12 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS14 () #"ir_isSet ir_n14"
			'(ax_mp ir_catS13 @ ax_mp ir_czIsSet ir_pairIsSet))
		(theorem F ir_catS15 () #"ir_isSet ir_n15"
			'(ax_mp ir_catS14 @ ax_mp ir_czIsSet ir_pairIsSet))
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
					ir_catS10 ir_catS11 ir_catS12 ir_catS13 ir_catS14 ir_catS15)))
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
				(8 2 an3l ir_catPS) (9 1 anll ir_setIsSet) (10 2 anll ir_catPS) (11 0 anll ir_czIsSet)
				(12 0 anll ir_czIsSet) (13 1 an3l ir_setIsSet) (14 1 an3l ir_setIsSet) (15 1 an3l ir_setIsSet)))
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
		(define (tyProof gF gB i pos) (mm1-lazy (catSel%m (tyNeg gF gB i) 16 (+ i 1) pos)))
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
		(theorem F pub ir_tyLtu64 ((P class) (f q r set))
			#"f = ir_fLtu64 -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w1)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 11 '(bitrd (La1i anass) bian1)))))
		(theorem F pub ir_tyTrunc8 ((P class) (f q r set))
			#"f = ir_fTrunc8 -> (ir_opTy P f q r <-> q = ir_l1 (ir_tWord ir_w64) /\ r = ir_tWord ir_w8)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (tyProof 'Lid '(La1i ir_czIsSet) 12 '(bitrd (La1i anass) bian1)))))
		(theorem F ir_tyGet ((P E class) (f q r set))
			#"ir_isSet E -> f = ir_fGet E -> (ir_opTy P f q r <-> q = ir_l2 (ir_tWord ir_w64) (ir_tTable ir_w64 E) /\ r = E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr 'anl 7
							`(ir_catExd anl ,(catH2 'anr 'anl 'anll 7 'ir_setIsSet)
								(bitrd (La1i anass) (bitrd (Lsyl bian1 ,(catH3f 'anr)) (aneqd (Lsyl ir_catEqR ,(pq ei (pq (pq ei (pq ei 'anr)) ei))) (Lsyl ir_catEqR anr))))))
						(lambda (%u18) (tac-return `(exp ,%u18)))))))
		(theorem F ir_tyAddr ((bound b set) (P S class) (f q r v set))
			#"ir_isSet S -> f = ir_fAddr v S -> (ir_opTy P f q r <-> q = cz /\ r = ir_tCode S /\ E. b ir_block v S b e. P)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind
						(tyProof 'anr '(Lsyl (ax_mp ir_setIsSet ir_pairIsSet) anl) 8
							`(ir_catExd (La1i ir_setIsSet)
								(Lcom12 (eex (Lcom12 (exp (Lsyl anl ,(catDec '(Lsyl anr anl) '(Lsyl an3l anr) '(Lsyl anl anl) 8))))))
								(ir_catExd (Lsyl anl anl) (exp (Lsyl anr ,(catDec '(Lsyl anr anll) '(Lsyl an3l anr) '(Lsyl anl anll) 8))) (bitrd (La1i (bitr (aneq1i anass) anass)) (bitrd (Lsyl bian1 (sylc ir_catRe (Lsyl anr anll) ,(pq 'anlr 'anr))) (aneqd (aneq2d (Lsyl ir_catEqR ,(pq ei 'anr))) (exeqd (Lsyl ir_catElCong ,(pq 'anlr (pq 'anr ei))))))))))
						(lambda (%u20) (tac-return `(exp ,%u20)))))))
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
						(lambda (%u23) (tac-return `(exp ,%u23)))))))
		(theorem F ir_tyStore8 ((f q set))
			#"f = ir_eStore8 -> (ir_effTy f q <-> q = ir_l3 (ir_tWord ir_w8) (ir_tWord ir_w64) (ir_tMem ir_w64))"
			(with-dummies (aux1)
				(catSel (lambda (j) (catNegD 1 'anl (catNegF 'Lid '(La1i ir_czIsSet) 0 1 'ir_setIsSet))) 2 1
					'bian1)))
		(theorem F ir_tySet ((E class) (f q set))
			#"ir_isSet E -> f = ir_eSet E -> (ir_effTy f q <-> q = ir_l3 E (ir_tWord ir_w64) (ir_tTable ir_w64 E))"
			(with-dummies (aux1)
				`(exp
					,(catSel (lambda (j) (catNegD 0 'anl (catNegF 'anr 'anl 1 0 'ir_czIsSet))) 2 2
						`(ir_catExd anl ,(catH2 'anr 'anl 'anl 1 'ir_setIsSet)
							(bitrd (Lsyl bian1 ,(catH3f 'anr))
								(Lsyl ir_catEqR ,(pq 'anr (pq ei (pq (pq ei (pq ei 'anr)) ei))))))))))
		# ir_val rows: head, word tail (or none), binders, projection, setness of the tail
		(define vTab
			'((0 0 0 anl ir_czIsSet) (0 1 0 anl ir_catS1) (0 2 0 anl ir_catS2) (1 #false 1 anl ir_setIsSet)
				(2 #false 1 #false ir_setIsSet) (3 #false 2 #false ir_catPS) (4 #false 0 anl ir_czIsSet)))
		(define (valNeg gF gB hi ti)
			(lambda (j)
				(let ((%m24 (mm1-nth (- j 1) vTab)))
					(cond
						((and (pair? %m24) (pair? (cdr %m24)) (pair? (cdr (cdr %m24)))
								(pair? (cdr (cdr (cdr %m24)))) (pair? (cdr (cdr (cdr (cdr %m24)))))
								(null? (cdr (cdr (cdr (cdr (cdr %m24)))))))
							(let*
								((h (car %m24)) (t (car (cdr %m24))) (k (car (cdr (cdr %m24)))) (p (car (cdr (cdr (cdr %m24))))) (s (car (cdr (cdr (cdr (cdr %m24)))))))
								(catNegD k p (if (= h hi) (catNegF2 gF h ti t) (catNegF gF gB hi h s)))))
						(else (error "match: no arm matches" %m24))))))
		# Types denote
		(theorem F ir_valW1 ((V P class) (t x set)) #"t = ir_tWord ir_w1 -> (ir_val V P t x <-> wW V c1 x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (catSel%m (valNeg 'Lid '(La1i ir_czIsSet) 0 0) 7 1 'bian1))))
		(theorem F ir_valW8 ((V P class) (t x set)) #"t = ir_tWord ir_w8 -> (ir_val V P t x <-> wW V c8 x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (catSel%m (valNeg 'Lid '(La1i ir_catS1) 0 1) 7 2 'bian1))))
		(theorem F ir_valW64 ((V P class) (t x set)) #"t = ir_tWord ir_w64 -> (ir_val V P t x <-> wW V c64 x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (catSel%m (valNeg 'Lid '(La1i ir_catS2) 0 2) 7 3 'bian1))))
		(theorem F ir_valCode ((bound b set) (V P S class) (t x set))
			#"ir_isSet S -> t = ir_tCode S -> (ir_val V P t x <-> E. b ir_block x S b e. P)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind
						(catSel%m (valNeg 'anr 'anl 1 #false) 7 4
							`(ir_catExd anl ,(catH2 'anr 'anl 'anl 1 'ir_setIsSet)
								(bitrd (Lsyl bian1 ,(catH3f 'anr)) (exeqd (Lsyl ir_catElCong ,(pq ei (pq 'anr ei)))))))
						(lambda (%u29) (tac-return `(exp ,%u29)))))))
		(theorem F ir_valMem ((V P W class) (t x set)) #"ir_isSet W -> t = ir_tMem W -> ir_val V P t x"
			(with-dummies (aux1 aux2 aux3 aux4) '(exp @ orld @ orld @ orrd @ Lmpd anl @ eximd @ exp @ sylc ir_catRe (Lsyl anr anl) anr)))
		(theorem F ir_valTable ((V P W E class) (t x set))
			#"ir_isSet W -> ir_isSet E -> t = ir_tTable W E -> ir_val V P t x"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(exp @ exp @ orld @ orrd @ Lmpd anll @ eximd @ exp @ Lmpd (Lsyl anlr anl) @ eximd @ exp @
					sylc ir_catRe (Lsyl anr anll) ,(pq 'anlr 'anr))))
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
						(lambda (%m32)
							(cond
								((and (pair? %m32) (pair? (cdr %m32)) (null? (cdr (cdr %m32)))) (let* ((h1 (car %m32)) (d (car (cdr %m32)))) (tac-bind (catExN (cdr bs) (+ m 1) final) (lambda (%u34) (tac-return `(ir_catExd ,h1 (Lcom12 ,(eexN (- (catLen bs) 1) `(Lcom12 (exp ,d)))) ,%u34))))))
								(else (mm1-error "match: no arm matches" %m32))))))))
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
				(11 3 anll ir_czIsSet) (12 2 anll ir_czIsSet) (13 3 anl ir_setIsSet) (14 3 anl ir_setIsSet)
				(15 3 anll ir_setIsSet)))
		(define rTab
			'((0 2 anll ir_setIsSet) (1 2 anll ir_setIsSet) #false (5 2 anll ir_czIsSet) (6 3 anll ir_czIsSet)
				(7 4 anll ir_setIsSet) (8 3 anll ir_catPS) (9 2 anll ir_setIsSet) (10 3 anll ir_catPS)
				(11 3 anll ir_czIsSet) (12 2 anll ir_czIsSet) (13 3 anll ir_setIsSet) (14 3 anll ir_setIsSet)
				(15 3 anll ir_setIsSet)))
		# number of opG / opR rows
		(define nSem 14)
		(define (semNeg tab wrap p3 gF gB i)
			(lambda (j) (define row (mm1-nth (- j 1) tab))
				(if row
					(let ((%m34 row))
						(cond
							((and (pair? %m34) (pair? (cdr %m34)) (pair? (cdr (cdr %m34))) (pair? (cdr (cdr (cdr %m34)))) (null? (cdr (cdr (cdr (cdr %m34))))))
								(let* ((t (car %m34)) (k (car (cdr %m34))) (p (car (cdr (cdr %m34)))) (s (car (cdr (cdr (cdr %m34)))))) (catNegD k p (catNegF gF gB i t s))))
							(else (error "match: no arm matches" %m34))))
					(nexN 3
						`(mtd ,(catNegAll (lambda (n) (wrap (catNegF gF gB i (+ n 1) 'ir_czIsSet))) 3)
							(La1i ,p3))))))
		(define (semNeg%m tab wrap p3 gF gB i)
			(mm1-lazy
				(tac-return
					(mm1-efn
						(lambda (j)
							(mm1-lazy
								(let ((row (mm1-nth (- j 1) tab))) (if row (tac-return (let ((%m35 row)) (cond ((and (pair? %m35) (pair? (cdr %m35)) (pair? (cdr (cdr %m35))) (pair? (cdr (cdr (cdr %m35)))) (null? (cdr (cdr (cdr (cdr %m35)))))) (let* ((t (car %m35)) (k (car (cdr %m35))) (p (car (cdr (cdr %m35)))) (s (car (cdr (cdr (cdr %m35)))))) (catNegD k p (catNegF gF gB i t s)))) (else (error "match: no arm matches" %m35))))) (tac-bind (tac-bind (catNegAll%m (mm1-efn (lambda (n) (mm1-lazy (mm1-call wrap (catNegF gF gB i (+ n 1) 'ir_czIsSet))))) 3) (lambda (%u37) (tac-return `(mtd ,%u37 (La1i ,p3))))) (lambda (%v38) (tac-return (nexN 3 %v38))))))))))))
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
						(lambda (%v41) (catSel%m (rNeg gF gB i) nSem row %v41)))
					(lambda (%v42)
						(tac-return
							(list (orIn nSem row (catEiN (list h1l bS) `(iand ,(fP 2 gF 1) ,(qP 2 gQ '(2)))))
								%v42))))))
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
						(lambda (%v45)
							(catSel%m (rNeg 'anlr '(Lsyl (ax_mp ir_setIsSet ir_pairIsSet) anll) i) nSem row
								%v45)))
					(lambda (%v46)
						(tac-return
							(list
								(orIn nSem row (catEiN (list bS (gAt 1 'anll) bS) `(iand ,(fP2 3 'anlr 1) ,(qP 3 'anr '(3)))))
								%v46))))))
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
						(lambda (%v51) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) i) nSem 3 %v51)))
					(lambda (%v53)
						(tac-bind
							(tac-bind
								(catExN (bsL3 1 'anr 'anl) 1 `(bitrd (Lsyl bian1 ,(qP 3 'anr '(1 2 3))) (bitrd ,(catSel (lambda (j) `(mtd ,(catNegF (gAt 3 'anl) (gAt 3 '(La1i ir_czIsSet)) i (+ j 1) 'ir_czIsSet) (La1i anl))) 3 (- i 1) `(Lsyl bian1 ,(gAt 3 'anl))) ,congX)))
								(lambda (%v52) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) i) nSem 3 %v52)))
							(lambda (%v54) (tac-return (list %v53 %v54))))))))
		(define (semFin pair%)
			(let ((%m54 pair%))
				(cond
					((and (pair? %m54) (pair? (cdr %m54)) (null? (cdr (cdr %m54))))
						(let* ((g (car %m54)) (r (car (cdr %m54)))) `(iand ,g ,r)))
					(else (error "match: no arm matches" %m54)))))
		# Run-time semantics of the catalog entries on a decoded argument list
		(theorem F ir_semConst1 ((V L class) (f q w x set))
			#"ir_isSet L -> f = ir_fConst1 L -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> wNum V c1 L x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind (semSingle 'anlr 'anll 'anr 0 1 'anll `(Lsyl ir_catNumL ,(eqAt 2 1)))
							(lambda (%v56) (tac-return (semFin %v56))))
						(lambda (%u57) (tac-return `(exp @ exp ,%u57)))))))
		(theorem F ir_semConst64 ((V L class) (f q w x set))
			#"ir_isSet L -> f = ir_fConst64 L -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> wNum V c64 L x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind (semSingle 'anlr 'anll 'anr 1 2 'anll `(Lsyl ir_catNumL ,(eqAt 2 1)))
							(lambda (%v59) (tac-return (semFin %v59))))
						(lambda (%u60) (tac-return `(exp @ exp ,%u60)))))))
		(theorem F ir_semEq64 ((V class) (f q b a w x set))
			#"f = ir_fEq64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> a =s b /\ wNum V c1 c1 x \/ ~ a =s b /\ wNum V c1 cz x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(semArith 2 `(orld (orld ,(gAt 3 'anl)))
								`(oreqd (aneq1d (sylc eqeq ,(seqAt 3 2) ,(seqAt 3 1))) (aneq1d (noteqd (sylc eqeq ,(seqAt 3 2) ,(seqAt 3 1))))))
							(lambda (%v62) (tac-return (semFin %v62))))
						(lambda (%u63) (tac-return `(exp ,%u63)))))))
		(theorem F ir_semAdd64 ((V class) (f q b a w x set))
			#"f = ir_fAdd64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> wAdd V c64 a b x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(semArith 3 `(orld (orrd ,(gAt 3 'anl)))
								`(bitrd (Lsyl ir_catAddCong1 ,(seqAt 3 2)) (Lsyl wAddCong2 ,(seqAt 3 1))))
							(lambda (%v65) (tac-return (semFin %v65))))
						(lambda (%u66) (tac-return `(exp ,%u66)))))))
		(theorem F ir_semSub64 ((V class) (f q b a w x set))
			#"f = ir_fSub64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> wSub V c64 a b x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(semArith 4 `(orrd ,(gAt 3 'anl))
								`(bitrd (Lsyl wSubCong1 ,(seqAt 3 2)) (Lsyl wSubCong2 ,(seqAt 3 1))))
							(lambda (%v68) (tac-return (semFin %v68))))
						(lambda (%u69) (tac-return `(exp ,%u69)))))))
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
							(lambda (%v71) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 5) nSem 4 %v71)))
						(lambda (%u72)
							(tac-bind
								(tac-bind (catExN (list (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anl))) (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anr)))) 1 `(bitrd (Lsyl bian1 (iand ,(gAt 2 'anl) ,(qP 2 'anr '(1 2)))) (Lsyl ir_catZextCong ,(seqAt 2 1)))) (lambda (%v73) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 5) nSem 4 %v73)))
								(lambda (%u74) (tac-return `(exp @ iand ,%u72 ,%u74)))))))))
		(theorem F ir_semLoad8 ((bound k set) (V class) (f q b a w x set))
			#"f = ir_fLoad8 -> q = ir_l3 b a w -> ((ir_opG V f q <-> E. k (wNum V c64 c1 k /\ state_readable V c64 w a b k)) /\ (ir_opR V f q x <-> E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(tac-bind
						(tac-bind
							(catExN (bsL3 1 'anr 'anlr) 1
								`(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (exeqd (aneq2d (Lmpd ,(seqAt 3 1) (Lmpd ,(seqAt 3 2) (Lmpd ,(seqAt 3 3) (La1i ir_catRdCong))))))))
							(lambda (%v76) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 6) nSem 5 %v76)))
						(lambda (%u77)
							(tac-bind
								(tac-bind (catExN (bsL3 1 'anr 'anlr) 1 `(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (exeqd (aneq2d (Lmpd ,(seqAt 3 1) (Lmpd ,(seqAt 3 2) (Lmpd ,(seqAt 3 3) (La1i ir_catLdCong)))))))) (lambda (%v78) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 6) nSem 5 %v78)))
								(lambda (%u79) (tac-return `(exp @ iand ,%u77 ,%u79)))))))))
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
							(lambda (%v81) (catSel%m (gNeg 'anlr 'anll 7) nSem 6 %v81)))
						(lambda (%u82)
							(tac-bind
								(tac-bind (catExN (cons (lambda (m) (list (gAt (- m 1) 'anll) (dF m 'anlr 'anll 'anll 7))) (bsL3 2 'anr 'anlr)) 1 `(bitrd (Lsyl bian1 (iand ,(fP 4 'anlr 1) ,(qP 4 'anr '(2 3 4)))) (Lmpd ,(seqAt 4 2) (Lmpd ,(seqAt 4 3) (Lmpd ,(seqAt 4 4) (La1i ir_catCellCong)))))) (lambda (%v83) (catSel%m (rNeg 'anlr 'anll 7) nSem 6 %v83)))
								(lambda (%u84) (tac-return `(exp @ exp @ iand ,%u82 ,%u84)))))))))
		(theorem F ir_semAddr ((V S class) (f q v w x set))
			#"ir_isSet S -> f = ir_fAddr v S -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> x =s v))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind (tac-bind (semPair 8 7) (lambda (%v86) (tac-return (semFin %v86))))
						(lambda (%u87) (tac-return `(exp @ exp ,%u87)))))))
		(theorem F ir_semMem ((V class) (f q h w x set))
			#"f = ir_fMem h -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> x =s h))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind (semSingle 'anl bS 'anr 9 8 bS `(Lsyl eqeq2 ,(seqAt 2 1)))
							(lambda (%v89) (tac-return (semFin %v89))))
						(lambda (%u90) (tac-return `(exp ,%u90)))))))
		(theorem F ir_semTable ((V E class) (f q h w x set))
			#"ir_isSet E -> f = ir_fTable h E -> q = ir_l1 w -> (ir_opG V f q /\ (ir_opR V f q x <-> x =s h))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind (tac-bind (semPair 10 9) (lambda (%v92) (tac-return (semFin %v92))))
						(lambda (%u93) (tac-return `(exp @ exp ,%u93)))))))
		(theorem F ir_catByteCong1 ((V N class) (x x2 i b set))
			#"x =s x2 -> (wByte V N x i b <-> wByte V N x2 i b)"
			'(!! exeqd s @ aneq2d @ !! exeqd t @ aneq1d opCongA))
		# Run-time semantics of `ltu64`: total on two 64-bit words, the 1-bit word 1 iff `a < b` unsigned, else 0
		(theorem F pub ir_semLtu64 ((V class) (f q b a w x set))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> ((ir_opG V f q <-> wW V c64 a /\ wW V c64 b) /\ (ir_opR V f q x <-> wLt V c64 a b /\ wNum V c1 c1 x \/ ~ wLt V c64 a b /\ wNum V c1 cz x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind
						(tac-bind
							(catExN (bsL3 1 'anr 'anlr) 1
								`(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (aneqd (Lsyl wWCong ,(seqAt 3 2)) (Lsyl wWCong ,(seqAt 3 1)))))
							(lambda (%v95) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 11) nSem 10 %v95)))
						(lambda (%u96)
							(tac-bind
								(tac-bind (catExN (bsL3 1 'anr 'anlr) 1 `(bitrd (Lsyl bian1 (iand ,(gAt 3 'anl) ,(qP 3 'anr '(1 2 3)))) (oreqd (aneq1d (bitrd (Lsyl wLtCong1 ,(seqAt 3 2)) (Lsyl wLtCong2 ,(seqAt 3 1)))) (aneq1d (noteqd (bitrd (Lsyl wLtCong1 ,(seqAt 3 2)) (Lsyl wLtCong2 ,(seqAt 3 1)))))))) (lambda (%v97) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 11) nSem 10 %v97)))
								(lambda (%u98) (tac-return `(exp @ iand ,%u96 ,%u98)))))))))
		# Run-time semantics of `trunc8`: total on a 64-bit word, the result is its octet 0
		(theorem F pub ir_semTrunc8 ((bound k set) (V class) (f q a w x set))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> ((ir_opG V f q <-> wW V c64 a) /\ (ir_opR V f q x <-> E. k (wNum V c64 cz k /\ wByte V c64 a k x)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(tac-bind
						(tac-bind
							(catExN
								(list (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anl))) (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anr))))
								1
								`(bitrd (Lsyl bian1 (iand ,(gAt 2 'anl) ,(qP 2 'anr '(1 2)))) (Lsyl wWCong ,(seqAt 2 1))))
							(lambda (%v100) (catSel%m (gNeg 'anl '(La1i ir_czIsSet) 12) nSem 11 %v100)))
						(lambda (%u101)
							(tac-bind
								(tac-bind (catExN (list (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anl))) (lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anr)))) 1 `(bitrd (Lsyl bian1 (iand ,(gAt 2 'anl) ,(qP 2 'anr '(1 2)))) (exeqd (aneq2d (Lsyl ir_catByteCong1 ,(seqAt 2 1)))))) (lambda (%v102) (catSel%m (rNeg 'anl '(La1i ir_czIsSet) 12) nSem 11 %v102)))
								(lambda (%u103) (tac-return `(exp @ iand ,%u101 ,%u103)))))))))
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
		(theorem F ir_gateAddr ((bound b set) (V P S class) (f v x set))
			#"ir_isSet S -> f = ir_fAddr v S -> (ir_gate V P f x <-> (E. b ir_block v S b e. P -> E. b ir_block x S b e. P))"
			'(exp @ !! ir_catGateC aux1 aux2 (La1i ir_czIsSet) (Lsyl (ax_mp ir_catS1 ir_pairIsSet) anl) (imp ir_tyAddr)
				(sylc ir_valCode (Lsyl anl anl) anr)))
		(theorem F ir_gateMem ((V P class) (f h x set)) #"f = ir_fMem h -> ir_gate V P f x"
			'(!! iald aux1 @ !! iald aux2 @ exp @ Lsyl (ax_mp ir_catS2 ir_valMem) @ Lsyl anr @ mpbid (Lsyl ir_tyMem anl)
				anr))
		(theorem F pub ir_gateLtu64 ((V P class) (f x set))
			#"f = ir_fLtu64 -> (ir_gate V P f x <-> wW V c1 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 (psS 'ir_catS3 'ir_czIsSet)) 'ir_catS1 'ir_tyLtu64 'ir_valW1)))
		(theorem F pub ir_gateTrunc8 ((V P class) (f x set))
			#"f = ir_fTrunc8 -> (ir_gate V P f x <-> wW V c8 x)"
			(with-dummies (aux1 aux2) (gW (psS 'ir_catS3 'ir_czIsSet) 'ir_catS2 'ir_tyTrunc8 'ir_valW8)))
		# Values of `any`
		(theorem F pub ir_valAny ((V P class) (t x set)) #"t = ir_tAny -> (ir_val V P t x <-> ir_anyVal P x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (catSel%m (valNeg 'Lid '(La1i ir_czIsSet) 4 #false) 7 7 'bian1))))
		(theorem F ir_opqCong ((A B class)) #"A = B -> (ir_opq A <-> ir_opq B)"
			'(oreqd (oreqd (!! exeqd aux1 ir_eqeq1) (!! exeqd aux2 ir_eqeq1)) (exeqd @ !! exeqd aux3 ir_eqeq1)))
		(theorem F ir_tAnyS () #"ir_isSet ir_tAny"
			(psS 'ir_catS4 'ir_czIsSet))
		(theorem F ir_catPNe
			((A B C D T class) (h #"~ A = C") (hA #"ir_isSet A") (hC #"ir_isSet C") (hD #"ir_isSet D"))
			#"ir_isSet B -> T = ir_pair A B -> ~ T = ir_pair C D"
			'(exp @ mtd (La1i h) @ exp @ Lsyl anl @ Lmpd (sylc ir_eqtr (Lsyl ir_eqcom anlr) anr) @ Lmpd
				(La1i hD) @ Lmpd (La1i hC) @ Lmpd anll @ La1i @ ax_mp hA ir_pairInjC))
		(theorem F pub ir_opqNeAny ((T class)) #"ir_opq T -> ~ T = ir_tAny"
			`(eori
				(eori (!! eex aux1 @ ax_mp ir_setIsSet (ir_catPNe ,(catNe 1 4) ir_catS1 ir_catS4 ir_czIsSet))
					(!! eex aux2 @ ax_mp ir_setIsSet (ir_catPNe ,(catNe 2 4) ir_catS2 ir_catS4 ir_czIsSet)))
				(eex @ !! eex aux3 @ ax_mp ir_catPS (ir_catPNe ,(catNe 3 4) ir_catS3 ir_catS4 ir_czIsSet))))
		(theorem F ir_wrapCong ((A B class) (a b x set))
			#"A = B -> a = b -> (ir_wrap A a x <-> ir_wrap B b x)"
			'(exp @ oreqd (aneqd (Lsyl ir_eqeq1 anl) (Lsyl ir_catEqR anr))
				(aneqd (noteqd @ Lsyl ir_eqeq1 anl) (Lsyl ir_catEqR @ sylc ir_pairEq anl anr))))
		(theorem F pub ir_wrapAny ((T class) (a x set)) #"T = ir_tAny -> (ir_wrap T a x <-> x = a)"
			'(bitrd (Lsyl bior2 @ Lsyl (con3 anl) notnot1) bian1))
		(theorem F pub ir_wrapNe ((T class) (a x set)) #"~ T = ir_tAny -> (ir_wrap T a x <-> x = ir_pair T a)"
			'(bitrd (Lsyl bior1 @ con3 anl) bian1))
		(theorem F pub ir_wrapOpq ((T class) (a x set)) #"ir_opq T -> (ir_wrap T a x <-> x = ir_pair T a)"
			'(Lsyl ir_wrapNe ir_opqNeAny))
		# Static signatures of `to-any`, `is` and `cast`: the type operand must be opaque, or `any` for `to-any`
		(theorem F pub ir_tyToAny ((P T class) (f q r set))
			#"ir_isSet T -> f = ir_fToAny T -> (ir_opTy P f q r <-> q = ir_l1 T /\ r = ir_tAny /\ (ir_opq T \/ T = ir_tAny))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr 'anl 13
							`(ir_catExd anl ,(catH2 'anr 'anl 'an3l 13 'ir_setIsSet)
								(aneqd (bitrd (La1i anass) (bitrd (Lsyl bian1 ,(catH3f 'anr)) (aneqd (Lsyl ir_catEqR ,(pq 'anr ei)) (La1i biid)))) (oreqd (Lsyl ir_opqCong anr) (Lsyl ir_eqeq1 anr)))))
						(lambda (%u106) (tac-return `(exp ,%u106)))))))
		(theorem F pub ir_tyIs ((P T class) (f q r set))
			#"ir_isSet T -> f = ir_fIs T -> (ir_opTy P f q r <-> q = ir_l1 ir_tAny /\ r = ir_tWord ir_w1 /\ ir_opq T)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr 'anl 14
							`(ir_catExd anl ,(catH2 'anr 'anl 'an3l 14 'ir_setIsSet)
								(aneqd (bitrd (La1i anass) (Lsyl bian1 ,(catH3f 'anr))) (Lsyl ir_opqCong anr))))
						(lambda (%u108) (tac-return `(exp ,%u108)))))))
		(theorem F pub ir_tyCast ((P T class) (f q r set))
			#"ir_isSet T -> f = ir_fCast T -> (ir_opTy P f q r <-> q = ir_l1 ir_tAny /\ r = T /\ ir_opq T)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(tac-bind
						(tyProof 'anr 'anl 15
							`(ir_catExd anl ,(catH2 'anr 'anl 'an3l 15 'ir_setIsSet)
								(aneqd (bitrd (La1i anass) (bitrd (Lsyl bian1 ,(catH3f 'anr)) (aneqd (La1i biid) (Lsyl ir_catEqR anr)))) (Lsyl ir_opqCong anr))))
						(lambda (%u110) (tac-return `(exp ,%u110)))))))
		# binders `l a w` of a `to-any` / `is` / `cast` disjunct with tag `t`: the type operand, then an `ir_l2` list
		(define (bsAny t)
			(list (lambda (m) (list (gAt (- m 1) 'anll) (dF m 'anlr 'anll 'anll t)))
				(lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anl)))
				(lambda (m) (list bS (dQ m 'anr 'anlr 'ir_catL2 'anr)))))
		(define (anyR t row cong)
			(mm1-lazy
				(tac-bind
					(catExN (bsAny t) 1 `(bitrd (Lsyl bian1 (iand ,(fP 3 'anlr 1) ,(qP 3 'anr '(2 3)))) ,cong))
					(lambda (%v113) (catSel%m (rNeg 'anlr 'anll t) nSem row %v113)))))
		(define anyG
			(lambda (row)
				(orIn nSem row (catEiN (list 'anll bS bS) `(iand ,(fP 3 'anlr 1) ,(qP 3 'anr '(2 3)))))))
		# `E. b a' = ir_pair l b <-> E. b a = ir_pair T b` at depth 3
		(define anyTag `(exeqd (bitrd (Lsyl ir_eqeq1 ,(eqAt 3 2)) (Lsyl ir_catEqR ,(pq (eqAt 3 1) ei)))))
		# Run-time semantics of `to-any`: total, the result is `ir_wrap` of the type operand and the argument
		(theorem F pub ir_semToAny ((V T class) (f q a w x set))
			#"ir_isSet T -> f = ir_fToAny T -> q = ir_l2 a w -> (ir_opG V f q /\ (ir_opR V f q x <-> ir_wrap T a x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(tac-bind (anyR 13 12 `(sylc ir_wrapCong ,(eqAt 3 1) ,(eqAt 3 2)))
						(lambda (%u114) (tac-return `(exp @ exp @ iand ,(anyG 12) ,%u114)))))))
		# `to-any` of an opaque type operand pairs it with the argument
		(theorem F pub ir_semToAnyOpq ((V T class) (f q a w x set))
			#"ir_isSet T -> ir_opq T -> f = ir_fToAny T -> q = ir_l2 a w -> (ir_opG V f q /\ (ir_opR V f q x <-> x = ir_pair T a))"
			'(exp @ exp @ exp @ iand
				(Lsyl anl @ Lmpd anr @ Lmpd anlr @ Lmpd an3l @ La1i (! ir_semToAny V T f q a w x))
				(bitrd (Lsyl anr @ Lmpd anr @ Lmpd anlr @ Lmpd an3l @ La1i ir_semToAny)
					(Lsyl ir_wrapOpq anllr))))
		# `to-any` of an `any` is the identity
		(theorem F pub ir_semToAnyAny ((V class) (f q a w x set))
			#"f = ir_fToAny ir_tAny -> q = ir_l2 a w -> (ir_opG V f q /\ (ir_opR V f q x <-> x =s a))"
			'(exp @ iand
				(Lsyl anl @ Lmpd anr @ Lmpd anl @ La1i @ ax_mp ir_tAnyS (! ir_semToAny V ir_tAny f q a w x))
				(bitrd (Lsyl anr @ Lmpd anr @ Lmpd anl @ La1i @ ax_mp ir_tAnyS ir_semToAny)
					(La1i @ bitr (ax_mp mEqId ir_wrapAny) mSetEq))))
		# Run-time semantics of `is`: total, the 1-bit word 1 iff the `any` came from type `T`, else 0
		(theorem F pub ir_semIs ((bound b set) (V T class) (f q a w x set))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> (ir_opG V f q /\ (ir_opR V f q x <-> E. b a = ir_pair T b /\ wNum V c1 c1 x \/ ~ E. b a = ir_pair T b /\ wNum V c1 cz x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(tac-bind (anyR 14 13 `(oreqd (aneq1d ,anyTag) (aneq1d (noteqd ,anyTag))))
						(lambda (%u116) (tac-return `(exp @ exp @ iand ,(anyG 13) ,%u116)))))))
		# Run-time semantics of `cast`: the guard is that the `any` came from type `T`, the result is its payload
		(theorem F pub ir_semCast ((bound b set) (V T class) (f q a w x set))
			#"ir_isSet T -> f = ir_fCast T -> q = ir_l2 a w -> ((ir_opG V f q <-> E. b a = ir_pair T b) /\ (ir_opR V f q x <-> a = ir_pair T x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(tac-bind
						(tac-bind
							(catExN (bsAny 15) 1
								`(bitrd (Lsyl bian1 (iand ,(fP 3 'anlr 1) ,(qP 3 'anr '(2 3)))) ,anyTag))
							(lambda (%v118) (catSel%m (gNeg 'anlr 'anll 15) nSem 14 %v118)))
						(lambda (%u119)
							(tac-bind
								(anyR 15 14 `(bitrd (Lsyl ir_eqeq1 ,(eqAt 3 2)) (Lsyl ir_catEqR ,(pq (eqAt 3 1) ei))))
								(lambda (%u120) (tac-return `(exp @ exp @ iand ,%u119 ,%u120)))))))))
		# Run-time result typing of `to-any` and `is`
		(theorem F pub ir_gateToAny ((V P T class) (f x set))
			#"ir_isSet T -> f = ir_fToAny T -> (ir_gate V P f x <-> (ir_opq T \/ T = ir_tAny -> ir_anyVal P x))"
			`(exp @ !! ir_catGateC aux1 aux2 (sylc ir_pairIsSet anl (La1i ir_czIsSet))
				(La1i ,(psS 'ir_catS4 'ir_czIsSet)) (imp ir_tyToAny) (Lsyl ir_valAny anr)))
		(theorem F pub ir_gateIs ((V P T class) (f x set))
			#"ir_isSet T -> f = ir_fIs T -> (ir_gate V P f x <-> (ir_opq T -> wW V c1 x))"
			`(exp @ !! ir_catGateC aux1 aux2 (La1i ,(psS (psS 'ir_catS4 'ir_czIsSet) 'ir_czIsSet))
				(La1i ,(psS 'ir_czIsSet 'ir_czIsSet)) (imp ir_tyIs) (Lsyl ir_valW1 anr)))))
