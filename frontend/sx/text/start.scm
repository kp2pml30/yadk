# An octet with nothing open (read.scm, `rd-start`): if the state behind it completes a text, so does the one before it
(define-library (frontend sx text start)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx text literal) num)
		(prefix (only (frontend sx text states) F) frontend/sx/text/states:))
	(export F set differ plain inner-tree)
	(begin
		(define F (unit "frontend/sx/text/start"))
		(import-unit F frontend/sx/text/states:F)

		(define (set p) `(Lsyl sx_indSet ,p))
		(define nil '(La1i (ax_mp sx_dNil_set Lid)))

		# -- An octet, by its class

		# the end of a line in front of I, or the end of the text: J is the text there
		(def F local sxsLine ((J I class) (dummy e j set)) wff
			#"((sxrSeq J /\ sxuStop J) /\ sxt_note J I) /\ A. e A. j (sxt_datums I e j -> sxt_datums J e j)")
		(theorem F sxsLineAt ((bound e j set) (J I class))
			#"sxsLine J I <-> ((sxrSeq J /\ sxuStop J) /\ sxt_note J I) /\ A. e A. j (sxt_datums I e j -> sxt_datums J e j)" 'biid)
		# the octet C of the class Q in front of I, together J
		(def F local sxsOctet ((C Q J I class)) wff
			#"(sx_head Q = sym_cLine -> sxsLine J I) /\ (~ sx_head Q = sym_cLine -> J = seq_cons (natv C) I /\ sxoPlain (natv C) Q)")

		(define classes '(cSpace cHash cOpen cClose cMark cLetter cDigit cInner cBad))
		(define (differ p a b) `(mtbird (Lsyl Teqeq1 ,p) (La1i ,(sx-sym-ne a b))))
		# G -> .. from P : G -> sxoPlain C Q, by K of a class and of the proof of what it says, 1 fact behind G
		(define (plain p k)
			(apply open (cons (snd p) (map (λ (c) (list '() (k c (if (eq? c 'cBad) 'anr (fst 'anr)) (snd 'anr)))) classes))))
		# the same if it is known by P that the class is one of KS; other cases are absurd
		(define (among p ks known k)
			(plain p (λ (c head fact)
				(if (memq c ks) (k c fact)
					(let loop ((ks ks) (known (down known)) (head head))
						(if (null? (cdr ks)) `(sylc absurd ,(differ head c (car ks)) ,known)
							(let ((all (reverse ks)))
								(cases* known (loop (reverse (cdr all)) 'anr (down head)) (loop (list (car all)) 'anr (down head))))))))))
		(theorem F sxsNumeral ((C Q class))
			#"sxoPlain C Q /\ (sx_head Q = sym_cLetter \/ sx_head Q = sym_cDigit) -> sxt_letter C \/ sxt_decimal C"
			(among 'anl '(cLetter cDigit) 'anr (λ (c fact) (if (eq? c 'cLetter) `(orld ,fact) `(orrd ,fact)))))
		(theorem F sxsInner ((C Q class))
			#"sxoPlain C Q /\ (sx_head Q = sym_cLetter \/ sx_head Q = sym_cDigit \/ sx_head Q = sym_cInner) -> sxt_inner C"
			(among 'anl '(cLetter cDigit cInner) 'anr
				(λ (c fact) (case c ((cLetter) `(orld (orld ,fact))) ((cDigit) `(orld (orrd ,fact))) (else fact)))))
		(define inner-tree '(or (or (or (or (in 97 122) (in 65 90)) (= 95)) (in 48 57)) (or (or (= 42) (= 43)) (or (= 45) (or (= 62) (= 63))))))
		(theorem F sxsNotInner ((C Q class))
			#"(pNat C /\ sxoPlain C Q) /\ (~ (sx_head Q = sym_cLetter \/ sx_head Q = sym_cDigit \/ sx_head Q = sym_cInner) /\ ~ sx_head Q = sym_cBad) -> ~ sxt_inner C"
			(let ((not-one (fst (snd (up 1)))) (nat (downs 2 (fst 'anl))))
				(plain (snd 'anl) (λ (c head fact)
					(let ((no (λ (tree) `(Lsyl inot (exp ,(clash tree inner-tree (down fact) 'anr nat))))))
						(case c
							((cSpace) (no '(or (= 9) (= 32))))
							((cHash) (no '(= 35)))
							((cOpen) (no '(= 40)))
							((cClose) (no '(= 41)))
							((cMark) (no '(snd (or (fst (= 39)) (or (fst (= 44)) (fst (= 96)))))))
							((cLetter) `(sylc absurd ,not-one (orld (orld ,head))))
							((cDigit) `(sylc absurd ,not-one (orld (orrd ,head))))
							((cInner) `(sylc absurd ,not-one (orrd ,head)))
							(else `(sylc absurd ,(snd (snd (up 1))) ,head))))))))

		# -- What a state says of the rest I of the text, by the token that is open in it

		(def F local sxsNote ((D A K I class) (dummy i set)) wff #"E. i (sx_ind sxt_noteRule (ws_pr I i) /\ sxzNext D A K i)")
		(theorem F sxsNoteAt ((bound i set) (D A K I class)) #"sxsNote D A K I <-> E. i (sx_ind sxt_noteRule (ws_pr I i) /\ sxzNext D A K i)" 'biid)
		(def F local sxsState ((D T A K I class)) wff
			#"(((sx_head T = sym_tNone -> sxzNext D A K I) /\ (sx_head T = sym_tNote -> sxsNote D A K I)) /\ ((sx_head T = sym_tHash -> sxzNext D A K (seq_cons sxt_hash I)) /\ (sx_head T = sym_tHex -> sxzNext D A K (seq_cons sxt_hash (seq_cons sxt_x I))))) /\ ((sx_head T = sym_tName -> sxzName D A K u100 (natv (sx_arg1 T)) I) /\ (sx_head T = sym_tNumber -> natv (sx_arg1 T) = Tb0 (Tb1 (Tb0 u1)) \/ natv (sx_arg1 T) = u10 -> sxzNumber D A K (natv (sx_arg1 T)) (natv (sx_arg2 T)) I))")
		(def F local sxsLive ((D S I class)) wff #"sx_head S = sym_rAt /\ sxsState D (sx_arg1 S) (sx_arg2 S) (sx_arg3 S) I")
		(theorem F sxsNoteC ((D A K I B L class)) #"A = B /\ K = L -> (sxsNote D A K I <-> sxsNote D B L I)"
			(all '(i) `(aneq2d (Lsyl sxzNextC (iand Lid ,refl)))))
		(define digits-eq (λ (b n) (all '(x j) `(aneq2d (aneqd (Lsyl sx_indCong ,(pair* refl (pair b n) refl))
			,(all '(e f) `(aneq2d (Lsyl sx_indCong ,(pair (pair (fst 'anl) (snd 'anl)) refl)))))))))
		(theorem F sxsNameC ((D A K B N I C L E M class)) #"(A = C /\ K = L) /\ (B = E /\ N = M) -> (sxzName D A K B N I <-> sxzName D C L E M I)"
			(digits-eq (fst 'anr) (snd 'anr)))
		(theorem F sxsNumberC ((D A K B N I C L E M class)) #"(A = C /\ K = L) /\ (B = E /\ N = M) -> (sxzNumber D A K B N I <-> sxzNumber D C L E M I)"
			(digits-eq (fst 'anr) (snd 'anr)))
		(theorem F sxsStateC ((D T A K I S B L class)) #"T = S /\ (A = B /\ K = L) -> (sxsState D T A K I <-> sxsState D S B L I)"
			(lets ((head '(Lsyl Teqeq1 (Lsyl sx_headEq anl))) (next `(Lsyl sxzNextC (iand anr ,refl)))
					(arg (λ (f) `(Lsyl natvEq (Lsyl ,f anl)))) (one (arg 'sx_arg1Eq)))
				`(aneqd (aneqd (aneqd (imeqd ,head ,next) (imeqd ,head (Lsyl sxsNoteC anr))) (aneqd (imeqd ,head ,next) (imeqd ,head ,next)))
					(aneqd (imeqd ,head (Lsyl sxsNameC (iand anr (iand ,refl ,one))))
						(imeqd ,head (imeqd (oreqd (Lsyl Teqeq1 ,one) (Lsyl Teqeq1 ,one)) (Lsyl sxsNumberC (iand anr (iand ,one ,(arg 'sx_arg2Eq))))))))))
		(theorem F sxsLiveC ((D S R I class)) #"S = R -> (sxsLive D S I <-> sxsLive D R I)"
			'(aneqd (Lsyl Teqeq1 sx_headEq) (Lsyl sxsStateC (iand sx_arg1Eq (iand sx_arg2Eq sx_arg3Eq)))))
		# the reader has given up
		(theorem F sxsBad ((D S I class) (Q wff)) #"S = sx_rBad -> sxsLive D S I -> Q"
			`(exp (sylc absurd (mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq anl) (La1i sx_headNode))) (La1i sym_rBad_ne_rAt)) ,(fst 'anr))))
		(theorem F sxsAt ((D S T A K I class)) #"S = sx_rAt T A K -> sxsLive D S I -> sxsState D T A K I"
			(let ((part (λ (f node) `(mEqTrd (Lsyl ,f anl) (La1i ,node)))))
				`(exp (mpbid (Lsyl sxsStateC (iand ,(part 'sx_arg1Eq 'sx_arg1Node) (iand ,(part 'sx_arg2Eq 'sx_arg2Node) ,(part 'sx_arg3Eq 'sx_arg3Node))))
					,(snd 'anr)))))
		(define node '(La1i sx_headNode))
		(theorem F sxsIsNone ((D A K I class)) #"sxsState D sx_tNone A K I -> sxzNext D A K I" `(Lmpd ,node ,(fst (fst 'anl))))
		(theorem F sxsIsNote ((D A K I class)) #"sxsState D sx_tNote A K I -> sxsNote D A K I" `(Lmpd ,node ,(snd (fst 'anl))))
		(theorem F sxsIsHash ((D A K I class)) #"sxsState D sx_tHash A K I -> sxzNext D A K (seq_cons sxt_hash I)" `(Lmpd ,node ,(fst (snd 'anl))))
		(theorem F sxsIsHex ((D A K I class)) #"sxsState D sx_tHex A K I -> sxzNext D A K (seq_cons sxt_hash (seq_cons sxt_x I))"
			`(Lmpd ,node ,(snd (snd 'anl))))
		(define (natv-is p) `(mEqTrd (Lsyl natvEq (La1i ,p)) ,refl))
		(theorem F sxsIsName ((D A K N I class)) #"sxsState D (sx_tName N) A K I -> sxzName D A K u100 (natv N) I"
			`(mpbid (Lsyl sxsNameC (iand (iand ,refl ,refl) (iand ,refl ,(natv-is 'sx_arg1Node)))) (Lmpd ,node ,(fst 'anr))))
		(theorem F sxsIsNumber ((D A K B N I C class))
			#"natv B = C /\ (C = Tb0 (Tb1 (Tb0 u1)) \/ C = u10) -> sxsState D (sx_tNumber B N) A K I -> sxzNumber D A K C (natv N) I"
			(let ((base `(mEqTrd ,(natv-is 'sx_arg1Node) ,(fst 'anl))))
				`(exp (mpbid (Lsyl sxsNumberC (iand (iand ,refl ,refl) (iand ,base ,(natv-is 'sx_arg2Node))))
					(Lmpd (mpbird (oreqd (Lsyl Teqeq1 ,base) (Lsyl Teqeq1 ,base)) ,(snd 'anl)) (Lmpd ,node ,(snd (snd 'anr))))))))

		# -- The octet with nothing open

		(theorem F sxsLiveGive ((D X A K I class)) #"(sx_isDatum X /\ sx_isDatum A) /\ sx_isOpen K -> sxsLive D (rd_give X A K) I -> sxzThen D A K X I"
			`(exp (Lmpd (Lmpd (mEqTrd (Lsyl sx_headEq (Lsyl sxwGiveNone anl)) ,node) ,(fst (fst (fst (snd 'anr))))) (Lsyl sxzGive anl))))
		(theorem F sxsLineNext ((D A K J I class)) #"sxsLine J I -> sxzNext D A K I -> sxzNext D A K J"
			`(exp ,(open '(Lsyl (bi1i (!! sxzNextAt e1 j1)) anr)
				(list '(e1 j1) `(Lsyl (bi2i (!! sxzNextAt e1 j1)) ,(ex '(e1 j1) `(iand
					(Lmpd ,(fst 'anr) (Lsyl (!! eal j1) (Lsyl (!! eal e1) ,(snd `(Lsyl (bi1i (!! sxsLineAt e1 j1)) ,(fst (up 1)))))))
					,(snd 'anr))))))))
		(theorem F sxsStart ((D C Q A K J I class))
			#"((sx_isNat C /\ sxrSeq I) /\ (sx_isDatum A /\ sx_isOpen K)) /\ sxsOctet C Q J I -> sxsLive D (rd_start C Q A K) I -> sxzNext D A K J"
			# D facts behind the context, of which the 1st is the state
			(lets ((h (λ (d) (fst (up d)))) (c (λ (d) (fst (fst (h d))))) (seq (λ (d) (snd (fst (h d))))) (a (λ (d) (fst (snd (h d))))) (k (λ (d) (snd (snd (h d)))))
					(c-set (λ (d) `(Lsyl sxzNatSet ,(c d)))) (heads (λ ps (fold (λ (l p) `(iand ,l ,p)) '(La1i tru) ps)))
					# what the state says if it is an `rAt` by the step E and its token has the lemma IS
					(state (λ (step d . ps) `(Lmpd ,(at d 1) (Lsyl sxsAt (Lsyl ,step ,(apply heads ps))))))
					(says (λ (is step d p) `(Lsyl ,is ,(state step d p))))
					(bad (λ (step d . ps) `(Lmpd ,(at d 1) (Lsyl sxsBad (Lsyl ,step ,(apply heads ps))))))
					(literal (λ (is p) `(mpbird (Lsyl sxzNextC (iand (iand ,refl ,refl) (Lsyl seq_consCongX ,is))) ,p)))
					(other `(Lmpd anr ,(snd (snd (up 2)))))
					(text (λ (d) `(iand ,(c-set d) ,(seq d)))))
				`(exp (casesda
					(sylc sxsLineNext (Lmpd anr ,(fst (snd (up 2)))) ,(says 'sxsIsNone 'sxsStartLine 2 'anr))
					(mpbird (Lsyl sxzNextC (iand (iand ,refl ,refl) ,(fst other)))
						,(plain (snd other) (λ (class head fact)
							(case class
								((cSpace) `(Lmpd ,(says 'sxsIsNone 'sxsStartSpace 3 head)
									(Lsyl sxzBlank (iand ,(text 3) ,(cases* fact '(orld anr) '(orrd (orld anr)))))))
								((cHash) (literal fact (says 'sxsIsHash 'sxsStartHash 3 head)))
								((cOpen) (literal fact `(Lmpd ,(says 'sxsIsNone 'sxsStartOpen 3 head)
									(Lsyl sxzOpen (iand (iand ,(set (a 3)) ,(set (k 3))) ,(seq 3))))))
								((cClose)
									(let ((parts `(Lmpd anr (Lsyl sxwParts ,(k 4)))))
										`(casesda
											(mpbird (Lsyl sxzNextC (iand (iand ,refl ,(fst parts)) (Lsyl seq_consCongX ,(down fact))))
												(Lmpd
													(Lmpd (mpbid (Lsyl sxsLiveC (Lsyl sxsStartClose ,(heads (down head) 'anr))) ,(at 4 1))
														(Lsyl sxsLiveGive (iand (iand (sylc rd_revTy ,(a 4) (La1i sx_isDatum_dNil)) ,(fst (snd parts))) ,(snd (snd parts)))))
													(Lsyl sxzClose (iand (iand (iand ,(set (a 4)) ,(set (fst (snd parts)))) ,(set (snd (snd parts)))) ,(seq 4)))))
											,(bad 'sxsStartNoClose 4 (down head) 'anr))))
								((cMark) `(Lmpd ,(says 'sxsIsNone 'sxsStartMark 3 head)
									(Lsyl sxzMark (iand ,(text 3) (iand ,(set (fst fact)) ,(snd fact))))))
								((cLetter) `(Lmpd ,(says 'sxsIsName 'sxsStartLetter 3 head) (Lsyl sxzNameStart (iand ,(text 3) ,fact))))
								((cDigit) `(Lmpd
									(sylc sxsIsNumber (iand (La1i (ax_mp ,(num 10) anr)) (orld ,refl)) ,(state 'sxsStartDigit 3 head))
									(Lsyl sxzDecimalStart (iand ,(text 3) (iand (iand (Lsyl sxzNatSet (Lsyl rd_valueTy ,(c 3)))
										(Lsyl sxdFirst (iand ,(c 3) ,fact))) ,fact)))))
								((cInner) (bad 'sxsStartInner 3 head))
								(else (bad 'sxsStartBad 3 head))))))))))
))
