# Every body is one whose steps are met, or one that the lowering refuses
(define-library (backend object proof bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend object proof eval)
		(prefix (only (backend object proof nones) F) backend/object/proof/nones:)
		(prefix (only (backend object proof ints) F) backend/object/proof/ints:)
		(prefix (only (backend object proof fields) F) backend/object/proof/fields:)
		(prefix (only (backend object proof raws) F) backend/object/proof/raws:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/bodies"))
		(import-unit F backend/object/proof/nones:F)
		(import-unit F backend/object/proof/ints:F)
		(import-unit F backend/object/proof/fields:F)
		(import-unit F backend/object/proof/raws:F)
		(define F (congr-lemmas F '((obl_codes 3 #t))))
		# the ops, a form and its arity, that `ol-fits-let` and `ol-fits-do` refuse whatever their operands are
		(define let-refused '(("bWord" 1) ("bCode" 2) ("bStore" 3) ("bForget" 2) ("oKind" 1) ("oSlots" 1) ("oOctets" 1) ("oSet" 3) ("oStore" 4)))
		(define do-refused
			'(("bConst" 2) ("bAddr" 1) ("bAdd" 3) ("bSub" 3) ("bEq" 2) ("bLtu" 2) ("bZext" 2) ("bTrunc" 2) ("bShl" 3) ("bLshr" 2)
				("bMul" 3) ("bDivu" 2) ("bRemu" 2) ("bWord" 1) ("bCode" 2) ("bLoad" 2) ("bRead" 3) ("bWrite" 3) ("bMmap" 1) ("bFdRead" 3) ("bFdWrite" 3) ("oEmpty" 0) ("oAddr" 1) ("oToAny" 1) ("oCast" 2) ("oKind" 1)
				("oSame" 2) ("oSlots" 1) ("oOctets" 1) ("oGet" 2) ("oLoad" 3)))
		(define (name . xs) (string->symbol (string-concatenate xs)))
		(define (refusal prefix fits)
			(λ (f)
				(let* ((ys (take '(Y1 Y2 Y3 Y4) (cadr f))) (op (cons (name "sx_" (car f)) ys)))
					(list (name prefix (car f)) ys '() (list fits (if (equal? (substring (car f) 0 1) "b") (list 'sx_oB op) op))))))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				(append (map (refusal "obq_noLet" 'ol_fits_let) let-refused) (map (refusal "obq_noDo" 'ol_fits_do) do-refused)))))

		(theorem F obl_layoutOf ((X U P D Q L class)) #"obl_compiled X U P D Q L -> yb_layout P D" (pth 'Lid 'anl 'anr 'anl))
		(theorem F obl_codesOf ((X U P D Q L class)) #"obl_compiled X U P D Q L -> obl_codes L P D"
			`(mpbird (Lsyl congr_obl_codes (iand anr (iand ,same ,same))) (Lsyl obl_wordsAre ,(pth 'Lid 'anl 'anl))))
		(def F local obl_met((X U P D Q L S class)) wff #"obl_compiled X U P D Q L -> obl_sims P D Q L S")
		(theorem F obl_metC ((X U P D Q L S S2 class)) #"S = S2 -> (obl_met X U P D Q L S <-> obl_met X U P D Q L S2)"
			'(imeqd (La1i Lbiid) obl_simsC))

		(define (from-layout thm) `(Lsyl ,thm obl_layoutOf))

		# --The induction IND over the forms (NAME PROOF AT ARITY), PROOF from the types of the AT parts; CONG is that of the statement
		(define (setted name n) (fold (λ (p i) `(ax_mp ws_setSet ,p)) (string->symbol (string-append "sx_" name "_set")) (iota 0 1 n)))
		(define (forms ind bound cong cases)
			`(!! ,ind ,@bound . ,(map (λ (c)
				(let ((in `(!! sx_abI u v ,cong)) (hyps (caddr c)) (set (setted (car c) (list-ref c 3))))
					(if (= hyps 0) `(ax_mp ,(cadr c) (ax_mp ,set ,in))
						(fold (λ (p i) `(exp ,p)) `(sylc ,in (La1i ,set) ,(cadr c)) (iota 1 1 hyps))))) cases)))
		(define (by-forms ind bound cong cases) `(Lsyl (!! sx_abE u v ,cong) ,(forms ind bound cong cases)))
		(define (any-of p) `(La1i ,p))
		(define (of-b name n p) (list name (any-of p) n n))
		(define (no-let form) (of-b form (cadr (assoc form let-refused)) `(La1i (obl_refusedLet ,(name "obq_noLet" form)))))
		(define (no-do form) (of-b form (cadr (assoc form do-refused)) `(La1i (obl_refusedDo ,(name "obq_noDo" form)))))

		(define let-b '(Lsyl obl_metC (Lmpd (La1i mEqId) (Lmpd sx_oB_eq (La1i (ax_mp mEqId sx_oLet_eq))))))
		(theorem F obl_metLetB1 ((X U P D Q L F class) (x k set) (bound a b c u v set)) #"sx_isBOp F -> obl_met X U P D Q L (sx_oLet x (sx_oB F) k)"
			(by-forms 'sx_isBOpInd '(a b c) let-b
				(list (of-b "bConst" 2 (from-layout 'obl_simConst)) (of-b "bAddr" 1 'obl_simBAddr)
					(of-b "bAdd" 3 (from-layout 'obl_simAdd)) (of-b "bSub" 3 (from-layout 'obl_simSub))
					(of-b "bEq" 2 (from-layout 'obl_simEq)) (of-b "bLtu" 2 (from-layout 'obl_simLtu))
					(of-b "bZext" 2 (from-layout 'obl_simZext)) (of-b "bTrunc" 2 (from-layout 'obl_simTrunc))
					(of-b "bShl" 3 (from-layout 'obl_simShl)) (of-b "bLshr" 2 (from-layout 'obl_simLshr))
					(of-b "bMul" 3 (from-layout 'obl_simMul)) (of-b "bDivu" 2 (from-layout 'obl_simDivu)) (of-b "bRemu" 2 (from-layout 'obl_simRemu))
					(no-let "bWord") (no-let "bCode") (of-b "bLoad" 2 (from-layout 'obl_simBLoad)) (no-let "bStore") (no-let "bForget")
					(of-b "bRead" 3 (from-layout 'obl_simBRead)) (of-b "bWrite" 3 (from-layout 'obl_simBWrite)) (of-b "bMmap" 1 (from-layout 'obl_simBMmap))
					(of-b "bFdRead" 3 (from-layout 'obl_simBFdRead)) (of-b "bFdWrite" 3 (from-layout 'obl_simBFdWrite)))))
		(theorem F obl_metLetB ((X U P D Q L F class) (x k set)) #"sx_isBOp F -> obl_met X U P D Q L (sx_oLet x (sx_oB F) k)" (named 'obl_metLetB1))
		(define do-b '(Lsyl obl_metC (Lmpd (La1i mEqId) (Lsyl sx_oDo_eq sx_oB_eq))))
		(theorem F obl_metDoB1 ((X U P D Q L F class) (k set) (bound a b c u v set)) #"sx_isBOp F -> obl_met X U P D Q L (sx_oDo (sx_oB F) k)"
			(by-forms 'sx_isBOpInd '(a b c) do-b
				(append (map no-do '("bConst" "bAddr" "bAdd" "bSub" "bEq" "bLtu" "bZext" "bTrunc" "bShl" "bLshr" "bMul" "bDivu" "bRemu" "bWord" "bCode" "bLoad"))
					(list (of-b "bStore" 3 (from-layout 'obl_simBStore)) (of-b "bForget" 2 (from-layout 'obl_simBForget)))
					(map no-do '("bRead" "bWrite" "bMmap" "bFdRead" "bFdWrite")))))
		(theorem F obl_metDoB ((X U P D Q L F class) (k set)) #"sx_isBOp F -> obl_met X U P D Q L (sx_oDo (sx_oB F) k)" (named 'obl_metDoB1))

		(define let-o '(Lsyl obl_metC (Lmpd (La1i mEqId) (Lmpd Lid (La1i (ax_mp mEqId sx_oLet_eq))))))
		(theorem F obl_metLet1 ((X U P D Q L F class) (x k set) (bound a b c d u v set)) #"sx_isOOp F -> obl_met X U P D Q L (sx_oLet x F k)"
			(by-forms 'sx_isOOpInd '(a b c d) let-o
				(list (list "oEmpty" (from-layout 'obl_simEmpty) 0 0) (list "oB" 'obl_metLetB 1 1)
					(of-b "oAddr" 1 'obl_simAddr) (of-b "oToAny" 1 (from-layout 'obl_simToAny))
					(of-b "oCast" 2 '(Lsyl obl_simCast (iand obl_layoutOf obl_codesOf)))
					(no-let "oKind") (of-b "oSame" 2 (from-layout 'obl_simSame)) (no-let "oSlots") (no-let "oOctets")
					(of-b "oGet" 2 (from-layout 'obl_simsGet)) (no-let "oSet") (of-b "oLoad" 3 (from-layout 'obl_simLoad)) (no-let "oStore"))))
		(theorem F obl_metLet ((X U P D Q L F class) (x k set)) #"sx_isOOp F -> obl_met X U P D Q L (sx_oLet x F k)" (named 'obl_metLet1))
		(define do-o '(Lsyl obl_metC (Lmpd (La1i mEqId) sx_oDo_eq)))
		(theorem F obl_metDo1 ((X U P D Q L F class) (k set) (bound a b c d u v set)) #"sx_isOOp F -> obl_met X U P D Q L (sx_oDo F k)"
			(by-forms 'sx_isOOpInd '(a b c d) do-o
				(append (list (list "oEmpty" '(La1i (obl_refusedDo obq_noDooEmpty)) 0 0) (list "oB" 'obl_metDoB 1 1))
					(map no-do '("oAddr" "oToAny" "oCast" "oKind" "oSame" "oSlots" "oOctets" "oGet"))
					(list (of-b "oSet" 3 (from-layout 'obl_simSet)) (no-do "oLoad") (of-b "oStore" 4 (from-layout 'obl_simStore))))))
		(theorem F obl_metDo ((X U P D Q L F class) (k set)) #"sx_isOOp F -> obl_met X U P D Q L (sx_oDo F k)" (named 'obl_metDo1))

		(theorem F obl_metAll((X U P D Q L S class) (bound a b c d e f u v set)) #"sx_isOTerm S -> obl_met X U P D Q L S"
			(by-forms 'sx_isOTermInd '(a b c d e f) 'obl_metC
				(list (list "oLet" `(Lsyl obl_metLet ,(at 3 1)) 4 3) (list "oDo" `(Lsyl obl_metDo ,(up 2)) 3 2)
					(list "oBranch" (any-of (from-layout 'obl_simBranch)) 5 3) (of-b "oJump" 2 'obl_simsJump) (of-b "oJumpInd" 2 'obl_simsJumpInd)
					(of-b "oExit" 1 (from-layout 'obl_simExit)) (of-b "oNew" 6 'obl_simsNew))))
		(theorem F pub obl_everyBody ((X U P D Q L S class)) #"sx_isOTerm S -> obl_compiled X U P D Q L -> obl_sims P D Q L S" (named 'obl_metAll))
		))
