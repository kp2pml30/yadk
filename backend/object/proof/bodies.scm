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
				("bMul" 3) ("bDivu" 2) ("bRemu" 2) ("bAnd" 2) ("bOr" 2) ("bXor" 2) ("bShlBy" 3) ("bLshrBy" 3) ("bAshrBy" 3) ("bAshr" 3) ("bLts" 3) ("bSext" 2) ("bDivs" 3) ("bRems" 3)
				("bWord" 1) ("bCode" 2) ("bLoad" 2) ("bRead" 3) ("bWrite" 3) ("bMmap" 1) ("bFdRead" 3) ("bFdWrite" 3) ("bAsk" 5) ("bList" 3) ("oEmpty" 0) ("oAddr" 1) ("oToAny" 1) ("oCast" 2) ("oKind" 1)
				("oSame" 2) ("oSlots" 1) ("oOctets" 1) ("oGet" 2) ("oLoad" 3)))
		(define (name . xs) (string->symbol (string-concatenate xs)))
		(define (refusal prefix fits)
			(λ (f)
				(let* ((ys (take '(Y1 Y2 Y3 Y4 Y5) (cadr f))) (op (cons (name "sx_" (car f)) ys)))
					(list (name prefix (car f)) ys '() (list fits (if (equal? (substring (car f) 0 1) "b") (list 'sx_oB op) op))))))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				(append (map (refusal "obq_noLet" 'ol_fits_let) let-refused) (map (refusal "obq_noDo" 'ol_fits_do) do-refused)))))

		(theorem F obl_layoutOf ((X U P D Q L class)) #"obl_compiled X U P D Q L -> yb_layout P D" (pth 'Lid 'anl 'anr 'anl))
		(def F local obl_met((X U P D Q L S class)) wff #"obl_compiled X U P D Q L -> obl_sims P D Q L S")
		(theorem F obl_metC ((X U P D Q L S S2 class)) #"S = S2 -> (obl_met X U P D Q L S <-> obl_met X U P D Q L S2)"
			'(imeqd (La1i Lbiid) obl_simsC))
		(def F local obl_onLet ((P D Q L X F K class)) wff #"obl_ready P D Q L -> obl_lets P D Q L X F K")
		(def F local obl_onDo ((P D Q L F K class)) wff #"obl_ready P D Q L -> obl_dos P D Q L F K")
		(theorem F obl_onLetC ((P D Q L X F F2 K class)) #"F = F2 -> (obl_onLet P D Q L X F K <-> obl_onLet P D Q L X F2 K)" '(imeqd (La1i Lbiid) obl_letsC))
		(theorem F obl_onDoC ((P D Q L F F2 K class)) #"F = F2 -> (obl_onDo P D Q L F K <-> obl_onDo P D Q L F2 K)" '(imeqd (La1i Lbiid) obl_dosC))

		(define (from-layout thm) `(Lsyl ,thm obl_layoutOf))
		(define (ready thm) `(Lsyl ,thm obl_readyLayout))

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
		(define (no-let form) (of-b form (cadr (assoc form let-refused)) `(La1i (obl_refusedLetAt ,(name "obq_noLet" form)))))
		(define (no-do form) (of-b form (cadr (assoc form do-refused)) `(La1i (obl_refusedDoAt ,(name "obq_noDo" form)))))

		(theorem F obl_onLetB1 ((P D Q L F class) (x k set) (bound a b c d e u v set)) #"sx_isBOp F -> obl_onLet P D Q L x (sx_oB F) k"
			(by-forms 'sx_isBOpInd '(a b c d e) '(Lsyl obl_onLetC sx_oB_eq)
				(list (of-b "bConst" 2 (ready 'obl_letConst)) (of-b "bAddr" 1 'obl_letBAddr)
					(of-b "bAdd" 3 (ready 'obl_letAdd)) (of-b "bSub" 3 (ready 'obl_letSub))
					(of-b "bEq" 2 (ready 'obl_letEq)) (of-b "bLtu" 2 (ready 'obl_letLtu))
					(of-b "bZext" 2 (ready 'obl_letZext)) (of-b "bTrunc" 2 (ready 'obl_letTrunc))
					(of-b "bShl" 3 (ready 'obl_letShl)) (of-b "bLshr" 2 (ready 'obl_letLshr))
					(of-b "bMul" 3 (ready 'obl_letMul)) (of-b "bDivu" 2 (ready 'obl_letDivu)) (of-b "bRemu" 2 (ready 'obl_letRemu))
					(of-b "bAnd" 2 (ready 'obl_letAnd)) (of-b "bOr" 2 (ready 'obl_letOr)) (of-b "bXor" 2 (ready 'obl_letXor))
					(of-b "bShlBy" 3 (ready 'obl_letShlBy)) (of-b "bLshrBy" 3 (ready 'obl_letLshrBy)) (of-b "bAshrBy" 3 (ready 'obl_letAshrBy))
					(of-b "bAshr" 3 (ready 'obl_letAshr)) (of-b "bLts" 3 (ready 'obl_letLts)) (of-b "bSext" 2 (ready 'obl_letSext))
					(of-b "bDivs" 3 (ready 'obl_letDivs)) (of-b "bRems" 3 (ready 'obl_letRems))
					(no-let "bWord") (no-let "bCode") (of-b "bLoad" 2 (ready 'obl_letBLoad)) (no-let "bStore") (no-let "bForget")
					(of-b "bRead" 3 (ready 'obl_letBRead)) (of-b "bWrite" 3 (ready 'obl_letBWrite)) (of-b "bMmap" 1 (ready 'obl_letBMmap))
					(of-b "bFdRead" 3 (ready 'obl_letBFdRead)) (of-b "bFdWrite" 3 (ready 'obl_letBFdWrite))
					(of-b "bAsk" 5 (ready 'obl_letBAsk)) (of-b "bList" 3 (ready 'obl_letBList)))))
		(theorem F obl_onLetB ((P D Q L F class) (x k set)) #"sx_isBOp F -> obl_onLet P D Q L x (sx_oB F) k" (named 'obl_onLetB1))
		(theorem F obl_onDoB1 ((P D Q L F class) (k set) (bound a b c d e u v set)) #"sx_isBOp F -> obl_onDo P D Q L (sx_oB F) k"
			(by-forms 'sx_isBOpInd '(a b c d e) '(Lsyl obl_onDoC sx_oB_eq)
				(append (map no-do '("bConst" "bAddr" "bAdd" "bSub" "bEq" "bLtu" "bZext" "bTrunc" "bShl" "bLshr" "bMul" "bDivu" "bRemu"
						"bAnd" "bOr" "bXor" "bShlBy" "bLshrBy" "bAshrBy" "bAshr" "bLts" "bSext" "bDivs" "bRems" "bWord" "bCode" "bLoad"))
					(list (of-b "bStore" 3 (ready 'obl_doBStore)) (of-b "bForget" 2 (ready 'obl_doBForget)))
					(map no-do '("bRead" "bWrite" "bMmap" "bFdRead" "bFdWrite" "bAsk" "bList")))))
		(theorem F obl_onDoB ((P D Q L F class) (k set)) #"sx_isBOp F -> obl_onDo P D Q L (sx_oB F) k" (named 'obl_onDoB1))

		(theorem F obl_onLet1 ((P D Q L F class) (x k set) (bound a b c d u v set)) #"sx_isOOp F -> obl_onLet P D Q L x F k"
			(by-forms 'sx_isOOpInd '(a b c d) 'obl_onLetC
				(list (list "oEmpty" (ready 'obl_letEmpty) 0 0) (list "oB" 'obl_onLetB 1 1)
					(of-b "oAddr" 1 'obl_letAddr) (of-b "oToAny" 1 (ready 'obl_letToAny)) (of-b "oCast" 2 '(Lsyl obl_letCast obl_readyCodes))
					(no-let "oKind") (of-b "oSame" 2 (ready 'obl_letSame)) (no-let "oSlots") (no-let "oOctets")
					(of-b "oGet" 2 (ready 'obl_letGet)) (no-let "oSet") (of-b "oLoad" 3 (ready 'obl_letLoad)) (no-let "oStore"))))
		(theorem F obl_onDo1 ((P D Q L F class) (k set) (bound a b c d u v set)) #"sx_isOOp F -> obl_onDo P D Q L F k"
			(by-forms 'sx_isOOpInd '(a b c d) 'obl_onDoC
				(append (list (list "oEmpty" '(La1i (obl_refusedDoAt obq_noDooEmpty)) 0 0) (list "oB" 'obl_onDoB 1 1))
					(map no-do '("oAddr" "oToAny" "oCast" "oKind" "oSame" "oSlots" "oOctets" "oGet"))
					(list (of-b "oSet" 3 (ready 'obl_doSet)) (no-do "oLoad") (of-b "oStore" 4 (ready 'obl_doStore))))))
		# every let and do is met with any text after it
		(theorem F obl_anyLet ((P D Q L F class) (x k set)) #"sx_isOOp F -> obl_ready P D Q L -> obl_lets P D Q L x F k" (named 'obl_onLet1))
		(theorem F obl_anyDo ((P D Q L F class) (k set)) #"sx_isOOp F -> obl_ready P D Q L -> obl_dos P D Q L F k" (named 'obl_onDo1))
		(define (at-lowered sims any) `(exp (Lsyl ,sims (Lmpd (Lsyl obl_readyOf anr) (Lsyl ,any anl)))))
		(theorem F obl_metLet ((X U P D Q L F class) (x k set)) #"sx_isOOp F -> obl_met X U P D Q L (sx_oLet x F k)" (at-lowered 'obl_letsSims 'obl_anyLet))
		(theorem F obl_metDo ((X U P D Q L F class) (k set)) #"sx_isOOp F -> obl_met X U P D Q L (sx_oDo F k)" (at-lowered 'obl_dosSims 'obl_anyDo))

		(theorem F obl_metAll((X U P D Q L S class) (bound a b c d e f u v set)) #"sx_isOTerm S -> obl_met X U P D Q L S"
			(by-forms 'sx_isOTermInd '(a b c d e f) 'obl_metC
				(list (list "oLet" `(Lsyl obl_metLet ,(at 3 1)) 4 3) (list "oDo" `(Lsyl obl_metDo ,(up 2)) 3 2)
					(list "oBranch" (any-of (from-layout 'obl_simBranch)) 5 3) (of-b "oJump" 2 'obl_simsJump) (of-b "oJumpInd" 2 'obl_simsJumpInd)
					(of-b "oExit" 1 (from-layout 'obl_simExit)) (of-b "oNew" 6 'obl_simsNew))))
		(theorem F pub obl_everyBody ((X U P D Q L S class)) #"sx_isOTerm S -> obl_compiled X U P D Q L -> obl_sims P D Q L S" (named 'obl_metAll))
		))
