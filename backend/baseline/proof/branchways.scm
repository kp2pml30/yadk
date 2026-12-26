# The ways of `sink-branch`, for the item at Pi with the name X: by `fetch` and a test for 0 where no comparison waits, else by `compare`, whose flags the jump takes
(define-library (backend baseline proof branchways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(prefix (only (backend baseline proof turncalls) F) backend/baseline/proof/turncalls:))
	(export F branch-plain branch-test branch-held branch-eq branch-ltu)
	(begin
		(define F (unit "backend/baseline/proof/branchways"))
		(import-unit F backend/baseline/proof/turncalls:F)
		(define str string-append)
		(define names (number-text 4096))
		(define at-b (field "work_b"))
		(define item `((load A "item" Pi) (base Qb 8) (fact (add Pi ,at-b) (at Qb 0) ,(str "cgr_sum Pi " (number-text at-b) " Qb")) (load Qb 0 X) (below X 4096)))

		(define branch-plain
			(list "blw_branchPlain" "sink-branch" `((load A "held" 0) ,@item (fact (ltu X 4096) yes ,(str "paLT X " names))) '((at A 0)) '() '(span A "head-frame" "args")
				'((load A "fetch-frame" (word "sink-branch+49"))) (ok-goal "fetch" '("A" "X" "mz"))))

		# --The test of the register R = 8 U + V: rex, 81, 7 of the group 1, and 4 octets of 0
		(define third 65536)
		(define (nest . xs) (foldr (λ (x r) (if r (str "(pAdd " x " (pMul u100 " r "))") x)) #false xs))
		(define test-sum (sum-text (+ (+ 72 33024) (* 248 third)) '(1 U) (list third 'V)))
		(define test-low (nest "(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) U)" (number-text 129) (str "(pAdd " (number-text 192) " (pAdd (pMul u8 " (number-text 7) ") V))") "mz"))
		(theorem F blw_testText ((U V class)) (str #"pNat U /\ pNat V -> " test-sum " = " test-low) (proof (by lia)))
		(define branch-test
			(list "blw_branchTest" "sink-branch+49" '((below U 2) (below V 8) (here 16)) '((at A 0) (lin 0 (8 U) (1 V))) '() '(out 16)
				`((low 0 7 ,test-low blw_testText (U V)) (load A "pos" (at O 7))) (ok-goal "first-arm" (list "A" (number-text #x84) "mz"))))

		# --The flags of a comparison: the jump over the 1st arm is taken where it doesn't hold, `jne` for `eq` and `jae` for `ltu`
		(define branch-held
			(list "blw_branchHeld" "sink-branch" '((word Hd) (load A "held" Hd) (fact (eq Hd 0) no "~ Hd = mz")) '((at A 0)) '() '(span A "head-frame" "args")
				'((load A "compare-frame" (word "sink-branch+73"))) (ok-goal "compare" '("A"))))
		(define (fused-way name held items jump)
			(list name "sink-branch+73" `(,@items (load A "held" ,held) (apart A 0 ,(offset "blc_size_arena") Qb 0 8) ,@item) '((at A 0)) '("sink-branch+70") '(span A "held" "order")
				'((load A "held" 0)) (ok-goal "first-arm" (list "A" (number-text jump) "(pAdd u1 X)"))))
		(define op-eq (offset "blc_op-eq"))
		(define branch-eq (fused-way "blw_branchEq" op-eq '() #x85))
		(define branch-ltu (fused-way "blw_branchLtu" 'Hd `((word Hd) (fact (eq Hd ,op-eq) no ,(str "~ Hd = " (number-text op-eq)))) #x83))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list branch-plain branch-test branch-held branch-eq branch-ltu)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list branch-test branch-eq branch-ltu)))
))
