# The ways of `alu`, with the operation Gv, whose opcode is 3 + 8 Gv, and of `narrow`
(define-library (backend baseline proof aluways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) cells saved leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(only (backend baseline proof operandways) place-items other-items)
		(prefix (only (backend baseline proof spell) F) backend/baseline/proof/spell:))
	(export F alu-reg alu-cell alu-other alu-small alu-label alu-label-back alu-large alu-last narrow-less narrow-all)
	(begin
		(define F (unit "backend/baseline/proof/aluways"))
		(import-unit F backend/baseline/proof/spell:F)
		(define str string-append)
		(define register '((below U 2) (below V 8)))
		(define reg-value '(lin 0 (8 U) (1 V)))
		(define op-items '((below Gv 8)))
		(define op-value '(lin 3 (8 Gv)))
		(define op-text "(pAdd (Tb1 u1) (pMul u8 Gv))")
		(define rex-text "(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) ")
		(define (frame name) (list 'load 'A (str name "-frame") 'W))
		(define (nest . xs) (foldr (λ (x r) (if r (str "(pAdd " x " (pMul u100 " r "))") x)) #false xs))
		(define third 65536)
		(define fourth (expt 2 24))

		# --The words
		(define op-term (list 2048 'Gv))
		(define rr-sum (sum-text (+ (+ 72 768) (* 192 third)) '(4 U) (list (* 8 third) 'V) '(1 S) (list third 'T) op-term))
		(define rr-low (str "(blo_rr " op-text " U V S T)"))
		(theorem F blw_opText ((U V S T Gv class)) (str #"pNat U /\ (pNat V /\ (pNat S /\ (pNat T /\ pNat Gv))) -> " rr-sum " = " rr-low) (proof (by lia)))
		(define last-sum (sum-text (+ (+ 72 768) (* 193 third)) '(4 U) (list (* 8 third) 'V) op-term))
		(define last-low (str "(blo_rr " op-text " U V mz u1)"))
		(theorem F blw_lastText ((U V Gv class)) (str #"pNat U /\ (pNat V /\ pNat Gv) -> " last-sum " = " last-low) (proof (by lia)))
		(define cell-sum (sum-text (+ (+ (* cells (expt 2 32)) (* 37 fourth)) (+ (+ 72 768) (* 4 third))) '(4 U) (list (* 8 third) 'V) op-term (list (expt 2 35) 'Y)))
		(define cell-low (nest (str rex-text "(pMul u4 U))") op-text "(pAdd u4 (pMul u8 V))" (number-text 37) (str "(pAdd " (number-text cells) " (pMul u8 Y))")))
		(theorem F blw_opCellText ((U V Gv Y class)) (str #"pNat U /\ (pNat V /\ (pNat Gv /\ pNat Y)) -> " cell-sum " = " cell-low) (proof (by lia)))
		(define small-sum (sum-text (+ (+ 72 33024) (* 192 third)) '(1 U) (list third 'V) (list (* 8 third) 'Gv) (list fourth 'C)))
		(define small-low (nest (str rex-text "U)") (number-text 129) (str "(pAdd " (number-text 192) " (pAdd (pMul u8 Gv) V))") "C"))
		(theorem F blw_opSmallText ((U V Gv C class)) (str #"pNat U /\ (pNat V /\ (pNat Gv /\ pNat C)) -> " small-sum " = " small-low) (proof (by lia)))

		# --alu
		(define through '("alu+190" "alu+26"))
		(define max31 (expt 2 31))
		(define less31 (str "paLT C " (number-text max31)))
		(define (alu-way name items low)
			(list name "alu" (append register (append items (list '(here 16) (frame "alu")))) `((at A 0) ,reg-value Y Gv) through '(out 16)
				(list low (list 'load 'A "pos" (list 'at 'O (caddr low)))) (leads-goal '("A"))))
		(define alu-reg (alu-way "blw_aluReg" (append '((below S 2) (below T 8)) (append op-items (place-items 1 '(lin 0 (8 S) (1 T))))) `(low 0 3 ,rr-low blw_opText (U V S T Gv))))
		(define (from-cell name items) (alu-way name (append op-items items) `(low 0 8 ,cell-low blw_opCellText (U V Gv Y))))
		(define alu-cell (from-cell "blw_aluCell" (map (λ (i) (if (equal? i '(load Q 8 V)) '(load Q 8 X) i)) (place-items 0 'V))))
		(define alu-other (from-cell "blw_aluOther" (map (λ (i) (if (equal? i '(load Q 8 V)) '(load Q 8 X) i)) other-items)))
		(define alu-small
			(alu-way "blw_aluSmall" (append op-items (cons `(below C ,max31) (append (place-items 2 'C) `((fact (ltu C ,max31) yes ,less31))))) `(low 0 7 ,small-low blw_opSmallText (U V Gv C))))
		# up to the number, and then `emit-label` writes the address of the block Bl
		(define label-low (nest (str rex-text "U)") (number-text 129) (str "(pAdd " (number-text 192) " (pAdd (pMul u8 Gv) V))") "mz"))
		(theorem F blw_opLabelText ((U V Gv class)) (str #"pNat U /\ (pNat V /\ pNat Gv) -> " (sum-text (+ (+ 72 33024) (* 192 third)) '(1 U) (list third 'V) (list (* 8 third) 'Gv)) " = " label-low) (proof (by lia)))
		(define alu-label
			(list "blw_aluLabel" "alu" (append register (append op-items (append (place-items 3 'Bl) (list '(here 16) (frame "alu"))))) `((at A 0) ,reg-value Y Gv) '("alu+190") '(out 16 (A "head-frame" "alu-frame"))
				`((low 0 3 ,label-low blw_opLabelText (U V Gv)) (load A "emit-label-frame" (word "alu+114")) (load A "pos" (at O 3))) (ok-goal "emit-label" '("A" "Bl" "mz"))))
		(define alu-label-back (list "blw_aluLabelBack" "alu+114" (list (frame "alu")) '((at A 0)) '("alu+26") '(span A "head-frame" "alu-frame") '() (leads-goal '("A"))))
		(define alu-large
			(list "blw_aluLarge" "alu" (cons '(below Rv 16) (append op-items (append (place-items 2 'C) `((fact (ltu C ,max31) no ,(str "~ " less31)) ,(frame "alu"))))) '((at A 0) Rv Y Gv)
				'("alu+190") '(span A "head-frame" "alu-frame")
				`((load A "emit-constant-frame" (word "alu+177")) (load A ,(saved "emit-constant" 1) Rv) (load A ,(saved "emit-constant" 2) ,op-value)) (ok-goal "emit-constant" '("A" "u1" "C"))))
		(define alu-last
			(list "blw_aluLast" "alu+177" (append register (append op-items `((load A ,(saved "emit-constant" 1) ,reg-value) (load A ,(saved "emit-constant" 2) ,op-value) (here 16) ,(frame "alu")))) '((at A 0)) '("alu+26") '(out 16)
				`((low 0 3 ,last-low blw_lastText (U V Gv)) (load A "pos" (at O 3))) (leads-goal '("A"))))

		# --narrow
		(define narrow-less
			(list "blw_narrow" "narrow"
				(append register `((below K 64) (below Tn 64) (fact (ltu Tn 64) yes "paLT Tn u40") (fact (sub 64 Tn) K #"(pAdd K Tn = u40 /\ (yb_bits u40 u40 /\ yb_bits u40 K))") (here 16) ,(frame "narrow")))
				`((at A 0) ,reg-value Tn) '("narrow+7") '(out 16)
				'((low 0 4 "(blo_shift u4 U V K)" blo_shift4 (U V K)) (low 4 4 "(blo_shift (Tb1 u2) U V K)" blo_shift5 (U V K)) (load A "pos" (at O 8))) (leads-goal '("A"))))
		(define narrow-all
			(list "blw_narrowAll" "narrow" (list '(below Rv 16) (frame "narrow")) '((at A 0) Rv 64) '("narrow+7") '(span A "head-frame" "narrow-frame") '() (leads-goal '("A"))))

		(define F (fold (λ (F w) (apply way (cons F w))) F (list alu-reg alu-cell alu-other alu-small alu-label alu-label-back alu-large alu-last narrow-less narrow-all)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list alu-label-back alu-last)))
))
