# What `next-record` wants of the record that it reads, and what it asks of the sets of a higher rank
(define-library (backend baseline proof recordshapes)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(prefix (only (backend baseline proof shapes) F) backend/baseline/proof/shapes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/recordshapes"))
		(import-unit F backend/baseline/proof/shapes:F)
		(define str string-append)
		(define (word m f x) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " x))

		# --1 record
		(def F blr_half ((U T X class) (dummy p set)) wff #"E. p (((pNat p /\ paLT p u2) /\ (pNat T /\ U = pAdd p (pMul u2 T))) /\ (p = mz -> X = mz))")
		(def F blr_fieldsFit ((D T N E Ax Bx Cx Dx V class) (dummy o p q r s t set)) wff
			(flat #"E. o E. p E. q E. r E. s E. t ((blr_half D o N /\ (blr_half o p E /\ blr_half p q Ax)) /\
			((blr_half q r Bx /\ blr_half r s Cx) /\ (blr_half s t Dx /\ blr_half t T V)))"))
		(def F blr_bodyOp ((I class)) wff #"~ paLT I blc_op_program /\ ~ paLT blc_op_rest I")
		(def F blr_opsSet ((M A I L K class) (dummy r set)) wff
			(str "E. r (" (word "M" "rank" "r") #" /\ (((r = u2 /\ I = blc_any_block) /\ (L = blc_up /\ K = Tb1 (Tb1 (Tb0 (Tb1 u2))))) \/ (((r = u2 /\ blr_bodyOp I) /\ (L = blc_op_program /\ K = Tb0 (Tb1 u4))) \/ "
				#"(~ (r = u2 /\ (I = blc_any_block \/ blr_bodyOp I)) /\ (" (word "M" "lowest" "L") #" /\ " (word "M" "ops" "K") ")))))"))
		(def F blr_inOps ((M A I class) (dummy l k set)) wff #"E. l E. k (blr_opsSet M A I l k /\ (((pNat l /\ pNat k) /\ (pNat I /\ paLT I blc_op_fill)) /\ (~ paLT I l /\ paLT I (pAdd l k))))")
		(def F blr_givenOnes ((M A T Bx Cx Dx class) (dummy g set)) wff
			(str "E. g (" (word "M" "given" "g") #" /\ (T = mz \/ ((T = u1 /\ paLT Bx g) \/ (T = u2 /\ (paLT Cx g /\ paLT Dx g)))))"))
		(def F blr_stageOf ((I S class)) wff
			#"(I = blc_op_program /\ S = mz) \/ (((~ paLT I blc_op_word /\ ~ paLT blc_op_enter I) /\ S = u1) \/ ((~ I = blc_op_program /\ (blr_bodyOp I \/ ~ paLT I blc_op_constant)) /\ S = u2))")
		(def F blr_staged ((M A I Bx class) (dummy s i j set)) wff
			(str "E. s (" (word "M" "stage" "s") #" /\ blr_stageOf I s) /\ (E. i E. j ((" (word "M" "lambda" "i") #" /\ " (word "M" "lambda_end" "j") #") /\ (I = blc_op_lambda <-> ~ i = j)) /\ (~ paLT blc_op_rest I -> paLT blc_run_return Bx))"))
		(def F blr_readable ((M A F E X class) (dummy i n a b c d v m t j x set)) wff
			(str "E. i E. n E. a E. b E. c E. d E. v (F = blt_put i n a b c d v /\\ (((blr_inOps M A i /\\ E. m E. t ((blb_used i m /\\ blr_fieldsFit m t n E a b c d v) /\\ blr_givenOnes M A t b c d)) /\\ "
				"((" (word "M" "rank" "u2") #" /\ ~ paLT i blc_op_program) -> blr_staged M A i b)) /\ (i = mz -> A. j A. x (pr j x e. X -> ~ x = blc_any_type))))"))

		# --From 1 record to the next
		(def F blr_drawing ((A class)) class "blm_and (blm_span (pAdd A blf_next) (pAdd A blf_rank)) (blm_span (pAdd A blf_lowest) (pAdd A blf_final))")
		(def F blr_drawn ((M N A Q F E class) (dummy i r l k set)) wff
			(str #"blm_same (blr_drawing A) M N /\ (" (word "N" "next" "(pAdd (pAdd Q blc_size_record) (pMul u8 E))") #" /\ E. i E. r E. l E. k (F = pr i r /\ (blr_opsSet M A i l k /\ (" (word "N" "lowest" "l") #" /\ " (word "N" "ops" "k") "))))"))
		(def F blr_recordsGo ((A S Dp Lo class) (dummy m n u f e x r q set)) wff
			(str #"A. m A. u A. f A. e A. x A. r A. q (((pr m (pr u (pr (blt_with f e x) r)) e. Lo /\ pr mz f e. Dp) /\ ((" (word "m" "top" "(pAdd A blf_stack)") #" /\ " (word "m" "next" "q")
				#") /\ blt_record m (blr_outside A S) q f e x)) -> blr_readable m A f e x /\ A. n (blr_drawn m n A q f e -> pr n (pr u (pr (blt_with f e x) r)) e. Lo))"))
		(def F blr_drawsQuiet ((A Ev Eh class) (dummy m n y set)) wff #"A. m A. n A. y ((blm_same (blr_drawing A) m n /\ pr m y e. Ev) -> pr n y e. Ev /\ pr y (pr m n) e. Eh)")
))
