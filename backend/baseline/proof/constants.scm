# The procedure `emit-constant`: the number C to the register 8 U + V, in 5, 6 or 10 octets
(define-library (backend baseline proof constants)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) leads-goal)
		(only (backend baseline proof ways) way sum-text)
		(prefix (only (backend baseline proof spell) F) backend/baseline/proof/spell:))
	(export F const-low const-high const-long)
	(begin
		(define F (unit "backend/baseline/proof/constants"))
		(import-unit F backend/baseline/proof/spell:F)
		(define str string-append)
		(define through '("emit-constant+27" "emit-constant+7"))
		(define max32 (expt 2 32))
		(define back '(load A "emit-constant-frame" W))
		(define less (str "paLT C " (number-text max32)))
		(define low5 "(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) V) (pMul u100 C))")
		(define rex2 "(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) U) (pMul u100 (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) V) (pMul u100 mz))))")

		(theorem F blw_constText ((V C class)) (str #"pNat V /\ pNat C -> " (sum-text 184 '(1 V) '(256 C)) " = " low5) (proof (by lia)))
		(theorem F blw_highText () (str (number-text 65) " = (pAdd (Tb1 u20) (pMul u100 mz))") (proof (by lia)))
		(theorem F blw_longText ((U V class)) (str #"pNat U /\ pNat V -> " (sum-text (+ 72 (* 256 184)) '(1 U) '(256 V)) " = " rex2) (proof (by lia)))
		(define const-low
			(list "blw_const" "emit-constant" `((below V 8) (below C ,max32) (here 16) ,back (fact (ltu V 8) yes "paLT V u8") (fact (ltu C ,max32) yes ,less))
				'((at A 0) V C) through '(out 16) `((low 0 5 ,low5 blw_constText (V C)) (load A "pos" (at O 5))) (leads-goal '("A"))))
		(define const-high
			(list "blw_constHigh" "emit-constant"
				`((below V 8) (below C ,max32) (here 16) ,back (fact (ltu (lin 8 (1 V)) 8) no ,(str "~ paLT " (sum-text 8 '(1 V)) " u8")) (fact (ltu C ,max32) yes ,less))
				'((at A 0) (lin 8 (1 V)) C) through '(out 16)
				`((low 0 1 "(pAdd (Tb1 u20) (pMul u100 mz))" blw_highText ()) (low 1 5 ,low5 blw_constText (V C)) (load A "pos" (at O 6))) (leads-goal '("A"))))
		(define const-long
			(list "blw_constLong" "emit-constant" `((below U 2) (below V 8) (word C) (here 16) ,back (fact (ltu C ,max32) no ,(str "~ " less)))
				'((at A 0) (lin 0 (8 U) (1 V)) C) through '(out 16)
				`((low 0 2 ,rex2 blw_longText (U V)) (low 2 8 "C" #false ()) (load A "pos" (at O 10))) (leads-goal '("A"))))
		(define F (apply way (cons F const-low)))
		(define F (apply way (cons F const-high)))
		(define F (apply way (cons F const-long)))
))
