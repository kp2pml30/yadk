# The ways of the rows `less`, `sext` and `ashr`, as those of aluwalks.scm, but the operands come by `signed`
#
# Kv is the number of `ashr`; the register is 8 U + V in the ways with an instruction of the row's own
(define-library (backend baseline proof signedwalks)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) saved ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(only (backend baseline proof rowchains) item-items)
		(only (backend baseline proof spell) nest)
		(only (backend baseline proof itemfree) behind-text)
		(only (backend baseline proof aluwalks) item names three given-way way-name at-block frame start-way behind-way next-way width-items wide-items add-ways)
		(prefix (only (backend baseline proof itemfree) F) backend/baseline/proof/itemfree:)
		(prefix (only (backend baseline proof aluwalks) F) backend/baseline/proof/aluwalks:))
	(export F sext-ways less-ways ashr-ways signed-way text-way count-items register same-width last-reg)
	(begin
		(define F (unit "backend/baseline/proof/signedwalks"))
		(import-unit F backend/baseline/proof/itemfree:F)
		(import-unit F backend/baseline/proof/aluwalks:F)
		(define str string-append)
		(define third 65536)
		(define fourth (expt 2 24))
		(define last-reg "(pAdd (pMul u8 U) V)")
		(define same-width '((fact (eq Nw Nw) yes)))
		(define (signed-way row k params caller kept q field v reg width to saves)
			(behind-way row k params caller kept (cons '(below Rv 16) (append (item-items q field v) (if (equal? width "Nw") (item-items 'Qn "n" 'Nw) '()))) "signed" (list reg (symbol->string v) width) to saves))
		# from the block of ROW at K, behind the call of CALLER whose frame has the words KEPT, the last one the register: COUNT octets as LOWS say, and then with FIELD of
		# the item, V at Q, the call of CALLEE with ARGS, which goes back to TO
		(define register '(lin 0 (8 U) (1 V)))
		(define (text-way name row k caller kept items q field v through count lows callee args to)
			(list name (at-block row k)
				(append '((below U 2) (below V 8)) (append item (append (zip (λ (v i) (list 'load 'A (saved caller i) v)) kept (iota 1 1 (+ 1 (length kept))))
					(cons '(here 16) (append items (append (item-items q field v) (behind-text q)))))))
				'((at A 0)) through '(out 16 (A "head-frame" "args"))
				(append lows (append (frame callee row to '()) (list (list 'load 'A "pos" (list 'at 'O count))))) (ok-goal callee (cons "A" args))))

		# --sext
		(define sext-ways
			(let ((row "sink-sext"))
				(list (start-way row (append names width-items) '() 53 '()) (signed-way row 53 '(Rv) "take" '() 'Qb "b" 'Y "Rv" (number-text 32) 48 '()) (given-way row 48 43) (next-way row 43))))

		# --less: CMP of the registers 0 and 1, and SETL and MOVZX
		(define less-text (str "(blo_rr " (number-text #x3B) " mz mz mz u1)"))
		(theorem F blw_lessText () (str (number-text (+ 72 (+ (* 256 #x3B) (* 193 third)))) " = " less-text) (proof (by lia)))
		(define bit-text
			(nest (number-text 15) (number-text #x9C) (number-text 192) "(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) (pMul u4 U))" (number-text 15) (number-text 182) (str "(pAdd " (number-text 192) " (pAdd (pMul u8 V) mz))") "mz"))
		(theorem F blw_lessBitText ((U V class))
			(str #"pNat U /\ pNat V -> "
				(str (sum-text (fold + 0 (zip (λ (octet i) (* octet (expt 256 i))) (list 15 #x9C 192 72 15 182 192) (iota 0 1 7))) (list (* 4 fourth) 'U) (list (* 8 (expt 2 48)) 'V)) (str " = " bit-text))) (proof (by lia)))
		(define less-ways
			(let ((row "sink-less"))
				(list
					(start-way row (append three (append width-items (append wide-items same-width))) '(159) 153 '())
					(signed-way row 153 '(Rv) "take" '() 'Qb "b" 'Y (number-text 0) "Nw" 144 '(Rv))
					(signed-way row 144 '() "signed" '(Rv) 'Qc "c" 'Z (number-text 1) "Nw" 135 '(Rv))
					(text-way (way-name row 135) row 135 "signed" (list register) '() 'Qa "a" 'X '() 10 `((low 0 3 ,less-text blw_lessText ()) (low 3 7 ,bit-text blw_lessBitText (U V))) "given" (list "X" (number-text 1)) 130)
					(next-way row 130))))

		# --ashr: SAR by Kv if SMALL, that is below 64, or by 63
		(define (shift-text small) (str "(blo_shift " (str (number-text 7) (str " U V " (str (if small "Kv" (number-text 63)) ")")))))
		(define (shift-lemma small) (if small 'blw_ashrText 'blw_ashrText63))
		(define shift-sum (+ (+ 72 (* 256 #xC1)) (* (+ 192 56) third)))
		(theorem F blw_ashrText ((U V Kv class)) (str #"pNat U /\ (pNat V /\ pNat Kv) -> " (str (sum-text shift-sum '(1 U) (list third 'V) (list fourth 'Kv)) (str " = " (shift-text #true)))) (proof (by lia)))
		(theorem F blw_ashrText63 ((U V class)) (str #"pNat U /\ pNat V -> " (str (sum-text (+ shift-sum (* 63 fourth)) '(1 U) (list third 'V)) (str " = " (shift-text #false)))) (proof (by lia)))
		(define (count-items small) (append (item-items 'Qv "v" 'Kv) (if small '((below Kv 64) (fact (ltu Kv 64) yes "paLT Kv u40")) '((fact (ltu Kv 64) no "~ paLT Kv u40")))))
		(define (shift-way small)
			(text-way (if small "blw_sinkashr_122" "blw_sinkashr_122large") "sink-ashr" 122 "signed" (list register) (count-items small) 'Qn "n" 'Nw '("sink-ashr+116") 4 `((low 0 4 ,(shift-text small) ,(shift-lemma small) ,(if small '(U V Kv) '(U V)))) "narrow" (list last-reg "Nw") 111))
		(define (ashr-ways small)
			(let ((row "sink-ashr"))
				(list
					(start-way row (append names (append width-items (append wide-items same-width))) '(137) 131 '())
					(signed-way row 131 '(Rv) "take" '() 'Qb "b" 'Y "Rv" "Nw" 122 '(Rv))
					(shift-way small) (given-way row 111 106) (next-way row 106))))
		(define F (fold add-ways F (list sext-ways less-ways (ashr-ways #true))))
		(define F (apply way-go (cons (apply way (cons F (shift-way #false))) (shift-way #false))))
))
