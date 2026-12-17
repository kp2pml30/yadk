# Transpiled once from R3.4a/fixZ.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixZ)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a tmplGen) F) R3.4a/tmplGen:)
		(prefix (only (R3.4a tmplLib) xic-tab) tmplLib:)
		(only (R3.2.3 x xiLib) xic-c)
		(only (R3.2.3 x xsLib) xs-len xs-uses xsH))
	(export F r34f-sizepf r34f-node r34f-opNode r34f-szConst r34f-vars r34f-vars%m r34f-direct)
	(begin
		(define F (unit "R3.4a/fixZ"))
		(import-unit F R3.4a/tmplGen:F)
		# Lift the backend's set-indexed size laws to arbitrary set-valued node operands
		(define (r34f-sizepf specs mk)
			(mm1-lazy
				(let* ((n (xs-len specs)))
					(tac-bind
						(tac-bind (mm1-call mk (lambda (i) (xsH (+ n 1) (+ i 1))))
							(lambda (%v1) (tac-return (xs-uses specs %v1))))
						(lambda (%v2) (tac-return (list 'ax_mp 'tru %v2)))))))
		(define (r34f-node shape vs)
			(mm1-lazy
				(tac-bind (tac-bind (xic-c tmplLib:xic-tab shape vs) (lambda (%v6) (tac-return (list 'opsSym %v6))))
					(lambda (%v7) (tac-return (list 'mEqTrd '(La1i hn) %v7))))))
		(define (r34f-opNode h)
			(mm1-lazy
				(tac-bind
					(tac-bind (tac-bind (mm1-call h 1) (lambda (%v8) (tac-return (list 'f %v8))))
						(lambda (%v11)
							(tac-bind (tac-bind (mm1-call h 2) (lambda (%v9) (tac-return (list 'a %v9))))
								(lambda (%v12) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v10) (tac-return (list 'k %v10)))) (lambda (%v13) (tac-return (list %v11 %v12 %v13))))))))
					(lambda (%v14) (r34f-node '(ir_op (cv f) (cv a) (cv k)) %v14)))))
		(define (r34f-szConst ty tag side)
			(mm1-lazy
				(r34f-sizepf (list (list 'f (list 'ir_pairIsSet tag 'sX)) '(a ir_czIsSet) '(k sK) '(l sX))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (r34f-opNode h) (lambda (%v43) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v34) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v30) (tac-return (list 'l %v30)))) (lambda (%v31) (tac-return (list %v31)))) (lambda (%v32) (xic-c tmplLib:xic-tab (list ty '(cv l)) %v32))) (lambda (%v33) (tac-return (list 'opsSym %v33)))) (lambda (%v35) (tac-return (list 'mEqTrd %v34 %v35)))))) (lambda (%v36) (tac-return (list 'Lsyl side %v36)))) (lambda (%v38) (tac-bind (tac-bind (mm1-call h 4) (lambda (%v37) (tac-return (list 'opsSym %v37)))) (lambda (%v39) (tac-return (list 'iand %v38 %v39)))))) (lambda (%v40) (tac-return (list 'Lsyl '(!! iex l) %v40)))) (lambda (%v41) (tac-return (list 'Lsyl 'orl %v41)))) (lambda (%v42) (tac-return (list 'Lsyl 'orl %v42)))) (lambda (%v44) (tac-return (list 'sylc '(! bk_sizeImm L cz J M T X f a k) %v43 %v44))))))))))))
		(theorem F r34f_sz64
			((L J M T X K class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst64 X) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (r34f-szConst 'ir_fConst64 'ir_n1IsSet 'orr))))
		(theorem F r34f_sz1
			((L J M T X K class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst1 X) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (r34f-szConst 'ir_fConst1 'ir_czIsSet 'orl))))
		(theorem F r34f_szAd
			((L J M T V S K class) (sV #"ir_isSet V") (sS #"ir_isSet S") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fAddr V S) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(r34f-sizepf
						'((f (ir_pairIsSet ir_n8IsSet (ir_pairIsSet sV sS))) (a ir_czIsSet) (k sK) (v sV) (s sS))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (r34f-opNode h) (lambda (%v63) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v51) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v45) (tac-return (list 'v %v45)))) (lambda (%v47) (tac-bind (tac-bind (mm1-call h 5) (lambda (%v46) (tac-return (list 's %v46)))) (lambda (%v48) (tac-return (list %v47 %v48)))))) (lambda (%v49) (xic-c tmplLib:xic-tab '(ir_fAddr (cv v) (cv s)) %v49))) (lambda (%v50) (tac-return (list 'opsSym %v50)))) (lambda (%v52) (tac-return (list 'mEqTrd %v51 %v52)))))) (lambda (%v57) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v53) (tac-return (list 'v %v53)))) (lambda (%v54) (tac-return (list %v54)))) (lambda (%v55) (xic-c tmplLib:xic-tab '(bk_cv L (cv v)) %v55))) (lambda (%v56) (tac-return (list 'opsSym %v56)))) (lambda (%v58) (tac-return (list 'iand %v57 %v58)))))) (lambda (%v59) (tac-return (list 'Lsyl '(!! iex s) %v59)))) (lambda (%v60) (tac-return (list 'Lsyl '(!! iex v) %v60)))) (lambda (%v61) (tac-return (list 'Lsyl 'orr %v61)))) (lambda (%v62) (tac-return (list 'Lsyl 'orl %v62)))) (lambda (%v64) (tac-return (list 'sylc '(! bk_sizeImm L cz J M T (bk_cv L V) f a k) %v63 %v64)))))))))))))
		(theorem F r34f_szTb
			((L J M T H E K class) (sH #"ir_isSet H") (sE #"ir_isSet E") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fTable H E) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(r34f-sizepf
						'((f (ir_pairIsSet ir_n10IsSet (ir_pairIsSet sH sE))) (a ir_czIsSet) (k sK) (h sH) (e sE))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (r34f-opNode h) (lambda (%v82) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v71) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v65) (tac-return (list 'h %v65)))) (lambda (%v67) (tac-bind (tac-bind (mm1-call h 5) (lambda (%v66) (tac-return (list 'e %v66)))) (lambda (%v68) (tac-return (list %v67 %v68)))))) (lambda (%v69) (xic-c tmplLib:xic-tab '(ir_fTable (cv h) (cv e)) %v69))) (lambda (%v70) (tac-return (list 'opsSym %v70)))) (lambda (%v72) (tac-return (list 'mEqTrd %v71 %v72)))))) (lambda (%v77) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v73) (tac-return (list 'h %v73)))) (lambda (%v74) (tac-return (list %v74)))) (lambda (%v75) (xic-c tmplLib:xic-tab '(bk_ta L cz (bk_tix cz (cv h))) %v75))) (lambda (%v76) (tac-return (list 'opsSym %v76)))) (lambda (%v78) (tac-return (list 'iand %v77 %v78)))))) (lambda (%v79) (tac-return (list 'Lsyl '(!! iex e) %v79)))) (lambda (%v80) (tac-return (list 'Lsyl '(!! iex h) %v80)))) (lambda (%v81) (tac-return (list 'Lsyl 'orr %v81)))) (lambda (%v83) (tac-return (list 'sylc '(! bk_sizeImm L cz J M T (bk_ta L cz (bk_tix cz H)) f a k) %v82 %v83)))))))))))))
		(theorem F r34f_szAS
			((L J M T F A K class) (sF #"ir_isSet F") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hf #"F = ir_fAdd64 \/ F = ir_fSub64") (hn #"bk_node L J M T = ir_op F A K"))
			#"bk_size L J M T = u4"
			(mm1-proof
				(r34f-sizepf '((f sF) (a sA) (k sK))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (r34f-opNode h) (lambda (%v89) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v84) (tac-return (list 'Lsyl 'Teqeq1 %v84)))) (lambda (%v86) (tac-bind (tac-bind (mm1-call h 1) (lambda (%v85) (tac-return (list 'Lsyl 'Teqeq1 %v85)))) (lambda (%v87) (tac-return (list 'oreqd %v86 %v87)))))) (lambda (%v88) (tac-return (list 'mpbird %v88 '(La1i hf))))) (lambda (%v90) (tac-return (list 'sylc 'bk_sizeAS %v89 %v90))))))))))))
		(define (r34f-vars specs h k)
			(if (mm1-null? specs) '() (cons (list (car (car specs)) (h k)) (r34f-vars (cdr specs) h (+ k 1)))))
		(define (r34f-vars%m specs h k)
			(mm1-lazy
				(if (mm1-null? specs) (tac-return '())
					(tac-bind
						(tac-bind (mm1-call h k) (lambda (%v91) (tac-return (list (car (car specs)) %v91))))
						(lambda (%v92)
							(tac-bind (r34f-vars%m (cdr specs) h (+ k 1))
								(lambda (%v93) (tac-return (cons %v92 %v93)))))))))
		(define (r34f-direct specs shape law)
			(mm1-lazy
				(r34f-sizepf specs
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (r34f-vars%m specs h 1) (lambda (%v96) (r34f-node shape %v96))) (lambda (%v97) (tac-return (list 'Lsyl law %v97))))))))))
		(theorem F r34f_szEq
			((L J M T A K class) (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fEq64 A K"))
			#"bk_size L J M T = Tb1 (Tb1 u1)"
			(mm1-proof (r34f-direct '((a sA) (k sK)) '(ir_op (ir_fEq64) (cv a) (cv k)) 'bk_sizeEq)))
		(theorem F r34f_szLt
			((L J M T A K class) (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fLtU64 A K"))
			#"bk_size L J M T = Tb0 (Tb1 (Tb1 u1))"
			(mm1-proof (r34f-direct '((a sA) (k sK)) '(ir_op (ir_fLtU64) (cv a) (cv k)) 'bk_sizeLt)))
		(theorem F r34f_szGet
			((L J M T E A K class) (sE #"ir_isSet E") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fGet E) A K"))
			#"bk_size L J M T = Tb1 u4"
			(mm1-proof
				(r34f-direct '((e sE) (a sA) (k sK)) '(ir_op (ir_fGet (cv e)) (cv a) (cv k)) 'bk_sizeGet)))
		(theorem F r34f_szSet
			((L J M T F A K class) (sF #"ir_isSet F") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_eff F A K"))
			#"bk_size L J M T = Tb1 u4"
			(mm1-proof (r34f-direct '((f sF) (a sA) (k sK)) '(ir_eff (cv f) (cv a) (cv k)) 'bk_sizeSet)))
		(theorem F r34f_szExit ((L J M T X class) (sX #"ir_isSet X") (hn #"bk_node L J M T = ir_exit X"))
			#"bk_size L J M T = Tb1 u1"
			(mm1-proof (r34f-direct '((x sX)) '(ir_exit (cv x)) 'bk_sizeExit)))
		(theorem F r34f_szBr
			((L J M T X B C class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C"))
			#"bk_size L J M T = Tb0 (Tb1 u1)"
			(mm1-proof (r34f-direct '((x sX) (b sB) (c sC)) '(ir_br (cv x) (cv b) (cv c)) 'bk_sizeBr)))
		(theorem F r34f_szJmp
			((L J M T X A N class) (sX #"ir_isSet X") (sA #"ir_isSet A") (hl #"bk_len A = N")
				(hn #"bk_node L J M T = ir_jmp X A"))
			#"bk_size L J M T = pAdd (pMul u4 N) u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(r34f-sizepf '((x sX) (a sA))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v98) (tac-return (list 'x %v98)))) (lambda (%v100) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v99) (tac-return (list 'a %v99)))) (lambda (%v101) (tac-return (list %v100 %v101)))))) (lambda (%v102) (r34f-node '(ir_jmp (cv x) (cv a)) %v102))) (lambda (%v103) (tac-return (list 'Lsyl 'bk_sizeJmp %v103)))) (lambda (%v108) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 2) (lambda (%v104) (tac-return (list 'a %v104)))) (lambda (%v105) (tac-return (list %v105)))) (lambda (%v106) (xic-c tmplLib:xic-tab '(pAdd (pMul (u4) (bk_len (cv a))) (u2)) %v106))) (lambda (%v107) (tac-return (list 'mEqTrd %v107 '(La1i (Taddeq1 (Tmuleq2 hl))))))) (lambda (%v109) (tac-return (list 'mEqTrd %v108 %v109)))))))))))))))
