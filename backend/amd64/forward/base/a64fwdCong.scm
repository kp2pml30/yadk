# Copied from R3.4a/a64fwdCong.scm; this is the source
(define-library (backend amd64 forward base a64fwdCong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward base a64fwdISA) F) backend/amd64/forward/base/a64fwdISA:)
		(prefix (only (backend amd64 block main) F) backend/amd64/block/main:)
		(prefix (only (backend amd64 block xsLib) xic-tab) xsLib:)
		(only (backend amd64 block xiLib) xic-cong xic-lemma))
	(export F xic-tab)
	(begin
		(define F (unit "backend/amd64/forward/base/a64fwdCong"))
		# xsLib's table, the last in the import closure (bk/main's)
		(define xic-tab xsLib:xic-tab)
		(import-unit F backend/amd64/forward/base/a64fwdISA:F)
		(import-unit F backend/amd64/block/main:F)
		(theorem F a64f_wrLast ((M A X W Z class)) #"W = Z -> (a64_wr M A X W <-> a64_wr M A X Z)"
			'(aneqd (aneqd (aneqd bkR_seq (Lsyl Teqeq1 bkR_len)) (bkM_rdD Lid sem_ceqidd sem_ceqidd)) @
				!! aleqd aux1 @ imeq2d @ imeq2d @ Lsyl Teqeq1 bkR_atCongM))
		(theorem F a64f_effS ((R S T J V class)) #"S = T -> (x_movEffect R S J V <-> x_movEffect R T J V)"
			'(bkM_effD sem_ceqidd Lid sem_ceqidd sem_ceqidd))
		(theorem F a64f_arS ((R S T J V class)) #"S = T -> (a64_arith R S J V <-> a64_arith R T J V)"
			'(bkM_arithD sem_ceqidd Lid sem_ceqidd sem_ceqidd))
		(define xic-tab (xic-lemma xic-tab 'x_movEffect mm1-undef 'a64f_effS 'a64f_effJ 'a64f_effV))
		(define xic-tab (xic-lemma xic-tab 'a64_arith mm1-undef 'a64f_arS mm1-undef mm1-undef))
		(define xic-tab (xic-lemma xic-tab 'a64_wr mm1-undef mm1-undef 'a64f_wrV 'a64f_wrLast))
		(define xic-tab (xic-lemma xic-tab 'x_reg 'bkR_atCongM 'x_atCong))
		(theorem F a64f_insN ((M P R S W Xc Yc class))
			#"Xc = Yc -> (a64_ins M P R Xc S W <-> a64_ins M P R Yc S W)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23)
					(xic-cong xic-tab 'a64_ins 3))))
		(theorem F a64f_insS ((M P R N W Xc Yc class))
			#"Xc = Yc -> (a64_ins M P R N Xc W <-> a64_ins M P R N Yc W)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25)
					(xic-cong xic-tab 'a64_ins 4))))
		(theorem F a64f_insW ((M P R N S Xc Yc class))
			#"Xc = Yc -> (a64_ins M P R N S Xc <-> a64_ins M P R N S Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'a64_ins 5))))
		(theorem F a64f_slotM ((M M2 P E class)) #"M = M2 -> (bk_slot M P E <-> bk_slot M2 P E)"
			'(!! aleqd aux1 @ imeq2d @ aneqd (bkM_fetchD Lid sem_ceqidd) (Lsyl Teqeq1 (bkM_byteD Lid sem_ceqidd))))))
