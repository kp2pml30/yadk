# Transpiled once from R3.2.1/stage/R2.1.1/cpu/host.mm1 at 970aedb02225; this is the source
(define-library (example hello amd64 cpu host)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello amd64 cpu decode) F) example/hello/amd64/cpu/decode:)
		(prefix (only (model linux host host) F) model/linux/host/host:))
	(export F)
	(begin
		(define F (unit "example/hello/amd64/cpu/host"))
		(import-unit F example/hello/amd64/cpu/decode:F)
		(import-unit F model/linux/host/host:F)
		# A live configuration is (immutable mapped image M, instruction pointer P, register bank R).
		# Register keys 0..15 are the architectural GPR numbers; key 16 is user RFLAGS.
		(def F x_reg ((R J class)) class #"x_at R J")
		(def F x_word ((V class)) wff #"pNat V /\ paLT V word_mod64")
		(def F x_state ((M P R class) (dummy j set)) wff
			#"(x_seq M /\ x_word P) /\ A. j (word_below (ms u10) j -> x_word (x_reg R j))")
		(def F x_rax () class #"mz")
		(def F x_rcx () class #"u1")
		(def F x_rdx () class #"u2")
		(def F x_rsi () class #"Tb0 (Tb1 u1)")
		(def F x_rdi () class #"Tb1 (Tb1 u1)")
		(def F x_r11 () class #"Tb1 (Tb1 u2)")
		(def F x_flags () class #"u10")
		(def F x_moveDest ((I J class)) wff
			#"((I = x_movRax /\ J = x_rax) \/ (I = x_movRdi /\ J = x_rdi)) \/ ((I = x_movRsi /\ J = x_rsi) \/ (I = x_movRdx /\ J = x_rdx))")
		(def F x_movEffect ((R S J V class) (dummy j set)) wff
			#"x_reg S J = V /\ A. j (~ j = J -> x_reg S j = x_reg R j)")
		(def F x_movStep ((M P R I J V L N S class)) wff
			#"(x_decode M P I V L N /\ x_moveDest I J) /\ x_movEffect R S J V")
		(theorem F pub x_movValue ((M P R I J V L N S class)) #"x_movStep M P R I J V L N S -> x_reg S J = V"
			(with-dummies (aux1) 'anrl))
		(theorem F pub x_movFrame ((M P R I J V L N S class) (bound j set))
			#"x_movStep M P R I J V L N S -> A. j (~ j = J -> x_reg S j = x_reg R j)"
			'anrr)
		# The mapped span is indexed by naturals: an empty span reads no bytes.
		(def F x_span ((M A C B class) (dummy i set)) wff
			#"(x_seq B /\ x_len B = C) /\ A. i (word_below C i -> (paLT (pAdd A i) word_mod64 /\ x_rx M (pAdd A i)) /\ x_at B i = x_byte M (pAdd A i))")
		(def F x_request ((M R B class)) wff
			#"(x_reg R x_rax = u1 /\ x_reg R x_rdi = u1) /\ x_span M (x_reg R x_rsi) (x_reg R x_rdx) B")
		(def F x_trap ((M P N class)) wff #"x_decode M P x_syscall mz u2 N")
		(def F x_keep ((J class)) wff #"(~ J = x_rax /\ ~ J = x_rcx) /\ (~ J = x_r11 /\ ~ J = x_flags)")
		# ABI overapproximation, not a promise that SYSRET was used or arithmetic flags survive.
		(def F x_callEffect ((R S Z class) (dummy j set)) wff
			#"((x_reg S x_rax = Z /\ x_word (x_reg S x_rcx)) /\ (x_word (x_reg S x_r11) /\ x_word (x_reg S x_flags))) /\ A. j (x_keep j -> x_reg S j = x_reg R j)")
		# One labelled transition: requested B on fd 1, raw return Z, delivered D; M is unchanged.
		(def F x_writeStep ((M P R N S B Z D class)) wff
			#"((x_trap M P N /\ x_request M R B) /\ sys_response B (x_reg R x_rdx) Z D) /\ x_callEffect R S Z")
		(theorem F pub x_writeArgs ((M P R N S B Z D class))
			#"x_writeStep M P R N S B Z D -> (x_reg R x_rax = u1 /\ x_reg R x_rdi = u1) /\ x_len B = x_reg R x_rdx"
			(with-dummies (aux1) '(iand (Lsyl anl anllr) (Lsyl (anwr anlr) anllr))))
		(theorem F pub x_writeBytes ((M P R N S B Z D class) (bound i set))
			#"x_writeStep M P R N S B Z D -> A. i (word_below (x_reg R x_rdx) i -> (paLT (pAdd (x_reg R x_rsi) i) word_mod64 /\ x_rx M (pAdd (x_reg R x_rsi) i)) /\ x_at B i = x_byte M (pAdd (x_reg R x_rsi) i))"
			'(Lsyl anrr anllr))
		(theorem F pub x_writeRegs ((M P R N S B Z D class))
			#"x_writeStep M P R N S B Z D -> (x_reg S x_rax = Z /\ x_word (x_reg S x_rcx)) /\ (x_word (x_reg S x_r11) /\ x_word (x_reg S x_flags))"
			(with-dummies (aux1) 'anrl))
		(theorem F pub x_writeFrame ((M P R N S B Z D class) (bound j set))
			#"x_writeStep M P R N S B Z D -> A. j (x_keep j -> x_reg S j = x_reg R j)"
			'anrr)
		(theorem F pub x_writeProjection ((M P R N S B Z D class))
			#"x_writeStep M P R N S B Z D -> sys_response B (x_reg R x_rdx) Z D"
			'anlr)
		(theorem F pub x_writeFull
			((M P R N S B class) (h1 #"x_trap M P N /\ x_request M R B")
				(h2 #"x_callEffect R S (x_reg R x_rdx)")
				(h3 #"bytes_seq B (x_reg R x_rdx) /\ sys_fits (x_reg R x_rdx)") (h4 #"x_word (x_reg R x_rdx)"))
			#"x_writeStep M P R N S B (x_reg R x_rdx) (bytes_slice B mz (x_reg R x_rdx))"
			'(iani (iani h1 (iani h3 (orl (iani (iani h4 (orl mEqId)) mEqId)))) h2))
		(theorem F pub x_writeShort
			((M P R N S B Z class) (h1 #"x_trap M P N /\ x_request M R B") (h2 #"x_callEffect R S Z")
				(h3 #"bytes_seq B (x_reg R x_rdx) /\ sys_fits (x_reg R x_rdx)")
				(h4 #"x_word Z /\ paLT Z (x_reg R x_rdx)"))
			#"x_writeStep M P R N S B Z (bytes_slice B mz Z)"
			'(iani (iani h1 (iani h3 (orl (iani (iani (anli h4) (orr (anri h4))) mEqId)))) h2))
		(theorem F pub x_writeError
			((M P R N S B Z class) (h1 #"x_trap M P N /\ x_request M R B") (h2 #"x_callEffect R S Z")
				(h3 #"bytes_seq B (x_reg R x_rdx) /\ sys_fits (x_reg R x_rdx)") (h4 #"sys_errno Z"))
			#"x_writeStep M P R N S B Z bytes_empty"
			'(iani (iani h1 (iani h3 (orr (iani h4 mEqId)))) h2))
		(def F x_sysFetched ((M P class)) wff #"x_sysPrefix M P")
		(def F x_exitNr () class #"Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))")
		(def F x_exitStep ((M P R B class)) wff
			#"(x_sysFetched M P /\ x_reg R x_rax = x_exitNr) /\ (x_reg R x_rdi = B /\ (B = mz \/ B = u1))")
		(theorem F pub x_exitBit ((M P R B class))
			#"x_exitStep M P R B -> x_reg R x_rdi = B /\ (B = mz \/ B = u1)"
			'anr)
		# A slice fetch/decode failure has no successor, return value, event, or exit status.
		(def F x_faultStep ((M P class) (dummy i set)) wff #"~ (x_sysPrefix M P \/ E. i x_movPrefix M P i)")
		(theorem F pub x_faultNotExit ((M P R B class)) #"x_faultStep M P -> ~ x_exitStep M P R B"
			(with-dummies (aux1) '(con3 (Lsyl orl anll))))
		(theorem F hWordCong ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F hWordAt ((S K class) (j set) (h #"x_word (x_reg S K)")) #"~ x_word (x_reg S j) -> ~ j = K"
			'(con3 (mpi h (Lsyl (Lsyl Lbi2 hWordCong) x_atCong))))
		(theorem F hPoint
			((R S class) (j set) (P F wff) (h #"~ x_word (x_reg S j) -> F") (f #"F -> x_reg S j = x_reg R j")
				(v #"P -> x_word (x_reg R j)"))
			#"P -> x_word (x_reg S j)"
			'(ax_3 (Lsyl (con3 v) (Lmpd Lid (Lsyl (Lsyl con3 (Lsyl Lbi2 hWordCong)) (Lsyl f h))))))
		(theorem F hResult ((M P R N S B Z D class)) #"x_writeStep M P R N S B Z D -> x_word Z"
			'(Lsyl (eori anll anll) (Lsyl anr x_writeProjection)))
		(theorem F pub x_movPreserves
			((M P R I J V L N S class) (h1 #"x_state M P R") (h2 #"x_word N") (h3 #"x_word V")
				(h4 #"x_movStep M P R I J V L N S"))
			#"x_state M N S"
			(with-dummies (aux1 aux2)
				'(iani (iani (anll h1) h2)
					(ax_gen
						(hPoint (hWordAt (bi2i (hWordCong (x_movValue h4)) h3)) (eal (x_movFrame h4))
							(eal (anri h1)))))))
		(theorem F pub x_writePreserves
			((M P R N S B Z D class) (h1 #"x_state M P R") (h2 #"x_word N")
				(h3 #"x_writeStep M P R N S B Z D"))
			#"x_state M N S"
			(with-dummies (aux1 aux2)
				'(iani (iani (anll h1) h2)
					(ax_gen
						(hPoint
							(iand
								(iand (hWordAt (bi2i (hWordCong (anll (x_writeRegs h3))) (hResult h3))) (hWordAt (anlr (x_writeRegs h3))))
								(iand (hWordAt (anrl (x_writeRegs h3))) (hWordAt (anrr (x_writeRegs h3)))))
							(eal (x_writeFrame h3)) (eal (anri h1)))))))))
