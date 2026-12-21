# Transpiled once from R3.1.3/backend/frame.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout frame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout wr8) F) backend/amd64/layout/wr8:)
		(prefix (only (backend amd64 forward base a64fwdWrite) F) backend/amd64/forward/base/a64fwdWrite:)
		(only (model amd64 mem sem) bkM-lt))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/frame"))
		(import-unit F backend/amd64/layout/wr8:F)
		(import-unit F backend/amd64/forward/base/a64fwdWrite:F)
		# File offset of the first packed heap byte, after all slots, frame/scratch and table cells
		(def F p4_codeEnd ((L class)) class #"pAdd (pAdd x_elf78 x_lenMov) (pMul bk_ten (bk_total L))")
		(def F p4_heapOff ((L D class)) class #"pAdd (p4_codeEnd L) (pMul u8 (bk_ncells D))")
		(def F p4_put8 ((M Q V class)) class #"seq_write M Q (bytes_one V) u1")
		(theorem F p4_codeN ((L class)) #"pNat (p4_codeEnd L)"
			'(pAddNat (pAddNat x_elf78Nat bkL_tenNat) (pMulNat bkL_tenNat bkL_totalNat)))
		(theorem F p4_cellsN ((D class)) #"pNat (bk_ncells D)"
			(with-dummies (aux1 aux2 aux3) '(pAddNat tu40 (pMulNat bkL_lenNat pTheNat))))
		(theorem F p4_heapN ((L D class)) #"pNat (p4_heapOff L D)"
			'(pAddNat p4_codeN (pMulNat tu8 p4_cellsN)))
		(theorem F pub p4_heapBase ((L D class)) #"bk_ca L (bk_ncells D) = x_addr (p4_heapOff L D)"
			(let*
				((base '(mEqTrd (La1i bkI_base) (Daddass (La1i tu400000) (La1i x_elf78Nat) (La1i bkL_tenNat)))))
				(let*
					((addr
							`(mEqTrd (Lsyl Taddeq1 ,base)
								(Daddass (La1i tu400000) (La1i (pAddNat x_elf78Nat bkL_tenNat)) (La1i (pMulNat bkL_tenNat bkL_totalNat))))))
					`(ax_mp tru
						(mEqTrd (Lsyl Taddeq1 ,addr)
							(Daddass (La1i tu400000) (La1i p4_codeN) (La1i (pMulNat tu8 p4_cellsN))))))))
		(theorem F pub p4_store8
			((M N Q V T class) (s #"bytes_seq M N") (v #"pNat V /\ paLT V word_mod8") (q #"pNat Q")
				(t #"pNat T") (e #"pAdd (pAdd Q u1) T = N"))
			#"p4_wr8 M (x_addr Q) V (p4_put8 M Q V)"
			(mm1-proof
				(let*
					((w '(wrLe_one v)) (off '(La1i (x_offsetAddr q)))
						(byte '(ax_mp bkMe_isOne (ax_mp (ax_mp v anl) (ax_mp pZeroNat bkMe_isAt)))))
					(let*
						((sq `(a64f_writeSeq s ,w q t e))
							(read `(a64f_fileAt s ,w q t e pZeroNat ,(bkM-lt 0 1))))
						(refine
							`(iani
								(iani (iani (x_seqView ,sq) (Teqtr (x_seqLength ,sq) (Teqcom (x_seqLength s)))) (iani (ax_mp ,read anl) (Teqtr (ax_mp ,read anr) ,byte)))
								(!! ax_gen i (exp (Lmpd (mpbid (oreqd (Lsyl ordLtCongR ,off) (noteqd (Lsyl ordLtCongR (Lsyl Taddeq1 ,off)))) anr) (Lsyl (a64f_outD q) anl))))))))))
		# A heap of J+1 bytes: construct the store at its last byte, with no suffix required
		(theorem F pub p4_lastStore
			((M L D J V class) (s #"bytes_seq M (pAdd (pAdd (p4_heapOff L D) J) u1)") (j #"pNat J")
				(v #"pNat V /\ paLT V word_mod8"))
			#"p4_wr8 M (x_addr (pAdd (p4_heapOff L D) J)) V (p4_put8 M (pAdd (p4_heapOff L D) J) V)"
			'(p4_store8 s v (pAddNat p4_heapN j) pZeroNat (Tadd0 (pAddNat (pAddNat p4_heapN j) tu1))))
		# Every octet of the entire preceding image, including code and all 8 lanes of all cells, survives
		(theorem F pub p4_lastFrame
			((M L D J V class) (i set) (j #"pNat J") (iN #"pNat i") (lt #"paLT i (p4_heapOff L D)"))
			#"x_at (p4_put8 M (pAdd (p4_heapOff L D) J) V) i = x_at M i"
			'(a64f_writeOut (pAddNat p4_heapN j) (orl (wrW_ltAddR iN j lt))))
		(theorem F pub p4_lastFetch
			((M L D J V class) (i set) (s #"bytes_seq M (pAdd (pAdd (p4_heapOff L D) J) u1)") (j #"pNat J")
				(v #"pNat V /\ paLT V word_mod8") (n #"pNat i") (lt #"paLT i (p4_heapOff L D)"))
			#"x_fetch (p4_put8 M (pAdd (p4_heapOff L D) J) V) (x_addr i) /\ x_byte (p4_put8 M (pAdd (p4_heapOff L D) J) V) (x_addr i) = x_byte M (x_addr i)"
			(let* ((q '(pAddNat p4_heapN j)))
				`(wrW_fetchAt (a64f_writeSeq s (wrLe_one v) ,q pZeroNat (Tadd0 (pAddNat ,q tu1))) n
					(wrW_ltAddR n tu1 (wrW_ltAddR n j lt)) mEqId
					(Teqtr (p4_lastFrame j n lt) (Teqcom (x_atMapped n))))))))
