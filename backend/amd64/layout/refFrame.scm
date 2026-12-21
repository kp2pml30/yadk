# Transpiled once from R3.1.3/backend/refFrame.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout refFrame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout refMem) F) backend/amd64/layout/refMem:)
		(only (frontend wasm instr mem) fem-app)
		(only (model amd64 mem sem) bkM-lt bkM-nat))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/refFrame"))
		(import-unit F backend/amd64/layout/refMem:F)
		# Native fetch and byte value at any lane of a window ending at or before a one-byte write
		(theorem F pub p4_refLane
			((M W N A B Q K J class) (s #"bytes_seq M N") (wr #"p4_wr8 M (x_addr A) B W") (a #"pNat A")
				(inM #"paLT A N") (q #"pNat Q") (before #"p4_fits Q K A"))
			#"pNat J -> paLT J K -> x_fetch W (pAdd (x_addr Q) J) /\ x_codeAt W (x_addr Q) J = x_codeAt M (x_addr Q) J"
			(mm1-proof
				(let* ((n '(sylc pAddNat (La1i q) anl)) (addr '(Daddass (La1i tu400000) (La1i q) anl)))
					(let* ((lt `(bkM_ltLe ,n (bkM_addLtD (La1i q) anl anr) (La1i before))))
						(refine
							`(exp
								,(fem-app 'wrW_fetchAt (list '(La1i (p4R_seq s wr)) n `(Lmpd (La1i inM) (sylc ordTrans ,n ,lt)) addr `(mEqTrd (Lmpd (Lsyl (bkL_ltNe a) ,lt) (Lsyl (p4R_out a wr) ,n)) (opsSym (mEqTrd (Lsyl wrW_byteCong ,addr) (Lsyl x_atMapped ,n))))))))))))
		# A heap write preserves a complete native frame or table read, including its highest byte
		(theorem F pub p4_refCell
			((M W N A B Q X class) (s #"bytes_seq M N") (wr #"p4_wr8 M (x_addr A) B W") (a #"pNat A")
				(inM #"paLT A N") (q #"pNat Q") (before #"p4_fits Q u8 A") (rd #"a64_rd M (x_addr Q) X"))
			#"a64_rd W (x_addr Q) X"
			(mm1-proof
				(let*
					((byte (lambda (k) (list 'p4_refLane 's 'wr 'a 'inM 'q 'before (bkM-nat k) (bkM-lt k 8)))))
					(let*
						((f (lambda (k) (list 'ax_mp (byte k) 'anl)))
							(eq (lambda (k) (list 'La1i (list 'Teqcom (list 'ax_mp (byte k) 'anr))))))
						(refine
							`(iani
								(iani (iani (iani (iani ,(f 0) ,(f 1)) ,(f 2)) ,(f 3)) (iani (iani (iani ,(f 4) ,(f 5)) ,(f 6)) ,(f 7)))
								(Teqtr (ax_mp rd anr) (ax_mp tru (x_digitEq ,(eq 0) (x_digitEq ,(eq 1) (x_digitEq ,(eq 2) (x_digitEq ,(eq 3) (x_digitEq ,(eq 4) (x_digitEq ,(eq 5) (x_digitEq ,(eq 6) ,(eq 7))))))))))))))))
		# A heap write preserves every fetch of a ten-octet instruction slot
		(theorem F pub p4_refSlot
			((M W N A B Q E class) (s #"bytes_seq M N") (wr #"p4_wr8 M (x_addr A) B W") (a #"pNat A")
				(inM #"paLT A N") (q #"pNat Q") (before #"p4_fits Q bk_ten A")
				(slot #"bk_slot M (x_addr Q) E"))
			#"bk_slot W (x_addr Q) E"
			(mm1-proof
				(let* ((lane '(Lmpd anr (Lsyl (p4_refLane s wr a inM q before) (Lsyl indNatCv anl)))))
					(refine
						`(!! ax_gen j
							(iand (Lsyl anl ,lane)
								(mEqTrd (Lsyl anr ,lane) (Lsyl anr (ax_mp slot (!! eal j))))))))))))
