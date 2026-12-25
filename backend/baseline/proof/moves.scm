# The procedure `move` for a name that is in a register: its 3 blocks, then all of it
#
# The name Y has the place at Q: a register, W bits, set in block G. The registers are 8 U + V, which gets it, and 8 S + T, where it is
(define-library (backend baseline proof moves)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset path pre leads-goal ok-goal contract frame-at)
		(prefix (only (backend baseline proof texts) F) backend/baseline/proof/texts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/moves"))
		(import-unit F backend/baseline/proof/texts:F)
		(define str string-append)
		(define same '(La1i mEqId))
		(define pos (field "pos"))
		(define places (field "places"))
		(define arena (offset "blc_size_arena"))
		(define (below v k) (str "(pNat " v #" /\ paLT " v " " (number-text k) ")"))
		(define (small k p) `(Lsyl blm_bitsOf (Lsyl blo_smallWord (iand ,p (La1i (iani ,(bkM-nat k) ,(le k (expt 2 64))))))))
		(define (value v name hyp k . at) (let ((p (apply pre at))) (list v name hyp (small k p) k p)))
		(define (what gen) (str "(pAdd u1 (pAdd (pMul u100 W) (pMul " (number-text 65536) " " gen ")))"))
		(define slot #"(cgr_sum (pAdd A blf_places) (pAdd mz (pMul u10 Y)) Q /\ blm_area M Q u10)")

		# --Which kind of place the name has
		(define F
			(contract F "blo_moveKind" "move" '(X W G Y Q) '() (cons "blp_ok P L R bln_move_60 m (sxd_from1 (cgr_w (pAdd u1 (pMul u100 W)) (cgr_w A (cgr_w X (cgr_w Y mz))))) b N"
					'(blp_ok P L R (bln_move_60) m (sxd_from1 (cgr_w (pAdd (u1) (pMul (u100) W)) (cgr_w A (cgr_w X (cgr_w Y (mz)))))) b N))
				(str "((" (below "W" 256) #" /\ (" (below "G" (expt 2 40)) #" /\ " (below "Y" 4096) #")) /\ yb_bits u40 X) /\ (" slot #" /\ (mem_raw_loadRel M Q u8 " (what "G") #" /\ mem_raw_loadRel M (pAdd A blf_gen) u8 G))")
				(list "blm_same mz M m" '(blm_same (mz) M m) (λ (ask) (ask 'same)))
				(list
					(list 'params '((at A 0) X Y)) (list 'changes "mz")
					(list 'bases (list (list 'Q "Q" 'hQ 16 (pre 'anr 'anl 'anr))))
					(list 'values (list (value 'W "W" 'hW 256 'anl 'anl 'anl) (value 'G "G" 'hG (expt 2 40) 'anl 'anl 'anr 'anl) (value 'Y "Y" 'hY 4096 'anl 'anl 'anr 'anr)
						(list 'X "X" 'hX (pre 'anl 'anr))))
					(list 'loads (list (list 'Q 0 '(lin 1 (256 W) (65536 G)) (pre 'anr 'anr 'anl)) (list 'A (field "gen") 'G (pre 'anr 'anr 'anr))))
					(list 'facts (list (list '(eq G G) 'yes same) (list (list 'add (list 'at 'A places) '(lin 0 (16 Y))) '(at Q 0) (pre 'anr 'anl 'anl)))))))

		# --MOV r, r
		(def F blo_rr ((O U V S T class)) class (str "blo_four (pAdd " (number-text #x48) " (pAdd (pMul u4 U) S)) O (pAdd " (number-text 192) " (pAdd (pMul u8 V) T)) mz"))
		(theorem F blo_rrMov ((U V S T class)) (str #"(pNat U /\ pNat V) /\ (pNat S /\ pNat T) -> (pAdd " (number-text (+ 72 35584 (* 192 65536)))
				" (pAdd (pMul u4 U) (pAdd (pMul " (number-text (* 8 65536)) " V) (pAdd S (pMul " (number-text 65536) " T))))) = blo_rr " (number-text #x8B) " U V S T")
			(proof (by lia)))
		(define nats `(iand (iand ,(pre 'anl 'anl 'anl 'anl 'anl) ,(pre 'anl 'anl 'anl 'anr 'anl)) (iand ,(pre 'anl 'anl 'anr 'anl 'anl) ,(pre 'anl 'anl 'anr 'anr 'anl))))
		(define F
			(contract F "blo_moveReg" "move+60" '(U V S T W Y Q O) '() (ok-goal "move+20" '("A"))
				(str "(((" (below "U" 2) #" /\ " (below "V" 8) #") /\ (" (below "S" 2) #" /\ " (below "T" 8) #")) /\ (" (below "W" 256) #" /\ " (below "Y" 4096) #")) /\ "
					"((" slot #" /\ mem_raw_loadRel M (pAdd Q blf_place_value) u8 (pAdd (pMul u8 S) T)) /\ "
					#"((blm_area M O u8 /\ mem_raw_loadRel M (pAdd A blf_pos) u8 O) /\ blm_apart (pAdd A mz) (pAdd A blc_size_arena) (pAdd O mz) (pAdd O u8)))")
				(list (str #"blm_same (blo_out A O u8) M m /\ (blm_low m O (Tb1 u1) (blo_rr " (number-text #x8B) #" U V S T) /\ mem_raw_loadRel m (pAdd A blf_pos) u8 (pAdd O (Tb1 u1)))")
					'(and (blm_same (blo_out A O (u8)) M m) (and (blm_low m O (Tb1 (u1)) (blo_rr (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (u1)))))))) U V S T)) (mem_raw_loadRel m (pAdd A (blf_pos)) (u8) (pAdd O (Tb1 (u1))))))
					(λ (ask) `(iand ,(ask 'same) (iand (mpbid ,(congr 'congr_blm_low same same same `(Lsyl blo_rrMov ,((ask 'lift) nats))) ,((ask 'octets) 'O 0 3)) ,((ask 'load) 'A pos)))))
				(list
					(list 'params '((lin 1 (256 W)) (at A 0) (lin 0 (8 U) (1 V)) Y)) (list 'changes "(blo_out A O u8)")
					(list 'bases (list (list 'Q "Q" 'hQ 16 (pre 'anr 'anl 'anl 'anr)) (list 'O "O" 'hO 8 (pre 'anr 'anr 'anl 'anl))))
					(list 'values (list (value 'U "U" 'hU 2 'anl 'anl 'anl 'anl) (value 'V "V" 'hV 8 'anl 'anl 'anl 'anr) (value 'S "S" 'hS 2 'anl 'anl 'anr 'anl)
						(value 'T "T" 'hT 8 'anl 'anl 'anr 'anr) (value 'W "W" 'hW 256 'anl 'anr 'anl) (value 'Y "Y" 'hY 4096 'anl 'anr 'anr)))
					(list 'loads (list (list 'Q 8 '(lin 0 (8 S) (1 T)) (pre 'anr 'anl 'anr)) (list 'A pos '(at O 0) (pre 'anr 'anr 'anl 'anr))))
					(list 'subs (list (list 'A pos (+ pos 8) '(La1i (blm_andLeft (blm_spanHas blm_addSet blm_addSet)))) (list 'O 0 8 '(La1i (blm_andRight (blm_spanHas blm_addSet blm_addSet))))))
					(list 'aparts (list (list 'A 0 arena 'O 0 8 (pre 'anr 'anr 'anr))))
					(list 'facts (list (list (list 'add (list 'at 'A places) '(lin 0 (16 Y))) '(at Q 0) (pre 'anr 'anl 'anl 'anl))))
					(list 'octets '((O 0 3))) (list 'keep (list (list 'A pos))))))

		(define F
			(contract F "blo_moveEnd" "move+20" '(W) '() (leads-goal '("A"))
				(frame-at "move")
				(list "blm_same mz M m" '(blm_same (mz) M m) (λ (ask) (ask 'same)))
				(list
					(list 'params '((at A 0))) (list 'changes "mz")
					(list 'values (list (list 'W "W" 'hW `(Lsyl blm_loadBits ,(pre)))))
					(list 'loads (list (list 'A (field "move-frame") 'W (pre)))))))
))
