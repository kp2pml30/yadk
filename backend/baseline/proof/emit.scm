# Instructions that the compiler writes at O, the free end of the output, 1 octet after the other
#
# The register with the number R is `a64_gpr Q S`: Q is its bit in the REX octet, S the 3 others
(define-library (backend baseline proof emit)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend baseline proof walk) bits-of le)
		(only (backend baseline proof common) field offset path pre leads-goal ok-goal contract area-of frame-at)
		(prefix (only (backend baseline proof assign) F) backend/baseline/proof/assign:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/emit"))
		(import-unit F backend/baseline/proof/assign:F)
		(define str string-append)
		(define pos (field "pos"))
		# the word of 4 octets, the lowest first
		(def F blo_four ((A B C D class)) class "pAdd A (pMul u100 (pAdd B (pMul u100 (pAdd C (pMul u100 D)))))")
		(def F blo_shift ((G Q S K class)) class (str "blo_four (pAdd " (number-text #x48) " Q) " (number-text #xC1) " (pAdd " (number-text 192) " (pAdd (pMul u8 G) S)) K"))
		(define F (congr-lemmas F '((blm_low 4 #t))))
		# only pos and the K octets at O
		(def F blo_out ((A O K class)) class "blm_and (blm_span (pAdd A blf_pos) (pAdd A blf_out_end)) (blm_span (pAdd O mz) (pAdd O K))")

		(theorem F blo_smallWord ((X D class)) (str #"(pNat X /\ paLT X D) /\ (pNat D /\ ~ paLT " (number-text (expt 2 64)) " D) -> pNat X /\\ paLT X " (number-text (expt 2 64)))
			(proof (by lia :cert (#false ((0 1) (1 1))))))
		(define (small k below) `(Lsyl blm_bitsOf (Lsyl blo_smallWord (iand ,below (La1i (iani ,(bkM-nat k) ,(le k (expt 2 64))))))))

		# --R mod 2^T: 2 shifts by K = 64 - T
		# the sum that the walk has for the shift with the operation G
		(define (shift-text g) (str "(pAdd " (number-text (+ #x48 (* 256 #xC1) (* 65536 (+ 192 (* 8 g))))) " (pAdd Q (pAdd (pMul " (number-text 65536) " S) (pMul " (number-text 16777216) " K))))"))
		(theorem F blo_shift4 ((Q S K class)) (str #"pNat Q /\ (pNat S /\ pNat K) -> " (shift-text 4) " = blo_shift u4 Q S K") (proof (by lia)))
		(theorem F blo_shift5 ((Q S K class)) (str #"pNat Q /\ (pNat S /\ pNat K) -> " (shift-text 5) " = blo_shift (Tb1 u2) Q S K") (proof (by lia)))
		(define nats `(iand ,(pre 'anl 'anl 'anl) (iand ,(pre 'anl 'anr 'anl 'anl) ,(pre 'anl 'anr 'anr 'anl))))
		(define F
			(contract F "blo_narrow" "narrow" '(Q S K T O) '() (ok-goal "narrow+7" '("A"))
				(str #"((pNat Q /\ paLT Q u2) /\ ((pNat S /\ paLT S u8) /\ (pNat K /\ paLT K u40))) /\ "
					#"((blm_area M O u10 /\ mem_raw_loadRel M (pAdd A blf_pos) u8 O) /\ ((yb_bits u40 T /\ (pAdd K T = u40 /\ paLT T u40)) /\ blm_apart (pAdd A mz) (pAdd A blc_size_arena) (pAdd O mz) (pAdd O u10)))")
				(list #"blm_same (blo_out A O u10) M m /\ ((blm_low m O u4 (blo_shift u4 Q S K) /\ blm_low m (pAdd O u4) u4 (blo_shift (Tb1 u2) Q S K)) /\ mem_raw_loadRel m (pAdd A blf_pos) u8 (pAdd O u8))"
					'(and (blm_same (blo_out A O (u10)) M m) (and (and (blm_low m O (u4) (blo_shift (u4) Q S K)) (blm_low m (pAdd O (u4)) (u4) (blo_shift (Tb1 (u2)) Q S K))) (mem_raw_loadRel m (pAdd A (blf_pos)) (u8) (pAdd O (u8)))))
					(λ (ask)
						(define (low c name) `(mpbid ,(congr 'congr_blm_low same same same `(Lsyl ,name ,((ask 'lift) nats))) ,((ask 'octets) 'O c 4)))
						`(iand ,(ask 'same) (iand (iand ,(low 0 'blo_shift4) ,(low 4 'blo_shift5)) ,((ask 'load) 'A pos)))))
				(list
					(list 'params '((at A 0) (lin 0 (8 Q) (1 S)) T)) (list 'changes "(blo_out A O u10)")
					(list 'bases (list (list 'O "O" 'hO 16 (pre 'anr 'anl 'anl))))
					(list 'values
						(list (list 'Q "Q" 'hQ (small 2 (pre 'anl 'anl)) 2 (pre 'anl 'anl)) (list 'S "S" 'hS (small 8 (pre 'anl 'anr 'anl)) 8 (pre 'anl 'anr 'anl))
							(list 'K "K" 'hK (small 64 (pre 'anl 'anr 'anr)) 64 (pre 'anl 'anr 'anr)) (list 'T "T" 'hT (pre 'anr 'anr 'anl 'anl))))
					(list 'loads (list (list 'A pos '(at O 0) (pre 'anr 'anl 'anr))))
					(list 'subs (list (list 'A pos (+ pos 8) '(La1i (blm_andLeft (blm_spanHas blm_addSet blm_addSet)))) (list 'O 0 16 '(La1i (blm_andRight (blm_spanHas blm_addSet blm_addSet))))))
					(list 'aparts (list (list 'A 0 (offset "blc_size_arena") 'O 0 16 (pre 'anr 'anr 'anr))))
					(list 'facts (list (list '(ltu T 64) 'yes (pre 'anr 'anr 'anl 'anr 'anr))
						(list '(sub 64 T) 'K `(iand ,(pre 'anr 'anr 'anl 'anr 'anl) (iand (La1i ,(bits-of 64 64)) ,(small 64 (pre 'anl 'anr 'anr)))))))
					(list 'octets '((O 0 4) (O 4 4))) (list 'keep (list (list 'A pos))))))
))
