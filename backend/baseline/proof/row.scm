# The state of the compiler between 2 items, the shape that the lemma of each row of rank 0 has, and the text of the row `add`
(define-library (backend baseline proof row)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend baseline proof add) F) backend/baseline/proof/add:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/row"))
		(import-unit F backend/baseline/proof/add:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (is k) `(La1i ,(sxb-isnat k)))
		(define (n3 g) `(La1i ,(nat 3)))

		# --The state
		# I behind the head H of the ring is its entry J
		(def F bls_turn ((H I J class)) wff #"(pNat J /\ paLT J (Tb0 (Tb0 (Tb1 u1)))) /\ (J = pAdd H I \/ pAdd J (Tb0 (Tb0 (Tb1 u1))) = pAdd H I)")
		(def F bls_ring ((M A H Q class) (dummy d y b c j set)) wff
			(str #"A. d A. y A. b A. c A. j ((((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ Q = list_append b (sx_Cons (sx_slot d y) c)) /\ bls_turn H (natv (list_len b)) j) -> "
				"mem_raw_loadRel M (pAdd (pAdd A blf_ring) (pMul u8 j)) u8 (pAdd (pMul u1000 (natv d)) (natv y)))"))
		(def F bls_state ((V M A O I H S D G class) (dummy h set)) wff
			(str #"((blo_has V M O I H /\ (pNat O /\ pNat I)) /\ (mem_raw_loadRel M (pAdd A blf_out) u8 O /\ mem_raw_loadRel M (pAdd A blf_pos) u8 (pAdd O I))) /\ "
				#"((mem_raw_loadRel M (pAdd A blf_gen) u8 G /\ (bls_places M A G (sx_arg1 S) D /\ mem_raw_loadRel M (pAdd A blf_held) u8 mz)) /\ "
				#"((abl_regsOk S /\ natv (list_len (sx_arg2 S)) = Tb0 (Tb0 (Tb1 u1))) /\ E. h ((pNat h /\ paLT h (Tb0 (Tb0 (Tb1 u1)))) /\ (mem_raw_loadRel M (pAdd A blf_head) u8 h /\ bls_ring M A h (sx_arg2 S)))))"))
		# K octets more fit behind the first I, and the 16 that a last store may write besides
		(def F blr_room ((M A O I K class)) wff
			#"blm_area M (pAdd O I) (pAdd K u10) /\ blm_apart (pAdd A mz) (pAdd A blc_size_arena) (pAdd (pAdd O I) mz) (pAdd (pAdd O I) (pAdd K u10))")

		# --A row: the block B for the item F, which names X, writes the text of `bl_op` and leaves the places of `bl_after`, in at most Kt steps and
		# Ko octets. ITEM says where the item lies, T is the text of what follows, D and Q are the widths before it and after it
		(def F blr_then ((V W A O H S Q G E T K P L R N class) (b set) (dummy m i set)) wff
			(str #"A. m A. i (((bls_state V m A O i H S Q G /\ abl_text V E T i mz) /\ (blr_room m A O i K /\ mem_raw_readable m A blc_size_arena)) -> "
				"blp_ok P L R bln_next m (sxd_from1 (cgr_w A mz)) b N)"))
		(def F blr_row ((V M A O I H S D Q G E Ls T K F X B Kt Ko P L R N class) (item wff) (b set)) wff
			(str #"((blm_ready P L M A N /\ item) /\ ((bls_state V M A O I H S D G /\ abl_text V E (ab_puts (bl_op S F) Ls T) I mz) /\ (pNat K /\ blr_room M A O I (pAdd Ko K)))) /\ "
				"blr_then V M A O H (bl_after S X F) Q G E T K P L R N b -> blp_ok P L R B M (sxd_from1 (cgr_w A mz)) b (pAdd Kt N)"))

		# --The text of `add` for registers
		(theorem F blo_doRR ((V M O I H E Op D B J L T class))
			(str #"(blo_to V M O I H E (bl_rr Op D B J) L T /\ (abl_num D /\ abl_num B)) /\ "
				#"blm_low M (pAdd O I) (Tb1 u1) (blo_rr (natv Op) (abl_hi D) (abl_lo D) (abl_hi B) (abl_lo B)) -> blo_to V M O (pAdd I (Tb1 u1)) H E J L T")
			(let* ((nI (on 'anl 'anl 'anl 'anr 'anr)) (nums (on 'anl 'anr)) (raw `(Lsyl abl_raw3 (iand (iand ,nI ,(on 'anl 'anl 'anr 'anl)) ,(on 'anl 'anl 'anr 'anr)))) (obs (fst raw)))
				`(iand (iand (Lsyl blo_more3 (iand (iand ,(on 'anl 'anl 'anl) anr) (iand (mpbid (sylc abs_wObCg ,same (Lsyl abl_rexV ,nums)) ,(fst obs))
							(iand ,(fst (snd obs)) (mpbid (sylc abs_wObCg ,same ,(tr `(Lsyl abl_modrmV (iand ,(is 192) ,nums)) `(sylc pAddEq ,(sxb-natv 192) ,same))) ,(snd (snd obs)))))))
						(iand ,(on 'anl 'anl 'anl 'anr 'anl) (sylc pAddNat ,nI ,(n3 0))))
					(iand (iand ,(fst (snd raw)) ,(on 'anl 'anl 'anr 'anl 'anr)) (Lsyl abl_textOn (iand (iand ,nI ,(n3 0)) ,(snd (snd raw))))))))
))
