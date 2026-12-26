# The state of the compiler between 2 items, the shape that the lemma of each row of rank 0 has, that of a body, and the state at a 2nd arm
(define-library (backend baseline proof row)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(prefix (only (backend baseline proof texts) F) backend/baseline/proof/texts:)
		(prefix (only (backend baseline proof ring) F) backend/baseline/proof/ring:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/row"))
		(import-unit F backend/baseline/proof/texts:F)
		(import-unit F backend/baseline/proof/ring:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		(def F bls_out ((V M A O I H class)) wff
			#"(blo_has V M O I H /\ (pNat O /\ pNat I)) /\ (mem_raw_loadRel M (pAdd A blf_out) u8 O /\ mem_raw_loadRel M (pAdd A blf_pos) u8 (pAdd O I))")
		(def F bls_state ((V M A O I H S D G class)) wff
			(str #"bls_out V M A O I H /\ ((mem_raw_loadRel M (pAdd A blf_gen) u8 G /\ (bls_places M A G (sx_arg1 S) D /\ mem_raw_loadRel M (pAdd A blf_held) u8 mz)) /\ "
				#"((abl_regsOk S /\ natv (list_len (sx_arg2 S)) = Tb0 (Tb0 (Tb1 u1))) /\ bls_queue M A (sx_arg2 S)))"))

		# --Rows and bodies
		(def F blr_room ((M A O I K class)) wff
			#"blm_area M (pAdd O I) (pAdd K u10) /\ blm_apart (pAdd A mz) (pAdd A blc_size_arena) (pAdd (pAdd O I) mz) (pAdd (pAdd O I) (pAdd K u10))")
		(def F blr_then ((V A O H S Q G E T K P L R N class) (b set) (dummy m i set)) wff
			(str #"A. m A. i (((bls_state V m A O i H S Q G /\ abl_text V E T i mz) /\ (blr_room m A O i K /\ mem_raw_readable m A blc_size_arena)) -> "
				"blp_ok P L R bln_next m (sxd_from1 (cgr_w A mz)) b N)"))
		(def F blr_row ((V M A O I H S D Q G E Ls T K F X B Kt Ko P L R N class) (item wff) (b set)) wff
			(str #"((blm_ready P L M A N /\ item) /\ ((bls_state V M A O I H S D G /\ abl_text V E (ab_puts (bl_op S F) Ls T) I mz) /\ (pNat K /\ blr_room M A O I (pAdd Ko K)))) /\ "
				"blr_then V A O H (bl_after S X F) Q G E T K P L R N b -> blp_ok P L R B M (sxd_from1 (cgr_w A mz)) b (pAdd Kt N)"))
		(def F blt_over ((V W M A O J H C K class)) wff
			#"(bls_out V M A O J H /\ mem_raw_loadRel M (pAdd A blf_change) u8 (blu_at C K)) /\ (bls_holds W M A C K /\ blk_log M A C K)")
		(def F blt_body ((V A O I J H S D G C E T Kt P L R N class) (b set) (dummy w m k set)) wff
			(str #"A. w (((bls_state V w A O I H S D G /\ abl_text V E T I mz) /\ mem_raw_loadRel w (pAdd A blf_change) u8 C) -> "
				#"A. m A. k ((pNat k /\ blt_over V w m A O J H C k) -> blp_ok P L R bln_ended m (sxd_from1 (cgr_w A mz)) b N) -> "
				"blp_ok P L R bln_next w (sxd_from1 (cgr_w A mz)) b (pAdd Kt N))"))

		# --The 2nd arm: W is the memory at the start of the 1st one, N that at its end, M that after `undo` and `sink-arm`
		(def F blt_armed ((V W M A O J H E G class)) wff
			(str #"(((blo_text V M O J (blo_and H E) /\ blo_blank M O J H) /\ blo_filled V M O E) /\ pNat J) /\ "
				#"((mem_raw_loadRel M (pAdd A blf_out) u8 O /\ mem_raw_loadRel M (pAdd A blf_pos) u8 (pAdd O J)) /\ "
				#"((mem_raw_loadRel M (pAdd A blf_gen) u8 G /\ mem_raw_loadRel M (pAdd A blf_held) u8 mz) /\ (mem_raw_loadRel M (pAdd A blf_head) u8 mz /\ bls_given W M A)))"))
		(define (was . steps) (apply on (append '(anl anl) steps)))
		(define (now . steps) (apply on (cons 'anr steps)))
		(theorem F pub blt_second ((V W N M A O I J H X S D G C E K class) (hC "xSet C"))
			(str #"(bls_state V W A O I X S D G /\ ((bls_holds W N A C K /\ blk_undone N M A C K) /\ (pNat K /\ blk_behind A C))) /\ blt_armed V W M A O J H E G -> "
				"bls_state V M A O J H S D G")
			`(iand
				(iand (iand (iand (Lsyl blo_fill (iand ,(now 'anl 'anl 'anl 'anl) ,(now 'anl 'anl 'anr))) ,(now 'anl 'anl 'anl 'anr)) (iand ,(was 'anl 'anl 'anr 'anl) ,(now 'anl 'anr))) ,(now 'anr 'anl))
				(iand (iand ,(now 'anr 'anr 'anl 'anl) (iand (Lmpd ,(was 'anr 'anl 'anr 'anl) (Lsyl (bls_fork hC) ,(on 'anl 'anr))) ,(now 'anr 'anr 'anl 'anr)))
					(iand ,(was 'anr 'anr 'anl) (Lsyl bls_queueBack (iand ,(was 'anr 'anr 'anr) ,(now 'anr 'anr 'anr)))))))
))
