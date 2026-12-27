# The compiler that is 1 program of the bottom subset of YAIR: what is claimed, and what the reader and the baseline have to give
(define-library (frontend lisp compiler direct)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend baseline proof joined) F) backend/baseline/proof/joined:)
		(prefix (only (frontend lisp reader proof arena) F) frontend/lisp/reader/proof/arena:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/direct"))
		(import-unit F backend/baseline/proof/joined:F)
		(import-unit F frontend/lisp/reader/proof/arena:F)
		(define str string-append)

		# -- What is claimed
		(def F lcc_directBlocks () class "Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))))")
		(def F lcc_isDirect ((P class)) wff #"blb_has P /\ blv_row P mz lcc_directBlocks")
		(define success #"((io_in h a /\ io_out h o) /\ io_exits h mz)")
		(define text #"(bytes_seq i n /\ a = io_cat F i)")
		(def F lcc_directFor ((F class) (dummy i o p h a n set)) class
			(str #"relationClass i o (E. p E. h E. a E. n (((lcc_isDirect p /\ h ec. yb_traces p) /\ " text #") /\ " success "))"))
		(def F lct_front ((F N P class) (dummy r t set)) wff
			(str #"((bytes_seq F N /\ blv_runtime P) /\ ((blv_word F mz mz u1 /\ blv_word F mz u1 lz_runtimeBlocks) /\ (blv_word F mz u2 u1 /\ E. r (blv_word F mz u4 r /\ N = pAdd u40 r)))) /\ "
				"E. t blv_blocks F (blv_started P) blv_up lz_runtimeBlocks (blv_at u40 mz) (blv_at N t)"))

		# -- How it goes on
		(def F lct_keeps ((F class) (dummy h i a o n p set)) class
			(str "{h | A. i A. a A. o (E. n " text #" /\ " success #" -> E. p (lm_text i p /\ refines (elf_regTraces o) (lm_linux (lm_limited lp_table lp_operations p))))}"))
		(def F lct_well ((P L F class) (dummy s b x y t h set)) class
			#"relationClass s b (A. x A. y A. t A. h ((x = pr s b /\ y = pr t h) /\ io_chain x (run_step (yb_step P L)) y -> h ec. lct_keeps F))")
		(def F lct_from ((P L F B M E class) (b set) (dummy c set)) wff "E. c blp_ok P L (lct_well P L F) B M (sxd_from1 E) b c")

		# -- What the reader gives
		(def F lct_least ((X Y class)) class "ws_if (paLT X Y) X Y")
		(def F lct_needs ((Q R class)) class
			(str "pAdd (lrc_out mz Q) (pAdd (pAdd (pAdd (lct_least (pAdd (pMul Q blc_result_share) blc_result_slack) (pMul blv_most u40)) "
				"(pAdd (pMul Q blc_const_share) blc_const_slack)) R) blc_result_slack)"))
		(define size "(pAdd (pAdd u40 R) Q)")
		(def F lct_begins ((P L M A K I F X Q R class)) wff
			(str #"((yb_layout P L /\ blb_has P) /\ ((bytes_seq X Q /\ paLT Q blc_most_text) /\ (pNat R /\ paLT R blc_most_runtime))) /\ "
				#"(((pNat I /\ ~ paLT u800000000000 (pAdd I " size #")) /\ bytes_slice M I " size #" = io_cat F X) /\ "
				#"((blm_area M A K /\ K = lct_needs Q R) /\ (bytes_slice M A K = seq_rep mz K /\ blm_far (blm_span A (pAdd A K)) (blm_span I (pAdd I " size ")))))"))
		(def F lct_read ((M A K X H N class) (dummy w e set)) wff
			(str #"E. w ((E. e (lm_text X e /\ lpg_program w e) /\ blv_validLisp w) /\ "
				#"(blv_records M H N (blv_lisp w) /\ (pNat H /\ ~ paLT (pAdd A K) (pAdd H N))))"))
		(def F lct_readerGoes ((P L F M A K I X Q R class) (b set) (dummy m h n w set)) wff
			(str "A. m A. h A. n (lct_read m A K X h n -> lct_from P L F bln_text_is_read m (cgr_w A (cgr_w h (cgr_w n mz))) b) /\\ "
				#"A. m A. w (blm_area m A blc_size_reader /\ yb_bits u40 w -> lct_from P L F bln_unreadable m (cgr_w A (cgr_w w mz)) b) -> "
				"lct_from P L F bln_read_text M (cgr_w A (cgr_w I (cgr_w " size " (cgr_w R mz)))) b"))
		(def F lct_reader ((F class) (dummy p l m a k i x q r b set)) wff
			(str "A. p A. l A. m A. a A. k A. i A. x A. q A. r A. b ("
				#"pAdd u40 r = x_len F /\ lct_begins p l m a k i F x q r -> lct_readerGoes p l F m a k i x q r b)"))

		# -- What the baseline gives
		(def F lct_baseline ((F class) (dummy p l m a i n k w b r s set)) wff
			"A. p A. l A. m A. a A. i A. n A. k A. w A. b (blt_given p l m a i n k w mz -> E. r E. s blt_translates p l (lct_well p l F) m a i n k w r s mz b)")
		(def F lct_made ((dummy w e set)) wff "A. w A. e (lpg_program w e -> lcc_wellMade w)")
	))
