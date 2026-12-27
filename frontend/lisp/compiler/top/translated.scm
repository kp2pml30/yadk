# From the reader's result to the end: the records that `text-is-read` gets are what the baseline takes, and the ELF that it makes ends the claim
(define-library (frontend lisp compiler top translated)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (backend object proof simtac) V)
		(only (backend collector proof walktac) bv64)
		(prefix (only (frontend lisp compiler made) F) frontend/lisp/compiler/made:)
		(prefix (only (frontend lisp compiler top claim) F) frontend/lisp/compiler/top/claim:)
		(prefix (only (frontend lisp compiler top placed) F) frontend/lisp/compiler/top/placed:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/top/translated"))
		(import-unit F frontend/lisp/compiler/top/claim:F)
		(import-unit F frontend/lisp/compiler/top/placed:F)
		(import-unit F frontend/lisp/compiler/made:F)
		(define str string-append)
		(define (words . xs) (str "(sxd_from1 " (foldr (λ (x r) (str "(cgr_w " x " " r ")")) "mz" xs) ")"))
		(define (words-set hs) `(ax_mp ,(foldr (λ (h s) `(ax_mp ,s (ax_mp (xSetP ,bv64 ,h) sxd_consSet))) (num 0) hs) sxd_from1Set))

		# --An ELF that may do anything at all is a file, so octets
		(theorem F lct_traceBegins ((I S class) (bound h s t x y n u set)) "mz e. traces I S -> E. u u ec. I"
			`(!! opsUse h (La1i ,(num 0)) ,(uses '(s t x y n) '(Lsyl (bi1i (!! xTracesAt s t x y n)) (Lsyl sx_elAt (sylc xElL (opsSym anr) anl)))
				`(!! xPut u ,V (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(pth (up 1) 'anr 'anl 'anl))))))
		(theorem F lct_startsAt ((X class) (s set) (bound r set)) #"s ec. elf_start X <-> E. r ((elf_file X /\ x_state X elf_entry r) /\ s = elf_state elf_entry r (elf_memory X))"
			'(!! mBeta g1 @ !! exeqd r @ aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F lct_startsFile ((X class) (s set) (bound r set)) "s ec. elf_start X -> x_seq X" (uses '(r) '(bi1i (!! lct_startsAt r)) (pth 'anr 'anl 'anl 'anl 'anl)))
		(theorem F lct_elfSeq ((V class) (e set) (bound h s t x y n r u set)) "refines (elf_regTraces V) (lm_linux (lm_limited lp_table lp_operations e)) -> x_seq V"
			(uses '(s) '(Lsyl (!! lct_traceBegins h u t x y n s)(Lmpd (La1i (ax_mp lcc_mayStop lccLinux0)) refines_start)) '(Lsyl (!! lct_startsFile r) anr)))

		# --Records are there in the memory, and more than none
		(define first "(pAdd mz (pMul u8 mz))")
		(theorem F lct_firstNat () (str "pNat " first) (proof (by lia)))
		(theorem F lct_hasFirst ((N class)) (str #"pNat N /\ ~ paLT N (pAdd " first " u8) -> paLT mz N") (proof (by lia :cert ((0 1)))))
		(theorem F lct_headFull ((O N X class) (bound i b j set)) #"bytes_seq O N /\ blv_word O mz mz X -> paLT mz N"
			`(Lsyl lct_hasFirst (iand (Lsyl bytes_nat anl) (Lsyl (!! ble_reach i b j) (iand (iand anl (La1i lct_firstNat)) ,(pth 'anr 'anl 'anr))))))
		(theorem F lct_spellsFull ((O N R P class) (bound n t i b j set)) #"bytes_seq O N /\ blv_spells O N R P -> paLT mz N"
			(named (uses '(n t) 'anr `(Lsyl (!! lct_headFull i b j) (iand ,(pth (up 1) 'anl) ,(pth 'anr 'anl 'anl 'anl 'anl))))))
		(theorem F lct_lispFull ((O N P class) (bound n t p s y c l u v w x b d i j k set)) #"bytes_seq O N /\ blv_spellsLisp O N P -> paLT mz N"
			(named (uses '(n t p s y c l u v w x b d) 'anr `(Lsyl (!! lct_headFull i j k) (iand ,(pth (up 1) 'anl) ,(pth 'anr 'anl 'anl 'anl 'anl 'anl 'anl 'anl))))))
		(def F local lct_spelled ((X N class) (o set) (dummy p set)) wff
			#"E. p (X = blv_bottom p /\ blv_spells o N mz p) \/ (E. p (X = blv_objects p /\ blv_spells o N u1 p) \/ E. p (X = blv_lisp p /\ blv_spellsLisp o N p))")
		(define spelled #"E. o ((bytes_seq o N /\ bytes_slice M I N = o) /\ lct_spelled X N o)")
		(theorem F lct_recordsOpen ((M I N X class) (bound o set)) (str "blv_records M I N X -> " spelled) 'Lid)
		(theorem F lct_recordsClose ((M I N X class) (bound o set)) (str spelled " -> blv_records M I N X") 'Lid)
		(theorem F lct_spelledFull ((N X class) (o set) (bound p n t s y c l u v w x b d i j k q set)) #"bytes_seq o N /\ lct_spelled X N o -> paLT mz N"
			(let ((one (case-ex '(p) `(Lsyl (!! lct_spellsFull n t i j k) (iand ,(fst (up 1)) ,(snd 'anr))))))
				`(Lmpd anr (eord ,one (eord ,one ,(case-ex '(p) `(Lsyl (!! lct_lispFull n t s y c l u v w x b d i j k q) (iand ,(fst (up 1)) ,(snd 'anr)))))))))
		(theorem F lct_recordsFull ((M I N X class) (bound o p n t s y c l u v w x b d i j k q set)) #"blv_records M I N X -> mem_raw_readable M I N /\ paLT mz N"
			(uses '(o) '(!! lct_recordsOpen o)
				`(iand (mpbird (Lsyl xSeqC ,(pth 'anr 'anl 'anr)) ,(pth 'anr 'anl 'anl)) (Lsyl (!! lct_spelledFull p n t s y c l u v w x b d i j k q) (iand ,(pth 'anr 'anl 'anl) ,(snd 'anr))))))
		(theorem F lct_recordsKeep ((M K I N X class) (bound o set)) #"bytes_slice K I N = bytes_slice M I N /\ blv_records M I N X -> blv_records K I N X"
			`(Lsyl (!! lct_recordsClose o) ,(map-ex '(o) '(Lsyl (!! lct_recordsOpen o) anr) `(iand (iand ,(pth 'anr 'anl 'anl) (mEqTrd ,(fst (up 1)) ,(pth 'anr 'anl 'anr))) ,(snd 'anr)))))
		(theorem F lct_recordsLow ((A K H N class))
			#"((pNat A /\ pNat K) /\ (pNat H /\ pNat N)) /\ (~ paLT u800000000000 (pAdd A K) /\ ~ paLT (pAdd A K) (pAdd H N)) -> ~ paLT u800000000000 (pAdd H N) /\ ~ paLT u800000000000 N"
			(proof (by lia :cert (((1 1) (0 1)) ((1 1) (0 1))))))
		(theorem F lct_wordUnder ((A K class)) #"(pNat A /\ pNat K) /\ ~ paLT u800000000000 (pAdd A K) -> pNat A /\ paLT A word_mod64" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lct_arenaUnder ((A K class)) #"(pNat A /\ pNat K) /\ ~ paLT u800000000000 (pAdd A K) -> pNat A /\ paLT (pAdd A u10000) word_mod64" (proof (by lia :cert (#false ((0 1))))))

		# --The room that `compile` gets is what the baseline asks for
		(theorem F lct_needSame ((N Z class)) "lct_need N Z -> blt_need N Z" 'Lid)
		(define sum (λ (j) (str "pAdd (pAdd (pAdd (pAdd blc_size_arena (lct_partOf " j " u8 u8)) (lct_partOf " j " blc_branch_share blc_branch_slack)) "
			"(lct_partOf " j " blc_change_share_large blc_change_slack)) (lct_partOf " j " blc_out_share_large blc_out_slack)")))
		(theorem F lct_needFull ((J Z class)) (str #"pNat J /\ Z = " (sum "J") #" -> pNat Z /\ paLT mz Z") (proof (by lia :cert (#false ((0 -1))))))
		(theorem F lct_needNat ((N Z class) (bound j k set)) #"lct_need N Z -> pNat Z /\ paLT mz Z"
			(uses '(j) 'Lid (uses '(k) (fst 'anr) `(Lsyl lct_needFull (iand ,(pth 'anr 'anl 'anl) ,(snd (at 2 1)))))))
		(theorem F lct_needC ((N Z Y class)) "Z = Y -> (blt_need N Z <-> blt_need N Y)" (proof (by congr)))
		(theorem F lct_roomFits ((N class) (k set) (bound z set)) #"pNat k /\ lct_need N k -> E. z ((pNat z /\ blt_need N z) /\ ~ paLT k z)"
			`(!! xPut z ,V (iand (iand (mpbird (Lsyl bNatCong anr) ,(fst (up 1))) (mpbird (Lsyl lct_needC anr) (Lsyl lct_needSame ,(snd (up 1))))) (mpbird (noteqd (Lsyl ordLtCongR anr)) (Lsyl ordIrrefl ,(fst (up 1)))))))

		# --`lct_well` is `lct_on` of the claim
		(define well "(lct_well P L F)")
		(define on "(lct_on (yb_step P L) (lct_keeps F))")
		(theorem F pub lct_toWell ((P L F I M G B N class)) (str "blp_ok P L " on " I M G B N -> blp_ok P L " well " I M G B N") 'Lid)
		(theorem F pub lct_fromWell ((P L F I M G N class) (b set) (hM "xSet M") (hG "xSet G")) (str "blp_ok P L " well " I M G b N -> cgr_ok P L " on " I M G b") '(lct_okUn hM hG))

		# --The ELF
		(define has #"(yb_layout P L /\ blb_has P)")
		(define texts #"(bytes_seq F (x_len F) /\ bytes_seq X Q)")
		(define front (str "((" has #" /\ " texts #") /\ lct_open b (io_cat F X) mz)"))
		(theorem F lct_written ((P L F X Q M A K V class) (b set) (bound o u n h i a o1 n1 c d set) (hA "xSet A"))
			(str front #" /\ ((pNat A /\ paLT (pAdd A u10000) word_mod64) /\ (lct_good X V /\ x_seq V)) -> blt_done P L " well " M A K V mz b")
			`(!! iald o (exp (Lsyl lct_toWell (Lsyl (!! lct_compiled u n ,V hA)
				(iand (iand
						(iand ,(pth (up 1) 'anl 'anl 'anl) (iand (La1i (ax_mp tru (!! lct_keepsQuiet h i a o1 n1)))
							(Lsyl (!! lct_keepsEnds h i a o1 n1 c d) (iand ,(pth (up 1) 'anl 'anl 'anr) ,(pth (up 1) 'anr 'anr 'anl)))))
						(iand ,(pth (up 1) 'anr 'anl) ,(pth (up 1) 'anr 'anr 'anr)))
					(iand ,(fst 'anr) ,(pth (up 1) 'anl 'anr))))))))

		# --From `compile` on
		(define given "blt_given p l m a i n k w mz")
		(define (goes m . xs) (str "cgr_ok p l (lct_on (yb_step p l) (lct_keeps F)) " m " " (apply words xs) " b"))
		(define front-in #"(((yb_layout p l /\ blb_has p) /\ (bytes_seq F (x_len F) /\ bytes_seq X Q)) /\ lct_open b (io_cat F X) mz)")
		(theorem F lct_baselineAt ((F class) (bound p l m a i n k w b r s set)) (str "lct_baseline F -> " given " -> E. r E. s blt_translates p l (lct_well p l F) m a i n k w r s mz b")
			(all-of '(p l m a i n k w b) 'Lid))
		(theorem F lct_goodOpen ((X O class) (bound p set)) #"lct_good X O -> E. p (lm_text X p /\ refines (elf_regTraces O) (lm_linux (lm_limited lp_table lp_operations p)))" 'Lid)
		(theorem F lct_compileOk ((F X Q class) (bound p l m a i n k w b e r s v g h t x y o u c d j q z set))
			(str front-in #" /\ (lct_baseline F /\ ((lm_text X e /\ lpg_program w e) /\ ((pNat a /\ paLT (pAdd a u10000) word_mod64) /\ " given "))) -> " (goes "bln_compile m" "a" "i" "n" "k"))
			(uses '(r s) `(Lmpd ,(pth 'anr 'anr 'anr 'anr) (Lsyl (!! lct_baselineAt p l m a i n k w b r s) ,(pth 'anr 'anl)))
				(uses '(v) `(Lsyl (!! blt_textOf v e) (iand (iand ,(pth (up 1) 'anr 'anr 'anl 'anl) (Lsyl lpg_refines ,(pth (up 1) 'anr 'anr 'anl 'anr))) anr))
					(note (uses '(g) `(Lsyl (!! lct_goodOpen g) ,(fst 'anr)) `(Lsyl (!! lct_elfSeq h s t x y n r u) ,(snd 'anr)))
						`(Lsyl (lct_fromWell ,V ,(words-set (list V V V V)))
							(Lmpd (Lsyl (!! lct_written o u c h t x y d j q ,V) (iand ,(pth (up 3) 'anl) (iand ,(pth (up 3) 'anr 'anr 'anr 'anl) (iand ,(fst (at 2 1)) anr)))) ,(snd (at 2 1))))))))

		# --`text-is-read`
		(def F local lct_meant ((X class) (w set) (dummy e set)) wff #"E. e (lm_text X e /\ lpg_program w e)")
		(theorem F lct_meantOpen ((X class) (w set) (bound e set)) #"lct_meant X w -> E. e (lm_text X e /\ lpg_program w e)" 'Lid)
		(theorem F lct_readOpen ((M A K X H N class) (bound w set))
			#"lct_read M A K X H N -> E. w ((lct_meant X w /\ blv_validLisp w) /\ (blv_records M H N (blv_lisp w) /\ (pNat H /\ ~ paLT (pAdd A K) (pAdd H N))))" 'Lid)
		(define compiles #"((lct_need T z /\ (linux_amd64_mmapRel M z a m /\ ~ linux_amd64_error a)) -> cgr_ok P L (lct_on (yb_step P L) K) bln_compile m (sxd_from1 (cgr_w a (cgr_w I (cgr_w T (cgr_w z mz))))) b)")
		(theorem F lct_compilesIs ((P L K M I T class) (b set) (bound z m a set)) (str "lct_compiles P L K M I T b <-> A. z A. m A. a " compiles) 'Lbiid)
		(theorem F pub lct_textRead ((F X Q class) (bound p l m a k i n w b e z m1 a1 w1 r s v g h t x y o u c d j q set))
			(str front-in #" /\ (lct_baseline F /\ (((pNat a /\ pNat k) /\ ~ paLT u800000000000 (pAdd a k)) /\ lct_read m a k X i n)) -> " (goes "bln_text_is_read m" "a" "i" "n"))
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (has (λ (d) (g d 'anl 'anl 'anl))) (arena (λ (d) (g d 'anr 'anr 'anl)))
					(read (λ (d . path) (apply pth (cons (at d 1) path)))) (records (λ (d) (read d 'anr 'anl))) (nat-i (λ (d) (read d 'anr 'anr 'anl)))
					(full (λ (d side) (pth (at d 3) side))) (nat-n (λ (d) `(Lsyl bytes_nat ,(full d 'anl)))) (low (λ (d side) (pth (at d 4) side)))
					(maps (snd (at 7 5))) (nat-z (fst (at 7 6)))
					(room `(iand (iand (iand (iand ,(nat-i 7) ,(nat-n 7)) ,(low 7 'anl)) (Lsyl lct_mapArea (iand ,maps ,nat-z)))
						(iand (Lsyl (!! lct_farNew h t x y q) (iand (iand ,maps ,nat-z) (iand (iand ,(nat-i 7) ,(full 7 'anl)) (iand ,(snd (at 7 6)) ,(full 7 'anr)))))
							(Lsyl (!! lct_roomFits x) (iand ,nat-z ,(fst (at 7 5)))))))
					(kept `(Lsyl (!! lct_recordsKeep o) (iand (Lsyl lct_slicePast (iand ,maps (iand ,(nat-i 7) ,(full 7 'anl)))) ,(records 7))))
					(given `(iand (iand (iand ,(has 7) (La1i pZeroNat)) ,room) (iand ,kept (iand ,(read 7 'anl 'anr) (Lsyl lcc_programMade ,(snd (at 7 2)))))))
					(compiled `(Lsyl (!! lct_compileOk p l m1 a1 i n z w b e r s v g h t x y o u c d j q k)
						(iand ,(g 7 'anl) (iand ,(g 7 'anr 'anl) (iand ,(at 7 2) (iand (Lsyl lct_arenaUnder (iand (iand ,(fst 'anr) ,nat-z) ,(snd 'anr))) ,given)))))))
				(uses '(w) `(Lsyl (!! lct_readOpen w) ,(pth 'anr 'anr 'anr)) (uses '(e) `(Lsyl (!! lct_meantOpen e) ,(pth 'anr 'anl 'anl))
					(note `(Lsyl (!! lct_recordsFull o g h s y c u v t r x j d z q m1 a1 w1) ,(records 2))
						(note `(Lsyl lct_recordsLow (iand (iand ,(fst (arena 3)) (iand ,(nat-i 3) (Lsyl bytes_nat ,(pth 'anr 'anl)))) (iand ,(snd (arena 3)) ,(read 3 'anr 'anr 'anr))))
							`(Lsyl (!! lct_needed j r z s m1 h t ,V ,V ,V ,V)
								(iand (iand (iand ,(has 4) (La1i (ax_mp tru (!! lct_keepsQuiet h t x y q)))) ,(g 4 'anl 'anr))
									(iand (iand (iand (Lsyl obl_ltBits (Lsyl lct_wordUnder ,(arena 4))) (Lsyl obl_ltBits (Lsyl lct_wordUnder (iand (iand ,(nat-i 4) ,(nat-n 4)) ,(low 4 'anl)))))
											(iand ,(nat-n 4) ,(low 4 'anr)))
										(Lsyl (bi2i (!! lct_compilesIs z m1 a1)) (!! iald z (!! iald m1 (!! iald a1 (exp
											,(note `(Lsyl (!! lct_needNat x y) ,(fst 'anr)) (note `(Lsyl lct_mapped ,(snd (at 2 1))) compiled))))))))))))))))
	))
