# `sink-finish`, the end of the last item: the ELF isn't too long, its 2 lengths are written, and the run goes on at `compiled` with the whole ELF in the output
(define-library (backend baseline proof sinkfinish)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps needs below-word)
		(prefix (only (backend baseline proof whole) F) backend/baseline/proof/whole:)
		(prefix (only (backend baseline proof elfwhole) F) backend/baseline/proof/elfwhole:))
	(export F finish-steps)
	(begin
		(define F (unit "backend/baseline/proof/sinkfinish"))
		(import-unit F backend/baseline/proof/whole:F)
		(import-unit F backend/baseline/proof/elfwhole:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define arena (offset "blc_size_arena"))
		(define most (offset "blc_most"))
		(define first (field "elf_code-size"))
		(define then (field "elf_code-size-too"))
		(define past (field "elf_code-align"))
		(define t1 (number-text first)) (define t2 (number-text then)) (define t3 (number-text past))

		(define finish-items
			(list (list 'below 'Iv most) (list 'base 'O past) '(load A "pos" Pv) '(load A "out" (at O 0)) (list 'apart 'A 0 arena 'O 0 past)
				'(fact (sub Pv (at O 0)) Iv #"(pAdd Iv O = Pv /\ (yb_bits u40 Pv /\ yb_bits u40 Iv))") (list 'fact (list 'ltu 'Iv most) 'yes (str "paLT Iv " (number-text most)))))
		(define finish-way
			(list "blr_sinkWay" "sink-finish" finish-items '((at A 0)) '() (list 'spans (list 'O first past)) (list (list 'load 'O first 'Iv) (list 'load 'O then 'Iv)) (ok-goal "compiled" '("A"))))
		(define finish-steps (apply way-steps finish-way))
		(define F (apply way (cons F finish-way)))

		# --Where the output is
		(define ordered (str #"(((pNat A /\ pNat B) /\ (pNat C /\ (pNat O /\ pNat S))) /\ ((~ paLT B (pAdd A " (number-text arena) #") /\ ~ paLT C B) /\ (~ paLT O C /\ (~ paLT (pAdd A S) O /\ ~ paLT u800000000000 (pAdd A S)))))"))
		(define head (number-text (offset "blc_head-size")))
		# Project once: unfolding `blt_owed` at every use would exhaust the dummy names in `blr_sinkFinish`.
		(theorem F blr_sinkLong ((V Vf Ls Ad I class)) "blt_owed V Vf Ls Ad mz I -> ~ paLT I blc_head_size" (named (on 'anl 'anr 'anl)))
		(theorem F blr_sinkPlace ((A B C O S I Q class)) (str ordered #" /\ ((pNat I /\ pNat Q) /\ (~ paLT (pAdd A S) (pAdd (pAdd (pAdd O I) Q) u10) /\ ~ paLT I " head #")) -> "
				#"((~ paLT O A /\ ~ paLT (pAdd A S) (pAdd O I)) /\ ~ paLT (pAdd A S) (pAdd O " t3 #")) /\ ~ paLT (pAdd O mz) (pAdd A " (number-text arena) ")")
			(proof (by lia :cert (((((0 1) (1 1) (2 1)) ((5 1))) ((5 1) (6 1))) ((0 1) (1 1) (2 1))))))
		(theorem F blr_sinkTurn ((O I class)) #"pNat O /\ pNat I -> pAdd I O = pAdd O I" (proof (by lia)))
		(theorem F blr_sinkFarPos ((A O class)) (str #"(pNat A /\ pNat O) /\ ~ paLT (pAdd O mz) (pAdd A " (number-text arena) ") -> ~ paLT (pAdd O " t1 ") (pAdd (pAdd A blf_pos) u8)") (proof (by lia :cert ((0 1)))))
		(theorem F blr_sinkFarOut ((A O class)) (str #"(pNat A /\ pNat O) /\ ~ paLT (pAdd O mz) (pAdd A " (number-text arena) ") -> ~ paLT (pAdd O " t1 ") (pAdd (pAdd A blf_out) u8)") (proof (by lia :cert ((0 1)))))
		(theorem F blr_sinkEnds ((A O S class)) (str #"((pNat A /\ (pNat O /\ pNat S)) /\ ~ paLT O A) /\ ~ paLT (pAdd A S) (pAdd O " t3 ") -> ((pNat (pAdd O " t1 #") /\ pNat (pAdd O " t3 #")) /\ (pNat A /\ pNat (pAdd A S))) /\ "
				"(~ paLT (pAdd O " t1 #") A /\ ~ paLT (pAdd A S) (pAdd O " t3 "))") (proof (by lia :cert (#false (((0 1)) ((1 1)))))))

		# --The ELF: nothing waits, so the octets in the output are those of the file, whose header has its length twice
		(theorem F blr_noInHoleIn ((J class) (bound p u set)) "blt_inHole mz J -> ~ blt_inHole mz J" (named '(!! eex p (!! eex u (sylc absurd (La1i lnNot0) anl)))))
		(theorem F blr_noInHole ((J class) (bound p u set)) "T. -> ~ blt_inHole mz J" '(casesd (exp (Lsyl (!! blr_noInHoleIn p u) anr)) (exp anr)))
		(theorem F blr_finalText ((V Vf M O I Ls Ad class) (bound j b p u set)) #"blo_text V M O I mz /\ (blt_owed V Vf Ls Ad mz I /\ I = x_len Vf) -> blo_text Vf M O (x_len Vf) mz"
			(let* ((g (on 'anl 'anl)) (at (on 'anl 'anr)) (nat-j (pth at 'anl 'anl)) (into (λ (p) `(Lsyl (!! eal b) (Lsyl (!! eal j) ,p)))))
				(named `(!! iald j (!! iald b (exp (exp
					(Lmpd (mpbird (Lmpd (iand ,nat-j (La1i (ax_mp tru (!! blr_noInHole p u)))) ,(into (pth g 'anr 'anl 'anl 'anl))) anr)
						(Lmpd (iand (iand ,nat-j (mpbird (Lsyl ordLtCongR ,(pth g 'anr 'anr)) ,(pth at 'anl 'anr))) ,(snd at)) ,(into (pth g 'anl)))))))))))
		(theorem F blr_quadC ((V A B class)) "A = B -> x_elfQuad V A = x_elfQuad V B" (proof (by congr)))
		(theorem F blr_fileLengths ((V J class)) (str "bly_elf V J -> x_seq V /\\ (x_elfQuad V " t1 #" = x_len V /\ x_elfQuad V " t2 " = x_len V)")
			(let* ((file (on 'anl 'anl 'anl)) (segment (pth file 'anr 'anl 'anl)))
				`(iand ,(pth file 'anl 'anl) (iand
					(mEqTrd (opsSym (La1i (ax_mp ,(bkM-add #x78 #x20) blr_quadC))) ,(pth segment 'anr 'anl 'anr))
					(mEqTrd (opsSym (La1i (ax_mp (Teqtr (Taddeq2 ,(bkM-add #x20 8)) ,(bkM-add #x78 #x28)) blr_quadC))) ,(pth segment 'anr 'anr 'anl))))))

		# --What `compiled` is told
		(define (out o) (str "(((pNat " o #" /\ mem_raw_loadRel N (pAdd A blf_out) u8 " o #") /\ mem_raw_loadRel N (pAdd A blf_pos) u8 (pAdd " o #" (x_len V))) /\ bytes_slice N " o " (x_len V) = V)"))
		(theorem F blr_writtenC ((A V N O class) (o set)) (str "o = O -> (" (out "o") " <-> " (out "O") ")") (proof (by congr)))
		(theorem F blr_writtenAt ((M A S V N O class) (bound o set) (hO "xSet O")) (str (out "O") #" /\ blm_same (blm_span A (pAdd A S)) M N -> blt_written M A S V N")
			(named '(iand (!! xPut o hO (mpbird (Lsyl blr_writtenC anr) (Lsyl anl anl))) anr)))
		(theorem F blr_doneAll ((P L R M A S V N class) (b set) (bound o set))
			"blt_done P L R M A S V N b -> A. o (blt_written M A S V o -> blp_ok P L R bln_compiled o (sxd_from1 (cgr_w A mz)) b N)" (named 'Lid))

		# --From the state between 2 items with no hole and nothing that waits, and all octets of the ELF `Vf` written
		(theorem F pub blr_sinkFinish ((P L R E J V Vf M A B C O S G I Q Sr D W Z F Rg Hw Ls Ad Nb Jf N class) (b set) (bound m c d i j o p u x set) (hM "xSet M") (hA "xSet A") (hO "xSet O") (hI "xSet I"))
			(str #"(blm_ready P L M A N /\ (blr_all J V Vf M A B C O S G I Q mz Sr D W Z F Rg Hw Ls Ad Nb mz /\ (I = x_len Vf /\ (bly_elf Vf Jf /\ paLT I blc_most)))) /\ "
				#"(blm_same (blm_span A (pAdd A S)) E M /\ blt_done P L R E A S Vf N b) -> blp_ok P L R bln_sink_finish M (sxd_from1 (cgr_w A mz)) b (pAdd " (number-text finish-steps) " N)")
			(let* ((ready (on 'anl 'anl)) (all (on 'anl 'anr 'anl)) (is (on 'anl 'anr 'anr 'anl)) (elf (on 'anl 'anr 'anr 'anr 'anl)) (less (on 'anl 'anr 'anr 'anr 'anr))
					(core (pth all 'anl 'anl 'anl)) (ground (pth core 'anl)) (order (pth ground 'anl 'anl)) (area (pth ground 'anl 'anr 'anl)) (load-out (pth ground 'anr 'anr 'anr 'anr 'anl))
					(nat (λ (x) `(Lsyl ,x ,order))) (nat-a (nat 'bls_natA)) (nat-o (nat 'bls_natO)) (nat-s (nat 'bls_natS))
					(to (pth core 'anr 'anl 'anl)) (load-pos (pth core 'anr 'anl 'anr)) (nat-i (pth to 'anl 'anr 'anr)) (room (pth core 'anr 'anr 'anl)) (owed (pth all 'anr 'anl 'anl 'anl)) (long `(Lsyl blr_sinkLong ,owed))
					(place `(Lsyl blr_sinkPlace (iand ,order (iand (iand ,nat-i ,(fst room)) (iand ,(snd room) ,long)))))
					(low (pth place 'anl 'anl 'anl)) (far (snd place)) (file `(Lsyl blr_fileLengths ,elf))
					(part (λ (nat-k up) `(Lsyl blk_part (iand ,area (iand (iand ,nat-o ,nat-k) (iand ,low ,up))))))
					# behind the way
					(up1 (λ (p) `(Lsyl ,p anl))) (changed (on 'anr 'anl)) (len-is (λ (p) `(mpbid ,(congr 'congr_mem_raw_loadRel same same same (up1 is)) ,p)))
					(stays (λ (load nat-k from) `(Lmpd ,(up1 load) (Lsyl (!! blr_wordStays x blm_addSet) (iand ,changed (iand (sylc pAddNat ,(up1 nat-a) ,nat-k) (Lsyl blk_clear (orrd (Lsyl ,from (iand (iand ,(up1 nat-a) ,(up1 nat-o)) ,(up1 far)))))))))))
					(whole `(Lsyl (!! blr_lengthsWhole i d c j) (iand
						(iand (iand (iand (iand ,(up1 (fst file)) ,(up1 nat-o)) ,(up1 `(mpbid (noteqd (Lsyl word_ltCongL ,is)) ,long)))
								(iand ,(up1 `(Lsyl (!! blr_finalText j d p u) (iand ,(pth to 'anl 'anl 'anl) (iand ,owed ,is))))
									(mpbid ,(congr 'congr_mem_raw_readable same same (up1 is)) (Lsyl anr (Lsyl (blm_sameArea hO hI) (iand ,changed ,(up1 (part nat-i (pth place 'anl 'anl 'anr)))))))))
							,changed)
						(iand (iand ,(len-is (on 'anr 'anr 'anl)) ,(len-is (on 'anr 'anr 'anr))) ,(up1 (snd file)))))))
				(named `(Lsyl (!! blr_sinkWay_in m hM) (iand ,ready (iand
					(!! iald m (exp (Lmpd
						(Lsyl (!! blr_writtenAt o hO) (iand
							(iand (iand (iand ,(up1 nat-o) ,(stays load-out (n (field "out")) 'blr_sinkFarOut))
								(mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl Taddeq2 ,(up1 is))) ,(stays load-pos (n (field "pos")) 'blr_sinkFarPos))) ,whole)
							(Lsyl blm_sameThen (iand ,(up1 (on 'anr 'anl)) (Lsyl blm_sameLess (iand (Lsyl blm_lessSpan (Lsyl blm_underEnds (Lsyl blr_sinkEnds
								,(up1 `(iand (iand (iand ,nat-a (iand ,nat-o ,nat-s)) ,low) ,(pth place 'anl 'anr)))))) ,changed))))))
						(Lsyl (!! eal m) (Lsyl (!! blr_doneAll m) ,(on 'anl 'anr 'anr))))))
					,(needs finish-items (list
						(cons '(below Iv) `(iand ,nat-i ,less)) (cons '(base O) (part (n past) (pth place 'anl 'anr))) (cons '(load A "pos") load-pos) (cons '(load A "out") load-out) (cons '(apart A) `(orrd ,far))
						(cons '(fact (sub Pv (at O 0))) `(iand (Lsyl blr_sinkTurn (iand ,nat-o ,nat-i)) (iand (Lsyl blm_loadBits ,load-pos) ,(below-word most `(iand ,nat-i ,less)))))
						(cons (list 'fact (list 'ltu 'Iv most)) less)))))))))
))
