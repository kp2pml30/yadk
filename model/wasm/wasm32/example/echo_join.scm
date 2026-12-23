(define-library (model wasm wasm32 example echo_join)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-equal w32ex-transport)
		(only (model wasm wasm32 example hi_program) hi-lt hi-bits)
		(prefix (only (model wasm wasm32 example echo_memory) F) echo_memory:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo_join"))
		(import-unit F echo_memory:F)
		(define F (congr-lemmas F '((bytes_slice 3 #f) (wp1_word 3 #t) (wp1_iovec 6 #t)
			(wp1_chunk 6 #t) (wp1_event 6 #t) (wp1_join 7 #t) (wp1_success 6 #t))))
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define eight (w32ex-nset 8))
		(define zero (w32ex-refl 'mz))
		(define unit (w32ex-refl 'u1))
		(define (closed wits leaf) `(ax_mp tru ,(w32ex-puts wits leaf)))
		(define (given x) `(La1i ,x))
		(define (sym x) `(opsSym ,x))
		(define (trans e f) `(mEqTrd ,e ,f))

		(theorem F echoj_iovec ((B class) (bs #"xSet B") (ptr #"wp1_word B mz u8") (len #"wp1_word B u4 u1"))
			#"wp1_iovec B B mz mz u8 u1"
			(let* ((m (w32ex-at 2 1)) (q (w32ex-at 2 2))
					(plus4 (trans `(Lsyl Taddeq1 ,q) `(Dadd01 (La1i ,(lia-nat 4))))))
				(closed `((m bs) (q ,z))
					(w32ex-ands `(orld ,m)
						(trans q (given `(Teqcom (Teqtr (Taddeq2 (pMul0 ,(lia-nat 8))) (pAdd0 pZeroNat)))))
						(w32ex-transport 'congr_wp1_word 'ptr m q (w32ex-refl 'u8))
						(w32ex-transport 'congr_wp1_word 'len m plus4 unit)))))

		# One cursor edge visits the actual descriptor and scatters or gathers one byte.
		(theorem F echoj_edge ((D B W C class) (bs #"xSet B") (cs #"xSet C")
				(ws #"seq_of W u1 seq_octets") (iv #"wp1_iovec B B mz mz u8 u1")
				(ch #"wp1_chunk D B u8 u1 W C"))
			#"pr (wp1_cursor mz mz B) (wp1_cursor u1 u1 C) e. wp1_chunks D B mz W"
			(let* ((at (lambda (i) (w32ex-at 8 i)))
					(s (at 1)) (t (at 2)) (j (at 3)) (u (at 4)) (c (at 5)) (a (at 6)) (l (at 7)) (m (at 8))
					(src (w32ex-pairs z z 'bs)) (dst (w32ex-pairs one one 'cs))
					(v (trans (w32ex-equal 'congr_bytes_slice (w32ex-refl 'W) u l) (given '(ws_takeAll ws))))
					(add (trans `(Lsyl Taddeq1 ,u) (trans `(Lsyl Taddeq2 ,l) `(Dadd01 (La1i ,(lia-nat 1)))))))
				`(!! xRelI s t ,src ,dst
					,(closed `((s ,src) (t ,dst))
						`(iand (iand ,(w32ex-at 2 1) ,(w32ex-at 2 2))
							,(w32ex-puts `((j ,z) (u ,z) (c bs) (a ,eight) (l ,one) (m cs))
								(w32ex-ands
									(trans s (sym (w32ex-pairEq j u c)))
									`(mpbird (Lsyl bNatCong ,j) (La1i pZeroNat))
									`(mpbird (Lsyl bNatCong ,u) (La1i pZeroNat))
									(w32ex-transport 'congr_wp1_iovec 'iv (w32ex-refl 'B) c zero j a l)
									(w32ex-transport 'congr_wp1_chunk 'ch (w32ex-refl 'D) c a l v m)
									(trans t (sym (w32ex-pairEq (trans `(Lsyl Tsuceq ,j) (given '(Teqcom Tb10))) add m))))))))))

		# The zero fold ends at v =s s; foldSucc needs a distinct name for v.
		(theorem F echoj_fold ((B C R class) (bound s t e v k set)
				(edge #"pr (wp1_cursor mz mz B) (wp1_cursor u1 u1 C) e. R"))
			#"s = wp1_cursor mz mz B /\ t = wp1_cursor u1 u1 C /\ zEmpty e /\ v =s s /\ zSucc e k -> s = wp1_cursor mz mz B /\ t = wp1_cursor u1 u1 C /\ k = u1 /\ finiteNat k /\ foldVal s R k t"
			(let* ((s 'an4l) (t 'an3lr) (e 'anllr) (v 'anlr) (k 'anr)
					(v-src (trans `(Lsyl (bi2i mSetEq) ,v) s))
					(edge `(Lsyl (bi2i xEdge) @ sylc xElL ,(sym (w32ex-pairEq v-src t)) (La1i edge)))
					(base `(mpbird (Lsyl foldR ,v) (Lsyl foldZero ,e))))
				(w32ex-ands s t
					(trans `(Lsyl mSuccBridge ,k) (trans `(Lsyl Tsuceq (Lsyl mZeroBridge ,e)) (given '(Teqcom Tb10))))
					`(sylc finiteStep (Lsyl finiteZero ,e) ,k)
					`(Lmpd ,edge (sylc foldSucc ,base ,k)))))

		(theorem F echoj_join ((D B W C class) (bs #"seq_of B u10000 seq_octets")
				(ws #"seq_of W u1 seq_octets") (cs #"seq_of C u10000 seq_octets")
				(iv #"wp1_iovec B B mz mz u8 u1") (ch #"wp1_chunk D B u8 u1 W C"))
			#"wp1_join D B mz u1 W u1 C"
			(let ((src (w32ex-pairs z z '(ws_seqSet bs))) (dst (w32ex-pairs one one '(ws_seqSet cs))))
				`(iani (iani (mpbir seq_bytes ws) (mpbir seq_bytes (mpbir (seq_lenCong (ws_lenOf bs)) cs)))
					,(closed `((s ,src) (t ,dst))
						'(!! opsUseZero e @ !! opsUse v
							(La1i (! ax_6 v s)) @ Lmpd (La1i (! successorExists e k)) @ !! eximd k @ exp @
							Lsyl (!! echoj_fold s t e v k (echoj_edge (ws_seqSet bs) (ws_seqSet cs) ws iv ch)) @
							iand (iand (iand (iand (Lsyl anlr (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))) anllr) anlr) anr)))))
		(theorem F echoj_eofPayload () #"seq_of (bytes_slice echo_before u8 u1) u1 seq_octets"
			`(seq_sliceSeq echo_beforeSeq ,(lia-nat 8) ,(lia-nat 1)
				(orr (mpbir (word_ltCongL ,(lia-add 8 1)) ,(hi-lt 9 65536)))))
		(theorem F echoj_eofScatter () #"echo_before = seq_write echo_before u8 (bytes_slice echo_before u8 u1) u1"
			`(Teqcom (seq_writeSelf echo_beforeSeq ,(lia-nat 8) ,(lia-nat 1) ,(lia-nat 65527)
				(Teqtr (Taddeq1 ,(lia-add 8 1)) ,(lia-add 9 65527)))))
		(define (join-read payload after written)
			`(echoj_join echo_beforeSeq ,payload ,after
				(echoj_iovec (ws_seqSet echo_beforeSeq) echo_pointer echo_length)
				(iani (iani (orr echo_buffer) (mpbir seq_bytes ,payload)) (orl (iani mEqId ,written)))))
		(theorem F echoj_readJoin () #"wp1_join mz echo_before mz u1 echo_byte u1 echo_scatter"
			(join-read 'echo_byteSeq 'echo_scatterSeq 'mEqId))
		(theorem F echoj_eofJoin () #"wp1_join mz echo_before mz u1 (bytes_slice echo_before u8 u1) u1 echo_before"
			(join-read 'echoj_eofPayload 'echo_beforeSeq 'echoj_eofScatter))
		(theorem F echoj_writeJoin () #"wp1_join u1 echo_full mz u1 echo_byte u1 echo_full"
			'(echoj_join echo_fullSeq echo_byteSeq echo_fullSeq
				(echoj_iovec (ws_seqSet echo_fullSeq) echo_fullPointer echo_fullLength)
				(iani (iani (orr echo_fullBuffer) (mpbir seq_bytes echo_byteSeq))
					(orr (iani (iani mEqId (Teqcom echo_payload)) mEqId)))))

		(theorem F echoj_count () #"linux_amd64_count u1 u1"
			`(iani ,(lia-nat 1) (ordIrrefl ,(lia-nat 1))))
		(theorem F echoj_zeroCount () #"linux_amd64_count u1 mz"
			`(iani pZeroNat (ordZeroLeast ,(lia-nat 1))))
		(theorem F echoj_room () #"~ paLT word_mod64 (pAdd u1 u1000)"
			`(mt (mpi (mpbir (word_ltCongL ,(lia-add 1 4096)) ,(hi-lt 4097 18446744073709551616))
				(ordTrans word_mod64Nat)) (ordIrrefl word_mod64Nat)))
		(define (result count) `(iani (iani hi_one64 echoj_room) (orl ,count)))
		(theorem F echoj_readEvent () #"wp1_event mz mz echo_byte u1 u1 (linux_amd64_readEvent mz u1 u1 echo_byte)"
			`(iani ,(result 'echoj_count) (orl (iani mEqId (orl (iani echoj_count
				(ax_mp tru ,(w32ex-pairEq zero zero unit unit (given '(Teqcom (ws_takeAll echo_byteSeq)))))))))))
		(theorem F echoj_eofEvent () #"wp1_event mz mz (bytes_slice echo_before u8 u1) u1 mz (linux_amd64_readEvent mz u1 mz mz)"
			`(iani ,(result 'echoj_zeroCount) (orl (iani mEqId (orl (iani echoj_zeroCount
				(ax_mp tru ,(w32ex-pairEq zero zero unit zero (given '(Teqcom ws_takeZero))))))))))
		(theorem F echoj_writeEvent () #"wp1_event u1 u1 echo_byte u1 u1 (linux_amd64_writeEvent u1 echo_byte u1)"
			`(iani ,(result 'echoj_count) (orr (iani mEqId mEqId))))

		(define (success count fits r)
			`(iani (iani (iani (iani ,count ,(hi-bits r)) ,fits) mEqId) mEqId))
		(theorem F echoj_readSuccess () #"wp1_success echo_scatter u10 u1 u1 echo_full (wp1_return mz)"
			(success 'echoj_count 'echo_scatterFits 1))
		(theorem F echoj_eofSuccess () #"wp1_success echo_before u10 u1 mz echo_empty (wp1_return mz)"
			(success 'echoj_zeroCount 'echo_beforeFits 0))
		(theorem F echoj_writeSuccess () #"wp1_success echo_full u10 u1 u1 echo_after (wp1_return mz)"
			(success 'echoj_count 'echo_fullFits 1))

		# Join first, then store the successful count, keeping the Linux event separate.
		(define (transfer d f b t e ws rs cs event join success)
			(let ((w (w32ex-at 4 1)) (n (w32ex-at 4 2)) (r (w32ex-at 4 3)) (c (w32ex-at 4 4)))
				(closed `((w (ws_seqSet ,ws)) (n ,one) (r ,rs) (c (ws_seqSet ,cs)))
					`(iand ,(w32ex-transport 'congr_wp1_event event d f w n r e)
						(orld (iand
							(orld ,(w32ex-transport 'congr_wp1_join join d b zero unit w n c))
							(orld ,(w32ex-transport 'congr_wp1_success success c (w32ex-refl 'u10) n r t
								(w32ex-refl '(wp1_return mz))))))))))
		(theorem F pub echo_readTransfer () #"wp1_transfer mz mz echo_before mz u1 u10 echo_full (linux_amd64_readEvent mz u1 u1 echo_byte) (wp1_return mz)"
			(with-dummies (aux1)
				(transfer zero zero (w32ex-refl 'echo_before) (w32ex-refl 'echo_full)
					(w32ex-refl '(linux_amd64_readEvent mz u1 u1 echo_byte))
					'echo_byteSeq one 'echo_scatterSeq 'echoj_readEvent 'echoj_readJoin 'echoj_readSuccess)))
		(theorem F pub echo_eofTransfer () #"wp1_transfer mz mz echo_before mz u1 u10 echo_empty (linux_amd64_readEvent mz u1 mz mz) (wp1_return mz)"
			(with-dummies (aux1)
				(transfer zero zero (w32ex-refl 'echo_before) (w32ex-refl 'echo_empty)
					(w32ex-refl '(linux_amd64_readEvent mz u1 mz mz))
					'echoj_eofPayload z 'echo_beforeSeq 'echoj_eofEvent 'echoj_eofJoin 'echoj_eofSuccess)))
		(theorem F pub echo_writeTransfer () #"wp1_transfer u1 u1 echo_full mz u1 u10 echo_after (linux_amd64_writeEvent u1 echo_byte u1) (wp1_return mz)"
			(with-dummies (aux1)
				(transfer unit unit (w32ex-refl 'echo_full) (w32ex-refl 'echo_after)
					(w32ex-refl '(linux_amd64_writeEvent u1 echo_byte u1))
					'echo_byteSeq one 'echo_fullSeq 'echoj_writeEvent 'echoj_writeJoin 'echoj_writeSuccess)))
	))
