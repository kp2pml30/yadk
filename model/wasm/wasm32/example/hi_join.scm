(define-library (model wasm wasm32 example hi_join)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl)
		(only (model wasm wasm32 example hi_program) hi-lt hi-bits)
		(prefix (only (model wasm wasm32 example hi_memory) F) hi_memory:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_join"))
		(import-unit F hi_memory:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define three (w32ex-nset 3))
		(define before '(ws_seqSet hi_beforeSeq))
		(define text '(ws_seqSet hi_textSeq))
		(define src (w32ex-pairs z z before))
		(define dst (w32ex-pairs one three before))
		(define (closed wits leaf) `(ax_mp tru ,(w32ex-puts wits leaf)))
		(define (given x) `(La1i ,x))
		(define (sym x) `(opsSym ,x))
		(define (trans e f) `(mEqTrd ,e ,f))
		(define (nat n) (given (lia-nat n)))

		(theorem F hij_pow64 () #"pow2 u40 = word_mod64"
			`(Teqtr (word_powAdd ,(lia-nat 2) ,(lia-nat 32) ,(lia-nat 32))
				(Teqtr (Tmuleq1 w32ex_pow32) (Teqtr (Tmuleq2 w32ex_pow32) ,(lia-mul 4294967296 4294967296)))))
		(define (bits64 n)
			`(iani (iani (iani ,(lia-nat 64) ,(hi-lt 0 64)) (ordIrrefl ,(lia-nat 64)))
				(iani ,(lia-nat n) (mpbir (ordLtCongR hij_pow64) ,(hi-lt n 18446744073709551616)))))
		(theorem F pub hi_three64 () #"yb_bits u40 (Tb1 u1)" (bits64 3))
		(theorem F pub hi_one64 () #"yb_bits u40 u1" (bits64 1))
		(theorem F pub hi_zero64 () #"yb_bits u40 mz" (bits64 0))

		(theorem F hij_wordAt ((A B P Q V class))
			#"A = B /\ P = Q -> (wp1_word A P V <-> wp1_word B Q V)" (proof (by congr)))
		(theorem F hij_addEq ((A B C D class)) #"A = B /\ C = D -> pAdd A C = pAdd B D"
			'(mEqTrd (Lsyl Taddeq1 anl) (Lsyl Taddeq2 anr)))
		(theorem F hij_iovec () #"wp1_iovec hi_before hi_before mz mz u8 (Tb1 u1)"
			(let ((m (w32ex-at 2 1)) (q (w32ex-at 2 2)))
				(closed `((m ,before) (q ,z))
					(w32ex-ands `(orld ,m)
						(trans q (given `(Teqcom (Teqtr (Taddeq2 (pMul0 ,(lia-nat 8))) (pAdd0 pZeroNat)))))
						`(mpbird (Lsyl hij_wordAt (iand ,m ,q)) (La1i hi_pointer))
						`(mpbird (Lsyl hij_wordAt (iand ,m
							(mEqTrd (Lsyl Taddeq1 ,q) (Dadd01 ,(nat 4))))) (La1i hi_length))))))

		(theorem F hij_sliceEq ((A B P Q K L class))
			#"A = B /\ (P = Q /\ K = L) -> bytes_slice A P K = bytes_slice B Q L" (proof (by congr)))
		(theorem F hij_iovecEq ((C J A L class))
			#"C = hi_before /\ J = mz /\ A = u8 /\ L = (Tb1 u1) -> (wp1_iovec hi_before C mz J A L <-> wp1_iovec hi_before hi_before mz mz u8 (Tb1 u1))"
			(proof (by congr)))
		(theorem F hij_bufferEq ((C A L class))
			#"C = hi_before /\ A = u8 /\ L = (Tb1 u1) -> (w32_fits C A L <-> w32_fits hi_before u8 (Tb1 u1))"
			(proof (by congr)))
		(theorem F hij_fullBytes ((V K class))
			#"V = hi_text /\ K = (Tb1 u1) -> (bytes_seq V K <-> bytes_seq hi_text (Tb1 u1))"
			'(bitrd (La1i seq_bytes)
				(bitrd (Lsyl seq_ofCong anl) (bitrd (Lsyl seq_lenCong anr) (La1i (bicom seq_bytes))))))
		(theorem F hij_textSlice () #"bytes_slice hi_text mz (Tb1 u1) = hi_text" '(ws_takeAll hi_textSeq))

		# Instantiate the relation with one real descriptor and its gathered payload.
		(theorem F hij_edge () #"pr (wp1_cursor mz mz hi_before) (wp1_cursor u1 (Tb1 u1) hi_before) e. wp1_chunks u1 hi_before mz hi_text"
			(let* ((at (lambda (i) (w32ex-at 8 i)))
					(s (at 1)) (t (at 2)) (j (at 3)) (u (at 4)) (c (at 5)) (a (at 6)) (l (at 7)) (m (at 8))
					(v (trans `(Lsyl hij_sliceEq (iand ,(w32ex-refl 'hi_text) (iand ,u ,l))) (given 'hij_textSlice)))
					(guest (trans `(Lsyl hij_sliceEq (iand ,c (iand ,a ,l))) (given 'hi_payload)))
					(add (trans `(Lsyl hij_addEq (iand ,u ,l)) `(Dadd01 ,(nat 3)))))
				`(!! xRelI s t ,src ,dst
					,(closed `((s ,src) (t ,dst))
						`(iand (iand ,(w32ex-at 2 1) ,(w32ex-at 2 2))
							,(w32ex-puts `((j ,z) (u ,z) (c ,before) (a ,(w32ex-nset 8)) (l ,three) (m ,before))
								(w32ex-ands
								(trans s (sym (w32ex-pairEq j u c)))
								`(mpbird (Lsyl bNatCong ,j) ,(nat 0))
								`(mpbird (Lsyl bNatCong ,u) ,(nat 0))
								`(mpbird (Lsyl hij_iovecEq ,(w32ex-ands c j a l)) (La1i hij_iovec))
								`(iand (iand (orrd (mpbird (Lsyl hij_bufferEq ,(w32ex-ands c a l)) (La1i hi_buffer)))
									(mpbird (Lsyl hij_fullBytes (iand ,v ,l)) (La1i (mpbir seq_bytes hi_textSeq))))
									(orrd (iand (iand ,(w32ex-refl 'u1) ,(trans v (sym guest))) ,(trans m (sym c)))))
								(trans t (sym (w32ex-pairEq (trans `(Lsyl Tsuceq ,j) (given '(Teqcom Tb10))) add m))))))))))

		# The zero fold ends at v =s s; foldSucc needs a distinct name for v.
		(theorem F hij_fold ((bound s t e v k set))
			#"s = wp1_cursor mz mz hi_before /\ t = wp1_cursor u1 (Tb1 u1) hi_before /\ zEmpty e /\ v =s s /\ zSucc e k -> s = wp1_cursor mz mz hi_before /\ t = wp1_cursor u1 (Tb1 u1) hi_before /\ k = u1 /\ finiteNat k /\ foldVal s (wp1_chunks u1 hi_before mz hi_text) k t"
			(let* ((s 'an4l) (t 'an3lr) (e 'anllr) (v 'anlr) (k 'anr)
					(v-src (trans `(Lsyl (bi2i mSetEq) ,v) s))
					(edge `(Lsyl (bi2i xEdge) @ sylc xElL ,(sym (w32ex-pairEq v-src t)) (La1i hij_edge)))
					(base `(mpbird (Lsyl foldR ,v) (Lsyl foldZero ,e))))
				(w32ex-ands s t
					(trans `(Lsyl mSuccBridge ,k) (trans `(Lsyl Tsuceq (Lsyl mZeroBridge ,e)) (given '(Teqcom Tb10))))
					`(sylc finiteStep (Lsyl finiteZero ,e) ,k)
					`(Lmpd ,edge (sylc foldSucc ,base ,k)))))
		(theorem F pub hi_join () #"wp1_join u1 hi_before mz u1 hi_text (Tb1 u1) hi_before"
			`(iani (iani (mpbir seq_bytes hi_textSeq)
				(mpbir seq_bytes (mpbir (seq_lenCong (ws_lenOf hi_beforeSeq)) hi_beforeSeq)))
				,(closed `((s ,src) (t ,dst))
					'(!! opsUseZero e @ !! opsUse v
						(La1i (! ax_6 v s)) @ Lmpd (La1i (! successorExists e k)) @ !! eximd k @ exp @
						Lsyl (!! hij_fold s t e v k) @ iand (iand (iand (iand (Lsyl anlr (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))) anllr) anlr) anr))))

		(theorem F hij_count () #"linux_amd64_count (Tb1 u1) (Tb1 u1)"
			`(iani ,(lia-nat 3) (ordIrrefl ,(lia-nat 3))))
		(theorem F hij_event () #"wp1_event u1 u1 hi_text (Tb1 u1) (Tb1 u1) hi_write"
			(let ((room `(mt (mpi
				(mpbir (word_ltCongL ,(lia-add 3 4096)) ,(hi-lt 4099 18446744073709551616)) (ordTrans word_mod64Nat))
					(ordIrrefl word_mod64Nat))))
				`(iani (iani (iani hi_three64 ,room) hij_count)
					(orr (iani mEqId mEqId)))))
		(theorem F hij_success () #"wp1_success hi_before u10 (Tb1 u1) (Tb1 u1) hi_after (wp1_return mz)"
			`(iani (iani (iani (iani hij_count ,(hi-bits 3)) hi_countFits) mEqId) mEqId))
		(theorem F hij_eventEq ((W N R L class))
			#"W = hi_text /\ N = (Tb1 u1) /\ R = (Tb1 u1) /\ L = hi_write -> (wp1_event u1 u1 W N R L <-> wp1_event u1 u1 hi_text (Tb1 u1) (Tb1 u1) hi_write)"
			(proof (by congr)))
		(theorem F hij_joinEq ((W N C class))
			#"W = hi_text /\ N = (Tb1 u1) /\ C = hi_before -> (wp1_join u1 hi_before mz u1 W N C <-> wp1_join u1 hi_before mz u1 hi_text (Tb1 u1) hi_before)"
			(proof (by congr)))
		(theorem F hij_successEq ((C N R class))
			#"C = hi_before /\ N = (Tb1 u1) /\ R = (Tb1 u1) -> (wp1_success C u10 N R hi_after (wp1_return mz) <-> wp1_success hi_before u10 (Tb1 u1) (Tb1 u1) hi_after (wp1_return mz))"
			(proof (by congr)))
		(theorem F pub hi_transfer () #"wp1_transfer u1 u1 hi_before mz u1 u10 hi_after hi_write (wp1_return mz)"
			(let ((w (w32ex-at 5 1)) (n (w32ex-at 5 2)) (r (w32ex-at 5 3)) (c (w32ex-at 5 4)))
				(with-dummies (aux1)
					(closed `((w ,text) (n ,three) (r ,three) (c ,before) (l ,(w32ex-pairs one one text three)))
						`(iand (mpbird (Lsyl hij_eventEq ,(w32ex-ands w n r 'anr)) (La1i hij_event))
							(orld (iand
								(orld (mpbird (Lsyl hij_joinEq ,(w32ex-ands w n c)) (La1i hi_join)))
								(orld (iand (mpbird (Lsyl hij_successEq ,(w32ex-ands c n r)) (La1i hij_success)) (opsSym anr))))))))))
	))
