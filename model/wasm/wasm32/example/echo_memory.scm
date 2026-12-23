(define-library (model wasm wasm32 example echo_memory)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (model wasm wasm32 example hi_program) hi-lt hi-bits)
		(prefix (only (model wasm wasm32 example echo_program) F) echo_program:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo_memory"))
		(import-unit F echo_program:F)
		(define four (lia-nat 4))
		(define eight (lia-nat 8))
		(define one (lia-nat 1))
		(define count-one `(hi_le ,one))
		(define count-zero '(hi_le pZeroNat))
		(define (written rule s w a k)
			(let ((gap (- 65536 (+ a k))))
				`(,rule ,s ,w ,(lia-nat a) ,(lia-nat gap)
					(Teqtr (Taddeq1 ,(lia-add a k)) ,(lia-add (+ a k) gap)))))
		(theorem F pub echo_beforeSeq () #"seq_of echo_before u10000 seq_octets"
			(written 'seq_writeSeq 'hi_pageSeq 'echo_imageSeq 0 8))
		(theorem F pub echo_scatterSeq () #"seq_of echo_scatter u10000 seq_octets"
			(written 'seq_writeSeq 'echo_beforeSeq 'echo_byteSeq 8 1))
		(theorem F pub echo_fullSeq () #"seq_of echo_full u10000 seq_octets"
			(written 'seq_writeSeq 'echo_scatterSeq count-one 16 4))
		(theorem F pub echo_emptySeq () #"seq_of echo_empty u10000 seq_octets"
			(written 'seq_writeSeq 'echo_beforeSeq count-zero 16 4))
		(theorem F pub echo_afterSeq () #"seq_of echo_after u10000 seq_octets"
			(written 'seq_writeSeq 'echo_fullSeq count-one 16 4))
		(define (below a k)
			`(mpbir (word_ltCongL ,(lia-add a k)) ,(hi-lt (+ a k) 65536)))
		(define (window s a k)
			`(iani (w32ex_vecOf (hi_full ,s))
				(iani (iani ,(lia-nat a) ,(lia-nat k))
					(mt (bi1i (word_ltCongL (ws_lenOf ,s)))
						(mt (ordTrans (pAddNat ,(lia-nat a) ,(lia-nat k)) ,(below a k))
							(ordIrrefl (pAddNat ,(lia-nat a) ,(lia-nat k))))))))
		(theorem F pub echo_buffer () #"w32_fits echo_before u8 u1" (window 'echo_beforeSeq 8 1))
		(theorem F pub echo_fullBuffer () #"w32_fits echo_full u8 u1" (window 'echo_fullSeq 8 1))
		(theorem F pub echo_beforeFits () #"w32_fits echo_before u10 u4" (window 'echo_beforeSeq 16 4))
		(theorem F pub echo_scatterFits () #"w32_fits echo_scatter u10 u4" (window 'echo_scatterSeq 16 4))
		(theorem F pub echo_fullFits () #"w32_fits echo_full u10 u4" (window 'echo_fullSeq 16 4))
		(theorem F pub echo_emptyFits () #"w32_fits echo_empty u10 u4" (window 'echo_emptySeq 16 4))
		(theorem F pub echo_fullCount () #"bytes_slice echo_full u10 u4 = mem_raw_le u4 u1"
			(written 'seq_writeSlice 'echo_scatterSeq count-one 16 4))
		(theorem F pub echo_emptyCount () #"bytes_slice echo_empty u10 u4 = mem_raw_le u4 mz"
			(written 'seq_writeSlice 'echo_beforeSeq count-zero 16 4))
		(theorem F echo_installed ((i b set)) #"bytes_at echo_image i b -> bytes_at echo_before i b"
			(let ((bound '(Lsyl anl (seq_bound echo_imageSeq))))
				`(mpbird (Lmpd (Dadd01 (word_belowNat ,bound)) (Lsyl (seq_writeIn pZeroNat) ,bound)) Lid)))
		(theorem F echo_first ((i b set)) #"bytes_at (mem_raw_le u4 u8) i b -> bytes_at (bytes_slice echo_before mz u4) i b"
			(let ((bound `(Lsyl anl (seq_bound (hi_le ,eight)))))
				`(Lsyl (bi2i (!! bytes_sliceAt j)) @ iand ,bound @ Lmpd (La1i (! xSetS i)) @ !! eximd j @ exp @
					iand (mEqTrd (Dadd01 (word_belowNat (Lsyl ,bound anl))) (opsSym anr))
					(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) (Lsyl echo_installed (Lsyl (bi2i (!! bytes_catAt k)) (orld anl)))))))
		(theorem F echo_second ((i b set)) #"bytes_at (mem_raw_le u4 u1) i b -> bytes_at (bytes_slice echo_before u4 u4) i b"
			(let ((bound `(Lsyl anl (seq_bound ,count-one))))
				`(Lsyl (bi2i (!! bytes_sliceAt j)) @ iand ,bound @ Lmpd
					(sylc pAddNat (La1i ,four) (word_belowNat ,bound)) @ !! eximd j @ exp @ iand (opsSym anrr) @ Lsyl echo_installed @
					sylc bytes_catAtR anl (opsSym anrr))))
		(define (slice a k s hit)
			(let ((sl `(seq_sliceSeq echo_beforeSeq ,(lia-nat a) ,(lia-nat k) (orr ,(below a k)))))
				`(seq_ext ,sl ,s @ !! ax_gen i @ !! ax_gen b @ !! hi_same v ,sl ,s ,hit ,hit)))
		(define pointer-slice (slice 0 4 `(hi_le ,eight) 'echo_first))
		(define length-slice (slice 4 4 count-one 'echo_second))
		(theorem F pub echo_pointer () #"wp1_word echo_before mz u8"
			`(iani (iani ,(window 'echo_beforeSeq 0 4) ,(hi-bits 8)) ,pointer-slice))
		(theorem F pub echo_length () #"wp1_word echo_before u4 u1"
			`(iani (iani ,(window 'echo_beforeSeq 4 4) ,(hi-bits 1)) ,length-slice))

		# Every byte before the write window survives the write.
		(theorem F echo_noWin ((A K class) (i set) (na #"pNat A"))
			#"paLT i A -> ~ seq_win A K i"
			'(con2 @ !! eex h @ inotda @ word_noUp
				(mpbid (Lsyl bNatCong anlr) (sylc pAddNat (La1i na) (word_belowNat anll)))
				(word_belowNat anll) anr anlr))
		(theorem F echo_earlierAt ((S A W K P N class) (i b set)
				(na #"pNat A") (np #"pNat P") (lim #"pAdd P N = A \/ paLT (pAdd P N) A"))
			#"bytes_at (bytes_slice (seq_write S A W K) P N) i b <-> bytes_at (bytes_slice S P N) i b"
			'(ax_mp tru @ seq_guardIff
				(La1i @ Lsyl anl (bi1i (!! bytes_sliceAt h)))
				(La1i @ Lsyl anl (bi1i (!! bytes_sliceAt h)))
				(exp @ !! opsUseNat j (sylc pAddNat (La1i np) (word_belowNat anr)) @
					bitrd (Lsyl (!! bytes_sliceIndex j) (opsSym anrr)) @ bitrd
					(aneq2d @ Lsyl seq_writeOut @ Lsyl (echo_noWin na) @ Lsyl anr @
						bytes_sliceBelow (La1i np) (Lsyl anr anl) anrr anrl (La1i lim))
					(bicomd (Lsyl (!! bytes_sliceIndex j) (opsSym anrr))))))
		(theorem F echo_earlierSlice ((S A W K P N L V class)
				(s #"seq_of S L V") (w #"seq_of (seq_write S A W K) L V")
				(na #"pNat A") (np #"pNat P") (nn #"pNat N")
				(page #"pAdd P N = L \/ paLT (pAdd P N) L")
				(lim #"pAdd P N = A \/ paLT (pAdd P N) A"))
			#"bytes_slice (seq_write S A W K) P N = bytes_slice S P N"
			'(seq_ext (seq_sliceSeq w np nn page) (seq_sliceSeq s np nn page)
				@ !! ax_gen i @ !! ax_gen b @ echo_earlierAt na np lim))
		(define (earlier s w a p n)
			`(echo_earlierSlice ,s ,w ,(lia-nat a) ,(lia-nat p) ,(lia-nat n) (orr ,(below p n))
				,(if (= (+ p n) a)
					`(orl ,(lia-add p n))
					`(orr (mpbir (word_ltCongL ,(lia-add p n)) ,(hi-lt (+ p n) a))))))
		(define (full-word p x slice)
			`(iani (iani ,(window 'echo_fullSeq p 4) ,(hi-bits x))
				(Teqtr ,(earlier 'echo_scatterSeq 'echo_fullSeq 16 p 4)
					(Teqtr ,(earlier 'echo_beforeSeq 'echo_scatterSeq 8 p 4) ,slice))))
		(theorem F pub echo_fullPointer () #"wp1_word echo_full mz u8" (full-word 0 8 pointer-slice))
		(theorem F pub echo_fullLength () #"wp1_word echo_full u4 u1" (full-word 4 1 length-slice))
		(theorem F pub echo_payload () #"bytes_slice echo_full u8 u1 = echo_byte"
			`(Teqtr ,(earlier 'echo_scatterSeq 'echo_fullSeq 16 8 1)
				,(written 'seq_writeSlice 'echo_beforeSeq 'echo_byteSeq 8 1)))))
