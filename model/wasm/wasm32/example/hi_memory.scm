(define-library (model wasm wasm32 example hi_memory)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-lt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-suc hi-unary hi-lt hi-bits hi-lookup hi-types hi-functions hi-code hi-exports hi-fields hi-imports hi-name hi-writeName hi-exitName hi-io hi-def hi-image hi-text hi-request)
		(prefix (only (model wasm wasm32 example hi_program) F) hi_program:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_memory"))
		(import-unit F hi_program:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define zero (w32ex-refl 'mz))
		(define four (lia-nat 4))
		(define three (lia-nat 3))
		(define eight (lia-nat 8))
		(define page (lia-nat 65536))
		(theorem F hi_zeroRep ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			'(!! mAbsCond x @ !! exeqd y @ !! exeqd z @ aneq2d @ aneq2d Teqeq2))
		(theorem F pub hi_pageSeq () #"seq_of hi_page u10000 seq_octets"
			`(ax_mp tru @ !! opsUseNat x (La1i pZeroNat) @ mpbid (Lsyl seq_ofCong (Lsyl hi_zeroRep anrr)) @
				Lsyl (seq_repSeq ,page) @ Lsyl (bi2i seq_octetsAt) @ iand anrl
				(mpbird (Lsyl word_ltCongL anrr) (La1i ,(hi-lt 0 256)))))
		(define (installed s w a k)
			(let ((gap (- 65536 (+ a k))))
				`(seq_writeSeq ,s ,w ,(lia-nat a) ,(lia-nat gap)
					(Teqtr (Taddeq1 ,(lia-add a k)) ,(lia-add (+ a k) gap)))))
		(theorem F pub hi_beforeSeq () #"seq_of hi_before u10000 seq_octets"
			(installed 'hi_pageSeq 'hi_imageSeq 0 11))
		(theorem F pub hi_afterSeq () #"seq_of hi_after u10000 seq_octets"
			(installed 'hi_beforeSeq `(hi_le ,three) 16 4))
		(theorem F hi_full ((A N class)) #"seq_of A N seq_octets -> seq_of A N seq_univ"
			'(Lmpd (!! iald x (La1i (La1i seq_univAt))) (Lsyl seq_widen Lid)))
		(theorem F hi_beforeLen () #"w32_len hi_before = u10000" '(ws_lenOf hi_beforeSeq))
		(define (below a k)
			`(mpbir (word_ltCongL ,(lia-add a k)) ,(hi-lt (+ a k) 65536)))
		(define (window a k)
			`(iani (w32ex_vecOf (hi_full hi_beforeSeq))
				(iani (iani ,(lia-nat a) ,(lia-nat k))
					(mt (bi1i (word_ltCongL hi_beforeLen))
						(mt (ordTrans (pAddNat ,(lia-nat a) ,(lia-nat k)) ,(below a k))
							(ordIrrefl (pAddNat ,(lia-nat a) ,(lia-nat k))))))))
		(theorem F pub hi_countFits () #"w32_fits hi_before u10 u4" (window 16 4))
		(theorem F pub hi_buffer () #"w32_fits hi_before u8 (Tb1 u1)" (window 8 3))

		# For two vectors with the same length, inclusion of all entries suffices.
		(theorem F hi_same ((A B N class) (i b set) (bound v set) (a #"seq_of A N seq_octets") (c #"seq_of B N seq_octets")
				(hit #"bytes_at B i b -> bytes_at A i b") (point #"bytes_at B i v -> bytes_at A i v"))
			#"bytes_at A i b <-> bytes_at B i b"
			'(ibii (!! opsUse v (Lsyl (!! seq_total v c) (Lsyl anl (seq_bound a)))
				(mpbird (Lsyl edgeR (sylc (seq_unique a) anl (Lsyl point anr))) anr)) hit))
		(theorem F hi_installed ((i b set)) #"bytes_at hi_image i b -> bytes_at hi_before i b"
			(let ((bound '(Lsyl anl (seq_bound hi_imageSeq))))
				`(mpbird (Lmpd (Dadd01 (word_belowNat ,bound)) (Lsyl (seq_writeIn pZeroNat) ,bound)) Lid)))
		(theorem F hi_first ((i b set)) #"bytes_at (mem_raw_le u4 u8) i b -> bytes_at (bytes_slice hi_before mz u4) i b"
			(let ((bound `(Lsyl anl (seq_bound (hi_le ,eight)))))
				`(Lsyl (bi2i (!! bytes_sliceAt j)) @ iand ,bound @ Lmpd (La1i (! xSetS i)) @ !! eximd j @ exp @
					iand (mEqTrd (Dadd01 (word_belowNat (Lsyl ,bound anl))) (opsSym anr))
					(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) (Lsyl hi_installed (Lsyl (bi2i (!! bytes_catAt k)) (orld anl)))))))
		(theorem F hi_second ((i b set)) #"bytes_at (mem_raw_le u4 (Tb1 u1)) i b -> bytes_at (bytes_slice hi_before u4 u4) i b"
			(let ((bound `(Lsyl anl (seq_bound (hi_le ,three)))))
				`(Lsyl (bi2i (!! bytes_sliceAt j)) @ iand ,bound @ Lmpd
					(sylc pAddNat (La1i ,four) (word_belowNat ,bound)) @ !! eximd j @ exp @ iand (opsSym anrr) @ Lsyl hi_installed @
					sylc bytes_catAtR (Lsyl (bi2i (!! bytes_catAt k)) (orld anl)) (opsSym anrr))))
		(theorem F hi_third ((i b set)) #"bytes_at hi_text i b -> bytes_at (bytes_slice hi_before u8 (Tb1 u1)) i b"
			(let* ((bound '(Lsyl anl (seq_bound hi_textSeq))) (nat `(word_belowNat ,bound)))
				`(Lsyl (bi2i (!! bytes_sliceAt j)) @ iand ,bound @ Lmpd
					(sylc pAddNat (La1i ,eight) ,nat) @ !! eximd j @ exp @ iand (opsSym anrr) @ Lsyl hi_installed @
					!! opsUseNat k (sylc pAddNat (La1i ,four) (Lsyl ,nat anl)) @ sylc bytes_catAtR
					(sylc bytes_catAtR anll (opsSym anrr))
					(mEqTrd (Lsyl Taddeq2 anrr) @ mEqTrd
						(opsSym (Daddass (La1i ,four) (La1i ,four) (Lsyl ,nat anll)))
						(mEqTrd (La1i (Taddeq1 ,(lia-add 4 4))) (opsSym (Lsyl anrr anl)))))))
		(define (slice a k s hit)
			(let ((sl `(seq_sliceSeq hi_beforeSeq ,(lia-nat a) ,(lia-nat k) (orr ,(below a k)))))
				`(seq_ext ,sl ,s @ !! ax_gen i @ !! ax_gen b @ !! hi_same v ,sl ,s ,hit ,hit)))
		(theorem F pub hi_pointer () #"wp1_word hi_before mz u8"
			`(iani (iani ,(window 0 4) ,(hi-bits 8)) ,(slice 0 4 `(hi_le ,eight) 'hi_first)))
		(theorem F pub hi_length () #"wp1_word hi_before u4 (Tb1 u1)"
			`(iani (iani ,(window 4 4) ,(hi-bits 3)) ,(slice 4 4 `(hi_le ,three) 'hi_second)))
		(theorem F pub hi_payload () #"bytes_slice hi_before u8 (Tb1 u1) = hi_text"
			(slice 8 3 'hi_textSeq 'hi_third))))
