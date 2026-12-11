# Transpiled once from R2.3.2-hello/source/images.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source images)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello source imageLiterals) F) R2.3.2-hello/source/imageLiterals:)
		(prefix (only (R2.3.2-hello stage R2.4.1 sysmem examples) F) R2.3.2-hello/stage/R2.4.1/sysmem/examples:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/images"))
		(import-unit F R2.3.2-hello/source/imageLiterals:F)
		(import-unit F R2.3.2-hello/stage/R2.4.1/sysmem/examples:F)
		(def F img_two () class #"bytes_cat img_tail img_5 img_head")
		(def F local img_ten () class #"Tb0 img_5")
		(theorem F imgSeq () #"bytes_seq img_two img_ten"
			'(lit_seqLen imgSum (bytes_catSeq img_tailSeq img_headSeq)))
		(theorem F imgWiden ((x set)) #"word_below word_mod8 x -> word_below word_mod64 x"
			'(iand anl (Lmpd (La1i word_bound256w64) @ sylc ordTrans (word_belowNat Lid) anr)))
		(theorem F imgFive ((f set)) #"f = img_5 -> word_below word_mod64 f"
			'(Lsyl imgWiden @ lit_belowRep (La1i imgNat5) (La1i imgLt5) Lid))
		(theorem F imgTwelve ((n set)) #"n = img_12 -> word_below word_mod64 n"
			'(Lsyl imgWiden @ lit_belowRep (La1i imgNat12) (La1i imgLt12) Lid))
		(theorem F imgHelloRequest
			((G wff) (s m h z n set) (mem #"G -> m = img_hello") (world #"G -> sys_mem s h m")
				(zero #"G -> z = mz") (size #"G -> n = img_12"))
			#"G -> sys_request s h z n img_hello"
			'(mpbid (Lsyl sys_reqCong mem) @ Lmpd
				(mpbird (Lsyl sys_seqCong mem) (mpbird (Lsyl sys_seqLen size) (La1i img_helloSeq))) @ Lmpd
				(Lsyl imgTwelve size) @ sylc sys_requestOrigin world zero))
		(theorem F imgInWord ((q set)) #"word_below img_ten q -> word_below word_mod64 q"
			'(Lsyl imgWiden @ iand anl (Lmpd (La1i imgLt10) @ sylc ordTrans (word_belowNat Lid) anr)))
		(theorem F imgAt
			((bound q b set) (G (wff q b)) (m set) (mem #"G -> m = img_two")
				(hit #"G -> bytes_at img_two q b"))
			#"G -> sys_at m q b"
			(fresh
				'(iand (Lsyl (bi1i sys_edge) (mpbird (Lsyl sys_edgeCong mem) hit)) @ !! iald c @ exp @ Lmpd
					(anwl hit) @ Lsyl (!! bytes_unique q c b imgSeq) @ mpbid (Lsyl sys_edgeCong (anwl mem))
					(Lsyl (bi2i sys_edge) anr))))
		(theorem F imgPhysical
			((bound q b set) (G (wff q b)) (i (set q)) (m a set) (mem #"G -> m = img_two")
				(sum #"G -> pAdd a i = q") (hit #"G -> bytes_at img_two q b"))
			#"G -> sys_read m a i b"
			(fresh
				'(!! put p @ exp @ iand
					(iand (mEqTrd (anwr sum) (opsSym (Lsyl (bi2i mSetEq) anl)))
						(mpbird (Lsyl word_belowCong anl)
							(anwr (Lsyl imgInWord (Lsyl anl (Lsyl (!! bytes_bound q b imgSeq) hit))))))
					(mpbird (Lsyl sys_atCongQ anl) (anwr (!! imgAt q b mem hit))))))
		(theorem F imgHeadRead
			((bound i b set) (G (wff i b)) (m f set) (mem #"G -> m = img_two") (off #"G -> f = img_5")
				(hit #"G -> bytes_at img_head i b"))
			#"G -> sys_read m f i b"
			(fresh
				'(!! opsUseNat q
					(sylc pAddNat (La1i imgNat5)
						(word_belowNat (Lsyl anl (Lsyl (!! bytes_bound i b img_headSeq) hit)))) @ !!
					imgPhysical q b (anwl mem) (mEqTrd (Lsyl Taddeq1 (anwl off)) (opsSym anrr))
					(sylc (!! bytes_catR i) (anwl hit) (opsSym anrr)))))
		(theorem F imgTailRead
			((bound i b set) (G (wff i b)) (m z set) (mem #"G -> m = img_two") (off #"G -> z = mz")
				(hit #"G -> bytes_at img_tail i b"))
			#"G -> sys_read m z i b"
			'(!! imgPhysical i b mem
				(mEqTrd (Lsyl Taddeq1 off)
					(Dadd01 (word_belowNat (Lsyl anl (Lsyl (!! bytes_bound i b img_tailSeq) hit)))))
				(Lsyl bytes_catL hit)))
		(theorem F imgRequests
			((bound m set) (G (wff m)) (s h z f set) (mem #"G -> m = img_two") (world #"G -> sys_mem s h m")
				(zero #"G -> z = mz") (five #"G -> f = img_5"))
			#"G -> (sys_request s h f f img_head /\ sys_request s h z f img_tail)"
			(fresh
				'(iand
					(iand
						(iand (iand (Lsyl imgFive five) (Lsyl imgFive five))
							(mpbird (Lsyl sys_seqLen five) (La1i img_headSeq)))
						(Lsyl (!! iex m) @ iand world @ !! iald i @ !! iald b @ exp @ !! imgHeadRead i b
							(anwl mem) (anwl five) anr))
					(iand
						(iand (iand (Lsyl sys_memZeroWord zero) (Lsyl imgFive five))
							(mpbird (Lsyl sys_seqLen five) (La1i img_tailSeq)))
						(Lsyl (!! iex m) @ iand world @ !! iald i @ !! iald b @ exp @ !! imgTailRead i b
							(anwl mem) (anwl zero) anr)))))
		(theorem F pub img_helloHeap ((h z n set) (bound m s set))
			#"z = mz -> n = img_12 -> E. m E. s (m = img_hello /\ sys_mem s h m /\ sys_request s h z n img_hello)"
			'(exp @ mpi (!! bytes_materialize m img_helloSeq) @ !! eximd m @ exp @ mpi (!! sys_memExists s) @
				!! eximd s @ exp @ iand (iand anlr anr) (imgHelloRequest anlr anr an3l anllr)))
		(theorem F pub img_twoHeap ((h z f set) (bound m s set))
			#"z = mz -> f = img_5 -> E. m E. s (m = img_two /\ sys_mem s h m /\ (sys_request s h f f img_head /\ sys_request s h z f img_tail))"
			'(exp @ mpi (!! bytes_materialize m imgSeq) @ !! eximd m @ exp @ mpi (!! sys_memExists s) @ !!
				eximd s @ exp @ iand (iand anlr anr) (!! imgRequests m anlr anr an3l anllr)))
		(theorem F pub img_helloWorld ((h z n set) (bound s set))
			#"z = mz -> n = img_12 -> E. s sys_request s h z n img_hello"
			(fresh '(exp @ Lsyl (!! eex m (!! eximi s anr)) @ sylc (!! img_helloHeap m s) anl anr)))
		(theorem F pub img_twoWorld ((h z f set) (bound s set))
			#"z = mz -> f = img_5 -> E. s (sys_request s h f f img_head /\ sys_request s h z f img_tail)"
			(fresh '(exp @ Lsyl (!! eex m (!! eximi s anr)) @ sylc (!! img_twoHeap m s) anl anr)))))
