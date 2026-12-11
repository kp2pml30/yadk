# Transpiled once from R2.3.2-hello/source/readSpan.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source readSpan)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello source span) F) R2.3.2-hello/source/span:)
		(prefix (only (R1.2.1 bytes slice) F) R1.2.1/bytes/slice:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/readSpan"))
		(import-unit F R2.3.2-hello/source/span:F)
		(import-unit F R1.2.1/bytes/slice:F)
		(def F src_heapSpan ((s h m a n set) (L class)) wff
			#"sys_mem s h m /\ bytes_seq m L /\ word_below word_mod64 a /\ word_below word_mod64 n /\ (pAdd a n = L \/ paLT (pAdd a n) L) /\ (L = word_mod64 \/ paLT L word_mod64)")
		(theorem F src_spanWord
			((G wff) (L class) (q set) (small #"G -> word_below L q")
				(lim #"G -> (L = word_mod64 \/ paLT L word_mod64)"))
			#"G -> word_below word_mod64 q"
			'(iand (Lsyl anl small) @ Lmpd lim @ eord
				(exp @ mpbid (Lsyl ordLtCongR anr) (anwl (Lsyl anr small)))
				(exp @ Lmpd anr @ sylc ordTrans (anwl (word_belowNat small)) (anwl (Lsyl anr small)))))
		(theorem F src_spanAt
			((bound q b set) (G (wff q b)) (m set) (L class) (seq #"G -> bytes_seq m L")
				(hit #"G -> bytes_at m q b"))
			#"G -> sys_at m q b"
			(fresh
				'(iand (Lsyl (bi1i sys_edge) hit) @ !! iald c @ exp @ Lmpd (anwl hit) @ sylc
					(!! bytes_unique q c b) (anwl seq) (Lsyl (bi2i sys_edge) anr))))
		(theorem F src_spanRead
			((bound i b set) (G (wff i b)) (m k a n set) (L class) (eq #"G -> k =s m")
				(seq #"G -> bytes_seq m L") (lim #"G -> (L = word_mod64 \/ paLT L word_mod64)")
				(hit #"G -> bytes_at (bytes_slice m a n) i b"))
			#"G -> sys_read k a i b"
			(fresh
				'(!! opsUse q (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt q)) hit)) @ Lsyl (!! iex q) @ iand
					(iand anrl
						(src_spanWord (Lsyl anl (sylc (!! bytes_bound q b) (anwl seq) anrr)) (anwl lim)))
					(mpbird (Lsyl sys_atCongM (anwl eq)) (!! src_spanAt q b (anwl seq) anrr)))))
		(theorem F src_makeRequest
			((G wff) (s h m a n set) (L class) (mem #"G -> sys_mem s h m") (seq #"G -> bytes_seq m L")
				(off #"G -> word_below word_mod64 a") (cnt #"G -> word_below word_mod64 n")
				(end #"G -> (pAdd a n = L \/ paLT (pAdd a n) L)")
				(lim #"G -> (L = word_mod64 \/ paLT L word_mod64)"))
			#"G -> sys_request s h a n (bytes_slice m a n)"
			(fresh
				'(iand
					(iand (iand off cnt)
						(Lmpd end @ Lmpd (word_belowNat cnt) @ sylc bytes_sliceSeq seq (word_belowNat off)))
					(!! put k @ exp @ iand (mpbird (Lsyl sys_memCong anl) (anwr mem)) @ !! iald i @ !! iald b
						@ exp @ !! src_spanRead i b anll (anwl (anwr seq)) (anwl (anwr lim)) anr))))
		(theorem F pub src_spanRequest ((s h m a n set) (L class))
			#"src_heapSpan s h m a n L -> sys_request s h a n (bytes_slice m a n)"
			'(src_makeRequest an5l an4lr an3lr anllr anlr anr))
		(theorem F pub src_spanProgress
			((s h m a n set) (L R D class) (bound tr x t set) (K (wff x t))
				(hk #"wW word_V c64 x -> x = R -> E. t K"))
			#"src_heapSpan s h m a n L -> sys_response (bytes_slice m a n) n R D -> E. tr src_write s h a n tr (bytes_slice m a n) R D x t K"
			'(Lsyl (!! src_writeProgress tr x t hk) src_spanRequest))))
