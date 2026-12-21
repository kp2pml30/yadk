# Transpiled once from R2.3.2-hello/source/sparse.mm1 at ef2e09789300; this is the source
(define-library (example hello source sparse)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello source span) F) example/hello/source/span:))
	(export F)
	(begin
		(define F (unit "example/hello/source/sparse"))
		(import-unit F example/hello/source/span:F)
		(def F src_sparseSpan ((s h m a n set) (dummy b i set)) wff
			#"sys_mem s h m /\ word_below word_mod64 a /\ word_below word_mod64 n /\ A. i (word_below n i -> E. b (word_below word_mod8 b /\ sys_read m a i b))")
		(def F src_sparseBytes ((m a n set) (dummy b i set)) class
			#"relationClass i b (word_below n i /\ word_below word_mod8 b /\ sys_read m a i b)")
		(theorem F pub src_sparseZero ((s h m a n set))
			#"sys_mem s h m -> word_below word_mod64 a -> n = mz -> src_sparseSpan s h m a n"
			(with-dummies (aux1)
				'(exp @ exp @ iand (iand anl (Lsyl sys_memZeroWord anr))
					(!! iald i @ Lsyl absurd (Lsyl sys_noIndex anr)))))
		(theorem F pub src_sparseAt ((m a n i b set))
			#"bytes_at (src_sparseBytes m a n) i b <-> word_below n i /\ word_below word_mod8 b /\ sys_read m a i b"
			'(!! relationAt x y @ exp @ aneqd (aneqd (Lsyl word_belowCong anl) (Lsyl word_belowCong anr))
				(!! exeqd q @ aneqd (aneq1d (Teqeq1d (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl))))
					(Lsyl sys_atCongV anr))))
		(theorem F sparse_readUnique ((m a i b c set)) #"sys_read m a i b -> sys_read m a i c -> b =s c"
			(with-dummies (aux1)
				'(Lcom12 @ !! eex q @ exp @ sylc sys_atValue anlr (Lsyl anl @ sylc sys_readAddress anr an3l))))
		(theorem F sparse_total ((s h m a n set) (bound i b set))
			#"src_sparseSpan s h m a n -> word_below n i -> E. b bytes_at (src_sparseBytes m a n) i b"
			'(exp @ Lmpd (Lmpd anr @ Lsyl (!! eal i) (Lsyl anr anl)) @ !! eximd b @ exp @ Lsyl
				(bi2i src_sparseAt) @ iand (iand anlr anrl) anrr))
		(theorem F pub src_sparseSeq ((s h m a n set))
			#"src_sparseSpan s h m a n -> bytes_seq (src_sparseBytes m a n) n"
			(with-dummies (aux1 aux2)
				'(iand
					(iand
						(iand (iand (word_belowNat anlr) (La1i @ !! ax_gen t bytes_cleanRel))
							(!! iald i @ !! sparse_total i b))
						(La1i @ !! ax_gen i @ !! ax_gen b @ Lsyl anl (bi1i src_sparseAt)))
					(La1i @ !! ax_gen i @ !! ax_gen b @ !! ax_gen c @ exp @ sylc sparse_readUnique
						(Lsyl anr (Lsyl (bi1i src_sparseAt) anl)) (Lsyl anr (Lsyl (bi1i src_sparseAt) anr))))))
		(theorem F sparse_readCongM ((k m a i b set)) #"k =s m -> (sys_read k a i b <-> sys_read m a i b)"
			'(!! exeqd q @ aneq2d sys_atCongM))
		(theorem F pub src_sparseRequest ((s h m a n set))
			#"src_sparseSpan s h m a n -> sys_request s h a n (src_sparseBytes m a n)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(iand (iand (iand anllr anlr) src_sparseSeq) @ !! put k @ exp @ iand
					(mpbird (Lsyl sys_memCong anl) (Lsyl an3l anr))
					(!! iald i @ !! iald b @ exp @ mpbird (Lsyl sparse_readCongM anll)
						(Lsyl anr (Lsyl (bi1i src_sparseAt) anr))))))
		(theorem F pub src_sparseProgress
			((s h m a n set) (R D class) (bound tr x t set) (K (wff x t))
				(hk #"wW word_V c64 x -> x = R -> E. t K"))
			#"src_sparseSpan s h m a n -> sys_response (src_sparseBytes m a n) n R D -> E. tr src_write s h a n tr (src_sparseBytes m a n) R D x t K"
			'(Lsyl (!! src_writeProgress tr x t hk) src_sparseRequest))
		(theorem F pub src_sparseSafe
			((s h m a n tr o set) (R D Pc C Ct class) (bound x t set) (K (wff x t))
				(hk #"wW word_V c64 x -> K -> yGood Pc C Ct o"))
			#"src_write s h a n tr (src_sparseBytes m a n) R D x t K -> yGood Pc C Ct o"
			'(!! src_typedSafe x t hk))))
