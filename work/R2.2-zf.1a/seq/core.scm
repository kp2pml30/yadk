# Transpiled once from R2.2-zf.1a/seq/core.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.1a seq core)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.2.1 bytes boundary) F) R1.2.1/bytes/boundary:)
		(prefix (only (R1.2.1 length length) F) R1.2.1/length/length:))
	(export F)
	(begin
		(define F (unit "R2.2-zf.1a/seq/core"))
		(import-unit F R1.2.1/bytes/boundary:F)
		(import-unit F R1.2.1/length/length:F)
		# `S` has length `N` and elements in `V`: R1.2.1's `bytes_seq` index graph with the element class free
		(def F seq_of ((S N V class) (dummy b c i t set)) wff
			#"pNat N /\ (A. t (t ec. S -> E. i E. b zOp i b t)) /\ (A. i (word_below N i -> E. b bytes_at S i b)) /\ (A. i A. b (bytes_at S i b -> word_below N i /\ b ec. V)) /\ A. i A. b A. c (bytes_at S i b -> bytes_at S i c -> b =s c)")
		(def F seq_univ ((dummy x set)) class #"{x | x =s x}")
		(def F seq_octets ((dummy x set)) class #"{x | word_below word_mod8 x}")
		# `X` in front of `S`; length, `++` and lookup are R1.2.1's `bytes_cat`, `bytes_at`, `bytes_empty`, `bytes_one`
		(def F seq_cons ((X S class)) class #"bytes_cat (bytes_one X) (ms mz) S")
		(def F seq_take ((S K class)) class #"bytes_slice S mz K")
		(def F seq_drop ((S K class) (dummy b i j set)) class
			#"relationClass i b (finiteNat i /\ E. j (pAdd K i = j /\ bytes_at S j b))")
		(def F seq_rev ((S N class) (dummy b i j set)) class
			#"relationClass i b (word_below N i /\ E. j (finiteNat j /\ pAdd (ms i) j = N /\ bytes_at S j b))")
		(def F seq_rep ((X N class) (dummy b i set)) class #"relationClass i b (word_below N i /\ b = X)")
		# Index `i` is in the window `[A, A + K)`
		(def F seq_win ((A K class) (i set) (dummy j set)) wff #"E. j (word_below K j /\ pAdd A j = i)")
		# `S` with `W[j]` at index `A + j` for every `j < K`
		(def F seq_write ((S A W K class) (dummy b i j set)) class
			#"relationClass i b (E. j (word_below K j /\ pAdd A j = i /\ bytes_at W j b) \/ (~ seq_win A K i /\ bytes_at S i b))")
		(theorem F pub seq_nat ((S N V class)) #"seq_of S N V -> pNat N"
			(with-dummies (aux1 aux2 aux3 aux4) '(Lsyl an3l anl)))
		(theorem F seq_totalB ((S N V class) (bound i b set))
			#"seq_of S N V -> word_below N i -> E. b bytes_at S i b"
			(with-dummies (aux1 aux2) '(Lsyl (!! eal i) anllr)))
		(theorem F seq_boundB ((S N V class) (bound i b set))
			#"seq_of S N V -> bytes_at S i b -> word_below N i /\ b ec. V"
			(with-dummies (aux1 aux2) '(Lsyl (!! eal b) @ Lsyl (!! eal i) anlr)))
		(theorem F seq_uniqueB ((S N V class) (bound i b c set))
			#"seq_of S N V -> bytes_at S i b -> bytes_at S i c -> b =s c"
			(with-dummies (aux1) '(Lsyl (!! eal c) @ Lsyl (!! eal b) @ Lsyl (!! eal i) anr)))
		(theorem F seq_shape ((S N V class) (bound t i b set))
			#"seq_of S N V -> t ec. S -> E. i E. b zOp i b t"
			(with-dummies (aux1) '(Lsyl (!! eal t) an3lr)))
		(theorem F pub seq_univAt ((x set)) #"x ec. seq_univ"
			'(mpbir (!! mBeta aux1 (eqeqd Lid Lid)) eqid))
		(theorem F pub seq_octetsAt ((x set)) #"x ec. seq_octets <-> word_below word_mod8 x"
			'(!! mBeta aux1 @ aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F seq_sp ((bound x set) (V W class) (b set))
			#"A. x (x ec. V -> x ec. W) -> b ec. V -> b ec. W"
			'(!! get x @ exp @ exp @ sylc ax_8b anll @ Lmpd (sylc ax_8b (Lsyl eqcom anll) anr) anlr))
		(theorem F pub seq_widen ((S N V W class) (bound x set))
			#"seq_of S N V -> A. x (x ec. V -> x ec. W) -> seq_of S N W"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(exp @ iand
					(iand (anwl anll)
						(!! iald i @ !! iald b @ exp @ iand (Lsyl anl @ sylc seq_boundB anll anr)
							(sylc seq_sp anlr (Lsyl anr @ sylc seq_boundB anll anr)))) (anwl anr))))
		(theorem F pub seq_bytes ((B N class)) #"bytes_seq B N <-> seq_of B N seq_octets"
			(with-dummies (aux1 aux2) '(aneq1i @ aneq2i @ !! aleqi i @ !! aleqi b @ imeq2i @ aneq2i @ bicom seq_octetsAt)))
		(theorem F pub seq_dropAt ((S K class) (i b set) (bound j set))
			#"bytes_at (seq_drop S K) i b <-> finiteNat i /\ E. j (pAdd K i = j /\ bytes_at S j b)"
			'(!! relationAt x y @ exp @ aneqd (Lsyl bFin anl) @ !! exeqd j @ aneqd
				(Teqeq1d (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl))) (Lsyl edgeR anr)))
		(theorem F pub seq_revAt ((S N class) (i b set) (bound j set))
			#"bytes_at (seq_rev S N) i b <-> word_below N i /\ E. j (finiteNat j /\ pAdd (ms i) j = N /\ bytes_at S j b)"
			'(!! relationAt x y @ exp @ aneqd
				(aneqd (Lsyl bFin anl) (Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl))) @ !! exeqd j @ aneqd
				(aneq2d @ Teqeq1d (Lsyl Taddeq1 (Lsyl Tsuceq (Lsyl (bi2i mSetEq) anl)))) (Lsyl edgeR anr)))
		(theorem F pub seq_repAt ((X N class) (i b set))
			#"bytes_at (seq_rep X N) i b <-> word_below N i /\ b = X"
			'(!! relationAt x y @ exp @ aneqd
				(aneqd (Lsyl bFin anl) (Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl))) (Lsyl bEqSet1 anr)))
		(theorem F seq_winCong ((A K class) (i k set)) #"i =s k -> (seq_win A K i <-> seq_win A K k)"
			'(!! exeqd j @ aneq2d @ Lsyl Teqeq2 (bi2i mSetEq)))
		(theorem F pub seq_writeAt ((S A W K class) (i b set) (bound j set))
			#"bytes_at (seq_write S A W K) i b <-> E. j (word_below K j /\ pAdd A j = i /\ bytes_at W j b) \/ (~ seq_win A K i /\ bytes_at S i b)"
			'(!! relationAt x y @ exp @ oreqd
				(!! exeqd j @ aneqd (aneq2d @ Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeR anr))
				(aneqd (noteqd @ Lsyl seq_winCong anl) (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)))))
		(theorem F seq_elCong ((V class) (a b set)) #"a =s b -> (a ec. V <-> b ec. V)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F seq_belowCong ((N class) (a b set)) #"a =s b -> (word_below N a <-> word_below N b)"
			'(aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F pub seq_bound ((S N V class) (i b set))
			#"seq_of S N V -> bytes_at S i b -> word_below N i /\ b ec. V"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(Lsyl (get @ bi1d @ imeqd edgeR @ aneq2d seq_elCong) @ Lsyl
					(get @ bi1d @ aleqd @ imeqd edgeL @ aneq1d seq_belowCong) anlr)))
		(theorem F pub seq_unique ((S N V class) (i b c set))
			#"seq_of S N V -> bytes_at S i b -> bytes_at S i c -> b =s c"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(Lsyl (get @ bi1d @ imeq2d @ imeqd edgeR eqeq2) @ Lsyl
					(get @ bi1d @ aleqd @ imeqd edgeR @ imeq2d eqeq1) @ Lsyl
					(get @ bi1d @ aleqd @ aleqd @ imeqd edgeL @ imeqd edgeL biidd) anr)))
		(theorem F pub seq_total ((S N V class) (i set) (bound b set))
			#"seq_of S N V -> word_below N i -> E. b bytes_at S i b"
			(with-dummies (aux1 aux2 aux3) '(Lsyl (get @ bi1d @ imeqd seq_belowCong @ !! exeqd b edgeL) anllr)))))
