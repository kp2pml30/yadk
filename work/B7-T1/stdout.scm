# Transpiled once from B7-T1/stdout.mm1 at d92a773; this is the source
(define-library (B7-T1 stdout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.4.1 examples examples) F) R2.4.1/examples/examples:))
	(export F)
	(begin
		(define F (unit "B7-T1/stdout"))
		(import-unit F R2.4.1/examples/examples:F)
		# Right fold: prepend the head's delivered bytes to the output of the tail
		(def F b7_outCons ((v w set) (dummy b c d e f n r t u x set)) wff
			#"E. u E. t E. b E. c E. e E. f E. x E. r E. d E. n (((zOp u b v /\ zOp t c w) /\ zOp e u t) /\ ((sys_record f x r d e /\ f = c1) /\ (bytes_seq d n /\ c = bytes_cat d n b)))")
		(def F b7_outStep ((dummy v w set)) class #"relationClass v w (b7_outCons v w)")
		(def F b7_outCfg ((t set) (B class) (v set) (dummy b set)) wff #"E. b (b = B /\ zOp t b v)")
		(def F b7_stdout ((t set) (B class) (dummy i n v z set)) wff
			#"E. i E. z E. n E. v ((zEmpty z /\ zOp z z i) /\ (b7_outCfg t B v /\ foldVal i b7_outStep n v))")
		(theorem F b7_outPack
			((bound i z n v set) (G (wff i z n v)) (t set) (B class) (a #"G -> zEmpty z /\ zOp z z i")
				(b #"G -> b7_outCfg t B v") (c #"G -> foldVal i b7_outStep n v"))
			#"G -> b7_stdout t B"
			'(Lsyl (!! iex i) @ Lsyl (!! iex z) @ Lsyl (!! iex n) @ Lsyl (!! iex v) @ iand a (iand b c)))
		(theorem F b7_cfgIntro
			((bound b set) (G (wff b)) (t v set) (B class) (eq #"G -> b = B") (pair #"G -> zOp t b v"))
			#"G -> b7_outCfg t B v"
			'(Lsyl (!! iex b) @ iand eq pair))
		(theorem F b7_nilWitness
			((bound z i n v set) (G (wff z i n v)) (t set) (a #"G -> zEmpty t") (b #"G -> zEmpty z")
				(c #"G -> zOp z z i") (d #"G -> zEmpty n") (f #"G -> v =s i"))
			#"G -> b7_stdout t bytes_empty"
			(fresh
				'(!! b7_outPack i z n v (iand b c)
					(!! put k @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl mZeroBridge (anwr b)))
						(mpbird (Lsyl opCongP (anwr f))
							(mpbird (Lsyl opCongB anl)
								(mpbird (Lsyl opCongA (sylc zEmptyUnique (anwr a) (anwr b))) (anwr c)))))
					(mpbird (Lsyl (!! foldZeroEq n v) d) f))))
		(theorem F pub b7_stdoutNil ((t set)) #"zEmpty t -> b7_stdout t bytes_empty"
			(fresh
				'(!! opsUse z (La1i (!! emptySet z)) @ !! opsUse i (La1i (! orderedPairExists z z i)) @ !!
					opsUse n (La1i (!! emptySet n)) @ !! opsUse v (La1i (! ax_6 v i)) @ !! b7_nilWitness z i n
					v an4l an3lr anllr anlr anr)))
		(theorem F b7_outEdge ((v w set)) #"b7_outCons v w -> iterEdge v w b7_outStep"
			(fresh
				'(bi2i @ !! relationAt a b @ exp @ !! exeqd u @ !! exeqd t @ !! exeqd c @ !! exeqd d @ !!
					exeqd e @ !! exeqd f @ !! exeqd x @ !! exeqd r @ !! exeqd y @ !! exeqd n @ aneq1d @ aneq1d
					@ aneqd (Lsyl opCongP anl) (Lsyl opCongP anr))))
		(theorem F b7_outPrepend
			((bound u t b c e f x r d n set) (G (wff u t b c e f x r d n)) (v w set) (a #"G -> zOp u b v")
				(k #"G -> zOp t c w") (l #"G -> zOp e u t") (m #"G -> sys_record f x r d e")
				(fd #"G -> f = c1") (s #"G -> bytes_seq d n") (eq #"G -> c = bytes_cat d n b"))
			#"G -> iterEdge v w b7_outStep"
			'(Lsyl b7_outEdge @ Lsyl (!! iex u) @ Lsyl (!! iex t) @ Lsyl (!! iex b) @ Lsyl (!! iex c) @ Lsyl
				(!! iex e) @ Lsyl (!! iex f) @ Lsyl (!! iex x) @ Lsyl (!! iex r) @ Lsyl (!! iex d) @ Lsyl
				(!! iex n) @ iand (iand (iand a k) l) (iand (iand m fd) (iand s eq))))
		(theorem F b7_outRead ((u b v set)) #"b7_outCfg u b v -> zOp u b v"
			(fresh '(!! eex k @ mpbid (Lsyl opCongB (Lsyl (bi1i mSetEq) anl)) anr)))
		(theorem F b7_outExtend
			((bound u t b c e f x r d n set) (G (wff u t b c e f x r d n)) (C (class u t b e f x r d n))
				(a #"G -> b7_stdout u b") (p #"G -> zOp e u t") (m #"G -> sys_record f x r d e")
				(fd #"G -> f = c1") (s #"G -> bytes_seq d n") (eq #"G -> c = bytes_cat d n b")
				(out #"G -> c = C"))
			#"G -> b7_stdout t C"
			(fresh
				'(Lmpd a @ !! opsElim i @ !! opsElim z @ !! opsElim j @ !! opsElim v @ exp @ !! opsUse w
					(La1i (! orderedPairExists t c w)) @ !! opsUse k (La1i (! successorExists j k)) @ !!
					b7_outPack i z k w (anwll anrl) (!! b7_cfgIntro c (anw3l out) anlr)
					(Lmpd
						(!! b7_outPrepend u t b c e f x r d n (anwll (Lsyl b7_outRead (Lsyl anl anrr))) anlr
							(anw3l p) (anw3l m) (anw3l fd) (anw3l s) (anw3l eq))
						(sylc (!! foldSucc j k v w) (anwll (Lsyl anr anrr)) anr)))))
		(theorem F pub b7_stdoutCons ((M class) (bound u t b e f x r d n set))
			#"((b7_stdout u b /\ bytes_seq b M) /\ (zOp e u t /\ sys_record f x r d e)) -> (f = c1 /\ bytes_seq d n) -> b7_stdout t (bytes_cat d n b)"
			(fresh
				'(exp @ !! opsUse c (Lsyl bytes_materialize (sylc bytes_catSeq anrr (Lsyl anr anll))) @ !!
					b7_outExtend u t b c e f x r d n (anwl (Lsyl anl anll)) (anwl (Lsyl anl anlr))
					(anwl (Lsyl anr anlr)) (anwl anrl) (anwl anrr) anr anr)))
		(theorem F pub b7_stdoutEq ((t set) (A B class)) #"A = B -> (b7_stdout t A <-> b7_stdout t B)"
			(fresh
				'(!! exeqd i @ !! exeqd z @ !! exeqd n @ !! exeqd v @ aneq2d @ aneq1d @ !! exeqd b @ aneq1d
					Teqeq2)))
		(theorem F b7_emptyRight ((D N B class)) #"bytes_seq D N /\ bytes_seq B mz -> bytes_cat D N B = D"
			(fresh
				'(Lmpd
					(!! iald i @ !! iald b @ ibid
						(exp @ !! bytes_catCases j anr anr
							(Lsyl (absurd bytes_noZeroIndex)
								(Lsyl anl (sylc (!! bytes_bound j b) (Lsyl anlr anl) anrl))))
						(La1i bytes_catL)) (sylc (!! bytes_ext i b) (sylc bytes_catSeq anl anr) anl))))
		(theorem F b7_emptyOut
			((bound u t e f x r d n b set) (G (wff u t e f x r d n b)) (D class) (a #"G -> zEmpty u")
				(bb #"G -> b = bytes_empty") (p #"G -> zOp e u t") (m #"G -> sys_record f x r d e")
				(fd #"G -> f = c1") (s #"G -> bytes_seq d n") (eq #"G -> d = D"))
			#"G -> b7_stdout t D"
			'(mpbid
				(Lsyl b7_stdoutEq
					(mEqTrd (Lsyl b7_emptyRight (iand s (mpbird (Lsyl sys_seqCong bb) (La1i bytes_emptySeq))))
						eq))
				(sylc (!! b7_stdoutCons u t b e f x r d n)
					(iand
						(iand (mpbird (Lsyl b7_stdoutEq bb) (Lsyl b7_stdoutNil a))
							(mpbird (Lsyl sys_seqCong bb) (La1i bytes_emptySeq))) (iand p m)) (iand fd s))))
		(theorem F pub b7_stdoutOne ((bound e u t set) (X R D N class))
			#"((sys_writeEvent c1 X R D e /\ zEmpty u) /\ (zOp e u t /\ bytes_seq D N)) -> b7_stdout t D"
			(fresh
				'(!! sys_useEvent f x r d anll @ !! opsUseNat n (Lsyl bytes_nat (anwl anrr)) @ !! opsUse b
					(La1i (!! emptySet b)) @ !! b7_emptyOut u t e f x r d n b (anw3l anlr)
					(Lsyl mZeroBridge anr) (anw3l anrl) (anwll anrr) (anwll (Lsyl an3l anrl))
					(mpbird (Lsyl sys_seqLen (anwl anrr))
						(mpbird (Lsyl sys_seqCong (anwll (Lsyl anr anrl))) (anw3l anrr)))
					(anwll (Lsyl anr anrl)))))))
