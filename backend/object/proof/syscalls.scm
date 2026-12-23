# What a system call and a forget may do in another memory, and their results
(define-library (backend object proof syscalls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(backend object proof tac)
		(prefix (only (backend object proof calls) F) backend/object/proof/calls:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/syscalls"))
		(import-unit F backend/object/proof/calls:F)
		(define V 'xSetS)
		(define top (- (expt 2 64) 1))

		# --Sets
		(theorem F obl_isSet ((A B class)) #"A = B -> xSet B -> xSet A" (named '(exp (Lmpd anr (!! eximd q1 (exp (mEqTrd anr (opsSym anll))))))))
		(theorem F obl_natFin ((b set)) #"pNat b -> finiteNat b" '(!! eex n (mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(theorem F obl_seqFin ((W K class) (bound j b set)) #"bytes_seq W K -> A. j A. b (bytes_at W j b -> finiteNat b)"
			`(!! iald j (!! iald b (exp (Lsyl obl_natFin (word_belowNat (Lsyl anr (Lmpd anr (Lsyl bytes_bound anl)))))))))
		(theorem F obl_repFin ((K class) (bound j b set)) #"A. j A. b (bytes_at (seq_rep mz K) j b -> finiteNat b)"
			'(!! ax_gen j (!! ax_gen b (Lsyl obl_natFin (Lsyl (mpbird (Lsyl bNatCong Lid) (La1i pZeroNat)) (Lsyl anr (bi1i seq_repAt)))))))
		(theorem F pub obl_forgetSet ((M A K X class) (hM #"xSet M")) #"pNat A -> mem_raw_forgetRel M A K X -> xSet X"
			(named `(exp (Lmpd (Lsyl anr anr) (!! opsElim w (exp (sylc obl_isSet anrr
				(sylc (!! abp_writeSet j b hM) anll (Lsyl (!! obl_seqFin j b) anrl)))))))))
		(theorem F obl_readForget ((M F A K R X E class)) #"linux_amd64_readRel M F A K R X E -> mem_raw_forgetRel M A K X"
			(named '(iand anl (Lsyl (!! eximi w (!! eex d anl)) anr))))
		(theorem F pub obl_readSet ((M F A K R X E class) (hM #"xSet M")) #"pNat A -> linux_amd64_readRel M F A K R X E -> xSet X"
			'(exp (sylc (obl_forgetSet hM) anl (Lsyl obl_readForget anr))))
		(theorem F pub obl_mmapSet ((M K R X class) (hM #"xSet M")) #"linux_amd64_mmapRel M K R X -> xSet X"
			(named `(eori (sylc obl_isSet anr (La1i hM))
				(sylc obl_isSet anrr (sylc (!! abp_writeSet j b hM) anll (La1i (!! obl_repFin j b)))))))

		# --An op done in N, in M: the octets are the same
		(theorem F obl_forgetAt ((N M A K X class) (bound w set))
			#"mem_raw_writable M A K -> mem_raw_forgetRel N A K X -> E. w mem_raw_forgetRel M A K (seq_write M A w K)"
			(named `(exp (Lmpd (Lsyl anr anr) (!! eximd w (exp (iand anll
				(!! xPut v xSetS (iand (mpbird (Lsyl xSeqC anr) (Lsyl anrl anl)) (Lsyl congr_seq_write
					(iand ,same (iand ,same (iand (opsSym anr) ,same)))))))))))))
		(theorem F pub obl_forgetCan ((N A K X class) (m set) (bound y set))
			#"pNat A -> mem_raw_writable m A K -> mem_raw_forgetRel N A K X -> E. y mem_raw_forgetRel m A K y"
			`(exp (exp (Lmpd (sylc (!! obl_forgetAt w) anlr anr) (!! opsElim w (exp
				(Lmpd (sylc (obl_forgetSet xSetS) (Lsyl anll anl) anr)
					(!! eximd y (exp (mpbird (Lsyl congr_mem_raw_forgetRel (iand ,same (iand ,same (iand ,same anr)))) anlr))))))))))
		(theorem F obl_readAt ((N M F A K R X E class) (bound w set))
			#"mem_raw_writable M A K -> linux_amd64_readRel N F A K R X E -> E. w linux_amd64_readRel M F A K R (seq_write M A w K) E"
			(named
				`(exp (Lmpd (Lsyl anr anr) (!! eximd w (!! opsElim d (exp (iand anll
					(!! xPut v xSetS (!! xPut e xSetS (iand
						(iand (mpbird (Lsyl xSeqC anlr) (Lsyl anll ,(at 3 1)))
							(Lsyl congr_seq_write (iand ,same (iand ,same (iand (opsSym anlr) ,same)))))
						(iand
							(mEqTrd (Lsyl anrl ,(at 3 1))
								(Lsyl congr_linux_amd64_readEvent (iand ,same (iand ,same (iand ,same (opsSym anr))))))
							(mpbird
								(oreqd (aneq2d (bitrd (Lsyl Teqeq1 anr)
										(Lsyl Teqeq2 (Lsyl congr_bytes_slice (iand anlr (iand ,same ,same))))))
									(aneq2d (Lsyl Teqeq1 anr)))
								(Lsyl anrr ,(at 3 1)))))))))))))))
		(theorem F pub obl_readCan ((N F A K R X E class) (m set) (bound y set))
			#"pNat A -> mem_raw_writable m A K -> linux_amd64_readRel N F A K R X E -> E. y linux_amd64_readRel m F A K R y E"
			`(exp (exp (Lmpd (sylc (!! obl_readAt w) anlr anr) (!! opsElim w (exp
				(Lmpd (sylc (obl_readSet xSetS) (Lsyl anll anl) anr)
					(!! eximd y (exp (mpbird (Lsyl congr_linux_amd64_readRel
						(iand ,same (iand ,same (iand ,same (iand ,same (iand ,same (iand anr ,same))))))) anlr))))))))))

		# --Results
		(define nat64 `(iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64))))
		(theorem F obl_ltBits ((R class)) #"pNat R /\ paLT R word_mod64 -> yb_bits u40 R" `(iand (La1i ,nat64) (iand anl (mpbird (La1i (ordLtCongR abp_pow64)) anr))))
		(theorem F obl_bitsWord ((R class)) #"yb_bits u40 R -> pNat R /\ paLT R word_mod64" '(Lsyl (iand anl (mpbid (La1i (ordLtCongR abp_pow64)) anr)) anr))
		(theorem F obl_errorLt ((R C class)) #"(pNat R /\ (pNat C /\ paLT mz C)) -> pAdd R C = u10000000000000000 -> paLT R u10000000000000000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F obl_errorBits ((R class)) #"linux_amd64_error R -> yb_bits u40 R"
			(named `(Lsyl obl_ltBits (iand anl (Lmpd anr (!! opsElim e (exp
				(sylc obl_errorLt (iand anll (iand (word_belowNat (Lsyl anl anrl)) (Lsyl anr anrl))) anrr))))))))
		(theorem F obl_countLt ((K R class)) #"(pNat K /\ pNat R) -> paLT K u10000000000000000 -> ~ paLT K R -> paLT R u10000000000000000" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F obl_countBits ((K R class)) #"yb_bits u40 K -> linux_amd64_count K R -> yb_bits u40 R"
			`(exp (Lsyl obl_ltBits (iand anrl
				(Lmpd anrr (sylc obl_countLt (iand (Lsyl anl (Lsyl obl_bitsWord anl)) anrl) (Lsyl anr (Lsyl obl_bitsWord anl))))))))
		(theorem F pub obl_readBits ((M F A K R X E class)) #"yb_bits u40 K -> linux_amd64_readRel M F A K R X E -> yb_bits u40 R"
			(named `(exp (Lmpd (Lsyl anr anr) (!! opsElim w (!! opsElim d (exp (Lmpd (Lsyl anr anrr)
				(eord (exp (sylc obl_countBits ,(up 3) anrl)) (exp (Lsyl obl_errorBits anrl)))))))))))
		(theorem F pub obl_writeBits ((M F A K R E class)) #"yb_bits u40 K -> linux_amd64_writeRel M F A K R E -> yb_bits u40 R"
			`(exp (Lmpd (Lsyl anr anrr) (eord (exp (sylc obl_countBits anll anr)) (exp (Lsyl obl_errorBits anr))))))
		(theorem F obl_mmapLt ((K R class)) #"(pNat K /\ pNat R) -> ~ paLT u800000000000 (pAdd R K) -> paLT R u10000000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F pub obl_mmapBits ((M K R X class)) #"yb_bits u40 K -> linux_amd64_mmapRel M K R X -> yb_bits u40 R"
			(named `(exp (Lmpd anr (eord (exp (Lsyl obl_errorBits anrl))
				(exp (Lsyl obl_ltBits (iand (Lsyl anl anrl) (sylc obl_mmapLt (iand (Lsyl anl (Lsyl obl_bitsWord anll)) (Lsyl anl anrl)) (Lsyl anr anrl))))))))))

		# --An mmap may always fail
		(theorem F obl_errorAny ((bound r set)) #"E. r linux_amd64_error r"
			(let ((lt (λ (eq a b) `(mpbird (Lsyl ,eq anr) (La1i ,(bkM-lt a b))))))
				(named `(ax_mp ,(num top) (!! eximi r (iand (mpbird (Lsyl bNatCong Lid) (La1i ,(bkM-nat top)))
					(!! xPut e ,(num 1) (iand
						(iand (iand (Lsyl obl_natFin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 1)))) ,(lt 'word_ltCongL 1 4096)) ,(lt 'ordLtCongR 0 1))
						(mEqTrd (mEqTrd (Lsyl Taddeq1 anl) (Lsyl Taddeq2 anr)) (La1i ,(bkM-add top 1)))))))))))
		(theorem F pub obl_mmapCan ((M K class) (bound r set)) #"E. r linux_amd64_mmapRel M K r M" (named `(ax_mp obl_errorAny (!! eximi r (orld (iand Lid ,same))))))
		))
