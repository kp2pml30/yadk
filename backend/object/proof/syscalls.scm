# What a system call and a forget may do in another memory, and their results
(define-library (backend object proof syscalls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(backend object proof tac)
		(only (backend object proof simtac) elim)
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
		(theorem F pub obl_mmapSet ((M K R X class) (hM #"xSet M")) #"linux_amd64_mmapRel M K R X -> xSet X"
			(named `(eori (sylc obl_isSet anr (La1i hM))
				(sylc obl_isSet anrr (sylc (!! abp_writeSet j b hM) (Lsyl anl anll) (La1i (!! obl_repFin j b)))))))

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
		# A read: in the context ((the address /\ the window) /\ the read) with 1 fact more, the next memory y is SET, by IS. REL
		# proves the read in M, and SPLIT, with the split of N as 1 more fact, that of the next memories
		(define (next-is set rel split)
			`(Lmpd ,set (!! eximd y (exp (iand ,rel (exp (mpbird (Lsyl congr_obl_split (iand ,(car split) (iand ,(at 3 2) ,same))) ,(cdr split))))))))
		# it moved octets, its names NAMES, the octets w first: WRAP gives the read from what it is for these
		(define (moved names wrap)
			(let ((octets (pth (at 2 1) 'anl)))
				(elim names
					(next-is `(sylc (!! abp_writeSet j b hM) ,(pth (up 1) 'anl 'anl) (Lsyl (!! obl_seqFin j b) ,(pth (at 1 1) 'anl 'anl)))
						(wrap (ex names `(iand (iand ,(fst octets) anr) ,(pth (at 2 1) 'anr))))
						(cons same `(Lsyl obl_wrote (iand (iand (iand anr ,(pth (up 3) 'anl 'anl)) ,(pth (up 3) 'anl 'anr)) ,(pth (at 3 1) 'anl 'anr))))))))
		(theorem F pub obl_readAny ((W N M F A K R X E class) (bound y set) (hM #"xSet M"))
			#"pNat A /\ mem_raw_writable M A K -> linux_amd64_readRel N F A K R X E -> E. y (linux_amd64_readRel M F A K R y E /\ (obl_split N M W -> obl_split X y W))"
			(named `(exp (Lmpd (Lsyl anr anr) ,(moved '(w d) (λ (p) `(iand ,(pth (up 2) 'anl 'anr) ,p)))))))
		(theorem F pub obl_listAny ((W N M F A K R X E class) (bound y set) (hM #"xSet M"))
			#"pNat A /\ mem_raw_writable M A K -> linux_amd64_listRel N F A K R X E -> E. y (linux_amd64_listRel M F A K R y E /\ (obl_split N M W -> obl_split X y W))"
			(named `(exp (Lmpd anr (!! opsElim d (exp (Lmpd (sylc (!! obl_readAny y hM) anll anrl)
				(!! eximd y (exp (iand (Lsyl (!! iex d) (iand anrl ,(pth (up 1) 'anr 'anr))) anrr))))))))))
		(theorem F pub obl_listWindow ((M F A K R X E class)) #"linux_amd64_listRel M F A K R X E -> mem_raw_readable M A K" (named '(!! eex d (Lsyl anl anl))))
		(theorem F pub obl_fdReadAny ((W N M F A K R X E class) (bound y set) (hM #"xSet M"))
			#"pNat A /\ mem_raw_writable M A K -> wasip1_readRel N F A K R X E -> E. y (wasip1_readRel M F A K R y E /\ (obl_split N M W -> obl_split X y W))"
			(let ((asks (λ (p) `(iand (iand ,(pth (up 2) 'anr 'anl 'anl) ,(pth (up 2) 'anl 'anr)) ,p))) (none (at 2 1)))
				(named `(exp (Lmpd (Lsyl anr anr) (eord
					,(elim '(e) (next-is '(La1i hM) (asks `(orld ,(ex '(e) `(iand ,(fst none) (iand anr ,(pth none 'anr 'anr))))))
						(cons (pth (at 3 1) 'anr 'anl) 'anr)))
					,(moved '(w s l) (λ (p) (asks `(orrd ,p))))))))))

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
		(theorem F pub obl_listBits ((M F A K R X E class)) #"yb_bits u40 K -> linux_amd64_listRel M F A K R X E -> yb_bits u40 R"
			(named `(exp (Lmpd anr (!! opsElim d (exp (sylc obl_readBits anll anrl)))))))
		(theorem F pub obl_askBits ((M C X Y Z W R E class)) #"linux_amd64_askRel M C X Y Z W R E -> yb_bits u40 R" '(Lsyl obl_ltBits ask_relWord))
		(theorem F pub obl_writeBits ((M F A K R E class)) #"yb_bits u40 K -> linux_amd64_writeRel M F A K R E -> yb_bits u40 R"
			`(exp (Lmpd (Lsyl anr anrr) (eord (exp (sylc obl_countBits anll anr)) (exp (Lsyl obl_errorBits anr))))))
		(theorem F obl_fdErrorBits ((R X class)) #"wasip1_error R X -> yb_bits u40 R"
			`(Lsyl obl_ltBits (iand anl
				(sylc obl_errorLt (iand anl (iand ,(pth 'anr 'anl 'anl 'anl 'anr 'anl) ,(pth 'anr 'anl 'anl 'anr))) ,(pth 'anr 'anr)))))
		(theorem F obl_eventCount ((D F W K S L class)) #"wp1_event D F W K S L -> linux_amd64_count K S" (pth 'anl 'anr))
		(theorem F obl_replyBits ((K S L R E class)) #"yb_bits u40 K /\ linux_amd64_count K S -> wasip1_reply S L R E -> yb_bits u40 R"
			(named `(exp (Lmpd anr (eord
				(exp (mpbird (Lsyl congr_yb_bits (iand ,same anrl)) (sylc obl_countBits ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr))))
				,(elim '(e) '(Lsyl obl_fdErrorBits anrl)))))))
		(theorem F pub obl_fdReadBits ((M F A K R X E class)) #"yb_bits u40 K -> wasip1_readRel M F A K R X E -> yb_bits u40 R"
			(named `(exp (Lmpd (Lsyl anr anr) (eord ,(elim '(e) '(Lsyl obl_fdErrorBits anrl))
				,(elim '(w s l) `(sylc obl_replyBits (iand anll (Lsyl obl_eventCount ,(pth 'anr 'anr 'anl))) ,(pth 'anr 'anr 'anr))))))))
		(theorem F pub obl_fdWriteBits ((M F A K R E class)) #"yb_bits u40 K -> wasip1_writeRel M F A K R E -> yb_bits u40 R"
			(named `(exp (Lmpd (Lsyl anr anr) (eord ,(elim '(e) '(Lsyl obl_fdErrorBits anrl))
				,(elim '(s l) '(sylc obl_replyBits (iand anll (Lsyl obl_eventCount anrl)) anrr)))))))
		(theorem F obl_mmapLt ((K R class)) #"(pNat K /\ pNat R) -> ~ paLT u800000000000 (pAdd R K) -> paLT R u10000000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F pub obl_mmapBits ((M K R X class)) #"yb_bits u40 K -> linux_amd64_mmapRel M K R X -> yb_bits u40 R"
			(named `(exp (Lmpd anr (eord (exp (Lsyl obl_errorBits anrl))
				(exp (Lsyl obl_ltBits (iand (Lsyl anll anrl) (sylc obl_mmapLt (iand (Lsyl anl (Lsyl obl_bitsWord anll)) (Lsyl anll anrl)) (Lsyl anr anrl))))))))))

		# --An mmap may always fail
		(theorem F obl_errorAny ((bound r set)) #"E. r linux_amd64_error r"
			(let ((lt (λ (eq a b) `(mpbird (Lsyl ,eq anr) (La1i ,(bkM-lt a b))))))
				(named `(ax_mp ,(num top) (!! eximi r (iand (mpbird (Lsyl bNatCong Lid) (La1i ,(bkM-nat top)))
					(!! xPut e ,(num 1) (iand
						(iand (iand (Lsyl obl_natFin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 1)))) ,(lt 'word_ltCongL 1 4096)) ,(lt 'ordLtCongR 0 1))
						(mEqTrd (mEqTrd (Lsyl Taddeq1 anl) (Lsyl Taddeq2 anr)) (La1i ,(bkM-add top 1)))))))))))
		(theorem F pub obl_mmapCan ((M K class) (bound r set)) #"E. r linux_amd64_mmapRel M K r M" (named `(ax_mp obl_errorAny (!! eximi r (orld (iand Lid ,same))))))
		))
