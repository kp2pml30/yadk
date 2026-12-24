# A window of the arena that goes to the memory of the ghost
(define-library (backend collector proof moved)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(prefix (only (backend collector proof cells) F) backend/collector/proof/cells:)
		(prefix (only (backend object proof fresh) F) backend/object/proof/fresh:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/moved"))
		(import-unit F backend/collector/proof/cells:F)
		(import-unit F backend/object/proof/fresh:F)
		(define str string-append)
		(define cut "(seq_write W A mz K)")
		(define add "(seq_write N A (bytes_slice W A K) K)")
		(def F cga_moved ((W N A K V U class)) wff (str "V = " cut " /\\ U = " add))

		(theorem F cga_cutAt ((W A K class) (i b set)) (str "bytes_at " cut #" i b <-> ~ seq_win A K i /\ bytes_at W i b")
			(named '(bitr (!! seq_writeAt j) (ibii (eori (!! eex j (Lsyl obl_atNone anr)) Lid) orr))))
		(theorem F cga_sliceTo ((W A K class) (b set) (bound i j set)) #"(word_below K j /\ pAdd A j = i) /\ bytes_at (bytes_slice W A K) j b -> seq_win A K i /\ bytes_at W i b"
			'(iand (Lsyl (!! iex j) anl) (mpbid (abp_ix anll anlr) anr)))
		(theorem F cga_sliceFrom ((W A K class) (b set) (bound i j set)) #"seq_win A K i /\ bytes_at W i b -> E. j ((word_below K j /\ pAdd A j = i) /\ bytes_at (bytes_slice W A K) j b)"
			'(Lmpd anl (!! eximd j (exp (iand anr (mpbird (abp_ix (Lsyl anl anr) (Lsyl anr anr)) anlr))))))
		(theorem F cga_addAt ((N W A K class) (b set) (bound i set)) (str "bytes_at " add #" i b <-> seq_win A K i /\ bytes_at W i b \/ ~ seq_win A K i /\ bytes_at N i b")
			(named '(bitr (!! seq_writeAt j) (ibii (eori (Lsyl orl (!! eex j (!! cga_sliceTo i j))) orr) (eori (Lsyl orl (!! cga_sliceFrom i j)) orr)))))

		(define given #"obl_split M N W /\ (pNat A /\ mem_raw_readable W A K)")
		(theorem F cga_off ((M N W A K class)) (str given " -> obl_apart N A K")
			(mps 'obl_winIn '(iand (Lsyl obl_splitSym anl) anrl) 'anrr))
		(theorem F cga_or ((m n w s wff)) #"(m <-> n \/ w) /\ (s -> ~ n) -> (m <-> (s /\ w \/ ~ s /\ n) \/ (~ s /\ w))"
			`(ibid
				(exp (Lmpd (mpbid anll anr) (eord
					(exp (orld (orrd (iand (mtd (Lsyl notnot1 anr) (Lsyl anr anll)) anr))))
					(exp (casesd (exp (orld (orld (iand anr anlr)))) (exp (orrd (iand anr anlr))))))))
				(eord (eord (exp (mpbird anll (orrd (Lsyl anr anr)))) (exp (mpbird anll (orld (Lsyl anr anr))))) (exp (mpbird anll (orrd (Lsyl anr anr)))))))
		(theorem F cga_apartOne ((W A K class) (bound i b set)) #"obl_apart W A K -> seq_win A K i -> ~ bytes_at W i b"
			'(exp (mtd (imp obl_apartAt) (La1i (!! iex b)))))
		(theorem F cga_split1 ((M N W A K class)) (str given " -> obl_split M " add " " cut)
			(named `(!! iald i (iand
				(!! iald b (bitrd (Lsyl cga_or (iand (Lsyl (Lsyl anl obl_at) anl) (Lsyl (!! cga_apartOne i b) cga_off)))
					(La1i (bicom (oreqi cga_addAt cga_cutAt)))))
				(casesd
					(exp (mtd (Lsyl notnot1 anr) (La1i (Lsyl (!! eex b (Lsyl anl (bi1i cga_cutAt))) anr))))
					(exp (mtd (Lsyl (Lsyl anr (!! obl_at i b)) (Lsyl anl anl)) (animd
						(!! eximd b (exp (Lmpd (Lsyl (bi1i cga_addAt) anr) (eord (exp (sylc absurd anllr anrl)) (La1i anr)))))
						(La1i (!! eximi b (Lsyl anr (bi1i cga_cutAt))))))))))))
		(theorem F pub cga_movedSplit ((M N W A K V U class)) (str given " -> cga_moved W N A K V U -> obl_split M U V")
			`(exp (mpbird ,(congr 'congr_obl_split same '(Lsyl anr anr) '(Lsyl anl anr)) (Lsyl cga_split1 anl))))
		(theorem F cga_apartBeside ((N H E A K class)) #"obl_split N H E -> obl_apart N A K -> obl_apart H A K"
			(named '(exp (!! iald i (exp (mtd (Lsyl (imp obl_apartAt) (iand anlr anr)) (!! eximd b (exp (mpbird (Lsyl anl (Lsyl obl_at (Lsyl anl anll))) (orld anr))))))))))
		(theorem F pub cga_movedBeside ((M N W H E A K V U class))
			#"(obl_split M N W /\ obl_split N H E) /\ (pNat A /\ mem_raw_readable W A K) -> cga_moved W N A K V U -> obl_split U H (seq_write E A (bytes_slice W A K) K)"
			`(exp (mpbird ,(congr 'congr_obl_split '(Lsyl anr anr) same same) (Lsyl obl_splitSym
				,(mps 'obl_writeIn '(Lsyl obl_splitSym (Lsyl anr anll)) (mps 'cga_apartBeside '(Lsyl anr anll) '(Lsyl cga_off (iand (Lsyl anl anll) anlr))))))))
		(theorem F cga_natFin ((b set)) #"pNat b -> finiteNat b" (quote (!! eex n (mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))))
		(theorem F pub cga_movedSets ((W N A K class) (bound v u set) (hW "xSet W") (hN "xSet N"))
			#"pNat A /\ mem_raw_readable W A K -> E. v E. u cga_moved W N A K v u"
			(named `(Lmpd ,(mps '(!! abp_writeSet j b hW) 'anl '(La1i (!! ax_gen j (!! ax_gen b obl_atNone)))) (!! eximd v (exp
				(Lmpd ,(mps '(!! abp_writeSet j b hN) 'anll '(!! iald j (!! iald b (exp (Lsyl cga_natFin (word_belowNat (Lsyl anr (sylc bytes_bound (Lsyl anr anll) anr))))))))
					(!! eximd u (exp (iand anlr anr)))))))))
		))
