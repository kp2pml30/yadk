# Transpiled once from R2.3.2-hello/stage/R1.1.1/concrete/payload.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 concrete payload)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 tags) F) R2.3.2-hello/stage/R1.1.1/tags:)
		(prefix (only (R1.1.1 byte) F) R1.1.1/byte:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/concrete/payload"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/tags:F)
		(import-unit F R1.1.1/byte:F)
		(def F word_numAt ((M class) (l x set)) wff #"word_below M x /\ x = l")
		(def F word_ltAt ((M class) (a b set)) wff #"word_below M a /\ word_below M b /\ paLT a b")
		(def F word_byteAt ((M class) (a i b set)) wff #"word_below M a /\ word_octet a i b")
		(def F word_zextAt ((M N class) (a b set)) wff #"word_below M a /\ word_below N b /\ a =s b")
		(theorem F word_asClass ((G wff) (a b set) (h #"G -> a =s b")) #"G -> a = b"
			'(Lsyl (bi2i mSetEq) h))
		(theorem F word_belowCong ((M class) (a b set)) #"a =s b -> (word_below M a <-> word_below M b)"
			'(aneqd opsFiniteEq (Lsyl word_ltCongL (word_asClass Lid))))
		(theorem F word_numAtCong ((G wff) (M class) (a b x y set) (h #"G -> a =s x") (k #"G -> b =s y"))
			#"G -> (word_numAt M a b <-> word_numAt M x y)"
			'(aneqd (Lsyl word_belowCong k) (Teqeqd (word_asClass k) (word_asClass h))))
		(theorem F word_paLtRight ((A B C class)) #"B = C -> (paLT A B <-> paLT A C)"
			(fresh '(!! exeqd d @ aneq2d Teqeq2)))
		(theorem F word_ltAtCong ((G wff) (M class) (a b x y set) (h #"G -> a =s x") (k #"G -> b =s y"))
			#"G -> (word_ltAt M a b <-> word_ltAt M x y)"
			'(aneqd (aneqd (Lsyl word_belowCong h) (Lsyl word_belowCong k))
				(bitrd (Lsyl word_ltCongL (word_asClass h)) (Lsyl word_paLtRight (word_asClass k)))))
		(theorem F word_addAtCong
			((G wff) (M class) (a b c x y z set) (h #"G -> a =s x") (k #"G -> b =s y") (l #"G -> c =s z"))
			#"G -> (word_addAt M a b c <-> word_addAt M x y z)"
			'(aneqd (aneqd (aneqd (Lsyl word_belowCong h) (Lsyl word_belowCong k)) (Lsyl word_belowCong l))
				(bitrd (Lsyl word_remCongT (Taddeqd (word_asClass h) (word_asClass k)))
					(Lsyl word_remCongR (word_asClass l)))))
		(theorem F word_subAtCong
			((G wff) (M class) (a b c x y z set) (h #"G -> a =s x") (k #"G -> b =s y") (l #"G -> c =s z"))
			#"G -> (word_subAt M a b c <-> word_subAt M x y z)"
			'(word_addAtCong k l h))
		(theorem F word_byteAtCong
			((G wff) (M class) (a b c x y z set) (h #"G -> a =s x") (k #"G -> b =s y") (l #"G -> c =s z"))
			#"G -> (word_byteAt M a b c <-> word_byteAt M x y z)"
			'(aneqd (Lsyl word_belowCong h) (word_octetCong h k l)))
		(theorem F word_zextAtCong ((G wff) (M N class) (a b x y set) (h #"G -> a =s x") (k #"G -> b =s y"))
			#"G -> (word_zextAt M N a b <-> word_zextAt M N x y)"
			'(aneqd (aneqd (Lsyl word_belowCong h) (Lsyl word_belowCong k))
				(bitrd (Lsyl eqeq1 h) (Lsyl eqeq2 k))))
		(def F word_select ((n class) (P Q R wff)) wff #"n = c1 /\ P \/ n = c8 /\ Q \/ n = c64 /\ R")
		(theorem F word_selectCong
			((G wff) (n m class) (P Q R U V W wff) (e #"G -> n = m") (p #"G -> (P <-> U)")
				(q #"G -> (Q <-> V)") (r #"G -> (R <-> W)"))
			#"G -> (word_select n P Q R <-> word_select m U V W)"
			'(oreqd (oreqd (aneqd (Teqeq1d e) p) (aneqd (Teqeq1d e) q)) (aneqd (Teqeq1d e) r)))
		(theorem F word_notBranch ((G P Q wff) (ne #"~ G")) #"G /\ P -> Q"
			'(Lsyl (absurd ne) anl))
		(theorem F word_select1 ((P Q R wff)) #"word_select c1 P Q R <-> P"
			'(ibii (eori (eori anr (word_notBranch word_width1Ne8)) (word_notBranch word_width1Ne64))
				(orld (orld (iand (La1i mEqId) Lid)))))
		(theorem F word_select8 ((P Q R wff)) #"word_select c8 P Q R <-> Q"
			'(ibii
				(eori (eori (word_notBranch (mt gSym word_width1Ne8)) anr) (word_notBranch word_width8Ne64))
				(orld (orrd (iand (La1i mEqId) Lid)))))
		(theorem F word_select64 ((P Q R wff)) #"word_select c64 P Q R <-> R"
			'(ibii
				(eori
					(eori (word_notBranch (mt gSym word_width1Ne64))
						(word_notBranch (mt gSym word_width8Ne64))) anr) (orrd (iand (La1i mEqId) Lid))))))
