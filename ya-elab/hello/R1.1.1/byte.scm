# Transpiled from R1.1.1/byte.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.1.1 byte)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.1.1 widths) F) R1.1.1/widths:)
		(prefix (only (hello R1.1.1 arith rem) F) R1.1.1/arith/rem:))
	(export F)
	(begin
		(define F (unit "R1.1.1/byte.mm1"))
		(import-unit F R1.1.1/widths:F)
		(import-unit F R1.1.1/arith/rem:F)
		(def F word_div ((X K Q class) (dummy r set)) wff
			#"E. r (finiteNat r /\ paLT r K /\ pAdd (pMul Q K) r = X)")
		(def F word_octet ((x i b set) (dummy k q set)) wff
			#"finiteNat x /\ finiteNat i /\ finiteNat b /\ ((zEmpty i /\ paRem x word_mod8 b) \/ (~ zEmpty i /\ E. k E. q (finiteNat k /\ finiteNat q /\ word_power word_mod8 i k /\ word_div x k q /\ paRem q word_mod8 b)))")
		(theorem F word_divCong ((A B K Q class)) #"A = B -> (word_div A K Q <-> word_div B K Q)"
			(fresh '(!! exeqd r @ aneq2d Teqeq2)))
		(theorem F word_powerIndex ((B class) (i j k set))
			#"i =s j -> (word_power B i k <-> word_power B j k)"
			(fresh '(!! exeqd u @ aneq2d foldL)))
		(theorem F word_octetCong
			((G wff) (x i b y j c set) (hx #"G -> x =s y") (hi #"G -> i =s j") (hb #"G -> b =s c"))
			#"G -> (word_octet x i b <-> word_octet y j c)"
			(fresh
				'(aneqd (aneqd (aneqd (Lsyl bFin hx) (Lsyl bFin hi)) (Lsyl bFin hb))
					(oreqd
						(aneqd (Lsyl emptyArg hi)
							(bitrd (Lsyl word_remCongT (Lsyl (bi2i mSetEq) hx))
								(Lsyl word_remCongR (Lsyl (bi2i mSetEq) hb))))
						(aneqd (noteqd (Lsyl emptyArg hi))
							(!! exeqd k @ !! exeqd q @ aneqd
								(aneqd (aneq2d (Lsyl word_powerIndex hi)) (Lsyl word_divCong (Lsyl (bi2i mSetEq) hx)))
								(Lsyl word_remCongR (Lsyl (bi2i mSetEq) hb))))))))
		(theorem F word_remSelfD
			((G wff) (X M class) (nx #"G -> pNat X") (nm #"G -> pNat M") (lt #"G -> paLT X M"))
			#"G -> paRem X M X"
			'(iand lt (word_quoI (La1i pZeroNat) (mEqTrd (Lsyl Taddeq1 (Dmul01 nm)) (Dadd01 nx)))))
		(theorem F pub word_octetZero ((x set) (bound i set))
			#"zEmpty i -> word_below word_mod8 x -> word_octet x i x"
			(fresh
				'(exp @ iand (iand (iand anrl (Lsyl finiteZero anl)) anrl)
					(orld (iand anl (word_remSelfD (Lsyl indNatCv anrl) (La1i word_mod8Nat) anrr))))))))
