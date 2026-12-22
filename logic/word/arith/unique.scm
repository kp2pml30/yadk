# Subtraction mod M and the quotient by M have 1 result
(define-library (logic word arith unique)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic word arith laws) F) logic/word/arith/laws:))
	(export F)
	(begin
		(define F (unit "logic/word/arith/unique"))
		(import-unit F logic/word/arith/laws:F)
		# Cancellation of an addend mod M, and with it the subtraction mod M has 1 result
		(theorem F word_modCancel
			((G wff) (M A B C class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(m #"G -> word_modEq M (pAdd A C) (pAdd B C)"))
			#"G -> word_modEq M A B"
			(let* ((nk '(Lsyl indNatCv (Lsyl anll anr))) (nl '(Lsyl indNatCv (Lsyl anlr anr)))
					(km `(sylc pMulNat ,nk (anwl nm))) (lm `(sylc pMulNat ,nl (anwl nm)))
					(nx `(sylc pAddNat ,km (anwl na))) (ny `(sylc pAddNat ,lm (anwl nb))))
				`(!! word_modElim k l m @ word_modI ,nk ,nl @
					Lmpd
						(mEqTrd (Daddcom (anwl nc) ,nx)
							(mEqTrd (Daddass ,km (anwl na) (anwl nc))
								(mEqTrd anrr (mEqTrd (opsSym (Daddass ,lm (anwl nb) (anwl nc))) (Daddcom ,ny (anwl nc))))))
						(Lmpd (anwl nc) (Lmpd ,ny (Lsyl word_cancel ,nx))))))
		(theorem F pub word_subUniqueD
			((G wff) (M X A B C class) (nm #"G -> pNat M") (nx #"G -> pNat X") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nc #"G -> pNat C") (la #"G -> paLT A M") (lb #"G -> paLT B M") (ra #"G -> paRem (pAdd A C) M X")
				(rb #"G -> paRem (pAdd B C) M X"))
			#"G -> A = B"
			'(word_canon nm na nb la lb
				(word_modCancel nm na nb nc
					(word_modTr nm (sylc pAddNat na nc) nx (sylc pAddNat nb nc)
						(word_modSym (word_modRem nm (sylc pAddNat na nc) ra)) (word_modRem nm (sylc pAddNat nb nc) rb)))))
		# The quotient by M has 1 value
		(theorem F word_quoPos
			((G H wff) (M A B D class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (lt #"G -> paLT A M") (e #"G -> A = pAdd (pMul (ms D) M) B"))
			#"G -> H"
			'(word_noUp na (sylc pAddNat (sylc pMulNat nd nm) nb) lt @ mEqTrd
				(opsSym (Daddass nm (sylc pMulNat nd nm) nb)) @ mEqTrd
				(Lsyl Taddeq1 (mEqTrd (Daddcom nm (sylc pMulNat nd nm)) (opsSym (DmulS1 nd nm)))) (opsSym e)))
		(theorem F word_quoDiff
			((G wff) (M A B D K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (nk #"G -> pNat K") (lt #"G -> paLT A M") (e #"G -> A = pAdd (pMul D M) B")
				(h #"G -> pAdd K D = L"))
			#"G -> K = L"
			'(Lmpd (Lsyl word_splitNat nd) @ eord
				(exp @ opsSym @ mEqTrd (opsSym (anwl h)) @ mEqTrd (Lsyl Taddeq2 anr) (Dadd02 (anwl nk))) @ !!
				opsElim d @ exp @ word_quoPos (anwl nm) (anwl na) (anwl nb) (Lsyl indNatCv anrl)
				(anwl lt) (mEqTrd (anwl e) (Lsyl Taddeq1 (Lsyl Tmuleq1 anrr)))))
		(theorem F word_quoLe
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (lt #"G -> paLT A M") (e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B")
				(le #"G -> word_le K L"))
			#"G -> K = L"
			'(!! opsUse d le @ word_quoDiff (anwl nm) (anwl na) (anwl nb) (Lsyl indNatCv anrl) (anwl nk) (anwl lt)
				(word_canonReduce (anwl nm) (anwl na) (anwl nb) (anwl nk) (Lsyl indNatCv anrl) (anwl e) anrr) anrr))
		(theorem F word_quoW
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (nl #"G -> pNat L") (la #"G -> paLT A M") (lb #"G -> paLT B M")
				(e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B"))
			#"G -> K = L"
			'(Lmpd (sylc word_cmpLe nl nk) @ eorda
				(word_quoLe (anwl nm) (anwl na) (anwl nb) (anwl nk) (anwl la) (anwl e) anr)
				(opsSym (word_quoLe (anwl nm) (anwl nb) (anwl na) (anwl nl) (anwl lb) (opsSym (anwl e)) anr))))
		(theorem F pub word_quoUniqueD
			((G wff) (X K Q R class) (bound r s set) (nk #"G -> pNat K") (nq #"G -> pNat Q") (nr #"G -> pNat R")
				(a #"G -> E. r (finiteNat r /\ paLT r K /\ pAdd (pMul Q K) r = X)")
				(b #"G -> E. s (finiteNat s /\ paLT s K /\ pAdd (pMul R K) s = X)"))
			#"G -> Q = R"
			'(!! opsUse r a @ !! opsUse s (Lsyl b anl) @
				word_quoW (Lsyl nk (Lsyl anl anl)) (Lsyl indNatCv (Lsyl anl (Lsyl anl (Lsyl anr anl))))
					(Lsyl indNatCv (Lsyl anl (Lsyl anl anr))) (Lsyl nq (Lsyl anl anl)) (Lsyl nr (Lsyl anl anl))
					(Lsyl anr (Lsyl anl (Lsyl anr anl))) (Lsyl anr (Lsyl anl anr))
					(mEqTrd (Lsyl anr (Lsyl anr anl)) (opsSym (Lsyl anr anr)))))))
