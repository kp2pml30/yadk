# Transpiled once from R3.1.1/stage/R2.2-zf.1a/words/le.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1a words le)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1a words arith) F) R3.1.1/stage/R2.2-zf.1a/words/arith:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1a/words/le"))
		(import-unit F R3.1.1/stage/R2.2-zf.1a/words/arith:F)
		# `x = q * 256 + b` with `b` an octet: one little-endian digit
		(def F wasm_leStep ((x b q set)) wff
			#"word_below word_mod8 b /\ finiteNat q /\ pAdd (pMul q word_mod8) b = x")
		# Level 0: the empty sequence encodes 0
		(def F wasm_lev0 ((dummy c q set)) class #"relationClass c q (c = bytes_empty /\ q = mz)")
		# One level up: octet `b` in front of a level-`L` encoding of `q` encodes `q * 256 + b`
		(def F wasm_levS ((L class) (dummy b c q t x set)) class
			#"relationClass c x (E. b E. q E. t (c = seq_cons b t /\ wasm_leStep x b q /\ iterEdge t q L))")
		# `L` is a bijection between the octet sequences of length `N` and the naturals below `K`
		(def F wasm_levOk ((L K N class) (dummy c d q r set)) wff
			#"(A. q (word_below K q -> E. c iterEdge c q L)) /\ (A. c A. d A. q (iterEdge c q L -> iterEdge d q L -> c =s d)) /\ (A. c A. q A. r (iterEdge c q L -> iterEdge c r L -> q =s r)) /\ (A. c A. q (iterEdge c q L -> word_below K q /\ bytes_seq c N)) /\ A. c (bytes_seq c N -> E. q iterEdge c q L)")
		(theorem F wasm_bseqCong ((B C N class)) #"B = C -> (bytes_seq B N <-> bytes_seq C N)"
			'(syl5bb seq_bytes (syl6bbr seq_bytes seq_ofCong)))
		(theorem F pub wasm_levE ((L K N class) (q set) (bound c set))
			#"wasm_levOk L K N -> word_below K q -> E. c iterEdge c q L"
			(fresh '(Lsyl (get @ bi1d @ imeqd seq_belowCong @ !! exeqd c edgeR) an4l)))
		(theorem F pub wasm_levU ((L K N class) (c d q set))
			#"wasm_levOk L K N -> iterEdge c q L -> iterEdge d q L -> c =s d"
			(fresh
				'(Lsyl (get @ bi1d @ imeqd edgeR @ imeq1d edgeR) @ Lsyl
					(get @ bi1d @ aleqd @ imeq2d @ imeqd edgeL eqeq2) @ Lsyl
					(get @ bi1d @ aleqd @ aleqd @ imeqd edgeL @ imeq2d eqeq1) an3lr)))
		(theorem F pub wasm_levF ((L K N class) (c q r set))
			#"wasm_levOk L K N -> iterEdge c q L -> iterEdge c r L -> q =s r"
			(fresh
				'(Lsyl (get @ bi1d @ imeq2d @ imeqd edgeR eqeq2) @ Lsyl
					(get @ bi1d @ aleqd @ imeqd edgeR @ imeq2d eqeq1) @ Lsyl
					(get @ bi1d @ aleqd @ aleqd @ imeqd edgeL @ imeq1d edgeL) anllr)))
		(theorem F pub wasm_levB ((L K N class) (c q set))
			#"wasm_levOk L K N -> iterEdge c q L -> word_below K q /\ bytes_seq c N"
			(fresh
				'(Lsyl (get @ bi1d @ imeqd edgeR @ aneq1d seq_belowCong) @ Lsyl
					(get @ bi1d @ aleqd @ imeqd edgeL @ aneq2d @ Lsyl wasm_bseqCong (bi2i mSetEq)) anlr)))
		(theorem F pub wasm_levT ((L K N class) (c set) (bound q set))
			#"wasm_levOk L K N -> bytes_seq c N -> E. q iterEdge c q L"
			(fresh '(Lsyl (get @ bi1d @ imeqd (Lsyl wasm_bseqCong (bi2i mSetEq)) @ !! exeqd q edgeL) anr)))
		(theorem F pub wasm_lev0At ((c q set)) #"iterEdge c q wasm_lev0 <-> c = bytes_empty /\ q = mz"
			(fresh '(!! relationAt x y @ exp @ aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))))
		(theorem F pub wasm_levSAt ((L class) (c x set) (bound b q t set))
			#"iterEdge c x (wasm_levS L) <-> E. b E. q E. t (c = seq_cons b t /\ wasm_leStep x b q /\ iterEdge t q L)"
			(fresh
				'(!! relationAt y z @ exp @ !! exeqd b @ !! exeqd q @ !! exeqd t @ aneq1d @ aneqd
					(Lsyl bEqSet1 anl) @ aneq2d @ Lsyl Teqeq2 @ Lsyl (bi2i mSetEq) anr)))
		(theorem F wasm_stepNat ((x b q set)) #"wasm_leStep x b q -> finiteNat x"
			'(bytes_catFin
				(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anlr) (La1i word_mod8Nat)) (word_belowNat anll))
				anr))
		(theorem F wasm_stepOf ((x b set) (bound q set))
			#"finiteNat b -> paLT b word_mod8 -> paQuo x word_mod8 b -> E. q wasm_leStep x b q"
			'(exp @ !! eximd q @ exp @ iand (iand anl anrl) anrr))
		(theorem F pub wasm_stepTotal ((x set) (bound b q set)) #"finiteNat x -> E. b E. q wasm_leStep x b q"
			(fresh
				'(Lsyl (!! eximi b @ Lmpd (Lsyl anr anr) @ sylc wasm_stepOf anl (Lsyl anl anr)) @ Lsyl
					(!! word_remTotal b word_mod8Nat wasm_zeroLt8) indNatCv)))
		(theorem F wasm_quoLt
			((G H wff) (M Q R B C class) (nm #"G -> pNat M") (nq #"G -> pNat Q") (nb #"G -> pNat B")
				(nc #"G -> pNat C") (lt #"G -> paLT Q R") (bm #"G -> paLT B M")
				(e #"G -> pAdd (pMul Q M) B = pAdd (pMul R M) C"))
			#"G -> H"
			(fresh
				'(!! opsUse d lt @ word_noUp (anwl nb)
					(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc)) (anwl bm) @ opsSym
					@ Lmpd
					(mEqTrd (anwl e) @ mEqTrd (Lsyl Taddeq1 @ Lsyl Tmuleq1 @ opsSym anrr) @ mEqTrd
						(Lsyl Taddeq1 @ Daddmul (Lsyl pSuccNat @ anwl nq) (Lsyl indNatCv anrl) (anwl nm)) @
						mEqTrd (Lsyl Taddeq1 @ Lsyl Taddeq1 @ DmulS1 (anwl nq) (anwl nm)) @ mEqTrd
						(Daddass (sylc pAddNat (sylc pMulNat (anwl nq) (anwl nm)) (anwl nm))
							(sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc))
						(Daddass (sylc pMulNat (anwl nq) (anwl nm)) (anwl nm)
							(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc)))) @ Lmpd
					(sylc pMulNat (anwl nq) (anwl nm)) @ sylc word_cancel (anwl nb)
					(sylc pAddNat (anwl nm)
						(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm)) (anwl nc))))))
		(theorem F wasm_quoUnique
			((G wff) (M Q R B C class) (nm #"G -> pNat M") (nq #"G -> pNat Q") (nr #"G -> pNat R")
				(nb #"G -> pNat B") (nc #"G -> pNat C") (bm #"G -> paLT B M") (cm #"G -> paLT C M")
				(e #"G -> pAdd (pMul Q M) B = pAdd (pMul R M) C"))
			#"G -> Q = R"
			'(Lmpd (sylc word_compare nq nr) @ eord
				(exp @ Lmpd (bytes_leCases (anwl nr) anr) @ eord (exp @ opsSym anr)
					(exp @ wasm_quoLt (anwll nm) (anwll nr) (anwll nc) (anwll nb) anr (anwll cm)
						(opsSym @ anwll e)))
				(exp @ wasm_quoLt (anwl nm) (anwl nq) (anwl nb) (anwl nc) anr (anwl bm) (anwl e))))
		(theorem F pub wasm_stepUnique ((x b q c r set))
			#"wasm_leStep x b q -> wasm_leStep x c r -> b =s c /\ q =s r"
			'(exp @ iand
				(Lsyl (bi1i mSetEq) @ Lmpd
					(iand (Lsyl anr @ Lsyl anll anr)
						(word_quoI (Lsyl indNatCv @ Lsyl anlr anr) (Lsyl anr anr))) @ Lmpd
					(iand (Lsyl anr @ Lsyl anll anl)
						(word_quoI (Lsyl indNatCv @ Lsyl anlr anl) (Lsyl anr anl))) @ sylc
					(word_remUnique word_mod8Nat) (word_belowNat @ Lsyl anll anl)
					(word_belowNat @ Lsyl anll anr))
				(Lsyl (bi1i mSetEq) @ wasm_quoUnique (La1i word_mod8Nat) (Lsyl indNatCv @ Lsyl anlr anl)
					(Lsyl indNatCv @ Lsyl anlr anr) (word_belowNat @ Lsyl anll anl)
					(word_belowNat @ Lsyl anll anr) (Lsyl anr @ Lsyl anll anl) (Lsyl anr @ Lsyl anll anr)
					(mEqTrd (Lsyl anr anl) (opsSym @ Lsyl anr anr)))))
		(theorem F wasm_stepBound
			((G wff) (K class) (x b q set) (st #"G -> wasm_leStep x b q") (lt #"G -> paLT q K"))
			#"G -> paLT x (pMul K word_mod8)"
			(fresh
				'(!! opsUse d lt @ !! opsUse f (Lsyl anr @ Lsyl anll @ anwl st) @ word_ltI
					(sylc pAddNat (Lsyl indNatCv anrl)
						(sylc pMulNat (Lsyl indNatCv @ anwl anrl) (La1i word_mod8Nat))) @ mEqTrd
					(Lsyl Taddeq1 @ Tsuceqd @ opsSym @ Lsyl anr @ anwll st) @ mEqTrd
					(Lsyl Taddeq1 @ opsSym @ DaddS2
						(sylc pMulNat (Lsyl indNatCv @ Lsyl anlr @ anwll st) (La1i word_mod8Nat))
						(word_belowNat @ Lsyl anll @ anwll st)) @ mEqTrd
					(opsSym @ Daddass
						(sylc pAddNat
							(sylc pMulNat (Lsyl indNatCv @ Lsyl anlr @ anwll st) (La1i word_mod8Nat))
							(Lsyl pSuccNat @ word_belowNat @ Lsyl anll @ anwll st)) (Lsyl indNatCv anrl)
						(sylc pMulNat (Lsyl indNatCv @ anwl anrl) (La1i word_mod8Nat))) @ mEqTrd
					(Lsyl Taddeq1 @ Daddass
						(sylc pMulNat (Lsyl indNatCv @ Lsyl anlr @ anwll st) (La1i word_mod8Nat))
						(Lsyl pSuccNat @ word_belowNat @ Lsyl anll @ anwll st) (Lsyl indNatCv anrl)) @ mEqTrd
					(Lsyl Taddeq1 @ Lsyl Taddeq2 anrr) @ mEqTrd
					(Lsyl Taddeq1 @ opsSym @ DmulS1 (Lsyl indNatCv @ Lsyl anlr @ anwll st) (La1i word_mod8Nat))
					@ mEqTrd
					(opsSym @ Daddmul (Lsyl pSuccNat @ Lsyl indNatCv @ Lsyl anlr @ anwll st)
						(Lsyl indNatCv @ anwl anrl) (La1i word_mod8Nat)) @ Lsyl Tmuleq1 @ anwl anrr)))
		(theorem F wasm_stepQuo
			((G wff) (K class) (x b q set) (nk #"G -> pNat K") (st #"G -> wasm_leStep x b q")
				(lt #"G -> paLT x (pMul K word_mod8)"))
			#"G -> paLT q K"
			(fresh
				'(Lmpd (sylc word_compare (Lsyl indNatCv @ Lsyl anlr st) nk) @ eord
					(!! opsElim k @ exp @ word_noUp (Lsyl indNatCv @ Lsyl wasm_stepNat @ anwl st)
						(sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (La1i word_mod8Nat))
							(word_belowNat @ Lsyl anll @ anwl st)) (anwl lt) @ mEqTrd
						(opsSym @ Daddass (sylc pMulNat (anwl nk) (La1i word_mod8Nat))
							(sylc pMulNat (Lsyl indNatCv anrl) (La1i word_mod8Nat))
							(word_belowNat @ Lsyl anll @ anwl st)) @ mEqTrd
						(Lsyl Taddeq1 @ opsSym @ Daddmul (anwl nk) (Lsyl indNatCv anrl) (La1i word_mod8Nat)) @
						mEqTrd (Lsyl Taddeq1 @ Lsyl Tmuleq1 anrr) (Lsyl anr @ anwl st)) (exp anr))))
		(theorem F wasm_use2
			((bound b q set) (G Q wff) (P (wff b q)) (n #"G -> E. b E. q P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex b @ !! eex q @ Lcom12 @ exp h))
		(theorem F wasm_use3
			((bound b q t set) (G Q wff) (P (wff b q t)) (n #"G -> E. b E. q E. t P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex b @ !! eex q @ !! eex t @ Lcom12 @ exp h))
		(theorem F wasm_levSE
			((G wff) (L K N K2 class) (x set) (bound c set) (ok #"G -> wasm_levOk L K N") (nk #"G -> pNat K")
				(e1 #"G -> pMul K word_mod8 = K2") (bx #"G -> word_below K2 x"))
			#"G -> E. c iterEdge c x (wasm_levS L)"
			(fresh
				'(!! wasm_use2 b q (Lsyl wasm_stepTotal @ Lsyl anl bx) @ !! opsUse t
					(sylc wasm_levE (anwl ok)
						(iand (Lsyl anlr anr)
							(wasm_stepQuo (anwl nk) anr
								(mpbird (Lsyl ordLtCongR @ anwl e1) (Lsyl anr @ anwl bx))))) @ Lmpd
					(Lsyl seq_materialize @ sylc seq_consSeq
						(Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB (anwll ok) anr)
						(Lsyl (bi2i seq_octetsAt) @ Lsyl anll anlr)) @ !! eximd c @ exp @ Lsyl
					(bi2i (!! wasm_levSAt b q t)) @ Lsyl (!! iex b) @ Lsyl (!! iex q) @ Lsyl (!! iex t) @ iand
					(iand anr anllr) anlr)))
		(theorem F wasm_levSU2
			((G wff) (L K N class) (c d x b q t b2 q2 t2 set) (ok #"G -> wasm_levOk L K N")
				(h1 #"G -> (c = seq_cons b t /\ wasm_leStep x b q) /\ iterEdge t q L")
				(h2 #"G -> (d = seq_cons b2 t2 /\ wasm_leStep x b2 q2) /\ iterEdge t2 q2 L"))
			#"G -> c =s d"
			'(Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll h1) @ mEqTrd
				(Lsyl seq_consCongX @ Lsyl (bi2i mSetEq) @ Lsyl anl @ sylc wasm_stepUnique (Lsyl anlr h1)
					(Lsyl anlr h2)) @ mEqTrd
				(Lsyl seq_consCong @ Lsyl (bi2i mSetEq) @ Lmpd
					(mpbird (Lsyl edgeR @ Lsyl anr @ sylc wasm_stepUnique (Lsyl anlr h1) (Lsyl anlr h2))
						(Lsyl anr h2)) @ sylc wasm_levU ok (Lsyl anr h1)) (opsSym @ Lsyl anll h2)))
		(theorem F wasm_levSU
			((G wff) (L K N class) (c d x set) (ok #"G -> wasm_levOk L K N")
				(hc #"G -> iterEdge c x (wasm_levS L)") (hd #"G -> iterEdge d x (wasm_levS L)"))
			#"G -> c =s d"
			(fresh
				'(!! wasm_use3 b q t (Lsyl (bi1i (!! wasm_levSAt b q t)) hc) @ !! wasm_use3 b2 q2 t2
					(Lsyl (bi1i (!! wasm_levSAt b2 q2 t2)) @ anwl hd) @ wasm_levSU2 (anwll ok) anlr anr)))
		(theorem F wasm_levSF2
			((G wff) (L K N class) (c x y b q t b2 q2 t2 set) (ok #"G -> wasm_levOk L K N")
				(h1 #"G -> (c = seq_cons b t /\ wasm_leStep x b q) /\ iterEdge t q L")
				(h2 #"G -> (c = seq_cons b2 t2 /\ wasm_leStep y b2 q2) /\ iterEdge t2 q2 L"))
			#"G -> x =s y"
			'(Lsyl (bi1i mSetEq) @ mEqTrd (opsSym @ Lsyl anr @ Lsyl anlr h1) @ mEqTrd
				(Taddeqd
					(Lsyl Tmuleq1 @ Lsyl (bi2i mSetEq) @ Lmpd
						(mpbird
							(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ Lmpd
								(mEqTrd (opsSym @ Lsyl anll h1) (Lsyl anll h2)) @ sylc seq_consInjS
								(Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB ok (Lsyl anr h1))
								(Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB ok (Lsyl anr h2)))
							(Lsyl anr h2)) @ sylc wasm_levF ok (Lsyl anr h1))
					(Lmpd (mEqTrd (opsSym @ Lsyl anll h1) (Lsyl anll h2)) @ sylc seq_consInjX
						(Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB ok (Lsyl anr h1))
						(Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB ok (Lsyl anr h2))))
				(Lsyl anr @ Lsyl anlr h2)))
		(theorem F wasm_levSF
			((G wff) (L K N class) (c x y set) (ok #"G -> wasm_levOk L K N")
				(hx #"G -> iterEdge c x (wasm_levS L)") (hy #"G -> iterEdge c y (wasm_levS L)"))
			#"G -> x =s y"
			(fresh
				'(!! wasm_use3 b q t (Lsyl (bi1i (!! wasm_levSAt b q t)) hx) @ !! wasm_use3 b2 q2 t2
					(Lsyl (bi1i (!! wasm_levSAt b2 q2 t2)) @ anwl hy) @ wasm_levSF2 (anwll ok) anlr anr)))
		(theorem F wasm_levSB2
			((G wff) (L K N K2 N2 class) (c x b q t set) (ok #"G -> wasm_levOk L K N")
				(e1 #"G -> pMul K word_mod8 = K2") (e2 #"G -> ms N = N2")
				(h #"G -> (c = seq_cons b t /\ wasm_leStep x b q) /\ iterEdge t q L"))
			#"G -> word_below K2 x /\ bytes_seq c N2"
			'(iand
				(iand (Lsyl wasm_stepNat @ Lsyl anlr h)
					(mpbid (Lsyl ordLtCongR e1) @ wasm_stepBound (Lsyl anlr h)
						(Lsyl anr @ Lsyl anl @ sylc wasm_levB ok (Lsyl anr h))))
				(Lsyl (bi2i seq_bytes) @ mpbid (Lsyl seq_lenCong e2) @ mpbird (Lsyl seq_ofCong @ Lsyl anll h)
					@ sylc seq_consSeq (Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB ok (Lsyl anr h))
					(Lsyl (bi2i seq_octetsAt) @ Lsyl anll @ Lsyl anlr h))))
		(theorem F wasm_levSB
			((G wff) (L K N K2 N2 class) (c x set) (ok #"G -> wasm_levOk L K N")
				(e1 #"G -> pMul K word_mod8 = K2") (e2 #"G -> ms N = N2")
				(hx #"G -> iterEdge c x (wasm_levS L)"))
			#"G -> word_below K2 x /\ bytes_seq c N2"
			(fresh
				'(!! wasm_use3 b q t (Lsyl (bi1i (!! wasm_levSAt b q t)) hx) @ wasm_levSB2 (anwl ok) (anwl e1)
					(anwl e2) anr)))
		(theorem F wasm_levST
			((G wff) (L K N N2 class) (c set) (bound x set) (ok #"G -> wasm_levOk L K N") (nn #"G -> pNat N")
				(e2 #"G -> ms N = N2") (bc #"G -> bytes_seq c N2"))
			#"G -> E. x iterEdge c x (wasm_levS L)"
			(fresh
				'(!! opsUseZero z @ !! opsUse b
					(sylc (!! seq_total b) (anwl @ mpbird (Lsyl seq_lenCong e2) (Lsyl (bi1i seq_bytes) bc))
						(lit_belowRep (La1i pZeroNat) (word_ltI (anwl nn) (Dadd11 (anwl nn)))
							(Lsyl mZeroBridge anr))) @ !! opsUse t
					(Lsyl seq_materialize @ seq_tailSeq (anwll nn)
						(anwll @ mpbird (Lsyl seq_lenCong e2) (Lsyl (bi1i seq_bytes) bc))) @ !! opsUse q
					(sylc wasm_levT (anw3l ok) @ Lsyl (bi2i seq_bytes) @ mpbird (Lsyl seq_ofCong anr)
						(seq_tailSeq (anw3l nn)
							(anw3l @ mpbird (Lsyl seq_lenCong e2) (Lsyl (bi1i seq_bytes) bc)))) @ Lmpd
					(sylc pAddNat
						(sylc pMulNat (Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc wasm_levB (anw4l ok) anr)
							(La1i word_mod8Nat))
						(word_belowNat @ Lsyl (bi1i seq_octetsAt) @ Lsyl anr @ sylc seq_bound
							(anw4l @ mpbird (Lsyl seq_lenCong e2) (Lsyl (bi1i seq_bytes) bc)) anllr)) @ !!
					eximd x @ exp @ Lsyl (bi2i (!! wasm_levSAt b q t)) @ Lsyl (!! iex b) @ Lsyl (!! iex q) @
					Lsyl (!! iex t) @ iand
					(iand
						(mEqTrd
							(anw3l @ Lmpd anr @ Lmpd (Lsyl mZeroBridge anlr) @ sylc seq_split (anwll nn)
								(anwll @ mpbird (Lsyl seq_lenCong e2) (Lsyl (bi1i seq_bytes) bc)))
							(Lsyl seq_consCong @ opsSym anllr))
						(iand
							(iand
								(anwl @ Lsyl (bi1i seq_octetsAt) @ Lsyl anr @ sylc seq_bound (anw4l @ mpbird (Lsyl seq_lenCong e2) (Lsyl (bi1i seq_bytes) bc)) anllr)
								(Lsyl anl @ Lsyl anl @ sylc wasm_levB (anw5l ok) anlr))
							(opsSym @ Lsyl anr anr))) anlr)))
		(theorem F pub wasm_levStep ((L K N K2 N2 class))
			#"wasm_levOk L K N -> pNat K -> pNat N -> pMul K word_mod8 = K2 -> ms N = N2 -> wasm_levOk (wasm_levS L) K2 N2"
			(fresh
				'(exp @ exp @ exp @ exp @ iand
					(iand
						(iand
							(iand (!! iald q @ exp @ wasm_levSE (anwl an4l) (anwl an3lr) (anwl anlr) anr)
								(!! iald c @ !! iald d @ !! iald q @ exp @ exp @ wasm_levSU (anwll an4l) anlr anr))
							(!! iald c @ !! iald q @ !! iald r @ exp @ exp @ wasm_levSF (anwll an4l) anlr anr))
						(!! iald c @ !! iald q @ exp @ wasm_levSB (anwl an4l) (anwl anlr) (anwl anr) anr))
					(!! iald c @ exp @ wasm_levST (anwl an4l) (anwl anllr) (anwl anr) anr))))
		(theorem F wasm_emptyEq ((c set)) #"bytes_seq c mz -> c = bytes_empty"
			(fresh
				'(Lmpd
					(!! iald i @ !! iald b @ ibid
						(exp @ sylc absurd (La1i bytes_noZeroIndex) (Lsyl anl @ sylc bytes_bound anl anr))
						(La1i @ absurd bytes_emptyAt)) @ Lmpd (La1i bytes_emptySeq) @ Lsyl bytes_ext Lid)))
		(theorem F pub wasm_lev0Ok () #"wasm_levOk wasm_lev0 (ms mz) mz"
			(fresh
				'(iani
					(iani
						(iani
							(iani
								(!! ax_gen q @ Lmpd (La1i @ !! seq_materialize c (! seq_emptySeq seq_octets)) @ !! eximd c @ exp @ Lsyl (bi2i wasm_lev0At) @ iand anr (Lsyl lit_zeroIndex anl))
								(!! ax_gen c @ !! ax_gen d @ !! ax_gen q @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anl @ Lsyl (bi1i wasm_lev0At) anl) (opsSym @ Lsyl anl @ Lsyl (bi1i wasm_lev0At) anr)))
							(!! ax_gen c @ !! ax_gen q @ !! ax_gen r @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd
								(Lsyl anr @ Lsyl (bi1i wasm_lev0At) anl)
								(opsSym @ Lsyl anr @ Lsyl (bi1i wasm_lev0At) anr)))
						(!! ax_gen c @ !! ax_gen q @ iand
							(lit_belowRep (La1i pZeroNat) (La1i (ordLtSuccSelf pZeroNat))
								(Lsyl anr @ bi1i wasm_lev0At))
							(mpbird (Lsyl wasm_bseqCong @ Lsyl anl @ bi1i wasm_lev0At) (La1i bytes_emptySeq))))
					(!! ax_gen c @ !! opsUseZero e @ !! put q @ exp @ Lsyl (bi2i wasm_lev0At) @ iand
						(Lsyl wasm_emptyEq anrl) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl mZeroBridge anrr))))))
		(theorem F wasm_mul8 ((X class) (nx #"pNat X"))
			#"pMul X word_mod8 = Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 X)))))))"
			'(Teqtr (Tmuladd nx tu80 tu80) @ Tb0eq @ Teqtr (Tmuladd nx tu40 tu40) @ Tb0eq @ Teqtr
				(Tmuladd nx tu20 tu20) @ Tb0eq @ Teqtr (Tmuladd nx tu10 tu10) @ Tb0eq @ Teqtr
				(Tmuladd nx tu8 tu8) @ Tb0eq @ Teqtr (Tmuladd nx tu4 tu4) @ Tb0eq @ Teqtr (Tmuladd nx tu2 tu2)
				@ Tb0eq @ Teqtr (Tmuladd nx tu1 tu1) @ Tb0eq @ Teqtr (Tmuleq2 Tb10) (Tmul12 nx)))
		# The `k`-octet little-endian encodings, `k = 1 .. 8`
		(def F wasm_lev1 () class #"wasm_levS wasm_lev0")
		(def F wasm_lev2 () class #"wasm_levS wasm_lev1")
		(def F wasm_lev3 () class #"wasm_levS wasm_lev2")
		(def F wasm_lev4 () class #"wasm_levS wasm_lev3")
		(def F wasm_lev5 () class #"wasm_levS wasm_lev4")
		(def F wasm_lev6 () class #"wasm_levS wasm_lev5")
		(def F wasm_lev7 () class #"wasm_levS wasm_lev6")
		(def F wasm_lev8 () class #"wasm_levS wasm_lev7")
		(theorem F pub wasm_lev1Ok () #"wasm_levOk wasm_lev1 word_mod8 u1"
			'(wasm_levStep wasm_lev0Ok (pSuccNat pZeroNat) pZeroNat (Tmul11 word_mod8Nat) wasm_succ0))
		(theorem F pub wasm_lev2Ok () #"wasm_levOk wasm_lev2 u10000 u2"
			'(wasm_levStep wasm_lev1Ok word_mod8Nat tu1 (wasm_mul8 word_mod8Nat) wasm_succ1))
		(theorem F pub wasm_lev3Ok () #"wasm_levOk wasm_lev3 u1000000 (Tb1 u1)"
			'(wasm_levStep wasm_lev2Ok tu10000 tu2 (wasm_mul8 tu10000) wasm_succ2))
		(theorem F pub wasm_lev4Ok () #"wasm_levOk wasm_lev4 wasm_mod32 u4"
			'(wasm_levStep wasm_lev3Ok tu1000000 (gd1 tu1) (wasm_mul8 tu1000000) wasm_succ3))
		(theorem F pub wasm_lev5Ok () #"wasm_levOk wasm_lev5 u10000000000 (Tb1 u2)"
			'(wasm_levStep wasm_lev4Ok wasm_mod32Nat tu4 (wasm_mul8 wasm_mod32Nat) wasm_succ4))
		(theorem F pub wasm_lev6Ok () #"wasm_levOk wasm_lev6 u1000000000000 (Tb0 (Tb1 u1))"
			'(wasm_levStep wasm_lev5Ok tu10000000000 (gd1 tu2) (wasm_mul8 tu10000000000) wasm_succ5))
		(theorem F pub wasm_lev7Ok () #"wasm_levOk wasm_lev7 u100000000000000 (Tb1 (Tb1 u1))"
			'(wasm_levStep wasm_lev6Ok tu1000000000000 (gd0 (gd1 tu1)) (wasm_mul8 tu1000000000000) wasm_succ6))
		(theorem F pub wasm_lev8Ok () #"wasm_levOk wasm_lev8 word_mod64 u8"
			'(wasm_levStep wasm_lev7Ok tu100000000000000 (gd1 (gd1 tu1)) (wasm_mul8 tu100000000000000)
				wasm_succ7))))
