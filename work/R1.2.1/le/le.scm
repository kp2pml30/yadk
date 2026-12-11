# Transpiled once from R1.2.1/le/le.mm1 at b4bcc39179ce; this is the source
(define-library (R1.2.1 le le)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.2.1 bytes lookup) F) R1.2.1/bytes/lookup:)
		(prefix (only (R1.1.1 powproof proof) F) R1.1.1/powproof/proof:)
		(prefix (only (R1.1.1 arith laws) F) R1.1.1/arith/laws:))
	(export F)
	(begin
		(define F (unit "R1.2.1/le/le"))
		(import-unit F R1.2.1/bytes/lookup:F)
		(import-unit F R1.1.1/powproof/proof:F)
		(import-unit F R1.1.1/arith/laws:F)
		(def F bytes_le ((N class) (x set) (dummy b i set)) class
			#"relationClass i b (word_below N i /\ word_octet x i b)")
		(def F bytes_fitsLE ((n x set) (dummy v set)) wff
			#"finiteNat n /\ E. v (word_power word_mod8 n v /\ word_below v x)")
		(theorem F leBelowCong ((M class) (i j set)) #"i =s j -> (word_below M i <-> word_below M j)"
			'(aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F pub bytes_leAt ((N class) (x i b set))
			#"bytes_at (bytes_le N x) i b <-> (word_below N i /\ word_octet x i b)"
			(fresh '(!! relationAt j c @ exp @ aneqd (Lsyl leBelowCong anl) (word_octetCong eqidd anl anr))))
		(theorem F leOctetBound ((x i b set)) #"word_octet x i b -> word_below word_mod8 b"
			(fresh
				'(iand anlr @ Lsyl (eori (Lsyl anl anr) (Lsyl (!! eex k @ !! eex q @ Lsyl anl anr) anr)) anr)))
		(theorem F pub bytes_leByte ((N class) (x i b set))
			#"bytes_at (bytes_le N x) i b -> word_below word_mod8 b"
			'(Lsyl leOctetBound @ Lsyl anr (bi1i bytes_leAt)))
		(theorem F pub bytes_leFitsBound ((bound n v set) (x set))
			#"bytes_fitsLE n x -> word_power word_mod8 n v -> word_below v x"
			(fresh
				'(exp @ !! opsUse t anlr @ iand (Lsyl anl anrr)
					(mpbid
						(Lsyl ordLtCongR (Lsyl (bi2i mSetEq) (Lmpd anlr (sylc word_powerUnique an3l anrl))))
						(Lsyl anr anrr)))))
		(theorem F leQuotGap
			((G H wff) (R K B D class) (nr #"G -> pNat R") (nk #"G -> pNat K") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (lt #"G -> paLT R K") (e #"G -> R = pAdd (pMul (ms D) K) B"))
			#"G -> H"
			'(word_noUp nr (sylc pAddNat (sylc pMulNat nd nk) nb) lt @ mEqTrd
				(opsSym (Daddass nk (sylc pMulNat nd nk) nb)) @ mEqTrd
				(Lsyl Taddeq1 (mEqTrd (Daddcom nk (sylc pMulNat nd nk)) (opsSym (DmulS1 nd nk)))) (opsSym e)))
		(theorem F leQuotGapZero
			((G wff) (R K B D class) (nr #"G -> pNat R") (nk #"G -> pNat K") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (lt #"G -> paLT R K") (e #"G -> R = pAdd (pMul D K) B"))
			#"G -> D = mz"
			(fresh
				'(Lmpd (Lsyl word_splitNat nd) @ eord (La1i Lid) @ !! opsElim d @ exp @ leQuotGap (anwl nr)
					(anwl nk) (anwl nb) (Lsyl indNatCv anrl) (anwl lt)
					(mEqTrd (anwl e) (Lsyl Taddeq1 (Lsyl Tmuleq1 anrr))))))
		(theorem F leQuotLe
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (la #"G -> paLT A M") (e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B")
				(le #"G -> word_le K L"))
			#"G -> K = L"
			(fresh
				'(!! opsUse d le @ mEqTrd (opsSym (Dadd02 (anwl nk))) @ mEqTrd
					(Lsyl Taddeq2
						(opsSym
							(leQuotGapZero (anwl na) (anwl nm) (anwl nb) (Lsyl indNatCv anrl) (anwl la)
								(word_canonReduce (anwl nm) (anwl na) (anwl nb) (anwl nk) (Lsyl indNatCv anrl) (anwl e) anrr))))
					anrr)))
		(theorem F leQuotW
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (nl #"G -> pNat L") (la #"G -> paLT A M") (lb #"G -> paLT B M")
				(e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B"))
			#"G -> K = L"
			'(Lmpd (sylc word_cmpLe nl nk) @ eorda
				(leQuotLe (anwl nm) (anwl na) (anwl nb) (anwl nk) (anwl la) (anwl e) anr)
				(opsSym (leQuotLe (anwl nm) (anwl nb) (anwl na) (anwl nl) (anwl lb) (opsSym (anwl e)) anr))))
		(theorem F leDivUnique
			((G wff) (X M Q T class) (nm #"G -> pNat M") (nq #"G -> pNat Q") (nt #"G -> pNat T")
				(h #"G -> word_div X M Q") (k #"G -> word_div X M T"))
			#"G -> Q = T"
			(fresh
				'(!! opsUse a h @ !! opsUse b (anwl k) @ leQuotW (anwll nm)
					(anwl (Lsyl indNatCv (Lsyl anll anr))) (Lsyl indNatCv (Lsyl anll anr)) (anwll nq)
					(anwll nt) (anwl (Lsyl anlr anr)) (Lsyl anlr anr) (mEqTrd (anwl anrr) (opsSym anrr)))))
		(def F local lePositive ((dummy i v set)) class #"relationClass i v (paLT mz v)")
		(theorem F lePositiveAt ((i v set)) #"iterEdge i v lePositive <-> paLT mz v"
			(fresh '(!! relationAt a b @ exp @ Lsyl ordLtCongR (Lsyl (bi2i mSetEq) anr))))
		(theorem F leRadixPos () #"paLT mz word_mod8"
			'(ax_mp word_bound2w8 (word_posFromBound (La1i word_mod1Nat) Lid)))
		(theorem F leAddPos ((G wff) (M D class) (pos #"G -> paLT mz M") (nd #"G -> pNat D"))
			#"G -> paLT mz (pAdd M D)"
			(fresh
				'(!! opsUse p pos @ word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwl nd)) @ mEqTrd
					(opsSym (Daddass (La1i powOneNat) (Lsyl indNatCv anrl) (anwl nd))) (Lsyl Taddeq1 anrr))))
		(theorem F leMulPos ((G wff) (V class) (pos #"G -> paLT mz V")) #"G -> paLT mz (pMul V word_mod8)"
			(fresh
				'(!! opsUse d pos @ mpbird
					(Lsyl ordLtCongR
						(mEqTrd (Lsyl Tmuleq1 (mEqTrd (opsSym anrr) (Dadd11 (Lsyl indNatCv anrl))))
							(mEqTrd (DmulS1 (Lsyl indNatCv anrl) (La1i word_mod8Nat))
								(Daddcom (sylc pMulNat (Lsyl indNatCv anrl) (La1i word_mod8Nat)) (La1i word_mod8Nat)))))
					(leAddPos (La1i leRadixPos) (sylc pMulNat (Lsyl indNatCv anrl) (La1i word_mod8Nat))))))
		(theorem F lePowerStable ((u set)) #"u = ms mz -> foldStable u (word_scaleGraph word_mod8) lePositive"
			(fresh
				'(iand
					(!! iald e @ a1d @ Lsyl (bi2i lePositiveAt) @ mpbird ordLtCongR
						(La1i (ordLtSuccSelf pZeroNat)))
					(La1i
						(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
							(bi2i lePositiveAt) @ mpbird (Lsyl ordLtCongR (Lsyl (bi1i word_scaleEdge) anr))
							(leMulPos (Lsyl (bi1i lePositiveAt) anll)))))))
		(theorem F lePowerPos ((i v set)) #"word_power word_mod8 i v -> paLT mz v"
			(fresh '(!! eex u @ Lsyl (bi1i lePositiveAt) @ sylc foldInduction (Lsyl lePowerStable anl) anr)))
		(theorem F leDivTotal
			((G wff) (X M class) (bound q set) (nx #"G -> pNat X") (nm #"G -> pNat M") (mp #"G -> paLT mz M"))
			#"G -> E. q (finiteNat q /\ word_div X M q)"
			(fresh
				'(!! opsUse r (Lmpd nx (sylc word_remTotal nm mp)) @ Lmpd (Lsyl anr anrr) @ !! eximd q @ exp @
					iand anrl @ Lsyl (!! iex r) @ iand (iand (anwl anrl) (anwl (Lsyl anl anrr))) anrr)))
		(theorem F leOctetHi
			((bound k q set) (G (wff k q)) (x i b set) (nx #"G -> finiteNat x") (ni #"G -> finiteNat i")
				(nz #"G -> ~ zEmpty i") (nk #"G -> finiteNat k") (nq #"G -> finiteNat q")
				(nb #"G -> finiteNat b") (pk #"G -> word_power word_mod8 i k") (dv #"G -> word_div x k q")
				(rm #"G -> paRem q word_mod8 b"))
			#"G -> word_octet x i b"
			'(iand (iand (iand nx ni) nb) @ orrd @ iand nz @ Lsyl (!! iex k) @ Lsyl (!! iex q) @ iand
				(iand (iand (iand nk nq) pk) dv) rm))
		(theorem F leOctetTotal ((x set) (bound i b set))
			#"finiteNat x -> finiteNat i -> E. b word_octet x i b"
			(fresh
				'(exp @ casesda
					(Lmpd
						(Lmpd (Lsyl indNatCv anll) (sylc word_remTotal (La1i word_mod8Nat) (La1i leRadixPos)))
						@ !! eximd b @ exp @ iand (iand (iand an3l anllr) anrl) (orld (iand anlr anrr)))
					(!! opsUse k (sylc word_powerFiniteTotal (La1i word_mod8Nat) anlr) @ !! opsUse q
						(leDivTotal (Lsyl indNatCv an3l) (Lsyl indNatCv anrl) (Lsyl lePowerPos anrr)) @ Lmpd
						(Lmpd (Lsyl indNatCv anrl) (sylc word_remTotal (La1i word_mod8Nat) (La1i leRadixPos)))
						@ !! eximd b @ exp @ !! leOctetHi k q (anw3l anll) (anw3l anlr) (anw3l anr)
						(anwll anrl) (anwl anrl) anrl (anwll anrr) (anwl anrr) anrr))))
		(theorem F leDivMod ((X A B Q class)) #"A = B -> (word_div X A Q <-> word_div X B Q)"
			(fresh '(!! exeqd r @ aneqd (aneq2d ordLtCongR) (Teqeq1d (Lsyl Taddeq1 Tmuleq2)))))
		(theorem F leHiUnique
			((bound i k t set) (G (wff i k t)) (x b c q r set) (ni #"G -> finiteNat i")
				(nb #"G -> finiteNat b") (nc #"G -> finiteNat c")
				(h
					#"G -> (finiteNat k /\ finiteNat q /\ word_power word_mod8 i k /\ word_div x k q /\ paRem q word_mod8 b)")
				(j
					#"G -> (finiteNat t /\ finiteNat r /\ word_power word_mod8 i t /\ word_div x t r /\ paRem r word_mod8 c)"))
			#"G -> b =s c"
			'(Lsyl (bi1i mSetEq) @ word_uniqueD (La1i word_mod8Nat) (Lsyl indNatCv nb) (Lsyl indNatCv nc)
				(Lsyl anr h)
				(mpbird
					(Lsyl word_remCongT
						(leDivUnique (Lsyl indNatCv (Lsyl an4l h)) (Lsyl indNatCv (Lsyl an3lr h))
							(Lsyl indNatCv (Lsyl an3lr j)) (Lsyl anlr h)
							(mpbird
								(Lsyl leDivMod (Lsyl (bi2i mSetEq) (Lmpd (Lsyl anllr j) (sylc word_powerUnique ni (Lsyl anllr h)))))
								(Lsyl anlr j)))) (Lsyl anr j))))
		(theorem F leLowRem ((x i b set)) #"zEmpty i -> word_octet x i b -> paRem x word_mod8 b"
			(fresh '(exp @ Lmpd (Lsyl anr anr) @ eorda anrr (sylc absurd anrl anll))))
		(def F local leHigh ((x i b set) (dummy k q set)) wff
			#"E. k E. q (finiteNat k /\ finiteNat q /\ word_power word_mod8 i k /\ word_div x k q /\ paRem q word_mod8 b)")
		(theorem F leHighQuot ((x i b set)) #"~ zEmpty i -> word_octet x i b -> leHigh x i b"
			(fresh '(exp @ Lmpd (Lsyl anr anr) @ eorda (sylc absurd anll anrl) anrr)))
		(theorem F leOctetUnique ((x b c set) (bound i set)) #"word_octet x i b -> word_octet x i c -> b =s c"
			(fresh
				'(exp @ casesda
					(Lsyl (bi1i mSetEq) @ word_uniqueD (La1i word_mod8Nat) (Lsyl indNatCv (Lsyl anlr anll))
						(Lsyl indNatCv (Lsyl anlr anlr)) (sylc leLowRem anr anll) (sylc leLowRem anr anlr))
					(Lmpd (sylc leHighQuot anr anll) @ !! opsElim k @ !! opsElim q @ exp @ Lmpd
						(anwl (sylc leHighQuot anr anlr)) @ !! opsElim t @ !! opsElim r @ exp @ !! leHiUnique
						i k t (anwll (Lsyl anllr anll)) (anwll (Lsyl anlr anll)) (anwll (Lsyl anlr anlr)) anlr
						anr))))
		(theorem F pub bytes_leSeq ((N class) (x set)) #"pNat N -> finiteNat x -> bytes_seq (bytes_le N x) N"
			(fresh
				'(exp @ iand
					(iand
						(iand (iand anl (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ Lmpd (sylc leOctetTotal anlr anrl) @ !! eximd b @ exp @ Lsyl
								(bi2i bytes_leAt) (iand anlr anr)))
						(La1i (!! ax_gen i @ !! ax_gen b @ iand (Lsyl anl (bi1i bytes_leAt)) bytes_leByte)))
					(La1i
						(!! ax_gen i @ !! ax_gen b @ !! ax_gen c @ exp @ sylc leOctetUnique
							(Lsyl anr (Lsyl (bi1i bytes_leAt) anl)) (Lsyl anr (Lsyl (bi1i bytes_leAt) anr)))))))
		(theorem F leRadixOne
			((bound z o k set) (G (wff z o k)) (ez #"G -> zEmpty z") (so #"G -> zSucc z o")
				(v #"G -> k = word_mod8"))
			#"G -> word_power word_mod8 o k"
			(fresh
				'(!! opsUseNat u (La1i powOneNat) @ Lmpd
					(mEqTrd (anwl v) (opsSym (mEqTrd (Lsyl Tmuleq1 anrr) (Dmul11 (La1i word_mod8Nat)))))
					(Lmpd (anwl so) (Lsyl (!! word_powerSucc z o u k) (sylc word_powerZero (anwl ez) anrr))))))
		(theorem F leDivQ ((X M A B class)) #"A = B -> (word_div X M A <-> word_div X M B)"
			(fresh '(!! exeqd r @ aneq2d @ Teqeq1d @ Lsyl Taddeq1 Tmuleq1)))
		(theorem F leHiSelf
			((bound k set) (x i h set) (G (wff k)) (nx #"G -> finiteNat x") (ni #"G -> finiteNat i")
				(nz #"G -> ~ zEmpty i") (nk #"G -> finiteNat k") (nh #"G -> finiteNat h")
				(pk #"G -> word_power word_mod8 i k") (dv #"G -> word_div x k h")
				(rm #"G -> paRem h word_mod8 h"))
			#"G -> word_octet x i h"
			(fresh
				'(!! opsUseNat q (Lsyl indNatCv nh) @ !! leOctetHi k q (anwl nx) (anwl ni) (anwl nz) (anwl nk)
					anrl (anwl nh) (anwl pk) (mpbird (Lsyl leDivQ anrr) (anwl dv))
					(mpbird (Lsyl word_remCongT anrr) (anwl rm)))))
		(theorem F lePairRule
			((bound x z o l h set) (G (wff x z o l h)) (ez #"G -> zEmpty z") (so #"G -> zSucc z o")
				(nx #"G -> finiteNat x") (lo #"G -> word_below word_mod8 l")
				(hi #"G -> word_below word_mod8 h") (sum #"G -> pAdd (pMul h word_mod8) l = x"))
			#"G -> (bytes_at (bytes_le u2 x) z l /\ bytes_at (bytes_le u2 x) o h)"
			(fresh
				'(iand
					(Lsyl (bi2i bytes_leAt) @ iand
						(iand (Lsyl finiteZero ez)
							(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge ez)) (La1i word_bound0w1))) @ iand
						(iand (iand nx (Lsyl finiteZero ez)) (Lsyl anl lo))
						(orld (iand ez (iand (Lsyl anr lo) (word_quoI (word_belowNat hi) sum))))) @ !!
					opsUseNat k (La1i word_mod8Nat) @ Lsyl (bi2i bytes_leAt) @ iand
					(iand (sylc finiteStep (Lsyl finiteZero (anwl ez)) (anwl so))
						(mpbird (Lsyl word_ltCongL (opsSucTag (anwl so) (Lsyl mZeroBridge (anwl ez))))
							(La1i word_bound1w1))) @ !! leHiSelf k (anwl nx)
					(sylc finiteStep (Lsyl finiteZero (anwl ez)) (anwl so)) (Lsyl succNonzero (anwl so)) anrl
					(Lsyl anl (anwl hi)) (leRadixOne (anwl ez) (anwl so) anrr)
					(mpbird (Lsyl leDivMod anrr) (Lsyl (!! iex l) (iand (anwl lo) (anwl sum))))
					(word_remSelfD (word_belowNat (anwl hi)) (La1i word_mod8Nat) (Lsyl anr (anwl hi))))))
		(theorem F pub bytes_lePair ((bound x z o l h set))
			#"zEmpty z -> zSucc z o -> finiteNat x -> word_below word_mod8 l -> word_below word_mod8 h -> pAdd (pMul h word_mod8) l = x -> (bytes_at (bytes_le u2 x) z l /\ bytes_at (bytes_le u2 x) o h)"
			'(exp @ exp @ exp @ exp @ exp @ lePairRule an5l an4lr an3lr anllr anlr anr))
		(theorem F pub bytes_leFitsIff ((bound n v set) (x set))
			#"finiteNat n -> word_power word_mod8 n v -> (bytes_fitsLE n x <-> word_below v x)"
			'(exp @ ibid (exp @ sylc bytes_leFitsBound anr anlr)
				(exp @ iand anll (Lsyl (!! iex v) (iand anlr anr)))))
		(theorem F pub bytes_leLow ((N class) (bound i set) (x b set))
			#"finiteNat x -> finiteNat b -> zEmpty i -> (bytes_at (bytes_le N x) i b <-> (word_below N i /\ paRem x word_mod8 b))"
			(fresh
				'(exp @ exp @ bitrd (La1i bytes_leAt) @ aneq2d @ ibid (Lsyl leLowRem anr)
					(exp @ iand (iand (iand an3l (Lsyl finiteZero anlr)) anllr) (orld (iand anlr anr))))))
		(theorem F leKnownQuot
			((bound i k t set) (G (wff i k t)) (x b q r set) (ni #"G -> finiteNat i")
				(pk #"G -> word_power word_mod8 i k") (nq #"G -> finiteNat q") (dq #"G -> word_div x k q")
				(j
					#"G -> (finiteNat t /\ finiteNat r /\ word_power word_mod8 i t /\ word_div x t r /\ paRem r word_mod8 b)"))
			#"G -> paRem q word_mod8 b"
			'(mpbird
				(Lsyl word_remCongT
					(leDivUnique (Lsyl indNatCv (sylc word_powerFinite (La1i word_mod8Nat) pk))
						(Lsyl indNatCv nq) (Lsyl indNatCv (Lsyl an3lr j)) dq
						(mpbird
							(Lsyl leDivMod
								(Lsyl (bi2i mSetEq) (Lmpd (Lsyl anllr j) (sylc word_powerUnique ni pk))))
							(Lsyl anlr j)))) (Lsyl anr j)))
		(theorem F leHighIff
			((N class) (bound i k q set) (x b set) (G (wff i k q)) (nx #"G -> finiteNat x")
				(nb #"G -> finiteNat b") (nz #"G -> ~ zEmpty i") (pk #"G -> word_power word_mod8 i k")
				(nq #"G -> finiteNat q") (dq #"G -> word_div x k q"))
			#"G -> (bytes_at (bytes_le N x) i b <-> (word_below N i /\ paRem q word_mod8 b))"
			(fresh
				'(bitrd (La1i bytes_leAt) @ ibid
					(exp @ iand anrl @ Lmpd (sylc leHighQuot (anwl nz) anrr) @ !! opsElim t @ !! opsElim r @
						exp @ leKnownQuot (anwl (Lsyl anl anrl)) (anwll pk) (anwll nq) (anwll dq) anr)
					(exp @ iand anrl @ !! leOctetHi k q (anwl nx) (Lsyl anl anrl) (anwl nz)
						(sylc word_powerFinite (La1i word_mod8Nat) (anwl pk)) (anwl nq) (anwl nb) (anwl pk)
						(anwl dq) anrr))))
		(theorem F pub bytes_leHigh ((N class) (bound i k q set) (x b set))
			#"finiteNat x -> finiteNat b -> ~ zEmpty i -> word_power word_mod8 i k -> finiteNat q -> word_div x k q -> (bytes_at (bytes_le N x) i b <-> (word_below N i /\ paRem q word_mod8 b))"
			'(exp @ exp @ exp @ exp @ exp @ leHighIff an5l an4lr an3lr anllr anlr anr))))
