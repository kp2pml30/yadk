# Transpiled once from R3.1.3/stage/R3.1.2/fg/arith.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg arith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg defs) F) R3.1.3/fg/defs:)
		(only (R3.1.3 stage R2.3.2b yair sumDen) nth))
	(export F fga-zeros fga-lit fga-pw fga-bin)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/arith"))
		(import-unit F R3.1.3/fg/defs:F)
		# Words of typed values
		(theorem F fg_word32 ((X class)) #"fg_word mz X = pMul X u100000000"
			'(ws_ifT mEqId))
		(theorem F fg_word64 ((X class)) #"fg_word (ms mz) X = X"
			'(ws_ifF (pPeano1 pZeroNat)))
		(theorem F fg_wordZero ((T class)) #"fg_word T mz = mz"
			'(eor (mEqTrd ws_ifT (La1i (Tmul01 tu100000000))) ws_ifF em))
		(theorem F fg_wordTrue () #"fg_word mz (ms mz) = u100000000"
			'(mEqTr fg_word32 (Tmul11 tu100000000)))
		(theorem F fg_l32 ((X class)) #"pNat X -> fe_l32 X = pMul X u100000000"
			'ws_ifT)
		(theorem F fg_setId ((A class)) #"ws_isSet A -> fe_set A = A"
			'ws_ifT)
		(theorem F fg_w64u32 () #"ws_w64 u100000000"
			'(iani tu100000000 wasm_mod32Lt64))
		(theorem F fg_w32One () #"ws_w32 (ms mz)"
			'(iani (pSuccNat pZeroNat) wasm_oneLt32))
		(theorem F fg_w32Zero () #"ws_w32 mz"
			'(iani pZeroNat wasm_zeroLt32))
		# `2^32 * 2^32 = 2^64`
		(theorem F fga_mulDbl ((A B class) (ha #"pNat A") (hb #"pNat B")) #"pMul A (Tb0 B) = Tb0 (pMul A B)"
			'(Tmuladd ha hb hb))
		(theorem F fga_mul1 ((A class) (ha #"pNat A")) #"pMul A u1 = A"
			'(mEqTr (Tmuleq2 (Tsuceq Tb00)) (Tmul12 ha)))
		(define (fga-zeros n) (if (= n 0) "" (string-append "0" (fga-zeros (- n 1)))))
		(define (fga-lit k)
			(string-append (mm1-string (nth (modulo k 4) '(1 2 4 8))) (fga-zeros (quotient k 4))))
		(define (fga-pw k)
			(if (= k 0) '(fga_mul1 tu100000000)
				`(mEqTr (fga_mulDbl tu100000000 ,(string->symbol (string-append "tu" (fga-lit (- k 1)))))
					(Tb0eq ,(fga-pw (- k 1))))))
		(theorem F fga_sq () #"pMul u100000000 u100000000 = word_mod64"
			(fga-pw 32))
		# Order and cancellation of multiples
		(theorem F fga_ltMul
			((G wff) (X Y M class) (nx #"G -> pNat X") (nm #"G -> pNat M") (lt #"G -> paLT X Y")
				(pm #"G -> paLT mz M"))
			#"G -> paLT (pMul X M) (pMul Y M)"
			'(!! opsUse d lt @ !! opsUse m (anwl pm) @ word_ltI
				(sylc pAddNat (Lsyl indNatCv anrl)
					(sylc pMulNat (Lsyl indNatCv (Lsyl anrl anl)) (anwll nm))) @ mEqTrd
				(DaddSass (sylc pMulNat (anwll nx) (anwll nm))
					(sylc pAddNat (Lsyl indNatCv anrl)
						(sylc pMulNat (Lsyl indNatCv (Lsyl anrl anl)) (anwll nm)))) @ mEqTrd
				(Lsyl Taddeq2
					(opsSym
						(DaddS1 (Lsyl indNatCv anrl)
							(sylc pMulNat (Lsyl indNatCv (Lsyl anrl anl)) (anwll nm))))) @ mEqTrd
				(Lsyl Taddeq2 (Lsyl Taddeq1 (mEqTrd (opsSym (Dadd11 (Lsyl indNatCv anrl))) anrr))) @
				mEqTrd
				(opsSym
					(Daddass (sylc pMulNat (anwll nx) (anwll nm)) (anwll nm)
						(sylc pMulNat (Lsyl indNatCv (Lsyl anrl anl)) (anwll nm)))) @ mEqTrd
				(Lsyl Taddeq1 (opsSym (DmulS1 (anwll nx) (anwll nm)))) @ mEqTrd
				(opsSym (Daddmul (Lsyl pSuccNat (anwll nx)) (Lsyl indNatCv (Lsyl anrl anl)) (anwll nm)))
				(Lsyl Tmuleq1 (Lsyl anrr anl))))
		(theorem F fga_ltNe
			((G H wff) (A B class) (na #"G -> pNat A") (lt #"G -> paLT A B") (e #"G -> A = B"))
			#"G -> H"
			'(sylc absurd (Lsyl ordIrrefl na) (mpbid (Lsyl ordLtCongR (opsSym e)) lt)))
		(theorem F fga_leCases ((G wff) (X Y class) (ny #"G -> pNat Y") (le #"G -> word_le Y X"))
			#"G -> (Y = X \/ paLT Y X)"
			'(!! opsUse k le @ Lmpd (Lsyl word_splitNat (Lsyl indNatCv anrl)) @ eord
				(exp @ orld @ mEqTrd (opsSym (Dadd02 (anwll ny))) @ mEqTrd (Lsyl Taddeq2 (opsSym anr))
					(Lsyl anrr anl))
				(!! opsElim j @ exp @ orrd @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(DaddSass (anwll ny) (Lsyl indNatCv anrl)) @ mEqTrd (Lsyl Taddeq2 (opsSym anrr))
					(Lsyl anrr anl))))
		(theorem F fga_mulInj
			((G wff) (X Y M class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (nm #"G -> pNat M")
				(pm #"G -> paLT mz M") (e #"G -> pMul X M = pMul Y M"))
			#"G -> X = Y"
			'(Lmpd (sylc word_compare nx ny) @ eord
				(exp @ Lmpd (fga_leCases (anwl ny) anr) @ eord (exp @ opsSym anr)
					(exp @ fga_ltNe (sylc pMulNat (anwll ny) (anwll nm))
						(fga_ltMul (anwll ny) (anwll nm) anr (anwll pm)) (opsSym (anwll e))))
				(exp @ fga_ltNe (sylc pMulNat (anwl nx) (anwl nm))
					(fga_ltMul (anwl nx) (anwl nm) anr (anwl pm)) (anwl e))))
		# One wrap: `A + B` is its remainder `R` modulo `M`, or `R + M`
		(theorem F fga_wrapLt
			((G wff) (M A B K class) (na #"G -> pNat A") (nb #"G -> pNat B") (nk #"G -> pNat K")
				(la #"G -> paLT A M") (lb #"G -> paLT B M") (e #"G -> pAdd M K = pAdd A B"))
			#"G -> paLT K M"
			'(!! opsUse d la @ Lmpd (anwl lb) @ sylc ordTrans (anwl nk) @ word_ltI (Lsyl indNatCv anrl) @
				mEqTrd (DaddS1 (anwl nk) (Lsyl indNatCv anrl)) @ mEqTrd
				(Tsuceqd (Daddcom (anwl nk) (Lsyl indNatCv anrl))) @ Lmpd
				(mEqTrd (opsSym (DaddSass (anwl na) (sylc pAddNat (Lsyl indNatCv anrl) (anwl nk)))) @
					mEqTrd (opsSym (Daddass (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl) (anwl nk))) @
					mEqTrd (Lsyl Taddeq1 anrr) (anwl e)) @ Lmpd (anwl na) @ sylc word_cancel
				(Lsyl pSuccNat (sylc pAddNat (Lsyl indNatCv anrl) (anwl nk))) (anwl nb)))
		(theorem F fga_wrap
			((G wff) (M A B R class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nr #"G -> pNat R") (la #"G -> paLT A M") (lb #"G -> paLT B M")
				(rem #"G -> paRem (pAdd A B) M R"))
			#"G -> (pAdd A B = R \/ pAdd A B = pAdd R M)"
			'(Lmpd (sylc word_compare (sylc pAddNat na nb) nm) @ eord
				(exp @ !! opsUse k anr @ orrd @ mEqTrd (opsSym anrr) @ mEqTrd
					(Lsyl Taddeq2
						(word_uniqueD (anwll nm) (Lsyl indNatCv anrl) (anwll nr)
							(iand (fga_wrapLt (anwll na) (anwll nb) (Lsyl indNatCv anrl) (anwll la) (anwll lb) anrr) (word_quoI (La1i (pSuccNat pZeroNat)) (mEqTrd (Lsyl Taddeq1 (Dmul11 (anwll nm))) anrr)))
							(anwll rem))) (Daddcom (anwll nm) (anwll nr)))
				(exp @ orld @ word_uniqueD (anwl nm) (sylc pAddNat (anwl na) (anwl nb)) (anwl nr)
					(Lmpd anr (sylc word_remSmall (anwl nm) (sylc pAddNat (anwl na) (anwl nb))))
					(anwl rem))))
		# Reading the unique results of the zf.1a operations (as R2.2-zf.3 `ws_vl*Read`)
		(theorem F fga_below ((M A class) (x set)) #"finiteNat x /\ x = A -> paLT A M -> word_below M x"
			'(exp @ iand anll (mpbird (Lsyl word_ltCongL anlr) anr)))
		(theorem F fga_addRead ((M A B class) (bound x y r a b c set) (nm #"pNat M"))
			#"x = A -> y = B -> word_addAt M x y r -> r = opsVal A B a b c (word_addAt M a b c)"
			'(exp @ exp @ opsAt
				(exp @ sylc (wasm_addUnique nm)
					(mpbid
						(word_addAtCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl))
							(sylc labelUnique (Lsyl anlr anr) (Lsyl anlr anl)) eqidd) (Lsyl anr anr))
					(Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (word_addAtCong (Lsyl anl anrr) anrl anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(theorem F fga_subRead ((M A B class) (bound x y r a b c set) (nm #"pNat M"))
			#"x = A -> y = B -> word_subAt M x y r -> r = opsVal A B a b c (word_subAt M a b c)"
			'(exp @ exp @ opsAt
				(exp @ sylc (wasm_subUnique nm)
					(mpbid
						(word_subAtCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl))
							(sylc labelUnique (Lsyl anlr anr) (Lsyl anlr anl)) eqidd) (Lsyl anr anr))
					(Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (word_subAtCong (Lsyl anl anrr) anrl anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(theorem F fga_eqCong
			((G wff) (M class) (a b r x y s set) (h #"G -> a =s x") (k #"G -> b =s y") (l #"G -> r =s s"))
			#"G -> (wasm_eq M a b r <-> wasm_eq M x y s)"
			'(aneqd (aneqd (Lsyl word_belowCong h) (Lsyl word_belowCong k))
				(oreqd (aneqd (eqeqd h k) (Lsyl bEqSet1 l)) (aneqd (noteqd (eqeqd h k)) (Lsyl bEqSet1 l)))))
		(theorem F fga_eqRead ((M A B class) (bound x y r a b c set))
			#"x = A -> y = B -> wasm_eq M x y r -> r = opsVal A B a b c (wasm_eq M a b c)"
			'(exp @ exp @ opsAt
				(exp @ sylc wasm_eqUnique
					(mpbid
						(fga_eqCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl))
							(sylc labelUnique (Lsyl anlr anr) (Lsyl anlr anl)) eqidd) (Lsyl anr anr))
					(Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (fga_eqCong (Lsyl anl anrr) anrl anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(theorem F fga_eqzCong ((M class) (a r x s set))
			#"a =s x -> r =s s -> (wasm_eqz M a r <-> wasm_eqz M x s)"
			'(exp @ aneqd (Lsyl word_belowCong anl)
				(oreqd (aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))
					(aneqd (noteqd (Lsyl bEqSet1 anl)) (Lsyl bEqSet1 anr)))))
		(theorem F fga_eqzRead ((bound x y r set) (M A class) (bound a b c set))
			#"x = A -> y = mz -> wasm_eqz M x r -> r = opsVal A mz a b c (wasm_eqz M a c)"
			'(exp @ exp @ opsAt
				(exp @ sylc wasm_eqzUnique
					(mpbid (sylc fga_eqzCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl)) eqidd)
						(Lsyl anr anr)) (Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (sylc fga_eqzCong (Lsyl anl anrr) anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		# Results of the zf.1a operations at class operands below the modulus
		(define (fga-bin tot rd body)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(mm1-call body
							`(Lmpd anr
								(Lmpd (Lsyl anr (Lsyl anr anl)) (Lmpd (Lsyl anr (Lsyl anr anll)) (La1i ,rd)))))
						(lambda (%u1)
							(tac-return
								`(exp (!! opsUseNat x anll (!! opsUseNat y (Lsyl anrl anl) (!! opsUse r (sylc ,tot (sylc fga_below (Lsyl anr anl) (Lsyl anlr anll)) (sylc fga_below anr (Lsyl anrr anll))) ,%u1)))))))
					(lambda (%v2) (refine %v2)))))
		(theorem F fga_addRem ((M A B class) (bound a b c set) (nm #"pNat M") (pm #"paLT mz M"))
			#"pNat A /\ paLT A M -> pNat B /\ paLT B M -> pNat (opsVal A B a b c (word_addAt M a b c)) /\ paLT (opsVal A B a b c (word_addAt M a b c)) M /\ paRem (pAdd A B) M (opsVal A B a b c (word_addAt M a b c))"
			(mm1-proof
				(fga-bin '(word_addTotal nm pm) '(fga_addRead nm)
					(lambda (e)
						`(iand (mpbid (Lsyl fer_belowEq ,e) (Lsyl anlr anr))
							(mpbid (Lsyl word_remCongR ,e)
								(mpbid (Lsyl word_remCongT (Taddeqd (Lsyl anr (Lsyl anr anll)) (Lsyl anr (Lsyl anr anl)))) (Lsyl anr anr))))))))
		(theorem F fga_subRem ((M A B class) (bound a b c set) (nm #"pNat M"))
			#"pNat A /\ paLT A M -> pNat B /\ paLT B M -> pNat (opsVal A B a b c (word_subAt M a b c)) /\ paLT (opsVal A B a b c (word_subAt M a b c)) M /\ paRem (pAdd (opsVal A B a b c (word_subAt M a b c)) B) M A"
			(mm1-proof
				(fga-bin '(word_subTotal nm) '(fga_subRead nm)
					(lambda (e)
						`(iand (mpbid (Lsyl fer_belowEq ,e) (Lsyl anllr anr))
							(mpbid (Lsyl word_remCongR (Lsyl anr (Lsyl anr anll)))
								(mpbid (Lsyl word_remCongT (mEqTrd (Taddeqd (Lsyl anr (Lsyl anr anl)) ,e) (Daddcom (Lsyl anrl an3l) (Lsyl anl (mpbid (Lsyl fer_belowEq ,e) (Lsyl anllr anr)))))) (Lsyl anr anr))))))))
		(theorem F fga_bool
			((G P Q wff) (R class) (r set) (pq #"G -> (P <-> Q)") (e #"G -> r = R") (b #"G -> wasm_bool P r"))
			#"G -> (Q -> R = ms mz) /\ (~ Q -> R = mz)"
			'(iand
				(exp @ Lmpd (anwl b) @ eord (exp @ mEqTrd (opsSym (anwll e)) (Lsyl anr anr))
					(exp @ sylc absurd (Lsyl anl anr) (mpbird (anwll pq) anlr)))
				(exp @ Lmpd (anwl b) @ eord (exp @ sylc absurd anlr (mpbid (anwll pq) (Lsyl anl anr)))
					(exp @ mEqTrd (opsSym (anwll e)) (Lsyl anr anr)))))
		(theorem F fga_eqVal ((M A B class) (bound a b c set))
			#"pNat A /\ paLT A M -> pNat B /\ paLT B M -> (A = B -> opsVal A B a b c (wasm_eq M a b c) = ms mz) /\ (~ A = B -> opsVal A B a b c (wasm_eq M a b c) = mz)"
			(mm1-proof
				(fga-bin 'wasm_eqTotal 'fga_eqRead
					(lambda (e)
						`(fga_bool
							(bitrd (La1i (bicom mSetEq))
								(Teqeqd (Lsyl anr (Lsyl anr anll)) (Lsyl anr (Lsyl anr anl)))) ,e
							(Lsyl anr anr))))))
		(theorem F fga_eqzVal ((M A class) (bound a b c set))
			#"pNat A /\ paLT A M -> (A = mz -> opsVal A mz a b c (wasm_eqz M a c) = ms mz) /\ (~ A = mz -> opsVal A mz a b c (wasm_eqz M a c) = mz)"
			'(!! opsUseNat x anl @ !! opsUse y (La1i emptySet) @ !! opsUse r
				(Lsyl wasm_eqzTotal (sylc fga_below (Lsyl anr anl) (Lsyl anr anll))) @ fga_bool
				(Lsyl Teqeq1 (Lsyl anr (Lsyl anr anll)))
				(Lmpd anr @ Lmpd (Lsyl mZeroBridge (Lsyl anr anl)) @ Lmpd (Lsyl anr (Lsyl anr anll)) @
					La1i fga_eqzRead) (Lsyl anr anr)))
		# Sums and differences of the operator results, scaled to words
		(theorem F fga_scale
			((G wff) (A B R class) (na #"G -> pNat A") (nb #"G -> pNat B") (nr #"G -> pNat R")
				(h #"G -> (pAdd A B = R \/ pAdd A B = pAdd R u100000000)"))
			#"G -> (pAdd (pMul A u100000000) (pMul B u100000000) = pMul R u100000000 \/ pAdd (pMul A u100000000) (pMul B u100000000) = pAdd (pMul R u100000000) word_mod64)"
			'(Lmpd h @ orimd
				(exp @ mEqTrd (opsSym (Daddmul (anwl na) (anwl nb) (La1i tu100000000))) (Lsyl Tmuleq1 anr))
				(exp @ mEqTrd (opsSym (Daddmul (anwl na) (anwl nb) (La1i tu100000000))) @ mEqTrd
					(Lsyl Tmuleq1 anr) @ mEqTrd (Daddmul (anwl nr) (La1i tu100000000) (La1i tu100000000))
					(La1i (Taddeq2 fga_sq)))))
		(theorem F fga_add32 ((A B class))
			#"ws_w32 A -> ws_w32 B -> pAdd (pMul A u100000000) (pMul B u100000000) = pMul (ws_add32 A B) u100000000 \/ pAdd (pMul A u100000000) (pMul B u100000000) = pAdd (pMul (ws_add32 A B) u100000000) word_mod64"
			'(exp @ fga_scale anll anrl
				(Lsyl anll (sylc (!! fga_addRem aux1 aux2 aux3 wasm_mod32Nat wasm_zeroLt32) anl anr)) @ fga_wrap
				(La1i wasm_mod32Nat) anll anrl
				(Lsyl anll (sylc (!! fga_addRem aux4 aux5 aux6 wasm_mod32Nat wasm_zeroLt32) anl anr)) anlr anrr
				(Lsyl anr (sylc (!! fga_addRem aux7 aux8 aux9 wasm_mod32Nat wasm_zeroLt32) anl anr))))
		(theorem F fga_add64 ((A B class))
			#"ws_w64 A -> ws_w64 B -> pAdd A B = ws_add64 A B \/ pAdd A B = pAdd (ws_add64 A B) word_mod64"
			'(exp @ fga_wrap (La1i word_mod64Nat) anll anrl
				(Lsyl anll (sylc (!! fga_addRem aux1 aux2 aux3 word_mod64Nat wasm_zeroLt64) anl anr)) anlr anrr
				(Lsyl anr (sylc (!! fga_addRem aux4 aux5 aux6 word_mod64Nat wasm_zeroLt64) anl anr))))
		(theorem F fga_sub32 ((A B class))
			#"ws_w32 A -> ws_w32 B -> pAdd (pMul (ws_sub32 A B) u100000000) (pMul B u100000000) = pMul A u100000000 \/ pAdd (pMul (ws_sub32 A B) u100000000) (pMul B u100000000) = pAdd (pMul A u100000000) word_mod64"
			'(exp @ fga_scale (Lsyl anll (sylc (!! fga_subRem aux1 aux2 aux3 wasm_mod32Nat) anl anr)) anrl anll @ fga_wrap
				(La1i wasm_mod32Nat) (Lsyl anll (sylc (!! fga_subRem aux4 aux5 aux6 wasm_mod32Nat) anl anr)) anrl anll
				(Lsyl anlr (sylc (!! fga_subRem aux7 aux8 aux9 wasm_mod32Nat) anl anr)) anrr
				(Lsyl anr (sylc (!! fga_subRem aux10 aux11 aux12 wasm_mod32Nat) anl anr))))
		(theorem F fga_sub64 ((A B class))
			#"ws_w64 A -> ws_w64 B -> pAdd (ws_sub64 A B) B = A \/ pAdd (ws_sub64 A B) B = pAdd A word_mod64"
			'(exp @ fga_wrap (La1i word_mod64Nat) (Lsyl anll (sylc (!! fga_subRem aux1 aux2 aux3 word_mod64Nat) anl anr))
				anrl anll (Lsyl anlr (sylc (!! fga_subRem aux4 aux5 aux6 word_mod64Nat) anl anr)) anrr
				(Lsyl anr (sylc (!! fga_subRem aux7 aux8 aux9 word_mod64Nat) anl anr))))
		# Words by type
		(theorem F fga_vtNat ((T X class)) #"fg_vt T X -> pNat X"
			'(eori (Lsyl anl anr) (Lsyl anl anr)))
		(theorem F fga_vtI32 ((T B class)) #"T = mz -> fg_vt T B -> ws_w32 B"
			'(eord (La1i anr)
				(exp @ sylc absurd (La1i (pPeano1 pZeroNat)) (mEqTrd (opsSym (Lsyl anl anr)) anl))))
		(theorem F fga_vtI64 ((T B class)) #"T = ms mz -> fg_vt T B -> ws_w64 B"
			'(eord (exp @ sylc absurd (La1i (pPeano1 pZeroNat)) (mEqTrd (opsSym anl) (Lsyl anl anr)))
				(La1i anr)))
		(theorem F fga_ne ((T class)) #"T = ms mz -> ~ T = mz"
			'(mtd (La1i (pPeano1 pZeroNat)) (exp @ mEqTrd (opsSym anl) anr)))
		(theorem F fga_w32Of ((G wff) (T Z class) (h #"G -> T = mz")) #"G -> fg_word T Z = pMul Z u100000000"
			'(Lsyl ws_ifT h))
		(theorem F fga_w64Of ((G wff) (T Z class) (h #"G -> T = ms mz")) #"G -> fg_word T Z = Z"
			'(Lsyl ws_ifF (Lsyl fga_ne h)))
		(theorem F fga_wordCong ((T X Y class)) #"X = Y -> fg_word T X = fg_word T Y"
			'(sylc (ws_ifEq Lbiid) Tmuleq1 Lid))
		(theorem F fga_w64Cong ((X Y class)) #"X = Y -> (ws_w64 X <-> ws_w64 Y)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F fga_w64Mul ((X class)) #"ws_w32 X -> ws_w64 (pMul X u100000000)"
			'(iand (sylc pMulNat anl (La1i tu100000000))
				(sylib (ordLtCongR fga_sq) (fga_ltMul anl (La1i tu100000000) anr (La1i wasm_zeroLt32)))))
		(theorem F fga_disjEq
			((G wff) (A B C D A2 B2 C2 class) (ha #"G -> A2 = A") (hb #"G -> B2 = B") (hc #"G -> C2 = C")
				(h #"G -> (pAdd A B = C \/ pAdd A B = pAdd C D)"))
			#"G -> (pAdd A2 B2 = C2 \/ pAdd A2 B2 = pAdd C2 D)"
			'(mpbird (oreqd (Teqeqd (Taddeqd ha hb) hc) (Teqeqd (Taddeqd ha hb) (Lsyl Taddeq1 hc))) h))
		# Frozen statements
		(theorem F fg_wordVt ((T X class)) #"fg_vt T X -> ws_w64 (fg_word T X)"
			'(eori (mpbird (Lsyl fga_w64Cong (fga_w32Of anl)) (Lsyl fga_w64Mul anr))
				(mpbird (Lsyl fga_w64Cong (fga_w64Of anl)) anr)))
		(theorem F fg_wordInj ((T X Y class))
			#"fg_vt T X -> fg_vt T Y -> (fg_word T X = fg_word T Y <-> X = Y)"
			'(exp @ ibida
				(Lmpd (La1i em) @ eord
					(exp @ fga_mulInj (Lsyl fga_vtNat (Lsyl anl anll)) (Lsyl fga_vtNat (Lsyl anr anll))
						(La1i tu100000000) (La1i wasm_zeroLt32)
						(mEqTrd (opsSym (fga_w32Of anr)) (mEqTrd anlr (fga_w32Of anr))))
					(exp @ mEqTrd (opsSym (Lsyl ws_ifF anr)) (mEqTrd anlr (Lsyl ws_ifF anr))))
				(Lsyl fga_wordCong anr)))
		(theorem F fg_vtAdd32 ((A B class)) #"ws_w32 A -> ws_w32 B -> ws_w32 (ws_add32 A B)"
			'(exp @ Lsyl anl (sylc (!! fga_addRem aux1 aux2 aux3 wasm_mod32Nat wasm_zeroLt32) anl anr)))
		(theorem F fg_vtAdd64 ((A B class)) #"ws_w64 A -> ws_w64 B -> ws_w64 (ws_add64 A B)"
			'(exp @ Lsyl anl (sylc (!! fga_addRem aux1 aux2 aux3 word_mod64Nat wasm_zeroLt64) anl anr)))
		(theorem F fg_vtSub32 ((A B class)) #"ws_w32 A -> ws_w32 B -> ws_w32 (ws_sub32 A B)"
			'(exp @ Lsyl anl (sylc (!! fga_subRem aux1 aux2 aux3 wasm_mod32Nat) anl anr)))
		(theorem F fg_vtSub64 ((A B class)) #"ws_w64 A -> ws_w64 B -> ws_w64 (ws_sub64 A B)"
			'(exp @ Lsyl anl (sylc (!! fga_subRem aux1 aux2 aux3 word_mod64Nat) anl anr)))
		(theorem F fg_arAdd ((T A B X class))
			#"fg_vt T A -> fg_vt T B -> (T = mz -> X = ws_add32 A B) -> (T = ms mz -> X = ws_add64 A B) -> pAdd (fg_word T A) (fg_word T B) = fg_word T X \/ pAdd (fg_word T A) (fg_word T B) = pAdd (fg_word T X) word_mod64"
			'(exp @ exp @ exp @ Lmpd an3l @ eord
				(exp @ fga_disjEq (fga_w32Of (Lsyl anl anr)) (fga_w32Of (Lsyl anl anr))
					(mEqTrd (fga_w32Of (Lsyl anl anr)) (Lsyl Tmuleq1 (Lmpd (Lsyl anl anr) (anwl anlr))))
					(sylc fga_add32 (Lsyl anr anr) (sylc fga_vtI32 (Lsyl anl anr) (anwl anllr))))
				(exp @ fga_disjEq (fga_w64Of (Lsyl anl anr)) (fga_w64Of (Lsyl anl anr))
					(mEqTrd (fga_w64Of (Lsyl anl anr)) (Lmpd (Lsyl anl anr) (anwl anr)))
					(sylc fga_add64 (Lsyl anr anr) (sylc fga_vtI64 (Lsyl anl anr) (anwl anllr))))))
		(theorem F fg_arSub ((T A B X class))
			#"fg_vt T A -> fg_vt T B -> (T = mz -> X = ws_sub32 A B) -> (T = ms mz -> X = ws_sub64 A B) -> pAdd (fg_word T X) (fg_word T B) = fg_word T A \/ pAdd (fg_word T X) (fg_word T B) = pAdd (fg_word T A) word_mod64"
			'(exp @ exp @ exp @ Lmpd an3l @ eord
				(exp @ fga_disjEq
					(mEqTrd (fga_w32Of (Lsyl anl anr)) (Lsyl Tmuleq1 (Lmpd (Lsyl anl anr) (anwl anlr))))
					(fga_w32Of (Lsyl anl anr)) (fga_w32Of (Lsyl anl anr))
					(sylc fga_sub32 (Lsyl anr anr) (sylc fga_vtI32 (Lsyl anl anr) (anwl anllr))))
				(exp @ fga_disjEq (mEqTrd (fga_w64Of (Lsyl anl anr)) (Lmpd (Lsyl anl anr) (anwl anr)))
					(fga_w64Of (Lsyl anl anr)) (fga_w64Of (Lsyl anl anr))
					(sylc fga_sub64 (Lsyl anr anr) (sylc fga_vtI64 (Lsyl anl anr) (anwl anllr))))))
		(theorem F fg_arEq32 ((A B class))
			#"ws_w32 A -> ws_w32 B -> (A = B -> ws_eq32 A B = ms mz) /\ (~ A = B -> ws_eq32 A B = mz)"
			'(!! fga_eqVal aux1 aux2 aux3))
		(theorem F fg_arEq64 ((A B class))
			#"ws_w64 A -> ws_w64 B -> (A = B -> ws_eq64 A B = ms mz) /\ (~ A = B -> ws_eq64 A B = mz)"
			'(!! fga_eqVal aux1 aux2 aux3))
		(theorem F fg_arEqz32 ((A class))
			#"ws_w32 A -> (A = mz -> ws_eqz32 A = ms mz) /\ (~ A = mz -> ws_eqz32 A = mz)"
			'(!! fga_eqzVal aux1 aux2 aux3))
		(theorem F fg_arEqz64 ((A class))
			#"ws_w64 A -> (A = mz -> ws_eqz64 A = ms mz) /\ (~ A = mz -> ws_eqz64 A = mz)"
			'(!! fga_eqzVal aux1 aux2 aux3))))
