# Transpiled once from R3.1.1/stage/R2.2-zf.1a/words/arith.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1a words arith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.1a words numbers) F) R2.2-zf.1a/words/numbers:)
		(prefix (only (R2.3.3 stage R1.1.1 concrete concrete) F) R2.3.3/stage/R1.1.1/concrete/concrete:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1a/words/arith"))
		(import-unit F R2.2-zf.1a/words/numbers:F)
		(import-unit F R2.3.3/stage/R1.1.1/concrete/concrete:F)
		# WASM integer values: unsigned representatives below `2^32` and `2^64`
		(def F wasm_i32 ((x set)) wff #"word_below wasm_mod32 x")
		(def F wasm_i64 ((x set)) wff #"word_below word_mod64 x")
		# Arithmetic is R1.1.1's modulus-generic `word_addAt` / `word_subAt` at `M = 2^32, 2^64`
		(def F i32_add ((a b c set)) wff #"word_addAt wasm_mod32 a b c")
		(def F i64_add ((a b c set)) wff #"word_addAt word_mod64 a b c")
		(def F i32_sub ((a b c set)) wff #"word_subAt wasm_mod32 a b c")
		(def F i64_sub ((a b c set)) wff #"word_subAt word_mod64 a b c")
		# `r` is 1 if `P` holds, else 0
		(def F wasm_bool ((P wff) (r set)) wff #"(P /\ r = ms mz) \/ (~ P /\ r = mz)")
		(def F wasm_eq ((M class) (a b r set)) wff
			#"word_below M a /\ word_below M b /\ wasm_bool (a =s b) r")
		(def F wasm_eqz ((M class) (a r set)) wff #"word_below M a /\ wasm_bool (a = mz) r")
		(def F i32_eq ((a b r set)) wff #"wasm_eq wasm_mod32 a b r")
		(def F i64_eq ((a b r set)) wff #"wasm_eq word_mod64 a b r")
		(def F i32_eqz ((a r set)) wff #"wasm_eqz wasm_mod32 a r")
		(def F i64_eqz ((a r set)) wff #"wasm_eqz word_mod64 a r")
		# `i64.extend_i32_u`
		(def F i64_extendU ((a b set)) wff #"word_below wasm_mod32 a /\ b =s a")
		(theorem F pub wasm_addUnique ((M class) (a b c d set))
			#"pNat M -> word_addAt M a b c -> word_addAt M a b d -> c =s d"
			'(exp @ exp @ Lsyl (bi1i mSetEq) @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anr anlr) @ Lmpd
				(word_belowNat @ Lsyl anlr anr) @ Lmpd (word_belowNat @ Lsyl anlr anlr) @ Lsyl word_remUnique
				anll))
		(theorem F wasm_modCancel
			((G wff) (M B C D class) (nm #"G -> pNat M") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(nd #"G -> pNat D") (m #"G -> word_modEq M (pAdd B C) (pAdd B D)"))
			#"G -> word_modEq M C D"
			(fresh
				'(word_modElim m @ word_modI (Lsyl indNatCv @ Lsyl anll anr) (Lsyl indNatCv @ Lsyl anlr anr) @
					Lmpd
					(mEqTrd
						(opsSym @ Daddlass (sylc pMulNat (Lsyl indNatCv @ Lsyl anll anr) (anwl nm)) (anwl nb)
							(anwl nc)) @ mEqTrd (Lsyl anr anr)
						(Daddlass (sylc pMulNat (Lsyl indNatCv @ Lsyl anlr anr) (anwl nm)) (anwl nb) (anwl nd)))
					@ Lmpd (anwl nb) @ sylc word_cancel
					(sylc pAddNat (sylc pMulNat (Lsyl indNatCv @ Lsyl anll anr) (anwl nm)) (anwl nc))
					(sylc pAddNat (sylc pMulNat (Lsyl indNatCv @ Lsyl anlr anr) (anwl nm)) (anwl nd)))))
		(theorem F pub wasm_subUnique ((M class) (a b c d set))
			#"pNat M -> word_subAt M a b c -> word_subAt M a b d -> c =s d"
			'(exp @ exp @ Lsyl (bi1i mSetEq) @ word_canon anll (word_belowNat @ Lsyl anllr anlr)
				(word_belowNat @ Lsyl anllr anr) (Lsyl anr @ Lsyl anllr anlr) (Lsyl anr @ Lsyl anllr anr) @
				wasm_modCancel anll (word_belowNat @ Lsyl an3l anlr) (word_belowNat @ Lsyl anllr anlr)
				(word_belowNat @ Lsyl anllr anr) @ word_modTr anll
				(sylc pAddNat (word_belowNat @ Lsyl an3l anlr) (word_belowNat @ Lsyl anllr anlr))
				(word_belowNat @ Lsyl anlr anlr)
				(sylc pAddNat (word_belowNat @ Lsyl an3l anlr) (word_belowNat @ Lsyl anllr anr))
				(word_modSym @ word_modRem anll
					(sylc pAddNat (word_belowNat @ Lsyl an3l anlr) (word_belowNat @ Lsyl anllr anlr))
					(Lsyl anr anlr))
				(word_modRem anll
					(sylc pAddNat (word_belowNat @ Lsyl an3l anlr) (word_belowNat @ Lsyl anllr anr))
					(Lsyl anr anr))))
		(theorem F pub i32_addTotal ((a b set) (bound c set))
			#"wasm_i32 a -> wasm_i32 b -> E. c i32_add a b c"
			'(word_addTotal wasm_mod32Nat wasm_zeroLt32))
		(theorem F pub i64_addTotal ((a b set) (bound c set))
			#"wasm_i64 a -> wasm_i64 b -> E. c i64_add a b c"
			'(word_addTotal word_mod64Nat wasm_zeroLt64))
		(theorem F pub i32_addUnique ((a b c d set)) #"i32_add a b c -> i32_add a b d -> c =s d"
			'(wasm_addUnique wasm_mod32Nat))
		(theorem F pub i64_addUnique ((a b c d set)) #"i64_add a b c -> i64_add a b d -> c =s d"
			'(wasm_addUnique word_mod64Nat))
		(theorem F pub i32_addRange ((a b c set)) #"i32_add a b c -> wasm_i32 c"
			'(Lsyl anr anl))
		(theorem F pub i64_addRange ((a b c set)) #"i64_add a b c -> wasm_i64 c"
			'(Lsyl anr anl))
		(theorem F pub i32_subTotal ((a b set) (bound c set))
			#"wasm_i32 a -> wasm_i32 b -> E. c i32_sub a b c"
			'(word_subTotal wasm_mod32Nat))
		(theorem F pub i64_subTotal ((a b set) (bound c set))
			#"wasm_i64 a -> wasm_i64 b -> E. c i64_sub a b c"
			'(word_subTotal word_mod64Nat))
		(theorem F pub i32_subUnique ((a b c d set)) #"i32_sub a b c -> i32_sub a b d -> c =s d"
			'(wasm_subUnique wasm_mod32Nat))
		(theorem F pub i64_subUnique ((a b c d set)) #"i64_sub a b c -> i64_sub a b d -> c =s d"
			'(wasm_subUnique word_mod64Nat))
		(theorem F pub i32_subRange ((a b c set)) #"i32_sub a b c -> wasm_i32 c"
			'(Lsyl anr anll))
		(theorem F pub i64_subRange ((a b c set)) #"i64_sub a b c -> wasm_i64 c"
			'(Lsyl anr anll))
		# The i64 operations are R1.1.1's YAIR `(bv 64)` rows of `word_V`
		(theorem F pub i64_addYair ((a b c set)) #"wAdd word_V c64 a b c <-> i64_add a b c"
			'word_Add64)
		(theorem F pub i64_subYair ((a b c set)) #"wSub word_V c64 a b c <-> i64_sub a b c"
			'word_Sub64)
		(theorem F pub wasm_boolTotal ((P wff) (bound r set)) #"E. r wasm_bool P r"
			(fresh
				'(cases
					(!! opsUseNat k (La1i (pSuccNat pZeroNat)) @ !! put r @ exp @ orld @ iand (Lsyl anl anr)
						(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)))
					(!! opsUseZero e @ !! put r @ exp @ orrd @ iand (Lsyl anl anr)
						(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl mZeroBridge @ Lsyl anr anr))))))
		(theorem F pub wasm_boolUnique ((P wff) (r s set)) #"wasm_bool P r -> wasm_bool P s -> r =s s"
			'(exp @ Lmpd anl @ eord
				(exp @ Lmpd (anwl anr) @ eord
					(exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr)))
					(exp @ sylc absurd (Lsyl anl anr) (Lsyl anl anlr)))
				(exp @ Lmpd (anwl anr) @ eord (exp @ sylc absurd (Lsyl anl anlr) (Lsyl anl anr))
					(exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr))))))
		(theorem F pub wasm_boolI32 ((P wff) (r set)) #"wasm_bool P r -> wasm_i32 r"
			'(eori (lit_belowRep (La1i (pSuccNat pZeroNat)) (La1i wasm_oneLt32) anr)
				(lit_belowRep (La1i pZeroNat) (La1i wasm_zeroLt32) anr)))
		(theorem F pub wasm_eqTotal ((M class) (a b set) (bound r set))
			#"word_below M a -> word_below M b -> E. r wasm_eq M a b r"
			'(exp @ Lmpd (La1i (!! wasm_boolTotal r)) @ !! eximd r @ exp Lid))
		(theorem F pub wasm_eqUnique ((M class) (a b r s set)) #"wasm_eq M a b r -> wasm_eq M a b s -> r =s s"
			'(exp @ sylc wasm_boolUnique (Lsyl anr anl) (Lsyl anr anr)))
		(theorem F pub wasm_eqI32 ((M class) (a b r set)) #"wasm_eq M a b r -> wasm_i32 r"
			'(Lsyl wasm_boolI32 anr))
		(theorem F pub wasm_eqzTotal ((M class) (a set) (bound r set))
			#"word_below M a -> E. r wasm_eqz M a r"
			'(Lmpd (La1i (!! wasm_boolTotal r)) @ !! eximd r @ exp Lid))
		(theorem F pub wasm_eqzUnique ((M class) (a r s set)) #"wasm_eqz M a r -> wasm_eqz M a s -> r =s s"
			'(exp @ sylc wasm_boolUnique (Lsyl anr anl) (Lsyl anr anr)))
		(theorem F pub wasm_eqzI32 ((M class) (a r set)) #"wasm_eqz M a r -> wasm_i32 r"
			'(Lsyl wasm_boolI32 anr))
		(theorem F pub i64_extendTotal ((a set) (bound b set)) #"wasm_i32 a -> E. b i64_extendU a b"
			'(!! put b @ exp @ iand anr anl))
		(theorem F pub i64_extendI64 ((a b set)) #"i64_extendU a b -> wasm_i64 b"
			'(mpbid (Lsyl seq_belowCong (Lsyl eqcom anr)) @ iand (Lsyl anl anl) @ Lmpd (La1i wasm_mod32Lt64) @
				sylc ordTrans (word_belowNat anl) (Lsyl anr anl)))
		(theorem F pub i64_extendUnique ((a b c set)) #"i64_extendU a b -> i64_extendU a c -> b =s c"
			'(exp @ sylc eqtr4 (Lsyl anr anl) (Lsyl anr anr)))))
