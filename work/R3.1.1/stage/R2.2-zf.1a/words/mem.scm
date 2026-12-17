# Transpiled once from R3.1.1/stage/R2.2-zf.1a/words/mem.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1a words mem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1a words le) F) R3.1.1/stage/R2.2-zf.1a/words/le:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1a/words/mem"))
		(import-unit F R3.1.1/stage/R2.2-zf.1a/words/le:F)
		# The access `[A, A + N)` lies inside the `Z`-octet memory `Mem`
		(def F wasm_inMem ((Mem Z A N class) (dummy r set)) wff
			#"bytes_seq Mem Z /\ pNat A /\ pNat N /\ E. r (finiteNat r /\ pAdd (pAdd A N) r = Z)")
		# `x` is the value of the `N` octets of `Mem` at `A` under the encoding `L`
		(def F wasm_load ((L N Mem A class) (x set) (dummy s set)) wff
			#"E. s (s = bytes_slice Mem A N /\ iterEdge s x L)")
		# `Mem2` is `Mem` with the `N`-octet encoding of `x` written at `A`
		(def F wasm_store ((L N Mem A class) (x set) (Mem2 class) (dummy s set)) wff
			#"E. s (iterEdge s x L /\ Mem2 = seq_write Mem A s N)")
		(theorem F wasm_sliceCong ((A B S K class)) #"A = B -> bytes_slice A S K = bytes_slice B S K"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux4 @ aneq2d @ aneq2d @ !! exeqd aux3 @ aneq2d seq_edgeCong))
		(theorem F wasm_writeCongW ((S A W U K class)) #"W = U -> seq_write S A W K = seq_write S A U K"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux4 @ aneq2d @ oreq1d @ !! exeqd aux3 @ aneq2d seq_edgeCong))
		(theorem F pub wasm_inSlice ((Mem Z A N class))
			#"wasm_inMem Mem Z A N -> bytes_seq (bytes_slice Mem A N) N"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(!! opsUse r anr @ Lsyl (bi2i seq_bytes) @ Lmpd
					(bytes_gapCases (sylc pAddNat (anwl anllr) (anwl anlr)) (Lsyl indNatCv anrl) anrr) @ Lmpd
					(anwl anlr) @ Lmpd (anwl anllr) @ Lsyl seq_sliceSeq (Lsyl (bi1i seq_bytes) (anwl an3l)))))
		(theorem F pub wasm_loadTotal ((L K N Mem Z A class) (bound x set))
			#"wasm_levOk L K N -> wasm_inMem Mem Z A N -> E. x wasm_load L N Mem A x"
			'(exp @ !! opsUse s (Lsyl seq_materialize @ Lsyl (bi1i seq_bytes) @ Lsyl wasm_inSlice anr) @
				Lmpd
				(sylc wasm_levT (anwl anl) @ mpbird (Lsyl wasm_bseqCong anr)
					(anwl @ Lsyl wasm_inSlice anr)) @ !! eximd x @ exp @ !! put aux1 @ exp @ iand
				(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr)) (mpbird (Lsyl edgeL anl) (Lsyl anr anr))))
		(theorem F pub wasm_loadUnique ((L K N Mem A class) (x y set))
			#"wasm_levOk L K N -> wasm_load L N Mem A x -> wasm_load L N Mem A y -> x =s y"
			'(exp @ exp @ !! opsUse s anlr @ !! opsUse s2 (anwl anr) @ Lmpd
				(mpbird (Lsyl edgeL @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anl anlr) (opsSym @ Lsyl anl anr))
					(Lsyl anr anr)) @ sylc wasm_levF an4l (Lsyl anr anlr)))
		(theorem F pub wasm_loadRange ((L K N Mem A class) (x set))
			#"wasm_levOk L K N -> wasm_load L N Mem A x -> word_below K x"
			'(exp @ !! opsUse s anr @ Lsyl anl @ sylc wasm_levB anll (Lsyl anr anr)))
		(theorem F pub wasm_storeOut ((L N Mem A Mem2 class) (x i b set))
			#"wasm_store L N Mem A x Mem2 -> ~ seq_win A N i -> (bytes_at Mem2 i b <-> bytes_at Mem i b)"
			'(exp @ !! opsUse s anl @ bitrd (Lsyl seq_edgeCong @ Lsyl anr anr) (Lsyl seq_writeOut anlr)))
		(theorem F pub wasm_storeUnique ((L K N Mem A Mem2 Mem3 class) (x set))
			#"wasm_levOk L K N -> wasm_store L N Mem A x Mem2 -> wasm_store L N Mem A x Mem3 -> Mem2 = Mem3"
			'(exp @ exp @ !! opsUse s anlr @ !! opsUse s2 (anwl anr) @ mEqTrd (Lsyl anr anlr) @ mEqTrd
				(Lsyl wasm_writeCongW @ Lsyl (bi2i mSetEq) @ Lmpd (Lsyl anl anr) @ sylc wasm_levU an4l
					(Lsyl anl anlr)) (opsSym @ Lsyl anr anr)))
		(theorem F pub wasm_storeAt ((L N Mem A class) (x s set))
			#"iterEdge s x L -> wasm_store L N Mem A x (seq_write Mem A s N)"
			'(!! put aux1 @ exp @ iand (mpbird (Lsyl edgeL anl) anr)
				(Lsyl wasm_writeCongW @ opsSym @ Lsyl (bi2i mSetEq) anl)))
		(theorem F pub wasm_storeSeq ((L K N Mem Z A Mem2 class) (x set))
			#"wasm_levOk L K N -> wasm_inMem Mem Z A N -> wasm_store L N Mem A x Mem2 -> bytes_seq Mem2 Z"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ !! opsUse s anr @ !! opsUse r (Lsyl anr @ anwl anlr) @ mpbird
					(Lsyl wasm_bseqCong @ Lsyl anr anlr) @ Lsyl (bi2i seq_bytes) @ Lmpd anrr @ Lmpd
					(Lsyl indNatCv anrl) @ Lmpd (Lsyl anllr @ Lsyl anlr anll) @ sylc seq_writeSeq
					(Lsyl (bi1i seq_bytes) @ Lsyl an3l @ Lsyl anlr anll)
					(Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB (Lsyl anll anll) (Lsyl anl anlr)))))
		(theorem F pub wasm_storeLoad ((L K N Mem Z A Mem2 class) (x set))
			#"wasm_levOk L K N -> wasm_inMem Mem Z A N -> wasm_store L N Mem A x Mem2 -> wasm_load L N Mem2 A x"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ exp @ !! opsUse s anr @ !! opsUse r (Lsyl anr @ anwl anlr) @ put @ exp @ iand
					(mEqTrd (Lsyl (bi2i mSetEq) anl) @ opsSym @ mEqTrd
						(Lsyl wasm_sliceCong @ Lsyl anr @ Lsyl anlr anr) @ Lmpd (Lsyl anrr anr) @ Lmpd
						(Lsyl indNatCv @ Lsyl anrl anr) @ Lmpd (Lsyl anllr @ Lsyl anlr @ Lsyl anll anr) @ sylc
						seq_writeSlice (Lsyl (bi1i seq_bytes) @ Lsyl an3l @ Lsyl anlr @ Lsyl anll anr)
						(Lsyl (bi1i seq_bytes) @ Lsyl anr @ sylc wasm_levB (Lsyl anll @ Lsyl anll anr)
							(Lsyl anl @ Lsyl anlr anr))) (mpbird (Lsyl edgeL anl) @ Lsyl anl @ Lsyl anlr anr))))
		(theorem F pub wasm_loadStore ((L K N Mem Z A class) (x set))
			#"wasm_levOk L K N -> wasm_inMem Mem Z A N -> wasm_load L N Mem A x -> wasm_store L N Mem A x Mem"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(exp @ exp @ !! opsUse s anr @ !! opsUse r (Lsyl anr @ anwl anlr) @ put @ exp @ iand
					(mpbird (Lsyl edgeL anl) @ Lsyl anr @ Lsyl anlr anr)
					(mEqTrd
						(opsSym @ Lmpd (Lsyl anrr anr) @ Lmpd (Lsyl indNatCv @ Lsyl anrl anr) @ Lmpd
							(Lsyl anlr @ Lsyl anlr @ Lsyl anll anr) @ Lmpd
							(Lsyl anllr @ Lsyl anlr @ Lsyl anll anr) @ Lsyl seq_writeSelf
							(Lsyl (bi1i seq_bytes) @ Lsyl an3l @ Lsyl anlr @ Lsyl anll anr))
						(Lsyl wasm_writeCongW @ mEqTrd (opsSym @ Lsyl anl @ Lsyl anlr anr)
							(opsSym @ Lsyl (bi2i mSetEq) anl))))))
		# `i32.load` / `i32.store`: 4 little-endian octets
		(def F i32_load ((Mem A class) (x set)) wff #"wasm_load wasm_lev4 u4 Mem A x")
		(def F i32_store ((Mem A class) (x set) (Mem2 class)) wff #"wasm_store wasm_lev4 u4 Mem A x Mem2")
		(theorem F pub i32_loadTotal ((Mem Z A class) (bound x set))
			#"wasm_inMem Mem Z A u4 -> E. x i32_load Mem A x"
			'(wasm_loadTotal wasm_lev4Ok))
		(theorem F pub i32_loadUnique ((Mem A class) (x y set))
			#"i32_load Mem A x -> i32_load Mem A y -> x =s y"
			'(wasm_loadUnique wasm_lev4Ok))
		(theorem F pub i32_loadRange ((Mem A class) (x set)) #"i32_load Mem A x -> wasm_i32 x"
			'(wasm_loadRange wasm_lev4Ok))
		(theorem F pub i32_storeTotal ((Mem A class) (x set) (bound s set))
			#"wasm_i32 x -> E. s i32_store Mem A x (seq_write Mem A s u4)"
			'(Lsyl (!! eximi s wasm_storeAt) (!! wasm_levE s wasm_lev4Ok)))
		(theorem F pub i32_storeSeq ((Mem Z A Mem2 class) (x set))
			#"wasm_inMem Mem Z A u4 -> i32_store Mem A x Mem2 -> bytes_seq Mem2 Z"
			'(wasm_storeSeq wasm_lev4Ok))
		(theorem F pub i32_storeLoad ((Mem Z A Mem2 class) (x set))
			#"wasm_inMem Mem Z A u4 -> i32_store Mem A x Mem2 -> i32_load Mem2 A x"
			'(wasm_storeLoad wasm_lev4Ok))
		(theorem F pub i32_loadStore ((Mem Z A class) (x set))
			#"wasm_inMem Mem Z A u4 -> i32_load Mem A x -> i32_store Mem A x Mem"
			'(wasm_loadStore wasm_lev4Ok))
		(theorem F pub i32_storeUnique ((Mem A Mem2 Mem3 class) (x set))
			#"i32_store Mem A x Mem2 -> i32_store Mem A x Mem3 -> Mem2 = Mem3"
			'(wasm_storeUnique wasm_lev4Ok))
		(theorem F pub i32_storeOut ((Mem A Mem2 class) (x i b set))
			#"i32_store Mem A x Mem2 -> ~ seq_win A u4 i -> (bytes_at Mem2 i b <-> bytes_at Mem i b)"
			'wasm_storeOut)
		# `i64.load` / `i64.store`: 8 little-endian octets
		(def F i64_load ((Mem A class) (x set)) wff #"wasm_load wasm_lev8 u8 Mem A x")
		(def F i64_store ((Mem A class) (x set) (Mem2 class)) wff #"wasm_store wasm_lev8 u8 Mem A x Mem2")
		(theorem F pub i64_loadTotal ((Mem Z A class) (bound x set))
			#"wasm_inMem Mem Z A u8 -> E. x i64_load Mem A x"
			'(wasm_loadTotal wasm_lev8Ok))
		(theorem F pub i64_loadUnique ((Mem A class) (x y set))
			#"i64_load Mem A x -> i64_load Mem A y -> x =s y"
			'(wasm_loadUnique wasm_lev8Ok))
		(theorem F pub i64_loadRange ((Mem A class) (x set)) #"i64_load Mem A x -> wasm_i64 x"
			'(wasm_loadRange wasm_lev8Ok))
		(theorem F pub i64_storeTotal ((Mem A class) (x set) (bound s set))
			#"wasm_i64 x -> E. s i64_store Mem A x (seq_write Mem A s u8)"
			'(Lsyl (!! eximi s wasm_storeAt) (!! wasm_levE s wasm_lev8Ok)))
		(theorem F pub i64_storeSeq ((Mem Z A Mem2 class) (x set))
			#"wasm_inMem Mem Z A u8 -> i64_store Mem A x Mem2 -> bytes_seq Mem2 Z"
			'(wasm_storeSeq wasm_lev8Ok))
		(theorem F pub i64_storeLoad ((Mem Z A Mem2 class) (x set))
			#"wasm_inMem Mem Z A u8 -> i64_store Mem A x Mem2 -> i64_load Mem2 A x"
			'(wasm_storeLoad wasm_lev8Ok))
		(theorem F pub i64_loadStore ((Mem Z A class) (x set))
			#"wasm_inMem Mem Z A u8 -> i64_load Mem A x -> i64_store Mem A x Mem"
			'(wasm_loadStore wasm_lev8Ok))
		(theorem F pub i64_storeUnique ((Mem A Mem2 Mem3 class) (x set))
			#"i64_store Mem A x Mem2 -> i64_store Mem A x Mem3 -> Mem2 = Mem3"
			'(wasm_storeUnique wasm_lev8Ok))
		(theorem F pub i64_storeOut ((Mem A Mem2 class) (x i b set))
			#"i64_store Mem A x Mem2 -> ~ seq_win A u8 i -> (bytes_at Mem2 i b <-> bytes_at Mem i b)"
			'wasm_storeOut)))
