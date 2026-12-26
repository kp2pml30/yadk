# The digits of an integer in the octets of an object
(define-library (frontend lisp lower proof numerals)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat fold) F) logic/nat/fold:)
		(prefix (only (logic word pow) F) logic/word/pow:)
		(prefix (only (model yair object machine) F) model/yair/object/machine:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/numerals"))
		(import-unit F logic/nat/fold:F)
		(import-unit F logic/word/pow:F)
		(import-unit F model/yair/object/machine:F)
		(def F lz_base () class "u100000000")
		(def F lz_digitPlace ((I class)) class "pMul u8 (ms I)")
		(def F lz_room ((N class)) class "pMul u8 (ms N)")
		(def F lz_digitAt ((D I X class)) wff #"(pNat I /\ (pNat X /\ paLT X lz_base)) /\ mem_raw_loadRel D (lz_digitPlace I) u8 X")
		(def F lz_weight ((N class)) class "word_pow lz_base N")
		(def F lz_digitStep ((D class) (dummy s t k x c set)) class
			#"relationClass s t (E. k E. x E. c ((s = pr k x /\ t = pr (ms k) (pAdd x (pMul c (lz_weight k)))) /\ (pNat x /\ lz_digitAt D k c)))")
		(def F lz_digitFold ((D N X class) (dummy z n v set)) wff
			#"E. z E. n E. v (((z = pr mz mz /\ n = N) /\ v = pr N X) /\ foldVal z (lz_digitStep D) n v)")
		(def F lz_digits ((D N X class)) wff #"(pNat N /\ pNat X) /\ lz_digitFold D N X")
))
