# The invariant of a copy under way
(define-library (backend collector proof copy)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (backend object proof arena) F) backend/object/proof/arena:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/copy"))
		(import-unit F backend/object/proof/arena:F)
		(def F cgc_word ((U Q X class)) wff #"mem_raw_loadRel U Q u8 X")
		(def F cgc_off ((Q K O P class)) wff #"~ paLT Q P \/ ~ paLT O (pAdd Q K)")
		(def F cgc_head ((R B H class)) wff
			#"(paLT R u80000000 /\ paLT B u100000000) /\ H = pAdd (pAdd u8000000000000000 (pMul u100000000 R)) B")
		(def F cgc_headAt ((U V H class) (dummy q set)) wff #"E. q (pAdd q u8 = V /\ cgc_word U q H)")
		(def F cgc_round ((B C class) (dummy k set)) wff #"E. k (pNat k /\ C = pMul u8 k) /\ (~ paLT C B /\ paLT C (pAdd B u8))")
		(def F cgc_tile ((V R B Q N class) (dummy c set)) wff #"E. c (cgc_round B c /\ obl_region V R c Q N)")
		(def F cgc_obj ((I V R B S D class) (dummy k set)) wff #"~ V = mz /\ E. k yo_has I V k R B S D")
		(def F cgc_fills ((S R class) (dummy i x y set)) wff
			#"A. i A. x A. y (pr i x e. S -> pr i y e. S -> x = y) /\ A. i (E. x pr i x e. S <-> word_below R i)")
		(def F cgc_sound ((I class) (dummy o x y k r b s d set)) wff
			#"A. o A. x A. y (pr o x e. I -> pr o y e. I -> x = y) /\ A. o A. x (pr o x e. I -> E. k E. r E. b E. s E. d (x = yo_object k r b s d /\ (cgc_fills s r /\ (o = mz <-> (r = mz /\ b = mz)))))")
		(def F cgc_low ((L I C class) (dummy k o w set)) wff
			#"paLT mz C /\ (A. k A. w (pr k w e. L -> paLT w C) /\ A. o A. w (pr o w e. I -> o = mz \/ ~ paLT o C))")
		(def F cgc_addrs ((I A class) (dummy o w e set)) wff
			#"E. e pr mz e e. I /\ A. o A. w (pr o w e. A <-> o = w /\ E. e pr o e e. I)")
		(def F cgc_apart ((I O P class) (dummy v r b s d q n w c f t e u m set)) wff
			#"A. v A. r A. b A. s A. d A. q A. n (cgc_obj I v r b s d /\ cgc_tile v r b q n -> (~ paLT q O /\ ~ paLT P (pAdd q n)) /\ A. w A. c A. f A. t A. e A. u A. m (cgc_obj I w c f t e /\ cgc_tile w c f u m -> ~ v = w -> obl_clear q n u m))")
		(def F cgc_olds ((U L A I F class) (dummy v r b s d h n set)) wff
			#"A. v A. r A. b A. s A. d (cgc_obj I v r b s d -> obl_body U L A v r b s d /\ E. h (cgc_headAt U v h /\ (pr v h e. F \/ ~ E. n pr v n e. F /\ cgc_head r b h)))")
		(def F cgc_none () class #"yb_set mz mz mz")
		(def F cgc_facts ((U L C A I O P class)) wff
			#"(cgc_low L I C /\ (cgc_addrs I A /\ cgc_sound I)) /\ (cgc_apart I O P /\ obl_under U)")
		(def F cgc_rest ((U L C A I O P class)) wff #"cgc_facts U L C A I O P /\ cgc_olds U L A I cgc_none")
		(def F cgc_halves ((U C O P T E class) (dummy n m set)) wff
			#"E. n E. m (((pNat O /\ pNat n) /\ (pNat T /\ pNat m)) /\ (((pAdd O n = P /\ pAdd T m = E) /\ (~ paLT m n /\ cgc_off O n T E)) /\ ((mem_raw_readable U O n /\ mem_raw_readable U T m) /\ (~ paLT T C /\ ~ paLT u800000000000 E))))")
		(def F cgc_map ((I F class) (dummy v w n m e set)) wff
			#"pr mz mz e. F /\ (A. v A. n (pr v n e. F -> E. e pr v e e. I) /\ (A. v A. n A. m (pr v n e. F -> pr v m e. F -> n = m) /\ A. v A. w A. n (pr v n e. F -> pr w n e. F -> v = w)))")
		(def F cgc_whole ((U L F N R B S D class) (dummy h set)) wff #"obl_body U L F N R B S D /\ E. h (cgc_headAt U N h /\ cgc_head R B h)")
		(def F cgc_begun ((U V R B Q class) (dummy h set)) wff #"cgc_word U Q V /\ E. h (cgc_word U (pAdd Q u8) h /\ cgc_head R B h)")
		(def F cgc_copy ((I F V N R B S D Q M class)) wff #"(pr V N e. F /\ cgc_obj I V R B S D) /\ cgc_tile N R B Q M")
		(def F cgc_copies ((U L I F T X Y S G class) (dummy v n r b s d q m i w c f t e u k l set)) wff
			#"(A. v A. n A. r A. b A. s A. d (pr v n e. F /\ cgc_obj I v r b s d -> E. q E. m cgc_tile n r b q m) /\ A. v A. n A. r A. b A. s A. d A. q A. m (cgc_copy I F v n r b s d q m -> ((~ paLT q T /\ ~ paLT G (pAdd q m)) /\ ((q = X /\ m = Y \/ ~ paLT X (pAdd q m) /\ cgc_whole U L F n r b s d) \/ ~ paLT q S /\ cgc_begun U v r b q)) /\ A. w A. c A. f A. t A. e A. u A. k A. l (cgc_copy I F w c f t e u k l -> ~ v = w -> obl_clear q m k l))) /\ A. i (pNat i /\ (~ paLT i T /\ paLT i G) -> E. v E. n E. r E. b E. s E. d E. q E. m (cgc_copy I F v n r b s d q m /\ seq_win q m i))")
		(def F cgc_inv ((U L C A I F O P T E X Y S G class) (dummy k set)) wff
			#"(cgc_facts U L C A I O P /\ cgc_halves U C O P T E) /\ ((cgc_map I F /\ cgc_olds U L A I F) /\ (cgc_copies U L I F T X Y S G /\ (((pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S))) /\ E. k (obl_space U G k /\ pAdd G k = E))))")
		(def F cgc_sent ((U L F D Z J class) (dummy i x y set)) wff
			#"A. i A. x (pr i x e. Z /\ paLT i J -> E. y (obl_any L F x y /\ cgc_word U (pAdd D (pMul u8 i)) y))")
		(def F cgc_unsent ((U L A Q Z J class) (dummy i x y set)) wff
			#"A. i A. x (pr i x e. Z /\ ~ paLT i J -> E. y (obl_any L A x y /\ cgc_word U (pAdd Q (pMul u8 i)) y))")
		(def F cgc_sweep ((U L A F Q D Z J class)) wff #"cgc_unsent U L A Q Z J /\ cgc_sent U L F D Z J")
		(def F cgc_turned ((R S class) (dummy i j x set)) class #"relationClass j x (E. i (pAdd (ms j) i = R /\ pr i x e. S))")
		(def F cgc_hole ((I F X Y H Q R K Z class) (dummy v n b s d set)) wff
			#"E. v E. n E. b E. s E. d ((pr v n e. F /\ cgc_obj I v R b s d) /\ ((cgc_head R b H /\ cgc_round b K) /\ ((obl_region v R K Q Y /\ obl_region n R K X Y) /\ Z = cgc_turned R s)))")
		(define F (congr-lemmas F '((cgc_fills 2 #t) (cgc_tile 5 #t) (cgc_obj 6 #t) (cgc_head 3 #t) (cgc_turned 2 #f) (cgc_whole 8 #t)
			(cgc_word 3 #t) (cgc_headAt 3 #t) (cgc_sent 6 #t) (cgc_hole 9 #t) (cgc_inv 14 #t) (cgc_sweep 8 #t) (cgc_copy 10 #t)
			(cgc_off 4 #t) (cgc_round 2 #t) (cgc_begun 5 #t) (obl_clear 4 #t))))))
