(define-library (model yair object machine)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom machine) F) model/yair/bottom/machine:))
	(export F)
	(begin
		(define F (unit "model/yair/object/machine"))
		(import-unit F model/yair/bottom/machine:F)
		(def F yo_any () class #"pr u2 mz")
		(def F yo_ofCode ((S B class)) class #"pr mz (pr S B)")
		(def F yo_ofObj ((O class)) class #"pr u1 O")
		(def F yo_object ((K R B S D class)) class #"pr K (pr R (pr B (pr S D)))")
		(def F yo_has ((H O K R B S D class)) wff #"pr O (yo_object K R B S D) e. H")
		(def F yo_refKind () class #"u1")
		(def F yo_kind ((H X K class) (dummy s b o r c d set)) wff
			#"E. s E. b (X = yo_ofCode s b /\ K = mz) \/ E. o E. r E. b E. c E. d (X = yo_ofObj o /\ yo_has H o K r b c d)")
		(def F yo_readable ((H X class)) wff #"yo_kind H X yo_refKind")
		(def F yo_writable ((H X class)) wff #"yo_kind H X yo_refKind")
		(def F yo_comparable ((H X class)) wff #"yo_kind H X yo_refKind")
		(def F yo_toAny ((A class)) class #"pr (Tb0 (Tb1 u2)) (pr mz A)")
		(def F yo_cast ((S A class)) class #"pr (Tb0 (Tb1 u2)) (pr u1 (pr S A))")
		(def F yo_getKind ((A class)) class #"pr (Tb0 (Tb1 u2)) (pr u2 A)")
		(def F yo_eq ((A B class)) class #"pr (Tb0 (Tb1 u2)) (pr (Tb1 u1) (pr A B))")
		(def F yo_numSlots ((A class)) class #"pr (Tb0 (Tb1 u2)) (pr u4 A)")
		(def F yo_numOctets ((A class)) class #"pr (Tb0 (Tb1 u2)) (pr (Tb1 u2) A)")
		(def F yo_readSlot ((A I class)) class #"pr (Tb0 (Tb1 u2)) (pr (Tb0 (Tb1 u1)) (pr A I))")
		(def F yo_writeSlot ((A I B class)) class #"pr (Tb0 (Tb1 u2)) (pr (Tb1 (Tb1 u1)) (pr A (pr I B)))")
		(def F yo_readOctets ((K A I class)) class #"pr (Tb0 (Tb1 u2)) (pr u8 (pr K (pr A I)))")
		(def F yo_writeOctets ((K A I B class)) class #"pr (Tb0 (Tb1 u2)) (pr (Tb1 u4) (pr K (pr A (pr I B))))")
		(def F yo_refEmpty () class #"pr (Tb1 (Tb1 u2)) mz")
		(def F yo_valueOp ((P H F G V class) (dummy a c s b x y z k set)) wff
			#"E. b E. s E. k (F = yb_addr b /\ (pr b (pr s k) e. P /\ V = pr (yb_code s) b)) \/ (F = yo_refEmpty /\ V = pr yo_any (yo_ofObj mz)) \/ E. a E. x (yb_at G a yo_any x /\ (F = yo_toAny a /\ V = pr yo_any x \/ E. k (F = yo_getKind a /\ (yo_kind H x k /\ V = pr (yb_bv u40) k)) \/ E. s E. b (F = yo_cast s a /\ (x = yo_ofCode s b /\ V = pr (yb_code s) b)) \/ E. c E. y E. z (F = yo_eq a c /\ (yb_at G c yo_any y /\ ((yo_comparable H x /\ yo_comparable H y) /\ (V = pr (yb_bv u1) z /\ (x = y /\ z = u1 \/ ~ x = y /\ z = mz))))))) \/ E. a E. s E. b (F = yo_toAny a /\ (yb_at G a (yb_code s) b /\ V = pr yo_any (yo_ofCode s b)))")
		(def F yo_objectOp ((H F G V H2 class) (dummy a o k r b s d i p c x n e set)) wff
			#"E. a E. o E. k E. r E. b E. s E. d ((yb_at G a yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ ((yo_readable H (yo_ofObj o) /\ H2 = H) /\ (F = yo_numSlots a /\ V = pr (yb_bv u40) r \/ F = yo_numOctets a /\ V = pr (yb_bv u40) b \/ E. i E. p E. x (yb_at G i (yb_bv u40) p /\ (F = yo_readSlot a i /\ ((paLT p r /\ pr p x e. s) /\ V = pr yo_any x) \/ E. n (F = yo_readOctets n a i /\ (mem_raw_loadRel d p n x /\ V = pr (yb_bv (pMul u8 n)) x))))) \/ (yo_writable H (yo_ofObj o) /\ V = mz) /\ E. i E. p E. c E. x (yb_at G i (yb_bv u40) p /\ (F = yo_writeSlot a i c /\ ((paLT p r /\ yb_at G c yo_any x) /\ H2 = yb_set H o (yo_object k r b (yb_set s p x) d)) \/ E. n E. e (F = yo_writeOctets n a i c /\ ((yb_at G c (yb_bv (pMul u8 n)) x /\ mem_raw_storeRel d p n x e) /\ H2 = yb_set H o (yo_object k r b s e)))))))")
		(def F yo_op ((P F H M G V H2 M2 E class) (dummy n x set)) wff
			#"(yo_valueOp P H F G V \/ E. n E. x (F = yb_const n x /\ (yb_bits n x /\ V = pr (yb_bv n) x)) \/ yb_int F G V) /\ (H2 = H /\ (M2 = M /\ E = mz)) \/ yo_objectOp H F G V H2 /\ (M2 = M /\ E = mz) \/ (mem_raw_op F G M V M2 /\ E = mz \/ linux_amd64_op F G M V M2 E) /\ H2 = H")
		(def F yo_new ((R B J A C D class)) class #"pr (Tb0 (Tb0 (Tb1 u1))) (pr R (pr B (pr (pr J A) (pr C D))))")
		(def F yo_makes ((H R B O H2 class) (dummy e set)) wff
			#"(R = mz /\ B = mz) /\ (O = mz /\ H2 = H) \/ ~ (R = mz /\ B = mz) /\ ((pNat O /\ ~ E. e pr O e e. H) /\ H2 = yb_set H O (yo_object yo_refKind R B (seq_rep (yo_ofObj mz) R) (seq_rep mz B)))")
		(def F yo_newArgs ((G A O class)) class #"yb_set (yb_args G A) u1 (pr yo_any (yo_ofObj O))")
		(def F yo_state ((H M G K class)) class #"pr H (pr M (pr G K))")
		(def F yo_enters ((P B G K class)) wff #"pr B (pr (yb_types G) K) e. P")
		(def F yo_newStep ((P H M G K T class) (dummy r b j a c d x y k l o h set)) wff
			#"E. r E. b E. j E. a E. c E. d E. x E. y E. k E. l ((K = yo_new r b j a c d /\ (yb_at G r (yb_bv u40) x /\ yb_at G b (yb_bv u40) y)) /\ ((yb_argsOk G a /\ ~ E. o pr u1 o e. a) /\ yo_enters P j (yo_newArgs G a mz) k) /\ (yb_argsOk G d /\ yo_enters P c (yb_args G d) l) /\ (E. o E. h (yo_makes H x y o h /\ T = yo_state h M (yo_newArgs G a o) k) \/ ~ (x = mz /\ y = mz) /\ T = yo_state H M (yb_args G d) l))")
		(def F yo_step ((P class) (dummy s t h m g k e r x f j i v n c a b w set)) class
			#"relationClass s t (E. h E. m E. g E. k E. e E. r ((s = yo_state h m g k /\ t = pr e r) /\ (E. x E. f E. j E. v E. n E. i (yo_op P f h m g v i n e /\ (k = yb_let x f j /\ (~ v = mz /\ r = yo_state i n (yb_set g x v) j) \/ k = yb_do f j /\ (v = mz /\ r = yo_state i n g j))) \/ E. c E. w (k = linux_amd64_exit c /\ (yb_at g c (yb_bv u40) w /\ (e = linux_amd64_exitEvent w /\ r = mz))) \/ e = mz /\ (E. c E. i E. j (k = yb_branch c i j /\ (yb_at g c (yb_bv u1) u1 /\ r = yo_state h m g i \/ yb_at g c (yb_bv u1) mz /\ r = yo_state h m g j)) \/ E. a E. j ((yb_argsOk g a /\ r = yo_state h m (yb_args g a) j) /\ (E. b (k = yb_jump b a /\ yo_enters P b (yb_args g a) j) \/ E. c E. b (k = yb_jumpInd c a /\ (yb_at g c (yb_code (yb_types (yb_args g a))) b /\ yo_enters P b (yb_args g a) j)))) \/ yo_newStep P h m g k r))))")
		(def F yo_start ((P class) (dummy s k set)) class
			#"{s | E. k (pr mz (pr mz k) e. P /\ s = yo_state (yb_set mz mz (yo_object yo_refKind mz mz mz mz)) mz mz k)}")
		(def F yo_traces ((P class)) class #"traces (yo_start P) (yo_step P)")))
