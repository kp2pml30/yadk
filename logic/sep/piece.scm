(define-library (logic sep piece)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf gather)
		(prefix (only (logic nat numeral bridge) F) logic/nat/numeral/bridge:))
	(export F)
	(begin
		(define F (unit "logic/sep/piece"))
		(import-unit F logic/nat/numeral/bridge:F)
		(tactic F gather gather)
		(def F sp_part ((S class) (h a b set) (dummy x set)) wff
			#"A. x (((x es. h -> x es. a \/ x es. b) /\ ((x es. a -> x es. h) /\ (x es. b -> x es. h))) /\ (x es. a /\ x es. b -> x ec. S))")
		(def F sp_sep ((S P Q class) (dummy h a b set)) class #"{h | E. a E. b (sp_part S h a b /\ (a ec. P /\ b ec. Q))}")
		(def F sp_emp ((dummy h set)) class #"{h | zEmpty h}")
		(def F sp_le ((P Q class) (dummy h set)) wff #"A. h (h ec. P -> h ec. Q)")
		(def F sp_persistent ((S P class) (dummy h x set)) wff #"A. h (h ec. P -> A. x (x es. h -> x ec. S))")
		(theorem F sp_partH ((S class) (h a b set) (bound x set)) #"sp_part S h a b -> x es. h -> x es. a \/ x es. b"
			'(Lsyl anll (!! eal x)))
		(theorem F sp_partA ((S class) (h a b set) (bound x set)) #"sp_part S h a b -> x es. a -> x es. h"
			'(Lsyl (Lsyl anrl anl) (!! eal x)))
		(theorem F sp_partB ((S class) (h a b set) (bound x set)) #"sp_part S h a b -> x es. b -> x es. h"
			'(Lsyl (Lsyl anrr anl) (!! eal x)))
		(theorem F sp_partS ((S class) (h a b set) (bound x set)) #"sp_part S h a b -> x es. a /\ x es. b -> x ec. S"
			'(Lsyl anr (!! eal x)))
		(theorem F sp_partI ((S class) (G wff) (h a b set) (bound x set)
				(hh #"G -> x es. h -> x es. a \/ x es. b") (ha #"G -> x es. a -> x es. h") (hb #"G -> x es. b -> x es. h")
				(hs #"G -> x es. a /\ x es. b -> x ec. S"))
			#"G -> sp_part S h a b"
			'(!! iald x @ iand (iand hh (iand ha hb)) hs))
		(theorem F sp_flip ((a b c set)) #"a =s b -> (c es. a <-> c es. b)" (quote (ibid ax_9 (Lsyl ax_9 eqcom))))
		(theorem F sp_partCongr ((S class) (h k a b set)) #"h =s k -> (sp_part S h a b <-> sp_part S k a b)"
			'(!! aleqd x @ aneq1d @ aneqd (imeq1d sp_flip) (aneqd (imeq2d sp_flip) (imeq2d sp_flip))))
		(theorem F sp_sepAt ((S P Q class) (h set) (bound a b set)) #"h ec. sp_sep S P Q <-> E. a E. b (sp_part S h a b /\ (a ec. P /\ b ec. Q))"
			'(!! mBeta k (!! exeqd a @ !! exeqd b @ aneq1d sp_partCongr)))
		(theorem F sp_leAt ((P Q class) (bound h set)) #"sp_le P Q -> h ec. P -> h ec. Q" '(!! eal h))
		(theorem F pub sp_leId ((P class)) #"sp_le P P" '(!! ax_gen h Lid))
		(theorem F pub sp_leTrans ((P Q R class)) #"sp_le P Q -> sp_le Q R -> sp_le P R"
			'(exp @ !! iald h @ syld (Lsyl (!! sp_leAt h) anl) (Lsyl (!! sp_leAt h) anr)))
		(theorem F sp_sepI ((S P Q class) (h set) (bound a b set)) #"sp_part S h a b /\ (a ec. P /\ b ec. Q) -> h ec. sp_sep S P Q"
			'(Lsyl (bi2i (!! sp_sepAt a b)) (Lsyl (!! iex a) (!! iex b))))
		(theorem F sp_partEq ((S class) (h u v a b set)) #"u =s a /\ v =s b -> (sp_part S h a b <-> sp_part S h u v)"
			(proof
				(ua #"u =s a /\ v =s b -> (x1 es. a <-> x1 es. u)" (Lsyl sp_flip (Lsyl eqcom anl)))
				(vb #"u =s a /\ v =s b -> (x1 es. b <-> x1 es. v)" (Lsyl sp_flip (Lsyl eqcom anr)))
				(!! aleqd x1 (aneqd (aneqd (imeq2d (bitrd (oreq1d ua) (oreq2d vb))) (aneqd (imeq1d ua) (imeq1d vb))) (imeq1d (aneqd ua vb))))))
		(theorem F sp_sepI2 ((S P Q class) (h a b set)) #"sp_part S h a b /\ (a ec. P /\ b ec. Q) -> h ec. sp_sep S P Q"
			(proof
				(at #"(u1 =s a /\ v1 =s b) /\ (sp_part S h a b /\ (a ec. P /\ b ec. Q)) -> sp_part S h u1 v1 /\ (u1 ec. P /\ v1 ec. Q)"
					(iand (mpbid (Lsyl sp_partEq anl) anrl) (iand (sylc ax_8b (Lsyl eqcom anll) (Lsyl anrl anr)) (sylc ax_8b (Lsyl eqcom anlr) (Lsyl anrr anr)))))
				(Lsyl (bi2i (!! sp_sepAt u1 v1)) (!! put u1 (exp (!! put v1 (exp (Lsyl at (iand (iand anrl anl) anrr)))))))))
		(theorem F sp_sepE ((S P Q class) (r wff) (h set) (bound a b set) (hr #"sp_part S h a b /\ (a ec. P /\ b ec. Q) -> r"))
			#"h ec. sp_sep S P Q -> r"
			'(Lsyl (!! eex a (!! eex b hr)) (bi1i (!! sp_sepAt a b))))
		(theorem F sp_partComm ((S class) (h a b set)) #"sp_part S h a b -> sp_part S h b a"
			'(!! sp_partI x (syl6 orcom (!! sp_partH x)) (!! sp_partB x) (!! sp_partA x) (syl5 ancom (!! sp_partS x))))
		(theorem F pub sp_comm ((S P Q class)) #"sp_le (sp_sep S P Q) (sp_sep S Q P)"
			'(!! ax_gen h (!! sp_sepE a b (Lsyl (!! sp_sepI b a) (iand (Lsyl sp_partComm anl) (iand anrr anrl))))))
		(theorem F pub sp_mono ((S P Q A B class)) #"sp_le P A -> sp_le Q B -> sp_le (sp_sep S P Q) (sp_sep S A B)"
			'(exp @ !! iald h @ Lcom12 @ !! sp_sepE a b @ exp @ Lsyl (!! sp_sepI a b) @ iand anll @ iand
				(sylc (!! sp_leAt a) anrl (Lsyl anrl anl)) (sylc (!! sp_leAt b) anrr (Lsyl anrr anl))))
		(theorem F sp_empty ((a h set)) #"zEmpty h -> ~a es. h" 'emptyNo)
		(theorem F sp_unitPart ((S class) (h e set)) #"zEmpty e -> sp_part S h h e"
			'(!! sp_partI x (La1i orl) (La1i Lid) (Lsyl absurd sp_empty) (syl5 anr (Lsyl absurd sp_empty))))
		(theorem F sp_empI ((e set)) #"zEmpty e -> e ec. sp_emp"
			'(bi2i (!! mBeta k (!! aleqd i (noteqd sp_flip)))))
		(theorem F pub sp_unit ((S P class)) #"sp_le P (sp_sep S P sp_emp)"
			'(!! ax_gen h (mpi (!! emptySet e) (Lcom12 (!! eex e (exp (Lsyl (! sp_sepI2 _ _ _ h h e) (iand (Lsyl sp_unitPart anl) (iand anr (Lsyl sp_empI anl)))))))))) 
		(theorem F sp_shareAt ((S P class) (bound h x set)) #"sp_persistent S P -> h ec. P -> x es. h -> x ec. S"
			'(syl6 (!! eal x) (!! eal h)))
		(theorem F pub sp_dup ((S P class)) #"sp_persistent S P -> sp_le P (sp_sep S P P)"
			'(!! iald h (exp (Lsyl (! sp_sepI2 _ _ _ h h h) (iand
				(!! sp_partI x (La1i orl) (La1i Lid) (La1i Lid) (syl5 anl (imp (!! sp_shareAt h x)))) (iand anr anr))))))
		(def F local sp_rest ((h b c e set) (dummy x set)) wff #"A. x (x es. e <-> x es. h /\ (x es. b \/ x es. c))")
		(theorem F sp_restAt ((h b c e set) (bound x set)) #"sp_rest h b c e -> (x es. e <-> x es. h /\ (x es. b \/ x es. c))" '(!! eal x))
		(theorem F sp_restEx ((h b c set) (bound e set)) #"E. e sp_rest h b c e" '(!! separate e x))
		(def F local sp_two ((S class) (h d c a b e set)) wff #"(sp_part S h d c /\ sp_part S d a b) /\ sp_rest h b c e")
		(theorem F sp_assocs ((S class) (h d c a b e set)) #"sp_two S h d c a b e -> sp_part S h a e /\ sp_part S e b c"
			(proof
				(hd #"sp_two S h d c a b e -> x1 es. h -> x1 es. d \/ x1 es. c" (Lsyl (!! sp_partH x1) anll))
				(dh #"sp_two S h d c a b e -> x1 es. d -> x1 es. h" (Lsyl (!! sp_partA x1) anll))
				(ch #"sp_two S h d c a b e -> x1 es. c -> x1 es. h" (Lsyl (!! sp_partB x1) anll))
				(dcs #"sp_two S h d c a b e -> x1 es. d /\ x1 es. c -> x1 ec. S" (Lsyl (!! sp_partS x1) anll))
				(da #"sp_two S h d c a b e -> x1 es. d -> x1 es. a \/ x1 es. b" (Lsyl (!! sp_partH x1) anlr))
				(ad #"sp_two S h d c a b e -> x1 es. a -> x1 es. d" (Lsyl (!! sp_partA x1) anlr))
				(bd #"sp_two S h d c a b e -> x1 es. b -> x1 es. d" (Lsyl (!! sp_partB x1) anlr))
				(abs #"sp_two S h d c a b e -> x1 es. a /\ x1 es. b -> x1 ec. S" (Lsyl (!! sp_partS x1) anlr))
				(ee #"sp_two S h d c a b e -> (x1 es. e <-> x1 es. h /\ (x1 es. b \/ x1 es. c))" (Lsyl (!! sp_restAt x1) anr))
				(be #"sp_two S h d c a b e -> x1 es. b -> x1 es. e" (syld (exp (iand (imp (syld bd dh)) (orld anr))) (bi2d ee)))
				(ce #"sp_two S h d c a b e -> x1 es. c -> x1 es. e" (syld (exp (iand (imp ch) (orrd anr))) (bi2d ee)))
				(eb #"sp_two S h d c a b e -> x1 es. e -> x1 es. b \/ x1 es. c" (syl6 anr (bi1d ee)))
				(eas #"sp_two S h d c a b e -> x1 es. e -> x1 es. a -> x1 ec. S" (syld eb (eord (com23 (expd abs)) (com23 (syld ad (expd dcs))))))
				(iand (!! sp_partI x1 (syld hd (eord (syld da (orim2d be)) (syl6 orr ce))) (syld ad dh) (syl6 anl (bi1d ee)) (impd (com23 eas)))
					(!! sp_partI x1 eb be ce (impd (syld bd (expd dcs)))))))
		(theorem F sp_assoc1 ((S P Q R class) (h set) (bound d c a b set))
			#"(sp_part S h d c /\ c ec. R) /\ (sp_part S d a b /\ (a ec. P /\ b ec. Q)) -> h ec. sp_sep S P (sp_sep S Q R)"
			(proof
				(G #"((sp_part S h d c /\ c ec. R) /\ (sp_part S d a b /\ (a ec. P /\ b ec. Q))) /\ sp_rest h b c e1 -> sp_part S h a e1 /\ sp_part S e1 b c"
					(Lsyl (! sp_assocs S h d c a b e1) (iand (iand (Lsyl anll anl) (Lsyl anrl anl)) anr)))
				(in #"((sp_part S h d c /\ c ec. R) /\ (sp_part S d a b /\ (a ec. P /\ b ec. Q))) /\ sp_rest h b c e1 -> e1 ec. sp_sep S Q R"
					(Lsyl (!! sp_sepI b c) (iand (Lsyl anr G) (by gather))))
				(mpi (!! sp_restEx e1) (Lcom12 (!! eex e1 (Lcom12 (exp (Lsyl (!! sp_sepI a e1) (iand (Lsyl anl G) (iand (by gather) in))))))))))
		(theorem F pub sp_assoc ((S P Q R class)) #"sp_le (sp_sep S (sp_sep S P Q) R) (sp_sep S P (sp_sep S Q R))"
			'(!! ax_gen h (!! sp_sepE d c (Lsyl (imp (!! sp_sepE a b (expcom (!! sp_assoc1 d c a b)))) (iand anrl (iand anl anrr))))))
))
