# How a state of the compiled program is one of the dialect
(define-library (frontend lisp lower proof sim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof one-octet) F) frontend/lisp/lower/proof/one-octet:)
		(prefix (only (frontend lisp lower proof cont) F) frontend/lisp/lower/proof/cont:)
		(prefix (only (frontend lisp lower proof word) F) frontend/lisp/lower/proof/word:)
		(prefix (only (frontend lisp lower proof small) F) frontend/lisp/lower/proof/small:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/sim"))
		(import-unit F frontend/lisp/lower/proof/one-octet:F)
		(import-unit F frontend/lisp/lower/proof/cont:F)
		(import-unit F frontend/lisp/lower/proof/word:F)
		(import-unit F frontend/lisp/lower/proof/small:F)

		(def F lz_storeOk ((H class) (dummy o v r b s d p x set)) wff
			(flat #"A. o A. v (pr o v e. H -> E. r E. b E. s E. d (
				(pNat o /\ v = yo_object yo_refKind r b s d) /\ (A. p (paLT p r -> E. x skv_is s p x) /\ bytes_seq d b)))"))
		(def F lz_buffer ((M U class)) wff #"(pNat U /\ paLT U u800000000000) /\ mem_raw_writable M U u10000")
		(def F lz_world ((Y C L H M Z class) (dummy u i v set)) wff
			(flat #"(lz_storeOnce H /\ lz_storeOk H) /\
				(E. u (lz_buffer M u /\ lz_word H Z u) /\ A. i A. v (pr i v e. L -> lz_repIn Y C H Z i v))"))
		(def F lz_newArgs ((Y C H J X A class) (dummy o s d n z i v t set)) wff
			(flat #"E. o E. s E. d E. n (
				((X = yo_ofObj o /\ pNat o) /\ ~ E. v pr o v e. H) /\
				((J = yb_set H o (yo_object yo_refKind (ms n) u8 s d) /\ (mem_raw_loadRel d mz u8 (lz_isArgs n) /\ ll_drop A n lm_nil)) /\
					(E. z pr mz z e. s /\ A. i A. v A. t (ll_drop A i (lm_pair v t) -> E. z (pr (ms i) z e. s /\ lz_rep Y C H z v)))))"))
		(def F lz_enters ((P B G H M A class) (dummy k set)) wff #"E. k (yo_enters P B G k /\ A = yo_state H M G k)")
		(def F lz_anys3 ((A B C class)) class #"sxd_from1 (sxd_cons (pr yo_any A) (sxd_cons (pr yo_any B) (sxd_cons (pr yo_any C) mz)))")
		(def F lz_anys4 ((A B C D class)) class
			#"sxd_from1 (sxd_cons (pr yo_any A) (sxd_cons (pr yo_any B) (sxd_cons (pr yo_any C) (sxd_cons (pr yo_any D) mz))))")
		(def F lz_returnBlock () class #"Tb0 (Tb1 (Tb0 (Tb1 u1)))")
		(def F lz_applyBlock () class #"Tb0 (Tb1 u1)")
		(def F lz_atReturn ((P Y C L A S class) (dummy h m z x k v c set)) wff
			(flat #"E. h E. m E. z E. x E. k E. v E. c (
				(lz_world Y C L h m z /\ (lz_rep Y C h x v /\ lz_cont Y C h k c)) /\
				(S = lm_rt (lm_one v) c /\ lz_enters P lz_returnBlock (lz_anys3 x k z) h m A))"))
		(def F lz_atApply ((P Y C L A S class) (dummy h j m z f x k v a c set)) wff
			(flat #"E. h E. j E. m E. z E. f E. x E. k E. v E. a E. c (
				((lz_world Y C L h m z /\ lz_newArgs Y C h j x a) /\ (lz_rep Y C h f v /\ lz_cont Y C h k c)) /\
				(S = lm_ap v a c /\ lz_enters P lz_applyBlock (lz_anys4 f x k z) j m A))"))
		(def F lz_sim ((P Y C L class) (dummy p a s g set)) class
			(flat #"{p | E. a E. s E. g (p = pr a (pr s (pr g g)) /\ (lz_atReturn P Y C L a s \/ lz_atApply P Y C L a s))}"))
		(def F lz_named ((Y C H D N G class) (dummy x t v z set)) wff
			(flat #"A. x (paLT x N <-> E. v pr x v e. D) /\ A. x A. t A. v (pr x (pr t v) e. D ->
				(t = yb_bv u1 /\ skv_is G (pAdd x (Tb1 u1)) (pr t v)) \/ E. z (skv_is G (pAdd x (Tb1 u1)) (pr yo_any z) /\
					(t = ll_value /\ lz_rep Y C H z v \/ (t = ll_env /\ lz_env Y C H z v \/ t = ll_cont /\ lz_cont Y C H z v))))"))
		))
