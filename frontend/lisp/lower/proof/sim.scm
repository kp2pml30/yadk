# How a state of the compiled program is one of the dialect
(define-library (frontend lisp lower proof sim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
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
		(define V 'xSetS)

		(def F lz_storeOk ((H class) (dummy o v r b s d p x set)) wff
			(flat #"A. o A. v (pr o v e. H -> E. r E. b E. s E. d (
				(pNat o /\ v = yo_object yo_refKind r b s d) /\ (A. p (paLT p r -> E. x skv_is s p x) /\ bytes_seq d b)))"))
		(def F lz_buffer ((M U class)) wff #"(pNat U /\ paLT U u800000000000) /\ mem_raw_writable M U u10000")
		(def F lz_linuxBuffer ((dummy x m u set)) class #"{x | E. m E. u (x = pr m u /\ lz_buffer m u)}")
		(def F local lzLinuxAtBuf ((X class) (dummy m u set)) wff #"E. m E. u (X = pr m u /\ lz_buffer m u)")
		(theorem F lzLinuxAtBufC ((X Z class)) #"X = Z -> (lzLinuxAtBuf X <-> lzLinuxAtBuf Z)" (proof (by congr)))
		(theorem F lzLinuxAtBufE ((X class) (bound m u set)) #"lzLinuxAtBuf X -> E. m E. u (X = pr m u /\ lz_buffer m u)" 'Lid)
		(theorem F lzLinuxAtBufI ((X class) (bound m u set)) #"X = pr m u /\ lz_buffer m u -> lzLinuxAtBuf X" (ex '(m u) 'Lid))
		(theorem F lzLinuxBufIn1 ((x1 set) (bound x m u set)) #"x1 ec. lz_linuxBuffer <-> E. m E. u (x1 = pr m u /\ lz_buffer m u)"
			'(!! mBeta x (!! exeqd m (!! exeqd u (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F lzLinuxBufIn ((x1 set)) #"x1 ec. lz_linuxBuffer <-> lzLinuxAtBuf x1" '(!! lzLinuxBufIn1 x m u))
		(theorem F lzBufferC ((m u a b set)) #"m = a /\ u = b -> (lz_buffer m u <-> lz_buffer a b)" (proof (by congr)))
		(theorem F lzLinuxBufTo ((m u set)) #"lzLinuxAtBuf (pr m u) -> lz_buffer m u"
			(uses '(m1 u1) '(!! lzLinuxAtBufE m1 u1) `(mpbird (Lsyl lzBufferC (xInjD ,V ,V ,V ,V ,(fst 'anr))) ,(snd 'anr))))
		(theorem F lzLinuxBufFrom ((m u set)) #"lz_buffer m u -> lzLinuxAtBuf (pr m u)"
			(wits `((m1 ,V) (u1 ,V))
				`(Lsyl (!! lzLinuxAtBufI m1 u1) (iand (opsSym ,(cong2 (at 2 1) (at 2 2))) (mpbird (Lsyl lzBufferC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F pub lz_linuxBufferAt ((m u set)) #"pr m u e. lz_linuxBuffer <-> lz_buffer m u"
			`(ibii
				(Lsyl lzLinuxBufTo ,(uses '(x) '(bi1i (!! df_clel x)) `(mpbid (Lsyl lzLinuxAtBufC ,(fst 'anr)) (Lsyl (bi1i lzLinuxBufIn) ,(snd 'anr)))))
				(!! opsUse x (La1i ,(pS V V)) (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x)
					(iand anr (Lsyl (bi2i lzLinuxBufIn) (mpbird (Lsyl lzLinuxAtBufC anr) (Lsyl lzLinuxBufFrom anl)))))))))
		(def F lz_world ((U Y C L H M Z class) (dummy u i v set)) wff
			(flat #"(lz_storeOnce H /\ lz_storeOk H) /\
				(E. u (pr M u e. U /\ lz_word H Z u) /\ A. i A. v (pr i v e. L -> lz_repIn Y C H Z i v))"))
		(def F lz_newIn ((H G class) (o set) (dummy a v set)) wff #"(lz_grows H G /\ ~ E. v pr o v e. H) /\ A. a A. v (pr a v e. G -> a = o \/ pr a v e. H)")
		(def F lz_newArgs ((Y C H J X A class) (dummy o s d n z i v t set)) wff
			(flat #"E. o E. s E. d E. n (
				(X = yo_ofObj o /\ (lz_newIn H J o /\ pNat o)) /\
				((skv_obj J o (ms (ms n)) u8 s d /\ (lz_storeOnce J /\ lz_storeOk J)) /\ (((paLT n u8000000 /\ mem_raw_loadRel d mz u8 (lz_isArgs n)) /\ ll_drop A n lm_nil) /\
					A. i A. v A. t (ll_drop A i (lm_pair v t) -> E. z (pr (ms i) z e. s /\ lz_rep Y C H z v)))))"))
		(def F lz_enters ((P B G H M A class) (dummy k set)) wff #"E. k (yo_enters P B G k /\ A = yo_state H M G k)")
		(def F lz_anys3 ((A B C class)) class #"sxd_from1 (sxd_cons (pr yo_any A) (sxd_cons (pr yo_any B) (sxd_cons (pr yo_any C) mz)))")
		(def F lz_anys4 ((A B C D class)) class
			#"sxd_from1 (sxd_cons (pr yo_any A) (sxd_cons (pr yo_any B) (sxd_cons (pr yo_any C) (sxd_cons (pr yo_any D) mz))))")
		(def F lz_returnBlock () class #"Tb0 (Tb1 (Tb0 (Tb1 u1)))")
		(def F lz_applyBlock () class #"Tb0 (Tb1 u1)")
		(def F lz_atReturn ((U P Y C L A S class) (dummy h m z x k v c set)) wff
			(flat #"E. h E. m E. z E. x E. k E. v E. c (
				(lz_world U Y C L h m z /\ (lz_rep Y C h x v /\ lz_cont Y C h k c)) /\
				(S = lm_rt (lm_one v) c /\ lz_enters P lz_returnBlock (lz_anys3 x k z) h m A))"))
		(def F lz_atApply ((U P Y C L A S class) (dummy h j m z f x k v a c set)) wff
			(flat #"E. h E. j E. m E. z E. f E. x E. k E. v E. a E. c (
				((lz_world U Y C L h m z /\ lz_newArgs Y C h j x a) /\ (lz_rep Y C h f v /\ lz_cont Y C h k c)) /\
				(S = lm_ap v a c /\ lz_enters P lz_applyBlock (lz_anys4 f x k z) j m A))"))
		(def F lz_sim ((U P Y C L class) (dummy p a s g set)) class
			(flat #"{p | E. a E. s E. g (p = pr a (pr s (pr g g)) /\ (lz_atReturn U P Y C L a s \/ lz_atApply U P Y C L a s))}"))
		(def F lz_single ((D class) (dummy x w t v u set)) wff #"A. x A. w (pr x w e. D -> E. t E. v A. u (pr x u e. D <-> u = pr t v))")
		(def F lz_named ((Y C H D N G class) (dummy x t v z set)) wff
			(flat #"lz_single D /\ (A. x (paLT x N <-> E. v pr x v e. D) /\ A. x A. t A. v (pr x (pr t v) e. D ->
				(t = yb_bv u1 /\ skv_is G (pAdd x (Tb1 u1)) (pr t v)) \/ E. z (skv_is G (pAdd x (Tb1 u1)) (pr yo_any z) /\
					(t = ll_value /\ lz_rep Y C H z v \/ (t = ll_env /\ lz_env Y C H z v \/ t = ll_cont /\ lz_cont Y C H z v)))))"))
		))
