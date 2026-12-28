(define-library (model yair ghosts memory)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf gather)
		(logic zf context)
		(prefix (only (model yair bottom access) F) model/yair/bottom/access:)
		(prefix (only (logic sep piece) F) logic/sep/piece:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/memory"))
		(import-unit F model/yair/bottom/access:F)
		(import-unit F logic/sep/piece:F)
		(def F yg_mine ((U I B class)) class #"pr mz (pr U (pr I B))")
		(def F yg_frozen ((I B class)) class #"pr u1 (pr I B)")
		(def F yg_shared ((dummy x i b set)) class #"{x | E. i E. b x = yg_frozen i b}")
		(def F yg_all ((dummy u set)) class #"{u | finiteNat u}")
		(def F yg_row ((R M Q class) (dummy t set)) wff #"(pNat R /\ pNat M) /\ A. t (finiteNat t -> pAdd R (pMul (ms M) t) e. Q)")
		(def F yg_share ((Q class) (dummy u r m set)) wff #"A. u (u ec. Q -> u ec. yg_all) /\ E. r E. m yg_row r m Q")
		(def F yg_and ((P Q class)) class #"sp_sep yg_shared P Q")
		(def F yg_mem ((M class) (dummy i b c set)) wff
			#"A. i A. b (bytes_at M i b -> word_below word_mod8 b) /\ A. i A. b A. c (bytes_at M i b -> bytes_at M i c -> b =s c)")
		(def F yg_in ((M class) (h set) (dummy u i b c set)) wff
			#"A. u A. i A. b ((yg_mine u i b e. h \/ yg_frozen i b e. h -> bytes_at M i b) /\ (yg_mine u i b e. h -> u ec. yg_all)) /\ A. u A. i A. b A. c ~ (yg_mine u i b e. h /\ yg_frozen i c e. h)")
		(def F yg_range ((Q A K W class) (dummy h x u j i b set)) class
			#"{h | A. x (x es. h <-> E. u E. j E. i E. b ((u ec. Q /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b)))}")
		(def F yg_roRange ((A K W class) (dummy h x j i b set)) class
			#"{h | A. x (x es. h <-> E. j E. i E. b ((word_below K j /\ pAdd A j = i) /\ (bytes_at W j b /\ x = yg_frozen i b)))}")
		(def F yg_word ((A K X class)) wff #"(pNat A /\ ~ paLT word_mod64 (pAdd A K)) /\ (mem_raw_size K /\ yb_bits (pMul u8 K) X)")
		(def F yg_own ((Q A K X class) (dummy h set)) class #"{h | yg_word A K X /\ h ec. yg_range Q A K (mem_raw_le K X)}")
		(def F yg_ro ((A K X class) (dummy h set)) class #"{h | yg_word A K X /\ h ec. yg_roRange A K (mem_raw_le K X)}")
		(theorem F yg_isC ((a b set) (C class)) #"a =s b -> (a ec. C <-> b ec. C)" '(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F pub yg_ownIs ((Q A K X class) (h set)) #"h ec. yg_own Q A K X <-> yg_word A K X /\ h ec. yg_range Q A K (mem_raw_le K X)"
			'(!! mBeta k (aneq2d yg_isC)))
		(theorem F pub yg_roIs ((A K X class) (h set)) #"h ec. yg_ro A K X <-> yg_word A K X /\ h ec. yg_roRange A K (mem_raw_le K X)"
			'(!! mBeta k (aneq2d yg_isC)))
		# The atoms are sets, equal by their parts, and none is both mine and frozen
		(define tag0 '(yg_setN pZeroNat))
		(define tag1 '(yg_setN (gd1 pZeroNat)))
		(define two '(yg_setP yg_setS yg_setS))
		(define three '(yg_setP yg_setS (yg_setP yg_setS yg_setS)))
		(theorem F yg_mineSet ((bound x set) (u i b set)) #"E. x x = yg_mine u i b" (list 'yg_setP tag0 three))
		(theorem F yg_frozenSet ((bound x set) (i b set)) #"E. x x = yg_frozen i b" (list 'yg_setP tag1 two))
		(theorem F yg_mineInj1 ((x u i b v j c set)) #"x = yg_mine u i b /\ x = yg_mine v j c -> pr u (pr i b) = pr v (pr j c)"
			`(Lsyl anr (yg_prInjD ,tag0 ,three ,tag0 ,three (mEqTrd (opsSym anl) anr))))
		(theorem F yg_mineInj ((x u i b v j c set)) #"x = yg_mine u i b /\ x = yg_mine v j c -> u =s v /\ (i =s j /\ b =s c)"
			(proof
				(e2 #"x = yg_mine u i b /\ x = yg_mine v j c -> u = v /\ pr i b = pr j c"
					(yg_prInjD yg_setS (yg_setP yg_setS yg_setS) yg_setS (yg_setP yg_setS yg_setS) yg_mineInj1))
				(iand (Lsyl (bi1i mSetEq) (anld e2)) (Lsyl (anim (bi1i mSetEq) (bi1i mSetEq)) (yg_prInjD yg_setS yg_setS yg_setS yg_setS (anrd e2))))))
		(theorem F yg_zeroNotOne () #"~ mz = u1"
			'(mt (mpbird ordLtCongR (La1i (ax_mp (ordLtSuccSelf pZeroNat) (bi1i (ax_mp (Teqcom Tb10) ordLtCongR))))) (ordIrrefl pZeroNat)))
		(theorem F yg_mineFrozen ((x u i b j c set) (q wff)) #"x = yg_mine u i b /\ x = yg_frozen j c -> q"
			`(sylc absurd (La1i yg_zeroNotOne) (Lsyl anl (yg_prInjD ,tag0 ,three ,tag1 ,two (mEqTrd (opsSym anl) anr)))))
		(theorem F yg_elI ((bound x set) (h set) (C class)) #"x = C /\ x es. h -> C e. h"
			'(Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anl (Lsyl (bi2i mMember) anr)))))
		(theorem F yg_elE ((bound x set) (h set) (C class)) #"C e. h -> E. x (x = C /\ x es. h)"
			'(Lsyl (!! eximi x (anim Lid (bi1i mMember))) (bi1i (!! df_clel x))))
		(theorem F yg_setEl ((t set) (C class)) #"t e. C <-> t ec. C"
			'(ibii (Lsyl (!! eex x (mpbid (Lsyl yg_isC (Lsyl (bi1i mSetEq) anl)) anr)) (bi1i (!! df_clel x)))
				(Lsyl (bi2i (!! df_clel x)) (!! put x (exp (iand (Lsyl (bi2i mSetEq) anl) (mpbird (Lsyl yg_isC anl) anr)))))))
		# What a piece says of the memory
		(theorem F yg_inAt ((M class) (h set) (bound u i b set))
			#"yg_in M h -> (yg_mine u i b e. h \/ yg_frozen i b e. h -> bytes_at M i b) /\ (yg_mine u i b e. h -> u ec. yg_all)"
			(named '(Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (!! eal u) anl)))))
		(theorem F yg_inM ((M class) (h set) (bound x u i b set)) #"yg_in M h -> x = yg_mine u i b /\ x es. h -> bytes_at M i b /\ u ec. yg_all"
			'(syl5 (!! yg_elI x) (Lsyl (exp (iand (Lmpd (Lsyl orl anr) anll) (Lmpd anr anlr))) (!! yg_inAt u i b))))
		(theorem F yg_inF ((M class) (h set) (bound x i b set)) #"yg_in M h -> x = yg_frozen i b /\ x es. h -> bytes_at M i b"
			'(syl5 (!! yg_elI x) (Lsyl (exp (Lmpd (Lsyl orr anr) anll)) (!! yg_inAt u1 i b))))
		(theorem F yg_inN ((M class) (h set) (bound x y u i b c set) (q (wff x y u i b c)))
			#"yg_in M h -> (x = yg_mine u i b /\ x es. h) /\ (y = yg_frozen i c /\ y es. h) -> q"
			(named '(exp (sylc absurd (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (!! eal u) (Lsyl anr anl)))))
				(iand (Lsyl (!! yg_elI x) (Lsyl anl anr)) (Lsyl (!! yg_elI y) (Lsyl anr anr)))))))
		(theorem F yg_memB ((M class) (bound i b set)) #"yg_mem M -> bytes_at M i b -> word_below word_mod8 b"
			(named '(Lsyl (!! eal b) (Lsyl (!! eal i) anl))))
		(theorem F yg_memU ((M class) (bound i b c set)) #"yg_mem M -> bytes_at M i b -> bytes_at M i c -> b =s c"
			(named '(Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal i) anr)))))
		(theorem F yg_rangeAt ((Q A K W class) (h set) (bound x u j i b set))
			#"h ec. yg_range Q A K W <-> A. x (x es. h <-> E. u E. j E. i E. b ((u ec. Q /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b)))"
			'(!! mBeta k (!! aleqd x (bieq1d yg_flip))))
		(theorem F yg_roRangeAt ((A K W class) (h set) (bound x j i b set))
			#"h ec. yg_roRange A K W <-> A. x (x es. h <-> E. j E. i E. b ((word_below K j /\ pAdd A j = i) /\ (bytes_at W j b /\ x = yg_frozen i b)))"
			'(!! mBeta k (!! aleqd x (bieq1d yg_flip))))
		(theorem F yg_rangeE ((Q A K W class) (h set) (bound x u j i b set))
			#"h ec. yg_range Q A K W -> x es. h -> E. u E. j E. i E. b ((u ec. Q /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b))"
			'(bi1d (Lsyl (!! eal x) (bi1i (!! yg_rangeAt x u j i b)))))
		(theorem F yg_rangeI ((Q A K W class) (h set) (bound x u j i b set))
			#"h ec. yg_range Q A K W -> (u ec. Q /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b) -> x es. h"
			'(syl5 (Lsyl (!! iex u) (Lsyl (!! iex j) (Lsyl (!! iex i) (!! iex b)))) (bi2d (Lsyl (!! eal x) (bi1i (!! yg_rangeAt x u j i b))))))
		(theorem F yg_roRangeE ((A K W class) (h set) (bound x j i b set))
			#"h ec. yg_roRange A K W -> x es. h -> E. j E. i E. b ((word_below K j /\ pAdd A j = i) /\ (bytes_at W j b /\ x = yg_frozen i b))"
			'(bi1d (Lsyl (!! eal x) (bi1i (!! yg_roRangeAt x j i b)))))
		(theorem F yg_roRangeI ((A K W class) (h set) (bound x j i b set))
			#"h ec. yg_roRange A K W -> (word_below K j /\ pAdd A j = i) /\ (bytes_at W j b /\ x = yg_frozen i b) -> x es. h"
			'(syl5 (Lsyl (!! iex j) (Lsyl (!! iex i) (!! iex b))) (bi2d (Lsyl (!! eal x) (bi1i (!! yg_roRangeAt x j i b))))))
		(theorem F yg_sharedI ((bound x i b set)) #"x = yg_frozen i b -> x ec. yg_shared"
			'(Lsyl (bi2i (!! mBeta y (!! exeqd i (!! exeqd b (Lsyl Teqeq1 (bi2i mSetEq)))))) (Lsyl (!! iex i) (!! iex b))))
		(theorem F yg_sharedE ((bound x i b set)) #"x ec. yg_shared -> E. i E. b x = yg_frozen i b"
			'(bi1i (!! mBeta y (!! exeqd i (!! exeqd b (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F pub yg_roPersistent ((A K W class)) #"sp_persistent yg_shared (yg_roRange A K W)"
			`(!! ax_gen h (!! iald x (exp ,(uses '(j i b) '(imp (!! yg_roRangeE x j i b)) '(Lsyl (!! yg_sharedI x i b) (Lsyl anr anrr)))))))
		(theorem F yg_mineOnly ((bound x set) (u i b set) (q (wff x))) #"x = yg_mine u i b /\ x ec. yg_shared -> q"
			(uses '(j c) '(Lsyl (!! yg_sharedE x j c) anr) '(Lsyl yg_mineFrozen (iand anll anr))))
		# A piece of a true piece that has the octets of W tells that they are in the memory
		(def F local yg_sub ((a h set) (dummy x set)) wff #"A. x (x es. a -> x es. h)")
		(theorem F yg_subAt ((a h set) (bound x set)) #"yg_sub a h -> x es. a -> x es. h" '(!! eal x))
		(theorem F yg_subA ((S class) (h a e set)) #"sp_part S h a e -> yg_sub a h" '(!! iald x (!! sp_partA x)))
		(theorem F yg_subB ((S class) (h a e set)) #"sp_part S h a e -> yg_sub e h" '(!! iald x (!! sp_partB x)))
		(theorem F yg_subTrans ((a e h set)) #"yg_sub a e -> yg_sub e h -> yg_sub a h"
			'(exp (!! iald x (syld (Lsyl (!! yg_subAt x) anl) (Lsyl (!! yg_subAt x) anr)))))
		(def F local yg_says ((M A K W class) (dummy j i b set)) wff
			#"A. j A. i A. b ((word_below K j /\ pAdd A j = i) /\ bytes_at W j b -> bytes_at M i b)")
		(theorem F yg_saysAt ((M A K W class) (bound j i b set))
			#"yg_says M A K W -> (word_below K j /\ pAdd A j = i) /\ bytes_at W j b -> bytes_at M i b"
			'(Lsyl (!! eal b) (Lsyl (!! eal i) (!! eal j))))
		(theorem F yg_rowSome ((R M Q class) (bound u set)) #"yg_row R M Q -> E. u u ec. Q"
			(named '(!! opsUse z (La1i emptySet) (Lsyl (Lsyl (!! eximi u anr) (bi1i (!! df_clel u))) (Lmpd (Lsyl finiteZero anr) (Lsyl (!! eal z) (Lsyl anr anl)))))))
		(theorem F yg_shareSome ((Q class) (bound u set)) #"yg_share Q -> E. u u ec. Q" (named '(Lsyl (!! eex r (!! eex m (!! yg_rowSome u))) anr)))
		(theorem F yg_shareAll ((Q class) (bound u set)) #"yg_share Q -> u ec. Q -> u ec. yg_all" (named '(Lsyl (!! eal u) anl)))
		(theorem F yg_rangeSays ((M Q A K W class) (h a set))
			#"(yg_share Q /\ yg_in M h) /\ (yg_sub a h /\ a ec. yg_range Q A K W) -> yg_says M A K W"
			`(!! iald j (!! iald i (!! iald b (exp ,(uses '(u) '(Lsyl (!! yg_shareSome u) (Lsyl anll anl)) (uses '(x) '(La1i (!! yg_mineSet x))
				'(anld (sylc (!! yg_inM x u i b) (Lsyl (Lsyl anlr anl) anll) (iand anr
					(sylc (!! yg_subAt x) (Lsyl (Lsyl anrl anl) anll) (sylc (!! yg_rangeI x u j i b) (Lsyl (Lsyl anrr anl) anll)
						(iand (iand anlr (Lsyl anrl anll)) (iand (Lsyl anrr anll) anr))))))))))))))
		(theorem F yg_roSays ((M A K W class) (h a set))
			#"yg_in M h /\ (yg_sub a h /\ a ec. yg_roRange A K W) -> yg_says M A K W"
			`(!! iald j (!! iald i (!! iald b (exp ,(uses '(x) '(La1i (!! yg_frozenSet x))
				'(sylc (!! yg_inF x i b) (Lsyl (Lsyl anl anl) anl) (iand anr
					(sylc (!! yg_subAt x) (Lsyl (Lsyl anrl anl) anl) (sylc (!! yg_roRangeI x j i b) (Lsyl (Lsyl anrr anl) anl)
						(iand (Lsyl anrl anl) (iand (Lsyl anrr anl) anr))))))))))))
		(theorem F yg_addr ((A K class) (bound j i set)) #"pNat A /\ word_below K j -> E. i pAdd A j = i"
			'(!! opsUseNat n (sylc pAddNat anl (word_belowNat anr)) (!! put i (exp (opsSym (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)))))))
		(theorem F yg_same ((M W class) (bound j i b c set)) #"(yg_mem M /\ (bytes_at M i b /\ bytes_at M i c)) /\ bytes_at W j c -> bytes_at W j b"
			'(mpbird (Lsyl edgeR (Lmpd (Lsyl anrr anl) (sylc (!! yg_memU i b c) anll (Lsyl anrl anl)))) anr))
		(theorem F yg_agreeAt ((M A K X Y class) (bound j b set))
			#"(((pNat A /\ (bytes_seq X K /\ bytes_seq Y K)) /\ yg_mem M) /\ (yg_says M A K X /\ yg_says M A K Y)) /\ bytes_at X j b -> bytes_at Y j b"
			`(Lmpd (anld (sylc (!! bytes_bound j b) (Lsyl anrl (Lsyl anll anl)) anr)) (exp
				,(uses '(c) '(sylc (!! bytes_total j c) (Lsyl anrr (Lsyl anll anll)) anr)
					(uses '(i) '(Lsyl (!! yg_addr j i) (iand (Lsyl anl (Lsyl anll (Lsyl anll anl))) anlr))
						'(Lsyl (!! yg_same j i b c) (iand (iand (Lsyl anlr (Lsyl anll anll)) (iand
							(sylc (!! yg_saysAt j i b) (Lsyl anrl (Lsyl anll anll)) (iand (iand anllr anr) (Lsyl anlr anll)))
							(sylc (!! yg_saysAt j i c) (Lsyl anrr (Lsyl anll anll)) (iand (iand anllr anr) anlr)))) anlr)))))))
		(theorem F yg_saysEq ((M A K X Y class))
			#"((pNat A /\ (bytes_seq X K /\ bytes_seq Y K)) /\ yg_mem M) /\ (yg_says M A K X /\ yg_says M A K Y) -> X = Y"
			'(Lmpd (!! iald j (!! iald b (ibid (exp (!! yg_agreeAt j b))
					(exp (Lsyl (!! yg_agreeAt j b) (iand (iand (iand (iand (Lsyl anl an3l) (iand (Lsyl anrr an3l) (Lsyl anrl an3l))) anllr) (iand (Lsyl anrr anl) (Lsyl anrl anl))) anr))))))
				(sylc bytes_ext (Lsyl anrl anll) (Lsyl anrr anll))))
		# What the memory has there is a sequence, as W is
		(def F local yg_pts ((B C class) (dummy j b set)) wff #"A. j A. b (bytes_at B j b -> bytes_at C j b)")
		(theorem F yg_ptsAt ((B C class) (bound j b set)) #"yg_pts B C -> bytes_at B j b -> bytes_at C j b" '(Lsyl (!! eal b) (!! eal j)))
		(theorem F yg_ptsIn ((B C class) (bound t j b set)) #"yg_pts B C /\ t ec. B -> E. j E. b zOp j b t -> t ec. C"
			'(Lcom12 (!! eex j (!! eex b (Lcom12 (exp (sylc bsAtMember anr (sylc (!! yg_ptsAt j b) anll (Lsyl (!! bsEdge t) (iand anr anlr))))))))))
		(theorem F yg_sliceIn ((M A K W class) (bound j b set))
			#"((pNat A /\ bytes_seq W K) /\ yg_mem M) /\ yg_says M A K W -> bytes_at (bytes_slice M A K) j b -> bytes_at W j b"
			`(syl5 (bi1i (!! bytes_sliceAt i)) (impd (exp (Lcom12 (!! eex i (Lcom12 (exp
				,(uses '(c) '(sylc (!! bytes_total j c) (Lsyl anllr anll) anlr)
					'(Lsyl (!! yg_same j i b c) (iand (iand (Lsyl anllr anll) (iand (Lsyl anr anlr)
						(sylc (!! yg_saysAt j i c) (Lsyl anlr anll) (iand (iand anllr (Lsyl anl anlr)) anr)))) anr)))))))))))
		(theorem F yg_sliceOut ((M A K W class) (bound j b set))
			#"(((pNat A /\ bytes_seq W K) /\ yg_mem M) /\ yg_says M A K W) /\ bytes_at W j b -> bytes_at (bytes_slice M A K) j b"
			`(Lmpd (anld (sylc (!! bytes_bound j b) (Lsyl anlr anll) anr)) (exp ,(uses '(i) '(Lsyl (!! yg_addr j i) (iand (Lsyl anl (Lsyl anll anll)) anr))
				'(Lsyl (bi2i (!! bytes_sliceAt i)) (iand anlr (Lsyl (!! iex i) (iand anr
					(sylc (!! yg_saysAt j i b) (Lsyl anlr anll) (iand (iand anlr anr) (Lsyl anr anll)))))))))))
		(theorem F yg_saysSlice ((M A K W class)) #"((pNat A /\ bytes_seq W K) /\ yg_mem M) /\ yg_says M A K W -> bytes_slice M A K = W"
			(named '(!! iald t (ibid
				(exp (sylc (!! yg_ptsIn t j b) (iand (Lsyl (!! iald j (!! iald b (!! yg_sliceIn j b))) anl) anr) (Lsyl (!! bytes_cleanRel j b) anr)))
				(exp (sylc (!! yg_ptsIn t j b) (iand (Lsyl (!! iald j (!! iald b (exp (!! yg_sliceOut j b)))) anl) anr) (sylc (!! bsShape t j b) (Lsyl anr (Lsyl anll anl)) anr)))))))
		# The pieces of P * Q and P * (Q * R)
		(theorem F yg_andE ((P Q class) (G r wff) (h set) (bound a e set) (hr #"(sp_part yg_shared h a e /\ (a ec. P /\ e ec. Q)) /\ G -> r"))
			#"G -> h ec. yg_and P Q -> r"
			'(Lcom12 (!! sp_sepE a e (exp hr))))
		(theorem F yg_and3E ((P Q R class) (G r wff) (h set) (bound a e c d set)
				(hr #"((sp_part yg_shared h a e /\ yg_sub c e) /\ (a ec. P /\ c ec. Q)) /\ G -> r"))
			#"G -> h ec. yg_and P (yg_and Q R) -> r"
			(proof
				(s #"(sp_part yg_shared e c d /\ (c ec. Q /\ d ec. R)) /\ ((sp_part yg_shared h a e /\ (a ec. P /\ e ec. yg_and Q R)) /\ G) -> (sp_part yg_shared h a e /\ yg_sub c e) /\ (a ec. P /\ c ec. Q)"
					(iand (iand (Lsyl anll anr) (Lsyl yg_subA anll)) (iand (Lsyl anrl (Lsyl anl anr)) (Lsyl anrl anl))))
				(!! yg_andE a e (Lmpd (Lsyl anrr anl) (!! yg_andE c d (Lsyl hr (iand s (Lsyl anr anr))))))))
		(theorem F yg_twoSays ((M Q O A K X Y class) (h a c e set))
			#"((sp_part yg_shared h a e /\ yg_sub c e) /\ (a ec. yg_range Q A K X /\ c ec. yg_range O A K Y)) /\ (((pNat A /\ (yg_share Q /\ yg_share O)) /\ (bytes_seq X K /\ bytes_seq Y K)) /\ (yg_mem M /\ yg_in M h)) -> ((pNat A /\ (bytes_seq X K /\ bytes_seq Y K)) /\ yg_mem M) /\ (yg_says M A K X /\ yg_says M A K Y)"
			'(iand
				(iand (iand (Lsyl anl (Lsyl anll anr)) (Lsyl anlr anr)) (Lsyl anrl anr))
				(iand
					(Lsyl yg_rangeSays (iand (iand (Lsyl anrl (Lsyl anll anr)) (Lsyl anrr anr)) (iand (Lsyl yg_subA (Lsyl anll anl)) (Lsyl anrl anl))))
					(Lsyl yg_rangeSays (iand (iand (Lsyl anrr (Lsyl anll anr)) (Lsyl anrr anr)) (iand (sylc yg_subTrans (Lsyl anlr anl) (Lsyl yg_subB (Lsyl anll anl))) (Lsyl anrr anl)))))))
		(theorem F yg_allAt ((bound u set) (v set)) #"v ec. yg_all <-> finiteNat v" '(!! mBeta u bFin))
		(theorem F yg_allSome ((bound u set)) #"E. u u ec. yg_all" '(!! eximi u (Lsyl (bi2i (!! yg_allAt w)) finiteZero) emptySet))
		(theorem F yg_natAll ((A class)) #"pNat A -> A e. yg_all"
			'(!! opsUseNat n Lid (Lsyl (bi2i (!! df_clel n)) (Lsyl (!! iex n) (iand anrr (Lsyl (bi2i (!! yg_allAt w)) anrl))))))
		(theorem F yg_allShare () #"yg_share yg_all"
			(let ((zero (λ (p) `(Lsyl indNatCv (Lsyl finiteZero ,p)))))
				(named `(iani (!! ax_gen u Lid) (ax_mp emptySet (!! eximi r (Lmpd (La1i emptySet) (!! eximd m (exp (iand (iand ,(zero 'anl) ,(zero 'anr))
					(!! iald t (exp (Lsyl yg_natAll (sylc pAddNat ,(zero 'anll) (sylc pMulNat (Lsyl pSuccNat ,(zero 'anlr)) (Lsyl indNatCv anr))))))))))))))))
		(theorem F yg_below1 ((z set)) #"zEmpty z -> word_below u1 z"
			'(lit_belowRep (La1i pZeroNat) (La1i (ax_mp (ordLtSuccSelf pZeroNat) (bi1i (ax_mp (Teqcom Tb10) ordLtCongR)))) mZeroBridge))
		# An octet that is all mine beside a share of it would be shared
		(theorem F yg_apartAt ((Q A K X Y class) (h a c e set) (bound u j i b set) (q wff))
			#"((sp_part yg_shared h a e /\ yg_sub c e) /\ (a ec. yg_range yg_all A K X /\ c ec. yg_range Q A K Y)) /\ ((u ec. yg_all /\ u ec. Q) /\ ((word_below K j /\ pAdd A j = i) /\ (bytes_at X j b /\ bytes_at Y j b))) -> q"
			(uses '(x) '(La1i (!! yg_mineSet x))
				'(Lsyl (!! yg_mineOnly x) (iand anr (sylc (!! sp_partS x) (Lsyl anll anll) (iand
					(sylc (!! yg_rangeI x u j i b) (Lsyl anrl anll) (iand (iand (Lsyl anll anlr) (Lsyl anrl anlr)) (iand (Lsyl anrl (Lsyl anr anlr)) anr)))
					(sylc (!! yg_subAt x) (Lsyl anlr anll)
						(sylc (!! yg_rangeI x u j i b) (Lsyl anrr anll) (iand (iand (Lsyl anlr anlr) (Lsyl anrl anlr)) (iand (Lsyl anrr (Lsyl anr anlr)) anr))))))))))
		(theorem F yg_apartSays ((M Q A K X Y class) (h a c e set))
			#"((sp_part yg_shared h a e /\ yg_sub c e) /\ (a ec. yg_range yg_all A K X /\ c ec. yg_range Q A K Y)) /\ (((pNat A /\ yg_share Q) /\ (bytes_seq X K /\ bytes_seq Y K)) /\ (yg_mem M /\ yg_in M h)) -> ((pNat A /\ (bytes_seq X K /\ bytes_seq Y K)) /\ yg_mem M) /\ (yg_says M A K X /\ yg_says M A K Y)"
			'(Lsyl yg_twoSays (iand anl (iand (iand (iand (Lsyl anl (Lsyl anll anr)) (iand (La1i yg_allShare) (Lsyl anr (Lsyl anll anr)))) (Lsyl anlr anr)) (Lsyl anr anr)))))
		(theorem F yg_apartIn ((M Q A K X Y class) (h a c e set) (bound j set) (q wff))
			#"(((sp_part yg_shared h a e /\ yg_sub c e) /\ (a ec. yg_range yg_all A K X /\ c ec. yg_range Q A K Y)) /\ (((pNat A /\ yg_share Q) /\ (bytes_seq X K /\ bytes_seq Y K)) /\ (yg_mem M /\ yg_in M h))) /\ word_below K j -> q"
			(uses '(u) '(Lsyl (!! yg_shareSome u) (Lsyl anr (Lsyl anll (Lsyl anr anl))))
				(uses '(b) '(sylc (!! bytes_total j b) (Lsyl anl (Lsyl anlr (Lsyl anr anll))) anlr)
					(uses '(i) '(Lsyl (!! yg_addr j i) (iand (Lsyl anl (Lsyl anll (Lsyl anr (Lsyl anll anl)))) (Lsyl anlr anl)))
						'(Lsyl (!! yg_apartAt u j i b) (iand (Lsyl anl an4l) (iand
							(iand (sylc (!! yg_shareAll u) (Lsyl anr (Lsyl anll (Lsyl anr an4l))) anllr) anllr)
							(iand (iand an3lr anr) (iand anlr (Lsyl (!! yg_agreeAt j b) (iand (Lsyl yg_apartSays an4l) anlr)))))))))))
		(theorem F pub yg_apart ((M Q A X Y R class) (h set))
			#"((pNat A /\ yg_share Q) /\ (bytes_seq X u1 /\ bytes_seq Y u1)) /\ (yg_mem M /\ yg_in M h) -> ~ h ec. yg_and (yg_range yg_all A u1 X) (yg_and (yg_range Q A u1 Y) R)"
			`(Lsyl inot (!! yg_and3E a e c d ,(uses '(z) '(La1i emptySet) '(Lsyl (!! yg_apartIn z) (iand anl (Lsyl yg_below1 anr)))))))
		(theorem F pub yg_agree ((M Q O A K X Y R class) (h set))
			#"((pNat A /\ (yg_share Q /\ yg_share O)) /\ (bytes_seq X K /\ bytes_seq Y K)) /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_range Q A K X) (yg_and (yg_range O A K Y) R) -> X = Y"
			'(!! yg_and3E a e c d (Lsyl yg_saysEq yg_twoSays)))
		(theorem F pub yg_loadRange ((M Q A K W R class) (h set))
			#"((pNat A /\ yg_share Q) /\ bytes_seq W K) /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_range Q A K W) R -> bytes_slice M A K = W"
			'(!! yg_andE a e (Lsyl yg_saysSlice (iand (iand (iand (Lsyl anl (Lsyl anll anr)) (Lsyl anlr anr)) (Lsyl anrl anr))
				(Lsyl yg_rangeSays (iand (iand (Lsyl anr (Lsyl anll anr)) (Lsyl anrr anr)) (iand (Lsyl yg_subA (Lsyl anl anl)) (Lsyl anrl anl))))))))
		(theorem F pub yg_loadRo ((M A K W R class) (h set))
			#"(pNat A /\ bytes_seq W K) /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_roRange A K W) R -> bytes_slice M A K = W"
			'(!! yg_andE a e (Lsyl yg_saysSlice (iand (iand (Lsyl anl anr) (Lsyl anrl anr))
				(Lsyl yg_roSays (iand (Lsyl anrr anr) (iand (Lsyl yg_subA (Lsyl anl anl)) (Lsyl anrl anl))))))))
		# The memory after a store
		(theorem F yg_writeB ((M A W K class) (bound i b set)) #"((pNat A /\ bytes_seq W K) /\ yg_mem M) /\ bytes_at (seq_write M A W K) i b -> word_below word_mod8 b"
			'(imp (syl5 (bi1i (!! seq_writeAt j)) (eord
				(Lcom12 (!! eex j (Lcom12 (exp (anrd (sylc (!! bytes_bound j b) (Lsyl anlr anl) (Lsyl anr anr)))))))
				(exp (sylc (!! yg_memB i b) (Lsyl anr anl) (Lsyl anr anr)))))))
		(theorem F yg_writeU ((M A W K class) (bound i b c set))
			#"(((pNat A /\ bytes_seq W K) /\ yg_mem M) /\ bytes_at (seq_write M A W K) i c) /\ bytes_at (seq_write M A W K) i b -> b =s c"
			'(imp (syl5 (bi1i (!! seq_writeAt j)) (eord
				(Lcom12 (!! eex j (Lcom12 (exp (Lmpd
					(mpbid (Lmpd (Lsyl anlr anr) (sylc seq_writeIn (Lsyl anl (Lsyl anll anl)) (Lsyl anll anr))) (Lsyl anr anl))
					(sylc (!! bytes_unique j b c) (Lsyl anlr (Lsyl anl anl)) (Lsyl anr anr)))))))
				(exp (Lmpd (mpbid (Lsyl seq_writeOut (Lsyl anl anr)) (Lsyl anr anl)) (sylc (!! yg_memU i b c) (Lsyl anlr anl) (Lsyl anr anr))))))))
		(theorem F yg_writeMem ((M A W K class)) #"(pNat A /\ bytes_seq W K) /\ yg_mem M -> yg_mem (seq_write M A W K)"
			(named '(iand (!! iald i (!! iald b (exp (!! yg_writeB i b))))
				(!! iald i (!! iald b (!! iald c (com23 (exp (exp (!! yg_writeU i b c))))))))))
		# The piece `h` of a store: `a` is the range, `r` the rest
		(def F local yg_st ((M A K V W class) (h a r set)) wff
			#"((pNat A /\ (bytes_seq V K /\ bytes_seq W K)) /\ (yg_mem M /\ yg_in M h)) /\ (sp_part yg_shared h a r /\ a ec. yg_range yg_all A K V)")
		(theorem F yg_stNat ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> pNat A" '(Lsyl anl anll))
		(theorem F yg_stV ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> bytes_seq V K" '(Lsyl anrl anll))
		(theorem F yg_stW ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> bytes_seq W K" '(Lsyl anrr anll))
		(theorem F yg_stMem ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> yg_mem M" '(Lsyl anl anlr))
		(theorem F yg_stIn ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> yg_in M h" '(Lsyl anr anlr))
		(theorem F yg_stPart ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> sp_part yg_shared h a r" 'anrl)
		(theorem F yg_stA ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> a ec. yg_range yg_all A K V" 'anrr)
		(theorem F yg_ownAt ((M A K V W class) (h a r set) (bound u j i b x set))
			#"yg_st M A K V W h a r /\ (u ec. yg_all /\ (word_below K j /\ pAdd A j = i)) -> E. b E. x ((x = yg_mine u i b /\ x es. a) /\ bytes_at V j b)"
			'(Lmpd (sylc (!! bytes_total j b) (Lsyl yg_stV anl) (Lsyl anrl anr)) (!! eximd b (exp (Lmpd (La1i (!! yg_mineSet x)) (!! eximd x (exp
				(iand (iand anr (sylc (!! yg_rangeI x u j i b) (Lsyl yg_stA (Lsyl anl anll)) (iand (Lsyl anr anll) (iand anlr anr)))) anlr))))))))
		(theorem F yg_mineC ((u i b v j c set)) #"u =s v /\ (i =s j /\ b =s c) -> yg_mine u i b = yg_mine v j c"
			'(Lsyl (ax_mp mEqId yg_prEq) (sylc yg_prEq (Lsyl (bi2i mSetEq) anl) (sylc yg_prEq (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anrr)))))
		(theorem F yg_mineEq ((x y u i b c set)) #"(x = yg_mine u i b /\ y = yg_mine u i c) /\ b =s c -> x =s y"
			'(Lsyl (bi1i mSetEq) (mEqTrd anll (mEqTrd (Lsyl yg_mineC (iand (La1i eqid) (iand (La1i eqid) anr))) (opsSym anlr)))))
		# The rest says nothing of the range
		(theorem F yg_clashM ((M A K V W class) (h a r set) (bound x u j i b set) (q (wff x u j i b)))
			#"yg_st M A K V W h a r /\ ((u ec. yg_all /\ (word_below K j /\ pAdd A j = i)) /\ (x = yg_mine u i b /\ x es. r)) -> q"
			(uses '(c y) '(Lsyl (!! yg_ownAt u j i c y) (iand anl (Lsyl anl anr)))
				'(Lsyl (!! yg_mineOnly x) (iand (Lsyl anrl (Lsyl anr anl)) (sylc (!! sp_partS x) (Lsyl yg_stPart anll) (iand
					(mpbird (Lsyl elemEq (Lsyl yg_mineEq (iand (iand (Lsyl anrl (Lsyl anr anl)) (Lsyl anll anr))
							(Lmpd (anld (sylc (!! yg_inM y u i c) (Lsyl yg_stIn anll) (iand (Lsyl anll anr) (sylc (!! yg_subAt y) (Lsyl yg_subA (Lsyl yg_stPart anll)) (Lsyl anlr anr)))))
								(sylc (!! yg_memU i b c) (Lsyl yg_stMem anll)
									(anld (sylc (!! yg_inM x u i b) (Lsyl yg_stIn anll) (iand (Lsyl anrl (Lsyl anr anl)) (sylc (!! yg_subAt x) (Lsyl yg_subB (Lsyl yg_stPart anll)) (Lsyl anrr (Lsyl anr anl)))))))))))
						(Lsyl anlr anr))
					(Lsyl anrr (Lsyl anr anl))))))))
		(theorem F yg_clashF ((M A K V W class) (h a r set) (bound x j i b set) (q (wff x j i b)))
			#"yg_st M A K V W h a r /\ ((word_below K j /\ pAdd A j = i) /\ (x = yg_frozen i b /\ x es. r)) -> q"
			(uses '(u) '(La1i (!! yg_allSome u)) (uses '(c y) '(Lsyl (!! yg_ownAt u j i c y) (iand anll (iand anr (Lsyl anrl anl))))
				'(sylc (!! yg_inN y x u i c b) (Lsyl yg_stIn (Lsyl anl anll)) (iand
					(iand (Lsyl anll anr) (sylc (!! yg_subAt y) (Lsyl yg_subA (Lsyl yg_stPart (Lsyl anl anll))) (Lsyl anlr anr)))
					(iand (Lsyl anrl (Lsyl anr anll)) (sylc (!! yg_subAt x) (Lsyl yg_subB (Lsyl yg_stPart (Lsyl anl anll))) (Lsyl anrr (Lsyl anr anll)))))))))
		(theorem F yg_outM ((M A K V W class) (h a r set) (bound x u i b set))
			#"yg_st M A K V W h a r /\ (x = yg_mine u i b /\ x es. r) -> bytes_at (seq_write M A W K) i b /\ u ec. yg_all"
			(proof
				(m #"yg_st M A K V W h a r /\ (x = yg_mine u i b /\ x es. r) -> bytes_at M i b /\ u ec. yg_all"
					(sylc (!! yg_inM x u i b) (Lsyl yg_stIn anl) (iand (Lsyl anl anr) (sylc (!! yg_subAt x) (Lsyl yg_subB (Lsyl yg_stPart anl)) (Lsyl anr anr)))))
				(n #"yg_st M A K V W h a r /\ (x = yg_mine u i b /\ x es. r) -> ~ seq_win A K i"
					(Lsyl inot (Lcom12 (!! eex j (Lcom12 (exp (Lsyl (!! yg_clashM x u j i b) (iand anll (iand (iand (Lsyl (Lsyl anr m) anl) anr) (Lsyl anr anl))))))))))
				(iand (mpbird (Lsyl seq_writeOut n) (Lsyl anl m)) (Lsyl anr m))))
		(theorem F yg_outF ((M A K V W class) (h a r set) (bound x i b set))
			#"yg_st M A K V W h a r /\ (x = yg_frozen i b /\ x es. r) -> bytes_at (seq_write M A W K) i b"
			(proof
				(m #"yg_st M A K V W h a r /\ (x = yg_frozen i b /\ x es. r) -> bytes_at M i b"
					(sylc (!! yg_inF x i b) (Lsyl yg_stIn anl) (iand (Lsyl anl anr) (sylc (!! yg_subAt x) (Lsyl yg_subB (Lsyl yg_stPart anl)) (Lsyl anr anr)))))
				(n #"yg_st M A K V W h a r /\ (x = yg_frozen i b /\ x es. r) -> ~ seq_win A K i"
					(Lsyl inot (Lcom12 (!! eex j (Lcom12 (exp (Lsyl (!! yg_clashF x j i b) (iand anll (iand anr (Lsyl anr anl))))))))))
				(mpbird (Lsyl seq_writeOut n) m)))
		# At most 1 image is what replacement asks for
		(theorem F yg_one ((bound y x z w set) (G (wff y)) (p (wff y z)) (q (wff y w)) (hc #"w =s z -> (q <-> p)") (hu #"(G /\ q) /\ p -> z =s w"))
			#"G -> E. x A. z (p -> z =s x)"
			'(Lmpd (La1i em) (eord
				(Lcom12 (!! eex w (Lcom12 (exp (!! put x (exp (!! iald z (exp (mpbird (Lsyl eqeq2 anll) (Lsyl hu (iand anlr anr)))))))))))
				(La1i (! put x y _ _ (La1i (!! iald z (Lsyl absurd (Lsyl (!! get w (bi1d (noteqd hc))) (bi2i alnex))))))))))
		# The new range: the atoms of the old one with the octets that are now in the memory `N`
		(def F local yg_move ((N class) (y z set) (dummy u i b c set)) wff
			#"E. u E. i E. b E. c ((y = yg_mine u i b /\ z = yg_mine u i c) /\ bytes_at N i c)")
		(theorem F yg_moveI ((N class) (bound y z u i b c set)) #"(y = yg_mine u i b /\ z = yg_mine u i c) /\ bytes_at N i c -> yg_move N y z"
			'(Lsyl (!! iex u) (Lsyl (!! iex i) (Lsyl (!! iex b) (!! iex c)))))
		(theorem F yg_moveE ((N class) (y z set) (bound u i b c set)) #"yg_move N y z -> E. u E. i E. b E. c ((y = yg_mine u i b /\ z = yg_mine u i c) /\ bytes_at N i c)" 'Lid)
		(theorem F yg_moveAt ((N class) (y x set) (bound u i b v t d c set))
			#"y = yg_mine u i b /\ ((y = yg_mine v t d /\ x = yg_mine v t c) /\ bytes_at N t c) -> x = yg_mine u i c /\ bytes_at N i c"
			(proof
				(e #"y = yg_mine u i b /\ ((y = yg_mine v t d /\ x = yg_mine v t c) /\ bytes_at N t c) -> v =s u /\ (t =s i /\ d =s b)"
					(Lsyl yg_mineInj (iand (Lsyl anll anr) anl)))
				(iand (mEqTrd (Lsyl anlr anr) (Lsyl yg_mineC (iand (Lsyl anl e) (iand (Lsyl anrl e) (La1i eqid)))))
					(mpbid (Lsyl edgeL (Lsyl anrl e)) (Lsyl anr anr)))))
		(theorem F yg_moveU ((N class) (bound y z w set)) #"(yg_mem N /\ yg_move N y w) /\ yg_move N y z -> z =s w"
			(uses '(u i b c) '(Lsyl (!! yg_moveE u i b c) (Lsyl anr anl)) (uses '(v t d e) '(Lsyl (!! yg_moveE v t d e) anlr)
				'(Lmpd (Lsyl (!! yg_moveAt u i b v t d e) (iand (Lsyl anll anlr) anr)) (exp
					(Lsyl yg_mineEq (iand (iand (Lsyl anl anr) (Lsyl anlr anllr))
						(Lmpd (Lsyl anr anllr) (sylc (!! yg_memU i e c) (Lsyl anll an3l) (Lsyl anr anr))))))))))
		(theorem F yg_moveC ((N class) (y z w set)) #"w =s z -> (yg_move N y w <-> yg_move N y z)"
			(named '(!! exeqd u (!! exeqd i (!! exeqd b (!! exeqd c (aneq1d (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))))))))
		(def F local yg_new ((N class) (a k set) (dummy z y set)) wff #"A. z (z es. k <-> E. y (y es. a /\ yg_move N y z))")
		(theorem F yg_newSet ((N class) (a set) (bound k set)) #"yg_mem N -> E. k yg_new N a k"
			'(Lsyl (! ax_rep k y z a (yg_move N y z)) (!! iald y (!! yg_one y k z w yg_moveC (!! yg_moveU y z w)))))
		(theorem F yg_newAt ((N class) (a k set) (bound x y set)) #"yg_new N a k -> (x es. k <-> E. y (y es. a /\ yg_move N y x))" '(!! eal x))
		(def F local yg_atom ((A K W class) (x set) (dummy u j i b set)) wff
			#"E. u E. j E. i E. b ((u ec. yg_all /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b))")
		(theorem F yg_atomI ((A K W class) (bound x u j i b set))
			#"(u ec. yg_all /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b) -> yg_atom A K W x"
			'(Lsyl (!! iex u) (Lsyl (!! iex j) (Lsyl (!! iex i) (!! iex b)))))
		(theorem F yg_atomE ((A K W class) (x set) (bound u j i b set))
			#"yg_atom A K W x -> E. u E. j E. i E. b ((u ec. yg_all /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b))" 'Lid)
		(theorem F yg_newE ((M A K V W class) (h a r k set) (bound x set))
			#"(yg_st M A K V W h a r /\ yg_new (seq_write M A W K) a k) /\ x es. k -> yg_atom A K W x"
			(uses '(y) '(mpbid (Lsyl (!! yg_newAt x y) anlr) anr)
				(uses '(u j i b) '(sylc (!! yg_rangeE y u j i b) (Lsyl yg_stA (Lsyl anl anll)) (Lsyl anl anr))
					(uses '(v t d c) '(Lsyl (!! yg_moveE v t d c) (Lsyl anr anlr))
						'(Lmpd (Lsyl (!! yg_moveAt u i b v t d c) (iand (Lsyl (Lsyl anr anr) anlr) anr)) (exp
							(Lsyl (!! yg_atomI x u j i c) (iand (Lsyl anl anllr) (iand
								(mpbid (Lmpd (Lsyl (Lsyl anrr anl) anllr) (sylc seq_writeIn (Lsyl yg_stNat (Lsyl anll an4l)) (Lsyl (Lsyl anrl anl) anllr))) (Lsyl anr anr))
								(Lsyl anl anr))))))))))
		(theorem F yg_newI ((M A K V W class) (h a r k set) (bound x set))
			#"(yg_st M A K V W h a r /\ yg_new (seq_write M A W K) a k) /\ yg_atom A K W x -> x es. k"
			(uses '(u j i b) '(Lsyl (!! yg_atomE u j i b) anr) (uses '(d y) '(Lsyl (!! yg_ownAt u j i d y) (iand (Lsyl anl anll) (Lsyl anl anr)))
				'(mpbird (Lsyl (!! yg_newAt x y) (Lsyl anlr anll)) (Lsyl (!! iex y) (iand (Lsyl anlr anr)
					(Lsyl (!! yg_moveI y x u i d b) (iand (iand (Lsyl anll anr) (Lsyl anrr anlr))
						(mpbird (Lmpd (Lsyl (Lsyl anrr anl) anlr) (sylc seq_writeIn (Lsyl yg_stNat (Lsyl anll anll)) (Lsyl (Lsyl anrl anl) anlr))) (Lsyl anrl anlr))))))))))
		(theorem F yg_newRange ((M A K V W class) (h a r k set))
			#"yg_st M A K V W h a r /\ yg_new (seq_write M A W K) a k -> k ec. yg_range yg_all A K W"
			'(Lsyl (bi2i (!! yg_rangeAt x u j i b)) (!! iald x (ibid (exp (!! yg_newE x)) (exp (!! yg_newI x))))))
		(theorem F yg_newM ((M A K V W class) (h a r k set) (bound x u i b set))
			#"(yg_st M A K V W h a r /\ yg_new (seq_write M A W K) a k) /\ (x = yg_mine u i b /\ x es. k) -> bytes_at (seq_write M A W K) i b /\ u ec. yg_all"
			(uses '(v j t c) '(Lsyl (!! yg_atomE v j t c) (Lsyl (!! yg_newE x) (iand anl (Lsyl anr anr))))
				'(Lmpd (Lsyl yg_mineInj (iand (Lsyl anrr anr) (Lsyl anl anlr))) (exp (iand
					(mpbid (Lsyl edgeR (Lsyl anrr anr)) (mpbid (Lsyl edgeL (Lsyl anrl anr))
						(mpbird (Lmpd (Lsyl (Lsyl anrr anl) anlr) (sylc seq_writeIn (Lsyl yg_stNat (Lsyl anll anll)) (Lsyl (Lsyl anrl anl) anlr))) (Lsyl anrl anlr))))
					(sylc ax_8b (Lsyl anl anr) (Lsyl anll anlr)))))))
		(theorem F yg_newN ((M A K V W class) (h a r k set) (bound x y u i b c set) (q (wff x y u i b c)))
			#"(yg_st M A K V W h a r /\ yg_new (seq_write M A W K) a k) /\ ((x = yg_mine u i b /\ x es. k) /\ (y = yg_frozen i c /\ y es. r)) -> q"
			(uses '(v j t d) '(Lsyl (!! yg_atomE v j t d) (Lsyl (!! yg_newE x) (iand anl (Lsyl anlr anr))))
				'(Lmpd (Lsyl yg_mineInj (iand (Lsyl anrr anr) (Lsyl anll anlr)))
					(exp (Lsyl (!! yg_clashF y j i c) (iand (Lsyl anll anll) (iand
						(iand (Lsyl (Lsyl anrl anl) anlr) (mEqTrd (Lsyl (Lsyl anrr anl) anlr) (Lsyl (bi2i mSetEq) (Lsyl anrl anr))))
						(Lsyl anr anllr))))))))
		(theorem F yg_newShared ((M A K V W class) (h a r k set) (bound x set))
			#"(yg_st M A K V W h a r /\ yg_new (seq_write M A W K) a k) /\ (x es. k /\ x es. r) -> x ec. yg_shared"
			(uses '(u j i b) '(Lsyl (!! yg_atomE u j i b) (Lsyl (!! yg_newE x) (iand anl (Lsyl anl anr))))
				'(Lsyl (!! yg_clashM x u j i b) (iand (Lsyl anll anl) (iand (Lsyl anl anr) (iand (Lsyl anrr anr) (Lsyl anr anlr)))))))
		(def F local yg_join ((k a r set) (dummy x set)) wff #"A. x (x es. k <-> x es. a \/ x es. r)")
		(theorem F yg_joinAt ((k a r set) (bound x set)) #"yg_join k a r -> (x es. k <-> x es. a \/ x es. r)" '(!! eal x))
		(theorem F yg_joinSet ((a r set) (bound k set)) #"E. k yg_join k a r"
			`(ax_mp tru ,(uses '(t) '(La1i (!! pairExists t)) (uses '(d) '(La1i (!! yg_unSet d))
				`(Lmpd (La1i (! separate d k x (or (wel x a) (wel x r)))) (!! eximd k (!! alimd x (exp (bitrd anr (Lsyl bian1a (eord
					(Lsyl (!! yg_inUn x z) (iand anlr (Lsyl upLeft anllr)))
					(Lsyl (!! yg_inUn x z) (iand anlr (Lsyl upRight anllr))))))))))))))
		# The piece after the store
		(def F local yg_put ((M A K V W class) (h a r c k set)) wff
			#"(yg_st M A K V W h a r /\ yg_new (seq_write M A W K) a c) /\ yg_join k c r")
		(theorem F yg_putOr ((M A K V W class) (h a r c k set) (bound x set)) #"yg_put M A K V W h a r c k -> x es. k -> x es. c \/ x es. r"
			'(bi1d (Lsyl (!! yg_joinAt x) anr)))
		(theorem F yg_putM ((M A K V W class) (h a r c k set) (bound x u i b set))
			#"yg_put M A K V W h a r c k /\ (x = yg_mine u i b /\ x es. k) -> bytes_at (seq_write M A W K) i b /\ u ec. yg_all"
			'(Lmpd (sylc (!! yg_putOr x) anl (Lsyl anr anr)) (eord
				(exp (Lsyl (!! yg_newM x u i b) (iand (Lsyl anl anll) (iand (Lsyl anl anlr) anr))))
				(exp (Lsyl (!! yg_outM x u i b) (iand (Lsyl anll anll) (iand (Lsyl anl anlr) anr)))))))
		(theorem F yg_putF ((M A K V W class) (h a r c k set) (bound x i b set))
			#"yg_put M A K V W h a r c k /\ (x = yg_frozen i b /\ x es. k) -> bytes_at (seq_write M A W K) i b"
			`(Lmpd (sylc (!! yg_putOr x) anl (Lsyl anr anr)) (eord
				(exp ,(uses '(v j t d) '(Lsyl (!! yg_atomE v j t d) (Lsyl (!! yg_newE x) (iand (Lsyl anl anll) anr)))
					'(Lsyl yg_mineFrozen (iand (Lsyl anrr anr) (Lsyl anl (Lsyl anlr anl))))))
				(exp (Lsyl (!! yg_outF x i b) (iand (Lsyl anll anll) (iand (Lsyl anl anlr) anr)))))))
		(theorem F yg_putN ((M A K V W class) (h a r c k set) (bound x y u i b d set) (q (wff x y u i b d)))
			#"yg_put M A K V W h a r c k /\ ((x = yg_mine u i b /\ x es. k) /\ (y = yg_frozen i d /\ y es. k)) -> q"
			`(Lmpd (sylc (!! yg_putOr y) anl (Lsyl anrr anr)) (eord
				(exp ,(uses '(v j t e) '(Lsyl (!! yg_atomE v j t e) (Lsyl (!! yg_newE y) (iand (Lsyl anl anll) anr)))
					'(Lsyl yg_mineFrozen (iand (Lsyl anrr anr) (Lsyl anrl (Lsyl anlr anl))))))
				(exp (Lmpd (sylc (!! yg_putOr x) anll (Lsyl anlr anlr)) (eord
					(exp (Lsyl (!! yg_newN x y u i b d) (iand (Lsyl anl (Lsyl anll anl)) (iand (iand (Lsyl anll (Lsyl anlr anl)) anr) (iand (Lsyl anrl (Lsyl anlr anl)) anlr)))))
					(exp (sylc (!! yg_inN x y u i b d) (Lsyl yg_stIn (Lsyl anll (Lsyl anll anl))) (iand
						(iand (Lsyl anll (Lsyl anlr anl)) (sylc (!! yg_subAt x) (Lsyl yg_subB (Lsyl yg_stPart (Lsyl anll (Lsyl anll anl)))) anr))
						(iand (Lsyl anrl (Lsyl anlr anl)) (sylc (!! yg_subAt y) (Lsyl yg_subB (Lsyl yg_stPart (Lsyl anll (Lsyl anll anl)))) anlr)))))))))))
		(theorem F yg_putEl ((G r wff) (k set) (C class) (bound x set) (h #"G /\ (x = C /\ x es. k) -> r")) #"G -> C e. k -> r"
			'(syl5 (!! yg_elE x) (Lcom12 (!! eex x (Lcom12 (exp h))))))
		(theorem F yg_putIn ((M A K V W class) (h a r c k set)) #"yg_put M A K V W h a r c k -> yg_in (seq_write M A W K) k"
			(named '(iand
				(!! iald u (!! iald i (!! iald b (iand
					(eord (!! yg_putEl x (Lsyl anl (!! yg_putM x u i b))) (!! yg_putEl x (!! yg_putF x i b)))
					(!! yg_putEl x (Lsyl anr (!! yg_putM x u i b)))))))
				(!! iald u (!! iald i (!! iald b (!! iald d (Lsyl inot (impd
					(!! yg_putEl x (!! yg_putEl y (Lsyl (!! yg_putN x y u i b d) (iand anll (iand anlr anr))))))))))))))
		(theorem F yg_putPart ((M A K V W class) (h a r c k set)) #"yg_put M A K V W h a r c k -> sp_part yg_shared k c r"
			'(!! sp_partI x (!! yg_putOr x) (syl5 orl (bi2d (Lsyl (!! yg_joinAt x) anr))) (syl5 orr (bi2d (Lsyl (!! yg_joinAt x) anr)))
				(exp (Lsyl (!! yg_newShared x) (iand (Lsyl anl anl) anr)))))
		(theorem F yg_putAll ((M A K V W R class) (h a r c k set)) #"yg_put M A K V W h a r c k /\ r ec. R -> yg_in (seq_write M A W K) k /\ k ec. yg_and (yg_range yg_all A K W) R"
			'(iand (Lsyl yg_putIn anl) (Lsyl sp_sepI2 (iand (Lsyl yg_putPart anl) (iand (Lsyl yg_newRange (Lsyl anl anl)) anr)))))
		(theorem F yg_stMem2 ((M A K V W class) (h a r set)) #"yg_st M A K V W h a r -> yg_mem (seq_write M A W K)"
			'(Lsyl yg_writeMem (iand (iand yg_stNat yg_stW) yg_stMem)))
		(theorem F yg_stEnd ((M A K V W R class) (h a r set) (bound k set))
			#"yg_st M A K V W h a r /\ r ec. R -> E. k (yg_in (seq_write M A W K) k /\ k ec. yg_and (yg_range yg_all A K W) R)"
			(uses '(c) '(Lsyl (!! yg_newSet c) (Lsyl yg_stMem2 anl))
				'(Lmpd (La1i (!! yg_joinSet k)) (!! eximd k (exp (Lsyl yg_putAll (iand (iand (iand (Lsyl anl anll) anlr) anr) (Lsyl anr anll))))))))
		(theorem F pub yg_storeRange ((M A K V W R class) (h set) (bound k set))
			#"(pNat A /\ (bytes_seq V K /\ bytes_seq W K)) /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_range yg_all A K V) R -> yg_mem (seq_write M A W K) /\ E. k (yg_in (seq_write M A W K) k /\ k ec. yg_and (yg_range yg_all A K W) R)"
			(proof
				(s #"(sp_part yg_shared h a r /\ (a ec. yg_range yg_all A K V /\ r ec. R)) /\ ((pNat A /\ (bytes_seq V K /\ bytes_seq W K)) /\ (yg_mem M /\ yg_in M h)) -> yg_st M A K V W h a r"
					(iand anr (iand (Lsyl anl anl) (Lsyl anrl anl))))
				(!! yg_andE a r (iand (Lsyl yg_stMem2 s) (Lsyl (!! yg_stEnd k) (iand s (Lsyl anrr anl)))))))

		# To freeze a range takes the parts of the right out of its atoms. The memory stays, so both V and W are what it has there
		(theorem F yg_frozenInj ((x i b j c set)) #"x = yg_frozen i b /\ x = yg_frozen j c -> i =s j /\ b =s c"
			`(Lsyl (anim (bi1i mSetEq) (bi1i mSetEq)) (yg_prInjD yg_setS yg_setS yg_setS yg_setS
				(Lsyl anr (yg_prInjD ,tag1 ,two ,tag1 ,two (mEqTrd (opsSym anl) anr))))))
		(theorem F yg_frozenC ((i b j c set)) #"i =s j /\ b =s c -> yg_frozen i b = yg_frozen j c"
			'(Lsyl (ax_mp mEqId yg_prEq) (sylc yg_prEq (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))
		(def F local yg_cool ((y z set) (dummy u i b set)) wff #"E. u E. i E. b (y = yg_mine u i b /\ z = yg_frozen i b)")
		(theorem F yg_coolI ((bound y z u i b set)) #"y = yg_mine u i b /\ z = yg_frozen i b -> yg_cool y z" '(Lsyl (!! iex u) (Lsyl (!! iex i) (!! iex b))))
		(theorem F yg_coolE ((y z set) (bound u i b set)) #"yg_cool y z -> E. u E. i E. b (y = yg_mine u i b /\ z = yg_frozen i b)" 'Lid)
		(theorem F yg_coolC ((y z w set)) #"w =s z -> (yg_cool y w <-> yg_cool y z)"
			(named '(!! exeqd u (!! exeqd i (!! exeqd b (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))))))
		(theorem F yg_coolU ((bound y z w set)) #"(y =s y /\ yg_cool y w) /\ yg_cool y z -> z =s w"
			(uses '(u i b) '(Lsyl (!! yg_coolE u i b) anr) (uses '(v j c) '(Lsyl (!! yg_coolE v j c) (Lsyl anlr anl))
				'(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr anlr) (mEqTrd (Lsyl yg_frozenC (Lsyl anr (Lsyl yg_mineInj (iand (Lsyl anl anlr) (Lsyl anl anr))))) (opsSym (Lsyl anr anr))))))))
		(def F local yg_ice ((a c set) (dummy z y set)) wff #"A. z (z es. c <-> E. y (y es. a /\ yg_cool y z))")
		(theorem F yg_iceSet ((a set) (bound c set)) #"E. c yg_ice a c"
			'(ax_mp (!! ax_gen y (ax_mp eqid (!! yg_one y c z w yg_coolC (!! yg_coolU y z w)))) (! ax_rep c y z a (yg_cool y z))))
		(theorem F yg_iceAt ((a c set) (bound x y set)) #"yg_ice a c -> (x es. c <-> E. y (y es. a /\ yg_cool y x))" '(!! eal x))
		(def F local yg_cold ((A K W class) (x set) (dummy j i b set)) wff
			#"E. j E. i E. b ((word_below K j /\ pAdd A j = i) /\ (bytes_at W j b /\ x = yg_frozen i b))")
		(theorem F yg_coldI ((A K W class) (bound x j i b set))
			#"(word_below K j /\ pAdd A j = i) /\ (bytes_at W j b /\ x = yg_frozen i b) -> yg_cold A K W x" '(Lsyl (!! iex j) (Lsyl (!! iex i) (!! iex b))))
		(theorem F yg_coldE ((A K W class) (x set) (bound j i b set))
			#"yg_cold A K W x -> E. j E. i E. b ((word_below K j /\ pAdd A j = i) /\ (bytes_at W j b /\ x = yg_frozen i b))" 'Lid)
		(theorem F yg_iceE ((M A K W class) (h a r c set) (bound x set)) #"(yg_st M A K W W h a r /\ yg_ice a c) /\ x es. c -> yg_cold A K W x"
			(uses '(y) '(mpbid (Lsyl (!! yg_iceAt x y) anlr) anr)
				(uses '(u j i b) '(sylc (!! yg_rangeE y u j i b) (Lsyl yg_stA (Lsyl anl anll)) (Lsyl anl anr))
					(uses '(v t d) '(Lsyl (!! yg_coolE v t d) (Lsyl anr anlr))
						'(Lsyl (!! yg_coldI x j i b) (iand (Lsyl (Lsyl anr anl) anlr) (iand (Lsyl (Lsyl anl anr) anlr)
							(mEqTrd (Lsyl anr anr) (Lsyl yg_frozenC (Lsyl anr (Lsyl yg_mineInj (iand (Lsyl anl anr) (Lsyl (Lsyl anr anr) anlr)))))))))))))
		(theorem F yg_iceI ((M A K W class) (h a r c set) (bound x set)) #"(yg_st M A K W W h a r /\ yg_ice a c) /\ yg_cold A K W x -> x es. c"
			(uses '(j i b) '(Lsyl (!! yg_coldE j i b) anr) (uses '(u) '(La1i (!! yg_allSome u)) (uses '(y) '(La1i (!! yg_mineSet y))
				'(mpbird (Lsyl (!! yg_iceAt x y) (Lsyl anlr (Lsyl anl anll))) (Lsyl (!! iex y) (iand
					(sylc (!! yg_rangeI y u j i b) (Lsyl yg_stA (Lsyl anll (Lsyl anl anll)))
						(iand (iand anlr (Lsyl anl anllr)) (iand (Lsyl (Lsyl anl anr) anllr) anr)))
					(Lsyl (!! yg_coolI y x u i b) (iand anr (Lsyl (Lsyl anr anr) anllr))))))))))
		(theorem F yg_iceRange ((M A K W class) (h a r c set)) #"yg_st M A K W W h a r /\ yg_ice a c -> c ec. yg_roRange A K W"
			'(Lsyl (bi2i (!! yg_roRangeAt x j i b)) (!! iald x (ibid (exp (!! yg_iceE x)) (exp (!! yg_iceI x))))))
		(theorem F yg_coldIn ((M A K W class) (h a r set) (bound x i b set)) #"yg_st M A K W W h a r /\ (yg_cold A K W x /\ x = yg_frozen i b) -> bytes_at M i b"
			(uses '(j t d) '(Lsyl (!! yg_coldE j t d) (Lsyl anl anr))
				'(Lmpd (Lsyl yg_frozenInj (iand (Lsyl (Lsyl anr anr) anr) (Lsyl (Lsyl anr anr) anl))) (exp
					(mpbid (Lsyl edgeR (Lsyl anr anr)) (mpbid (Lsyl edgeL (Lsyl anl anr))
						(sylc (!! yg_saysAt j t d) (Lsyl yg_rangeSays (iand (iand (La1i yg_allShare) (Lsyl yg_stIn an3l)) (iand (Lsyl yg_subA (Lsyl yg_stPart an3l)) (Lsyl yg_stA an3l))))
							(iand (Lsyl anl anlr) (Lsyl (Lsyl anl anr) anlr)))))))))
		(def F local yg_kept ((M A K W class) (h a r c k set)) wff #"(yg_st M A K W W h a r /\ yg_ice a c) /\ yg_join k c r")
		(theorem F yg_keptOr ((M A K W class) (h a r c k set) (bound x set)) #"yg_kept M A K W h a r c k /\ x es. k -> yg_cold A K W x \/ x es. r"
			'(Lmpd (mpbid (Lsyl (!! yg_joinAt x) (Lsyl anr anl)) anr) (eord (exp (orld (Lsyl (!! yg_iceE x) (iand (Lsyl anl anll) anr)))) (exp (orrd anr)))))
		(theorem F yg_keptSub ((M A K W class) (h a r c k set) (bound x set)) #"yg_kept M A K W h a r c k -> x es. r -> x es. h"
			'(Lsyl (!! yg_subAt x) (Lsyl yg_subB (Lsyl yg_stPart anll))))
		(theorem F yg_coldMine ((A K W class) (bound x u i b set) (q (wff x u i b))) #"yg_cold A K W x /\ x = yg_mine u i b -> q"
			(uses '(j t d) '(Lsyl (!! yg_coldE j t d) anl) '(Lsyl yg_mineFrozen (iand anlr (Lsyl anr anrr)))))
		(theorem F yg_keptM ((M A K W class) (h a r c k set) (bound x u i b set))
			#"yg_kept M A K W h a r c k /\ (x = yg_mine u i b /\ x es. k) -> bytes_at M i b /\ u ec. yg_all"
			'(Lmpd (Lsyl (!! yg_keptOr x) (iand anl (Lsyl anr anr))) (eord (exp (Lsyl (!! yg_coldMine x u i b) (iand anr (Lsyl anl anlr))))
				(exp (sylc (!! yg_inM x u i b) (Lsyl yg_stIn (Lsyl anll anll)) (iand (Lsyl anl anlr) (Lmpd anr (Lsyl (!! yg_keptSub x) anll))))))))
		(theorem F yg_keptF ((M A K W class) (h a r c k set) (bound x i b set)) #"yg_kept M A K W h a r c k /\ (x = yg_frozen i b /\ x es. k) -> bytes_at M i b"
			'(Lmpd (Lsyl (!! yg_keptOr x) (iand anl (Lsyl anr anr))) (eord (exp (Lsyl (!! yg_coldIn x i b) (iand (Lsyl anll anll) (iand anr (Lsyl anl anlr)))))
				(exp (sylc (!! yg_inF x i b) (Lsyl yg_stIn (Lsyl anll anll)) (iand (Lsyl anl anlr) (Lmpd anr (Lsyl (!! yg_keptSub x) anll))))))))
		(theorem F yg_coldClash ((M A K W class) (h a r set) (bound x y u i b d set) (q (wff x y u i b d)))
			#"yg_st M A K W W h a r /\ (((x = yg_mine u i b /\ x es. r) /\ u ec. yg_all) /\ (yg_cold A K W y /\ y = yg_frozen i d)) -> q"
			(uses '(j t e) '(Lsyl (!! yg_coldE j t e) (Lsyl anl (Lsyl anr anr)))
				'(Lmpd (Lsyl yg_frozenInj (iand (Lsyl (Lsyl anr anr) anr) (Lsyl (Lsyl anr (Lsyl anr anr)) anl))) (exp
					(Lsyl (!! yg_clashM x u j i b) (iand an3l (iand
						(iand (Lsyl (Lsyl anr anl) anllr) (iand (Lsyl anll anlr) (mEqTrd (Lsyl (Lsyl anr anl) anlr) (Lsyl (bi2i mSetEq) (Lsyl anl anr)))))
						(Lsyl (Lsyl anl anl) anllr))))))))
		(theorem F yg_keptN ((M A K W class) (h a r c k set) (bound x y u i b d set) (q (wff x y u i b d)))
			#"yg_kept M A K W h a r c k /\ ((x = yg_mine u i b /\ x es. k) /\ (y = yg_frozen i d /\ y es. k)) -> q"
			'(Lmpd (Lsyl (!! yg_keptOr x) (iand anl (Lsyl anr anrl))) (eord (exp (Lsyl (!! yg_coldMine x u i b) (iand anr (Lsyl anl (Lsyl anrl anl)))))
				(exp (Lmpd (Lsyl (!! yg_keptOr y) (iand anll (Lsyl anr (Lsyl anrr anl)))) (eord
					(exp (Lsyl (!! yg_coldClash x y u i b d) (iand (Lsyl anll an3l) (iand
						(iand (iand (Lsyl anl (Lsyl anrl anll)) anlr) (Lsyl anr (Lsyl (!! yg_keptM x u i b) (iand an3l (Lsyl anrl anll)))))
						(iand anr (Lsyl anl (Lsyl anrr anll)))))))
					(exp (sylc (!! yg_inN x y u i b d) (Lsyl yg_stIn (Lsyl anll an3l)) (iand
						(iand (Lsyl anl (Lsyl anrl anll)) (Lmpd anlr (Lsyl (!! yg_keptSub x) an3l)))
						(iand (Lsyl anl (Lsyl anrr anll)) (Lmpd anr (Lsyl (!! yg_keptSub y) an3l))))))))))))
		(theorem F yg_keptIn ((M A K W class) (h a r c k set)) #"yg_kept M A K W h a r c k -> yg_in M k"
			(named '(iand
				(!! iald u (!! iald i (!! iald b (iand
					(eord (!! yg_putEl x (Lsyl anl (!! yg_keptM x u i b))) (!! yg_putEl x (!! yg_keptF x i b)))
					(!! yg_putEl x (Lsyl anr (!! yg_keptM x u i b)))))))
				(!! iald u (!! iald i (!! iald b (!! iald d (Lsyl inot (impd
					(!! yg_putEl x (!! yg_putEl y (Lsyl (!! yg_keptN x y u i b d) (iand anll (iand anlr anr))))))))))))))
		(theorem F yg_coldShared ((A K W class) (bound x set)) #"yg_cold A K W x -> x ec. yg_shared"
			(uses '(j i b) '(!! yg_coldE j i b) '(Lsyl (!! yg_sharedI x i b) (Lsyl anrr anr))))
		(theorem F yg_keptPart ((M A K W class) (h a r c k set)) #"yg_kept M A K W h a r c k -> sp_part yg_shared k c r"
			'(!! sp_partI x (bi1d (Lsyl (!! yg_joinAt x) anr)) (syl5 orl (bi2d (Lsyl (!! yg_joinAt x) anr))) (syl5 orr (bi2d (Lsyl (!! yg_joinAt x) anr)))
				(exp (Lsyl (!! yg_coldShared x) (Lsyl (!! yg_iceE x) (iand (Lsyl anl anl) (Lsyl anl anr)))))))
		(theorem F yg_keptAll ((M A K W R class) (h a r c k set)) #"yg_kept M A K W h a r c k /\ r ec. R -> yg_in M k /\ k ec. yg_and (yg_roRange A K W) R"
			'(iand (Lsyl yg_keptIn anl) (Lsyl sp_sepI2 (iand (Lsyl yg_keptPart anl) (iand (Lsyl yg_iceRange anll) anr)))))
		(theorem F yg_freezeEnd ((M A K W R class) (h a r set) (bound k set))
			#"yg_st M A K W W h a r /\ r ec. R -> E. k (yg_in M k /\ k ec. yg_and (yg_roRange A K W) R)"
			(uses '(c) '(La1i (!! yg_iceSet c))
				'(Lmpd (La1i (!! yg_joinSet k)) (!! eximd k (exp (Lsyl yg_keptAll (iand (iand (iand (Lsyl anl anll) anlr) anr) (Lsyl anr anll))))))))
		(theorem F pub yg_freezeRange ((M A K W R class) (h set) (bound k set))
			#"(pNat A /\ bytes_seq W K) /\ (yg_mem M /\ yg_in M h) -> h ec. yg_and (yg_range yg_all A K W) R -> E. k (yg_in M k /\ k ec. yg_and (yg_roRange A K W) R)"
			'(!! yg_andE a r (Lsyl (!! yg_freezeEnd k) (iand
				(iand (iand (iand (Lsyl anll anr) (iand (Lsyl anlr anr) (Lsyl anlr anr))) (Lsyl anr anr)) (iand anll (Lsyl anl anlr))) (Lsyl anr anlr)))))
))
