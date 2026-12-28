(define-library (model yair ghosts share)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (logic bytes boundary) F) logic/bytes/boundary:)
		(prefix (only (model yair ghosts memory) F) model/yair/ghosts/memory:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/share"))
		(import-unit F model/yair/ghosts/memory:F)
		(import-unit F logic/bytes/boundary:F)
		(import-unit F logic/word/lia:F)
		(def F yg_halves ((Q S T class) (dummy u set)) wff #"A. u ((u ec. Q <-> u ec. S \/ u ec. T) /\ ~ (u ec. S /\ u ec. T))")
		(theorem F yg_halvesAt ((Q S T class) (bound u set)) #"yg_halves Q S T -> (u ec. Q <-> u ec. S \/ u ec. T) /\ ~ (u ec. S /\ u ec. T)" '(!! eal u))
		(theorem F yg_halvesL ((Q S T class)) #"yg_halves Q S T -> sp_le S Q" (named '(!! iald u (syl5 orl (bi2d (Lsyl anl (!! yg_halvesAt u)))))))
		(theorem F yg_halvesR ((Q S T class)) #"yg_halves Q S T -> sp_le T Q" (named '(!! iald u (syl5 orr (bi2d (Lsyl anl (!! yg_halvesAt u)))))))

		# The piece with the atoms of the class C, and its parts
		(def F local yg_has ((h set) (C class) (dummy x set)) wff #"A. x (x es. h <-> x ec. C)")
		(theorem F yg_hasAt ((h set) (C class) (bound x set)) #"yg_has h C -> (x es. h <-> x ec. C)" '(!! eal x))
		(theorem F yg_hasEq ((D class) (a set)) #"a = D -> yg_has a D" (named '(!! iald x (bitrd (La1i (bicom mMember)) (!! eal x)))))
		(theorem F yg_hasSome ((D class) (h set) (bound a set)) #"sp_le D (cv h) -> E. a yg_has a D"
			(named '(Lsyl (!! eximi a yg_hasEq) (Lsyl (!! bsSep a x) (!! iald x (syl6 (bi1i mMember) (!! sp_leAt x)))))))
		(theorem F yg_hasLe ((C D class) (h set)) #"yg_has h C /\ sp_le D C -> sp_le D (cv h)"
			(named '(!! iald x (syld (Lsyl (!! sp_leAt x) anr) (syl6 (bi2i mMember) (bi2d (Lsyl (!! yg_hasAt x) anl)))))))
		(theorem F yg_cutPart ((S C D E class) (h a b set))
			#"((yg_halves C D E /\ yg_has h C) /\ yg_has a D) /\ yg_has b E -> sp_part S h a b"
			(named (let ((iff `(bitrd (Lsyl (!! yg_hasAt x) (Lsyl anr anll)) (bitrd (Lsyl anl (Lsyl (!! yg_halvesAt x) (Lsyl anl anll)))
						(oreqd (bicomd (Lsyl (!! yg_hasAt x) anlr)) (bicomd (Lsyl (!! yg_hasAt x) anr)))))))
				`(!! sp_partI x (bi1d ,iff) (syl5 orl (bi2d ,iff)) (syl5 orr (bi2d ,iff))
					(exp (sylc absurd (Lsyl anr (Lsyl (!! yg_halvesAt x) (Lsyl anl (Lsyl anll anl))))
						(iand (mpbid (Lsyl (!! yg_hasAt x) (Lsyl anlr anl)) anrl) (mpbid (Lsyl (!! yg_hasAt x) (Lsyl anr anl)) anrr))))))))
		(theorem F yg_cutOut ((P Q C D E class) (h set) (bound a b set) (hp #"yg_has a D -> a ec. P") (hq #"yg_has b E -> b ec. Q"))
			#"yg_halves C D E /\ yg_has h C -> h ec. yg_and P Q"
			'(!! opsUse a (Lsyl (!! yg_hasSome a) (Lsyl yg_hasLe (iand anr (Lsyl yg_halvesL anl))))
				(!! opsUse b (Lsyl (!! yg_hasSome b) (Lsyl yg_hasLe (iand (Lsyl anr anl) (Lsyl yg_halvesR (Lsyl anl anl)))))
					(Lsyl sp_sepI2 (iand yg_cutPart (iand (Lsyl hp anlr) (Lsyl hq anr)))))))
		(theorem F yg_cutIn ((S C D E class) (h a b set)) #"yg_halves C D E /\ (sp_part S h a b /\ (yg_has a D /\ yg_has b E)) -> yg_has h C"
			(let ((part '(Lsyl anl anr)))
				(named `(!! iald x (bitrd (ibid (Lsyl (!! sp_partH x) ,part) (eord (Lsyl (!! sp_partA x) ,part) (Lsyl (!! sp_partB x) ,part)))
					(bitrd (oreqd (Lsyl (!! yg_hasAt x) (Lsyl anl anrr)) (Lsyl (!! yg_hasAt x) (Lsyl anr anrr))) (bicomd (Lsyl anl (Lsyl (!! yg_halvesAt x) anl)))))))))

		# The atoms of a range
		(def F local yg_atoms ((Q A K W class) (dummy x u j i b set)) class
			#"{x | E. u E. j E. i E. b ((u ec. Q /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b))}")
		(theorem F yg_atomsAt ((Q A K W class) (x set) (bound u j i b set))
			#"x ec. yg_atoms Q A K W <-> E. u E. j E. i E. b ((u ec. Q /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b))"
			'(!! mBeta y (!! exeqd u (!! exeqd j (!! exeqd i (!! exeqd b (aneq2d (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))))))))
		(theorem F yg_atomsI ((Q A K W class) (x set) (bound u j i b set))
			#"(u ec. Q /\ (word_below K j /\ pAdd A j = i)) /\ (bytes_at W j b /\ x = yg_mine u i b) -> x ec. yg_atoms Q A K W"
			'(Lsyl (bi2i (!! yg_atomsAt u j i b)) (Lsyl (!! iex u) (Lsyl (!! iex j) (Lsyl (!! iex i) (!! iex b))))))
		(theorem F yg_rangeHas ((Q A K W class) (h set)) #"h ec. yg_range Q A K W <-> yg_has h (yg_atoms Q A K W)"
			(named '(bitr (!! yg_rangeAt x u j i b) (!! aleqi x (bieq2 (bicom (!! yg_atomsAt u j i b)))))))
		(theorem F yg_cutLe ((Q A K W S B N V T C M U class))
			#"yg_halves (yg_atoms Q A K W) (yg_atoms S B N V) (yg_atoms T C M U) -> sp_le (yg_range Q A K W) (yg_and (yg_range S B N V) (yg_range T C M U))"
			(named '(!! iald h (exp (Lsyl (!! yg_cutOut a e (bi2i yg_rangeHas) (bi2i yg_rangeHas)) (iand anl (Lsyl (bi1i yg_rangeHas) anr)))))))
		(theorem F yg_cutGe ((Q A K W S B N V T C M U class))
			#"yg_halves (yg_atoms Q A K W) (yg_atoms S B N V) (yg_atoms T C M U) -> sp_le (yg_and (yg_range S B N V) (yg_range T C M U)) (yg_range Q A K W)"
			(named '(!! iald h (!! yg_andE a e (Lsyl (bi2i yg_rangeHas) (Lsyl yg_cutIn (iand anr (iand anll (iand
				(Lsyl (bi1i yg_rangeHas) (Lsyl anrl anl)) (Lsyl (bi1i yg_rangeHas) (Lsyl anrr anl)))))))))))

		# 2 parts of a share: the atoms of 1 part are none of the other
		(define (atom xs p) (λ (body) (uses xs (list 'Lsyl (list 'bi1i (cons '!! (cons 'yg_atomsAt xs))) p) body)))
		(theorem F yg_atomsLe ((Q S A K W class) (x set)) #"sp_le S Q -> x ec. yg_atoms S A K W -> x ec. yg_atoms Q A K W"
			(named `(exp ,((atom '(u j i b) 'anr) '(Lsyl (!! yg_atomsI u j i b) (iand (iand (sylc (!! sp_leAt u) anll (Lsyl anll anr)) (Lsyl anlr anr)) (Lsyl anr anr)))))))
		(theorem F yg_shareAtoms ((Q S T A K W class)) #"yg_halves Q S T -> yg_halves (yg_atoms Q A K W) (yg_atoms S A K W) (yg_atoms T A K W)"
			(named `(!! iald x (iand
				(ibid
					(exp ,((atom '(u j i b) 'anr) (split '(mpbid (Lsyl anl (Lsyl (!! yg_halvesAt u) anll)) (Lsyl anll anr))
						'(orld (Lsyl (!! yg_atomsI u j i b) (iand (iand anr (Lsyl anlr anlr)) (Lsyl anr anlr))))
						'(orrd (Lsyl (!! yg_atomsI u j i b) (iand (iand anr (Lsyl anlr anlr)) (Lsyl anr anlr)))))))
					(eord (Lsyl yg_atomsLe yg_halvesL) (Lsyl yg_atomsLe yg_halvesR)))
				(Lsyl inot (exp ,((atom '(u j i b) 'anrl) ((atom '(v k n c) '(Lsyl anrr anl))
					'(sylc absurd (Lsyl anr (Lsyl (!! yg_halvesAt u) (Lsyl anl anll))) (iand (Lsyl anll anlr)
						(mpbird (Lsyl yg_isC (Lsyl anl (Lsyl yg_mineInj (iand (Lsyl anrr anlr) (Lsyl anrr anr))))) (Lsyl anll anr))))))))))))
		(theorem F pub yg_rangeSplit ((Q S T A K W class)) #"yg_halves Q S T -> sp_le (yg_range Q A K W) (yg_and (yg_range S A K W) (yg_range T A K W))"
			'(Lsyl yg_cutLe yg_shareAtoms))
		(theorem F pub yg_rangeJoin ((Q S T A K W class)) #"yg_halves Q S T -> sp_le (yg_and (yg_range S A K W) (yg_range T A K W)) (yg_range Q A K W)"
			'(Lsyl yg_cutGe yg_shareAtoms))
		(theorem F pub yg_ownSplit ((Q S T A K X class)) #"yg_halves Q S T -> sp_le (yg_own Q A K X) (yg_and (yg_own S A K X) (yg_own T A K X))"
			(let ((own (λ (part) `(Lsyl (bi2i yg_ownIs) (iand (Lsyl anrl anr) (Lsyl ,part anl))))))
				(named `(!! iald h (syl5 (bi1i yg_ownIs) (exp (Lmpd (sylc (!! sp_leAt h) (Lsyl yg_rangeSplit anl) anrr) (!! yg_andE a e
					(Lsyl sp_sepI2 (iand anll (iand ,(own 'anrl) ,(own 'anrr))))))))))))
		(theorem F pub yg_ownJoin ((Q S T A K X class)) #"yg_halves Q S T -> sp_le (yg_and (yg_own S A K X) (yg_own T A K X)) (yg_own Q A K X)"
			(let ((range (λ (part) `(anrd (Lsyl (bi1i yg_ownIs) (Lsyl ,part anl))))))
				(named `(!! iald h (!! yg_andE a e (Lsyl (bi2i yg_ownIs) (iand (anld (Lsyl (bi1i yg_ownIs) (Lsyl anrl anl)))
					(sylc (!! sp_leAt h) (Lsyl yg_rangeJoin anr) (Lsyl sp_sepI2 (iand anll (iand ,(range 'anrl) ,(range 'anrr))))))))))))

		# 2 ranges side by side
		(theorem F yg_lessSum ((J K N class)) #"((pNat J /\ pNat K) /\ pNat N) /\ paLT J K -> paLT J (pAdd K N)" (proof (by lia :cert ((0 1)))))
		(theorem F yg_moreSum ((J K N class)) #"((pNat J /\ pNat K) /\ pNat N) /\ paLT J N -> paLT (pAdd K J) (pAdd K N)" (proof (by lia :cert ((0 1)))))
		(theorem F yg_farther ((A K J L class)) #"((pNat A /\ pNat K) /\ (pNat J /\ pNat L)) /\ pAdd A J = pAdd (pAdd A K) L -> ~ paLT J K" (proof (by lia :cert ((0 -1)))))
		(theorem F yg_catAtoms ((Q A K N V W class))
			#"pNat A /\ (bytes_seq V K /\ bytes_seq W N) -> yg_halves (yg_atoms Q A (pAdd K N) (bytes_cat V K W)) (yg_atoms Q A K V) (yg_atoms Q (pAdd A K) N W)"
			(lets
				((nat-a 'anl) (seq-v 'anrl) (seq-w 'anrr) (nat-k `(Lsyl bytes_nat ,seq-v)) (nat-n `(Lsyl bytes_nat ,seq-w))
					# in the context G /\ P where P are the facts of an atom
					(share '(Lsyl anll anr)) (below '(Lsyl anl (Lsyl anlr anr))) (address '(Lsyl anr (Lsyl anlr anr))) (octet '(Lsyl anl (Lsyl anr anr)))
					(name '(Lsyl anr (Lsyl anr anr))) (nat-j `(Lsyl indNatCv (Lsyl anl ,below))) (base (λ (p) `(Lsyl ,p (Lsyl anll anl))))
					(in-v `(anld (sylc (!! bytes_bound j b) ,(base seq-v) anr))) (in-w `(anld (sylc (!! bytes_bound k b) ,(base seq-w) anrl)))
					(cat-at '(!! bytes_catAt k)))
				(named `(!! iald x (iand
					(ibid
						(exp ,((atom '(u j i b) 'anr) (split `(Lsyl (bi1i ,cat-at) ,octet)
							`(orld (Lsyl (!! yg_atomsI u j i b) (iand (iand (Lsyl ,share anl) (iand ,in-v (Lsyl ,address anl))) (iand anr (Lsyl ,name anl)))))
							`(orrd (imp (Lcom12 (!! eex k (Lcom12 (exp (Lsyl (!! yg_atomsI u k i b) (iand
								(iand (Lsyl ,share anl) (iand ,in-w (mEqTrd (Daddass ,(base nat-a) ,(base nat-k) (Lsyl indNatCv (Lsyl anl ,in-w)))
									(mEqTrd (Lsyl Taddeq2 anrr) (Lsyl ,address anl)))))
								(iand anrl (Lsyl ,name anl)))))))))))))
						(eord
							(exp ,((atom '(u j i b) 'anr) `(Lsyl (!! yg_atomsI u j i b) (iand
								(iand ,share (iand (iand (Lsyl anl ,below) (Lsyl yg_lessSum (iand (iand (iand ,nat-j (Lsyl ,nat-k anll)) (Lsyl ,nat-n anll)) (Lsyl anr ,below)))) ,address))
								(iand (Lsyl (bi2i ,cat-at) (orld ,octet)) ,name)))))
							(exp ,((atom '(u k i b) 'anr) `(!! opsUseNat j (sylc pAddNat (Lsyl ,nat-k anll) ,nat-j)
								(Lsyl (!! yg_atomsI u j i b) (iand
									(iand (Lsyl ,share anl) (iand
										(iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl yg_moreSum (iand (iand (iand (Lsyl ,nat-j anl) ,(base nat-k)) ,(base nat-n)) (Lsyl (Lsyl anr ,below) anl)))))
										(mEqTrd (Lsyl Taddeq2 anrr) (mEqTrd (opsSym (Daddass ,(base nat-a) ,(base nat-k) (Lsyl ,nat-j anl))) (Lsyl ,address anl)))))
									(iand (Lsyl (bi2i ,cat-at) (orrd (Lsyl (!! iex k) (iand (Lsyl ,octet anl) (opsSym anrr))))) (Lsyl ,name anl)))))))))
					(Lsyl inot (exp ,((atom '(u j i b) 'anrl) ((atom '(v k l c) '(Lsyl anrr anl))
						`(sylc absurd
							(Lsyl yg_farther (iand
								(iand (iand ,(base nat-a) ,(base nat-k)) (iand (Lsyl ,nat-j anl) ,nat-j))
								(mEqTrd (Lsyl ,address anl) (mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr (Lsyl yg_mineInj (iand (Lsyl ,name anl) ,name))))) (opsSym ,address)))))
							(Lsyl (Lsyl anr ,below) anl)))))))))))
		(theorem F pub yg_rangeCut ((Q A K N V W class))
			#"pNat A /\ (bytes_seq V K /\ bytes_seq W N) -> sp_le (yg_range Q A (pAdd K N) (bytes_cat V K W)) (yg_and (yg_range Q A K V) (yg_range Q (pAdd A K) N W))"
			'(Lsyl yg_cutLe yg_catAtoms))
		(theorem F pub yg_rangeCat ((Q A K N V W class))
			#"pNat A /\ (bytes_seq V K /\ bytes_seq W N) -> sp_le (yg_and (yg_range Q A K V) (yg_range Q (pAdd A K) N W)) (yg_range Q A (pAdd K N) (bytes_cat V K W))"
			'(Lsyl yg_cutGe yg_catAtoms))

		# The elements of Q that are in P, and those that are not
		(def F local yg_with ((Q P class) (dummy u set)) class #"{u | u ec. Q /\ u ec. P}")
		(def F local yg_without ((Q P class) (dummy u set)) class #"{u | u ec. Q /\ ~ u ec. P}")
		(theorem F yg_withAt ((Q P class) (u set)) #"u ec. yg_with Q P <-> u ec. Q /\ u ec. P" '(!! mBeta x (aneqd yg_isC yg_isC)))
		(theorem F yg_withoutAt ((Q P class) (u set)) #"u ec. yg_without Q P <-> u ec. Q /\ ~ u ec. P" '(!! mBeta x (aneqd yg_isC (noteqd yg_isC))))
		(theorem F yg_withHalves ((Q P class)) #"yg_halves Q (yg_with Q P) (yg_without Q P)"
			(named '(!! ax_gen u (iani
				(ibii (casesd (exp (orld (bi2i yg_withAt))) (exp (orrd (bi2i yg_withoutAt)))) (eori (Lsyl anl (bi1i yg_withAt)) (Lsyl anl (bi1i yg_withoutAt))))
				(ax_mp (sylc absurd (Lsyl anr (Lsyl (bi1i yg_withoutAt) anr)) (Lsyl anr (Lsyl (bi1i yg_withAt) anl))) inot)))))
		(theorem F yg_withI ((Q P X class)) #"X e. Q /\ X e. P -> X e. yg_with Q P"
			'(!! opsUse x (Lsyl (bi1i (!! df_clel x)) anl) (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anrl
				(Lsyl (bi2i yg_withAt) (iand anrr (Lsyl (bi1i yg_setEl) (sylc yg_elL (opsSym anrl) (Lsyl anr anl))))))))))
		(theorem F yg_withoutI ((Q P X class)) #"X e. Q /\ ~ X e. P -> X e. yg_without Q P"
			'(!! opsUse x (Lsyl (bi1i (!! df_clel x)) anl) (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anrl
				(Lsyl (bi2i yg_withoutAt) (iand anrr (Lmpd (Lsyl anr anl) (con3d (exp (sylc yg_elL (Lsyl anrl anl) (Lsyl (bi2i yg_setEl) anr))))))))))))

		# Each 2nd number of a row, and the others
		(def F local yg_ats ((R M class) (dummy u t set)) class #"{u | E. t (finiteNat t /\ u = pAdd R (pMul (ms M) t))}")
		(theorem F yg_atsAt ((R M class) (u set) (bound t set)) #"u ec. yg_ats R M <-> E. t (finiteNat t /\ u = pAdd R (pMul (ms M) t))"
			'(!! mBeta x (!! exeqd t (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F yg_atsE ((R M X class) (bound t set)) #"X e. yg_ats R M -> E. t (finiteNat t /\ X = pAdd R (pMul (ms M) t))"
			'(Lsyl (!! eex u (mpbid (!! exeqd t (aneq2d (Lsyl Teqeq1 anl))) (Lsyl (bi1i (!! yg_atsAt t)) anr))) (bi1i (!! df_clel u))))
		(theorem F yg_natB0 ((M class)) #"pNat M -> pNat (Tb0 M)" (proof (by lia)))
		(theorem F yg_natB1 ((M class)) #"pNat M -> pNat (Tb1 M)" (proof (by lia)))
		(theorem F yg_natPlace ((R M T class)) #"(pNat R /\ pNat M) /\ pNat T -> pNat (pAdd R (pMul (ms M) T))"
			'(sylc pAddNat anll (sylc pMulNat (Lsyl pSuccNat anlr) anr)))
		(theorem F yg_atsI ((R M class) (bound t set)) #"(pNat R /\ pNat M) /\ finiteNat t -> pAdd R (pMul (ms M) t) e. yg_ats R M"
			'(!! opsUse u (Lsyl yg_natSet (Lsyl yg_natPlace (iand anl (Lsyl indNatCv anr)))) (Lsyl (bi2i (!! df_clel u)) (Lsyl (!! iex u) (iand anr
				(Lsyl (bi2i (!! yg_atsAt t)) (Lsyl (!! iex t) (iand (Lsyl anr anl) anr))))))))
		(theorem F yg_twice ((T class)) #"pNat T -> Tb0 T = pAdd T T" (proof (by lia)))
		(theorem F yg_twice1 ((T class)) #"pNat T -> Tb1 T = pAdd (ms mz) (pAdd T T)" (proof (by lia)))
		(theorem F yg_step2 ((M class)) #"pNat M -> ms (Tb1 M) = pAdd (ms M) (ms M)" (proof (by lia)))
		(theorem F yg_prod2 ((M T class)) #"pNat M /\ pNat T -> pMul (ms (Tb1 M)) T = pAdd (pMul (ms M) T) (pMul (ms M) T)"
			'(mEqTrd (Lsyl Tmuleq1 (Lsyl yg_step2 anl)) (Daddmul (Lsyl pSuccNat anl) (Lsyl pSuccNat anl) anr)))
		(theorem F yg_prodE ((M T class)) #"pNat M /\ pNat T -> pMul (ms M) (Tb0 T) = pMul (ms (Tb1 M)) T"
			'(mEqTrd (Lsyl Tmuleq2 (Lsyl yg_twice anr)) (mEqTrd (Dmuladd (Lsyl pSuccNat anl) anr anr) (opsSym yg_prod2))))
		(theorem F yg_prodO ((M T class)) #"pNat M /\ pNat T -> pMul (ms M) (Tb1 T) = pAdd (ms M) (pMul (ms (Tb1 M)) T)"
			'(mEqTrd (Lsyl Tmuleq2 (Lsyl yg_twice1 anr)) (mEqTrd (Dmuladd (Lsyl pSuccNat anl) (La1i (ax_mp pZeroNat pSuccNat)) (sylc pAddNat anr anr))
				(mEqTrd (Lsyl Taddeq1 (Dmul12 (Lsyl pSuccNat anl))) (Lsyl Taddeq2 (mEqTrd (Dmuladd (Lsyl pSuccNat anl) anr anr) (opsSym yg_prod2)))))))
		# A number that is both would have 2 rests
		(theorem F yg_restLess ((M class)) #"pNat M -> paLT mz (ms (Tb1 M)) /\ paLT (ms M) (ms (Tb1 M))" (proof (by lia)))
		(theorem F yg_notZero ((M class)) #"pNat M -> ~ mz = ms M" (proof (by lia)))
		(theorem F yg_quoI ((T K R class) (t set)) #"finiteNat t /\ pAdd (pMul t K) R = T -> paQuo T K R"
			(named '(!! put q (bi2d (aneqd bFin (Lsyl Teqeq1 (Lsyl Taddeq1 (Lsyl Tmuleq1 (bi2i mSetEq)))))))))
		(theorem F yg_apartRows ((M class) (t k set))
			#"(pNat M /\ (finiteNat t /\ finiteNat k)) /\ pAdd (ms M) (pMul (ms (Tb1 M)) t) = pMul (ms (Tb1 M)) k -> mz = ms M"
			(lets
				((nat-m 'anll) (nat-n `(Lsyl pSuccNat ,nat-m)) (nat-k `(Lsyl pSuccNat (Lsyl yg_natB1 ,nat-m))) (nat-t '(Lsyl indNatCv (Lsyl anrl anl))) (nat-u '(Lsyl indNatCv (Lsyl anrr anl))))
				`(Lmpd
					(iand (Lsyl anr (Lsyl yg_restLess ,nat-m)) (Lsyl yg_quoI (iand (Lsyl anrl anl)
						(mEqTrd (Daddcom (sylc pMulNat ,nat-t ,nat-k) ,nat-n) (mEqTrd (Lsyl Taddeq2 (Dmulcom ,nat-t ,nat-k)) anr)))))
					(Lmpd (iand (Lsyl anl (Lsyl yg_restLess ,nat-m)) (Lsyl yg_quoI (iand (Lsyl anrr anl)
							(mEqTrd (Dadd02 (sylc pMulNat ,nat-u ,nat-k)) (Dmulcom ,nat-u ,nat-k)))))
						(Lmpd ,nat-n (Lmpd (La1i pZeroNat) (Lsyl word_remUnique ,nat-k)))))))
		(theorem F yg_oddNot ((R M class) (bound t set)) #"(pNat R /\ pNat M) /\ finiteNat t -> ~ pAdd (pAdd R (ms M)) (pMul (ms (Tb1 M)) t) e. yg_ats R (Tb1 M)"
			(let ((nat-n '(Lsyl pSuccNat anlr)) (nat-k '(Lsyl pSuccNat (Lsyl yg_natB1 anlr))))
				(named `(Lsyl inot (exp ,(uses '(k) '(Lsyl (!! yg_atsE k) anr) `(sylc absurd (Lsyl yg_notZero (Lsyl anlr anll)) (Lsyl yg_apartRows(iand
					(iand (Lsyl anlr anll) (iand (Lsyl anr anll) anrl))
					(la_cancel (Lsyl (sylc pAddNat ,nat-n (sylc pMulNat ,nat-k (Lsyl indNatCv anr))) anll) (sylc pMulNat (Lsyl ,nat-k anll) (Lsyl indNatCv anrl)) (Lsyl anll anll)
						(mEqTrd (Lsyl (opsSym (Daddass anll ,nat-n (sylc pMulNat ,nat-k (Lsyl indNatCv anr)))) anll) anrr)))))))))))

		# So both halves have a row
		(theorem F yg_rowC ((R M R2 M2 Q class)) #"R = R2 /\ M = M2 -> (yg_row R M Q <-> yg_row R2 M2 Q)" (proof (by congr)))
		(theorem F yg_rowNat ((R M Q class)) #"yg_row R M Q -> pNat R /\ pNat M" (named 'anl))
		(theorem F yg_rowAt ((R M Q class) (bound t set)) #"yg_row R M Q -> finiteNat t -> pAdd R (pMul (ms M) t) e. Q" (named '(Lsyl (!! eal t) anr)))
		(theorem F yg_rowIn ((R M Q P class)) #"yg_row R M Q /\ pNat P -> pAdd R (pMul (ms M) P) e. Q"
			'(!! opsUseNat t anr (mpbid (Lsyl yg_elC (Lsyl Taddeq2 (Lsyl Tmuleq2 anrr))) (sylc (!! yg_rowAt t) anll anrl))))
		(theorem F yg_evenRow ((R M Q class)) #"yg_row R M Q -> yg_row R (Tb1 M) (yg_with Q (yg_ats R (Tb1 M)))"
			(named '(iand (iand (Lsyl anl yg_rowNat) (Lsyl yg_natB1 (Lsyl anr yg_rowNat))) (!! iald t (exp (Lsyl yg_withI (iand
				(sylc yg_elL (Lsyl Taddeq2 (Lsyl yg_prodE (iand (Lsyl anr (Lsyl yg_rowNat anl)) (Lsyl indNatCv anr))))
					(Lsyl yg_rowIn (iand anl (Lsyl yg_natB0 (Lsyl indNatCv anr)))))
				(Lsyl (!! yg_atsI t) (iand (iand (Lsyl anl (Lsyl yg_rowNat anl)) (Lsyl yg_natB1 (Lsyl anr (Lsyl yg_rowNat anl)))) anr)))))))))
		(theorem F yg_oddRow ((R M Q class)) #"yg_row R M Q -> yg_row (pAdd R (ms M)) (Tb1 M) (yg_without Q (yg_ats R (Tb1 M)))"
			(let ((nat-r '(Lsyl anl (Lsyl yg_rowNat anl))) (nat-m '(Lsyl anr (Lsyl yg_rowNat anl))) (nat-t '(Lsyl indNatCv anr)))
				(named `(iand (iand (sylc pAddNat (Lsyl anl yg_rowNat) (Lsyl pSuccNat (Lsyl anr yg_rowNat))) (Lsyl yg_natB1 (Lsyl anr yg_rowNat))) (!! iald t (exp (Lsyl yg_withoutI (iand
					(sylc yg_elL (mEqTrd (Lsyl Taddeq2 (Lsyl yg_prodO (iand ,nat-m ,nat-t)))
							(opsSym (Daddass ,nat-r (Lsyl pSuccNat ,nat-m) (sylc pMulNat (Lsyl pSuccNat (Lsyl yg_natB1 ,nat-m)) ,nat-t))))
						(Lsyl yg_rowIn (iand anl (Lsyl yg_natB1 ,nat-t))))
					(Lsyl (!! yg_oddNot t) (iand (Lsyl yg_rowNat anl) anr))))))))))
		(theorem F yg_shareI ((R M D class)) #"sp_le D yg_all /\ yg_row R M D -> yg_share D"
			(named '(iand (!! iald u (Lsyl (!! sp_leAt u) anl)) (Lmpd (Lsyl yg_natSet (Lsyl anl (Lsyl yg_rowNat anr))) (!! eximd r (exp
				(Lmpd (Lsyl yg_natSet (Lsyl anr (Lsyl yg_rowNat (Lsyl anr anl)))) (!! eximd m (exp (mpbird (Lsyl yg_rowC (iand anlr anr)) (Lsyl anr anll)))))))))))
		(theorem F yg_shareLe ((Q class)) #"yg_share Q -> sp_le Q yg_all" (named '(!! iald u (!! yg_shareAll u))))
		(theorem F yg_shareSet ((D class)) #"sp_le D yg_all -> yg_set D"
			(named '(!! opsUse o (La1i omegaExists) (Lsyl (!! bsSep s t) (!! iald t (exp (mpbird (Lsyl (!! omegaFinite t) (Lsyl anr anl))
				(Lsyl (bi1i (!! yg_allAt w)) (sylc (!! sp_leAt t) anll anr)))))))))
		(theorem F yg_twoC ((Q S T S2 T2 class)) #"S = S2 /\ T = T2 -> ((yg_share S /\ yg_share T) /\ yg_halves Q S T <-> (yg_share S2 /\ yg_share T2) /\ yg_halves Q S2 T2)" (proof (by congr)))
		(theorem F yg_twoSets ((Q S T class) (bound s t set)) #"(yg_share S /\ yg_share T) /\ yg_halves Q S T -> E. s E. t ((yg_share s /\ yg_share t) /\ yg_halves Q s t)"
			'(Lmpd (Lsyl yg_shareSet (Lsyl yg_shareLe anll)) (!! eximd s (exp (Lmpd (Lsyl yg_shareSet (Lsyl yg_shareLe (Lsyl anlr anl)))
				(!! eximd t (exp (mpbird (Lsyl yg_twoC (iand anlr anr)) anll))))))))
		(theorem F yg_rowHalves ((R M Q class) (bound s t set)) #"yg_share Q /\ yg_row R M Q -> E. s E. t ((yg_share s /\ yg_share t) /\ yg_halves Q s t)"
			'(Lsyl (!! yg_twoSets s t) (iand (iand
				(Lsyl yg_shareI (iand (sylc sp_leTrans (La1i (ax_mp yg_withHalves yg_halvesL)) (Lsyl yg_shareLe anl)) (Lsyl yg_evenRow anr)))
				(Lsyl yg_shareI (iand (sylc sp_leTrans (La1i (ax_mp yg_withHalves yg_halvesR)) (Lsyl yg_shareLe anl)) (Lsyl yg_oddRow anr))))
				(La1i yg_withHalves))))
		(theorem F pub yg_shareHalves ((Q class) (bound s t set)) #"yg_share Q -> E. s E. t ((yg_share s /\ yg_share t) /\ yg_halves Q s t)"
			(named '(Lmpd anr (Lcom12 (!! eex r (!! eex m (Lcom12 (exp (!! yg_rowHalves s t)))))))))
))
