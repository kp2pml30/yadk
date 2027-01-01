(define-library (model yair raw digits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw backing) F) model/yair/raw/backing:)
		(prefix (only (logic word pow) F) logic/word/pow:)
		(prefix (only (logic word arith unique) F) logic/word/arith/unique:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/digits"))
		(import-unit F model/yair/raw/backing:F)
		(import-unit F logic/word/pow:F)
		(import-unit F logic/word/arith/unique:F)
		# Digit I is the remainder after division by B to the power I
		(def F local yp_digit ((B X I D class) (dummy q set)) wff
			#"pNat D ∧ paLT D B ∧ ∃ q (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D)")
		(theorem F yp_digit_of ((B X I D Q class))
			#"pNat D → pNat Q → word_div X (word_pow B I) Q → paRem Q B D → yp_digit B X I D"
			(proof
				(h #"q = Q → (word_div X (word_pow B I) q ∧ paRem q B D ↔ word_div X (word_pow B I) Q ∧ paRem Q B D)" (by congr))
				(n #"finiteNat q → pNat q" indNatCv)
				(w #"(word_div X (word_pow B I) Q ∧ paRem Q B D) ∧ (finiteNat q ∧ q = Q) → pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D" (by taut h n))
				(e #"word_div X (word_pow B I) Q ∧ paRem Q B D → pNat Q → ∃ q (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D)" (!! eximd q (exp w)))
				(l #"paRem Q B D → paLT D B" anl)
				(b #"pNat D → pNat Q → word_div X (word_pow B I) Q → paRem Q B D → pNat D ∧ paLT D B ∧ ∃ q (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D)" (by taut l e))
				b))
		(theorem F yp_quo_one ((X K Q R class)) #"pNat K → pNat Q → pNat R → word_div X K Q → word_div X K R → Q = R"
			'(exp (exp (exp (exp (!! word_quoUniqueD r s an4l an3lr anllr anlr anr))))))
		(theorem F yp_digit_one ((B X I D E class)) #"pNat B → yp_digit B X I D → yp_digit B X I E → D = E"
			(proof
				(u #"pNat q → pNat r → word_div X (word_pow B I) q → word_div X (word_pow B I) r → q = r" (ax_mp word_powNat yp_quo_one))
				(c #"q = r → (paRem q B E ↔ paRem r B E)" word_remCongT)
				(m #"pNat B → pNat D → pNat E → paRem q B D → paRem q B E → D = E" word_remUnique)
				(f #"pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D → pNat r ∧ word_div X (word_pow B I) r ∧ paRem r B E → pNat B → pNat D → pNat E → D = E" (by taut u c m))
				(g #"∃ q (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D) → ∃ r (pNat r ∧ word_div X (word_pow B I) r ∧ paRem r B E) → pNat B → pNat D → pNat E → D = E" (!! eex q (Lcom12 (!! eex r (Lcom12 f)))))
				(a #"yp_digit B X I D → pNat D ∧ paLT D B ∧ ∃ q (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D)" Lid)
				(b #"yp_digit B X I E → pNat E ∧ paLT E B ∧ ∃ r (pNat r ∧ word_div X (word_pow B I) r ∧ paRem r B E)" Lid)
				(by taut g a b)))
		# Adding a multiple of the next place preserves a digit
		(theorem F yp_div_add ((G wff) (X M Q A class) (nm #"G → pNat M") (nq #"G → pNat Q") (na #"G → pNat A") (h #"G → word_div X M Q"))
			#"G → word_div (pAdd (pMul A M) X) M (pAdd A Q)"
			'(!! opsUse r h @ Lsyl (!! iex r) @ iand anrl @ mEqTrd
				(word_mulSum (anwl nm) (Lsyl indNatCv (Lsyl anl anrl)) (anwl na) (anwl nq)) (Lsyl Taddeq2 anrr)))
		(theorem F yp_rem_add ((G wff) (Q B D A class) (nb #"G → pNat B") (nd #"G → pNat D") (na #"G → pNat A") (h #"G → paRem Q B D"))
			#"G → paRem (pAdd (pMul A B) Q) B D"
			'(iand (Lsyl anl h) @ !! opsUse r (Lsyl anr h) @ word_quoI (sylc pAddNat (anwl na) (Lsyl indNatCv anrl)) @ mEqTrd
				(word_mulSum (anwl nb) (anwl nd) (anwl na) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr)))
		(theorem F yp_digit_add ((B X I D A class))
			#"pNat B ∧ pNat A → yp_digit B X I D → yp_digit B (pAdd (pMul (pMul A B) (word_pow B I)) X) I D"
			(proof
				(n #"pNat B ∧ pNat A ∧ pNat D ∧ (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D) → pNat (pMul A B)" (sylc pMulNat anllr an3l))
				(v #"pNat B ∧ pNat A ∧ pNat D ∧ (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D) → word_div (pAdd (pMul (pMul A B) (word_pow B I)) X) (word_pow B I) (pAdd (pMul A B) q)" (yp_div_add (La1i word_powNat) (Lsyl anll anr) n (Lsyl anlr anr)))
				(r #"pNat B ∧ pNat A ∧ pNat D ∧ (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D) → paRem (pAdd (pMul A B) q) B D" (yp_rem_add an3l anlr anllr anrr))
				(s #"pNat B ∧ pNat A ∧ pNat D ∧ (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D) → pNat (pAdd (pMul A B) q)" (sylc pAddNat n (Lsyl anll anr)))
				(f #"pNat B ∧ pNat A ∧ pNat D ∧ (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D) → yp_digit B (pAdd (pMul (pMul A B) (word_pow B I)) X) I D" (Lmpd r (Lmpd v (Lmpd s (Lsyl yp_digit_of anlr)))))
				(g #"pNat B ∧ pNat A ∧ pNat D → ∃ q (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D) → yp_digit B (pAdd (pMul (pMul A B) (word_pow B I)) X) I D" (!! opsElim q (exp f)))
				(a #"yp_digit B X I D → pNat D ∧ paLT D B ∧ ∃ q (pNat q ∧ word_div X (word_pow B I) q ∧ paRem q B D)" Lid)
				(by taut g a)))
		(theorem F yp_digits_place ((G wff) (B I J D K class) (nb #"G → pNat B") (ni #"G → pNat I") (nj #"G → pNat J") (nd #"G → pNat D") (e #"G → pAdd (ms I) J = K"))
			#"G → pMul D (word_pow B K) = pMul (pMul (pMul D (word_pow B J)) B) (word_pow B I)"
			(proof
				(w #"G → word_pow B K = pMul (word_pow B (ms I)) (word_pow B J)" (mEqTrd (Lsyl word_powIdx (opsSym e)) (Lmpd nj (sylc word_powAdd nb (Lsyl pSuccNat ni)))))
				(s #"G → word_pow B (ms I) = pMul B (word_pow B I)" (mEqTrd (sylc word_powSucc nb ni) (Dmulcom (La1i word_powNat) nb)))
				(p #"G → word_pow B K = pMul (word_pow B J) (pMul B (word_pow B I))" (mEqTrd w (mEqTrd (Dmulcom (La1i word_powNat) (La1i word_powNat)) (Lsyl Tmuleq2 s))))
				(mEqTrd (Lsyl Tmuleq2 p) (mEqTrd (opsSym (Dmulass nd (La1i word_powNat) (sylc pMulNat nb (La1i word_powNat)))) (opsSym (Dmulass (sylc pMulNat nd (La1i word_powNat)) nb (La1i word_powNat)))))))
		(theorem F yp_earlier ((B K X D E class) (i set))
			#"pNat B ∧ pNat D → word_below K i → yp_digit B X i E → yp_digit B (pAdd (pMul D (word_pow B K)) X) i E"
			(proof
				(p #"pNat B ∧ pNat D ∧ finiteNat i ∧ (finiteNat j ∧ pAdd (ms i) j = K) → pMul D (word_pow B K) = pMul (pMul (pMul D (word_pow B j)) B) (word_pow B i)" (yp_digits_place an3l (Lsyl indNatCv anlr) (Lsyl indNatCv anrl) anllr anrr))
				(c #"pMul D (word_pow B K) = pMul (pMul (pMul D (word_pow B j)) B) (word_pow B i) → (yp_digit B (pAdd (pMul D (word_pow B K)) X) i E ↔ yp_digit B (pAdd (pMul (pMul (pMul D (word_pow B j)) B) (word_pow B i)) X) i E)" (by congr))
				(n #"pNat D → pNat (pMul D (word_pow B j))" (sylc pMulNat Lid (La1i word_powNat)))
				(a #"pNat B ∧ pNat (pMul D (word_pow B j)) → yp_digit B X i E → yp_digit B (pAdd (pMul (pMul (pMul D (word_pow B j)) B) (word_pow B i)) X) i E" yp_digit_add)
				(f #"pNat B ∧ pNat D ∧ finiteNat i → finiteNat j ∧ pAdd (ms i) j = K → yp_digit B X i E → yp_digit B (pAdd (pMul D (word_pow B K)) X) i E" (by taut p n a c))
				(g #"pNat B ∧ pNat D ∧ finiteNat i → paLT i K → yp_digit B X i E → yp_digit B (pAdd (pMul D (word_pow B K)) X) i E" (!! opsElim j f))
				(by taut g (word_below K i))))
		# A digit in the next place still fits below the next power
		(theorem F yp_bound_sum ((C X M Z class)) #"pNat C ∧ pNat X ∧ pNat M ∧ pNat Z → paLT X M → paLT (pAdd C X) (pAdd (pAdd C M) Z)" (proof (by lia :cert ((0 1)))))
		(theorem F yp_bound_product ((G wff) (B D X M J class) (nd #"G → pNat D") (nx #"G → pNat X") (nm #"G → pNat M") (nj #"G → pNat J")
				(l #"G → paLT X M") (e #"G → pAdd (ms D) J = B")) #"G → paLT (pAdd (pMul D M) X) (pMul M B)"
			(proof
				(s #"G → pNat (pAdd (ms D) J)" (sylc pAddNat (Lsyl pSuccNat nd) nj))
				(p #"G → pMul M B = pAdd (pAdd (pMul D M) M) (pMul J M)"
					(mEqTrd (Lsyl Tmuleq2 (opsSym e)) (mEqTrd (Dmulcom nm s) (mEqTrd (Daddmul (Lsyl pSuccNat nd) nj nm) (Lsyl Taddeq1 (DmulS1 nd nm))))))
				(b #"G → paLT (pAdd (pMul D M) X) (pAdd (pAdd (pMul D M) M) (pMul J M))" (sylc yp_bound_sum (iand (iand (iand (sylc pMulNat nd nm) nx) nm) (sylc pMulNat nj nm)) l))
				(mpbird (Lsyl ordLtCongR p) b)))
		(theorem F yp_bound ((B K D X class))
			#"pNat B ∧ pNat K ∧ pNat D ∧ pNat X ∧ paLT X (word_pow B K) → paLT D B → paLT (pAdd (pMul D (word_pow B K)) X) (word_pow B (ms K))"
			'(!! opsElim j @ exp @ mpbird
				(Lsyl ordLtCongR (anwl (sylc word_powSucc an4l an3lr)))
				(yp_bound_product (anwl anllr) (anwl anlr) (La1i word_powNat) (Lsyl indNatCv anrl) anlr anrr)))
		(theorem F yp_last ((B K class) (d x set))
			#"pNat B → word_below (word_pow B K) x → word_below B d → yp_digit B (pAdd (pMul d (word_pow B K)) x) K d"
			(proof
				(w #"word_below (word_pow B K) x → finiteNat x ∧ paLT x (word_pow B K) ∧ pAdd (pMul d (word_pow B K)) x = pAdd (pMul d (word_pow B K)) x" (iand Lid (La1i mEqId)))
				(h #"word_below (word_pow B K) x → ∃ r (finiteNat r ∧ paLT r (word_pow B K) ∧ pAdd (pMul d (word_pow B K)) r = pAdd (pMul d (word_pow B K)) x)" (by exi w x))
				(v #"word_below (word_pow B K) x → word_div (pAdd (pMul d (word_pow B K)) x) (word_pow B K) d" h)
				(n #"word_below B d → pNat d" (word_belowNat Lid))
				(r1 #"pNat B → pNat d → paLT d B → paRem d B d" word_remSmall)
				(f #"pNat d → pNat d → word_div (pAdd (pMul d (word_pow B K)) x) (word_pow B K) d → paRem d B d → yp_digit B (pAdd (pMul d (word_pow B K)) x) K d" yp_digit_of)
				(by taut v n r1 f (word_below B d))))
		# For each place the relation Z supplies at least one possible digit
		(def F local yp_source ((B K Z class) (dummy i d set)) wff #"∀ i (word_below K i → ∃ d (word_below B d ∧ bytes_at Z i d))")
		(def F local yp_part ((B K Z X class) (dummy i d set)) wff #"∀ i (word_below K i → ∃ d (bytes_at Z i d ∧ yp_digit B X i d))")
		(def F local yp_wrote ((B K Z class) (dummy x set)) wff #"∃ x (word_below (word_pow B K) x ∧ yp_part B K Z x)")
		(theorem F yp_source_at ((B K Z class) (i set) (bound d set)) #"yp_source B K Z → word_below K i → ∃ d (word_below B d ∧ bytes_at Z i d)"
			(proof (a #"yp_source B K Z → ∀ j (word_below K j → ∃ d (word_below B d ∧ bytes_at Z j d))" Lid) (by inst a i)))
		(theorem F yp_part_at ((B K Z X class) (i set) (bound d set)) #"yp_part B K Z X → word_below K i → ∃ d (bytes_at Z i d ∧ yp_digit B X i d)"
			(proof (a #"yp_part B K Z X → ∀ j (word_below K j → ∃ d (bytes_at Z j d ∧ yp_digit B X j d))" Lid) (by inst a i)))
		(theorem F yp_part_before ((B K Z X D class) (i set) (bound e set))
			#"pNat B ∧ pNat D ∧ yp_part B K Z X → word_below K i → ∃ e (bytes_at Z i e ∧ yp_digit B (pAdd (pMul D (word_pow B K)) X) i e)"
			(proof
				(a #"yp_part B K Z X → word_below K i → ∃ e (bytes_at Z i e ∧ yp_digit B X i e)" (!! yp_part_at e))
				(r #"pNat B ∧ pNat D → word_below K i → yp_digit B X i e → yp_digit B (pAdd (pMul D (word_pow B K)) X) i e" yp_earlier)
				(f #"pNat B ∧ pNat D ∧ word_below K i → bytes_at Z i e ∧ yp_digit B X i e → bytes_at Z i e ∧ yp_digit B (pAdd (pMul D (word_pow B K)) X) i e" (by taut r))
				(g #"pNat B ∧ pNat D ∧ word_below K i → ∃ e (bytes_at Z i e ∧ yp_digit B X i e) → ∃ e (bytes_at Z i e ∧ yp_digit B (pAdd (pMul D (word_pow B K)) X) i e)" (!! eximd e f))
				(by taut a g)))
		(theorem F yp_part_succ ((B Z class) (k x d set))
			#"pNat B ∧ pNat k ∧ (word_below (word_pow B k) x ∧ yp_part B k Z x) ∧ (word_below B d ∧ bytes_at Z k d) → yp_part B (ms k) Z (pAdd (pMul d (word_pow B k)) x)"
			(proof
				(n #"word_below B d → pNat d" (word_belowNat Lid))
				(l #"pNat B → word_below (word_pow B k) x → word_below B d → yp_digit B (pAdd (pMul d (word_pow B k)) x) k d" yp_last)
				(c #"i = k → (bytes_at Z i d ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) i d ↔ bytes_at Z k d ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) k d)" (by subst))
				(id1 #"bytes_at Z i d ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) i d → bytes_at Z i d ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) i d" Lid)
				(w #"bytes_at Z i d ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) i d → ∃ e (bytes_at Z i e ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) i e)" (by exi id1 d))
				(b #"pNat B ∧ pNat d ∧ yp_part B k Z x → word_below k i → ∃ e (bytes_at Z i e ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) i e)" (!! yp_part_before e))
				(m #"word_below (ms k) i → pNat i" (word_belowNat Lid))
				(s #"pNat i ∧ pNat k → paLT i (ms k) → i = k ∨ paLT i k" (by lia :cert ((0 1))))
				(t #"pNat k → word_below (ms k) i → i = k ∨ word_below k i" (by taut s m (word_below (ms k) i) (word_below k i)))
				(f #"pNat B ∧ pNat k ∧ (word_below (word_pow B k) x ∧ yp_part B k Z x) ∧ (word_below B d ∧ bytes_at Z k d) → word_below (ms k) i → ∃ e (bytes_at Z i e ∧ yp_digit B (pAdd (pMul d (word_pow B k)) x) i e)" (by taut n l c w b t))
				(!! iald i f)))
		(theorem F yp_write ((B K Z X class)) #"pNat X ∧ paLT X (word_pow B K) ∧ yp_part B K Z X → yp_wrote B K Z"
			(proof
				(c #"x = X → (yp_part B K Z x ↔ yp_part B K Z X)" (by congr))
				(l #"x = X → (paLT x (word_pow B K) ↔ paLT X (word_pow B K))" word_ltCongL)
				(f #"pNat X ∧ paLT X (word_pow B K) ∧ yp_part B K Z X ∧ (finiteNat x ∧ x = X) → word_below (word_pow B K) x ∧ yp_part B K Z x" (by taut c l (word_below (word_pow B K) x)))
				(!! opsUseNat x anll (Lsyl (!! iex x) f))))
		(theorem F yp_write_next ((B Z class) (k x d set))
			#"pNat B ∧ pNat k ∧ (word_below (word_pow B k) x ∧ yp_part B k Z x) ∧ (word_below B d ∧ bytes_at Z k d) → yp_wrote B (ms k) Z"
			(proof
				(n #"word_below B d → pNat d" (word_belowNat Lid))
				(m #"word_below (word_pow B k) x → pNat x" (word_belowNat Lid))
				(s #"pNat d ∧ pNat x → pNat (pAdd (pMul d (word_pow B k)) x)" (sylc pAddNat (sylc pMulNat anl (La1i word_powNat)) anr))
				(l #"pNat B ∧ pNat k ∧ pNat d ∧ pNat x ∧ paLT x (word_pow B k) → paLT d B → paLT (pAdd (pMul d (word_pow B k)) x) (word_pow B (ms k))" yp_bound)
				(a #"pNat B ∧ pNat k ∧ (word_below (word_pow B k) x ∧ yp_part B k Z x) ∧ (word_below B d ∧ bytes_at Z k d) → yp_part B (ms k) Z (pAdd (pMul d (word_pow B k)) x)" yp_part_succ)
				(w #"pNat (pAdd (pMul d (word_pow B k)) x) ∧ paLT (pAdd (pMul d (word_pow B k)) x) (word_pow B (ms k)) ∧ yp_part B (ms k) Z (pAdd (pMul d (word_pow B k)) x) → yp_wrote B (ms k) Z" yp_write)
				(by taut n m s l a w (word_below B d) (word_below (word_pow B k) x))))
		(theorem F yp_write_succ ((B Z class) (k set))
			#"pNat B ∧ pNat k → (yp_source B k Z → yp_wrote B k Z) → yp_source B (ms k) Z → yp_wrote B (ms k) Z"
			(proof
				(a #"yp_source B (ms k) Z → word_below (ms k) i → ∃ d (word_below B d ∧ bytes_at Z i d)" (!! yp_source_at d))
				(m #"word_below k i → pNat i" (word_belowNat Lid))
				(l #"pNat k → paLT k (ms k)" ordLtSuccSelf)
				(t #"pNat i → paLT i k → paLT k (ms k) → paLT i (ms k)" ordTrans)
				(f #"pNat k ∧ yp_source B (ms k) Z → word_below k i → ∃ d (word_below B d ∧ bytes_at Z i d)" (by taut a m l t (word_below k i) (word_below (ms k) i)))
				(s #"pNat k ∧ yp_source B (ms k) Z → yp_source B k Z" (!! iald i f))
				(v #"yp_source B (ms k) Z → word_below (ms k) k → ∃ d (word_below B d ∧ bytes_at Z k d)" (!! yp_source_at d))
				(h #"pNat k → word_below (ms k) k" (iand lit_fin ordLtSuccSelf))
				(r #"pNat B ∧ pNat k → yp_wrote B k Z → ∃ d (word_below B d ∧ bytes_at Z k d) → yp_wrote B (ms k) Z" (!! opsElim x (exp (!! opsElim d (exp yp_write_next)))))
				(by taut s v h r)))
		(theorem F yp_write_zero ((B Z class)) #"pNat B → yp_source B mz Z → yp_wrote B mz Z"
			(proof
				(n #"word_below mz j → pNat j" (word_belowNat Lid))
				(l #"pNat j → ¬ paLT j mz" ordZeroLeast)
				(h #"word_below mz j → ∃ e (bytes_at Z j e ∧ yp_digit B mz j e)" (by taut n l (word_below mz j)))
				(a #"yp_part B mz Z mz" (!! ax_gen j h))
				(z #"pNat mz" pZeroNat)
				(s #"pNat B → paLT mz (word_pow B mz)" (mpbird (Lsyl ordLtCongR word_powZero) (La1i (ordLtSuccSelf pZeroNat))))
				(w #"pNat mz ∧ paLT mz (word_pow B mz) ∧ yp_part B mz Z mz → yp_wrote B mz Z" yp_write)
				(by taut a z s w)))
		(theorem F yp_write_congr ((B Z K J class)) #"K = J → ((yp_source B K Z → yp_wrote B K Z) ↔ (yp_source B J Z → yp_wrote B J Z))" (proof (by congr)))
		(theorem F yp_digits ((B K Z class) (bound i d x j e set))
			#"pNat B → pNat K → (∀ i (word_below K i → ∃ d (word_below B d ∧ bytes_at Z i d))) → ∃ x (word_below (word_pow B K) x ∧ ∀ j (word_below K j → ∃ e (bytes_at Z j e ∧ yp_digit B x j e)))"
			(proof
				(r #"pNat B → pNat K → yp_source B K Z → yp_wrote B K Z" (!! interpIndD u v yp_write_congr yp_write_congr yp_write_congr yp_write_congr yp_write_zero yp_write_succ))
				r))
	))
