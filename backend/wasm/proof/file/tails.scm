# The end of a vector from one of its entries, as the items of a list
(define-library (backend wasm proof file tails)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at same num pth)
		(only (backend wasm proof file names) get-names)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend wasm proof file items) F) backend/wasm/proof/file/items:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/file/tails"))
		(import-unit F backend/wasm/proof/file/items:F)
		(import-unit F logic/word/lia:F)

		# -- The end from an entry is that entry in front of the end behind it
		(theorem F bwt_fin ((i set)) #"i = mz -> finiteNat i" '(Lsyl lit_fin (mpbird bNatCong (La1i pZeroNat))))
		(theorem F bwt_plus0 ((I J class)) #"pNat I /\ J = mz -> pAdd I J = I" (proof (by lia :cert ((0 1)))))
		(theorem F bwt_suc ((K class) (i j set)) #"pNat K /\ (finiteNat i /\ j = pAdd (ms mz) i) -> pAdd (ms K) i = pAdd K j" (proof (by lia :cert ((0 -1)))))
		(theorem F bwt_dropTwo ((S class) (k p q set) (bound i b set))
			#"((finiteNat k /\ finiteNat i) /\ (finiteNat p /\ p = pAdd (ms mz) i)) /\ q = pAdd k p -> (bytes_at (seq_drop (seq_drop S k) (ms mz)) i b <-> bytes_at (seq_drop S (ms k)) i b)"
			(lets ((k (pth 'anl 'anl 'anl)) (i (pth 'anl 'anl 'anr)) (p (pth 'anl 'anr)) (kn `(Lsyl indNatCv ,k)))
				`(bitrd (sylc seq_dropIndex ,i (opsSym (Lsyl anr ,p))) (bitrd (sylc seq_dropIndex (Lsyl anl ,p) (opsSym anr))
					(Lsyl bicom (sylc seq_dropIndex ,i (mEqTrd (Lsyl bwt_suc (iand ,kn (iand ,i (Lsyl anr ,p)))) (opsSym anr))))))))
		(theorem F bwt_dropIn ((S class) (k set) (bound i b set)) #"finiteNat k /\ finiteNat i -> (bytes_at (seq_drop (seq_drop S k) (ms mz)) i b <-> bytes_at (seq_drop S (ms k)) i b)"
			'(!! opsUseNat p (sylc pAddNat (La1i (pSuccNat pZeroNat)) (Lsyl indNatCv anr)) (!! opsUseNat q (sylc pAddNat (Lsyl indNatCv (Lsyl anl anl)) (Lsyl indNatCv (Lsyl anl anr)))
				(Lsyl bwt_dropTwo (iand anl (Lsyl anr anr))))))
		(theorem F bwt_dropDrop ((S class) (k set)) #"finiteNat k -> seq_drop (seq_drop S k) (ms mz) = seq_drop S (ms k)"
			'(!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (bitrd (La1i (bicom (!! seq_dropAt j))) (bitrd (seq_guardIff
				(La1i (Lsyl anl (bi1i (!! seq_dropAt j)))) (La1i (Lsyl anl (bi1i (!! seq_dropAt j)))) (exp (!! bwt_dropIn i b))) (La1i (!! seq_dropAt j)))))))))
		(theorem F bwt_ltIs ((A B class) (bound m set)) #"paLT A B <-> E. m (finiteNat m /\ pAdd (ms A) m = B)" 'biid)
		(theorem F bwt_rest ((K N class) (m set)) #"pNat K /\ (finiteNat m /\ pAdd (ms K) m = N) -> (pNat (ms m) /\ pAdd K (ms m) = N) /\ pAdd K mz = K" (proof (by lia :cert ((#false ((0 1))) #false))))
		(theorem F bwt_dropAt ((S N V class) (k x set)) #"seq_of S N V /\ bytes_at S k x -> seq_drop S k = seq_cons x (seq_drop S (ms k))"
			(lets ((bound '(Lsyl anl (sylc seq_bound anl anr))) (q (λ (p) `(Lsyl ,p ,(up 2)))) (k-nat `(Lsyl indNatCv ,(q `(Lsyl anl ,bound)))) (rest `(Lsyl bwt_rest (iand ,k-nat (Lsyl anr anl)))))
				`(Lmpd (Lsyl (bi1i (!! bwt_ltIs m)) (Lsyl anr ,bound)) (!! opsElim m (exp (!! opsUse z (La1i ,(num 0)) (mEqTrd
					(Lmpd (mpbird (sylc seq_dropIndex (Lsyl bwt_fin anr) (Lsyl bwt_plus0 (iand ,k-nat anr))) ,(q 'anr))
						(Lmpd anr (Lmpd (Lmpd (Lsyl anr (Lsyl anl ,rest)) (Lmpd (Lsyl anl (Lsyl anl ,rest)) (Lmpd ,k-nat (Lsyl seq_dropSeq ,(q 'anl)))))
							(Lsyl seq_split (Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))))))
					(Lsyl seq_consCong (Lsyl bwt_dropDrop ,(q `(Lsyl anl ,bound)))))))))))
		(define (under-ex x lemma) `(Lmpd anl (Lsyl (!! eex ,x (exp (Lsyl ,lemma (iand anr anl)))) anr)))
		(theorem F bwt_nextAt ((S N K X class) (k x set)) #"seq_of S N seq_univ /\ ((k = K /\ x = X) /\ bytes_at S k x) -> seq_drop S K = seq_cons X (seq_drop S (ms K))"
			(lets ((k (pth 'anr 'anl 'anl)) (x (pth 'anr 'anl 'anr)))
				`(mEqTrd (Lsyl congr_seq_drop (iand ,same (opsSym ,k))) (mEqTrd (Lsyl bwt_dropAt (iand anl (Lsyl anr anr)))
					(mEqTrd (Lsyl seq_consCongX ,x) (Lsyl seq_consCong (Lsyl congr_seq_drop (iand ,same (Lsyl Tsuceq ,k)))))))))
		(theorem F bwt_nextX ((S N K X class) (k set) (bound x set)) #"seq_of S N seq_univ /\ E. x ((k = K /\ x = X) /\ bytes_at S k x) -> seq_drop S K = seq_cons X (seq_drop S (ms K))"
			(under-ex 'x 'bwt_nextAt))
		(theorem F bwt_next ((S N K X class)) #"seq_of S N seq_univ /\ w32_hasAt S K X -> seq_drop S K = seq_cons X (seq_drop S (ms K))"
			(with-dummies (x) (under-ex 'k 'bwt_nextX)))
		(theorem F bwt_dropZero ((S N V class)) #"seq_of S N V -> seq_drop S mz = S"
			(lets ((n 'seq_nat) (z '(La1i pZeroNat)) (sum '(Dadd01 seq_nat)))
				`(Lsyl Teqcom (mEqTrd (Lsyl Teqcom (Lmpd ,sum (Lmpd ,n (Lmpd ,z seq_takeDrop))))
					(mEqTrd (La1i (ws_catEq ws_takeZero (Teqcom ws_lenEmpty) mEqId)) (Lsyl ws_appEmptyL (Lmpd ,sum (Lmpd ,n (Lmpd ,z seq_dropSeq)))))))))

		# -- The items
		(def F bwt_from ((bound o x p set) (A (wff o x p)) (S K O P class)) wff #"bws_times o x p A (w32_len (seq_drop S K)) O (seq_drop S K) P")
		(define (times-eq n o x p) `(Lsyl (!! bws_timesC o x p) (iand (iand ,n ,o) (iand ,x ,p))))
		(define (drop-eq s k) `(Lsyl congr_seq_drop (iand ,s ,k)))
		(theorem F bwt_fromC ((bound o x p set) (A (wff o x p)) (S K O P T J Q R class)) #"(S = T /\ K = J) /\ (O = Q /\ P = R) -> (bwt_from o x p A S K O P <-> bwt_from o x p A T J Q R)"
			(let ((d (drop-eq '(Lsyl anl anl) '(Lsyl anr anl)))) (times-eq `(Lsyl ws_lenEq ,d) '(Lsyl anl anr) d '(Lsyl anr anr))))
		(theorem F bwt_end ((bound o x p set) (A (wff o x p)) (S N K P class)) #"(seq_of S N seq_univ /\ K = N) /\ xSet P -> bwt_from o x p A S K P P"
			(let ((d `(mEqTrd ,(drop-eq same '(Lsyl anr anl)) (Lsyl ws_dropAll (Lsyl anl anl)))))
				`(mpbird ,(times-eq `(mEqTrd (Lsyl ws_lenEq ,d) (La1i ws_lenEmpty)) same d same) (Lsyl (!! bws_times0 o x p) anr))))
		(theorem F bwt_vecOf ((S N K class) (m set)) #"(seq_of S N seq_univ /\ pNat K) /\ (finiteNat m /\ pAdd (ms K) m = N) -> w32_vec (seq_drop S (ms K))"
			`(Lsyl w32ex_vecOf (Lmpd (Lsyl anr anr) (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (Lmpd (Lsyl pSuccNat (Lsyl anr anl)) (Lsyl seq_dropSeq (Lsyl anl anl)))))))
		(theorem F bwt_vec ((S N K class)) #"(seq_of S N seq_univ /\ pNat K) /\ paLT K N -> w32_vec (seq_drop S (ms K))"
			'(Lmpd (Lsyl (bi1i (!! bwt_ltIs m)) anr) (!! opsElim m (exp (Lsyl bwt_vecOf (iand (Lsyl anl anl) anr))))))
		(theorem F bwt_more ((G wff) (bound o x p set) (A (wff o x p)) (S N K O X Q P class) (Z wff) (c #"o = O /\ (x = X /\ p = Q) -> (A <-> Z)")
				(hs #"G -> seq_of S N seq_univ") (hk #"G -> pNat K") (hl #"G -> paLT K N") (hx #"G -> w32_hasAt S K X /\ xSet X") (ho #"G -> xSet O") (hq #"G -> xSet Q") (hp #"G -> xSet P")
				(h #"G -> Z") (r #"G -> bwt_from o x p A S (ms K) Q P"))
			#"G -> bwt_from o x p A S K O P"
			(lets ((vec '(Lsyl bwt_vec (iand (iand hs hk) hl))) (x '(Lsyl anr hx)) (d '(Lsyl bwt_next (iand hs (Lsyl anl hx)))))
				`(mpbird ,(times-eq `(mEqTrd (Lsyl ws_lenEq ,d) (Lsyl ws_lenOf (sylc sxd_consSeqU ,x ,vec))) same d same)
					(!! bws_times1 o x p c (Lsyl seq_nat ,vec) ho ,x ,vec hq hp h r))))
		(theorem F pub bwt_all ((bound o x p set) (A (wff o x p)) (S N O P class)) #"seq_of S N seq_univ /\ bwt_from o x p A S mz O P -> bws_times o x p A N O S P"
			(let ((d '(opsSym (Lsyl bwt_dropZero anl)))) `(mpbird ,(times-eq `(mEqTrd (opsSym (Lsyl ws_lenOf anl)) (Lsyl ws_lenEq ,d)) same d same) anr)))))
