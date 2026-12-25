# Certificates of the model's typing rules put together
(define-library (backend wasm proof certs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model wasm wasm32 example cert) F) model/wasm/wasm32/example/cert:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/certs"))
		(import-unit F model/wasm/wasm32/example/cert:F)
		(import-unit F logic/word/lia:F)

		(theorem F bwv_put ((G wff) (bound x set) (A class) (P (wff x)) (s #"G -> xSet A") (h #"G /\ x = A -> P")) #"G -> E. x P"
			'(Lmpd s (!! eximd x (exp h))))
		(theorem F bwv_use ((G Q wff) (bound x set) (A class) (s #"G -> xSet A") (h #"G /\ x = A -> Q")) "G -> Q" '(!! opsUse x s h))
		(theorem F bwv_andIm ((G a b c d wff) (h #"G -> a -> b") (k #"G -> c -> d")) #"G -> a /\ c -> b /\ d"
			'(exp (iand (sylc h anl anrl) (sylc k anl anrr))))
		(theorem F bwv_orIm ((G a b c d wff) (h #"G -> a -> b") (k #"G -> c -> d")) #"G -> a \/ c -> b \/ d" '(sylc orim h k))

		(def F bwv_in ((W H X class) (dummy j set)) wff #"E. j (pNat j /\ paLT j H /\ w32_hasAt W j X)")
		(def F bwv_tab ((M L R W N class) (dummy i j set)) wff #"seq_of W N seq_univ /\ A. i A. j (bytes_at W i j -> w32_rowOk M L R W i j)")
		(def F bwv_has ((M L R X class) (dummy w n set)) wff #"E. w E. n (bwv_tab M L R w n /\ bwv_in w n X)")
		(theorem F pub bwv_priorIn ((W H B C A Z class)) #"w32_prior W H B C A Z <-> bwv_in W H (w32_jdg B C A Z)" 'biid)
		(define F (congr-lemmas F '((bwv_in 3 #t) (bwv_tab 5 #t))))
		(theorem F bwv_setEq ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F bwv_ltEq ((A B C D class)) #"A = B /\ C = D -> (paLT A C <-> paLT B D)" (proof (by congr)))
		(theorem F bwv_addEq ((A B C D class)) #"A = B /\ C = D -> pAdd A C = pAdd B D" (proof (by congr)))
		(theorem F bwv_pairEq ((A B C D class)) #"A = B /\ C = D -> pr A C = pr B D" (proof (by congr)))
		(theorem F bwv_atSet ((S I X class) (bound i x set)) #"E. i E. x (i = I /\ x = X /\ bytes_at S i x) -> xSet X"
			'(!! eex i (!! eex x (Lsyl (!! iex x) (Lsyl anr anl)))))
		(theorem F bwv_hasAtSet ((S I X class)) #"w32_hasAt S I X -> xSet X" '(!! bwv_atSet i x))
		(theorem F bwv_inSetD ((W H X class) (bound j set)) #"E. j (pNat j /\ paLT j H /\ w32_hasAt W j X) -> xSet X" '(!! eex j (Lsyl bwv_hasAtSet anr)))
		(theorem F bwv_inSet ((W H X class)) #"bwv_in W H X -> xSet X" '(!! bwv_inSetD j))
		(theorem F bwv_hasSetD ((M L R X class) (bound w n set)) #"E. w E. n (bwv_tab M L R w n /\ bwv_in w n X) -> xSet X"
			'(!! eex w (!! eex n (Lsyl bwv_inSet anr))))
		(theorem F pub bwv_hasSet ((M L R X class)) #"bwv_has M L R X -> xSet X" '(!! bwv_hasSetD w n))

		# -- A row holds where its premises are

		(def F local bwv_sub ((W H V K class) (dummy x set)) wff #"A. x (bwv_in W H x -> bwv_in V K x)")
		(theorem F bwv_subIs ((W H V K class) (bound x set)) #"bwv_sub W H V K <-> A. x (bwv_in W H x -> bwv_in V K x)" 'biid)
		(theorem F bwv_inX ((W H X Y class)) #"X = Y -> (bwv_in W H X <-> bwv_in W H Y)" (proof (by congr)))
		(theorem F bwv_subIn ((W H V K X class)) #"bwv_sub W H V K -> bwv_in W H X -> bwv_in V K X"
			`(exp (!! opsUse x (Lsyl bwv_inSet anr) (mpbid (Lsyl bwv_inX anr)
				(Lmpd (mpbird (Lsyl bwv_inX anr) (Lsyl anr anl)) (Lsyl (!! eal x) (Lsyl (bi1i (!! bwv_subIs x)) (Lsyl anl anl))))))))
		(theorem F bwv_priorSub ((W H V K B C A Z class)) #"bwv_sub W H V K -> w32_prior W H B C A Z -> w32_prior V K B C A Z" 'bwv_subIn)
		(generate F (λ (env mutation)
			(list (mono-theorem env 'bwv_rowSub '(M L R W H V K J) '(bwv_sub W H V K) '(w32_rowOk M L R W H J) '(w32_rowOk M L R V K J) 'w32_prior 'bwv_priorSub))))

		# -- 1 certificate behind another

		(theorem F bwv_inI ((W H X class) (G wff) (bound j set) (h #"G -> E. j (pNat j /\ paLT j H /\ w32_hasAt W j X)")) "G -> bwv_in W H X" 'h)
		(theorem F bwv_catL ((W N V I X class) (bound i x set)) #"w32_hasAt W I X -> w32_hasAt (bytes_cat W N V) I X"
			'(!! eximi i (!! eximi x (iand anl (Lsyl bytes_catL anr)))))
		(theorem F bwv_ltTo ((J H K class)) #"((pNat J /\ pNat H) /\ pNat K) /\ (paLT J H /\ ~ paLT K H) -> paLT J K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwv_subLeft ((W N V H K class) (bound x j set)) #"(pNat H /\ pNat K) /\ ~ paLT K H -> bwv_sub W H (bytes_cat W N V) K"
			`(Lsyl (bi2i (!! bwv_subIs x)) (!! iald x (!! eximd j (exp (iand
				(iand ,(pth 'anr 'anl 'anl) (Lsyl bwv_ltTo (iand (iand (iand ,(pth 'anr 'anl 'anl) ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anl 'anr)))))
				(Lsyl (!! bwv_catL a b) ,(pth 'anr 'anr))))))))
		(theorem F bwv_ltPast ((N J H class)) #"((pNat N /\ pNat J) /\ pNat H) /\ paLT J H -> paLT (pAdd N J) (pAdd N H)" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_catR ((W N V X J class) (bound i k x set)) #"(pNat N /\ pNat J) /\ w32_hasAt V J X -> w32_hasAt (bytes_cat W N V) (pAdd N J) X"
			`(Lmpd anr (!! opsElim i (!! opsElim x (exp (!! bwv_put k (Lsyl ws_natSet (sylc pAddNat ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)))
				(Lsyl (!! iex x) (iand (iand anr ,(pth 'anl 'anr 'anl 'anr))
					(sylc bytes_catAtR ,(pth 'anl 'anr 'anr) (mEqTrd (Lsyl Taddeq2 ,(pth 'anl 'anr 'anl 'anl)) (opsSym anr)))))))))))
		(theorem F bwv_subRight ((W N V H class) (bound x j k set)) #"pNat N /\ pNat H -> bwv_sub V H (bytes_cat W N V) (pAdd N H)"
			`(Lsyl (bi2i (!! bwv_subIs x)) (!! iald x (!! opsElim j (exp
				(!! bwv_put k (Lsyl ws_natSet (sylc pAddNat ,(pth 'anl 'anl) ,(pth 'anr 'anl 'anl)))
					,(let ((nn (pth 'anl 'anl 'anl)) (nh (pth 'anl 'anl 'anr)) (nj (pth 'anl 'anr 'anl 'anl)))
						`(iand (iand (mpbird (Lsyl bNatCong anr) (sylc pAddNat ,nn ,nj))
								(mpbird (Lsyl word_ltCongL anr) (Lsyl bwv_ltPast (iand (iand (iand ,nn ,nj) ,nh) ,(pth 'anl 'anr 'anl 'anr)))))
							(mpbird ,(rw '((k . anr)) '(w32_hasAt C k x) #f) (Lsyl (!! bwv_catR a b c) (iand (iand ,nn ,nj) ,(pth 'anl 'anr 'anr))))))))))))

		(theorem F bwv_tabRow ((M L R W N class) (bound i j set)) #"bwv_tab M L R W N /\ bytes_at W i j -> w32_rowOk M L R W i j"
			'(Lmpd anr (Lsyl (!! eal j) (Lsyl (!! eal i) (Lsyl anr anl)))))
		(theorem F bwv_tabI ((G wff) (M L R W N class) (bound i j set) (s #"G -> seq_of W N seq_univ") (h #"G /\ bytes_at W i j -> w32_rowOk M L R W i j"))
			"G -> bwv_tab M L R W N" '(iand s (!! iald i (!! ialda j h))))
		(theorem F bwv_tabSeqD ((M L R W N class) (bound i j set)) #"seq_of W N seq_univ /\ A. i A. j (bytes_at W i j -> w32_rowOk M L R W i j) -> seq_of W N seq_univ" 'anl)
		(theorem F bwv_tabSeq ((M L R W N class)) "bwv_tab M L R W N -> seq_of W N seq_univ" '(!! bwv_tabSeqD i j))
		(theorem F bwv_tabNat ((M L R W N class)) "bwv_tab M L R W N -> pNat N" '(Lsyl seq_nat bwv_tabSeq))
		(theorem F bwv_atNat ((M L R W N class) (i j set)) #"bwv_tab M L R W N /\ bytes_at W i j -> pNat i /\ paLT i N"
			(let ((b '(Lsyl anl (sylc seq_bound (Lsyl bwv_tabSeq anl) anr)))) `(iand (word_belowNat ,b) (Lsyl anr ,b))))
		(theorem F bwv_notLt ((A B class)) #"(pNat A /\ pNat B) /\ paLT A B -> ~ paLT B A" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_notLtSame ((A class)) #"pNat A -> ~ paLT A A" (proof (by lia)))
		(theorem F bwv_notLtSum ((A B class)) #"pNat A /\ pNat B -> ~ paLT (pAdd A B) A" (proof (by lia)))
		# rows of W ahead of V keep their numbers
		(theorem F bwv_rowLeft ((M L R W N V class) (bound i j set)) #"bwv_tab M L R W N /\ bytes_at W i j -> w32_rowOk M L R (bytes_cat W N V) i j"
			(let ((n '(Lsyl anl bwv_atNat))) `(sylc bwv_rowSub (Lsyl (!! bwv_subLeft x k) (iand (iand ,n ,n) (Lsyl bwv_notLtSame ,n))) (!! bwv_tabRow i j))))
		(theorem F bwv_rowRight ((M L R W N V K class) (i set) (bound k j set))
			#"((pNat N /\ bwv_tab M L R V K) /\ bytes_at V k j) /\ pAdd N k = i -> w32_rowOk M L R (bytes_cat W N V) i j"
			(let ((at '(Lsyl (iand (Lsyl anr anl) anr) anl)))
				`(mpbird ,(rw '((i . (opsSym anr))) '(w32_rowOk M L R C i j) #f)
					(sylc bwv_rowSub (Lsyl (!! bwv_subRight x y z) (iand ,(pth 'anl 'anl 'anl) (Lsyl anl (Lsyl bwv_atNat ,at)))) (Lsyl (!! bwv_tabRow k j) ,at)))))
		(theorem F bwv_tabCat ((M L R W N V K class)) #"bwv_tab M L R W N /\ bwv_tab M L R V K -> bwv_tab M L R (bytes_cat W N V) (pAdd N K)"
			`(!! bwv_tabI i j (sylc seq_catSeq (Lsyl bwv_tabSeq anl) (Lsyl bwv_tabSeq anr))
				(!! bytes_catCases k anr (Lsyl (!! bwv_rowLeft i j) (iand ,(pth 'anl 'anl 'anl) anr))
					(Lsyl (!! bwv_rowRight k j) (iand (iand (iand (Lsyl bwv_tabNat ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)) ,(pth 'anr 'anl)) ,(pth 'anr 'anr))))))
		(define nN '(Lsyl bwv_tabNat (Lsyl anl anl)))
		(theorem F bwv_rowLast ((M L R W N J class) (i j set) (bound k set))
			#"(bwv_tab M L R W N /\ w32_rowOk M L R W N J) /\ (bytes_at (bytes_one J) k j /\ pAdd N k = i) -> w32_rowOk M L R (bytes_cat W N (bytes_one J)) i j"
			(let* ((one (λ (p) `(Lsyl (bi1i bytes_oneAt) ,p))) (g (λ (p) `(Lsyl ,p anl))) (n (g '(Lsyl bwv_tabNat anl))))
				`(mpbird ,(rw `((i . (mEqTrd (opsSym (Lsyl anr anr)) (mEqTrd (Lsyl Taddeq2 (Lsyl anl ,(one '(Lsyl anl anr)))) (Dadd02 ,n)))) (j . (Lsyl anr ,(one '(Lsyl anl anr))))) '(w32_rowOk M L R C i j) #f)
					(sylc bwv_rowSub (Lsyl (!! bwv_subLeft x y) (iand (iand ,n ,n) (Lsyl bwv_notLtSame ,n))) ,(g 'anr)))))
		(theorem F bwv_tabSnoc ((M L R W N J class)) #"(bwv_tab M L R W N /\ w32_rowOk M L R W N J) /\ xSet J -> bwv_tab M L R (bytes_cat W N (bytes_one J)) (pAdd N u1)"
			`(!! bwv_tabI i j (sylc seq_catSeq (Lsyl bwv_tabSeq (Lsyl anl anl)) (Lsyl w32ex_oneSeq anr))
				(!! bytes_catCases k anr (Lsyl (!! bwv_rowLeft i j) (iand ,(pth 'anl 'anl 'anl 'anl) anr))
					(Lsyl (!! bwv_rowLast k) (iand ,(pth 'anl 'anl 'anl) anr)))))

		# -- What has a certificate

		(theorem F bwv_hasI ((M L R W N X class)) #"bwv_tab M L R W N /\ bwv_in W N X -> bwv_has M L R X"
			(puts '((w (Lsyl ws_seqSet (Lsyl bwv_tabSeq anl))) (n (Lsyl ws_natSet (Lsyl bwv_tabNat anl)))) (λ (lf eqs) (lf '(and (bwv_tab M L R w n) (bwv_in w n X)) 'Lid))))
		(theorem F bwv_ltEnd ((N class)) "pNat N -> paLT (pAdd N mz) (pAdd N u1)" (proof (by lia)))
		(theorem F bwv_inLast ((W N J class)) #"pNat N /\ xSet J -> bwv_in (bytes_cat W N (bytes_one J)) (pAdd N u1) J"
			(let ((sum '(sylc pAddNat anl (La1i pZeroNat))))
				(puts `((j (Lsyl ws_natSet ,sum)))
					(λ (lf eqs) (lf '(and (and (pNat j) (paLT j (pAdd N (u1)))) (w32_hasAt C j J))
						`(iand (iand ,sum (Lsyl bwv_ltEnd anl))
							(Lsyl (!! bwv_catR i k x) (iand (iand anl (La1i pZeroNat)) ,(uses '((y anr)) '(w32_hasAt (bytes_one y) (mz) y) '(w32ex_atZero xSetS))))))))))
		(theorem F bwv_hasLast ((M L R W N J class)) #"(bwv_tab M L R W N /\ w32_rowOk M L R W N J) /\ xSet J -> bwv_has M L R J"
			`(Lsyl bwv_hasI (iand bwv_tabSnoc (Lsyl bwv_inLast (iand ,nN anr)))))
		(theorem F bwv_tab0 ((M L R class)) "bwv_tab M L R mz mz" '(ax_mp tru (!! bwv_tabI i j (La1i seq_emptySeq) (sylc absurd (La1i bytes_emptyAt) anr))))
		(theorem F pub bwv_rule0 ((M L R J class)) #"xSet J /\ w32_rowOk M L R mz mz J -> bwv_has M L R J" '(Lsyl bwv_hasLast (iand (iand (La1i bwv_tab0) anr) anl)))

		(def F local bwv_has3 ((M L R X Y Z class) (dummy w n set)) wff #"E. w E. n (bwv_tab M L R w n /\ ((bwv_in w n X /\ bwv_in w n Y) /\ bwv_in w n Z))")
		(theorem F bwv_has3Of ((M L R X class) (bound w n set)) "bwv_has M L R X -> bwv_has3 M L R X X X"
			'(!! eximi w (!! eximi n (iand anl (Lsyl (iand (iand Lid Lid) Lid) anr)))))
		(define left '(Lsyl (!! bwv_subLeft x y) (iand (iand (Lsyl bwv_tabNat (Lsyl anl anl)) (sylc pAddNat (Lsyl bwv_tabNat (Lsyl anl anl)) (Lsyl bwv_tabNat (Lsyl anl anr))))
			(Lsyl bwv_notLtSum (iand (Lsyl bwv_tabNat (Lsyl anl anl)) (Lsyl bwv_tabNat (Lsyl anl anr)))))))
		(define right '(Lsyl (!! bwv_subRight x y z) (iand (Lsyl bwv_tabNat (Lsyl anl anl)) (Lsyl bwv_tabNat (Lsyl anl anr)))))
		(define tabs '(Lsyl bwv_tabCat (iand (Lsyl anl anl) (Lsyl anl anr))))
		(theorem F bwv_join ((M L R X Y Z T W N V K class))
			#"(bwv_tab M L R W N /\ ((bwv_in W N X /\ bwv_in W N Y) /\ bwv_in W N Z)) /\ (bwv_tab M L R V K /\ bwv_in V K T) -> bwv_has3 M L R Y Z T"
			(puts `((w (Lsyl ws_seqSet (Lsyl bwv_tabSeq ,tabs))) (n (Lsyl ws_natSet (Lsyl bwv_tabNat ,tabs))))
				(λ (lf eqs) (lf '(and (bwv_tab M L R w n) (and (and (bwv_in w n Y) (bwv_in w n Z)) (bwv_in w n T)))
					`(iand ,tabs (iand (iand (sylc bwv_subIn ,left ,(pth 'anl 'anr 'anl 'anr)) (sylc bwv_subIn ,left ,(pth 'anl 'anr 'anr))) (sylc bwv_subIn ,right (Lsyl anr anr))))))))
		(theorem F bwv_has3Next ((M L R X Y Z T class) (bound w n v k set)) "bwv_has3 M L R X Y Z -> bwv_has M L R T -> bwv_has3 M L R Y Z T"
			'(!! eex w (!! eex n (!! opsElim v (!! opsElim k (exp bwv_join))))))
		(theorem F pub bwv_rule ((G wff) (M L R X Y Z J class) (bound w n set) (s #"G -> xSet J")
				(x #"G -> bwv_has M L R X") (y #"G -> bwv_has M L R Y") (z #"G -> bwv_has M L R Z")
				(r #"G /\ ((bwv_in w n X /\ bwv_in w n Y) /\ bwv_in w n Z) -> w32_rowOk M L R w n J")) #"G -> bwv_has M L R J"
			`(Lmpd (sylc (!! bwv_has3Next a b c d) (sylc (!! bwv_has3Next a b c d) (Lsyl (!! bwv_has3Of a b) x) y) z)
				(!! opsElim w (!! opsElim n (exp (Lsyl bwv_hasLast (iand (iand ,(pth 'anr 'anl) (Lsyl r (iand anl (Lsyl anr anr)))) (Lsyl s anl))))))))
		(theorem F pub bwv_hasRows ((M L R X class) (bound w i j set)) #"bwv_has M L R X -> E. w ((w32_vec w /\ E. i w32_hasAt w i X) /\ A. i A. j (bytes_at w i j -> w32_rowOk M L R w i j))"
			`(!! eximi w (!! eex n (iand (iand (Lsyl w32ex_vecOf (Lsyl bwv_tabSeq anl)) (Lsyl (!! eximi i anr) anr)) (Lsyl anr anl)))))
))
