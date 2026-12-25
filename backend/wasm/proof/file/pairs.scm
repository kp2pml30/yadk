# The functions of a file from their types and their codes, which are in different sections
(define-library (backend wasm proof file pairs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at num pth)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof nums) F) backend/wasm/proof/nums:)
		(prefix (only (backend wasm proof file tails) F) backend/wasm/proof/file/tails:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/file/pairs"))
		(import-unit F backend/wasm/proof/file/tails:F)
		(import-unit F backend/wasm/proof/nums:F)
		(def F bwg_at ((T C I F class) (dummy t l c set)) wff #"E. t E. l E. c ((w32_hasAt T I t /\ w32_hasAt C I (pr l c)) /\ F = w32_defined t l c)")
		(theorem F bwg_atIs ((T C I F class) (bound t l c set)) #"bwg_at T C I F <-> E. t E. l E. c ((w32_hasAt T I t /\ w32_hasAt C I (pr l c)) /\ F = w32_defined t l c)" 'biid)
		(define F (congr-lemmas F '((bwg_at 4 #t))))
		(define each "A. i A. f (bytes_at B i f -> bwg_at T C i f)")
		(def F bwg_is ((T C B class) (dummy i f set)) wff each)
		(theorem F bwg_isIs ((T C B class) (bound i f set)) (string-append "bwg_is T C B <-> " each) 'biid)
		(theorem F pub bwg_nil () "bwg_is mz mz mz" '(mpbir (!! bwg_isIs i f) (!! ax_gen i (!! ax_gen f (ax_mp bytes_emptyAt absurd)))))
		(theorem F bwg_first ((A L D T C I class)) #"((xSet A /\ (xSet L /\ xSet D)) /\ (w32_vec T /\ w32_vec C)) /\ I = mz -> bwg_at (seq_cons A T) (seq_cons (pr L D) C) I (w32_defined A L D)"
			(lets ((a (pth 'anl 'anl 'anl)) (l (pth 'anl 'anl 'anr 'anl)) (d (pth 'anl 'anl 'anr 'anr)) (t (pth 'anl 'anr 'anl)) (c (pth 'anl 'anr 'anr))
					(at-0 (λ (x v) `(mpbird ,(rw '((i . anr)) '(w32_hasAt V i V) #f) (Lsyl bwv_hasHead (iand ,x ,v))))))
				`(Lsyl (bi2i (!! bwg_atIs t l c)) ,(puts `((t ,a) (l ,l) (c ,d)) (λ (lf eqs)
					(lf '(and (and (w32_hasAt V V t) (w32_hasAt V V (pr l c))) (= V (w32_defined t l c)))
						`(iand (iand ,(at-0 a t) ,(at-0 `(sylc xSetPair ,l ,d) c)) ,same)))))))
		(theorem F bwg_next ((X Y T C J F class)) #"((xSet X /\ w32_vec T) /\ (xSet Y /\ w32_vec C)) /\ bwg_at T C J F -> bwg_at (seq_cons X T) (seq_cons Y C) (ms J) F"
			`(Lsyl (bi2i (!! bwg_atIs t l c)) (Lmpd (Lsyl (bi1i (!! bwg_atIs t l c)) anr) (!! eximd t (!! eximd l (!! eximd c (exp (iand
				(iand (Lsyl bwv_hasNext (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl))) (Lsyl bwv_hasNext (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl 'anr)))) (Lsyl anr anr)))))))))
		(define at-of '(w32_hasAt V V V))
		(theorem F bwg_isAt ((T C B class) (i f set)) #"bwg_is T C B /\ bytes_at B i f -> bwg_at T C i f"
			`(Lmpd anr (sylc (!! bwv_spec h (imeqd (Lsyl bwv_edge (iand ,same (iand ,same Lid))) (Lsyl congr_bwg_at (iand ,same (iand ,same (iand ,same Lid)))))) (La1i xSetS)
				(sylc (!! bwv_spec j (!! aleqd h (imeqd (Lsyl bwv_edge (iand ,same (iand Lid ,same))) (Lsyl congr_bwg_at (iand ,same (iand ,same (iand Lid ,same))))))) (La1i xSetS)
					(Lsyl (bi1i (!! bwg_isIs j h)) anl)))))
		(define ctx #"((xSet A /\ (xSet L /\ xSet D)) /\ (w32_vec T /\ (w32_vec C /\ w32_vec B)))")
		(theorem F bwg_defSet ((A L D class)) #"xSet A /\ (xSet L /\ xSet D) -> xSet (w32_defined A L D)"
			(uses '((a anl) (l (Lsyl anl anr)) (d (Lsyl anr anr))) '(xSet (w32_defined a l d)) `(xSetP ,(num 1) (xSetP xSetS (xSetP xSetS xSetS)))))
		(theorem F bwg_consAt ((A L D T C B class) (i f set) (bound j set))
			(string-append "(" ctx #" /\ bwg_is T C B) /\ bytes_at (seq_cons (w32_defined A L D) B) i f -> bwg_at (seq_cons A T) (seq_cons (pr L D) C) i f")
			(lets ((c (pth 'anl 'anl)) (sets `(Lsyl anl ,c)) (vecs `(Lsyl anr ,c)) (pair `(sylc xSetPair (Lsyl ,(pth 'anr 'anl) ,sets) (Lsyl ,(pth 'anr 'anr) ,sets)))
					(to (λ (i f) `(Lsyl congr_bwg_at (iand ,same (iand ,same (iand ,i ,f)))))))
				`(Lmpd (Lsyl (!! bwv_consBack j) (iand (iand (Lsyl bwg_defSet ,sets) (Lsyl ,(pth 'anr 'anr) ,vecs)) anr)) (eord
					(exp (mpbird ,(to same '(Lsyl anr anr)) (Lsyl bwg_first (iand (Lsyl (iand anl (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anl))) (Lsyl ,c anl)) (Lsyl anl anr)))))
					(!! opsElim j (exp (mpbird ,(to '(Lsyl anl anr) same) (Lsyl bwg_next (iand
						(Lsyl (iand (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl)) (iand (sylc xSetPair ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anr 'anr)) ,(pth 'anr 'anr 'anl))) (Lsyl ,c anl))
						(Lsyl bwg_isAt (iand (Lsyl (Lsyl anr anl) anl) (Lsyl anr anr))))))))))))
		(theorem F pub bwg_cons ((A L D T C B class)) (string-append ctx #" /\ bwg_is T C B -> bwg_is (seq_cons A T) (seq_cons (pr L D) C) (seq_cons (w32_defined A L D) B)")
			'(Lsyl (bi2i (!! bwg_isIs i f)) (!! iald i (!! iald f (exp (!! bwg_consAt j))))))

		# -- The same entry gives the same function
		(theorem F bwg_oneOf ((T C class) (i f g t l c s m d set))
			#"((w32_vec T /\ w32_vec C) /\ ((w32_hasAt T i t /\ w32_hasAt C i (pr l c)) /\ f = w32_defined t l c)) /\ ((w32_hasAt T i s /\ w32_hasAt C i (pr m d)) /\ g = w32_defined s m d) -> f = g"
			(lets ((x (pth 'anl 'anr)) (y 'anr) (one (λ (v p) `(Lsyl bwd_hasOne (iand (Lsyl ,v ,(pth 'anl 'anl)) (iand (Lsyl ,(pth 'anl p) ,x) (Lsyl ,(pth 'anl p) ,y))))))
					(q `(xInjD xSetS xSetS xSetS xSetS ,(one 'anr 'anr))))
				`(mEqTrd (Lsyl anr ,x) (mEqTrd (Lsyl congr_w32_defined (iand ,(one 'anl 'anl) ,q)) (opsSym (Lsyl anr ,y))))))
		(define (elim at p) `(Lmpd (Lsyl (bi1i (!! bwg_atIs ,@at)) anr) ,(foldr (λ (x p) `(!! opsElim ,x ,p)) p at)))
		(theorem F bwg_oneIn ((T C class) (i f g t l c set))
			#"((w32_vec T /\ w32_vec C) /\ ((w32_hasAt T i t /\ w32_hasAt C i (pr l c)) /\ f = w32_defined t l c)) /\ bwg_at T C i g -> f = g"
			(elim '(s m d) '(exp (Lsyl bwg_oneOf (iand (Lsyl anl anl) anr)))))
		(theorem F bwg_one ((T C class) (i f g set)) #"((w32_vec T /\ w32_vec C) /\ bwg_at T C i g) /\ bwg_at T C i f -> f = g"
			(elim '(t l c) `(exp (Lsyl bwg_oneIn (iand (iand ,(pth 'anl 'anl 'anl) anr) ,(pth 'anl 'anl 'anr))))))
		(theorem F bwg_funcsAt ((T C class) (i f set)) #"bytes_at (wb_funcs T C) i f <-> bwg_at T C i f"
			(with-dummies (t l c) `(!! relationAt x y (exp (Lsyl congr_bwg_at (iand ,same (iand ,same (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))))
		(theorem F bwg_funcsRel ((T C class)) "sxb_rel (wb_funcs T C)" (with-dummies (t l c) '(!! sxb_graphRel x y)))
		(theorem F bwg_below ((S N X class) (i set)) #"seq_of S N seq_univ /\ w32_hasAt S i X -> word_below N i"
			`(Lmpd (Lsyl (bi1i (!! bwv_hasIs j x)) anr) (!! opsElim j (!! opsElim x (exp
				(Lsyl anl (sylc seq_bound (Lsyl anl anl) (mpbid (Lsyl bwv_edge (iand ,same (iand ,(pth 'anr 'anl 'anl) ,same))) (Lsyl anr anr)))))))))
		(theorem F bwg_belowAt ((T C N class) (i f set)) #"seq_of T N seq_univ /\ bwg_at T C i f -> word_below N i"
			(elim '(t l c) `(exp (Lsyl bwg_below (iand (Lsyl anl anl) ,(pth 'anr 'anl 'anl))))))
		(define seqs #"(seq_of T N seq_univ /\ (seq_of C N seq_univ /\ seq_of B N seq_univ))")
		(theorem F bwg_back ((T C B N class) (i f set)) (string-append "(" seqs #" /\ bwg_is T C B) /\ bwg_at T C i f -> bytes_at B i f")
			(let ((s (pth 'anl 'anl)))
				`(Lmpd (sylc (!! seq_total g) (Lsyl ,(pth 'anr 'anr) ,s) (Lsyl bwg_belowAt (iand (Lsyl anl ,s) anr))) (!! opsElim g (exp
					(mpbird (Lsyl bwv_edge (iand ,same (iand ,same (Lsyl bwg_one (iand (iand (Lsyl (iand (Lsyl w32ex_vecOf anl) (Lsyl w32ex_vecOf ,(pth 'anr 'anl))) (Lsyl ,s anl))
						(Lsyl bwg_isAt (iand (Lsyl ,(pth 'anl 'anr) anl) anr))) (Lsyl anr anl)))))) anr))))))
		(theorem F pub bwg_funcs ((T C B N class)) (string-append seqs #" /\ bwg_is T C B -> wb_funcs T C = B")
			`(sxn_syl3 (!! sxb_relExt i f) (La1i bwg_funcsRel) (Lsyl sxb_seqRel ,(pth 'anl 'anr 'anr)) (!! iald i (!! iald f
				(bitrd (La1i bwg_funcsAt) (ibida bwg_back (Lsyl bwg_isAt (iand (Lsyl anr anl) anr))))))))))
