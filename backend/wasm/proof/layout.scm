# The words that the backend gives to blocks
(define-library (backend wasm proof layout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic word lia)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx lib context) tr sym)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend wasm proof names) F) backend/wasm/proof/names:)
		(prefix (only (backend wasm proof moves) F) backend/wasm/proof/moves:)
		(prefix (only (backend object proof layouts) F) backend/object/proof/layouts:)
		(prefix (only (backend amd64-baseline proof lofset) F) backend/amd64-baseline/proof/lofset:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/layout"))
		(import-unit F backend/wasm/proof/names:F)
		(import-unit F backend/wasm/proof/moves:F)
		(import-unit F backend/object/proof/layouts:F)
		(import-unit F backend/amd64-baseline/proof/lofset:F)
		(define (s . xs) (string-concatenate xs))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define list-of '(Lsyl anl bwd_imageLen))

		# -- The entries

		(define (entry b w) (s "(E. k pr " b " k e. sxd_prog P) /\\ " w " = pAdd wb_3 " b))
		(theorem F bwd_wordsIs ((P class) (b w set) (bound k set)) (s "pr b w e. bwd_words P <-> " (entry "b" "w"))
			(named '(ax_mp (relationAt (exp (Lsyl bwd_wordsC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))) (ax_mp (bicom xEdge) bitr))))
		(theorem F bwd_posOf ((P class) (bound i v set)) #"obl_lay P -> pr i v e. sxd_prog P -> pNat i /\ paLT i (natv (list_len P))"
			(named `(Lsyl (!! eal v) (Lsyl (!! eal i) ,(pth 'anl 'anl)))))
		(theorem F bwd_posOne ((P class) (bound i v w set)) "obl_lay P -> pr i v e. sxd_prog P -> pr i w e. sxd_prog P -> v = w"
			(named `(Lsyl (!! eal w) (Lsyl (!! eal v) (Lsyl (!! eal i) ,(pth 'anl 'anr))))))
		(theorem F bwd_blockWord ((P class) (bound b w k set))
			#"sx_isList sxt_BBlock P /\ pr b w e. bwd_words P -> w = pAdd wb_3 b /\ (pNat b /\ paLT b (natv (list_len P)))"
			(let ((entry '(Lsyl (bi1i (!! bwd_wordsIs k)) anr)))
				`(iand (Lsyl anr ,entry) (Lmpd (Lsyl anl ,entry) (!! opsElim k (exp (Lmpd anr (Lsyl (!! bwd_posOf b k) (Lsyl obl_layAll ,(pth 'anl 'anl))))))))))
		(define (word-at b w list pair) `(Lsyl (!! bwd_blockWord ,b ,w k1) (iand ,list ,pair)))

		# -- Their numbers

		(define most (foldr (λ (_ acc) (s "Tb1 (" acc ")")) "u1" (iota 0 1 19)))
		(theorem F bwd_lowWord ((I N class)) (s #"(pNat I /\ (pNat N /\ paLT I N)) /\ paLT (ms (ms N)) (" most ") -> paLT (pAdd wb_3 I) u100000") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwd_lowWide ((A class)) "pNat A -> paLT A u100000 -> paLT A u10000000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_wordNz ((I class)) "pNat I -> ~ pAdd wb_3 I = mz" (proof (by lia)))
		(theorem F bwd_wordInj ((I J class)) #"(pNat I /\ pNat J) /\ pAdd wb_3 I = pAdd wb_3 J -> I = J" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_ltC ((A B N class)) "A = B -> (paLT A N <-> paLT B N)" (proof (by congr)))
		(theorem F bwd_fewBlocks ((M P F class)) (s "bwd_ofImage M P F -> paLT (ms (ms (natv (list_len P)))) (" most ")")
			(lets ((n '(Lsyl anl bwd_funcsLen)) (valid '(Lsyl bwv_checked (iand (Lsyl anl bwd_imageTyped) (Lsyl anr bwd_imageOk)))))
				(named `(mpbid (Lsyl bwd_ltC ,(tr '(Lsyl natvEq (Lsyl anr bwd_funcsLen)) `(Lsyl sxa_incV (Lsyl nat_incTy ,n)) `(Lsyl Tsuceq (Lsyl sxa_incV ,n))))
					(Lsyl (bwv_ltOf ,(sxb-isnat 1048575) (ax_mp tru ,(sxb-natv 1048575)))
						(iand (sylc list_lenTy ,(pth 'bwd_imageTyped 'anl 'anr) (La1i sxt_WFuncSized)) ,(pth valid 'anr 'anr 'anr 'anl)))))))
		(theorem F bwd_wordNum ((M P F class) (b set)) #"bwd_ofImage M P F /\ (pNat b /\ paLT b (natv (list_len P))) -> pNat (pAdd wb_3 b) /\ paLT (pAdd wb_3 b) u100000"
			`(iand (sylc pAddNat (La1i ,(lia-nat 3)) ,(pth 'anr 'anl))
				(Lsyl bwd_lowWord (iand (iand ,(pth 'anr 'anl) (iand (Lsyl natvNat (Lsyl (Lsyl anl bwd_funcsLen) anl)) ,(pth 'anr 'anr))) (Lsyl bwd_fewBlocks anl)))))

		# -- The layout

		(theorem F bwd_pairAt ((A V W S class)) "V = W -> (pr A V e. S <-> pr A W e. S)" (proof (by congr)))
		(theorem F bwd_someBlock ((P class) (b d set) (bound k set)) "pr b d e. sxd_prog P -> E. k pr b k e. sxd_prog P"
			'(!! xPut k xSetS (mpbird (Lsyl bwd_pairAt anr) anl)))
		(theorem F bwd_layTotal ((M P F class) (bound b d w set))
			#"bwd_ofImage M P F /\ pr b d e. sxd_prog P -> E. w (pr b w e. bwd_words P /\ word_below word_mod64 w)"
			(lets ((place `(Lmpd anr (Lsyl (!! bwd_posOf b d) (Lsyl obl_layAll (Lsyl ,list-of anl))))) (num `(Lsyl bwd_wordNum (iand anl ,place)))
					(nat `(mpbird (Lsyl abp_natC anr) (Lsyl (Lsyl anl ,num) anl))))
				(named `(!! bwd_putD w (Lsyl ws_natSet (Lsyl anl ,num)) (iand (Lsyl (bi2i (!! bwd_wordsIs k1)) (iand (Lsyl (!! bwd_someBlock k1) ,(pth 'anl 'anr)) anr))
					(iand (Lsyl (!! obl_layFin n1) ,nat) (mpbird (Lsyl bwd_ltC anr) (Lsyl (sylc bwd_lowWide anl anr) (Lsyl ,num anl)))))))))
		(theorem F bwd_layOne ((P class) (bound b c d e w set))
			#"((sx_isList sxt_BBlock P /\ (pr b w e. bwd_words P /\ pr c w e. bwd_words P)) /\ pr b d e. sxd_prog P) /\ pr c e e. sxd_prog P -> d = e"
			(lets ((word (λ (b side) (word-at b 'w (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr side)))) (first (word 'b 'anl)) (second (word 'c 'anr))
					(is `(Lsyl bwd_wordInj (iand (iand ,(pth first 'anr 'anl) ,(pth second 'anr 'anl)) ,(tr (sym `(Lsyl anl ,first)) `(Lsyl anl ,second))))))
				(named `(Lmpd (mpbird (Lsyl bwd_pairIn ,is) anr) (Lmpd ,(pth 'anl 'anr) (Lsyl (!! bwd_posOne b d e) (Lsyl obl_layAll ,(pth 'anl 'anl 'anl))))))))
		(theorem F bwd_layIs ((M P F class)) "bwd_ofImage M P F -> yb_layout (sxd_prog P) (bwd_words P)"
			(let ((word (λ (w pair) `(Lsyl anl ,(word-at 'b1 w `(Lsyl ,list-of ,(up 2)) pair)))))
				(named `(iand (iand
					(!! iald b1 (!! iald d1 (exp (!! bwd_layTotal b1 d1 w1))))
					(!! iald b1 (!! iald c1 (!! iald d1 (exp (exp ,(tr (word 'c1 'anlr) (sym (word 'd1 'anr)))))))))
					(!! iald b1 (!! iald c1 (!! iald w1 (!! iald d1 (!! iald e1 (exp (exp (exp (exp (Lsyl (!! bwd_layOne b1 c1 d1 e1 w1)
						(iand (iand (iand (Lsyl ,list-of ,(up 4)) (iand ,(at 4 1) ,(at 4 2))) ,(at 4 3)) ,(at 4 4))))))))))))))))
		(theorem F bwd_layLow ((M P F class)) "bwd_ofImage M P F -> yb_low u100000 (bwd_words P)"
			(let ((word (word-at 'b1 'w1 `(Lsyl ,list-of anl) 'anr)))
				(named `(!! iald b1 (!! iald w1 (exp (iand (mtbird (Lsyl Teqeq1 (Lsyl anl ,word)) (Lsyl bwd_wordNz ,(pth word 'anr 'anl)))
					(mpbird (Lsyl bwd_ltC (Lsyl anl ,word)) (Lsyl anr (Lsyl bwd_wordNum (iand anl (Lsyl anr ,word))))))))))))

		# -- It is a set, with 1 entry for each element of the program

		(theorem F bwd_wordsBit ((P class) (z set) (bound a b k set)) (s #"z ec. bwd_words P <-> E. a E. b (zOp a b z /\ (" (entry "a" "b") "))") '(!! relationBit a b))
		(theorem F bwd_wordsPair ((P class) (z set) (bound a b k set)) "z ec. bwd_words P -> E. a E. b z = pr a b"
			'(Lsyl (!! eximi a (!! eximi b (Lsyl (bi1i xOp) anl))) (bi1i (!! bwd_wordsBit a b k))))
		(theorem F bwd_wordsDom ((P class) (i w set) (bound k h set)) #"sx_isList sxt_BBlock P /\ pr i w e. bwd_words P -> E. h pr i h e. sxd_elems P"
			`(Lmpd (Lsyl anl (Lsyl (bi1i (!! bwd_wordsIs k)) anr)) (!! opsElim k (exp (Lsyl (!! eximi h anl) (Lmpd anr (Lsyl (!! abs_progEl h) ,(pth 'anl 'anl))))))))
		(theorem F bwd_wordsFrom ((P class) (m set) (bound z y a b i h k g x set))
			(s #"sx_isList sxt_BBlock P /\ m = sxd_elems P -> A. z (z ec. bwd_words P -> E. y (y es. m /\ E. i E. h E. k (y = pr i h /\ (z = pr i k /\ pr i k e. bwd_words P))))")
			(let ((in '(Lsyl (!! abj_classIn x) (Lsyl anr anl))))
				`(!! iald z (exp (Lmpd (Lsyl (!! bwd_wordsPair a b k) anr) (!! opsElim a (!! opsElim b (exp
					(Lmpd (Lsyl (!! bwd_wordsDom k g) (iand ,(pth 'anl 'anl 'anl) (mpbid (Lsyl abj_entryCg anr) ,in))) (!! opsElim g (exp
						(Lmpd (Lsyl (bi1i (!! df_clel y)) anr) (!! eximd y (exp (iand
							(mpbird (syl5bb (bicom mMember) (Lsyl bCEval (Lsyl anr ,(up 4)))) (Lsyl anr anr))
							(!! xPut i xSetS (!! xPut h xSetS (!! xPut k xSetS (mpbird (Lsyl abj_fromCg (iand (iand (iand ,same ,same) ,(at 3 1)) (iand ,(at 3 2) ,(at 3 3))))
								(Lsyl (iand (Lsyl anl anr) (iand ,(pth 'anl 'anl 'anr) (mpbid (Lsyl abj_entryCg ,(pth 'anl 'anl 'anr)) (Lsyl ,in ,(up 2))))) ,(up 3)))))))))))))))))))))
		(theorem F bwd_wordsSet ((M P F class)) "bwd_ofImage M P F -> ws_isSet (bwd_words P)"
			(named `(!! opsUse m1 (La1i abs_hsEl) (Lmpd (Lsyl (!! bwd_wordsFrom z1 y1 a1 b1 i1 h1 k1 g1 x1) (iand (Lsyl ,list-of anl) anr))
				(Lmpd (!! iald y1 (Lsyl (!! abj_imgMost x1 z1 v1 i1 h1 k1 i2 h2 k2 b1 c1 d1) (Lsyl bwd_layIs anl))) (La1i (!! abs_hsRep x1 y1 z1 t1)))))))
		(theorem F pub bwd_layout ((M P F class)) #"bwd_ofImage M P F -> (yb_layout (sxd_prog P) (bwd_words P) /\ yb_low u100000 (bwd_words P)) /\ ws_isSet (bwd_words P)"
			'(iand (iand bwd_layIs bwd_layLow) bwd_wordsSet))
	))
