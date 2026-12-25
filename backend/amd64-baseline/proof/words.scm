# The words of the blocks: each block has 1 word, blocks of 1 word are the same, and no word is 0 or reaches the memory
(define-library (backend amd64-baseline proof words)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (backend amd64-bootstrap proof layout) elf-code-end)
		(only (backend amd64-bootstrap proof sx lits) add nat lt)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof lay) F) backend/amd64-baseline/proof/lay:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/words"))
		(import-unit F backend/amd64-baseline/proof/lay:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define (set-of ty) `(Lsyl sx_indSet ,ty))
		(define (num n) `(Lsyl natvNat ,n))
		(define (s . xs) (fold string-append "" xs))
		(define (sx n) (if (= n 0) "sx_Z" (s (if (even? n) "(sx_B0 " "(sx_B1 ") (sx (quotient n 2)) ")")))
		(define (tb n) (if (= n 0) "mz" (s (if (even? n) "(Tb0 " "(Tb1 ") (tb (quotient n 2)) ")")))
		(define base #x4000BA)
		(define base-t `(La1i ,(sxb-isnat base)))
		(define zero-t '(La1i sx_isNat_Z))
		(define no-t '(La1i sx_isLabels_noLabel))

		# -- The number that the labels hold as 4 octets

		(theorem F abg_octetV ((A X class)) #"sx_isNat A /\ sx_isNat X -> natv (bl_octet A X) = pAdd (natv A) (pMul u100 (natv X))"
			(let ((k `(La1i ,(sxb-isnat 256))))
				(tr `(sylc sxa_addV anl (sylc nat_mulTy ,k anr)) `(Lsyl Taddeq2 ,(tr `(sylc sxa_mulV ,k anr) `(sylc pMulEq ,(sxb-natv 256) ,same))))))
		(theorem F abg_octets ((A B C D class)) #"((pNat A /\ pNat B) /\ pNat C) /\ pNat D -> pAdd A (pMul u100 (pAdd B (pMul u100 (pAdd C (pMul u100 D))))) = pAdd (pAdd A (pMul u100 B)) (pMul u10000 (pAdd C (pMul u100 D)))"
			(proof (by lia)))
		(theorem F abg_addressV ((Q class))
			#"sx_isQuad Q -> natv (bl_address Q) = pAdd (pAdd (natv (sx_arg1 Q)) (pMul u100 (natv (sx_arg2 Q)))) (pMul u10000 (pAdd (natv (sx_arg3 Q)) (pMul u100 (natv (sx_arg4 Q)))))"
			(let* ((parts '(Lsyl anr sx_isQuadInv)) (a (fst parts)) (b (fst (snd parts))) (c (fst (snd (snd parts)))) (d (snd (snd (snd parts))))
					(cd `(sylc bl_octetTy ,c ,d)) (bcd `(sylc bl_octetTy ,b ,cd)) (then (λ (p) `(Lsyl Taddeq2 (sylc pMulEq ,same ,p)))))
				(tr `(Lsyl abg_octetV (iand ,a ,bcd)) (then `(Lsyl abg_octetV (iand ,b ,cd))) (then (then `(Lsyl abg_octetV (iand ,c ,d))))
					`(Lsyl abg_octets (iand (iand (iand ,(num a) ,(num b)) ,(num c)) ,(num d))))))
		(theorem F abg_octetsCg ((A B C D E G H J class))
			(s #"(A = E /\ B = G) /\ (C = H /\ D = J) -> pAdd (pAdd (natv A) (pMul u100 (natv B))) (pMul u10000 (pAdd (natv C) (pMul u100 (natv D)))) = "
				"pAdd (pAdd (natv E) (pMul u100 (natv G))) (pMul u10000 (pAdd (natv H) (pMul u100 (natv J))))") '(:steps (by congr)))
		(theorem F pub abg_addressIs ((N class)) #"sx_isNat N /\ paLT (natv N) u100000000 -> natv (bl_address (ab_quad N)) = natv N"
			(tr '(Lsyl abg_addressV (Lsyl ab_quadTy anl)) '(La1i (ax_mp (iani (iani sx_arg1Node sx_arg2Node) (iani sx_arg3Node sx_arg4Node)) abg_octetsCg)) '(imp abs_quadV)))

		# -- The labels and the end of a program, and what the layout says of all its blocks

		(define (laid b) (s "(bl_lay (bl_all_sizes " b ") sx_Z " (sx base) " sx_noLabel)"))
		(def F abg_labels ((B class)) class (s "sx_arg2 " (laid "B")))
		(def F abg_end ((B class)) class (s "sx_arg1 " (laid "B")))
		(def F abg_small ((B class)) wff #"sx_isList sxt_BBlock B /\ paLT (natv (abg_end B)) elf_codeEnd")
		(define start `(iand ,zero-t (iand ,base-t ,no-t)))
		(theorem F pub abg_laidTy ((B class)) #"sx_isList sxt_BBlock B -> sx_isNat (abg_end B) /\ sx_isLabels (abg_labels B)"
			`(Lsyl anr (Lsyl sx_isLaidInv ,(mp* 'bl_layTy '(Lsyl bl_all_sizesTy Lid) zero-t base-t no-t))))
		(theorem F abg_lbCg ((A B class)) #"A = B -> (abs_lb A <-> abs_lb B)" '(:steps (by congr)))
		(theorem F pub abg_whole ((B L class))
			(s #"sx_isList sxt_BBlock B /\ sx_isLabels L -> abs_lb (abg_labels B) /\ (natv (abg_end B) = pAdd (natv " (sx base) ") (natv (list_len (bl_blocks B (bl_all_sizes B) L " (sx base) #"))) /\ "
				"(abs_lb L -> sx_isList abs_byte (bl_blocks B (bl_all_sizes B) L " (sx base) ")))")
			(let* ((w (λ steps (apply pth (cons 'anr steps)))) (sets (λ (lemma . sets) (apply mp* (append (list lemma nil-t) sets)))) (none '(Lsyl (ax_mp sxt_BBlockSized abg_appNil) (Lsyl anl anl))) (no-sizes '(La1i (ax_mp sx_isList_Nil abg_allNil)))
					(q (w 'anl 'anr 'anl)) (y (w 'anr 'anr 'anl 'anl))
					(all (tr (mp* 'bl_layEq (sym `(Lsyl bl_all_sizesEq ,none)) same same same) (w 'anr 'anr 'anr 'anl) (mp* 'bl_layEq no-sizes same same same)
						(sets 'abg_layNil (set-of (w 'anl 'anl 'anl)) (set-of q) (set-of (w 'anr 'anl 'anl 'anl)))))
					(code (tr (mp* 'bl_blocksEq (sym none) (sym `(Lsyl bl_all_sizesEq ,none)) same same) (w 'anr 'anr 'anr 'anr)
						`(sylc list_appendEq ,same ,(sets 'abg_blocksNil '(La1i (ax_mp sx_Nil_set bl_all_sizesSet)) (set-of '(Lsyl anr anl)) (set-of q))) `(Lsyl (ax_mp sxt_NatSized abg_appNil) ,y))))
				`(Lmpd (Lsyl abg_walk (iand (iand (iand ,nil-t anr) anl) ,start)) (!! abs_lfExl s (exp (iand
					(mpbird (Lsyl abg_lbCg ,(tr `(Lsyl sxx_arg2Eq ,all) '(La1i sx_arg2Node))) (Lmpd (La1i abs_lbNo) ,(w 'anr 'anl 'anl 'anr)))
					(iand ,(tr `(Lsyl natvEq ,(tr `(Lsyl sxx_arg1Eq ,all) '(La1i sx_arg1Node))) (w 'anl 'anr 'anr) (sym `(Lsyl Taddeq2 (Lsyl natvEq (Lsyl list_lenEq ,code)))))
						(exp (mpbird (Lsyl sx_indCong (Lsyl ,code anl)) (Lmpd anr (Lsyl ,(w 'anr 'anr 'anl 'anr) anl)))))))))))

		# -- 1 block: its number M, its address Q

		(def F local abg_site ((B I H M Q X Y class)) wff (s #"((abg_small B /\ H e. sxt_BBlock) /\ pNat I) /\ abg_put (abg_labels B) B I H sx_Z " (sx base) " sx_noLabel M Q X Y"))
		(theorem F abg_small28 ((A T Y C class)) #"((pNat A /\ pNat T) /\ pNat Y) /\ paLT (pAdd (pAdd A T) Y) C -> paLT A C" (proof (by lia :cert ((0 1)))))
		(theorem F abg_siteIs ((B I H M Q X Y class))
			#"abg_site B I H M Q X Y -> ((sx_isNat M /\ natv M = I) /\ (sx_isNat Q /\ paLT (natv Q) elf_codeEnd)) /\ natv (bl_address (ab_quad_at (abg_labels B) M)) = natv Q"
			(let* ((p (λ steps (apply pth (cons 'anr steps)))) (m (p 'anl 'anl 'anl)) (q (p 'anl 'anr 'anl)) (total `(Lsyl bl_totalTy (Lsyl abg_ownTy ,(pth 'anl 'anl 'anr)))) (y (p 'anr 'anr 'anl 'anl 'anr))
					(below `(Lsyl abg_small28 (iand (iand (iand ,(num q) ,(num total)) ,(num `(sylc list_lenTy ,y (La1i sxt_NatSized)))) (mpbid (Lsyl abs_lfLtL ,(p 'anr 'anl 'anr)) ,(pth 'anl 'anl 'anl 'anr))))))
				`(iand (iand (iand ,m ,(tr (p 'anl 'anl 'anr) '(La1i (ax_mp natv_Z Taddeq1)) `(Dadd01 ,(pth 'anl 'anr)))) (iand ,q ,below))
					,(tr `(Lsyl natvEq (Lsyl bl_addressEq ,(p 'anr 'anl 'anl 'anl))) `(Lsyl abg_addressIs (iand ,q ,(mp* 'ordTrans (num q) below `(La1i ,(lt elf-code-end (expt 2 32))))))))))
		(define at-m (pth 'anl 'anl)) (define at-q (pth 'anl 'anr)) (define (of-site t) `(Lsyl ,t abg_siteIs))
		(theorem F abg_siteAt ((B I H M Q X Y class)) (s "abg_site B I H M Q X Y -> natv Q = x_addr (pAdd " (tb #xBA) " (natv (list_len X)))")
			(let ((len (num `(sylc list_lenTy ,(pth 'anr 'anr 'anr 'anl 'anl 'anl) (La1i sxt_NatSized)))))
				(tr (pth 'anr 'anl 'anr 'anr) `(Lsyl Taddeq1 ,(tr (sxb-natv base) (sym `(La1i ,(add #x400000 #xBA))))) `(Daddass (La1i ,(nat #x400000)) (La1i ,(nat #xBA)) ,len))))
		(theorem F abg_addrNz ((X class)) (s "pNat X -> ~ x_addr (pAdd " (tb #xBA) " X) = mz") (proof (by lia)))
		(theorem F abg_siteNz ((B I H M Q X Y class)) #"abg_site B I H M Q X Y -> ~ natv Q = mz"
			`(mtbird (Lsyl Teqeq1 abg_siteAt) (Lsyl abg_addrNz ,(num `(sylc list_lenTy ,(pth 'anr 'anr 'anr 'anl 'anl 'anl) (La1i sxt_NatSized))))))

		# -- A block with the higher number has the higher word

		(theorem F abg_notUnder ((A class)) #"pNat A -> ~ paLT A mz" (proof (by lia)))
		(theorem F abg_ltEq ((A B C D class)) #"A = B /\ C = D -> (paLT A C <-> paLT B D)" '(:steps (by congr)))
		(theorem F abg_underAt ((J M Q W class) (bound r set)) #"((abg_under J M Q /\ paLT (natv Q) elf_codeEnd) /\ sx_isNat Q) /\ natv (bl_address (ab_quad_at J M)) = W -> paLT W (natv Q)"
			(let* ((in (λ (p) `(Lsyl ,p anl))) (r (pth 'anr 'anl 'anl)) (low (pth 'anr 'anr)) (low-q (in (pth 'anl 'anl 'anr)))
					(r32 (mp* 'ordTrans (num r) low (mp* 'ordTrans (num (in (pth 'anl 'anr))) low-q `(La1i ,(lt elf-code-end (expt 2 32)))))))
				`(Lmpd (Lsyl anl (Lsyl anl anl)) (!! abs_lfExl r (exp (mpbird (Lsyl abg_ltL ,(tr (sym (in 'anr)) `(Lsyl natvEq (Lsyl bl_addressEq ,(pth 'anr 'anl 'anr))) `(Lsyl abg_addressIs (iand ,r ,r32)))) ,low))))))
		(theorem F abg_rise ((B I H M Q X Y J G N R U V class))
			#"(abg_site B I H M Q X Y /\ abg_site B J G N R U V) /\ paLT I J -> paLT (natv Q) (natv R)"
			(let* ((one (λ (t) `(Lsyl ,(of-site t) (Lsyl anl anl)))) (two (λ (t) `(Lsyl ,(of-site t) (Lsyl anr anl)))) (m (one (fst at-m)))
					(lower `(mpbird (Lsyl abg_ltEq (iand ,(one (snd at-m)) ,(two (snd at-m)))) anr)))
				`(Lmpd (Lmpd (iand ,m ,lower) (Lsyl abg_risesAt (iand (Lsyl ,(pth 'anr 'anr 'anl 'anl 'anr) (Lsyl anr anl)) ,(set-of m))))
					(eord (exp (sylc absurd (Lsyl abg_notUnder (Lsyl natvNat (Lsyl ,m anl))) (mpbid (Lsyl ordLtCongR (La1i natv_Z)) anr)))
						(exp (Lsyl (!! abg_underAt r) (iand (iand (iand anr (Lsyl ,(two (snd at-q)) anl)) (Lsyl ,(two (fst at-q)) anl)) (Lsyl ,(one 'anr) anl))))))))
		(theorem F abg_notMore ((A B class)) #"(pNat A /\ pNat B) /\ ~ paLT B A -> A = B \/ paLT A B" (proof (by lia :cert ((0 1)))))
		(theorem F abg_neither ((A B class)) #"((pNat A /\ pNat B) /\ ~ paLT A B) /\ ~ paLT B A -> A = B"
			'(Lmpd (Lsyl abg_notMore (iand (Lsyl anl anl) anr)) (eord (a1i Lid) (exp (sylc absurd (Lsyl anr (Lsyl anl anl)) anr)))))
		(theorem F abg_sameWord ((B I H M Q X Y J G N R U V class))
			#"(abg_site B I H M Q X Y /\ abg_site B J G N R U V) /\ natv Q = natv R -> I = J"
			(let* ((not-lt (λ (sites eq n) `(mtd (Lsyl ordIrrefl ,n) (exp (mpbird (Lsyl ordLtCongR (Lsyl ,eq anl)) (Lsyl abg_rise (iand (Lsyl ,sites anl) anr)))))))
					(q (num `(Lsyl ,(of-site (fst at-q)) (Lsyl anl anl)))) (r (num `(Lsyl ,(of-site (fst at-q)) (Lsyl anr anl)))) (i `(Lsyl ,(pth 'anl 'anr) (Lsyl anl anl))) (j `(Lsyl ,(pth 'anl 'anr) (Lsyl anr anl))))
				`(Lsyl abg_neither (iand (iand (iand ,i ,j) ,(not-lt 'anl 'anr q)) ,(not-lt '(iand (Lsyl anr anl) (Lsyl anl anl)) '(Lsyl Teqcom anr) r)))))

		# -- The word of each block

		(define (entry n h i w) (s "(sx_isNat " n #" /\ natv " n " = " i #") /\ (pr " i " " h #" e. sxd_elems B /\ " w " = natv (bl_address (ab_quad_at (abg_labels B) " n ")))"))
		(def F abg_Lof ((B class) (dummy i w n h set)) class (s "relationClass i w (E. n E. h (" (entry "n" "h" "i" "w") "))"))
		(theorem F local abg_entryCg ((B I J V W N H class)) (s #"I = J /\ V = W -> (" (entry "N" "H" "I" "V") " <-> " (entry "N" "H" "J" "W") ")") '(:steps (by congr)))
		(theorem F abg_isNatCg ((N M class)) #"N = M -> (sx_isNat N <-> sx_isNat M)" '(:steps (by congr)))
		(theorem F abg_entryN ((B I W N M H class)) (s #"N = M -> (" (entry "N" "H" "I" "W") " <-> " (entry "M" "H" "I" "W") ")")
			`(aneqd (aneqd abg_isNatCg (Lsyl Teqeq1 natvEq)) (aneq2d (Lsyl Teqeq2 (Lsyl natvEq (Lsyl bl_addressEq (sylc ab_quad_atEq ,same Lid)))))))
		(theorem F abg_LofAt ((B class) (i w set) (bound n h set)) (s "pr i w e. abg_Lof B <-> E. n E. h (" (entry "n" "h" "i" "w") ")")
			'(ax_mp (!! relationAt a b (exp (!! exeqd n (!! exeqd h (Lsyl abg_entryCg (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))))) (ax_mp (ax_mp xEdge bicom) bitr)))
		(theorem F abg_numCg ((A B class)) #"A = B -> (pNat A <-> pNat B)" '(:steps (by congr)))
		(theorem F abg_elemNat ((B class) (bound i set) (h set)) #"sx_isList sxt_BBlock B /\ pr i h e. sxd_elems B -> pNat i"
			`(Lmpd (imp (!! abs_splitAt i a c)) (!! abs_lfExl a (!! abs_lfExl c (exp (mpbid (Lsyl abg_numCg ,(pth 'anr 'anl 'anr)) ,(num `(sylc list_lenTy ,(pth 'anr 'anr 'anl) (La1i sxt_BBlockSized)))))))))
		(define tuple "(ws_fst t) (ws_fst (ws_snd t)) (ws_fst (ws_snd (ws_snd t))) (ws_snd (ws_snd (ws_snd t)))")
		(theorem F abg_sited ((B class) (bound i set) (h set) (bound t set)) (s #"abg_small B /\ pr i h e. sxd_elems B -> E. t abg_site B i h " tuple)
			(let ((el '(iand (Lsyl anl anl) anr)))
				`(Lmpd (Lsyl (!! abg_elemPut i) (iand (iand (iand (Lsyl anl anl) (Lsyl anr (Lsyl abg_laidTy (Lsyl anl anl)))) ,start) anr))
					(!! eximd t (exp (iand (Lsyl (iand (iand anl (Lsyl (imp (!! abs_elTy i)) ,el)) (Lsyl (!! abg_elemNat i) ,el)) anl) anr))))))
		# the block H at I with the word W, and its place
		(def F local abg_held ((B I W H M Q X Y class)) wff #"(pr I H e. sxd_elems B /\ W = natv Q) /\ abg_site B I H M Q X Y")
		(theorem F abg_entryHeld ((B I W N H M Q X Y class)) (s "(" (entry "N" "H" "I" "W") #") /\ abg_site B I H M Q X Y -> abg_held B I W H M Q X Y")
			(let* ((site (λ (t) `(Lsyl ,(of-site t) anr))) (same-n (mp* 'natvInj (pth 'anl 'anl 'anl) (site (fst at-m)) (tr (pth 'anl 'anl 'anr) (sym (site (snd at-m)))))))
				`(iand (iand ,(pth 'anl 'anr 'anl) ,(tr (pth 'anl 'anr 'anr) `(Lsyl natvEq (Lsyl bl_addressEq (sylc ab_quad_atEq ,same ,same-n))) (site 'anr))) anr)))
		(theorem F abg_lofHeld ((B class) (bound i set) (w set) (bound h t set)) (s #"abg_small B /\ pr i w e. abg_Lof B -> E. h E. t abg_held B i w h " tuple)
			`(Lmpd (Lsyl (bi1i (!! abg_LofAt n h)) anr) (!! abs_lfExl n (!! eximd h (exp
				(Lmpd (Lsyl (!! abg_sited i t) (iand (Lsyl anl anl) ,(pth 'anr 'anr 'anl))) (!! eximd t (exp (Lsyl abg_entryHeld (iand (Lsyl anr anl) anr))))))))))

		# -- The layout is one that the bottom layer takes

		(theorem F abg_lofPut ((B M Q X Y class) (i w set) (bound n h set)) #"(abg_site B i h M Q X Y /\ pr i h e. sxd_elems B) /\ w = natv Q -> pr i w e. abg_Lof B"
			(let ((site (λ (t) `(Lsyl ,(of-site t) (Lsyl anl anl)))))
				`(Lsyl (bi2i (!! abg_LofAt n h)) (sylc (!! abs_spExI n (!! exeqd h abg_entryN)) ,(set-of (site (fst at-m)))
					(Lsyl (!! iex h) (iand ,(site at-m) (iand (Lsyl anr anl) ,(tr 'anr (sym (site 'anr))))))))))
		(theorem F abg_hasWord ((B class) (bound b set) (d set) (bound w n h t set)) #"abg_small B /\ pr b d e. sxd_prog B -> E. w (pr b w e. abg_Lof B /\ word_below word_mod64 w)"
			(let* ((site '(Lsyl anr anl)) (q (λ (t) `(Lsyl ,(of-site t) (Lsyl anr anl)))) (is-q (pth 'anr 'anr)))
				`(Lmpd (Lsyl (imp (!! abs_progEl h)) (iand (Lsyl anl anl) anr)) (!! abs_lfExl h (exp (Lmpd (Lsyl (!! abg_sited b t) (iand (Lsyl anl anl) (Lsyl anl anr))) (!! abs_lfExl t (exp
					(Lmpd ,(num `(Lsyl ,(of-site (fst at-q)) anr)) (!! eximd w (exp (iand
						(Lsyl (!! abg_lofPut n h) (iand (iand ,site (Lsyl anl (Lsyl anr (Lsyl anl anl)))) ,is-q))
						(iand ,(pth 'anr 'anl) (mpbird (Lsyl abg_ltL ,is-q) ,(mp* 'ordTrans (num (q (fst at-q))) (q (snd at-q)) `(La1i ,(lt elf-code-end (expt 2 64))))))))))))))))))
		(theorem F abg_wordNum ((B class) (bound i set) (w c set) (bound n h m k set)) #"pr i w e. abg_Lof B /\ pr i c e. abg_Lof B -> w = c"
			(let* ((one (λ steps (apply pth (append '(anl anr) steps)))) (two (λ steps (apply pth (cons 'anr steps))))
					(same-n (mp* 'natvInj (one 'anl 'anl) (two 'anl 'anl) (tr (one 'anl 'anr) (sym (two 'anl 'anr))))))
				`(Lmpd (Lsyl (bi1i (!! abg_LofAt n h)) anl) (!! abs_lfExl n (!! abs_lfExl h (exp (Lmpd (Lsyl (bi1i (!! abg_LofAt m k)) (Lsyl anr anl)) (!! abs_lfExl m (!! abs_lfExl k (exp
					,(tr (one 'anr 'anr) `(Lsyl natvEq (Lsyl bl_addressEq (sylc ab_quad_atEq ,same ,same-n))) (sym (two 'anr 'anr)))))))))))))
		(theorem F abg_isBlock ((B class) (bound i set) (h d set) (bound k set)) #"(sx_isList sxt_BBlock B /\ pr i h e. sxd_elems B) /\ pr i d e. sxd_prog B -> d = sxd_block h"
			`(Lmpd (Lsyl (imp (!! abs_progEl k)) (iand (Lsyl anl anl) anr)) (!! abs_lfExl k (exp ,(tr (pth 'anr 'anr) `(Lsyl sxd_blockEq (Lsyl (!! abg_elemOne i) (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anr 'anl) ,(pth 'anl 'anl 'anr))))))))))
		(theorem F abg_atCg ((A B C class) (h set)) #"A = B -> (pr A h e. C <-> pr B h e. C)" '(:steps (by congr)))
		(theorem F abg_wordOne ((B class) (bound b c set) (w d e set) (bound h t k u set))
			#"abg_small B /\ ((pr b w e. abg_Lof B /\ pr c w e. abg_Lof B) /\ (pr b d e. sxd_prog B /\ pr c e e. sxd_prog B)) -> d = e"
			(let* ((base-g (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (list-b (base-g '(Lsyl anl anl))) (one (λ (p) `(Lsyl ,p (Lsyl anr anl)))) (two (λ (p) `(Lsyl ,p anr)))
					(in-b (one (pth 'anl 'anl))) (in-c (two (pth 'anl 'anl)))
					(num-eq `(Lsyl abg_sameWord (iand (iand ,(one 'anr) ,(two 'anr)) ,(tr (sym (one (pth 'anl 'anr))) (two (pth 'anl 'anr))))))
					(h=k `(Lsyl (!! abg_elemOne c) (iand ,list-b (iand (mpbid (Lsyl abg_atCg ,num-eq) ,in-b) ,in-c)))))
				`(Lmpd (Lsyl (!! abg_lofHeld b h t) (iand anl ,(pth 'anr 'anl 'anl))) (!! abs_lfExl h (!! abs_lfExl t (exp
					(Lmpd (Lsyl (!! abg_lofHeld c k u) (Lsyl (iand anl ,(pth 'anr 'anl 'anr)) anl)) (!! abs_lfExl k (!! abs_lfExl u (exp
						,(tr `(Lsyl (!! abg_isBlock b x) (iand (iand ,list-b ,in-b) ,(base-g (pth 'anr 'anr 'anl)))) `(Lsyl sxd_blockEq ,h=k)
							(sym `(Lsyl (!! abg_isBlock c x) (iand (iand ,list-b ,in-c) ,(base-g (pth 'anr 'anr 'anr))))))))))))))))
		(theorem F pub abg_layout ((B class)) "abg_small B -> yb_layout (sxd_prog B) (abg_Lof B)"
			`(iand (iand
				(!! iald b (!! iald d (exp (!! abg_hasWord b w n h t))))
				(!! iald b (!! iald c (!! iald d (La1i (exp (!! abg_wordNum b n h m k)))))))
				(!! iald b (!! iald c (!! iald w (!! iald d (!! iald e (exp (exp (exp (exp (Lsyl (!! abg_wordOne b c h t k u)
					(iand ,(up 4) (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4))))))))))))))))
		(theorem F abg_underC ((A C class)) #"(pNat C /\ ~ paLT C elf_codeEnd) /\ (pNat A /\ paLT A elf_codeEnd) -> paLT A C" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub abg_lowWords ((B C class)) #"abg_small B /\ (pNat C /\ ~ paLT C elf_codeEnd) -> yb_low C (abg_Lof B)"
			(let* ((q (λ (t) `(Lsyl ,(of-site t) ,(pth 'anr 'anr)))) (is-q (pth 'anr 'anl 'anr)))
				`(!! iald b (!! iald w (exp (Lmpd (Lsyl (!! abg_lofHeld b h t) (iand (Lsyl anl anl) anr)) (!! abs_lfExl h (!! abs_lfExl t (exp
					(iand (mtbird (Lsyl Teqeq1 ,is-q) (Lsyl abg_siteNz ,(pth 'anr 'anr)))
						(mpbird (Lsyl abg_ltL ,is-q) (Lsyl abg_underC (iand ,(pth 'anl 'anl 'anr) (iand ,(num (q (fst at-q))) ,(q (snd at-q))))))))))))))))
))
