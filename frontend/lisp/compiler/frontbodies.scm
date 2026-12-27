# The bodies of the blocks with their records: each step reads its record, goes on with the rest, and gives what is left behind the body
(define-library (frontend lisp compiler frontbodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-suc bkM-mul)
		(only (model yair link tac) note)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(prefix (only (frontend lisp compiler frontlists) F) frontend/lisp/compiler/frontlists:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/frontbodies"))
		(import-unit F frontend/lisp/compiler/frontlists:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define by-congr '(:steps (by congr)))
		(define refl '(La1i mEqId))
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define (all-of . ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #false ps))

		# -- Sets from others
		(theorem F lctPairSet ((A B class)) #"xSet A /\ xSet B -> xSet (pr A B)"
			`(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (mpbid (Lsyl skvSetEq ,(pair (at 2 1) (at 2 2))) (La1i (xSetP xSetS xSetS))))))
		(define (pairs . xs) (let ((r (reverse xs))) (fold (λ (t x) `(Lsyl lctPairSet (iand ,x ,t))) (car r) (cdr r))))
		(theorem F lctAtSet ((P T class)) #"pNat P /\ pNat T -> xSet (blv_at P T)" (pairs '(Lsyl lctNatSet anl) '(Lsyl lctNatSet anr)))
		(theorem F lctBodySet ((U G K V class)) #"(xSet U /\ xSet G) /\ (xSet K /\ xSet V) -> xSet (blv_isBody U G K V)" '(Lsyl lctPairSet (iand (Lsyl lctPairSet anl) (Lsyl lctPairSet anr))))
		(theorem F lctLetSet ((X F K class) (hX "xSet X") (hF "xSet F")) "xSet K -> xSet (yb_let X F K)" (pairs `(La1i ,(num 5)) '(La1i hX) '(La1i hF) 'Lid))
		(theorem F lctDoSet ((F K class) (hF "xSet F")) "xSet K -> xSet (yb_do F K)" (pairs `(La1i ,(num 6)) '(La1i hF) 'Lid))
		(theorem F lctBranchSet ((X K J class) (hX "xSet X")) #"xSet K /\ xSet J -> xSet (yb_branch X K J)" (pairs `(La1i ,(num 7)) '(La1i hX) 'anl 'anr))
		(theorem F lctPutSet ((G X T class) (hX "xSet X") (hT "xSet T")) "xSet G -> xSet (yb_set G X T)"
			'(!! opsUse g Lid (mpbid (Lsyl skvSetEq (Lsyl skvSetEqMap anr)) (La1i (abp_setSet xSetS (xSetP hX hT))))))

		# -- The rules of a body for sets that a context has. PUTS is a list of (NAME . PROOF) in the order of the E., where a path proves it from the premise
		(define body-rule "(blv_bodyRule O P H)")
		(define (ind x) (str "sx_ind " body-rule " (blv_isBody " x ")"))
		(define (puts d xs body)
			(let loop ((d d) (xs xs))
				(if (null? xs) body
					(let ((p (cdar xs))) `(!! sxrPut ,(caar xs) ,(if (symbol? p) `(La1i ,p) `(Lsyl ,(apply on p) ,(up d))) ,(loop (+ d 1) (cdr xs)))))))
		(define (closes case below1 below2 set) `(Lsyl (!! blsClose x1 z1 y1 i1 (Lsyl (bi2i blsBodyAt) ,case)) (iand (iand Lid (iand ,below1 ,below2)) ,set)))
		(define sets-uw #"(xSet U /\ xSet W)")
		(define (do-side u w g f r) (str "(blv_do H " g " " f " " r #" /\ blv_record O " u " " r " mz " w ")"))
		(define (branch-side u w g x) (str "(pr " x " (yb_bv u1) e. " g #" /\ blv_record O " u " (blv_put (pAdd H (Tb1 (Tb1 u4))) mz mz " x " mz mz mz) mz " w ")"))
		(theorem F lctBodyC ((A B C D U G K V class)) #"A = U /\ (B = G /\ (C = K /\ D = V)) -> blv_isBody A B C D = blv_isBody U G K V" by-congr)
		(theorem F lctLetC ((A B C D E J U G X F K V class)) #"A = U /\ (B = G /\ (C = X /\ (D = F /\ (E = K /\ J = V)))) -> blv_isBody A B (yb_let C D E) J = blv_isBody U G (yb_let X F K) V"
			by-congr)
		(theorem F lctDoC ((A B C D E U G F K V class)) #"A = U /\ (B = G /\ (C = F /\ (D = K /\ E = V))) -> blv_isBody A B (yb_do C D) E = blv_isBody U G (yb_do F K) V" by-congr)
		(theorem F lctBranchC ((A B C D E J U G X K M V class))
			#"A = U /\ (B = G /\ (C = X /\ (D = K /\ (E = M /\ J = V)))) -> blv_isBody A B (yb_branch C D E) J = blv_isBody U G (yb_branch X K M) V" by-congr)
		(theorem F lctDoSideC ((H O A B C D E U W G F R class))
			(str #"A = U /\ (B = W /\ (C = G /\ (D = F /\ E = R))) -> (" (do-side "A" "B" "C" "D" "E") " <-> " (do-side "U" "W" "G" "F" "R") ")") by-congr)
		(theorem F lctBranchSideC ((H O A B C D U W G X class))
			(str #"A = U /\ (B = W /\ (C = G /\ D = X)) -> (" (branch-side "A" "B" "C" "D") " <-> " (branch-side "U" "W" "G" "X") ")") by-congr)
		(theorem F lctLetRule ((O P H U W G X F R T K V class) (hX "xSet X") (hF "xSet F") (hR "xSet R") (hT "xSet T"))
			(str "(blsLetSide O P H U W G X F R T /\\ " (ind "W (yb_set G X T) K V") ") /\\ (" sets-uw #" /\ (xSet G /\ (xSet K /\ xSet V))) -> " (ind "U G (yb_let X F K) V"))
			(let ((e (λ (k) (at 14 (+ 5 k)))) (below '(Lsyl anr anl)))
				(named (closes
					`(orld (orld (orrd ,(puts 5 '((u anr anl anl) (g anr anr anl) (x . hX) (f . hF) (k anr anr anr anl) (v anr anr anr anr) (w anr anl anr) (r . hR) (t . hT))
						`(iand
							(iand (mpbird (Lsyl blsLetC ,(all-of (e 1) (e 7) (e 2) (e 3) (e 4) (e 8) (e 9))) ,(pth (up 14) 'anl 'anl))
								(Lsyl smMem (iand (mEqTrd ,(at 14 1) (opsSym (Lsyl blsNextC ,(all-of (e 7) (e 2) (e 3) (e 9) (e 5) (e 6))))) ,(at 14 4))))
							(mEqTrd ,(at 14 3) (opsSym (Lsyl lctLetC ,(all-of (e 1) (e 2) (e 3) (e 4) (e 5) (e 6))))))))))
					below below `(Lsyl lctBodySet (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anr 'anl)) (iand (Lsyl (lctLetSet hX hF) ,(on 'anr 'anr 'anr 'anl)) ,(on 'anr 'anr 'anr 'anr))))))))
		(theorem F lctDoRule ((O P H U W G F R K V class) (hF "xSet F") (hR "xSet R"))
			(str "(" (do-side "U" "W" "G" "F" "R") #" /\ " (ind "W G K V") ") /\\ (" sets-uw #" /\ (xSet G /\ (xSet K /\ xSet V))) -> " (ind "U G (yb_do F K) V"))
			(let ((e (λ (k) (at 12 (+ 5 k)))) (below '(Lsyl anr anl)))
				(named (closes
					`(orld (orrd ,(puts 5 '((u anr anl anl) (g anr anr anl) (f . hF) (k anr anr anr anl) (v anr anr anr anr) (w anr anl anr) (r . hR))
						`(iand
							(iand (mpbird (Lsyl lctDoSideC ,(all-of (e 1) (e 6) (e 2) (e 3) (e 7))) ,(pth (up 12) 'anl 'anl))
								(Lsyl smMem (iand (mEqTrd ,(at 12 1) (opsSym (Lsyl lctBodyC ,(all-of (e 6) (e 2) (e 4) (e 5))))) ,(at 12 4))))
							(mEqTrd ,(at 12 3) (opsSym (Lsyl lctDoC ,(all-of (e 1) (e 2) (e 3) (e 4) (e 5)))))))))
					below below `(Lsyl lctBodySet (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anr 'anl)) (iand (Lsyl (lctDoSet hF) ,(on 'anr 'anr 'anr 'anl)) ,(on 'anr 'anr 'anr 'anr))))))))
		(theorem F lctBranchRule ((O P H U W M G X K J V class) (hX "xSet X"))
			(str "(" (branch-side "U" "W" "G" "X") #" /\ (" (ind "W G K M") #" /\ " (ind "M G J V") ")) /\\ ((" sets-uw #" /\ xSet M) /\ (xSet G /\ ((xSet K /\ xSet J) /\ xSet V))) -> "
				(ind "U G (yb_branch X K J) V"))
			(let ((e (λ (k) (at 13 (+ 5 k)))))
				(named (closes
					`(orrd ,(puts 5 '((u anr anl anl anl) (g anr anr anl) (x . hX) (k anr anr anr anl anl) (j anr anr anr anl anr) (v anr anr anr anr) (w anr anl anl anr) (t anr anl anr))
						`(iand
							(iand (mpbird (Lsyl lctBranchSideC ,(all-of (e 1) (e 7) (e 2) (e 3))) ,(pth (up 13) 'anl 'anl))
								(iand (Lsyl smMem (iand (mEqTrd ,(at 13 1) (opsSym (Lsyl lctBodyC ,(all-of (e 7) (e 2) (e 4) (e 8))))) ,(at 13 4)))
									(Lsyl smMem (iand (mEqTrd ,(at 13 2) (opsSym (Lsyl lctBodyC ,(all-of (e 8) (e 2) (e 5) (e 6))))) ,(at 13 5)))))
							(mEqTrd ,(at 13 3) (opsSym (Lsyl lctBranchC ,(all-of (e 1) (e 2) (e 3) (e 4) (e 5) (e 6))))))))
					(on 'anl 'anr 'anl) (on 'anl 'anr 'anr)
					`(Lsyl lctBodySet (iand (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anr 'anr 'anl)) (iand (Lsyl (lctBranchSet hX) ,(on 'anr 'anr 'anr 'anl)) ,(on 'anr 'anr 'anr 'anr))))))))
		(theorem F lctEndRule ((O P H U G K V class))
			(str #"blv_end O P U H G K V /\ ((xSet U /\ xSet G) /\ (xSet K /\ xSet V)) -> " (ind "U G K V"))
			(named `(Lsyl (!! blsLeaf y1 i1 (Lsyl (bi2i blsBodyAt) (orld (orld (orld
				,(puts 1 '((u anr anl anl) (g anr anl anr) (k anr anr anl) (v anr anr anr))
					`(iand (mpbird (Lsyl blsEndC ,(all-of (at 5 2) (at 5 3) (at 5 4) (at 5 5))) (Lsyl anl ,(up 5)))
						(mEqTrd ,(at 5 1) (opsSym (Lsyl lctBodyC ,(all-of (at 5 2) (at 5 3) (at 5 4) (at 5 5))))))))))))
				(iand Lid (Lsyl lctBodySet anr)))))

		# -- 1 record without a list, and what is behind it
		(define marks "(blv_put J N A B C D V)")
		(theorem F lctZeroBits () "yb_bits u40 mz" `(blsBits ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 64))))
		(theorem F lctPastNone ((Y W class) (hw "pNat W") (hq "pAdd Y u40 = W")) "pAdd (pAdd Y u40) (pMul u8 mz) = W"
			`(Teqtr (ax_mp (Tmul0 ,(bkM-nat 8)) Taddeq2) (Teqtr (ax_mp hq Taddeq1) (Tadd0 hw))))
		(theorem F lctOnce ((T S1 class) (hs "pAdd T u1 = S1")) "pAdd T (ms mz) = S1" `(Teqtr (ax_mp ,(bkM-suc 0) Taddeq2) hs))
		(theorem F lctEight ((Y W class) (hq "pAdd Y u40 = W")) "pAdd Y (pMul u8 u8) = W" `(Teqtr (ax_mp ,(bkM-mul 8 8) Taddeq2) hq))
		(define (record r e) (str "lct_record I N " e " A B C D V " r))
		(define (bits . xs) (map (λ (x) (string->symbol (str "b" x))) xs))
		(theorem F lctReadNone
			((O NO Y T W S1 R I N A B C D V class) (bound i b m j k set) (hO "bytes_seq O NO") (bI "yb_bits u40 I") (bN "yb_bits u40 N") (bA "yb_bits u40 A") (bB "yb_bits u40 B")
				(bC "yb_bits u40 C") (bD "yb_bits u40 D") (bV "yb_bits u40 V") (hw "pNat W") (hq "pAdd Y u40 = W") (hs "pAdd T u1 = S1"))
			(str "lct_at O Y mz (" (record "R" "mz") #") /\ pNat T -> blv_record O (blv_at Y T) (blv_put I N A B C D V) mz (blv_at W S1) /\ (lct_at O W mz R /\ pNat S1)")
			(let ((read '(Lsyl (!! lctRecord i b m j k hO bI bN lctZeroBits bA bB bC bD bV (lctPastNone hw hq) (lctOnce hs)) Lid)))
				`(iand (Lsyl anl ,read) (iand (Lsyl (!! lctMove i b k (lctEight hq)) (Lsyl anr ,read))
					(mpbid (La1i (ax_mp hs lctNatC)) (Lsyl lctNatAdd (iand anr (La1i ,(bkM-nat 1)))))))))

		# -- `lct_goes`: from the octets `R` at the place `Y`, behind `T` instructions, on there is the body `K` in the names `G`, and then `Q` at `Z`, behind `S`
		(def F local lct_goes ((O P G K Y T R Z S Q class)) wff
			#"((xSet G /\ pNat T) /\ lct_at O Y mz R) -> ((xSet K /\ pNat S) /\ (lct_at O Z mz Q /\ sx_ind (blv_bodyRule O P blv_up) (blv_isBody (blv_at Y T) G K (blv_at Z S))))")
		(theorem F lctOpC ((P G X F T U J I N A B C D V class))
			#"J = I /\ T = U -> (blv_op P blv_up G X F (blv_put J N A B C D V) T <-> blv_op P blv_up G X F (blv_put I N A B C D V) U)" by-congr)
		(theorem F lctDoOpC ((G F J I N A B C D V class)) "J = I -> (blv_do blv_up G F (blv_put J N A B C D V) <-> blv_do blv_up G F (blv_put I N A B C D V))" by-congr)
		(theorem F lctPutC ((O U W E J I N A B C D V class)) "J = I -> (blv_record O U (blv_put J N A B C D V) E W <-> blv_record O U (blv_put I N A B C D V) E W)" by-congr)
		(define marks-set (foldr (λ (x r) (let ((p (list 'lctSetOf x))) (if r (list 'xSetP p r) p))) #false (bits "I" "N" "A" "B" "C" "D" "V")))
		(define read-hyps '((hO "bytes_seq O NO") (bI "yb_bits u40 I") (bN "yb_bits u40 N") (bA "yb_bits u40 A") (bB "yb_bits u40 B")
			(bC "yb_bits u40 C") (bD "yb_bits u40 D") (bV "yb_bits u40 V") (hw "pNat W") (hq "pAdd Y u40 = W") (hs "pAdd T u1 = S1")))
		(define reads-it '(Lsyl (!! lctReadNone i b m j k hO bI bN bA bB bC bD bV hw hq hs) (iand anr (Lsyl anr anl))))
		(define (cursor at s) `(Lsyl lctAtSet (iand (Lsyl anl (Lsyl lctNats ,at)) ,s)))
		(define start (cursor (on 'anl 'anl 'anr) (on 'anl 'anl 'anl 'anr)))
		(define behind (cursor (on 'anl 'anr 'anr 'anl) (on 'anl 'anr 'anr 'anr)))
		(define end (cursor (on 'anr 'anr 'anl) (on 'anr 'anl 'anr)))
		(define names (on 'anl 'anl 'anl 'anl))
		(define ends-set `(iand (iand ,start ,behind) (iand ,names (iand ,(on 'anr 'anl 'anl) ,end))))
		# the record, then the rest H with the names that the proof of SET makes a set, then the SIDE by the rule RULE
		(define (step set body-set rule side)
			(note reads-it (note `(Lsyl h (iand (iand ,set ,(on 'anr 'anr 'anr)) ,(on 'anr 'anr 'anl)))
				`(iand (iand (Lsyl ,body-set ,(on 'anr 'anl 'anl)) ,(on 'anr 'anl 'anr)) (iand ,(on 'anr 'anr 'anl)
					(Lsyl ,rule (iand (iand ,side ,(on 'anr 'anr 'anr)) ,ends-set)))))))
		(define F
			(add-theorem F 'lctGoLet
				`((O NO P G X F J I N A B C D V U0 U K Y T W S1 R Z S Q class) (bound i b m j k set) (hn "blv_isName X") (hX "xSet X") (hF "xSet F") (hT "xSet U")
					(ho ,(str "blv_op P blv_up G X F " marks " U0")) (hi "J = I") (ht "U0 = U") ,@read-hyps (h "lct_goes O P (yb_set G X U) K W S1 R Z S Q"))
				(str "lct_goes O P G (yb_let X F K) Y T (" (record "R" "mz") ") Z S Q")
				(step `(Lsyl (lctPutSet hX hT) ,(on 'anl 'anl 'anl)) '(lctLetSet hX hF) `(lctLetRule hX hF ,marks-set hT)
					`(iand (iand (La1i hn) (La1i (mpbi (ax_mp (iani hi ht) lctOpC) ho))) ,(on 'anl 'anr 'anl)))))
		(define F
			(add-theorem F 'lctGoDo
				`((O NO P G F J I N A B C D V K Y T W S1 R Z S Q class) (bound i b m j k set) (hF "xSet F")
					(ho ,(str "blv_do blv_up G F " marks)) (hi "J = I") ,@read-hyps (h "lct_goes O P G K W S1 R Z S Q"))
				(str "lct_goes O P G (yb_do F K) Y T (" (record "R" "mz") ") Z S Q")
				(step (on 'anl 'anl 'anl) '(lctDoSet hF) `(lctDoRule hF ,marks-set) `(iand (La1i (mpbi (ax_mp hi lctDoOpC) ho)) ,(on 'anl 'anr 'anl)))))
		(define z 'lctZeroBits)
		(define next-hyps '((hw "pNat W") (hq "pAdd Y u40 = W") (hs "pAdd T u1 = S1")))
		(define F
			(add-theorem F 'lctGoBranch
				`((O NO P G X I K J Y T W S1 R M S2 R2 Z S Q class) (bound i b m j k set) (hO "bytes_seq O NO") (hx "pr X (yb_bv u1) e. G") (bX "yb_bits u40 X")
					(hi "pAdd blv_up (Tb1 (Tb1 u4)) = I") (bI "yb_bits u40 I") ,@next-hyps
					(h1 "lct_goes O P G K W S1 R M S2 R2") (h2 "lct_goes O P G J M S2 R2 Z S Q"))
				"lct_goes O P G (yb_branch X K J) Y T (lct_record I mz mz mz X mz mz mz R) Z S Q"
				(let ((names (on 'anl 'anl 'anl 'anl 'anl)) (left (λ path (apply on (cons 'anl (cons 'anr path))))) (right (λ path (apply on (cons 'anr path)))))
					(note `(Lsyl (!! lctReadNone i b m j k hO bI ,z ,z bX ,z ,z ,z hw hq hs) (iand anr (Lsyl anr anl)))
						(note `(Lsyl h1 (iand (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anr 'anr)) ,(on 'anr 'anr 'anl)))
							(note `(Lsyl h2 (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr 'anl)))
								`(iand (iand (Lsyl (lctBranchSet (lctSetOf bX)) (iand ,(left 'anl 'anl) ,(right 'anl 'anl))) ,(right 'anl 'anr))
									(iand ,(right 'anr 'anl)
										(Lsyl (lctBranchRule (lctSetOf bX))
											(iand (iand (iand (La1i hx) (mpbird (La1i (ax_mp hi lctPutC)) ,(on 'anl 'anl 'anr 'anl))) (iand ,(left 'anr 'anr) ,(right 'anr 'anr)))
												(iand
													(iand (iand ,(cursor (on 'anl 'anl 'anl 'anr) (on 'anl 'anl 'anl 'anl 'anr)) ,(cursor (on 'anl 'anl 'anr 'anr 'anl) (on 'anl 'anl 'anr 'anr 'anr)))
														,(cursor (left 'anr 'anl) (left 'anl 'anr)))
													(iand ,names (iand (iand ,(left 'anl 'anl) ,(right 'anl 'anl)) ,(cursor (right 'anr 'anl) (right 'anl 'anr)))))))))))))))

		# -- The ends of a body
		(theorem F lctBlockGoesC ((P G B C A S K E D class))
			#"C = S /\ D = K -> ((pr B (pr C D) e. P /\ blv_goes G A C E) <-> (pr B (pr S K) e. P /\ blv_goes G A S E))" by-congr)
		(theorem F lctBlockGoes ((P G B S K A E class) (hp "pr B (pr S K) e. P") (hS "xSet S") (hK "xSet K") (hf #"blv_isFew E /\ blv_row S u1 E") (h "lct_fits G A S"))
			"blv_blockGoes P G B A E"
			(named '(ax_mp tru (!! xPut s hS (!! xPut k hK (mpbird (Lsyl lctBlockGoesC (iand (Lsyl anr anl) anr)) (La1i (iani hp (iani hf h)))))))))
		(theorem F lctAnyC ((P J S K C D class)) #"C = S /\ D = K -> ((pr J (pr C D) e. P /\ pr u1 yo_any e. C) <-> (pr J (pr S K) e. P /\ pr u1 yo_any e. S))" by-congr)
		(def F local lct_anyFirst ((P J class) (dummy s k set)) wff #"E. s E. k (pr J (pr s k) e. P /\ pr u1 yo_any e. s)")
		(theorem F lctAny ((P J S K class) (bound s k set) (hp "pr J (pr S K) e. P") (hS "xSet S") (hK "xSet K") (h "pr u1 yo_any e. S")) "lct_anyFirst P J"
			'(ax_mp tru (!! xPut s hS (!! xPut k hK (mpbird (Lsyl lctAnyC (iand (Lsyl anr anl) anr)) (La1i (iani hp h)))))))
		# the end number N of 4 with the SIDE of the classes CS, and the premises in it that CS are sets
		(define (add-end u name n cs side)
			(define small (map (λ (c) (string->symbol (string (+ 32 (string-ref c 0))))) cs))
			(define (over f) (apply side (map f cs)))
			(define low (λ (c) (string (+ 32 (string-ref c 0)))))
			(define wraps (if (= n 3) (λ (p) `(iand (La1i mEqId) ,p)) (λ (p) p)))
			(let* ((count (length cs)) (c (string->symbol (str name "C")))
					(u (add-theorem u c `((O ,@(if (memv n '(0 3)) '(P) '()) U G K V ,@(map string->symbol cs) class) (,@small set))
						(str (foldr (λ (c r) (if r (str (low c) " = " c " /\\ (" r ")") (str (low c) " = " c))) #false cs) " -> ((" (over low) ") <-> (" (over (λ (c) c)) "))") by-congr)))
				(add-theorem u name
					`((O P U G K V ,@(map string->symbol cs) class) ,@(map (λ (c) (list (string->symbol (str "h" c)) (str "xSet " c))) cs))
					(str (over (λ (c) c)) " -> blv_end O P U blv_up G K V")
					(named
						(dis n 4 (wraps
							(foldr (λ (x p) `(!! xPut ,(car x) ,(cdr x) ,p)) `(mpbird (Lsyl ,c ,(apply all-of (map (λ (i) (at count i)) (iota 1 1 (+ count 1))))) ,(up count))
								(zip cons small (map (λ (c) (string->symbol (str "h" c))) cs)))))))))
		(define (blv n fields) (str "(blv_put " n " " fields ")"))
		(define F
			(add-end F 'lctEndJump 0 '("A" "B" "E")
				(λ (a b e)
					(str "(K = yb_jump " b " " a #" /\ blv_blockGoes P G " b " " a " " e #") /\ (blv_record O U " (blv "(pAdd blv_up (Tb0 (Tb0 (Tb1 u2))))" (str "mz mz " b " mz mz mz")) " " e
						#" V /\ blv_names O U mz " a " u1 " e ")"))))
		(define F
			(add-end F 'lctEndInd 1 '("A" "C" "S" "E")
				(λ (a c s e)
					(str "(K = yb_jumpInd " c " " a #" /\ (pr " c " (yb_code " s #") e. G /\ blv_goes G " a " " s " " e #")) /\ (blv_record O U "
						(blv "(pAdd blv_up (Tb1 (Tb0 (Tb1 u2))))" (str "mz mz " c " mz mz mz")) " " e #" V /\ blv_names O U mz " a " u1 " e ")"))))
		(define F
			(add-end F 'lctEndExit 2 '("C")
				(λ (c) (str "K = linux_amd64_exit " c #" /\ (pr " c #" (yb_bv u40) e. G /\ blv_record O U " (blv "(pAdd blv_up (Tb0 (Tb1 (Tb1 u2))))" (str "mz mz " c " mz mz mz")) " mz V)"))))
		(define F
			(add-end F 'lctEndNew 3 '("X" "Y" "J" "A" "C" "D" "E" "M")
				(λ (x y j a c d e m)
					(str "(K = yo_new " (foldr (λ (x r) (str x " " r)) d (list x y j a c)) #" /\ (pr " x #" (yb_bv u40) e. G /\ pr " y #" (yb_bv u40) e. G)) /\ ((blv_blockGoes P G " j " " a " (ms " e
						#") /\ (blv_blockGoes P G " c " " d " " m #" /\ lct_anyFirst P " j #")) /\ (blv_record O U "
						(blv "(Tb1 (Tb1 (Tb1 (Tb1 u4))))" (foldr (λ (x r) (str x " " r)) e (list "mz" x y j c))) " (pAdd " e " " m #") V /\ (blv_names O U mz " a " u2 " e #" /\ blv_names O U " e " " d " u1 " m ")))"))))

		# From the record at the start with the list of the words up to `Z`: in the context are the names, the record, and from FLOW on what the list gives
		(define list-hyps '((bE "yb_bits u40 E") (hz "pAdd (pAdd Y u40) (pMul u8 E) = Z") (hm "pAdd Y (pMul u8 M) = Z") (hs "pAdd T (ms E) = S") (hS "pNat S")))
		(define (nats d) `(iand (Lsyl anl (Lsyl lctNats (Lsyl anr ,(up d)))) (Lsyl anr (Lsyl anl ,(up d)))))
		# the end END is proved with D things behind the names in the context, the last one with the rest
		(define (ends d k-set end)
			(let ((last '(Lsyl (!! lctMove i b k hm) (Lsyl anr anr))))
				`(iand (iand (La1i ,k-set) (La1i hS)) (iand ,last
					(Lsyl lctEndRule (iand ,end (iand (iand (Lsyl lctAtSet ,(nats d)) (Lsyl anl (Lsyl anl ,(up d)))) (iand (La1i ,k-set) (Lsyl lctAtSet (iand (Lsyl anl (Lsyl lctNats ,last)) (La1i hS)))))))))))
		(define (reads-list . fields) `(Lsyl (!! lctRecord i b m j k hO ,@fields hz hs) (iand anr (Lsyl anr anl))))
		(define (names-by rule f hf hj names d) `(Lsyl (,rule ,hf ,hj) (iand ,(nats d) ,names)))
		(define zero 'pZeroNat)
		(define eight `(Tadd0 ,(bkM-nat 8)))
		(define (from1-set h) `(ax_mp ,h sxd_from1Set))
		(define F
			(add-theorem F 'lctGoJump
				`((O NO P G I L B Y T R E M Z S Q class) (bound i b m j k set) (hO "bytes_seq O NO") (hL "xSet L") (bB "yb_bits u40 B")
					(hi "pAdd blv_up (Tb0 (Tb0 (Tb1 u2))) = I") (bI "yb_bits u40 I") ,@list-hyps
					(hg "blv_blockGoes P G B (sxd_from1 L) E") (ha "lct_args O Y u8 L R E M Q"))
				"lct_goes O P G (yb_jump B (sxd_from1 L)) Y T (lct_record I mz E mz B mz mz mz R) Z S Q"
				(note (reads-list 'bI z 'bE z 'bB z z z)
					(note '(Lsyl ha (Lsyl anr anr))
						(ends 2 `(xSetP ,(num 8) (xSetP (lctSetOf bB) ,(from1-set 'hL)))
							`(Lsyl (lctEndJump ,(from1-set 'hL) (lctSetOf bB) (lctSetOf bE))
								(iand (iand (La1i mEqId) (La1i hg)) (iand (mpbird (La1i (ax_mp hi lctPutC)) ,(on 'anl 'anr 'anl))
									,(names-by 'lctNames1 "mz" zero eight '(Lsyl anl anr) 2)))))))))
		(define F
			(add-theorem F 'lctGoInd
				`((O NO P G I L C U Y T R E M Z S Q class) (bound i b m j k set) (hO "bytes_seq O NO") (hL "xSet L") (bC "yb_bits u40 C") (hU "xSet U")
					(hi "pAdd blv_up (Tb1 (Tb0 (Tb1 u2))) = I") (bI "yb_bits u40 I") ,@list-hyps
					(hc "pr C (yb_code U) e. G") (hg "blv_goes G (sxd_from1 L) U E") (ha "lct_args O Y u8 L R E M Q"))
				"lct_goes O P G (yb_jumpInd C (sxd_from1 L)) Y T (lct_record I mz E mz C mz mz mz R) Z S Q"
				(note (reads-list 'bI z 'bE z 'bC z z z)
					(note '(Lsyl ha (Lsyl anr anr))
						(ends 2 `(xSetP ,(num 9) (xSetP (lctSetOf bC) ,(from1-set 'hL)))
							`(Lsyl (lctEndInd ,(from1-set 'hL) (lctSetOf bC) hU (lctSetOf bE))
								(iand (iand (La1i mEqId) (La1i (iani hc hg))) (iand (mpbird (La1i (ax_mp hi lctPutC)) ,(on 'anl 'anr 'anl))
									,(names-by 'lctNames1 "mz" zero eight '(Lsyl anl anr) 2)))))))))
		(define F
			(add-theorem F 'lctGoExit
				`((O NO P G I C Y T R Z S class) (bound i b m j k set) (hO "bytes_seq O NO") (bC "yb_bits u40 C")
					(hi "pAdd blv_up (Tb0 (Tb1 (Tb1 u2))) = I") (bI "yb_bits u40 I") (hw "pNat Z") (hq "pAdd Y u40 = Z") (hs "pAdd T u1 = S")
					(hc "pr C (yb_bv u40) e. G"))
				"lct_goes O P G (linux_amd64_exit C) Y T (lct_record I mz mz mz C mz mz mz R) Z S R"
				(let ((k-set `(xSetP ,(num 4) (xSetP ,(num 3) (lctSetOf bC)))))
					(note `(Lsyl (!! lctReadNone i b m j k hO bI ,z ,z bC ,z ,z ,z hw hq hs) (iand anr (Lsyl anr anl)))
						`(iand (iand (La1i ,k-set) ,(on 'anr 'anr 'anr)) (iand ,(on 'anr 'anr 'anl)
							(Lsyl lctEndRule (iand
								(Lsyl (lctEndExit (lctSetOf bC)) (iand (La1i mEqId) (iand (La1i hc) (mpbird (La1i (ax_mp hi lctPutC)) (Lsyl anl anr)))))
								(iand (iand (Lsyl lctAtSet ,(nats 1)) ,(on 'anl 'anl 'anl)) (iand (La1i ,k-set) (Lsyl lctAtSet (iand (Lsyl anl (Lsyl lctNats ,(on 'anr 'anr 'anl))) ,(on 'anr 'anr 'anr)))))))))))))
		(theorem F lctSizeC ((O U R E N V class)) "E = N -> (blv_record O U R E V <-> blv_record O U R N V)" by-congr)
		(define F
			(add-theorem F 'lctGoNew
				`((O NO P G L A B J D L2 E1 E2 Y T R M1 R1 E M Z S Q class) (bound i b m j k set) (hO "bytes_seq O NO") (hL "xSet L") (hL2 "xSet L2")
					(bA "yb_bits u40 A") (bB "yb_bits u40 B") (bJ "yb_bits u40 J") (bD "yb_bits u40 D") (b1 "yb_bits u40 E1") (h2 "xSet E2")
					(bI "yb_bits u40 (Tb1 (Tb1 (Tb1 (Tb1 u4))))") ,@list-hyps (hj "pAdd u8 E1 = M1") (he "pAdd E1 E2 = E")
					(hx "pr A (yb_bv u40) e. G") (hy "pr B (yb_bv u40) e. G") (hg "blv_blockGoes P G J (sxd_from1 (sxd_from1 L)) (ms E1)")
					(hg2 "blv_blockGoes P G D (sxd_from1 L2) E2") (hf "lct_anyFirst P J") (ha "lct_args O Y u8 L R E1 M1 R1") (ha2 "lct_args O Y M1 L2 R1 E2 M Q"))
				"lct_goes O P G (yo_new A B J (sxd_from1 (sxd_from1 L)) D (sxd_from1 L2)) Y T (lct_record (Tb1 (Tb1 (Tb1 (Tb1 u4)))) mz E A B J D E1 R) Z S Q"
				(let* ((a (from1-set (from1-set 'hL))) (d (from1-set 'hL2)) (n (λ (x) (list 'lctSetOf x)))
						(k-set `(xSetP ,(num 12) (xSetP ,(n 'bA) (xSetP ,(n 'bB) (xSetP (xSetP ,(n 'bJ) ,a) (xSetP ,(n 'bD) ,d)))))))
					(note (reads-list 'bI z 'bE 'bA 'bB 'bJ 'bD 'b1)
						(note '(Lsyl ha (Lsyl anr anr))
							(note '(Lsyl ha2 (Lsyl anr anr))
								(ends 3 k-set
									`(Lsyl (lctEndNew ,(n 'bA) ,(n 'bB) ,(n 'bJ) ,a ,(n 'bD) ,d ,(n 'b1) h2)
										(iand (La1i (iani mEqId (iani hx hy))) (iand (La1i (iani hg (iani hg2 hf)))
											(iand (mpbird (La1i (ax_mp he lctSizeC)) ,(on 'anl 'anl 'anr 'anl))
												(iand ,(names-by 'lctNames2 "mz" zero eight '(Lsyl anl (Lsyl anr anl)) 3)
													,(names-by 'lctNames1 "E1" '(lctNatOf b1) 'hj '(Lsyl anl anr) 3)))))))))))))
	))
