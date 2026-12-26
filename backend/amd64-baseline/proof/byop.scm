# SAR by a number, the shifts by cl, and the count in rcx
(define-library (backend amd64-baseline proof byop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof does) c-code raw two)
		(only (backend amd64-baseline proof doesconst) octet rest branch)
		(only (backend amd64-baseline proof maskop) num8)
		(prefix (only (backend amd64-baseline proof countnum) F) backend/amd64-baseline/proof/countnum:)
		(prefix (only (backend amd64-baseline proof sxop) F) backend/amd64-baseline/proof/sxop:)
		(prefix (only (backend amd64-baseline proof bitalu) F) backend/amd64-baseline/proof/bitalu:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/byop"))
		(import-unit F backend/amd64-baseline/proof/countnum:F)
		(import-unit F backend/amd64-baseline/proof/sxop:F)
		(import-unit F backend/amd64-baseline/proof/bitalu:F)
		(define same '(La1i mEqId))
		(define (st . xs) (apply string-append xs))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define self (λ (p) p))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))
		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define (h d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))
		(define pow-nat '(La1i word_powNat))
		(define nat-aP '(La1i abl_pow2Nat))

		# -- SAR by a number

		(define (sar-of j c y) (st "(cpu_sar (x_reg R " j ") " c " " y #" /\ a64_arith R S " j " " y ")"))
		(def F abl_sarOp ((R S J C class) (dummy y set)) wff (st "E. y " (sar-of "J" "C" "y")))
		(theorem F abl_sarOpI ((R S J C class) (bound y set)) (st (sar-of "J" "C" "y") " -> abl_sarOp R S J C") '(!! iex y))
		(theorem F abl_sarOpBy ((R S J B C D Y V class)) (st #"(J = B /\ C = D) /\ Y = V -> (" (sar-of "J" "C" "Y") " <-> " (sar-of "B" "D" "V") ")") '(:steps (by congr)))
		(theorem F pub abl_goSar ((G wff) (N X W B C class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> ((a64_at W p u1 cpu_xC1 /\ cpu_two W p u2 cpu_xC0 (Tb1 (Tb1 u1)) B) /\ (a64_at W p (Tb1 u1) C /\ paLT C u40)) /\ (pNat B /\ pNat C)")
				(hs #"G -> E. s3 abl_sarOp r s3 B C") (hx #"G /\ abl_sarOp r s B C -> abl_go N X (pAdd p u4) s k"))
			#"G -> abl_go N X p r k"
			(let ((g (λ (p) `(Lsyl ,p ,(up 4)))) (its (λ path (apply pth (cons 'anr path)))) (given (λ (p) `(Lsyl ,p ,(pth 'anl 'anl)))))
				`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) ,(n 4)) hs
					(orrd (orld (orrd (orld ,(put 'b `(Lsyl ,(hc 'anr 'anl) anl) (put 'c `(Lsyl ,(hc 'anr 'anr) ,(up 2))
						`(Lmpd ,(at 3 1) (!! eximd y (exp (iand
							(iand (iand ,(g (hc 'anl 'anl 'anl)) (mpbird ,(cg 'congr_cpu_two same same same same same (at 4 2)) ,(g (hc 'anl 'anl 'anr))))
								(iand (mpbird ,(cg 'congr_a64_at same same same (at 4 3)) ,(g (hc 'anl 'anr 'anl))) (mpbird (Lsyl word_ltCongL ,(at 4 3)) ,(g (hc 'anl 'anr 'anr)))))
							(iand (mpbird (Lsyl abl_sarOpBy (iand (iand ,(at 4 2) ,(at 4 3)) ,same)) anr) (iand ,same ,same))))))))))))
					,(cases-ex `(Lmpd anr (Lsyl abl_regSarOf (Lsyl ,(hc 'anl 'anl) anl))) '(b c y)
						`(iand ,(its 'anr 'anr) (Lsyl (!! abl_sarOpI y) (mpbid (Lsyl abl_sarOpBy (iand (iand
							(Lsyl anr (Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(its 'anl 'anl 'anr) ,(given (hc 'anl 'anl 'anr)))))
							(bkM_atFun ,(its 'anl 'anr 'anl) ,(given (hc 'anl 'anr 'anl)))) ,same)) ,(its 'anr 'anl)))))
					hx)))
		(theorem F pub abl_sarExists ((J C V class) (r set) (bound s set)) #"(abl_dest J /\ pNat V) /\ cpu_sar (x_reg r J) C V -> E. s abl_sarOp r s J C"
			`(Lmpd (Lsyl (!! abl_exArith j v s) (iand (Lsyl anl anl) (Lsyl abl_natSet (Lsyl anr anl)))) (!! eximd s (exp
				,(put 'y `(Lsyl ,(pth 'anl 'anr) anl) `(mpbird (Lsyl abl_sarOpBy (iand (iand ,same ,same) anr)) (iand ,(pth 'anl 'anl 'anr) (Lsyl anr anl))))))))
		(theorem F abl_sarOne ((X C V Y class)) #"((x_word X /\ pNat C) /\ (pNat V /\ cpu_sar X C V)) /\ cpu_sar X C Y -> Y = V /\ pNat Y"
			(let* ((nx (pth 'anl 'anl 'anl 'anl)) (nc (pth 'anl 'anl 'anr)) (nv (pth 'anl 'anr 'anl)) (vv (pth 'anl 'anr 'anr))
					(word (λ (p) `(Lsyl abl_sarWord (iand (Lsyl anl anl) ,p)))) (to (λ (ny p) `(Lsyl abl_sarTo (iand (iand (iand ,nx ,ny) ,nc) ,p)))) (ny `(Lsyl anl ,(word 'anr))))
				`(iand ,(mp* 'abp_sarOne `(iand ,nx (iand (Lsyl abl_wordBits ,(word 'anr)) (Lsyl abl_wordBits ,(word vv)))) (to ny 'anr) (to nv vv)) ,ny)))
		(theorem F pub abl_sarLeaves ((R S J C V class))
			#"((x_word (x_reg R J) /\ pNat C) /\ (pNat V /\ cpu_sar (x_reg R J) C V)) /\ abl_sarOp R S J C -> abl_spare J R S /\ x_reg S J = V"
			(cases-ex 'anr '(y)
				`(Lsyl abl_bitAlu (iand (iand (orld ,same) ,(pth 'anl 'anl 'anr 'anl)) (iand (Lsyl anl (Lsyl abl_sarOne (iand (Lsyl anl anl) (Lsyl anl anr)))) (Lsyl anr anr))))))

		# -- The value of a shift by cl

		(def F abl_clVal ((G X C Y class) (dummy t set)) wff
			(st #"(G = u4 /\ Y = a64_wrap (pMul X (a64_pow2 C)) \/ G = Tb1 u2 /\ E. t ((pNat Y /\ (pNat t /\ paLT t (a64_pow2 C))) /\ X = pAdd (pMul Y (a64_pow2 C)) t)) \/ "
				#"G = Tb1 (Tb1 u1) /\ cpu_sar X C Y"))
		(theorem F abl_clValBy ((G X C Y H Z D V class)) #"(G = H /\ X = Z) /\ (C = D /\ Y = V) -> (abl_clVal G X C Y <-> abl_clVal H Z D V)" '(:steps (by congr)))
		# the 3 cases of the value in the proof P, each in the context /\ the case
		(define (three p a b c) `(Lmpd (Lsyl abl_clCases ,p) (eord (eord (exp ,a) (exp ,b)) (exp ,c))))
		(def F local abl_clRight ((X C Y class) (dummy t set)) wff #"E. t ((pNat Y /\ (pNat t /\ paLT t (a64_pow2 C))) /\ X = pAdd (pMul Y (a64_pow2 C)) t)")
		(theorem F abl_clCases ((G X C Y class))
			#"abl_clVal G X C Y -> (G = u4 /\ Y = a64_wrap (pMul X (a64_pow2 C)) \/ G = Tb1 u2 /\ abl_clRight X C Y) \/ G = Tb1 (Tb1 u1) /\ cpu_sar X C Y" 'Lid)
		(theorem F abl_rightDiv ((X C Y class) (bound t set)) #"pNat C /\ abl_clRight X C Y -> pNat Y /\ word_div X (pow2 C) Y"
			(cases-ex 'anr '(t) `(iand ,(pth 'anr 'anl 'anl) (Lsyl abl_sarDiv (iand (Lsyl anl anl) anr)))))
		(theorem F abl_clOne ((G X C V Y class)) #"((x_word X /\ pNat C) /\ (pNat V /\ abl_clVal G X C V)) /\ abl_clVal G X C Y -> Y = V /\ pNat Y"
			(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (v '(Lsyl anr (Lsyl anr anl))) (y '(Lsyl anr anr))
					(other (λ (i j) `(sylc absurd (La1i ,(bkM-ne i j)) ,(tr (sym '(Lsyl anl (Lsyl anr anl))) '(Lsyl anl anr)))))
					(quot (λ (p) `(Lsyl (!! abl_rightDiv t) (iand ,(g 'anl 'anl 'anr) ,p)))))
				(three (pth 'anl 'anr 'anr)
					(three '(Lsyl anr anl) `(iand ,(tr y (sym v)) (mpbird (Lsyl bNatCong ,y) (La1i abl_wrapNat))) (other 4 5) (other 4 7))
					(three '(Lsyl anr anl) (other 5 4)
						`(iand (Lsyl abw_divOne (iand (iand ,pow-nat (iand (Lsyl anl ,(quot y)) ,(g 'anl 'anr 'anl))) (iand (Lsyl anr ,(quot y)) (Lsyl anr ,(quot v))))) (Lsyl anl ,(quot y))) (other 5 7))
					(three '(Lsyl anr anl) (other 7 4) (other 7 5) `(Lsyl abl_sarOne (iand (iand ,(g 'anl 'anl) (iand ,(g 'anl 'anr 'anl) ,v)) ,y))))))
		# by 0
		(theorem F abl_powNone ((C class)) #"C = mz -> pow2 C = ms mz" `(mEqTrd abp_pwC (La1i (ax_mp ,(nat 2) word_powZero))))
		(theorem F abl_natNone ((C class)) #"C = mz -> pNat C" '(mpbird bNatCong (La1i pZeroNat)))
		(theorem F abl_divSelf ((X C class)) #"pNat X /\ C = mz -> word_div X (pow2 C) X"
			`(Lsyl abw_divI (iand (La1i pZeroNat) (iand (Lsyl abpT_pwPos (Lsyl abl_natNone anr))
				,(tr `(Dadd02 (sylc pMulNat anl ,pow-nat)) '(Lsyl Tmuleq2 (Lsyl abl_powNone anr)) '(Dmul12 anl))))))
		(theorem F abl_sarSelf ((X C class) (bound u v set)) #"x_word X /\ C = mz -> yb_sar u40 C X X"
			(let ((div (λ (p) `(Lsyl abl_divSelf (iand ,p (Lsyl anr ,(up 2)))))))
				`(casesda
					,(cases-ex '(Lsyl (mpbird (La1i abl_to64) anr) (Lsyl anl anl)) '(u)
						(let ((nu '(Lsyl indNatCv (Lsyl anl anr))))
							`(Lsyl abw_sarUp (orrd (iand (Lsyl anr anl) (Lsyl (!! iex u) ,(put 'v nu
								`(iand (iand (iand (Lsyl ,nu anl) (mpbird (Lsyl bNatCong anr) (Lsyl ,nu anl))) (iand (Lsyl (Lsyl anr anr) anl) ,(tr '(Lsyl Taddeq2 anr) '(Lsyl (Lsyl anr anr) anl))))
									(mpbird (Lsyl abl_quotIs anr) (Lsyl abl_divSelf (iand (Lsyl ,nu anl) (Lsyl anr ,(up 3)))))))))))))
					(Lsyl abw_sarUp (orld (iand anr (Lsyl abl_divSelf (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anr anl)))))))))
		(theorem F abl_clNone ((G X C V class)) #"((x_word X /\ C = mz) /\ pNat V) /\ abl_clVal G X C V -> V = X"
			(let* ((g (λ path `(Lsyl ,(apply pth path) anl))) (nx (g 'anl 'anl 'anl 'anl)) (none (g 'anl 'anl 'anr)) (nc `(Lsyl abl_natNone ,none)) (nv (g 'anl 'anr)) (it '(Lsyl anr anr))
					(quot `(Lsyl (!! abl_rightDiv t) (iand ,nc ,it))))
				(three 'anr
					(tr it `(Lsyl bkM_wrapCong ,(tr `(Lsyl Tmuleq2 ,(tr `(Lsyl abp_pow2Eq ,nc) `(Lsyl abl_powNone ,none))) `(Dmul12 ,nx))) `(sylc bkM_wrapId ,nx ,(g 'anl 'anl 'anl 'anr)))
					`(Lsyl abw_divOne (iand (iand ,pow-nat (iand ,nv ,nx)) (iand (Lsyl anr ,quot) (Lsyl abl_divSelf (iand ,nx ,none)))))
					(let ((word (g 'anl 'anl 'anl)))
						(mp* 'abp_sarOne `(iand ,nx (iand (Lsyl abl_wordBits (Lsyl abl_sarWord (iand (iand ,word ,nc) ,it))) (Lsyl abl_wordBits ,word)))
							`(Lsyl abl_sarTo (iand (iand (iand ,nx ,nv) ,nc) ,it)) `(Lsyl (!! abl_sarSelf u v) (iand ,word ,none)))))))

		# -- The shift by cl

		(define (by-of g j c y)
			(st "((pNat " c #" /\ paRem (x_reg R x_rcx) u40 " c #") /\ (" c #" = mz /\ S = R \/ ~ " c #" = mz /\ a64_arith R S " j " " y #")) /\ abl_clVal " g " (x_reg R " j ") " c " " y))
		(def F abl_byOp ((R S G J class) (dummy c y set)) wff (st "E. c E. y (" (by-of "G" "J" "c" "y") ")"))
		(theorem F abl_byOpI ((R S G J class) (bound c y set)) (st "(" (by-of "G" "J" "c" "y") ") -> abl_byOp R S G J") '(Lsyl (!! iex c) (!! iex y)))
		(theorem F abl_byOpBy ((R S G M J B C D Y V class))
			(st #"(G = M /\ J = B) /\ (C = D /\ Y = V) -> (" (by-of "G" "J" "C" "Y") " <-> " (by-of "M" "B" "D" "V") ")") '(:steps (by congr)))
		(theorem F abl_byOpG ((R S G M J class)) "G = M -> (abl_byOp R S G J <-> abl_byOp R S M J)" '(:steps (by congr)))
		(theorem F abl_byPut ((R S G J C V class)) (st #"(pNat C /\ pNat V) /\ (" (by-of "G" "J" "C" "V") ") -> abl_byOp R S G J")
			(put 'c '(Lsyl anl anl) (put 'y '(Lsyl anr (Lsyl anl anl)) `(mpbird (Lsyl abl_byOpBy (iand (iand ,same ,same) (iand ,(at 2 1) anr))) (Lsyl anr ,(up 2))))))
		(define kinds-in #"(G = u4 /\ Y = a64_wrap (pMul X (a64_pow2 C)) \/ G = Tb1 u2 /\ E. t ((pNat Y /\ (pNat t /\ paLT t (a64_pow2 C))) /\ X = pAdd (pMul Y (a64_pow2 C)) t)) \/ G = Tb1 (Tb1 u1) /\ cpu_sar X C Y")
		(theorem F abl_clValIs ((G X C Y class) (bound t set)) (st "abl_clVal G X C Y <-> " kinds-in) 'biid)
		(theorem F pub abl_goBy ((G wff) (N X W M B class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_at W p u1 cpu_xD3 /\ cpu_two W p u2 cpu_xC0 M B) /\ (pNat M /\ pNat B)")
				(hs #"G -> E. s3 abl_byOp r s3 M B") (hx #"G /\ abl_byOp r s M B -> abl_go N X (pAdd p (Tb1 u1)) s k"))
			#"G -> abl_go N X p r k"
			(let* ((g (λ (p) `(Lsyl ,p ,(up 4)))) (its (λ path (apply pth (cons 'anr path))))
					(does (λ path `(Lsyl ,(apply pth path) (mpbird (Lsyl abl_byOpBy (iand (iand ,(at 4 2) ,(at 4 3)) (iand ,same ,same))) anr)))))
				`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) ,(n 3)) hs
					(orrd (orld (orrd (orrd ,(put 'g `(Lsyl ,(hc 'anr 'anl) anl) (put 'b `(Lsyl ,(hc 'anr 'anr) ,(up 2))
						`(Lmpd ,(at 3 1) (!! eximd c (!! eximd y (exp (iand
							(iand (iand ,(g (hc 'anl 'anl)) (mpbird ,(cg 'congr_cpu_two same same same same (at 4 2) (at 4 3)) ,(g (hc 'anl 'anr)))) ,(does 'anl 'anl))
							(iand (iand (iand ,same ,same) ,(does 'anl 'anr)) (mpbid (La1i (!! abl_clValIs t)) ,(does 'anr))))))))))))))
					,(cases-ex `(Lmpd anr (Lsyl abl_regShiftClOf (Lsyl (Lsyl anl hc) anl))) '(g b c y)
						`(iand ,(its 'anr 'anl 'anl) (Lsyl (!! abl_byOpI c y) (mpbid (Lsyl abl_byOpBy (iand
								(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(its 'anl 'anl 'anr) (Lsyl ,(hc 'anl 'anr) ,(pth 'anl 'anl)))) (iand ,same ,same)))
							(iand (iand ,(its 'anl 'anr) ,(its 'anr 'anl 'anr)) (mpbird (La1i (!! abl_clValIs t)) ,(its 'anr 'anr)))))))
					hx)))
		(theorem F abl_spareCg ((D R S T class)) "S = T -> (abl_spare D R S <-> abl_spare D R T)" '(:steps (by congr)))
		(define by-ready (st #"((x_word (x_reg R J) /\ (pNat C /\ paRem (x_reg R x_rcx) u40 C)) /\ (pNat V /\ abl_clVal G (x_reg R J) C V))"))
		(theorem F abl_byLeaves ((R S G J C V class)) (st by-ready #" /\ abl_byOp R S G J -> abl_spare J R S /\ x_reg S J = V")
			(cases-ex 'anr '(c y)
				(let* ((g (λ (d . path) `(Lsyl ,(apply pth (cons 'anl path)) ,(up d)))) (nc (λ (d) (g d 'anl 'anr 'anl)))
						(c-is (mp* 'word_remUnique (n 64) (pth 'anr 'anl 'anl 'anl) (nc 1) (pth 'anr 'anl 'anl 'anr) (g 1 'anl 'anr 'anr)))
						(one `(Lsyl abl_clOne (iand (iand (iand ,(g 1 'anl 'anl) ,(nc 1)) ,(g 1 'anr)) (mpbid (Lsyl abl_clValBy (iand (iand ,same ,same) (iand ,c-is ,same))) (Lsyl anr anr))))))
					(split (pth 'anr 'anl 'anr)
						`(iand (mpbird (Lsyl abl_spareCg (Lsyl anr anr)) (La1i abl_spareSame))
							,(tr (cg 'congr_x_reg '(Lsyl anr anr) same)
								(sym `(Lsyl abl_clNone (iand (iand (iand ,(g 2 'anl 'anl) ,(tr (sym `(Lsyl ,c-is anl)) '(Lsyl anl anr))) ,(g 2 'anr 'anl)) ,(g 2 'anr 'anr))))))
						`(Lsyl abl_bitAlu (iand (iand (orld ,same) ,(g 2 'anr 'anl)) (iand (Lsyl (Lsyl anl ,one) anl) (Lsyl anr anr))))))))
		(theorem F abl_byExists ((G J C V class) (r set) (bound s set))
			#"((x_word (x_reg r J) /\ (pNat C /\ paRem (x_reg r x_rcx) u40 C)) /\ (pNat V /\ abl_clVal G (x_reg r J) C V)) /\ abl_dest J -> E. s abl_byOp r s G J"
			(let* ((g (λ (d . path) `(Lsyl ,(apply pth (cons 'anl path)) ,(up d))))
					(put-it (λ (step) `(Lsyl abl_byPut (iand (iand ,(g 2 'anl 'anr 'anl) ,(g 2 'anr 'anl)) (iand (iand ,(g 2 'anl 'anr) ,step) ,(g 2 'anr 'anr)))))))
				`(casesda
					(!! abl_put s (La1i xSetS) ,(put-it '(orld (iand (Lsyl anr anl) anr))))
					(Lmpd (Lsyl (!! abl_exArith j v s) (iand (Lsyl anr anl) (Lsyl abl_natSet ,(g 1 'anr 'anl)))) (!! eximd s (exp ,(put-it '(orrd (iand (Lsyl anr anl) anr)))))))))
		(theorem F pub abl_doBy ((G wff) (N X V E L T M D J C U class) (r k set) (bound s set)
				(hr #"G -> ((abl_num M /\ nat_lt M (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True) /\ abl_num D) /\ ((x_word (x_reg r (natv D)) /\ (pNat C /\ paRem (x_reg r x_rcx) u40 C)) /\ (pNat U /\ abl_clVal (natv M) (x_reg r (natv D)) C U))")
				(hx #"G /\ (abl_spare (natv D) r s /\ x_reg s (natv D) = U) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_by M D J) r k"
			(let* ((hn (λ path `(Lsyl (Lsyl ,(apply pth (cons 'anl path)) hr) anl))) (rw (raw 'abl_raw3)) (obs (fst rw)) (num-m (hn 'anl 'anl)) (num-d (hn 'anr))
					(rex `(mpbid (sylc abs_wObCg ,same (Lsyl abl_rexLow (Lsyl (Lsyl anl hr) anl))) ,(fst obs))))
				`(!! abl_doesI i p (!! abl_goBy s s3 ,c-code
					(iand (iand ,(octet 1 (fst (snd obs)) (sxb-natv #xD3)) ,(two 192 2 `(iand ,num-m ,num-d) rex (snd (snd obs))))
						(iand (Lsyl natvNat (Lsyl anl ,num-m)) (Lsyl natvNat (Lsyl anl ,num-d))))
					(Lsyl (!! abl_byExists s3) (iand (Lsyl (Lsyl anr hr) anl) (Lsyl abl_destOf ,num-d)))
					,(rest (n 3) (snd rw) same '(Lsyl hx (iand (Lsyl anl anl) (Lsyl abl_byLeaves (iand (Lsyl (Lsyl anr hr) (Lsyl anl anl)) anr)))))))))

		# -- The count

		(define and-words #"((x_word A /\ x_word B) /\ (x_word U /\ abp_isAnd u40 A B U))")
		(theorem F abl_andFree ((D R S J A B U class) (bound y set))
			(st "(abl_free J D /\\ " and-words #") /\ (x_reg R J = A /\ cpu_quadOp R S cpu_x23 J B) -> abl_spare D R S /\ x_reg S J = U")
			(cases-ex '(Lsyl (!! abl_andOf y) (Lsyl anr anr)) '(y)
				`(Lsyl abl_bitAlu (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anr 'anl 'anl))
					(iand (Lsyl abl_andOne (iand ,(pth 'anl 'anl 'anr) (mpbid ,(cg 'congr_cpu_and (pth 'anl 'anr 'anl) same same) (Lsyl anl anr)))) (Lsyl anr anr))))))
		(theorem F abl_countCg ((W K B V X class)) #"W = K /\ V = X -> (abl_countAs W B V <-> abl_countAs K B X)" '(:steps (by congr)))
		(theorem F pub abl_doCount ((G wff) (N X V E L T Q W Z J B D class) (r k set) (bound s set)
				(hr #"G -> abl_has L Q r k Z B /\ (sx_isNat W /\ yb_wide (natv W))")
				(hx #"G /\ (abl_spare D r s /\ abl_countAs (natv W) B (x_reg s x_rcx)) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_count Q W Z J) r k"
			(let* ((is32 `(La1i ,(sxb-isnat 32))) (nW (h 1 'anr 'anl)) (eqv `(sylc sxa_eqV ,nW ,is32)) (one (fst (num8 1))) (at-1 (cg 'congr_x_reg same (sxb-natv 1)))
					(w32 (tr `(Lsyl natvEq (mpbid ,eqv anr)) (sxb-natv 32)))
					(w64 `(Lmpd ,(h 1 'anr 'anr) (eord
						(exp (sylc absurd ,(at 2 1) (mpbird (Lsyl ,eqv anl) ,(mp* 'natvInj `(Lsyl ,nW anl) is32 (tr 'anr (sym (sxb-natv 32))))))) (exp anr))))
					(in (λ (p) (mp* 'bl_movEq same same same p))) (free `(orrd (orrd (orld ,(sxb-natv 1)))))
					(moved (λ (d i) `(Lsyl abl_spareMov (iand (iand ,free ,(h d 'anl 'anl 'anl)) ,(at d i)))))
					(low31 (λ (top) `(mpbird (Lsyl word_ltCongL ,(sxb-natv 31)) (La1i ,(lt 31 top))))) (op (cg 'congr_cpu_quadOp same same (sxb-natv #x23) same (sxb-natv 31)))
					# with the rest by 32, the third hypothesis
					(c (λ (d . path) `(Lsyl ,(apply pth path) ,(at d 2))))
					(words (λ (d) `(iand (iand ,(h d 'anl 'anl) (La1i (iani ,(nat 31) ,(lt 31 (expt 2 64))))) (iand ,(c d 'anl) ,(c d 'anr 'anl)))))
					(done `(iand (Lsyl abl_movHas ,(at 4 3)) (mpbid ,op anr))) (did `(Lsyl (!! abl_andFree y) (iand (iand ,free ,(words 4)) ,done))))
				`(casesd
					,(branch 'ws_ifT in (cases-ex `(Lsyl (!! abl_count32 c) ,(h 1 'anl 'anl 'anl)) '(c) `(!! abl_doOpMov u (iand ,one ,(h 2 'anl))
						(!! abl_doImm s s3
							(iand (iand (iand ,(num8 4) (iand (La1i ,(sxb-isnat #x23)) (orld (orrd (orrd (iand ,(sxb-natv 4) ,(sxb-natv #x23))))))) ,one)
								(iand (Lsyl abl_fourQuad (iand (La1i ,(sxb-isnat 31)) ,(low31 (expt 2 32)))) ,(low31 (expt 2 31))))
							(mpbird (!! exeqd s3 ,op) (Lsyl (!! abl_exAnd s3 y) (iand ,(words 3) (iand (Lsyl abl_destOf ,one) (Lsyl abl_movHas anr)))))
							(Lsyl hx (iand ,(up 4) (iand (Lsyl abl_spareTrans (iand ,(moved 4 3) (Lsyl anl ,did)))
								(mpbird (Lsyl abl_countCg (iand (Lsyl ,w32 ,(up 3)) ,(tr (sym at-1) `(Lsyl anr (Lsyl (!! abl_andDoes y) (iand ,(words 4) ,done)))))) ,(c 4 'anr 'anr)))))))))
					,(branch 'ws_ifF in `(!! abl_doOpMov s (iand ,one ,(h 1 'anl))
						(Lsyl hx (iand ,(up 2) (iand ,(moved 2 2)
							(mpbird (Lsyl abl_countCg (iand (Lsyl ,w64 anl) ,(tr (sym at-1) '(Lsyl abl_movHas anr)))) (iand ,(h 2 'anl 'anl 'anl) (orrd (iand ,same ,same))))))))))))
))
