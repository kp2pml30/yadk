# Transpiled once from R3.2.3/a64/sem.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 a64 sem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 a64 model) F) R3.2.3/a64/model:))
	(export F bkM-nat bkM-suc bkM-add bkM-lt bkM-ne bkM-mul bkM-gap bkM-ab bkM-exLd bkM-exSt bkM-pj bkM-exp bkM-views bkM-cl1 bkM-clash bkM-brs bkM-tgt bkM-bit0 bkM-eexs bkM-hit bkM-hg bkM-bd bkM-rr bkM-id bkM-absTg bkM-absL bkM-idxTg bkM-ks)
	(begin
		(define F (unit "R3.2.3/a64/sem"))
		(import-unit F R3.2.3/a64/model:F)
		(define (bkM-nat n)
			(if (= n 0) 'pZeroNat (list (if (= (modulo n 2) 0) 'gd0 'gd1) (bkM-nat (quotient n 2)))))
		(define (bkM-suc n)
			(if (= n 0) '(Teqcom Tb10)
				(if (= (modulo n 2) 0) (list 'Tsucb0 (bkM-nat (quotient n 2)))
					(list 'Teqtr (list 'Tsucb1 (bkM-nat (quotient n 2)))
						(list 'Tb0eq (bkM-suc (quotient n 2)))))))
		(define (bkM-add a b)
			(if (= a 0) (list 'Tadd01 (bkM-nat b))
				(if (= b 0) (list 'Tadd0 (bkM-nat a))
					(let*
						((x (quotient a 2)) (y (quotient b 2)) (i (modulo a 2)) (j (modulo b 2))
							(nx (bkM-nat (quotient a 2))) (ny (bkM-nat (quotient b 2))))
						(if (= i 0)
							(if (= j 0) (list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (bkM-add x y)))
								(list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (bkM-add x y))))
							(if (= j 0) (list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (bkM-add x y)))
								(list 'Teqtr (list 'Taddb11 nx ny) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (bkM-add x y)) (bkM-suc (+ x y)))))))))))
		(define (bkM-lt a b)
			(let* ((d (- (- b a) 1)))
				(list 'gLt (bkM-nat d) (list 'Teqtr (list 'Taddeq1 (bkM-suc a)) (bkM-add (+ a 1) d)))))
		(define (bkM-ne a b)
			(if (< a b) (list 'lit_lessNe (bkM-nat a) (bkM-lt a b))
				(list 'mt 'Teqcom (list 'lit_lessNe (bkM-nat b) (bkM-lt b a)))))
		(define (bkM-mul m n)
			(if (= n 0) (list 'Tmul0 (bkM-nat m))
				(if (= m 0) (list 'Tmul01 (bkM-nat n))
					(if (= n 1) (list 'Teqtr '(Tmuleq2 Tb10) (list 'Tmul12 (bkM-nat m)))
						(let* ((b (quotient n 2)))
							(let*
								((ev (list 'Teqtr (list 'Tmuladd (bkM-nat m) (bkM-nat b) (bkM-nat b)) (list 'Tb0eq (bkM-mul m b)))))
								(if (= (modulo n 2) 0) ev (list 'Teqtr (list 'TmulS2 (bkM-nat m) (bkM-nat (* 2 b))) (list 'Teqtr (list 'Taddeq1 ev) (bkM-add (* m (* 2 b)) m))))))))))
		(define (bkM-gap b w c) (list 'Teqtr (list 'Taddeq1 (bkM-add b w)) (bkM-add (+ b w) (- c (+ b w)))))
		(theorem F bkM_atFun
			((G wff) (M P K X Y class) (hx #"G -> a64_at M P K X") (hy #"G -> a64_at M P K Y"))
			#"G -> X = Y"
			'(sylc Teqtr3 (Lsyl anr hx) (Lsyl anr hy)))
		# Octet `K` at `P` is `B + v` for some `v < W`
		(def F local bkM_rg ((M P K B W class) (dummy v set)) wff
			#"E. v ((pNat v /\ paLT v W) /\ a64_at M P K (pAdd B v))")
		(theorem F bkM_rgI
			((G wff) (M P K B W V class) (nv #"G -> pNat V") (lt #"G -> paLT V W")
				(h #"G -> a64_at M P K (pAdd B V)"))
			#"G -> bkM_rg M P K B W"
			(fresh
				'(!! opsUseNat v nv @ Lsyl (!! iex v) @ iand
					(iand (Lsyl indNatCv anrl) (mpbird (Lsyl word_ltCongL anrr) (anwl lt)))
					(mpbird (aneq2d @ Lsyl Teqeq2 @ Taddeq2d anrr) (anwl h)))))
		# Disjoint ranges at one octet
		(theorem F bkM_clash
			((G Z wff) (M P K B W C U D class) (nb #"pNat B") (nw #"pNat W") (nd #"pNat D")
				(e #"pAdd (pAdd B W) D = C") (h1 #"G -> bkM_rg M P K B W") (h2 #"G -> bkM_rg M P K C U"))
			#"G -> Z"
			(mm1-proof
				(let*
					((nv '(Lsyl anll (Lsyl anr anl))) (lt '(Lsyl anlr (Lsyl anr anl))) (nu '(Lsyl anll anr))
						(nDu `(sylc pAddNat (La1i nd) ,nu)) (nWDu `(sylc pAddNat (La1i nw) ,nDu))
						(eqv
							`(mEqTrd (bkM_atFun (Lsyl anr (Lsyl anr anl)) (Lsyl anr anr))
								(mEqTrd (La1i (Taddeq1 (Teqcom e))) (mEqTrd (Daddass (sylc pAddNat (La1i nb) (La1i nw)) (La1i nd) ,nu) (Daddass (La1i nb) (La1i nw) ,nDu))))))
					(fresh
						`(!! opsUse v h1
							(!! opsUse u (anwl h2)
								(word_noUp ,nv ,nDu ,lt (opsSym (Lmpd ,eqv (Lmpd (La1i nb) (sylc word_cancel ,nv ,nWDu)))))))))))
		# Fields: REX `4 R + B < 8`, ModRM `8 G + E < 64`, `8 L + 4 < 64`
		(theorem F bkM_addLtD
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (lt #"G -> paLT B C"))
			#"G -> paLT (pAdd A B) (pAdd A C)"
			(fresh
				'(!! opsUse k lt @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(Lsyl Taddeq1 (opsSym (DaddS2 (anwl na) (anwl nb)))) @ mEqTrd
					(Daddass (anwl na) (Lsyl pSuccNat (anwl nb)) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr))))
		(theorem F bkM_lt02 () #"paLT mz u2"
			(bkM-lt 0 2))
		(theorem F bkM_lt12 () #"paLT u1 u2"
			(bkM-lt 1 2))
		(theorem F bkM_lt24 () #"paLT u2 u4"
			(bkM-lt 2 4))
		(theorem F bkM_lt28 () #"paLT u2 u8"
			(bkM-lt 2 8))
		(theorem F bkM_m41 () #"pMul u4 u1 = u4"
			'(Teqtr (Tmuleq2 Tb10) (Tmul12 tu4)))
		(theorem F bkM_a44 () #"pAdd u4 u4 = u8"
			(bkM-add 4 4))
		(theorem F bkM_bit ((G wff) (H class) (h #"G -> a64_bit H")) #"G -> pNat H /\ paLT H u2"
			'(Lmpd h @ eord
				(exp @ iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat))
					(mpbird (Lsyl word_ltCongL anr) (La1i bkM_lt02)))
				(exp @ iand (mpbird (Lsyl bNatCong anr) (La1i tu1))
					(mpbird (Lsyl word_ltCongL anr) (La1i bkM_lt12)))))
		(theorem F bkM_rexV ((G wff) (R B class) (hr #"G -> a64_bit R") (hb #"G -> a64_bit B"))
			#"G -> pNat (pAdd (pMul u4 R) B) /\ paLT (pAdd (pMul u4 R) B) u8"
			(let*
				((nB '(Lsyl anl (bkM_bit hb))) (lB '(Lsyl anr (bkM_bit hb)))
					(e0
						`(mEqTrd (Lsyl Taddeq1 (mEqTrd (Tmuleq2d anr) (La1i (Tmul0 tu4)))) (Dadd01 (anwl ,nB))))
					(e1 '(Lsyl Taddeq1 (mEqTrd (Tmuleq2d anr) (La1i bkM_m41)))))
				`(Lmpd hr
					(eord
						(exp
							(iand (mpbird (Lsyl bNatCong ,e0) (anwl ,nB))
								(mpbird (Lsyl word_ltCongL ,e0) (Lmpd (La1i bkM_lt28) (sylc ordTrans (anwl ,nB) (anwl ,lB))))))
						(exp
							(iand (mpbird (Lsyl bNatCong ,e1) (sylc pAddNat (La1i tu4) (anwl ,nB)))
								(mpbird (Lsyl word_ltCongL ,e1) (mpbid (La1i (ordLtCongR bkM_a44)) (bkM_addLtD (La1i tu4) (anwl ,nB) (Lmpd (La1i bkM_lt24) (sylc ordTrans (anwl ,nB) (anwl ,lB))))))))))))
		(theorem F bkM_digGap
			((T wff) (B H R S K M class) (m #"T -> pNat M") (b #"T -> pNat B") (h #"T -> pNat H")
				(r #"T -> pNat R") (s #"T -> pNat S") (gapB #"T -> pAdd (ms B) R = M")
				(gapH #"T -> pAdd (ms H) S = K"))
			#"T -> paLT (pAdd B (pMul M H)) (pMul M K)"
			'(word_ltI (sylc pAddNat r (sylc pMulNat m s)) @ mEqTrd
				(Lsyl Taddeq1 (opsSym (DaddS1 b (sylc pMulNat m h)))) @ mEqTrd
				(Dadd4 (Lsyl pSuccNat b) (sylc pMulNat m h) r (sylc pMulNat m s)) @ mEqTrd
				(Taddeqd gapB (opsSym (Dmuladd m h s))) @ mEqTrd
				(Daddcom m (sylc pMulNat m (sylc pAddNat h s))) @ mEqTrd
				(opsSym (DmulS2 m (sylc pAddNat h s))) @ Lsyl Tmuleq2 (mEqTrd (opsSym (DaddS1 h s)) gapH)))
		(theorem F bkM_dig ((M B H K class))
			#"pNat M -> pNat B -> paLT B M -> pNat H -> paLT H K -> paLT (pAdd (pMul M H) B) (pMul M K)"
			(fresh
				'(exp @ exp @ exp @ exp @ !! opsUse r anllr @ !! opsUse s (anwl anr) @ mpbid
					(Lsyl word_ltCongL
						(Daddcom (anwl (anwl an3lr)) (sylc pMulNat (anwl (anwl an4l)) (anwl (anwl anlr))))) @
					bkM_digGap (anwl (anwl an4l)) (anwl (anwl an3lr)) (anwl (anwl anlr))
					(anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl) (anwl anrr) anrr)))
		(theorem F bkM_m88 () #"pMul u8 u8 = u40"
			(bkM-mul 8 8))
		(theorem F bkM_lt48 () #"paLT u4 u8"
			(bkM-lt 4 8))
		(theorem F bkM_modrmV ((G wff) (B D class) (hb #"G -> a64_low B") (hd #"G -> a64_low D"))
			#"G -> pNat (pAdd (pMul u8 B) D) /\ paLT (pAdd (pMul u8 B) D) u40"
			'(iand (sylc pAddNat (sylc pMulNat (La1i tu8) (Lsyl anl hb)) (Lsyl anl hd))
				(mpbid (La1i (ordLtCongR bkM_m88)) @ Lmpd (Lsyl anr hb) @ Lmpd (Lsyl anl hb) @ Lmpd
					(Lsyl anr hd) @ Lmpd (Lsyl anl hd) (La1i (ax_mp tu8 bkM_dig)))))
		(theorem F bkM_dispV ((G wff) (L class) (hl #"G -> a64_low L"))
			#"G -> pNat (pAdd (pMul u8 L) u4) /\ paLT (pAdd (pMul u8 L) u4) u40"
			'(iand (sylc pAddNat (sylc pMulNat (La1i tu8) (Lsyl anl hl)) (La1i tu4))
				(mpbid (La1i (ordLtCongR bkM_m88)) @ Lmpd (Lsyl anr hl) @ Lmpd (Lsyl anl hl) @ La1i
					(ax_mp bkM_lt48 (ax_mp tu4 (ax_mp tu8 bkM_dig))))))
		# Ranges of exact octets
		(theorem F bkM_rgC ((G wff) (M P K C class) (nc #"pNat C") (h #"G -> a64_at M P K C"))
			#"G -> bkM_rg M P K C u1"
			(list 'bkM_rgI '(La1i pZeroNat) (list 'La1i (bkM-lt 0 1))
				'(mpbird (aneq2d (Lsyl Teqeq2 (La1i (Tadd0 nc)))) h)))
		(theorem F bkM_rgZ
			((G wff) (M P K V W class) (nv #"G -> pNat V") (lt #"G -> paLT V W") (h #"G -> a64_at M P K V"))
			#"G -> bkM_rg M P K mz W"
			'(bkM_rgI nv lt (mpbird (aneq2d @ Lsyl Teqeq2 @ Dadd01 nv) h)))
		(theorem F bkM_rgRex
			((G wff) (M P K R B class) (hr #"G -> a64_bit R") (hb #"G -> a64_bit B")
				(h #"G -> a64_at M P K (a64_rex R B)"))
			#"G -> bkM_rg M P K x_rexW u8"
			'(bkM_rgI (Lsyl anl (bkM_rexV hr hb)) (Lsyl anr (bkM_rexV hr hb)) h))
		(theorem F bkM_rgModrm
			((G wff) (M P K B D class) (hb #"G -> a64_low B") (hd #"G -> a64_low D")
				(h #"G -> a64_at M P K (a64_modrm B D)"))
			#"G -> bkM_rg M P K (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) u40"
			'(bkM_rgI (Lsyl anl (bkM_modrmV hb hd)) (Lsyl anr (bkM_modrmV hb hd)) h))
		(theorem F bkM_rgDisp
			((G wff) (M P K L class) (hl #"G -> a64_low L") (h #"G -> a64_at M P K (pAdd (pMul u8 L) u4)"))
			#"G -> bkM_rg M P K mz u40"
			'(bkM_rgZ (Lsyl anl (bkM_dispV hl)) (Lsyl anr (bkM_dispV hl)) h))
		(theorem F bkM_rgOp
			((G wff) (M P K L class) (hl #"G -> a64_low L") (h #"G -> a64_at M P K (pAdd x_movRax L)"))
			#"G -> bkM_rg M P K x_movRax u8"
			'(bkM_rgI (Lsyl anl hl) (Lsyl anr hl) h))
		# Octet ranges of each instruction form
		(theorem F bkM_v0movI ((M P R N S class)) #"a64_movI M P R N S -> bkM_rg M P mz x_rexW u8"
			(fresh '(!! eex h @ !! eex l @ bkM_rgRex (La1i (orl mEqId)) anll (Lsyl anll anr))))
		(theorem F bkM_v1movI ((M P R N S class)) #"a64_movI M P R N S -> bkM_rg M P u1 x_movRax u8"
			(fresh '(!! eex h @ !! eex l @ bkM_rgOp anlr (Lsyl anlr anr))))
		(theorem F bkM_v0movR ((M P R N S class)) #"a64_movR M P R N S -> bkM_rg M P mz x_rexW u8"
			(fresh
				'(!! eex a @ !! eex b @ !! eex c @ !! eex d @ bkM_rgRex (Lsyl anll anl) (Lsyl anrl anl)
					(Lsyl anll anr))))
		(theorem F bkM_v1movR ((M P R N S class))
			#"a64_movR M P R N S -> bkM_rg M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) u1"
			(fresh
				(list '!! 'eex 'a
					(list '!! 'eex 'b
						(list '!! 'eex 'c (list '!! 'eex 'd (list 'bkM_rgC (bkM-nat 137) '(Lsyl anlr anr))))))))
		(theorem F bkM_v2movR ((M P R N S class))
			#"a64_movR M P R N S -> bkM_rg M P u2 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) u40"
			(fresh
				'(!! eex a @ !! eex b @ !! eex c @ !! eex d @ bkM_rgModrm (Lsyl anlr anl) (Lsyl anrr anl)
					(Lsyl anrl anr))))
		(theorem F bkM_v0add ((M P R N S class)) #"a64_add M P R N S -> bkM_rg M P mz x_rexW u8"
			(fresh
				'(!! eex a @ !! eex b @ !! eex c @ !! eex d @ bkM_rgRex (Lsyl anll anl) (Lsyl anrl anl)
					(Lsyl anll anr))))
		(theorem F bkM_v1add ((M P R N S class)) #"a64_add M P R N S -> bkM_rg M P u1 u1 u1"
			(fresh '(!! eex a @ !! eex b @ !! eex c @ !! eex d @ bkM_rgC tu1 (Lsyl anlr anr))))
		(theorem F bkM_v2add ((M P R N S class))
			#"a64_add M P R N S -> bkM_rg M P u2 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) u40"
			(fresh
				'(!! eex a @ !! eex b @ !! eex c @ !! eex d @ bkM_rgModrm (Lsyl anlr anl) (Lsyl anrr anl)
					(Lsyl anrl anr))))
		(theorem F bkM_v0sub ((M P R N S class)) #"a64_sub M P R N S -> bkM_rg M P mz x_rexW u8"
			(fresh
				'(!! eex a @ !! eex b @ !! eex c @ !! eex d @ bkM_rgRex (Lsyl anll anl) (Lsyl anrl anl)
					(Lsyl anll anr))))
		(theorem F bkM_v1sub ((M P R N S class))
			#"a64_sub M P R N S -> bkM_rg M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2)))) u1"
			(fresh
				(list '!! 'eex 'a
					(list '!! 'eex 'b
						(list '!! 'eex 'c (list '!! 'eex 'd (list 'bkM_rgC (bkM-nat 41) '(Lsyl anlr anr))))))))
		(theorem F bkM_v2sub ((M P R N S class))
			#"a64_sub M P R N S -> bkM_rg M P u2 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) u40"
			(fresh
				'(!! eex a @ !! eex b @ !! eex c @ !! eex d @ bkM_rgModrm (Lsyl anlr anl) (Lsyl anrr anl)
					(Lsyl anrl anr))))
		(theorem F bkM_v0jrcxz ((M P R N S class))
			#"a64_jrcxz M P R N S -> bkM_rg M P mz (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) u1"
			(list 'bkM_rgC (bkM-nat 227) 'anll))
		(theorem F bkM_v0jmp ((M P R N S class))
			#"a64_jmpRcx M P R N S -> bkM_rg M P mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) u1"
			(list 'bkM_rgC (bkM-nat 255) 'anll))
		(theorem F bkM_v1jmp ((M P R N S class))
			#"a64_jmpRcx M P R N S -> bkM_rg M P u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) u1"
			(list 'bkM_rgC (bkM-nat 225) 'anlr))
		(theorem F bkM_v0nop ((M P R N S class))
			#"a64_nop M P R N S -> bkM_rg M P mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))) u1"
			(list 'bkM_rgC (bkM-nat 144) 'anl))
		(define bkM-ab '(Lsyl anl (Lsyl anr anl)))
		(define (bkM-exLd pf) (mm1-lazy (fresh (list '!! 'eex 'l (list '!! 'eex 'x pf)))))
		(define (bkM-exSt pf) (mm1-lazy (fresh (list '!! 'eex 'l pf))))
		(theorem F bkM_v0ld ((M P R N S class)) #"a64_ld M P R N S -> bkM_rg M P mz x_rexW u1"
			(mm1-proof (bkM-exLd (list 'bkM_rgC (bkM-nat 72) `(Lsyl anll ,bkM-ab)))))
		(theorem F bkM_v1ld ((M P R N S class))
			#"a64_ld M P R N S -> bkM_rg M P u1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) u1"
			(mm1-proof (bkM-exLd (list 'bkM_rgC (bkM-nat 139) `(Lsyl anlr ,bkM-ab)))))
		(theorem F bkM_v2ld ((M P R N S class)) #"a64_ld M P R N S -> bkM_rg M P u2 mz u40"
			(mm1-proof (bkM-exLd `(bkM_rgDisp anll (Lsyl anrl ,bkM-ab)))))
		(theorem F bkM_v3ld ((M P R N S class))
			#"a64_ld M P R N S -> bkM_rg M P (Tb1 u1) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))) u1"
			(mm1-proof (bkM-exLd (list 'bkM_rgC (bkM-nat 37) `(Lsyl anrr ,bkM-ab)))))
		(theorem F bkM_v0st ((M P R N S M2 class)) #"a64_st M P R N S M2 -> bkM_rg M P mz x_rexW u1"
			(mm1-proof (bkM-exSt (list 'bkM_rgC (bkM-nat 72) `(Lsyl anll ,bkM-ab)))))
		(theorem F bkM_v1st ((M P R N S M2 class))
			#"a64_st M P R N S M2 -> bkM_rg M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) u1"
			(mm1-proof (bkM-exSt (list 'bkM_rgC (bkM-nat 137) `(Lsyl anlr ,bkM-ab)))))
		(theorem F bkM_v2st ((M P R N S M2 class)) #"a64_st M P R N S M2 -> bkM_rg M P u2 mz u40"
			(mm1-proof (bkM-exSt `(bkM_rgDisp anll (Lsyl anrl ,bkM-ab)))))
		(theorem F bkM_v3st ((M P R N S M2 class))
			#"a64_st M P R N S M2 -> bkM_rg M P (Tb1 u1) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))) u1"
			(mm1-proof (bkM-exSt (list 'bkM_rgC (bkM-nat 37) `(Lsyl anrr ,bkM-ab)))))
		(theorem F bkM_v0ldx ((M P R N S class)) #"a64_ldx M P R N S -> bkM_rg M P mz x_rexW u1"
			(fresh (list 'bkM_rgC (bkM-nat 72) '(Lsyl anll anl))))
		(theorem F bkM_v1ldx ((M P R N S class))
			#"a64_ldx M P R N S -> bkM_rg M P u1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) u1"
			(fresh (list 'bkM_rgC (bkM-nat 139) '(Lsyl anlr anl))))
		(theorem F bkM_v2ldx ((M P R N S class)) #"a64_ldx M P R N S -> bkM_rg M P u2 u4 u1"
			(fresh '(bkM_rgC tu4 (Lsyl anrl anl))))
		(theorem F bkM_v3ldx ((M P R N S class))
			#"a64_ldx M P R N S -> bkM_rg M P (Tb1 u1) (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))) u1"
			(fresh (list 'bkM_rgC (bkM-nat 202) '(Lsyl anrr anl))))
		(theorem F bkM_v0stx ((M P R N S M2 class)) #"a64_stx M P R N S M2 -> bkM_rg M P mz x_rexW u1"
			(list 'bkM_rgC (bkM-nat 72) '(Lsyl anll anl)))
		(theorem F bkM_v1stx ((M P R N S M2 class))
			#"a64_stx M P R N S M2 -> bkM_rg M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) u1"
			(list 'bkM_rgC (bkM-nat 137) '(Lsyl anlr anl)))
		(theorem F bkM_v2stx ((M P R N S M2 class)) #"a64_stx M P R N S M2 -> bkM_rg M P u2 u4 u1"
			'(bkM_rgC tu4 (Lsyl anrl anl)))
		(theorem F bkM_v3stx ((M P R N S M2 class))
			#"a64_stx M P R N S M2 -> bkM_rg M P (Tb1 u1) (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))) u1"
			(list 'bkM_rgC (bkM-nat 202) '(Lsyl anrr anl)))
		(theorem F bkM_v0shr ((M P R N S class)) #"a64_shr M P R N S -> bkM_rg M P mz x_rexW u1"
			(fresh (list 'bkM_rgC (bkM-nat 72) '(Lsyl anll anl))))
		(theorem F bkM_v1shr ((M P R N S class))
			#"a64_shr M P R N S -> bkM_rg M P u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) u1"
			(fresh (list 'bkM_rgC (bkM-nat 193) '(Lsyl anlr anl))))
		(theorem F bkM_v2shr ((M P R N S class))
			#"a64_shr M P R N S -> bkM_rg M P u2 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))) u1"
			(fresh (list 'bkM_rgC (bkM-nat 233) '(Lsyl anrl anl))))
		# Fields are unique (R3.2.2 `a64o_*`)
		(theorem F bkM_zeroMul
			((G wff) (M K class) (nm #"G -> pNat M") (pos #"G -> paLT mz M") (nk #"G -> pNat K")
				(e #"G -> pMul M K = mz"))
			#"G -> K = mz"
			(mm1-proof
				(let* ((nd '(Lsyl bNatCv anrl)) (nmd '(sylc pMulNat (anwll nm) (Lsyl bNatCv anrl))))
					(fresh
						`(casesd idd
							(exp
								(!! opsUse d (sylc ordNonzero (anwl nk) anr) (word_noUp (La1i pZeroNat) ,nmd (anwll pos) (mEqTrd (Daddcom (anwll nm) ,nmd) (mEqTrd (opsSym (DmulS2 (anwll nm) ,nd)) (mEqTrd (Tmuleq2d (mEqTrd (Lsyl Tsuceq (opsSym (Dadd01 ,nd))) (mEqTrd (opsSym (DaddS1 (La1i pZeroNat) ,nd)) anrr))) (anwll e))))))))))))
		(theorem F bkM_mulLe
			((G wff) (M A B class) (nm #"G -> pNat M") (pos #"G -> paLT mz M") (nb #"G -> pNat B")
				(le #"G -> word_le B A") (e #"G -> pMul M A = pMul M B"))
			#"G -> A = B"
			(mm1-proof
				(let*
					((nk '(Lsyl bNatCv anrl)) (nmk '(sylc pMulNat (anwl nm) (Lsyl bNatCv anrl)))
						(nmb '(sylc pMulNat (anwl nm) (anwl nb))))
					(fresh
						`(!! opsUse k le
							(mEqTrd (opsSym anrr)
								(mEqTrd (Lsyl Taddeq2 (bkM_zeroMul (anwl nm) (anwl pos) ,nk (Lmpd (mEqTrd (opsSym (Dmuladd (anwl nm) (anwl nb) ,nk)) (mEqTrd (Tmuleq2d anrr) (mEqTrd (anwl e) (opsSym (Dadd02 ,nmb))))) (Lmpd ,nmb (sylc word_cancel ,nmk (La1i pZeroNat)))))) (Dadd02 (anwl nb)))))))))
		(theorem F bkM_mulCancel
			((G wff) (M A B class) (nm #"G -> pNat M") (pos #"G -> paLT mz M") (na #"G -> pNat A")
				(nb #"G -> pNat B") (e #"G -> pMul M A = pMul M B"))
			#"G -> A = B"
			'(Lmpd (sylc word_compare na nb) @ eord
				(exp @ bkM_mulLe (anwl nm) (anwl pos) (anwl nb) anr (anwl e))
				(exp @ opsSym @ bkM_mulLe (anwl nm) (anwl pos) (anwl na) (word_ltLe (anwl na) anr)
					(opsSym (anwl e)))))
		(theorem F bkM_digit
			((G wff) (K a A c C class) (nk #"G -> pNat K") (na #"G -> pNat a") (nA #"G -> pNat A")
				(nc #"G -> pNat c") (nC #"G -> pNat C") (pos #"G -> paLT mz K") (lc #"G -> paLT c K")
				(lC #"G -> paLT C K") (e #"G -> pAdd (pMul K a) c = pAdd (pMul K A) C"))
			#"G -> a = A /\ c = C"
			(let*
				((cc
						'(word_uniqueD nk nc nC (iand lc (word_quoI na (Lsyl Taddeq1 (Dmulcom na nk))))
							(iand lC (word_quoI nA (mEqTrd (Lsyl Taddeq1 (Dmulcom nA nk)) (opsSym e))))))
					(nKa '(sylc pMulNat nk na)) (nKA '(sylc pMulNat nk nA))
					(eqX
						`(mEqTrd (Daddcom nc ,nKa)
							(mEqTrd e (mEqTrd (Lsyl Taddeq2 (opsSym ,cc)) (Daddcom ,nKA nc))))))
				`(iand (bkM_mulCancel nk pos na nA (Lmpd ,eqX (Lmpd nc (sylc word_cancel ,nKa ,nKA)))) ,cc)))
		(theorem F bkM_lt04 () #"paLT mz u4"
			(bkM-lt 0 4))
		(theorem F bkM_lt08 () #"paLT mz u8"
			(bkM-lt 0 8))
		(theorem F bkM_rexInj
			((G wff) (a c A C class) (ha #"G -> a64_bit a") (hc #"G -> a64_bit c") (hA #"G -> a64_bit A")
				(hC #"G -> a64_bit C") (e #"G -> a64_rex a c = a64_rex A C"))
			#"G -> a = A /\ c = C"
			(let*
				((v1 '(Lsyl anl (bkM_rexV ha hc))) (v2 '(Lsyl anl (bkM_rexV hA hC)))
					(n (lambda (h) `(Lsyl anl (bkM_bit ,h))))
					(l (lambda (h) `(Lmpd (La1i bkM_lt24) (sylc ordTrans ,(n h) (Lsyl anr (bkM_bit ,h)))))))
				`(bkM_digit (La1i tu4) ,(n 'ha) ,(n 'hA) ,(n 'hc) ,(n 'hC) (La1i bkM_lt04) ,(l 'hc) ,(l 'hC)
					(Lmpd e (Lmpd (La1i ,(bkM-nat 72)) (sylc word_cancel ,v1 ,v2))))))
		(theorem F bkM_modrmInj
			((G wff) (b d B D class) (hb #"G -> a64_low b") (hd #"G -> a64_low d") (hB #"G -> a64_low B")
				(hD #"G -> a64_low D") (e #"G -> a64_modrm b d = a64_modrm B D"))
			#"G -> b = B /\ d = D"
			(let*
				((n (lambda (h) `(Lsyl anl ,h)))
					(v (lambda (x y) `(sylc pAddNat (sylc pMulNat (La1i tu8) ,(n x)) ,(n y)))))
				`(bkM_digit (La1i tu8) ,(n 'hb) ,(n 'hB) ,(n 'hd) ,(n 'hD) (La1i bkM_lt08) (Lsyl anr hd)
					(Lsyl anr hD)
					(Lmpd e (Lmpd (La1i ,(bkM-nat 192)) (sylc word_cancel ,(v 'hb 'hd) ,(v 'hB 'hD)))))))
		# `8 L + 4` determines `L`
		(theorem F bkM_dispInj
			((G wff) (L K class) (hl #"G -> pNat L") (hk #"G -> pNat K")
				(e #"G -> pAdd (pMul u8 L) u4 = pAdd (pMul u8 K) u4"))
			#"G -> L = K"
			'(bkM_mulCancel (La1i tu8) (La1i bkM_lt08) hl hk @ Lmpd
				(mEqTrd (Daddcom (La1i tu4) (sylc pMulNat (La1i tu8) hl))
					(mEqTrd e (Daddcom (sylc pMulNat (La1i tu8) hk) (La1i tu4))))
				(Lmpd (La1i tu4) (sylc word_cancel (sylc pMulNat (La1i tu8) hl) (sylc pMulNat (La1i tu8) hk)))))
		# Congruences (R3.2.2 `a64c_*`)
		(theorem F bkM_regD ((G wff) (R T J class) (h #"G -> R = T")) #"G -> x_reg R J = x_reg T J"
			(fresh
				'(Lsyl (mAbsCond @ !! exeqd j @ !! exeqd b @ aneq1d @ aneq2d @ !! exeqd p @ aneq2d bCEval) h)))
		(theorem F bkM_effD
			((G wff) (R T S U J K V W class) (hr #"G -> R = T") (hs #"G -> S = U") (hj #"G -> J = K")
				(hv #"G -> V = W"))
			#"G -> (x_movEffect R S J V <-> x_movEffect T U K W)"
			(fresh
				'(aneqd (Teqeqd (mEqTrd (bkM_regD hs) (Lsyl x_atCong hj)) hv)
					(!! aleqd j @ imeqd (noteqd (Lsyl Teqeq2 hj)) (Teqeqd (bkM_regD hs) (bkM_regD hr))))))
		(theorem F bkM_arithD
			((G wff) (R T S U J K V W class) (hr #"G -> R = T") (hs #"G -> S = U") (hj #"G -> J = K")
				(hv #"G -> V = W"))
			#"G -> (a64_arith R S J V <-> a64_arith T U K W)"
			(fresh
				'(aneqd
					(aneqd (Teqeqd (mEqTrd (bkM_regD hs) (Lsyl x_atCong hj)) hv)
						(Lsyl hWordCong (bkM_regD hs)))
					(!! aleqd j @ imeqd (noteqd (Lsyl Teqeq2 hj))
						(imeq2d (Teqeqd (bkM_regD hs) (bkM_regD hr)))))))
		(theorem F bkM_gprD ((G wff) (A B C D class) (h #"G -> A = C") (k #"G -> B = D"))
			#"G -> a64_gpr A B = a64_gpr C D"
			'(Taddeqd (Tmuleq2d h) k))
		# Case split of `a64_ins`: the silent forms keep the memory
		(theorem F bkM_insE
			((G Q wff) (M P R N S M2 class) (h1 #"G -> a64_movI M P R N S -> M2 = M -> Q")
				(h2 #"G -> a64_movR M P R N S -> M2 = M -> Q") (h3 #"G -> a64_add M P R N S -> M2 = M -> Q")
				(h4 #"G -> a64_sub M P R N S -> M2 = M -> Q") (h5 #"G -> a64_jrcxz M P R N S -> M2 = M -> Q")
				(h6 #"G -> a64_jmpRcx M P R N S -> M2 = M -> Q") (h7 #"G -> a64_nop M P R N S -> M2 = M -> Q")
				(h8 #"G -> a64_ld M P R N S -> M2 = M -> Q") (h9 #"G -> a64_ldx M P R N S -> M2 = M -> Q")
				(h10 #"G -> a64_shr M P R N S -> M2 = M -> Q") (h11 #"G -> a64_st M P R N S M2 -> Q")
				(h12 #"G -> a64_stx M P R N S M2 -> Q"))
			#"G -> a64_ins M P R N S M2 -> Q"
			(let* ((b (lambda (h) `(exp (Lmpd (Lsyl anl (Lsyl anr anl)) (Lmpd anr (anwll ,h)))))))
				`(eord
					(exp
						(Lmpd (Lsyl anr anr)
							(eord (eord ,(b 'h1) ,(b 'h2))
								(eord (eord ,(b 'h3) ,(b 'h4)) (eord ,(b 'h5) (eord ,(b 'h6) ,(b 'h7)))))))
					(eord (exp (Lmpd (Lsyl anr anr) (eord (eord ,(b 'h8) ,(b 'h9)) ,(b 'h10)))) (eord h11 h12)))))
		(define (bkM-pj i n) (if (= n 1) 'Lid (if (= i n) 'anr (list 'Lsyl (bkM-pj i (- n 1)) 'anl))))
		(define (bkM-exp n e) (if (= n 1) e (list 'exp (bkM-exp (- n 1) e))))
		(define bkM-views
			(list (list '(72 8 bkM_v0movI) '(184 8 bkM_v1movI) '() '())
				(list '(72 8 bkM_v0movR) '(137 1 bkM_v1movR) '(192 64 bkM_v2movR) '())
				(list '(72 8 bkM_v0add) '(1 1 bkM_v1add) '(192 64 bkM_v2add) '())
				(list '(72 8 bkM_v0sub) '(41 1 bkM_v1sub) '(192 64 bkM_v2sub) '())
				(list '(227 1 bkM_v0jrcxz) '() '() '()) (list '(255 1 bkM_v0jmp) '(225 1 bkM_v1jmp) '() '())
				(list '(144 1 bkM_v0nop) '() '() '())
				(list '(72 1 bkM_v0ld) '(139 1 bkM_v1ld) '(0 64 bkM_v2ld) '(37 1 bkM_v3ld))
				(list '(72 1 bkM_v0ldx) '(139 1 bkM_v1ldx) '(4 1 bkM_v2ldx) '(202 1 bkM_v3ldx))
				(list '(72 1 bkM_v0shr) '(193 1 bkM_v1shr) '(233 1 bkM_v2shr) '())
				(list '(72 1 bkM_v0st) '(137 1 bkM_v1st) '(0 64 bkM_v2st) '(37 1 bkM_v3st))
				(list '(72 1 bkM_v0stx) '(137 1 bkM_v1stx) '(4 1 bkM_v2stx) '(202 1 bkM_v3stx))))
		(define (bkM-cl1 b1 w1 p1 b2 p2)
			(list 'bkM_clash (bkM-nat b1) (bkM-nat w1) (bkM-nat (- b2 (+ b1 w1))) (bkM-gap b1 w1 b2) p1 p2))
		(define (bkM-clash tg vs)
			(if (mm1-null? tg) (error "bkM: no clash")
				(let* ((t (car tg)) (v (car vs)))
					(if (or (mm1-null? t) (mm1-null? v)) (bkM-clash (cdr tg) (cdr vs))
						(let ((%m0 t))
							(cond
								((and (mm1-pair? %m0) (mm1-pair? (cdr %m0)) (mm1-pair? (cdr (cdr %m0))) (mm1-null? (cdr (cdr (cdr %m0))))) (let* ((tb (car %m0)) (tw (car (cdr %m0))) (tp (car (cdr (cdr %m0))))) (let ((%m1 v)) (cond ((and (mm1-pair? %m1) (mm1-pair? (cdr %m1)) (mm1-pair? (cdr (cdr %m1))) (mm1-null? (cdr (cdr (cdr %m1))))) (let* ((vb (car %m1)) (vv (car (cdr %m1))) (vl (car (cdr (cdr %m1))))) (let* ((tp2 (list 'anwl tp)) (vp (list 'Lsyl vl 'anr))) (if (<= (+ tb tw) vb) (bkM-cl1 tb tw tp2 vb vp) (if (<= (+ vb vv) tb) (bkM-cl1 vb vv vp tb tp2) (bkM-clash (cdr tg) (cdr vs))))))) (else (error "match: no arm matches" %m1))))))
								(else (error "match: no arm matches" %m0))))))))
		(define (bkM-brs tg hk hit vs i)
			(if (mm1-null? vs) '()
				(cons (if (= i hk) hit (list 'exp (bkM-clash tg (car vs))))
					(bkM-brs tg hk hit (cdr vs) (+ i 1)))))
		(define (bkM-tgt tg hk hit) (cons 'bkM_insE (bkM-brs tg hk hit bkM-views 1)))
		# `NOP`
		(theorem F bkM_tNop ((M P R N S M2 class))
			#"a64_at M P mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))) -> a64_ins M P R N S M2 -> (N = pAdd P u1 /\ S = R) /\ M2 = M"
			(fresh
				(bkM-tgt (list (list 144 1 (list 'bkM_rgC (bkM-nat 144) 'Lid))) 7
					'(exp (exp (iand (iand (Lsyl anrr (Lsyl anr anl)) (Lsyl anrl (Lsyl anr anl))) anr))))))
		(theorem F bkM_the ((C D class)) #"C = D -> pThe C = pThe D"
			(fresh
				'(mAbsCond @ !! exeqd y @ aneq1d @ aneq2d @ !! aleqd x @ imeq2d @ bieq1d @ !! exeqd z @ aneq2d
					bCEval)))
		(theorem F bkM_wrapCong ((A B class)) #"A = B -> a64_wrap A = a64_wrap B"
			(fresh '(Lsyl bkM_the @ !! mAbsCond r @ aneq2d word_remCongT)))
		(theorem F bkM_wrXD ((G wff) (M A X Y M2 class) (h #"G -> X = Y"))
			#"G -> (a64_wr M A X M2 <-> a64_wr M A Y M2)"
			(fresh '(aneq1d @ aneq2d @ aneq2d @ Teqeq1d h)))
		(define bkM-bit0 '(La1i (orl mEqId)))
		(define (bkM-eexs vs e) (if (mm1-null? vs) e (list '!! 'eex (car vs) (bkM-eexs (cdr vs) e))))
		(define (bkM-hit vs silent pf)
			(let* ((b (if (mm1-truthy silent) (list 'exp (list 'exp pf)) (list 'exp pf))))
				(if (mm1-null? vs) b (list 'Lcom12 (bkM-eexs vs (list 'Lcom12 b))))))
		(define (bkM-hg i n silent) (list 'Lsyl (bkM-pj i n) (if (mm1-truthy silent) 'anll 'anl)))
		(define (bkM-bd silent) (if (mm1-truthy silent) '(Lsyl anr anl) 'anr))
		# `MOV r64, imm64`
		(theorem F bkM_tMovI ((M P H L R N S M2 class))
			#"a64_bit H -> a64_low L -> a64_at M P mz (a64_rex mz H) -> a64_at M P u1 (pAdd x_movRax L) -> a64_ins M P R N S M2 -> (N = pAdd P x_lenMov /\ M2 = M) /\ x_movEffect R S (a64_gpr H L) (x_imm M P)"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 4))) (h (lambda (i) (bkM-hg i 4 #true))) (bd (bkM-bd #true)))
					(let*
						((hH
								`(Lsyl anr (bkM_rexInj ,bkM-bit0 (Lsyl anll ,bd) ,bkM-bit0 ,(h 1) (bkM_atFun (Lsyl anll (Lsyl anr ,bd)) ,(h 3)))))
							(lL
								(list 'Lmpd `(bkM_atFun (Lsyl anlr (Lsyl anr ,bd)) ,(h 4)) (list 'Lmpd (list 'La1i (bkM-nat 184)) `(sylc word_cancel (Lsyl anl (Lsyl anlr ,bd)) (Lsyl anl ,(h 2))))))
							(T `(Lsyl anrr (Lsyl anr ,bd))))
						(fresh
							(bkM-exp 4
								(bkM-tgt (list (list 72 8 `(bkM_rgRex ,bkM-bit0 ,(g 1) ,(g 3))) (list 184 8 `(bkM_rgOp ,(g 2) ,(g 4)))) 1 (bkM-hit '(h l) #true `(iand (iand (Lsyl anl ,T) anr) (mpbid (bkM_effD (La1i mEqId) (La1i mEqId) (bkM_gprD ,hH ,lL) (La1i mEqId)) (Lsyl anr ,T)))))))))))
		(define (bkM-rr k op tc)
			(mm1-lazy
				(let* ((g (lambda (i) (bkM-pj i 7))) (h (lambda (i) (bkM-hg i 7 #true))) (bd (bkM-bd #true)))
					(let*
						((fl (lambda (p) `(Lsyl ,p (Lsyl anl ,bd))))
							(oc (lambda (p) `(Lsyl ,p (Lsyl anr ,bd)))))
						(let*
							((rx `(bkM_rexInj ,(fl 'anll) ,(fl 'anrl) ,(h 1) ,(h 3) (bkM_atFun ,(oc 'anll) ,(h 5))))
								(mx `(bkM_modrmInj ,(fl 'anlr) ,(fl 'anrr) ,(h 2) ,(h 4) (bkM_atFun ,(oc 'anrl) ,(h 7))))
								(T (oc 'anrr)))
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call tc `(bkM_gprD (Lsyl anr ,rx) (Lsyl anr ,mx)) `(bkM_gprD (Lsyl anl ,rx) (Lsyl anl ,mx))) (lambda (%u3) (tac-return `(iand (iand (Lsyl anl ,T) anr) (mpbid ,%u3 (Lsyl anr ,T)))))) (lambda (%v4) (tac-return (bkM-hit '(a b c d) #true %v4)))) (lambda (%v5) (tac-return (bkM-tgt (list (list 72 8 `(bkM_rgRex ,(g 1) ,(g 3) ,(g 5))) (list op 1 (list 'bkM_rgC (bkM-nat op) (g 6))) (list 192 64 `(bkM_rgModrm ,(g 2) ,(g 4) ,(g 7)))) k %v5)))) (lambda (%v6) (tac-return (bkM-exp 7 %v6))))
								(lambda (%v7) (fresh %v7))))))))
		(define bkM-id '(La1i mEqId))
		(theorem F bkM_tMovR ((M P A B C D R N S M2 class))
			#"a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M P mz (a64_rex A C) -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M P u2 (a64_modrm B D) -> a64_ins M P R N S M2 -> (N = pAdd P (Tb1 u1) /\ M2 = M) /\ x_movEffect R S (a64_gpr C D) (x_reg R (a64_gpr A B))"
			(mm1-proof (bkM-rr 2 137 (lambda (x y) `(bkM_effD ,bkM-id ,bkM-id ,x (Lsyl x_atCong ,y))))))
		(theorem F bkM_tAdd ((M P A B C D R N S M2 class))
			#"a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M P mz (a64_rex A C) -> a64_at M P u1 u1 -> a64_at M P u2 (a64_modrm B D) -> a64_ins M P R N S M2 -> (N = pAdd P (Tb1 u1) /\ M2 = M) /\ a64_arith R S (a64_gpr C D) (a64_wrap (pAdd (x_reg R (a64_gpr C D)) (x_reg R (a64_gpr A B))))"
			(mm1-proof
				(bkM-rr 3 1
					(lambda (x y)
						`(bkM_arithD ,bkM-id ,bkM-id ,x
							(Lsyl bkM_wrapCong (Taddeqd (Lsyl x_atCong ,x) (Lsyl x_atCong ,y))))))))
		(theorem F bkM_tSub ((M P A B C D R N S M2 class))
			#"a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M P mz (a64_rex A C) -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2)))) -> a64_at M P u2 (a64_modrm B D) -> a64_ins M P R N S M2 -> (N = pAdd P (Tb1 u1) /\ M2 = M) /\ (a64_arith R S (a64_gpr C D) (x_reg S (a64_gpr C D)) /\ (x_word (x_reg S (a64_gpr C D)) /\ a64_wrap (pAdd (x_reg R (a64_gpr A B)) (x_reg S (a64_gpr C D))) = a64_wrap (x_reg R (a64_gpr C D))))"
			(mm1-proof
				(bkM-rr 4 41
					(lambda (x y)
						`(aneqd (bkM_arithD ,bkM-id ,bkM-id ,x (Lsyl x_atCong ,x))
							(aneqd (Lsyl hWordCong (Lsyl x_atCong ,x))
								(Teqeqd (Lsyl bkM_wrapCong (Taddeqd (Lsyl x_atCong ,y) (Lsyl x_atCong ,x))) (Lsyl bkM_wrapCong (Lsyl x_atCong ,x)))))))))
		# `JRCXZ rel8`
		(theorem F bkM_tJrcxz ((M P R N S M2 class))
			#"a64_at M P mz (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> a64_ins M P R N S M2 -> (S = R /\ M2 = M) /\ (x_reg R x_rcx = mz /\ a64_rel8 P (x_codeAt M P u1) N \/ ~ x_reg R x_rcx = mz /\ N = pAdd P u2)"
			(fresh
				(bkM-tgt (list (list 227 1 (list 'bkM_rgC (bkM-nat 227) 'Lid))) 5
					'(exp (exp (iand (iand (Lsyl anrl (Lsyl anr anl)) anr) (Lsyl anrr (Lsyl anr anl))))))))
		# `JMP RCX`
		(theorem F bkM_tJmp ((M P R N S M2 class))
			#"a64_at M P mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> a64_ins M P R N S M2 -> (S = R /\ M2 = M) /\ N = x_reg R x_rcx"
			(fresh
				(bkM-exp 2
					(bkM-tgt
						(list (list 255 1 (list 'bkM_rgC (bkM-nat 255) (bkM-pj 1 2)))
							(list 225 1 (list 'bkM_rgC (bkM-nat 225) (bkM-pj 2 2)))) 6
						'(exp (exp (iand (iand (Lsyl anrl (Lsyl anr anl)) anr) (Lsyl anrr (Lsyl anr anl)))))))))
		(define (bkM-absTg op)
			(let* ((g (lambda (i) (bkM-pj i 5))))
				(list (list 72 1 (list 'bkM_rgC (bkM-nat 72) (g 2)))
					(list op 1 (list 'bkM_rgC (bkM-nat op) (g 3))) (list 0 64 `(bkM_rgDisp ,(g 1) ,(g 4)))
					(list 37 1 (list 'bkM_rgC (bkM-nat 37) (g 5))))))
		(define (bkM-absL silent)
			(let* ((bd (bkM-bd silent)))
				`(bkM_dispInj (Lsyl anl (Lsyl anll ,bd)) (Lsyl anl ,(bkM-hg 1 5 silent))
					(bkM_atFun (Lsyl anrl (Lsyl anl (Lsyl anr (Lsyl anl ,bd)))) ,(bkM-hg 4 5 silent)))))
		(define (bkM-idxTg op)
			(let* ((g (lambda (i) (bkM-pj i 4))))
				(list (list 72 1 (list 'bkM_rgC (bkM-nat 72) (g 1)))
					(list op 1 (list 'bkM_rgC (bkM-nat op) (g 2))) (list 4 1 `(bkM_rgC tu4 ,(g 3)))
					(list 202 1 (list 'bkM_rgC (bkM-nat 202) (g 4))))))
		(theorem F bkM_rdI
			((G wff) (M A R S J class) (bound x set) (y set) (h #"G -> a64_rd M A y /\ x_movEffect R S J y"))
			#"G -> E. x (a64_rd M A x /\ x_movEffect R S J x)"
			(let* ((e '(Lsyl (bi2i mSetEq) anl)))
				`(Lsyl
					(!! put x
						(exp (mpbird (aneqd (aneq2d (Teqeq1d ,e)) (bkM_effD ,bkM-id ,bkM-id ,bkM-id ,e)) anr)))
					h)))
		# `MOV r64, [disp32]`
		(theorem F bkM_tLd ((M P L R N S M2 class) (bound x set))
			#"a64_low L -> a64_at M P mz x_rexW -> a64_at M P u1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M P u2 (pAdd (pMul u8 L) u4) -> a64_at M P (Tb1 u1) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))) -> a64_ins M P R N S M2 -> (N = pAdd P u8 /\ M2 = M) /\ E. x (a64_rd M (a64_d32 M P) x /\ x_movEffect R S L x)"
			(mm1-proof
				(let* ((T `(Lsyl anr ,(bkM-bd #true))))
					(fresh
						(bkM-exp 5
							(bkM-tgt (bkM-absTg 139) 8
								(bkM-hit '(l y) #true `(iand (iand (Lsyl anll ,T) anr) (!! bkM_rdI x (iand (Lsyl anlr ,T) (mpbid (bkM_effD ,bkM-id ,bkM-id ,(bkM-absL #true) ,bkM-id) (Lsyl anr ,T))))))))))))
		# `MOV [disp32], r64`
		(theorem F bkM_tSt ((M P L R N S M2 class))
			#"a64_low L -> a64_at M P mz x_rexW -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M P u2 (pAdd (pMul u8 L) u4) -> a64_at M P (Tb1 u1) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1))))) -> a64_ins M P R N S M2 -> (N = pAdd P u8 /\ S = R) /\ a64_wr M (a64_d32 M P) (x_reg R L) M2"
			(mm1-proof
				(let* ((T `(Lsyl anr ,(bkM-bd #false))))
					(fresh
						(bkM-exp 5
							(bkM-tgt (bkM-absTg 137) 11
								(bkM-hit '(l) #false `(iand (Lsyl anl ,T) (mpbid (bkM_wrXD (Lsyl x_atCong ,(bkM-absL #false))) (Lsyl anr ,T))))))))))
		# `MOV RAX, [RDX + 8 RCX]`
		(theorem F bkM_tLdx ((M P R N S M2 class) (bound x set))
			#"a64_at M P mz x_rexW -> a64_at M P u1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M P u2 u4 -> a64_at M P (Tb1 u1) (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))) -> a64_ins M P R N S M2 -> (N = pAdd P u4 /\ M2 = M) /\ E. x (a64_rd M (a64_idx R) x /\ x_movEffect R S x_rax x)"
			(fresh
				(bkM-exp 4
					(bkM-tgt (bkM-idxTg 139) 9
						(let* ((ex '(Lsyl anr (Lsyl anr anl))))
							`(exp
								(exp (iand (iand (Lsyl (!! eex x anll) ,ex) anr) (Lsyl (!! eximi x (iand anlr anr)) ,ex)))))))))
		# `MOV [RDX + 8 RCX], RAX`
		(theorem F bkM_tStx ((M P R N S M2 class))
			#"a64_at M P mz x_rexW -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M P u2 u4 -> a64_at M P (Tb1 u1) (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))) -> a64_ins M P R N S M2 -> (N = pAdd P u4 /\ S = R) /\ a64_wr M (a64_idx R) (x_reg R x_rax) M2"
			(fresh (bkM-exp 4 (bkM-tgt (bkM-idxTg 137) 12 '(exp (Lsyl anr anr))))))
		# `SHR RCX, imm8`
		(theorem F bkM_tShr ((M P R N S M2 class) (bound q t set))
			#"a64_at M P mz x_rexW -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) -> a64_at M P u2 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))) -> a64_ins M P R N S M2 -> (N = pAdd P u4 /\ M2 = M) /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 (x_codeAt M P (Tb1 u1))))) /\ (x_reg R x_rcx = pAdd (pMul q (a64_pow2 (x_codeAt M P (Tb1 u1)))) t /\ a64_arith R S x_rcx q))"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 3))))
					(fresh
						(bkM-exp 3
							(bkM-tgt
								(list (list 72 1 (list 'bkM_rgC (bkM-nat 72) (g 1))) (list 193 1 (list 'bkM_rgC (bkM-nat 193) (g 2))) (list 233 1 (list 'bkM_rgC (bkM-nat 233) (g 3))))
								10
								'(exp (exp (iand (iand (Lsyl anl (Lsyl anr (Lsyl anr anl))) anr) (Lsyl anr (Lsyl anr (Lsyl anr anl))))))))))))
		# An octet `0F` at rip is no silent instruction
		(theorem F bkM_tEsc ((M P R N S M2 class)) #"a64_at M P mz x_escape -> ~ a64_ins M P R N S M2"
			(fresh (list 'Lsyl 'inot (bkM-tgt (list (list 15 1 (list 'bkM_rgC (bkM-nat 15) 'Lid))) 0 '()))))
		# Congruences in memory, rip and bank
		(theorem F bkM_atCongM ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			(fresh '(!! exeqd p @ aneq2d bCEval)))
		(theorem F bkM_seqCongM ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)"
			(fresh
				'(aneqd
					(aneqd
						(aneqd (aneq2d (!! aleqd t @ imeq1d bCEval))
							(!! aleqd i @ imeq2d @ !! exeqd b bkM_atCongM))
						(!! aleqd i @ !! aleqd b @ imeq1d bkM_atCongM))
					(!! aleqd i @ !! aleqd b @ !! aleqd c @ imeqd bkM_atCongM (imeq1d bkM_atCongM)))))
		(theorem F bkM_lenD ((G wff) (M K class) (h #"G -> M = K")) #"G -> x_len M = x_len K"
			(fresh '(Lsyl bkM_the @ !! mAbsCond n @ aneq2d @ Lsyl bkM_seqCongM h)))
		(theorem F bkM_byteD ((G wff) (M K A B class) (hm #"G -> M = K") (ha #"G -> A = B"))
			#"G -> x_byte M A = x_byte K B"
			'(mEqTrd (bkM_regD hm) (Lsyl x_byteCong ha)))
		(theorem F bkM_rxD ((G wff) (M K A B class) (hm #"G -> M = K") (ha #"G -> A = B"))
			#"G -> (x_rx M A <-> x_rx K B)"
			'(bitrd (Lsyl x_rxCong ha) (aneq2d @ Lsyl ordLtCongR @ bkM_lenD hm)))
		(theorem F bkM_fetchD ((G wff) (M K A B class) (hm #"G -> M = K") (ha #"G -> A = B"))
			#"G -> (x_fetch M A <-> x_fetch K B)"
			'(aneqd (aneqd (bkM_rxD hm ha) (Lsyl bNatCong (bkM_byteD hm ha)))
				(Lsyl word_ltCongL (bkM_byteD hm ha))))
		(theorem F bkM_fetchAtD ((G wff) (M K P Q J class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> (x_fetchAt M P J <-> x_fetchAt K Q J)"
			'(bkM_fetchD hm (Lsyl Taddeq1 hp)))
		(theorem F bkM_codeD ((G wff) (M K P Q J class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> x_codeAt M P J = x_codeAt K Q J"
			'(bkM_byteD hm (Lsyl Taddeq1 hp)))
		(theorem F bkM_atD ((G wff) (M K P Q J B class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> (a64_at M P J B <-> a64_at K Q J B)"
			'(aneqd (bkM_fetchAtD hm hp) (Teqeq1d (bkM_codeD hm hp))))
		(theorem F bkM_fetchImmD ((G wff) (M K P Q class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> (x_fetchImm M P <-> x_fetchImm K Q)"
			(let* ((f '(bkM_fetchAtD hm hp)) (half `(aneqd (aneqd (aneqd ,f ,f) ,f) ,f))) `(aneqd ,half ,half)))
		(theorem F bkM_immD ((G wff) (M K P Q class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> x_imm M P = x_imm K Q"
			(let* ((c '(bkM_codeD hm hp)))
				`(x_digitEq ,c
					(x_digitEq ,c
						(x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c ,c)))))))))
		(theorem F bkM_rdD
			((G wff) (M K A B X Y class) (hm #"G -> M = K") (ha #"G -> A = B") (hx #"G -> X = Y"))
			#"G -> (a64_rd M A X <-> a64_rd K B Y)"
			(let*
				((f '(bkM_fetchAtD hm ha)) (half `(aneqd (aneqd (aneqd ,f ,f) ,f) ,f)) (c '(bkM_codeD hm ha)))
				`(aneqd (aneqd ,half ,half)
					(Teqeqd hx
						(x_digitEq ,c
							(x_digitEq ,c
								(x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c ,c)))))))))))
		(theorem F bkM_wrD
			((G wff) (M K A B X Y M2 class) (hm #"G -> M = K") (ha #"G -> A = B") (hx #"G -> X = Y"))
			#"G -> (a64_wr M A X M2 <-> a64_wr K B Y M2)"
			(mm1-proof
				(let* ((off '(Lsyl x_offsetCong ha)))
					(fresh
						`(aneqd (aneqd (aneq2d (Lsyl Teqeq2 (bkM_lenD hm))) (bkM_rdD (La1i mEqId) ha hx))
							(!! aleqd i
								(imeq2d (imeqd (oreqd (Lsyl ordLtCongR ,off) (noteqd (Lsyl ordLtCongR (Lsyl Taddeq1 ,off)))) (Lsyl Teqeq2 (bkM_regD hm))))))))))
		(theorem F bkM_d32D ((G wff) (M K P Q class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> a64_d32 M P = a64_d32 K Q"
			(let* ((c '(bkM_codeD hm hp))) `(x_digitEq ,c (x_digitEq ,c (x_digitEq ,c ,c)))))
		(theorem F bkM_absOpD ((G wff) (M K P Q O L class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> (a64_absOp M P O L <-> a64_absOp K Q O L)"
			(let* ((at '(bkM_atD hm hp)) (f '(bkM_fetchAtD hm hp)))
				`(aneqd (aneqd (aneqd ,at ,at) (aneqd ,at ,at))
					(aneqd (aneqd (aneqd (aneqd ,f ,f) ,f) ,f) (Lsyl word_ltCongL (bkM_d32D hm hp))))))
		(theorem F bkM_idxD ((G wff) (R T class) (hr #"G -> R = T")) #"G -> a64_idx R = a64_idx T"
			'(Lsyl bkM_wrapCong (Taddeqd (bkM_regD hr) (Tmuleq2d (bkM_regD hr)))))
		(theorem F bkM_idxOpD ((G wff) (M K P Q O class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> (a64_idxOp M P O <-> a64_idxOp K Q O)"
			(let* ((at '(bkM_atD hm hp))) `(aneqd (aneqd ,at ,at) (aneqd ,at ,at))))
		(theorem F bkM_pow2D ((G wff) (A B class) (h #"G -> A = B")) #"G -> a64_pow2 A = a64_pow2 B"
			(fresh
				'(Lsyl bkM_the @ !! mAbsCond r @ aneq2d @ !! exeqd z @ !! exeqd n @ aneq1d @ aneq2d @ Lsyl
					Teqeq2 h)))
		(theorem F bkM_rel8D ((G wff) (P Q B C N class) (hp #"G -> P = Q") (hb #"G -> B = C"))
			#"G -> (a64_rel8 P B N <-> a64_rel8 Q C N)"
			(let* ((w '(Lsyl bkM_wrapCong (Taddeqd (Lsyl Taddeq1 hp) hb))))
				`(aneq2d
					(oreqd (aneqd (Lsyl word_ltCongL hb) (Lsyl Teqeq2 ,w))
						(aneqd (noteqd (Lsyl word_ltCongL hb)) (Lsyl Teqeq2 ,w))))))
		# `a64_ins` in memory, rip and bank
		(theorem F bkM_insD
			((G wff) (M K P Q R T N S M2 class) (hm #"G -> M = K") (hp #"G -> P = Q") (hr #"G -> R = T"))
			#"G -> (a64_ins M P R N S M2 <-> a64_ins K Q T N S M2)"
			(mm1-proof
				(let*
					((at '(bkM_atD hm hp)) (id '(La1i mEqId)) (rr '(bkM_regD hr))
						(nx (lambda (k) '(Lsyl Teqeq2 (Lsyl Taddeq1 hp))))
						(ex4 (lambda (e) `(!! exeqd a (!! exeqd b (!! exeqd c (!! exeqd d (aneq2d ,e)))))))
						(movI
							`(!! exeqd h
								(!! exeqd l (aneq2d (aneqd (aneqd ,at ,at) (aneqd (bkM_fetchImmD hm hp) (aneqd ,(nx 0) (bkM_effD hr ,id ,id (bkM_immD hm hp)))))))))
						(movR
							(ex4
								`(aneqd (aneqd ,at ,at) (aneqd ,at (aneqd ,(nx 0) (bkM_effD hr ,id ,id ,rr))))))
						(add
							(ex4
								`(aneqd (aneqd ,at ,at) (aneqd ,at (aneqd ,(nx 0) (bkM_arithD hr ,id ,id (Lsyl bkM_wrapCong (Taddeqd ,rr ,rr))))))))
						(sub
							(ex4
								`(aneqd (aneqd ,at ,at) (aneqd ,at (aneqd ,(nx 0) (aneqd (bkM_arithD hr ,id ,id ,id) (aneqd biidd (Teqeqd (Lsyl bkM_wrapCong (Taddeqd ,rr ,id)) (Lsyl bkM_wrapCong ,rr)))))))))
						(jr
							`(aneqd (aneqd ,at (bkM_fetchAtD hm hp))
								(aneqd (Lsyl Teqeq2 hr) (oreqd (aneqd (Teqeq1d ,rr) (bkM_rel8D hp (bkM_codeD hm hp))) (aneqd (noteqd (Teqeq1d ,rr)) ,(nx 0))))))
						(jmp `(aneqd (aneqd ,at ,at) (aneqd (Lsyl Teqeq2 hr) (Lsyl Teqeq2 ,rr))))
						(nop `(aneqd ,at (aneqd (Lsyl Teqeq2 hr) ,(nx 0))))
						(abs '(aneqd biidd (bkM_absOpD hm hp)))
						(ld
							`(!! exeqd l
								(!! exeqd x (aneqd ,abs (aneqd (aneqd ,(nx 0) (bkM_rdD hm (bkM_d32D hm hp) ,id)) (bkM_effD hr ,id ,id ,id))))))
						(st
							`(!! exeqd l
								(aneqd ,abs (aneqd (aneqd ,(nx 0) (Lsyl Teqeq2 hr)) (bkM_wrD hm (bkM_d32D hm hp) ,rr)))))
						(ldx
							`(aneqd (bkM_idxOpD hm hp)
								(!! exeqd x (aneqd (aneqd ,(nx 0) (bkM_rdD hm (bkM_idxD hr) ,id)) (bkM_effD hr ,id ,id ,id)))))
						(stx
							`(aneqd (bkM_idxOpD hm hp)
								(aneqd (aneqd ,(nx 0) (Lsyl Teqeq2 hr)) (bkM_wrD hm (bkM_idxD hr) ,rr))))
						(c3 '(bkM_codeD hm hp)) (p2 '(bkM_pow2D (bkM_codeD hm hp)))
						(shr
							`(aneqd
								(aneqd (aneqd ,at ,at) (aneqd ,at (aneqd (bkM_fetchAtD hm hp) (Lsyl word_ltCongL ,c3))))
								(aneqd ,(nx 0) (!! exeqd q (!! exeqd t (aneqd (aneq2d (aneq2d (Lsyl ordLtCongR ,p2))) (aneqd (Teqeqd ,rr (Lsyl Taddeq1 (Tmuleq2d ,p2))) (bkM_arithD hr ,id ,id ,id))))))))
						(m2 '(Lsyl Teqeq2 hm)))
					(fresh
						`(oreqd
							(aneqd ,m2
								(oreqd (oreqd ,movI ,movR) (oreqd (oreqd ,add ,sub) (oreqd ,jr (oreqd ,jmp ,nop)))))
							(oreqd (aneqd ,m2 (oreqd (oreqd ,ld ,ldx) ,shr)) (oreqd ,st ,stx)))))))
		(theorem F bkM_fieldsD
			((G wff) (I V L N J W K Q J2 W2 Q2 class) (hj #"G -> J = J2") (hw #"G -> W = W2")
				(hq #"G -> Q = Q2"))
			#"G -> (x_fields I V L N J W K Q <-> x_fields I V L N J2 W2 K Q2)"
			'(aneqd (aneqd (Lsyl Teqeq2 hj) (Lsyl Teqeq2 hw)) (aneqd biidd (Lsyl Teqeq2 hq))))
		(theorem F bkM_decD ((G wff) (M K P Q I V L N class) (hm #"G -> M = K") (hp #"G -> P = Q"))
			#"G -> (x_decode M P I V L N <-> x_decode K Q I V L N)"
			(let*
				((two '(aneqd (bkM_fetchD hm hp) (bkM_fetchAtD hm hp))) (b0 '(Teqeq1d (bkM_byteD hm hp)))
					(c1 '(Lsyl Teqeq2 (bkM_codeD hm hp))))
				`(oreqd
					(aneqd (aneqd (aneqd (aneqd ,two (bkM_fetchImmD hm hp)) biidd) (aneqd ,b0 ,c1))
						(bkM_fieldsD (bkM_codeD hm hp) (bkM_immD hm hp) (Lsyl Taddeq1 hp)))
					(aneqd (aneqd ,two (aneqd ,b0 ,c1))
						(bkM_fieldsD (La1i mEqId) (La1i mEqId) (Lsyl Taddeq1 hp))))))
		(theorem F bkM_spanD
			((G wff) (M K A A2 C C2 B class) (hm #"G -> M = K") (ha #"G -> A = A2") (hc #"G -> C = C2"))
			#"G -> (x_span M A C B <-> x_span K A2 C2 B)"
			(mm1-proof
				(let* ((s '(Lsyl Taddeq1 ha)))
					(fresh
						`(aneqd (aneq2d (Lsyl Teqeq2 hc))
							(!! aleqd i
								(imeqd (aneq2d (Lsyl ordLtCongR hc)) (aneqd (aneqd (Lsyl word_ltCongL ,s) (bkM_rxD hm ,s)) (Lsyl Teqeq2 (bkM_byteD hm ,s))))))))))
		(theorem F bkM_respD ((G wff) (B N N2 R D class) (h #"G -> N = N2"))
			#"G -> (sys_response B N R D <-> sys_response B N2 R D)"
			'(aneqd (aneqd (Lsyl xSqCong h) (aneqd (Lsyl bNatCong h) (Lsyl word_ltCongL h)))
				(oreqd (aneq1d (aneq2d (oreqd (Lsyl Teqeq2 h) (Lsyl ordLtCongR h)))) biidd)))
		(theorem F bkM_emitD
			((G wff) (M K P Q R T N S B Z D class) (e set) (hm #"G -> M = K") (hp #"G -> P = Q")
				(hr #"G -> R = T"))
			#"G -> (x_emitStep M P R N S B Z D e <-> x_emitStep K Q T N S B Z D e)"
			(mm1-proof
				(let* ((rr '(bkM_regD hr)))
					(fresh
						`(aneq1d
							(aneqd
								(aneqd (aneqd (bkM_decD hm hp) (aneqd (aneqd (Teqeq1d ,rr) (Teqeq1d ,rr)) (bkM_spanD hm ,rr ,rr))) (bkM_respD ,rr))
								(aneq2d (!! aleqd j (imeq2d (Lsyl Teqeq2 ,rr))))))))))
		# Configurations `<p, <r, <m, t>>>`
		(theorem F bkM_opInj
			((G wff) (a b c a2 b2 c2 set) (h1 #"G -> zOp a b c") (h2 #"G -> zOp a2 b2 c2") (e #"G -> c = c2"))
			#"G -> a = a2 /\ b = b2"
			(let* ((i '(sylc opInject h1 (mpbid (Lsyl pairEqOut (Lsyl eqcom (Lsyl (bi1i mSetEq) e))) h2))))
				`(iand (Lsyl (bi2i mSetEq) (Lsyl anl ,i)) (Lsyl (bi2i mSetEq) (Lsyl anr ,i)))))
		(theorem F bkM_cfgInj ((p r m t p2 r2 m2 t2 c set))
			#"a64_cfg p r m t c -> a64_cfg p2 r2 m2 t2 c -> p = p2 /\ (r = r2 /\ (m = m2 /\ t = t2))"
			(mm1-proof
				(let*
					((s1 '(bkM_opInj (Lsyl anrr anr) (Lsyl anrr anl) (La1i mEqId)))
						(s2 `(bkM_opInj (Lsyl anrl anr) (Lsyl anrl anl) (Lsyl anr ,s1)))
						(s3 `(bkM_opInj (Lsyl anl anr) (Lsyl anl anl) (Lsyl anr ,s2))))
					(fresh
						`(!! eex x
							(!! eex y
								(Lcom12 (!! eex u (!! eex v (exp (iand (Lsyl anl ,s1) (iand (Lsyl anl ,s2) ,s3))))))))))))
		(theorem F bkM_cfgExists ((p r m t set) (bound c set)) #"E. c a64_cfg p r m t c"
			(mm1-proof
				(let*
					((inner
							'(exp
								(Lmpd (La1i (! orderedPairExists p y c)) (!! eximd c (exp (iand anll (iand anlr anr)))))))
						(mid `(Lmpd (La1i (! orderedPairExists r x y)) (!! eximd y ,inner))))
					(fresh
						`(ax_mp (ax_mp (! orderedPairExists m t x) (!! eximi x ,mid))
							(Lsyl excom (!! eximi x excom)))))))
		(theorem F bkM_opR ((a b b2 p set)) #"b =s b2 -> (zOp a b p <-> zOp a b2 p)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq1d @ aneq2d upInR)))
		(theorem F bkM_cfgT ((p r m t s c set)) #"t =s s -> (a64_cfg p r m t c <-> a64_cfg p r m s c)"
			(fresh '(!! exeqd x @ !! exeqd y @ aneq1d bkM_opR)))
		(theorem F bkM_cfgC ((p r m t c d set)) #"c =s d -> (a64_cfg p r m t c <-> a64_cfg p r m t d)"
			(fresh '(!! exeqd x @ !! exeqd y @ aneq2d @ aneq2d pairEqOut)))
		(theorem F bkM_stepAt ((u w set) (bound p r m t p2 r2 m2 t2 b z d e set))
			#"iterEdge u w a64_step <-> E. p E. r E. m E. t E. p2 E. r2 E. m2 E. t2 ((a64_cfg p r m t u /\ a64_cfg p2 r2 m2 t2 w) /\ ((t2 = t /\ a64_ins m p r p2 r2 m2) \/ (m2 = m /\ E. b E. z E. d E. e (x_emitStep m p r p2 r2 b z d e /\ zOp e t2 t))))"
			(fresh
				'(relationAt @ exp @ !! exeqd p @ !! exeqd r @ !! exeqd m @ !! exeqd t @ !! exeqd p2 @ !!
					exeqd r2 @ !! exeqd m2 @ !! exeqd t2 @ aneq1d @ aneqd (Lsyl bkM_cfgC anl)
					(Lsyl bkM_cfgC anr))))
		# `exit` and writes need `0F` at rip, writes need rax = 1; nothing is fetched at address 0
		(theorem F bkM_emitTrap ((M P R N S B Z D class) (e set))
			#"x_emitStep M P R N S B Z D e -> x_trap M P N"
			'(Lsyl anl @ Lsyl anll anl))
		(theorem F bkM_emitRax ((M P R N S B Z D class) (e set))
			#"x_emitStep M P R N S B Z D e -> x_reg R x_rax = u1"
			'(Lsyl anll (Lsyl anlr (Lsyl anl anl))))
		(theorem F bkM_ne2a () #"~ u2 = x_lenMov"
			(bkM-ne 2 10))
		(theorem F bkM_noSysP ((M P B class)) #"a64_at M P mz B -> ~ B = x_escape -> ~ x_sysPrefix M P"
			(let* ((nP '(Lsyl ripNat (Lsyl anll (Lsyl anl (Lsyl anl anr))))))
				`(exp
					(mtand anr
						(mEqTrd (opsSym (Lsyl anr anll))
							(mEqTrd (Lsyl x_byteCong (Dadd02 ,nP)) (Lsyl anrl anr)))))))
		(theorem F bkM_noTrap ((M P B N class)) #"a64_at M P mz B -> ~ B = x_escape -> ~ x_trap M P N"
			'(exp @ mtand (sylc bkM_noSysP anl anr) @ Lmpd anr @ eord
				(exp @ Lsyl (absurd bkM_ne2a) (Lsyl anrl (Lsyl anr anr))) (exp @ Lsyl anl anr)))
		# An octet other than `0F` at rip: no `exit`, no write
		(theorem F bkM_noExit ((M P R B bit class) (bound n s b z d e set))
			#"a64_at M P mz B -> ~ B = x_escape -> ~ x_exitStep M P R bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep M P R n s b z d e"
			'(exp @ iand (Lsyl (con3 anll) (sylc bkM_noSysP anl anr))
				(!! nexd n @ !! nexd s @ !! nexd b @ !! nexd z @ !! nexd d @ !! nexd e @ Lsyl
					(con3 bkM_emitTrap) (sylc bkM_noTrap anl anr))))
		(theorem F bkM_rx0 ((M class) (Z wff)) #"x_rx M mz -> Z"
			(list 'word_noUp '(La1i pZeroNat) '(La1i pTheNat) (list 'La1i (bkM-lt 0 4194304)) 'anl))
		(theorem F bkM_rx00 ((M class) (Z wff)) #"x_rx M (pAdd mz mz) -> Z"
			'(Lsyl bkM_rx0 (mpbid (La1i (x_rxCong (Tadd0 pZeroNat))) Lid)))
		(theorem F bkM_rgFetch ((M P K B W class)) #"bkM_rg M P K B W -> x_rx M (pAdd P K)"
			(fresh '(!! eex v @ Lsyl anll (Lsyl anl anr))))
		# Nothing executes at address 0
		(theorem F bkM_dead ((M R N S M2 bit class) (bound n s b z d e set))
			#"~ a64_ins M mz R N S M2 /\ (~ x_exitStep M mz R bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep M mz R n s b z d e)"
			(mm1-proof
				(let*
					((br (lambda (v) `(exp (Lsyl bkM_rx00 (Lsyl bkM_rgFetch (Lsyl ,v anr))))))
						(sx '(Lsyl bkM_rx0 (Lsyl anll (Lsyl anl anl)))))
					(fresh
						`(ax_mp tru
							(iand
								(Lsyl inot (bkM_insE ,(br 'bkM_v0movI) ,(br 'bkM_v0movR) ,(br 'bkM_v0add) ,(br 'bkM_v0sub) ,(br 'bkM_v0jrcxz) ,(br 'bkM_v0jmp) ,(br 'bkM_v0nop) ,(br 'bkM_v0ld) ,(br 'bkM_v0ldx) ,(br 'bkM_v0shr) ,(br 'bkM_v0st) ,(br 'bkM_v0stx)))
								(iand (La1i (inot (Lsyl ,sx anll))) (!! nexd n (!! nexd s (!! nexd b (!! nexd z (!! nexd d (!! nexd e (La1i (inot (Lsyl (eori (Lsyl ,sx (Lsyl anll anl)) (Lsyl ,sx anl)) bkM_emitTrap))))))))))))))))
		(theorem F bkM_atShift ((M P K B class))
			#"pNat P -> pNat K -> (a64_at M P K B <-> a64_at M (pAdd P K) mz B)"
			(let* ((e '(opsSym (Dadd02 (sylc pAddNat anl anr)))))
				`(exp (aneqd (bkM_fetchD (La1i mEqId) ,e) (Lsyl Teqeq1 (Lsyl x_byteCong ,e))))))
		# `a64_wrap` (R3.2.2)
		(theorem F bkMw_at ((X class) (y set) (bound r set))
			#"finiteNat y -> (pEl y (pAb r (paRem X word_mod64 r)) <-> paRem X word_mod64 y)"
			'(syl5bb (bitr bElCv (!! mBeta r @ aneqd bFin (Lsyl word_remCongR (bi2i mSetEq)))) bian1))
		(theorem F bkM_wrapEq ((X R class)) #"pNat R /\ paRem X word_mod64 R -> a64_wrap X = R"
			(fresh
				'(sylc (!! pTheid x) anl @ !! iald y @ exp @ bitrd (Lsyl (!! bkMw_at r) anr) @ bitrd
					(ibid
						(exp @ word_uniqueD (La1i word_mod64Nat) (Lsyl bNatCv anlr) (Lsyl anl anll) anr
							(Lsyl anr anll)) (exp @ mpbird (Lsyl word_remCongR anr) (Lsyl anr anll)))
					(bicomd (Lsyl bSingleAt anr)))))
		(theorem F bkM_wrapId ((X class)) #"pNat X -> paLT X word_mod64 -> a64_wrap X = X"
			'(exp @ Lsyl bkM_wrapEq @ iand anl @ Lmpd anr @ Lsyl (word_remSmall word_mod64Nat) anl))
		(theorem F bkM_rel8Fwd ((P B N class))
			#"pNat P -> pNat B -> paLT B u80 -> paLT (pAdd (pAdd P u2) B) word_mod64 -> (a64_rel8 P B N <-> N = pAdd (pAdd P u2) B)"
			(let* ((nS '(sylc pAddNat (sylc pAddNat an3l (La1i tu2)) anllr)) (wS `(sylc bkM_wrapId ,nS anr)))
				`(exp
					(exp
						(exp
							(ibid
								(exp (Lmpd (Lsyl anr anr) (eord (exp (mEqTrd (Lsyl anr anr) (anwll ,wS))) (exp (sylc absurd (Lsyl anl anr) (anwll anlr))))))
								(exp (iand (mpbird (Lsyl hWordCong anr) (anwl (iand ,nS anr))) (orld (iand (anwl anlr) (mEqTrd anr (opsSym (anwl ,wS)))))))))))))
		# Memory reads and writes
		(theorem F bkM_rdFun ((M A X Y class)) #"a64_rd M A X -> a64_rd M A Y -> X = Y"
			'(exp @ sylc Teqtr4 (Lsyl anr anl) (Lsyl anr anr)))
		(theorem F bkM_rdWord ((M A X class)) #"a64_rd M A X -> x_word X"
			(let* ((b (lambda (p) `(Lsyl x_fetchBound (Lsyl ,p anl)))))
				`(mpbird (Lsyl hWordCong anr)
					(x_prepend tu100000000000000 ,(b '(Lsyl anll (Lsyl anl anl)))
						(x_prepend tu1000000000000 ,(b '(Lsyl anlr (Lsyl anl anl)))
							(x_prepend tu10000000000 ,(b '(Lsyl anr (Lsyl anl anl)))
								(x_prepend tu100000000 ,(b '(Lsyl anr anl)) (x_prepend tu1000000 ,(b '(Lsyl anll (Lsyl anl anr))) (x_prepend tu10000 ,(b '(Lsyl anlr (Lsyl anl anr))) (x_prepend tu100 ,(b '(Lsyl anr (Lsyl anl anr))) ,(b '(Lsyl anr anr))))))))))))
		(theorem F bkM_wrRd ((M A X M2 class)) #"a64_wr M A X M2 -> a64_rd M2 A X"
			(fresh 'anlr))
		(theorem F bkM_wrSeq ((M A X M2 class)) #"a64_wr M A X M2 -> x_seq M2 /\ x_len M2 = x_len M"
			(fresh 'anll))
		(theorem F bkM_ltLe
			((G wff) (A B C class) (na #"G -> pNat A") (lt #"G -> paLT A B") (le #"G -> word_le B C"))
			#"G -> paLT A C"
			(mm1-proof
				(let* ((nd '(Lsyl indNatCv (Lsyl anrl anl))) (nk '(Lsyl indNatCv anrl)))
					(fresh
						`(!! opsUse d lt
							(!! opsUse k (anwl le)
								(word_ltI (sylc pAddNat ,nd ,nk) (mEqTrd (opsSym (Daddass (Lsyl pSuccNat (anwll na)) ,nd ,nk)) (mEqTrd (Lsyl Taddeq1 (Lsyl anrr anl)) anrr)))))))))
		(theorem F bkM_nlt
			((G wff) (X Y class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (h #"G -> ~ paLT X Y"))
			#"G -> word_le Y X"
			'(Lmpd (sylc word_compare nx ny) @ eord (exp anr) (exp @ sylc absurd (anwl h) anr)))
		# A write keeps the octets outside its 8 cells
		(theorem F bkM_wrKeep
			((G wff) (M A X M2 C class) (w #"G -> a64_wr M A X M2") (na #"G -> pNat A") (rx #"G -> x_rx M C")
				(d #"G -> (paLT C A \/ ~ paLT C (pAdd A u8))"))
			#"G -> x_at M2 (x_offset C) = x_at M (x_offset C)"
			(mm1-proof
				(let*
					((nK (list 'La1i (bkM-nat 4194304))) (no '(La1i pTheNat))
						(eA
							'(mEqTrd (Lsyl Taddeq2 (Lsyl x_offsetCong (opsSym (Dadd02 na))))
								(mEqTrd (Lsyl anl (Lsyl anll (Lsyl anll (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anlr w))))))) (Dadd02 na))))
						(eC '(Lsyl anl rx)) (nC '(Lsyl ripNat rx)))
					(let*
						((l3 (lambda (x) `(Lsyl ,x (Lsyl anl anll))))
							(c1
								`(exp (orld (casesd idd (exp (!! opsUse f (bkM_nlt ,no ,no anr) (word_noUp ,(l3 nC) (Lsyl indNatCv anrl) (Lsyl anr anll) (mEqTrd (Lsyl Taddeq1 (opsSym ,(l3 eA))) (mEqTrd (Daddass ,nK ,no (Lsyl indNatCv anrl)) (mEqTrd (Lsyl Taddeq2 anrr) ,(l3 eC)))))))))))
							(c2
								`(exp (orrd (inotda (sylc absurd (Lsyl anr anl) (mpbid (Lsyl word_ltCongL (Lsyl ,eC anll)) (mpbid (Lsyl ordLtCongR (mEqTrd (opsSym (Daddass ,nK ,no (La1i tu8))) (Lsyl Taddeq1 (Lsyl ,eA anll)))) (bkM_addLtD ,nK ,no anr)))))))))
						(fresh
							`(!! opsUseNat j ,no
								(mpbid (Teqeqd (Lsyl x_atCong anrr) (Lsyl x_atCong anrr)) (Lmpd (mpbird (oreqd (Lsyl word_ltCongL anrr) (noteqd (Lsyl word_ltCongL anrr))) (anwl (Lmpd d (eord ,c1 ,c2)))) (Lmpd (Lsyl indNatCv anrl) (Lsyl (!! eal j) (anwl (Lsyl anr w))))))))))))
		(theorem F bkM_wrByte
			((G wff) (M A X M2 C class) (w #"G -> a64_wr M A X M2") (na #"G -> pNat A")
				(f #"G -> x_fetch M C") (d #"G -> (paLT C A \/ ~ paLT C (pAdd A u8))"))
			#"G -> x_fetch M2 C /\ x_byte M2 C = x_byte M C"
			(mm1-proof
				(let* ((kp '(bkM_wrKeep w na (Lsyl anll f) d)) (rxM '(Lsyl anll f)))
					(fresh
						`(iand
							(iand
								(iand (iand (Lsyl anl ,rxM) (mpbird (Lsyl ordLtCongR (Lsyl anr (Lsyl anll w))) (Lsyl anr ,rxM))) (mpbird (Lsyl bNatCong ,kp) (Lsyl anlr f)))
								(mpbird (Lsyl word_ltCongL ,kp) (Lsyl anr f))) ,kp)))))
		(define bkM-ks
			(list (list 0 'mz '(Lsyl anll (Lsyl anl anl))) (list 1 'u1 '(Lsyl anlr (Lsyl anl anl)))
				(list 2 'u2 '(Lsyl anr (Lsyl anl anl))) (list 3 '(Tb1 u1) '(Lsyl anr anl))
				(list 4 'u4 '(Lsyl anll (Lsyl anl anr))) (list 5 '(Tb1 u2) '(Lsyl anlr (Lsyl anl anr)))
				(list 6 '(Tb0 (Tb1 u1)) '(Lsyl anr (Lsyl anl anr))) (list 7 '(Tb1 (Tb1 u1)) '(Lsyl anr anr))))
		# A write keeps a quadword that does not overlap it
		(theorem F bkM_wrOther ((M A X M2 B Y class))
			#"a64_wr M A X M2 -> a64_rd M B Y -> pNat A -> pNat B -> (~ paLT A (pAdd B u8) \/ ~ paLT B (pAdd A u8)) -> a64_rd M2 B Y"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 5))))
					(let* ((nB (g 4)) (nA (g 3)) (n8 '(La1i tu8)) (A8 `(sylc pAddNat ,(g 3) (La1i tu8))))
						(let*
							((by (lambda (r) (let ((%m7 r)) (cond ((and (mm1-pair? %m7) (mm1-pair? (cdr %m7)) (mm1-pair? (cdr (cdr %m7))) (mm1-null? (cdr (cdr (cdr %m7))))) (let* ((k (car %m7)) (kt (car (cdr %m7))) (p (car (cdr (cdr %m7))))) (let* ((nk (list 'La1i (bkM-nat k))) (nBk (list 'sylc 'pAddNat (g 4) (list 'La1i (bkM-nat k))))) (let* ((L `(exp (orld (bkM_ltLe (anwl ,nBk) (bkM_addLtD (anwl ,nB) (anwl ,nk) (La1i ,(bkM-lt k 8))) (bkM_nlt (anwl ,nA) (anwl (sylc pAddNat ,nB ,n8)) anr))))) (R `(exp (orrd (inotda (!! opsUse f (bkM_nlt (Lsyl ,nB anll) (Lsyl ,A8 anll) (Lsyl anr anl)) (word_noUp (Lsyl ,nBk (Lsyl anl anll)) (sylc pAddNat (Lsyl indNatCv anrl) ,nk) (Lsyl anr anl) (mEqTrd (opsSym (Daddass (Lsyl ,A8 (Lsyl anl anll)) (Lsyl indNatCv anrl) ,nk)) (Lsyl Taddeq1 anrr))))))))) `(bkM_wrByte ,(g 1) ,nA (Lsyl ,p (Lsyl anl ,(g 2))) (Lmpd ,(g 5) (eord ,L ,R))))))) (else (error "match: no arm matches" %m7)))))))
							(let* ((bs (map by bkM-ks)))
								(let* ((f (lambda (i) (list 'Lsyl 'anl (mm1-nth i bs)))) (e (lambda (i) (list 'opsSym (list 'Lsyl 'anr (mm1-nth i bs)))))) (fresh (bkM-exp 5 `(iand (iand (iand (iand (iand ,(f 0) ,(f 1)) ,(f 2)) ,(f 3)) (iand (iand (iand ,(f 4) ,(f 5)) ,(f 6)) ,(f 7))) (mEqTrd (Lsyl anr ,(g 2)) (x_digitEq ,(e 0) (x_digitEq ,(e 1) (x_digitEq ,(e 2) (x_digitEq ,(e 3) (x_digitEq ,(e 4) (x_digitEq ,(e 5) (x_digitEq ,(e 6) ,(e 7)))))))))))))))))))
		# The two kinds of step from a configuration
		(def F local bkM_out ((M P R class) (tr w set) (dummy m2 p2 r2 set)) wff
			#"E. p2 E. r2 E. m2 (a64_cfg p2 r2 m2 tr w /\ a64_ins M P R p2 r2 m2)")
		(def F local bkM_em ((M P R class) (dummy b d e p2 r2 z set)) wff
			#"E. p2 E. r2 E. b E. z E. d E. e x_emitStep M P R p2 r2 b z d e")
		(theorem F bkM_steps ((p r m tr t t2 set))
			#"a64_cfg p r m tr t -> iterEdge t t2 a64_step -> bkM_out m p r tr t2 \/ bkM_em m p r"
			(mm1-proof
				(let* ((inj '(sylc bkM_cfgInj anll (Lsyl anl anr))) (L (lambda (x) `(Lsyl ,x anl))))
					(let*
						((pa `(Lsyl anl ,inj)) (ra `(Lsyl anrl ,inj)) (ma `(Lsyl anl (Lsyl anrr ,inj)))
							(ta `(Lsyl anr (Lsyl anrr ,inj))))
						(let*
							((sil `(exp (orld (Lsyl (!! iex a5) (Lsyl (!! iex a6) (Lsyl (!! iex a7) (iand (mpbid (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anl anr) (opsSym ,(L ta))))) (Lsyl (Lsyl anr anr) anl)) (mpbid (bkM_insD (opsSym ,(L ma)) (opsSym ,(L pa)) (opsSym ,(L ra))) (Lsyl anr anr)))))))))
								(emi `(exp (orrd (Lsyl (!! iex a5) (Lsyl (!! iex a6) (Lmpd (Lsyl anr anr) (anwl (!! eximd b1 (!! eximd z1 (!! eximd d1 (!! eximd e1 (exp (mpbid (bkM_emitD (opsSym ,(L ma)) (opsSym ,(L pa)) (opsSym ,(L ra))) (Lsyl anl anr)))))))))))))))
							(fresh
								`(exp (Lmpd (Lsyl (bi1i (!! bkM_stepAt a1 a2 a3 a4 a5 a6 a7 a8 b1 z1 d1 e1)) anr) (Lcom12 (!! eex a1 (!! eex a2 (!! eex a3 (!! eex a4 (!! eex a5 (!! eex a6 (!! eex a7 (!! eex a8 (Lcom12 (exp (Lmpd (Lsyl anr anr) (Lsyl (eord ,sil ,emi) (iand anl (Lsyl anl anr)))))))))))))))))))))))))
