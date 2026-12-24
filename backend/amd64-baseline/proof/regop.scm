# The process at an instruction between registers
(define-library (backend amd64-baseline proof regop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(prefix (only (backend amd64-baseline proof goins) F) backend/amd64-baseline/proof/goins:)
		(prefix (only (backend amd64-baseline proof form) F) backend/amd64-baseline/proof/form:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/regop"))
		(import-unit F backend/amd64-baseline/proof/goins:F)
		(import-unit F backend/amd64-baseline/proof/form:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		# from P : CTX -> E. XS A, in CTX /\ A: BODY
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (case-ex p x body) (cases-ex p (list x) body))
		(define nat bkM-nat)

		(theorem F pub abl_goEq ((N X P Q R T K M class)) #"P = Q /\ (R = T /\ K = M) -> (abl_go N X P R K <-> abl_go N X Q T M)"
			`(!! aleqd a (imeq1d (Lsyl Teqeq2 (Lsyl congr_pr (iand anl (Lsyl congr_pr anr)))))))
		(def F abl_atCode ((N W class) (p k set)) wff #"(xSet W /\ elf_image k N = W) /\ pNat p")

		# What a set maps an index to is a set: a part of the union of the union of its union
		(theorem F abl_unionAt ((d u t set) (bound i set)) #"A. i (zUnionElt i d -> i es. u) -> zUnionElt t d -> t es. u"
			`(!! get i (exp (exp (sylc (Lsyl memberFlip eqcom) ,(pth 'anl 'anl)
				(Lmpd (sylc (!! eximd w (anim1d memberFlip)) ,(pth 'anl 'anl) anr) ,(pth 'anl 'anr)))))))
		(theorem F abl_unionI ((d u t y set) (bound i set)) #"A. i (zUnionElt i d -> i es. u) -> t es. y -> y es. d -> t es. u"
			'(exp (exp (Lmpd (Lsyl zUnionI (iand (Lsyl anr anl) anr)) (Lsyl abl_unionAt (Lsyl anl anl))))))
		(theorem F abl_regIn ((r d1 d2 d3 k set) (J class) (bound i set))
			#"(A. i (zUnionElt i r -> i es. d1) /\ A. i (zUnionElt i d1 -> i es. d2)) /\ A. i (zUnionElt i d2 -> i es. d3) -> k ec. x_reg r J -> k es. d3"
			# the unions /\ (j = J /\ j r b) /\ k es. b, then the pair p of j and b in r, then its parts s and t
			(let ((in (λ (h a b) `(Lmpd ,b (Lmpd ,a (Lsyl abl_unionI (Lsyl ,h ,(up 3))))))))
				`(exp (Lmpd (Lsyl (bi1i (!! mBeta x (!! exeqd j (!! exeqd b (aneq2d elemEq))))) anr) (Lsyl
					(Lcom12 ,(binds 'eex '(j b) `(Lcom12 (exp ,(case-ex (pth 'anr 'anl 'anr) 'p
						(cases-ex (pth 'anr 'anl) '(s t)
							(in 'anr (pth 'anl 'anl 'anr 'anr)
								(in (pth 'anl 'anr) `(Lsyl upRight ,(pth 'anr 'anl 'anr))
									(in (pth 'anl 'anl) `(Lsyl upRight ,(pth 'anr 'anr)) `(Lsyl (bi1i mMember) ,(pth 'anl 'anr 'anr)))))))))))
					anl)))))
		(theorem F abl_pick ((a d k set) (p wff)) #"(k es. a <-> k es. d /\ p) -> (p -> k es. d) -> (k ec. a <-> p)"
			'(exp (bitrd (La1i mMember) (bitrd anl (ibid (La1i anr) (exp (iand (Lmpd anr (Lsyl anr anl)) anr)))))))
		(theorem F pub abl_regSet ((r set) (J class)) #"xSet (x_reg r J)"
			`(ax_mp (!! ax_un d1 i w) (!! eex d1 ,(case-ex '(La1i (!! ax_un d2 i w)) 'd2 (case-ex '(La1i (!! ax_un d3 i w)) 'd3
				'(Lmpd (La1i (! separate d3 a k #"k ec. x_reg r J")) (!! eximd a (exp (Lsyl (bi2i (!! df_cleq k))
					(Lmpd (Lsyl (!! iald k abl_regIn) anl) (Lsyl (!! al2imi k abl_pick) anr)))))))))))

		(theorem F abl_put ((G wff) (bound x set) (A class) (P (wff x)) (ha #"G -> xSet A") (h #"G /\ x = A -> P")) #"G -> E. x P"
			'(Lmpd ha (!! eximd x (exp h))))
		(theorem F abl_natSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		# by STEP, with the hypotheses MORE and the congruence INS of its instructions
		(define (keep-by step more ins)
			`(!! ,step q s m q2 s2 m2 (Lsyl ,(pth 'anl 'anl) hw) (Lsyl ,(pth 'anl 'anr) hw) ,@more
				,(case-ex 'hs 's3 `(!! abl_put q2 (Lsyl (Lsyl abl_natSet hq) anl) (!! abl_put s2 (La1i xSetS) (!! abl_put m2 (La1i xSetS)
					(iand (mpbird ,(cg ins same same same same (at 3 1) (at 3 2) (at 3 3)) (Lsyl hd ,(up 3)))
						(mEqTrd ,(cg 'congr_bytes_slice (at 3 3) same same) (Lsyl (Lsyl ,(pth 'anl 'anr) hw) ,(up 4))))))))
				(Lmpd (Lsyl hh (iand anl ,(pth 'anr 'anl))) (exp
					(mpbird ,(cg 'abl_goEq (pth 'anr 'anl 'anl) same (pth 'anr 'anl 'anr)) (Lsyl hx (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr))))))))
		(theorem F pub abl_goKeep ((G wff) (N X W Q class) (p r k set) (bound q s m q2 s2 m2 s3 set) (H (wff s)) (D (wff s3))
				(hw #"G -> abl_atCode N W p k") (hq #"G -> pNat Q") (hs #"G -> E. s3 D") (hd #"G /\ D -> cpu_reg W p r k Q s3 k")
				(hh #"G /\ cpu_reg W p r k q s m -> (q = Q /\ m = k) /\ H") (hx #"G /\ H -> abl_go N X Q s k"))
			#"G -> abl_go N X p r k"
			(keep-by 'abl_goStep '() 'congr_cpu_reg))
		(theorem F pub abl_goKeepIns ((G wff) (N X W Q class) (p r k set) (bound q s m q2 s2 m2 s3 set) (H (wff s)) (D (wff s3))
				(hw #"G -> abl_atCode N W p k") (hn #"G -> ~ x_byte W p = x_escape \/ ~ a64_at W p u1 x_syscall")
				(hq #"G -> pNat Q") (hs #"G -> E. s3 D") (hd #"G /\ D -> cpu_ins W p r k Q s3 k")
				(hh #"G /\ cpu_ins W p r k q s m -> (q = Q /\ m = k) /\ H") (hx #"G /\ H -> abl_go N X Q s k"))
			#"G -> abl_go N X p r k"
			(keep-by 'abl_goIns '(hn) 'congr_cpu_ins))

		(def F abl_rrAt ((V P O J B class)) wff
			#"(a64_at V P u1 O /\ cpu_two V P u2 cpu_xC0 J B) /\ (abl_quad O /\ (pNat O /\ (pNat J /\ pNat B)))")
		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define (num p) `(Lsyl abl_natSet ,p))
		(theorem F pub abl_goRR ((G wff) (N X W O J B class) (p r k set) (bound s s3 set)
				(hw #"G -> abl_atCode N W p k") (hc #"G -> abl_rrAt W p O J B")
				(hs #"G -> E. s3 cpu_quadOp r s3 O J (x_reg r B)")
				(hx #"G /\ cpu_quadOp r s O J (x_reg r B) -> abl_go N X (pAdd p (Tb1 u1)) s k"))
			#"G -> abl_go N X p r k"
			`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) (La1i ,(nat 3))) hs
				(orld (orld (orld (orld
					(!! abl_put o (Lsyl ,(num (hc 'anr 'anr 'anl)) anl) (!! abl_put j (Lsyl ,(num (hc 'anr 'anr 'anr 'anl)) ,(up 2))
						(!! abl_put b (Lsyl ,(num (hc 'anr 'anr 'anr 'anr)) ,(up 3)) (iand
							(iand (mpbird ,(cg 'congr_a64_at same same same (at 3 1)) (Lsyl ,(hc 'anl 'anl) ,(up 4)))
								(mpbird ,(cg 'congr_cpu_two same same same same (at 3 2) (at 3 3)) (Lsyl ,(hc 'anl 'anr) ,(up 4))))
							(iand (mpbird ,(cg 'congr_cpu_quadOp same same (at 3 1) (at 3 2) (cg 'congr_x_reg same (at 3 3))) (Lsyl anr ,(up 3)))
								(iand ,same ,same))))))))))
				,(cases-ex `(Lmpd anr (Lsyl abl_regRegOf (Lsyl (iand ,(hc 'anl) ,(hc 'anr 'anl)) anl))) '(o j b)
					(let ((two `(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(pth 'anr 'anl 'anr) (Lsyl ,(hc 'anl 'anr) ,(pth 'anl 'anl))))))
						`(iand ,(pth 'anr 'anr 'anr)
							(mpbid ,(cg 'congr_cpu_quadOp same same
									`(mEqTrd (opsSym ,(pth 'anr 'anl 'anl 'anr)) (Lsyl ,(hc 'anl 'anl 'anr) ,(pth 'anl 'anl)))
									(fst two) (cg 'congr_x_reg same (snd two)))
								,(pth 'anr 'anr 'anl)))))
				hx))
		(theorem F abl_movOf ((R S J X class)) #"cpu_quadOp R S cpu_x8B J X -> x_movEffect R S J X"
			(let ((no (λ (v) `(Lsyl (absurd ,(bkM-ne 139 v)) anl))))
				(with-dummies (y f) `(eori (eori anr ,(no 3)) (eori ,(no 43) (eori ,(no 35) (eori ,(no 11) ,(no 59))))))))
		(theorem F pub abl_goMov ((G wff) (N X W J B class) (p r k set) (bound s set)
				(hw #"G -> abl_atCode N W p k") (hc #"G -> abl_rrAt W p cpu_x8B J B")
				(hx #"G /\ x_movEffect r s J (x_reg r B) -> abl_go N X (pAdd p (Tb1 u1)) s k"))
			#"G -> abl_go N X p r k"
			(with-dummies (y f)
				`(!! abl_goRR s s3 hw hc
					(!! opsUse j ,(num (hc 'anr 'anr 'anr 'anl)) (Lmpd (La1i (!! abp_movSet s3 xSetS xSetS abl_regSet)) (!! eximd s3 (exp (orld (orld
						(iand ,same (mpbid ,(cg 'congr_x_movEffect same same (at 2 1) same) anr))))))))
					(Lsyl hx (iand anl (Lsyl abl_movOf anr))))))))
