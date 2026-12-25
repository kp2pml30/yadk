# The process at a MOVZX of an octet or a MOV of one to memory
(define-library (backend amd64-baseline proof octetop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne bkM-cl1)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat suc)
		(prefix (only (backend amd64-baseline proof below) F) backend/amd64-baseline/proof/below:)
		(prefix (only (backend amd64-baseline proof baseop) F) backend/amd64-baseline/proof/baseop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/octetop"))
		(import-unit F backend/amd64-baseline/proof/below:F)
		(import-unit F backend/amd64-baseline/proof/baseop:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))

		(theorem F abl_twoCg ((V P I M J B C D class)) #"J = C /\ B = D -> (cpu_two V P I M J B <-> cpu_two V P I M C D)" '(:steps (by congr)))
		(theorem F abl_octetOne ((T A B class)) #"pNat A /\ (paRem T word_mod8 A /\ paRem T word_mod8 B) -> B = A"
			(mp* 'word_remUnique '(La1i word_mod8Nat)
				(mp* 'abj_belowNat`(mpbid (Lsyl ordLtCongR (La1i (Teqcom ,(suc 255)))) (Lsyl anl ,(pth 'anr 'anr))) (n 255))
				'anl (pth 'anr 'anr) (pth 'anr 'anl)))

		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define (g d p) `(Lsyl ,p ,(up d)))
		(define (next k) `(sylc pAddNat (Lsyl anr hw) ,(n k)))
		(define (octet-form body) `(orld (orld (orrd (orld (orld ,body))))))
		# G /\ `cpu_regOctet` /\ the names j, b and x of a form with the ModRM at I: the registers are J and B by TWO
		(define (regs m two given) `(Lsyl (ax_mp ,(nat m) abl_twoOne) (iand ,two ,given)))
		(define (value two) (cg 'congr_x_reg same (snd two)))
		(define (clash b1 p1 b2 p2) (bkM-cl1 b1 64 `(Lsyl anr (Lsyl abl_two ,p1)) b2 `(Lsyl anr (Lsyl abl_two ,p2))))
		(define (opcode-no a b given its) `(sylc absurd (La1i ,(bkM-ne a b)) (bkM_atFun ,given ,its)))

		# the 2 kinds of MOVZX differ in ModRM: MEM? tells which is there
		(define (zext mem?)
			(let* ((op (hc 'anl 'anl)) (two (if mem? (hc 'anl 'anr 'anl) (hc 'anl 'anr)))
					# after G /\ `cpu_reg` /\ the form of the names /\ MOVZX, 1 of its 2 kinds
					(is (regs (if mem? 64 192) (if mem? (pth 'anr 'anl 'anl) (pth 'anr 'anl)) (g 4 two)))
					(uniq (if mem?
						(mp* 'abp_loadUniq `(mpbid ,(cg 'congr_mem_raw_loadRel same (value is) same same) ,(pth 'anr 'anr 'anr)) (g 4 '(Lsyl abp_dataLoad (Lsyl anr hu))))
						`(Lsyl abl_octetOne (iand ,(g 4 '(Lsyl anl hu)) (iand ,(g 4 '(Lsyl anr hu))
							(mpbid (Lsyl word_remCongT ,(value is)) ,(pth 'anr 'anr 'anr)))))))
					(done `(iand (iand ,(pth 'anr 'anr 'anl) ,(pth 'anl 'anr 'anr 'anl 'anr))
						(mpbid ,(cg 'congr_x_movEffect same same (fst is) uniq) ,(pth 'anl 'anr 'anr 'anl 'anl))))
					(no (clash 64 (if mem? (g 4 two) (pth 'anr 'anl 'anl)) 192 (if mem? (pth 'anr 'anl) (g 4 two)))))
				`(!! abl_goKeep q s m q2 s2 m2 s3 hw ,(next (if mem? 5 4)) (!! abl_movTo s3 ,(hc 'anr 'anl) (Lsyl anl hu))
					,(octet-form (put 'j (g 1 (hc 'anr 'anl)) (put 'b (g 2 (hc 'anr 'anr)) (put 'x (g 3 '(Lsyl anl hu))
						`(orld (iand ,(g 4 op) (iand (iand (mpbird ,(cg 'congr_x_movEffect same same (at 3 1) (at 3 3)) (Lsyl anr ,(up 3))) ,same)
							(,(if mem? 'orld 'orrd) (iand
								(mpbird (Lsyl ,(if mem? 'abl_baseCg 'abl_twoCg) (iand ,(at 3 1) ,(at 3 2))) ,(g 4 (hc 'anl 'anr)))
								(iand ,same ,(if mem?
									`(mpbird ,(cg 'congr_mem_raw_loadRel same (cg 'congr_x_reg same (at 3 2)) same (at 3 3)) ,(g 4 '(Lsyl anr hu)))
									`(mpbird (Lsyl word_remCongT ,(cg 'congr_x_reg same (at 3 2))) (mpbird (Lsyl word_remCongR ,(at 3 3)) ,(g 4 '(Lsyl anr hu)))))))))))))))
					,(cases-ex `(Lmpd anr (Lsyl abl_zextOf (Lsyl (iand ,op ,two) anl))) '(j b x)
						`(Lmpd anr (eord
							(exp (Lmpd ,(pth 'anr 'anr 'anr) (eord ,(if mem? `(exp ,done) `(exp ,no)) ,(if mem? `(exp ,no) `(exp ,done)))))
							(exp ,(opcode-no 15 136 (g 3 (hc 'anl 'anl 'anl)) (pth 'anr 'anl 'anl))))))
					hx)))
		(theorem F pub abl_goLoadOctet ((G wff) (N X W J B U class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> ((a64_at W p u1 x_escape /\ a64_at W p u2 cpu_xB6) /\ cpu_baseAt W p (Tb1 u1) J B) /\ (pNat J /\ pNat B)")
				(hu #"G -> pNat U /\ mem_raw_loadRel (elf_data k N) (x_reg r B) u1 U")
				(hx #"G /\ x_movEffect r s J U -> abl_go N X (pAdd p (Tb1 u2)) s k"))
			#"G -> abl_go N X p r k"
			(zext #t))
		(theorem F pub abl_goZext ((G wff) (N X W J B U class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> ((a64_at W p u1 x_escape /\ a64_at W p u2 cpu_xB6) /\ cpu_two W p (Tb1 u1) cpu_xC0 J B) /\ (pNat J /\ pNat B)")
				(hu #"G -> pNat U /\ paRem (x_reg r B) word_mod8 U")
				(hx #"G /\ x_movEffect r s J U -> abl_go N X (pAdd p u4) s k"))
			#"G -> abl_go N X p r k"
			(zext #f))

		(theorem F pub abl_goStoreOctet ((G wff) (N X W J B class) (p r k set) (bound m m3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_at W p u1 cpu_x88 /\ cpu_baseAt W p u2 J B) /\ ((pNat J /\ pNat B) /\ (pNat (x_reg r J) /\ paLT (x_reg r J) word_mod8))")
				(hs #"G -> E. m3 mem_raw_storeRel (elf_data k N) (x_reg r B) u1 (x_reg r J) m3")
				(hx #"G /\ (mem_raw_storeRel k (x_reg r B) u1 (x_reg r J) m /\ elf_image m N = W) -> abl_go N X (pAdd p u4) r m"))
			#"G -> abl_go N X p r k"
			(let* ((rem (λ (d) (mp* 'word_remSmall '(La1i word_mod8Nat) (g d (hc 'anr 'anr 'anl)) (g d (hc 'anr 'anr 'anr)))))
					(is (regs 64 (pth 'anr 'anl 'anr 'anl) (g 3 (hc 'anl 'anr 'anl)))))
				`(!! abl_goPut q s m q2 s2 m2 m3 hw ,(next 4) hs
					,(octet-form (put 'j (g 1 (hc 'anr 'anl 'anl)) (put 'b (g 2 (hc 'anr 'anl 'anr)) (put 'x (g 3 (hc 'anr 'anr 'anl))
						`(orrd (iand (iand ,(g 4 (hc 'anl 'anl)) (mpbird (Lsyl abl_baseCg (iand ,(at 3 1) ,(at 3 2))) ,(g 4 (hc 'anl 'anr))))
							(iand (iand ,same ,same) (iand
								(mpbird (Lsyl word_remCongT ,(cg 'congr_x_reg same (at 3 1))) (mpbird (Lsyl word_remCongR ,(at 3 3)) ,(rem 4)))
								(mpbird ,(cg 'congr_mem_raw_storeRel same (cg 'congr_x_reg same (at 3 2)) same (at 3 3) same) (Lsyl anr ,(up 3)))))))))))
					,(cases-ex `(Lmpd anr (Lsyl abl_octetAtOf (Lsyl (iand ,(hc 'anl 'anl) ,(hc 'anl 'anr 'anl)) anl))) '(j b x)
						`(Lmpd anr (eord
							(exp ,(opcode-no 136 15 (g 3 (hc 'anl 'anl)) (pth 'anr 'anl 'anl)))
							(exp (iand ,(pth 'anr 'anr 'anl) (mpbid ,(cg 'congr_mem_raw_storeRel same (value is) same
									`(Lsyl abl_octetOne (iand ,(g 3 (hc 'anr 'anr 'anl)) (iand ,(rem 3)
										(mpbid (Lsyl word_remCongT ,(cg 'congr_x_reg same (fst is))) ,(pth 'anr 'anr 'anr 'anl))))) same)
								,(pth 'anr 'anr 'anr 'anr)))))))
					hx)))))
