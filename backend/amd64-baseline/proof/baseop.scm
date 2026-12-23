# The process at a MOV between a register and the word at another one
(define-library (backend amd64-baseline proof baseop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat suc add mul lt)
		(only (backend amd64-baseline proof shiftop) two-lit)
		(prefix (only (backend amd64-bootstrap proof valload) F) backend/amd64-bootstrap/proof/valload:)
		(prefix (only (backend amd64-baseline proof shiftop) F) backend/amd64-baseline/proof/shiftop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/baseop"))
		(import-unit F backend/amd64-bootstrap/proof/valload:F)
		(import-unit F backend/amd64-baseline/proof/shiftop:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))

		(def F abl_atBase ((V P R O J B class)) wff
			#"(a64_at V P u1 O /\ cpu_baseAt V P u2 J B) /\ ((pNat J /\ pNat B) /\ x_word (x_reg R B))")

		# -- 48 8B 43 00 and 48 89 43 00, which `cpu_quad` has

		(theorem F abl_two43 ((V P class)) #"a64_at V P mz x_rexW /\ a64_at V P u2 cpu_x43 -> cpu_two V P u2 u40 mz cpu_rbx" (two-lit 64 0 3))
		(theorem F abl_is43 ((V P J B class)) #"cpu_two V P u2 u40 J B /\ (a64_at V P mz x_rexW /\ a64_at V P u2 cpu_x43) -> J = mz /\ B = cpu_rbx"
			`(Lsyl (ax_mp ,(nat 64) abl_twoOne) (iand anl (Lsyl abl_two43 anr))))
		(def F local abl_rm0 ((V P R O class)) wff
			#"((a64_at V P mz x_rexW /\ a64_at V P u1 O) /\ (a64_at V P u2 cpu_x43 /\ a64_at V P (ms u2) mz)) /\ x_word (x_reg R cpu_rbx)")
		# the displacement 0, in the context ABL_RM0 /\ more, by P: context -> ABL_RM0
		(define (disp p) `(mpbird ,(cg 'congr_a64_at same same (tr `(La1i ,(add 2 1)) (sym `(La1i ,(suc 2)))) same) (Lsyl ,(pth 'anl 'anr 'anr) ,p)))
		(define (small p) `(mpbird (Lsyl word_ltCongL (Lsyl anr ,(disp p))) (La1i ,(lt 0 128))))
		(define (base p d) (tr `(Lsyl bkM_wrapCong (sylc pAddEq ,same ,d)) `(Lmpd (Lsyl (Lsyl anr anr) ,p) (Lmpd (Lsyl (Lsyl anl anr) ,p) (La1i abp_wrapId)))))
		(theorem F abl_rm0I ((V P R O A class)) #"abl_rm0 V P R O /\ A = x_reg R cpu_rbx -> cpu_rm V P R O A (pAdd P u4)"
			(let ((g (λ (d) `(Lsyl anl ,(up d)))))
				`(iand ,(pth 'anl 'anl 'anl) ,(put 'j (n 4) `(iand
					,(put 'w (n 1) (put 'd (n 0) `(iand
						(iand (orld (iand ,(at 3 2) (mpbird ,(cg 'congr_a64_at same same same
									(tr `(sylc pAddEq ,same (sylc pAddEq (La1i ,(mul 8 0)) ,same)) (tr `(sylc pAddEq ,same (La1i ,(add 0 3))) `(La1i ,(add 64 3)))))
								(Lsyl ,(pth 'anl 'anr 'anl) ,(g 3)))))
							(orld (iand ,(at 3 2) (iand (Lsyl anl ,(disp (g 3))) (orld (iand ,(small (g 3)) ,(tr (at 3 3) (sym `(Lsyl anr ,(disp (g 3)))))))))))
						(iand ,(tr `(Lsyl anr ,(up 3)) (sym (base (g 3) (at 3 3))))
							,(tr (at 3 1) (sym (tr `(sylc pAddEq (La1i ,(add 2 1)) ,(at 3 2)) `(La1i ,(add 3 1)))))))))
					(sylc pAddEq ,same ,(sym (at 1 1))))))))
		(theorem F abl_rm0Of ((V P R O A N class)) #"abl_rm0 V P R O /\ cpu_rm V P R O A N -> A = x_reg R cpu_rbx /\ N = pAdd P u4"
			(cases-ex `(Lmpd anr (Lsyl abp_rm43 ,(pth 'anl 'anl 'anr 'anl))) '(d)
				`(iand ,(tr (pth 'anr 'anr 'anl) (base '(Lsyl anl anl) (tr (mp* 'abp_sxPos (small '(Lsyl anl anl)) (pth 'anr 'anl)) `(Lsyl anr ,(disp '(Lsyl anl anl))))))
					,(tr (pth 'anr 'anr 'anr) `(sylc pAddEq ,same (La1i (mEqTr (Taddeq1 ,(add 2 1)) ,(add 3 1))))))))

		(define (quad-at a x path body)
			`(orld (orld (orrd (orrd (!! abl_put a ,a (!! abl_put x ,x ,(foldr (λ (or-in p) (list or-in p)) body path))))))))
		(theorem F abl_rm0Load ((V P K S U class) (r set))
			#"(abl_rm0 V P r cpu_x8B /\ (pNat U /\ mem_raw_loadRel K (x_reg r cpu_rbx) u8 U)) /\ x_movEffect r S x_rax U -> cpu_ins V P r K (pAdd P u4) S K"
			(with-dummies (y f) (quad-at '(La1i abl_regSet) `(Lsyl (Lsyl abl_natSet ,(pth 'anl 'anr 'anl)) anl) '(orld orld orld orld) `(iand
				(iand (Lsyl abl_rm0I (iand (Lsyl ,(pth 'anl 'anl) ,(up 2)) ,(at 2 1)))
					(mpbird ,(cg 'congr_mem_raw_loadRel same (at 2 1) same (at 2 2)) (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2))))
				(iand (mpbird ,(cg 'congr_x_movEffect same same same (at 2 2)) (Lsyl anr ,(up 2))) ,same)))))
		(theorem F abl_rm0Store ((V P K M class) (r set))
			#"abl_rm0 V P r cpu_x89 /\ mem_raw_storeRel K (x_reg r cpu_rbx) u8 (x_reg r x_rax) M -> cpu_ins V P r K (pAdd P u4) r M"
			(with-dummies (y f) (quad-at '(La1i abl_regSet) '(La1i (xSetN pZeroNat)) '(orld orld orld orrd) `(iand
				(Lsyl abl_rm0I (iand (Lsyl anl ,(up 2)) ,(at 2 1)))
				(iand (mpbird ,(cg 'congr_mem_raw_storeRel same (at 2 1) same same same) (Lsyl anr ,(up 2))) ,same)))))
		(theorem F abl_loadMov ((K A R S J U class) (bound x set))
			#"mem_raw_loadRel K A u8 U -> E. x (mem_raw_loadRel K A u8 x /\ x_movEffect R S J x) -> x_movEffect R S J U"
			`(Lcom12 (!! eex x (Lcom12 (exp (mpbid ,(cg 'congr_x_movEffect same same same (mp* 'abp_loadUniq (pth 'anr 'anl) 'anl)) ,(pth 'anr 'anr)))))))

		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define next `(sylc pAddNat (Lsyl anr hw) ,(n 4)))
		(define rm0 `(iand (iand (iand ,(pth 'anr 'anl) ,(pth 'anl 'anl 'anl)) (iand ,(pth 'anr 'anr) ,(pth 'anl 'anl 'anr 'anr 'anl)))
			(mpbid (Lsyl congr_x_word (Lsyl congr_x_reg (iand ,same (Lsyl anr (Lsyl abl_is43 (iand ,(pth 'anl 'anl 'anr 'anl) anr)))))) ,(pth 'anl 'anr 'anr))))
		# an instruction with these octets: its registers and all that `cpu_rm` asks
		(theorem F abl_rm0All ((V P R O J B class))
			#"abl_atBase V P R O J B /\ (a64_at V P mz x_rexW /\ a64_at V P u2 cpu_x43) -> (J = mz /\ x_reg R B = x_reg R cpu_rbx) /\ abl_rm0 V P R O"
			(let ((is `(Lsyl abl_is43 (iand ,(pth 'anl 'anl 'anr 'anl) anr))))
				`(iand (iand ,(fst is) (Lsyl congr_x_reg (iand ,same ,(snd is)))) ,rm0)))
		(define all0 '(Lsyl abl_rm0All (iand hc sp)))
		(define (g d p) `(Lsyl ,p ,(up d)))
		(define ops0 `(iand ,(pth 'anr 'anl) ,(pth 'anl 'anl 'anl)))
		(theorem F abl_goLoadOld ((G wff) (N X W J B U class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> abl_atBase W p r cpu_x8B J B") (hu #"G -> pNat U /\ mem_raw_loadRel k (x_reg r B) u8 U")
				(hx #"G /\ x_movEffect r s J U -> abl_go N X (pAdd p u4) s k")
				(sp #"G -> a64_at W p mz x_rexW /\ a64_at W p u2 cpu_x43"))
			#"G -> abl_go N X p r k"
			(let ((mov (λ (d v) (cg 'congr_x_movEffect same same (g d (fst (fst all0))) v))))
				`(!! abl_goKeepIns q s m q2 s2 m2 s3 hw (Lsyl (abl_noCall ,(bkM-ne 15 72)) (Lsyl anl sp)) ,next
					(!! abl_movTo s3 ,(hc 'anr 'anl 'anl) (Lsyl anl hu))
					(Lsyl abl_rm0Load (iand
						(Lsyl (iand ,(snd all0) (iand (Lsyl anl hu) (mpbid ,(cg 'congr_mem_raw_loadRel same (snd (fst all0)) same same) (Lsyl anr hu)))) anl)
						(mpbid ,(mov 1 same) anr)))
					,(cases-ex `(Lmpd anr (Lsyl abp_ldInv (Lsyl (iand (Lsyl anl sp) ,(hc 'anl 'anl)) anl))) '(a x)
						(let ((is `(Lsyl abl_rm0Of (iand ,(g 2 (snd all0)) ,(pth 'anr 'anl 'anl)))))
							`(iand (iand ,(snd is) ,(pth 'anr 'anr 'anr)) (mpbird ,(mov 2 (mp* 'abp_loadUniq (g 2 '(Lsyl anr hu))
								`(mpbid ,(cg 'congr_mem_raw_loadRel same (tr (fst is) (sym (g 2 (snd (fst all0))))) same same) ,(pth 'anr 'anl 'anr)))) ,(pth 'anr 'anr 'anl)))))
					hx)))

		# -- The others

		(theorem F abl_baseCg ((V P I J B C D class)) #"J = C /\ B = D -> (cpu_baseAt V P I J B <-> cpu_baseAt V P I C D)" '(:steps (by congr)))
		(define (opcode-no a b) `(sylc absurd (La1i ,(bkM-ne a b)) (bkM_atFun ,(g 3 (hc 'anl 'anl)) ,(pth 'anr 'anl))))
		# G /\ `cpu_reg` /\ the form of j and b /\ 1 of its 2 cases: the registers are J and B
		(define regs `(Lsyl (ax_mp ,(nat 64) abl_twoOne) (iand ,(pth 'anl 'anr 'anl 'anl 'anl) ,(g 3 (hc 'anl 'anr 'anl)))))
		(define reg-b (cg 'congr_x_reg same (snd regs)))
		(theorem F abl_goLoadNew ((G wff) (N X W J B U class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> abl_atBase W p r cpu_x8B J B") (hu #"G -> pNat U /\ mem_raw_loadRel k (x_reg r B) u8 U")
				(hx #"G /\ x_movEffect r s J U -> abl_go N X (pAdd p u4) s k")
				(ne #"G -> ~ (a64_at W p mz x_rexW /\ a64_at W p u2 cpu_x43)"))
			#"G -> abl_go N X p r k"
			(with-dummies (y) `(!! abl_goKeep q s m q2 s2 m2 s3 hw ,next (!! abl_movTo s3 ,(hc 'anr 'anl 'anl) (Lsyl anl hu))
				(orld (orld (orrd (orrd ,(put 'j (g 1 (hc 'anr 'anl 'anl)) (put 'b (g 2 (hc 'anr 'anl 'anr))
					`(iand (iand (mpbird (Lsyl abl_baseCg (iand ,(at 2 1) ,(at 2 2))) ,(g 3 (hc 'anl 'anr))) ,(g 3 'ne))
						(iand ,same (orld (iand ,(g 3 (hc 'anl 'anl)) (iand (!! abl_put x ,(g 3 '(Lsyl abl_natSet (Lsyl anl hu))) (iand
							(mpbird ,(cg 'congr_mem_raw_loadRel same (cg 'congr_x_reg same (at 3 2)) same (at 3 3)) ,(g 4 '(Lsyl anr hu)))
							(mpbird ,(cg 'congr_x_movEffect same same (at 3 1) (at 3 3)) (Lsyl anr ,(up 3))))) ,same)))))))))))
				,(cases-ex `(Lmpd anr (Lsyl abl_loadAtOf (Lsyl (iand ,(hc 'anl 'anl) ,(hc 'anl 'anr 'anl)) anl))) '(j b)
					`(Lmpd ,(pth 'anr 'anr 'anr) (eord
						(exp (iand (iand ,(pth 'anl 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr))
							(mpbid ,(cg 'congr_x_movEffect same same (fst regs) same) (Lmpd ,(pth 'anr 'anr 'anl)
								(Lsyl abl_loadMov (mpbird ,(cg 'congr_mem_raw_loadRel same reg-b same same) ,(g 3 '(Lsyl anr hu))))))))
						(exp ,(opcode-no 139 137)))))
				hx)))
		(theorem F pub abl_goLoadAt ((G wff) (N X W J B U class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> abl_atBase W p r cpu_x8B J B") (hu #"G -> pNat U /\ mem_raw_loadRel k (x_reg r B) u8 U")
				(hx #"G /\ x_movEffect r s J U -> abl_go N X (pAdd p u4) s k"))
			#"G -> abl_go N X p r k"
			`(casesda (!! abl_goLoadOld s (Lsyl hw anl) (Lsyl hc anl) (Lsyl hu anl) (Lsyl hx (iand (Lsyl anl anl) anr)) anr)
				(!! abl_goLoadNew s (Lsyl hw anl) (Lsyl hc anl) (Lsyl hu anl) (Lsyl hx (iand (Lsyl anl anl) anr)) anr)))

		# An instruction to Q that keeps the registers: H, or D by another name, is what it does with the memory
		(define (store-by step more ins)
			`(!! ,step q s m q2 s2 m2 (Lsyl ,(pth 'anl 'anl) hw) (Lsyl ,(pth 'anl 'anr) hw) ,@more
				,(cases-ex 'hs '(m3) `(!! abl_put q2 (Lsyl (Lsyl abl_natSet hq) anl) (!! abl_put s2 (La1i xSetS) (!! abl_put m2 (La1i xSetS)
					(iand (mpbird ,(cg ins same same same same (at 3 1) (at 3 2) (at 3 3)) (Lsyl hd (iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl anl ,(at 3 0)))))
						(mEqTrd ,(cg 'congr_bytes_slice (at 3 3) same same) (Lsyl anr ,(at 3 0))))))))
				(Lmpd (Lsyl hh (iand anl ,(pth 'anr 'anl))) (exp
					(mpbird ,(cg 'abl_goEq (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr) same) (Lsyl hx (iand ,(pth 'anl 'anl) (iand ,(pth 'anr 'anr) ,(pth 'anl 'anr 'anr)))))))))
		(theorem F abl_goPut ((G wff) (N X W Q class) (p r k set) (bound q s m q2 s2 m2 m3 set) (H (wff m)) (D (wff m3))
				(hw #"G -> abl_atCode N W p k") (hq #"G -> pNat Q") (hs #"G -> E. m3 (D /\ elf_image m3 N = W)") (hd #"G /\ D -> cpu_reg W p r k Q r m3")
				(hh #"G /\ cpu_reg W p r k q s m -> (q = Q /\ s = r) /\ H") (hx #"G /\ (H /\ elf_image m N = W) -> abl_go N X Q r m"))
			#"G -> abl_go N X p r k"
			(store-by 'abl_goStep '() 'congr_cpu_reg))
		(theorem F abl_goPutIns ((G wff) (N X W Q class) (p r k set) (bound q s m q2 s2 m2 m3 set) (H (wff m)) (D (wff m3))
				(hw #"G -> abl_atCode N W p k") (hn #"G -> ~ x_byte W p = x_escape \/ ~ a64_at W p u1 x_syscall")
				(hq #"G -> pNat Q") (hs #"G -> E. m3 (D /\ elf_image m3 N = W)") (hd #"G /\ D -> cpu_ins W p r k Q r m3")
				(hh #"G /\ cpu_ins W p r k q s m -> (q = Q /\ s = r) /\ H") (hx #"G /\ (H /\ elf_image m N = W) -> abl_go N X Q r m"))
			#"G -> abl_go N X p r k"
			(store-by 'abl_goIns '(hn) 'congr_cpu_ins))

		(theorem F abl_goStoreOld ((G wff) (N X W J B class) (p r k set) (bound m m3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> abl_atBase W p r cpu_x89 J B") (hs #"G -> E. m3 (mem_raw_storeRel k (x_reg r B) u8 (x_reg r J) m3 /\ elf_image m3 N = W)")
				(hx #"G /\ (mem_raw_storeRel k (x_reg r B) u8 (x_reg r J) m /\ elf_image m N = W) -> abl_go N X (pAdd p u4) r m")
				(sp #"G -> a64_at W p mz x_rexW /\ a64_at W p u2 cpu_x43"))
			#"G -> abl_go N X p r k"
			(let ((val (λ (d) (cg 'congr_x_reg same (g d (fst (fst all0)))))))
				`(!! abl_goPutIns q s m q2 s2 m2 m3 hw (Lsyl (abl_noCall ,(bkM-ne 15 72)) (Lsyl anl sp)) ,next hs
					(Lsyl abl_rm0Store (iand ,(g 1 (snd all0)) (mpbid ,(cg 'congr_mem_raw_storeRel same (g 1 (snd (fst all0))) same (val 1) same) anr)))
					,(cases-ex `(Lmpd anr (Lsyl abp_stInv (Lsyl (iand (Lsyl anl sp) ,(hc 'anl 'anl)) anl))) '(a x)
						(let ((is `(Lsyl abl_rm0Of (iand ,(g 2 (snd all0)) ,(pth 'anr 'anl)))))
							`(iand (iand ,(snd is) ,(pth 'anr 'anr 'anr))
								(mpbid ,(cg 'congr_mem_raw_storeRel same (tr (fst is) (sym (g 2 (snd (fst all0))))) same (sym (val 2)) same) ,(pth 'anr 'anr 'anl)))))
					hx)))
		(theorem F abl_goStoreNew ((G wff) (N X W J B class) (p r k set) (bound m m3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> abl_atBase W p r cpu_x89 J B") (hs #"G -> E. m3 (mem_raw_storeRel k (x_reg r B) u8 (x_reg r J) m3 /\ elf_image m3 N = W)")
				(hx #"G /\ (mem_raw_storeRel k (x_reg r B) u8 (x_reg r J) m /\ elf_image m N = W) -> abl_go N X (pAdd p u4) r m")
				(ne #"G -> ~ (a64_at W p mz x_rexW /\ a64_at W p u2 cpu_x43)"))
			#"G -> abl_go N X p r k"
			(with-dummies (y z)
			`(!! abl_goPut q s m q2 s2 m2 m3 hw ,next hs
				(orld (orld (orrd (orrd ,(put 'j (g 1 (hc 'anr 'anl 'anl)) (put 'b (g 2 (hc 'anr 'anl 'anr))
					`(iand (iand (mpbird (Lsyl abl_baseCg (iand ,(at 2 1) ,(at 2 2))) ,(g 3 (hc 'anl 'anr))) ,(g 3 'ne))
						(iand ,same (orrd (iand ,(g 3 (hc 'anl 'anl)) (iand
							(mpbird ,(cg 'congr_mem_raw_storeRel same (cg 'congr_x_reg same (at 2 2)) same (cg 'congr_x_reg same (at 2 1)) same) (Lsyl anr ,(up 2)))
							,same)))))))))))
				,(cases-ex `(Lmpd anr (Lsyl abl_storeAtOf (Lsyl (iand ,(hc 'anl 'anl) ,(hc 'anl 'anr 'anl)) anl))) '(j b)
					`(Lmpd ,(pth 'anr 'anr 'anr) (eord
						(exp ,(opcode-no 137 139))
						(exp (iand (iand ,(pth 'anl 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr))
							(mpbid ,(cg 'congr_mem_raw_storeRel same reg-b same (cg 'congr_x_reg same (fst regs)) same) ,(pth 'anr 'anr 'anl)))))))
				hx)))
		(theorem F pub abl_goStoreAt ((G wff) (N X W J B class) (p r k set) (bound m m3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> abl_atBase W p r cpu_x89 J B") (hs #"G -> E. m3 (mem_raw_storeRel k (x_reg r B) u8 (x_reg r J) m3 /\ elf_image m3 N = W)")
				(hx #"G /\ (mem_raw_storeRel k (x_reg r B) u8 (x_reg r J) m /\ elf_image m N = W) -> abl_go N X (pAdd p u4) r m"))
			#"G -> abl_go N X p r k"
			`(casesda (!! abl_goStoreOld m m3 (Lsyl hw anl) (Lsyl hc anl) (Lsyl hs anl) (Lsyl hx (iand (Lsyl anl anl) anr)) anr)
				(!! abl_goStoreNew m m3 (Lsyl hw anl) (Lsyl hc anl) (Lsyl hs anl) (Lsyl hx (iand (Lsyl anl anl) anr)) anr)))))
