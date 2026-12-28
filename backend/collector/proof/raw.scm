# The ops on memory and the system calls, in the ghost, which has more memory
(define-library (backend collector proof raw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof pure) apart elim-in)
		(prefix (only (backend collector proof objects) F) backend/collector/proof/objects:)
		(prefix (only (backend object proof effects) F) backend/object/proof/effects:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/raw"))
		(import-unit F backend/collector/proof/objects:F)
		(import-unit F backend/object/proof/effects:F)
		(define F (congr-lemmas F '((linux_amd64_op 6 #t) (wasip1_op 6 #t))))
		(define str string-append)
		(define word (pS (num 0) (num 64)))
		(define (exs names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))
		(define (ands . ps) (let ((r (reverse ps))) (fold (λ (q p) `(iand ,p ,q)) (car r) (cdr r))))

		# --The environment
		(define at-word `(cgf_envWord ,(num 64) ,V))
		(theorem F pub cgf_memEnv ((A F G T M V N class)) #"cgf_env A G T -> mem_raw_op F G M V N -> mem_raw_op F T M V N"
			(named (exs '(a p k b x) `(animd ,at-word (orimd (orimd (La1i Lid)
				(anim2d (exp (iand ,(mps `(cgf_envNat ,V) `(iand (Lsyl obl_bitsNat ,(pth 'anr 'anr 'anl 'anl 'anl)) anl) (fst 'anr)) ,(snd 'anr)))))
				(anim2d (anim1d ,at-word)))))))
		(theorem F pub cgf_sysEnv ((A F G T M V N E class)) #"cgf_env A G T -> linux_amd64_op F G M V N E -> linux_amd64_op F T M V N E"
			(named (exs '(n c r) `(animd (anim1d ,at-word)
				(orimd ,(exs '(f a x p) `(animd (animd ,at-word ,at-word) (orimd (La1i Lid) (orimd (La1i Lid) ,(exs '(k j y) `(anim1d ,at-word)))))) (La1i Lid))))))
		(theorem F pub cgf_fdEnv ((A F G T M V N E class)) #"cgf_env A G T -> wasip1_op F G M V N E -> wasip1_op F T M V N E"
			(named (exs '(f a n x p c r) `(anim1d (animd (animd ,at-word ,at-word) (anim1d ,at-word))))))

		# --The ops by their forms: what one asks for, and one with that
		(theorem F cgf_memUp ((F X G M V N class)) #"F = pr u2 X -> mem_raw_op F G M V N -> yb_op mz mz (pr u2 X) G M V N mz"
			`(exp (mpbid ,(congr 'congr_yb_op same same 'anl same same same same same) ,(fst (mps '(! obl_memDown (mz) (mz)) 'anl '(Lsyl (! obp_opMem (mz) _ (mz)) anr))))))
		(define (host-up from to) `(exp (mpbid ,(congr 'congr_yb_op same same 'anl same same same same same) ,(mps `(! ,to (mz) (mz)) 'anl `(Lsyl (! ,from (mz) _ (mz)) anr)))))
		(theorem F cgf_sysUp ((F X G M V N E class)) #"F = pr u4 X -> linux_amd64_op F G M V N E -> yb_op mz mz (pr u4 X) G M V N E" (host-up 'obp_opSys 'obl_sysDown))
		(theorem F cgf_fdUp ((F X G M V N E class)) #"F = pr u10 X -> wasip1_op F G M V N E -> yb_op mz mz (pr u10 X) G M V N E" (host-up 'obp_opFd 'obl_fdDown))
		(define call-at "((yb_at G f (yb_bv u40) x /\\ yb_at G a (yb_bv u40) p) /\\ yb_at G n (yb_bv u40) c)")
		(theorem F cgf_loadE ((F G M V N class) (a k set) (bound p x set))
			#"F = mem_raw_load a k -> mem_raw_op F G M V N -> (N = M /\ mz = mz) /\ E. p E. x ((yb_at G a (yb_bv u40) p /\ mem_raw_loadRel M p k x) /\ V = pr (yb_bv (pMul u8 k)) x)"
			`(syl6 (!! obl_loadOf p x ,V ,V) cgf_memUp))
		(theorem F cgf_storeE ((F G M V N class) (a k b set) (bound p x set))
			#"F = mem_raw_store a k b -> mem_raw_op F G M V N -> (V = mz /\ mz = mz) /\ E. p E. x (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ mem_raw_storeRel M p k x N))"
			`(syl6 (!! obl_storeOf p x ,V ,V ,V) cgf_memUp))
		(theorem F cgf_forgetE ((F G M V N class) (a b set) (bound p x set))
			#"F = mem_raw_forget a b -> mem_raw_op F G M V N -> (V = mz /\ mz = mz) /\ E. p E. x (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv u40) x /\ mem_raw_forgetRel M p x N))"
			`(syl6 (!! obl_forgetOf p x ,V ,V) cgf_memUp))
		(theorem F cgf_readE ((F G M V N E class) (f a n set) (bound x p c r set))
			(str "F = linux_amd64_read f a n -> linux_amd64_op F G M V N E -> E. x E. p E. c E. r ((" call-at " /\\ linux_amd64_readRel M x p c r N E) /\\ V = pr (yb_bv u40) r)")
			`(syl6 (!! obl_readOf x p c r ,V ,V ,V) cgf_sysUp))
		(theorem F cgf_writeE ((F G M V N E class) (f a n set) (bound x p c r set))
			(str "F = linux_amd64_write f a n -> linux_amd64_op F G M V N E -> N = M /\\ E. x E. p E. c E. r ((" call-at " /\\ linux_amd64_writeRel M x p c r E) /\\ V = pr (yb_bv u40) r)")
			`(syl6 (!! obl_writeOf x p c r ,V ,V ,V) cgf_sysUp))
		(theorem F cgf_listE ((F G M V N E class) (f a n set) (bound x p c r set))
			(str "F = linux_amd64_list f a n -> linux_amd64_op F G M V N E -> E. x E. p E. c E. r ((" call-at " /\\ linux_amd64_listRel M x p c r N E) /\\ V = pr (yb_bv u40) r)")
			`(syl6 (!! obl_listOf x p c r ,V ,V ,V) cgf_sysUp))
		(define ask-at (str "(" call-at " /\\ yb_at G j (yb_bv u40) y)"))
		(theorem F cgf_askE ((F G M V N E class) (k f a n j set) (bound x p c y r set))
			(str "F = linux_amd64_ask k f a n j -> linux_amd64_op F G M V N E -> N = M /\\ E. x E. p E. c E. y E. r ((" ask-at " /\\ linux_amd64_askRel M k x p c y r E) /\\ V = pr (yb_bv u40) r)")
			`(syl6 (!! obl_askOf x p c y r ,V ,V ,V ,V ,V) cgf_sysUp))
		(theorem F cgf_mmapE ((F G M V N E class) (n set) (bound c r set))
			#"F = linux_amd64_mmap n -> linux_amd64_op F G M V N E -> E = mz /\ E. c E. r ((yb_at G n (yb_bv u40) c /\ linux_amd64_mmapRel M c r N) /\ V = pr (yb_bv u40) r)"
			`(syl6 (!! obl_mmapOf c r ,V) cgf_sysUp))
		(theorem F cgf_fdReadE ((F G M V N E class) (f a n set) (bound x p c r set))
			(str "F = wasip1_read f a n -> wasip1_op F G M V N E -> E. x E. p E. c E. r ((" call-at " /\\ wasip1_readRel M x p c r N E) /\\ V = pr (yb_bv u40) r)")
			`(syl6 (!! obl_fdReadOf x p c r ,V ,V ,V) cgf_fdUp))
		(theorem F cgf_fdWriteE ((F G M V N E class) (f a n set) (bound x p c r set))
			(str "F = wasip1_write f a n -> wasip1_op F G M V N E -> N = M /\\ E. x E. p E. c E. r ((" call-at " /\\ wasip1_writeRel M x p c r E) /\\ V = pr (yb_bv u40) r)")
			`(syl6 (!! obl_fdWriteOf x p c r ,V ,V ,V) cgf_fdUp))
		(define (mem-op i p) (named (ex '(a p k b x) `(iand ,(fst 'anr) ,(dis i 3 p)))))
		(theorem F cgf_loadI ((F G M V N class) (bound a p k x b set))
			#"F = mem_raw_load a k /\ (yb_at G a (yb_bv u40) p /\ (mem_raw_loadRel M p k x /\ (V = pr (yb_bv (pMul u8 k)) x /\ N = M))) -> mem_raw_op F G M V N"
			(mem-op 0 `(iand anl ,(snd 'anr))))
		(theorem F cgf_storeI ((F G M V N class) (bound a p k b x set))
			#"F = mem_raw_store a k b /\ (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ (mem_raw_storeRel M p k x N /\ V = mz))) -> mem_raw_op F G M V N"
			(mem-op 1 `(iand anl ,(snd 'anr))))
		(theorem F cgf_forgetI ((F G M V N class) (bound a p b x k set))
			#"F = mem_raw_forget a b /\ (yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv u40) x /\ (mem_raw_forgetRel M p x N /\ V = mz))) -> mem_raw_op F G M V N"
			(mem-op 2 `(iand anl ,(snd 'anr))))
		# ATS is the fact of the 3 names, P that of the case
		(define (call-op ats p)
			(named (ex '(n c r) `(iand (iand ,(snd ats) ,(pth 'anr 'anr 'anr)) (orld ,(ex '(f a x p) `(iand ,(fst ats) ,p)))))))
		(theorem F cgf_readI ((F G M V N E class) (bound f a n x p c r set))
			(str "F = linux_amd64_read f a n /\\ (" call-at " /\\ (linux_amd64_readRel M x p c r N E /\\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E")
			(call-op (fst 'anr) `(orld (orld (iand anl ,(pth 'anr 'anr 'anl))))))
		(theorem F cgf_writeI ((F G M V N E class) (bound f a n x p c r set))
			(str "F = linux_amd64_write f a n /\\ (" call-at " /\\ ((linux_amd64_writeRel M x p c r E /\\ N = M) /\\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E")
			(call-op (fst 'anr) `(orld (orrd (iand anl ,(pth 'anr 'anr 'anl))))))
		(theorem F cgf_listI ((F G M V N E class) (bound f a n x p c r set))
			(str "F = linux_amd64_list f a n /\\ (" call-at " /\\ (linux_amd64_listRel M x p c r N E /\\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E")
			(call-op (fst 'anr) `(orrd (orld (iand anl ,(pth 'anr 'anr 'anl))))))
		(theorem F cgf_askI ((F G M V N E class) (bound k f a n j x p c y r set))
			(str "F = linux_amd64_ask k f a n j /\\ (" ask-at " /\\ ((linux_amd64_askRel M k x p c y r E /\\ N = M) /\\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E")
			(call-op (pth 'anr 'anl 'anl) `(orrd (orrd ,(ex '(k j y) `(iand ,(pth 'anr 'anl 'anr) (iand anl ,(pth 'anr 'anr 'anl))))))))
		(theorem F cgf_mmapI ((F G M V N E class) (bound n c r set))
			#"F = linux_amd64_mmap n /\ (yb_at G n (yb_bv u40) c /\ ((linux_amd64_mmapRel M c r N /\ E = mz) /\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E"
			(named (ex '(n c r) `(iand (iand ,(fst 'anr) ,(pth 'anr 'anr 'anr)) (orrd (iand anl ,(pth 'anr 'anr 'anl)))))))
		(define (fd-op i p)
			(named (ex '(f a n x p c r) `(iand (iand ,(pth 'anr 'anl 'anl) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr 'anr))) ,(dis i 2 p)))))
		(theorem F cgf_fdReadI ((F G M V N E class) (bound f a n x p c r set))
			(str "F = wasip1_read f a n /\\ (" call-at " /\\ (wasip1_readRel M x p c r N E /\\ V = pr (yb_bv u40) r)) -> wasip1_op F G M V N E")
			(fd-op 0 `(iand anl ,(pth 'anr 'anr 'anl))))
		(theorem F cgf_fdWriteI ((F G M V N E class) (bound f a n x p c r set))
			(str "F = wasip1_write f a n /\\ (" call-at " /\\ ((wasip1_writeRel M x p c r E /\\ N = M) /\\ V = pr (yb_bv u40) r)) -> wasip1_op F G M V N E")
			(fd-op 1 `(iand anl ,(pth 'anr 'anr 'anl))))
		(theorem F cgf_memE ((F G M V N class) (bound a p k b x set))
			#"mem_raw_op F G M V N -> E. a E. p E. k E. b E. x (yb_at G a (yb_bv u40) p /\ (F = mem_raw_load a k /\ (mem_raw_loadRel M p k x /\ (V = pr (yb_bv (pMul u8 k)) x /\ N = M)) \/ F = mem_raw_store a k b /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ (mem_raw_storeRel M p k x N /\ V = mz)) \/ F = mem_raw_forget a b /\ (yb_at G b (yb_bv u40) x /\ (mem_raw_forgetRel M p x N /\ V = mz))))"
			'Lid)
		(theorem F cgf_sysE ((F G M V N E class) (bound f a n x p c r k j y set))
			(str #"linux_amd64_op F G M V N E -> E. n E. c E. r ((yb_at G n (yb_bv u40) c /\ V = pr (yb_bv u40) r) /\ (E. f E. a E. x E. p ((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ "
				#"((F = linux_amd64_read f a n /\ linux_amd64_readRel M x p c r N E \/ F = linux_amd64_write f a n /\ (linux_amd64_writeRel M x p c r E /\ N = M)) \/ "
				#"(F = linux_amd64_list f a n /\ linux_amd64_listRel M x p c r N E \/ "
				#"E. k E. j E. y (yb_at G j (yb_bv u40) y /\ (F = linux_amd64_ask k f a n j /\ (linux_amd64_askRel M k x p c y r E /\ N = M)))))) \/ "
				#"F = linux_amd64_mmap n /\ (linux_amd64_mmapRel M c r N /\ E = mz)))")
			'Lid)
		(theorem F cgf_fdE ((F G M V N E class) (bound f a n x p c r set))
			#"wasip1_op F G M V N E -> E. f E. a E. n E. x E. p E. c E. r (((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ (yb_at G n (yb_bv u40) c /\ V = pr (yb_bv u40) r)) /\ (F = wasip1_read f a n /\ wasip1_readRel M x p c r N E \/ F = wasip1_write f a n /\ (wasip1_writeRel M x p c r E /\ N = M)))"
			'Lid)

		# --Values
		(theorem F pub cgf_memVal ((A F G M V N class)) #"mem_raw_op F G M V N -> cgf_val A V V"
			(let* ((none (pth 'anr 'anr 'anr 'anr)) (null `(exp (mpbird ,(congr 'congr_cgf_val same same none) (Lsyl cgf_valNull ,none)))))
				(named `(ax_mp tru ,(elim '(a p k b x) `(Lmpd ,(snd 'anr) (eord (eord
					(exp ,(mps `(cgf_valBits ,V) (pth 'anr 'anr 'anl 'anr 'anl) (pth 'anr 'anr 'anr 'anl))) ,null) ,null)))))))
		(theorem F cgf_sysIs ((F G M V N E class) (bound n c r set)) #"linux_amd64_op F G M V N E -> E. r V = pr (yb_bv u40) r"
			(named '(!! eex n (!! eex c (!! eximi r (Lsyl anr anl))))))
		(theorem F cgf_fdIs ((F G M V N E class) (bound f a n x p c r set)) #"wasip1_op F G M V N E -> E. r V = pr (yb_bv u40) r"
			(named (foldr (λ (x p) `(!! eex ,x ,p)) `(!! eximi r ,(pth 'anl 'anr 'anr)) '(f a n x p c))))
		(define (word-val is) (named `(Lsyl (!! eex r (sylc (cgf_valSelf ,word ,V) (La1i (cgf_bvNe ,(num 64))) Lid)) ,is)))
		(define (word-some is) (named `(Lsyl (!! eex r (mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i (xPairNe ,word)))) ,is)))
		(theorem F pub cgf_sysVal ((A F G M V N E class)) #"linux_amd64_op F G M V N E -> cgf_val A V V" (word-val '(!! cgf_sysIs n c r)))
		(theorem F pub cgf_fdVal ((A F G M V N E class)) #"wasip1_op F G M V N E -> cgf_val A V V" (word-val '(!! cgf_fdIs f a n x p c r)))
		(theorem F cgf_sysSome ((F G M V N E class)) #"linux_amd64_op F G M V N E -> ~ V = mz" (word-some '(!! cgf_sysIs n c r)))
		(theorem F cgf_fdSome ((F G M V N E class)) #"wasip1_op F G M V N E -> ~ V = mz" (word-some '(!! cgf_fdIs f a n x p c r)))

		# --The program and the ghost, both with the environment g. In the context are D facts after what is known of both
		(define states #"obl_split n m W /\ (abp_ybMap g /\ obl_fitsEnv g) -> ")
		(define (split-at d) (fst (up d)))
		(define (same-word d at0 at1) (mps `(obl_oneAt ,V ,word ,V ,V) (pth (up d) 'anr 'anl) at0 at1))
		(define (address d at) `(Lsyl anl (Lsyl anr ,(mps `(obl_fitsAt ,V ,V) (pth (up d) 'anr 'anr) at))))
		(define (in-split d at) `(iand ,(split-at d) ,(address d at)))
		(define (down p) `(Lsyl ,p anl))

		# --What the ghost may do. Fact 1 is the op of the program, 2 its operands, 3 its case
		(theorem F pub cgf_memGo ((F W class) (n m g v u set) (bound y set))
			(str states "mem_raw_op F g m v u -> E. y mem_raw_op F g n v y")
			(let* ((at-p (fst 'anlr)) (there (λ (p) (mps 'obl_readable (in-split 3 at-p) p))) (at-b (pth 'anr 'anr 'anl)) (rel (pth 'anr 'anr 'anr 'anl))
					(may (λ (can op) `(exp (Lmpd ,can (!! eximd y (exp (Lsyl ,op
						,(ands (down (fst 'anr)) (down at-p) (down at-b) 'anr (down (pth 'anr 'anr 'anr 'anr)))))))))))
				(named `(exp (Lmpd (Lsyl (!! cgf_memE a p k b x) anr) ,(elim '(a p k b x) `(Lmpd ,(snd 'anr) (eord (eord
					,(let ((r (pth 'anr 'anr 'anl)))
						`(exp (!! xPut y ,V (Lsyl (!! cgf_loadI a p k x b) ,(ands (down (fst 'anr)) (down at-p)
							(down `(mpbird ,(mps 'obl_loadIn (in-split 3 at-p) (pth r 'anl 'anr)) ,r)) (down (pth 'anr 'anr 'anr 'anl)) 'anr)))))
					,(may (mps `(!! abp_storeSet y ,V) (address 3 at-p) `(iand (iand ,(pth rel 'anl 'anl) ,(there (pth rel 'anl 'anr))) ,(pth rel 'anr 'anl)))
						'(!! cgf_storeI a p k b x)))
					,(may (mps '(!! obl_forgetCan y) (address 3 at-p) (there (fst rel)) rel) '(!! cgf_forgetI a p b x k))))))))))
		(define (may op value event p) (put-names '() `((w ,value) (y ,V) (i ,event)) (λ (lf eq) (lf `(,op F g n w y i) p))))
		# a read and a write of a host, at the depth D of their case, by ARGS, what the names have, and V-IS. (WINDOW P) is the window from
		# what the op asks for
		(define sys-window fst)
		(define (list-window p) `(Lsyl obl_listWindow ,p))
		(define (fd-window p) (snd (fst p)))
		(define (may-read d op window any intro args v-is)
			(let ((at-p (pth args 'anl 'anr)) (r (snd 'anr)))
				`(exp (Lmpd ,(mps `(! ,any W _ _ _ _ _ _ _ _ l ,V) `(iand ,(address d at-p) ,(mps 'obl_readable (in-split d at-p) (window r))) r) ,(elim '(l)
					(may op V V `(Lsyl (!! ,intro f a n1 j p c r) ,(ands (down (fst 'anr)) (down args) (fst 'anr) (down v-is)))))))))
		(define (may-write d op window out intro args v-is)
			(let ((r (pth 'anr 'anr 'anl)))
				`(exp ,(may op V V `(Lsyl (!! ,intro f a n1 j p c r) ,(ands (fst 'anr) args
					`(iand (mpbird ,(mps out (in-split d (pth args 'anl 'anr)) (window r)) ,r) ,same) v-is))))))
		(theorem F cgf_sysMay ((F W class) (n m g v u e set) (bound w y i set))
			(str states "linux_amd64_op F g m v u e -> E. w E. y E. i linux_amd64_op F g n w y i")
			(let* ((at-c (fst (at 4 2))) (v-is (snd (at 4 2))) (args `(iand ,(at 4 3) ,at-c))
					# the paths are the same in the memory of the ghost
					(may-ask (may 'linux_amd64_op V V `(Lsyl (!! cgf_askI k2 f a n1 j2 j p c y2 r) ,(ands (pth 'anr 'anr 'anl) `(iand ,args ,(fst 'anr))
						`(iand ,(mps 'ask_relIn `(iand (Lsyl obl_askIn ,(split-at 4)) (iand ,(address 4 (pth args 'anl 'anr)) ,(address 4 (fst 'anr)))) (pth 'anr 'anr 'anr 'anl)) ,same)
						v-is)))))
				(named `(exp (Lmpd (Lsyl (!! cgf_sysE f a n1 j p c r k2 j2 y2) anr) ,(elim-in '(n1 c r) `(eord
					,(elim-in '(f a j p) `(eord
						(eord
							,(may-read 4 'linux_amd64_op sys-window 'obl_readAny 'cgf_readI args v-is)
							,(may-write 4 'linux_amd64_op sys-window 'obl_writeOut 'cgf_writeI args v-is))
						(eord
							,(may-read 4 'linux_amd64_op list-window 'obl_listAny 'cgf_listI args v-is)
							,(elim '(k2 j2 y2) may-ask))))
					(exp (Lmpd (La1i (!! obl_mmapCan l)) ,(elim '(l)
						`(!! opsUse h (La1i ,(pS word V)) ,(may 'linux_amd64_op V (num 0) `(Lsyl (!! cgf_mmapI n1 c l) ,(ands (fst (at 5 3)) (down at-c) `(iand anlr ,same) 'anr))))))))))))))
		(theorem F cgf_fdMay ((F W class) (n m g v u e set) (bound w y i set))
			(str states "wasip1_op F g m v u e -> E. w E. y E. i wasip1_op F g n w y i")
			(let* ((facts (at 3 2)) (v-is (pth facts 'anl 'anr 'anr)) (args `(iand ,(pth facts 'anl 'anl) ,(pth facts 'anl 'anr 'anl))))
				(named `(exp (Lmpd (Lsyl (!! cgf_fdE f a n1 j p c r) anr) ,(elim '(f a n1 j p c r) `(Lmpd ,(snd 'anr) (eord
					,(may-read 3 'wasip1_op fd-window 'obl_fdReadAny 'cgf_fdReadI args v-is)
					,(may-write 3 'wasip1_op fd-window 'obl_fdWriteOut 'cgf_fdWriteI args v-is)))))))))
		(define (host-go some may)
			`(exp (iand (Lsyl ,some anr) (Lsyl (!! eximi w (!! eximi y (!! eximi i (iand ,some Lid)))) (imp (!! ,may w y i))))))
		(theorem F pub cgf_sysGo ((F W class) (n m g v u e set) (bound w y i set))
			(str states "linux_amd64_op F g m v u e -> ~ v = mz /\\ E. w E. y E. i (~ w = mz /\\ linux_amd64_op F g n w y i)")
			(host-go 'cgf_sysSome 'cgf_sysMay))
		(theorem F pub cgf_fdGo ((F W class) (n m g v u e set) (bound w y i set))
			(str states "wasip1_op F g m v u e -> ~ v = mz /\\ E. w E. y E. i (~ w = mz /\\ wasip1_op F g n w y i)")
			(host-go 'cgf_fdSome 'cgf_fdMay))

		# --What the ghost does. Fact 1 is the op of the program, 2 of the ghost, 3 the operands of the program, then its case; then
		# those of the ghost, and at last the memory of the program after it, z
		(define (there d rel at0 at1 size) `(mpbid ,(congr 'congr_mem_raw_writable same (same-word d at0 at1) size) ,rel))
		(define split-z `(mpbird ,(congr 'congr_obl_split same 'anr same) ,(down (snd 'anr))))
		(define (put-z set op split) `(Lmpd ,set (!! eximd z (exp (iand ,op ,split)))))
		# from DID, that the op may be done and that the memory is the same again
		(define (after did names set op)
			`(Lmpd ,did ,(elim names (put-z set op split-z))))
		(define (z-in rel . eqs) `(mpbird ,(apply congr (cons rel eqs)) ,(down (fst 'anr))))
		(theorem F pub cgf_memBack ((F W class) (n m g v u w y set) (bound z set))
			(str states "mem_raw_op F g m v u -> mem_raw_op F g n w y -> E. z (mem_raw_op F g m w z /\\ obl_split y z W)")
			(let* ((of (λ (d . path) (apply pth (cons (at d 4) (cons 'anr path))))) (at-p (fst (at 6 3))) (own (λ path (apply pth (cons 'anr path)))) (at-q (own 'anl))
					(ghost (λ (inv p) `(exp (Lmpd ,(mps inv (fst 'anr) (at 4 2)) ,(apart (elim '(q s) p))))))
					(form (λ (d) (fst (at d 4)))) (did (λ (k . path) (apply pth (cons (at k 6) path)))) (none (λ (d) (fst (at d 5)))))
				(named `(exp (exp (Lmpd (Lsyl (!! cgf_memE a p k b x) anlr) ,(elim '(a p k b x) `(Lmpd ,(snd 'anr) (eord (eord
					,(ghost '(!! cgf_loadE q s)
						(let ((at-q (own 'anl 'anl)))
							`(!! xPut z ,V (iand
								(Lsyl (!! cgf_loadI a q k s b) ,(ands (form 7) (down at-q)
									(down `(mpbid ,(mps 'obl_loadIn (in-split 6 at-q) (there 6 (of 6 'anl 'anl 'anr) at-p at-q same)) ,(own 'anl 'anr))) (down (own 'anr)) 'anr))
								(mpbird ,(congr 'congr_obl_split (none 7) 'anr same) ,(split-at 7))))))
					,(ghost '(!! cgf_storeE q s)
						`(Lmpd ,(mps 'obl_storeIn (in-split 6 at-q) (there 6 (of 6 'anr 'anl 'anl 'anr) at-p at-q same) (own 'anr 'anr))
							(exp ,(put-z (mps `(obl_storeSet ,V) (address 7 (did 7 'anl)) (fst 'anr))
								`(Lsyl (!! cgf_storeI a q k b s) ,(ands (form 8) (did 8 'anl) (did 8 'anr 'anl) (z-in 'congr_mem_raw_storeRel same same same same 'anr) (none 8))) split-z)))))
					,(ghost '(!! cgf_forgetE q s)
						(after (mps '(!! obl_forgetIn o) (in-split 6 at-q) (there 6 (of 6 'anr 'anl 'anl) at-p at-q (same-word 6 (of 6 'anl) (own 'anr 'anl))) (own 'anr 'anr)) '(o)
							(mps `(obl_forgetSet ,V) (address 7 (did 7 'anl)) (fst 'anr))
							`(Lsyl (!! cgf_forgetI a q b s k) ,(ands (form 8) (did 8 'anl) (did 8 'anr 'anl) (z-in 'congr_mem_raw_forgetRel same same same 'anr) (none 8))))))))))))))
		# a read of a host, INV that the ghost did it, as the fact D; before that its case. The program had p at (AT-P D) and c at (AT-C D)
		(define (back-read d inv window any intro at-p at-c)
			(let* ((ghost (λ (k . path) (apply pth (cons (at k d) path)))) (at-q (ghost d 'anl 'anl 'anl 'anr)))
				`(exp (Lmpd ,(mps `(!! ,inv h q s o) (fst 'anr) (at (- d 1) 2)) ,(elim '(h q s o)
					`(Lmpd ,(mps `(! ,any W _ _ _ _ _ _ _ _ z ,V)
							`(iand ,(address d at-q) ,(there d (window (snd (at d (- d 1)))) (at-p d) at-q (same-word d (at-c d) (ghost d 'anl 'anl 'anr)))) (ghost d 'anl 'anr))
						(!! eximd z (exp (iand
							(Lsyl (!! ,intro f a n1 h q s o) ,(ands (fst (at (+ d 1) (- d 1))) (ghost (+ d 1) 'anl 'anl) (fst 'anr) (ghost (+ d 1) 'anr)))
							(Lmpd ,(split-at (+ d 1)) ,(snd 'anr)))))))))))
		# a write, the same but for 1 fact between: the memory of the ghost is as before
		(define (back-write d inv window out intro at-p at-c)
			(let* ((ghost (λ (path) (apply pth (cons 'anr path)))) (args (ghost '(anl anl))) (at-q (pth args 'anl 'anr)))
				`(exp (Lmpd ,(mps `(!! ,inv h q s o) (fst 'anr) (at (- d 2) 2)) ,(apart (elim '(h q s o)
					`(!! xPut z ,V (iand
						(Lsyl (!! ,intro f a n1 h q s o) ,(ands (fst (at (+ d 1) (- d 2))) (down args)
							`(iand ,(down `(mpbid ,(mps out (in-split d at-q) (there d (window (pth (at d (- d 2)) 'anr 'anl)) (at-p d) at-q (same-word d (at-c d) (snd args))))
								,(ghost '(anl anr)))) anr) (down (ghost '(anr)))))
						(mpbird ,(congr 'congr_obl_split (at (+ d 1) (- d 1)) 'anr same) ,(split-at (+ d 1)))))))))))
		(theorem F pub cgf_sysBack ((F W class) (n m g v u e w y i set) (bound z set))
			(str states "linux_amd64_op F g m v u e -> linux_amd64_op F g n w y i -> E. z (linux_amd64_op F g m w z i /\\ obl_split y z W)")
			(let* ((at-c (λ (d) (fst (at d 3)))) (at-p (λ (d) (snd (at d 4))))
					# as a write: fact 5 is the case, 6 that the memory of the ghost is as before, 7 that it did the call
					(did (λ path (apply pth (cons 'anr path)))) (args (did 'anl 'anl)) (at-q (did 'anl 'anl 'anl 'anl 'anr)) (at-w (did 'anl 'anl 'anr))
					(rel `(mpbid ,(congr 'congr_linux_amd64_askRel same same (same-word 7 (fst (at 7 4)) (did 'anl 'anl 'anl 'anl 'anl)) (same-word 7 (at-p 7) at-q)
							(same-word 7 (at-c 7) (did 'anl 'anl 'anl 'anr)) (same-word 7 (fst (at 7 5)) at-w) same same)
						,(pth (at 7 5) 'anr 'anr 'anl)))
					(back-ask `(Lmpd ,(mps '(!! cgf_askE h q s l o) (pth 'anr 'anr 'anl) (at 5 2)) ,(apart (elim '(h q s l o) `(!! xPut z ,V (iand
						(Lsyl (!! cgf_askI k2 f a n1 j2 h q s l o) ,(ands (pth (at 8 5) 'anr 'anl) (down args)
							`(iand ,(down (mps 'ask_relBack `(iand (iand (Lsyl obl_askIn ,(split-at 7)) (iand ,(address 7 at-q) ,(address 7 at-w))) ,rel) (did 'anl 'anr))) anr) (down (did 'anr))))
						(mpbird ,(congr 'congr_obl_split (at 8 6) 'anr same) ,(split-at 8)))))))))
				(named `(exp (exp (Lmpd (Lsyl (!! cgf_sysE f a n1 j p c r k2 j2 y2) anlr) ,(elim-in '(n1 c r) `(eord
					,(elim-in '(f a j p) `(eord
						(eord
							,(back-read 6 'cgf_readE sys-window 'obl_readAny 'cgf_readI at-p at-c)
							,(back-write 7 'cgf_writeE sys-window 'obl_writeOut 'cgf_writeI at-p at-c))
						(eord
							,(back-read 6 'cgf_listE list-window 'obl_listAny 'cgf_listI at-p at-c)
							,(elim '(k2 j2 y2) back-ask))))
					(exp (Lmpd ,(mps '(!! cgf_mmapE s o) (fst 'anr) (at 4 2)) ,(apart (elim '(s o)
						(let ((done (λ (set) `(exp ,(put-z set
								`(Lsyl (!! cgf_mmapI n1 s o) ,(ands (fst (at 8 4)) (pth (at 8 6) 'anl 'anl) `(iand ,(z-in 'congr_linux_amd64_mmapRel same same same 'anr) ,(at 8 5)) (snd (at 8 6)))) split-z)))))
							`(Lmpd ,(mps 'obl_mmapIn (split-at 6) (pth 'anr 'anl 'anr)) (eord ,(done `(La1i ,V)) ,(done `(Lsyl (obl_mmapSet ,V) ,(fst 'anr))))))))))))))))))
		(theorem F pub cgf_fdBack ((F W class) (n m g v u e w y i set) (bound z set))
			(str states "wasip1_op F g m v u e -> wasip1_op F g n w y i -> E. z (wasip1_op F g m w z i /\\ obl_split y z W)")
			(let* ((at-c (λ (d) (pth (at d 3) 'anl 'anr 'anl))) (at-p (λ (d) (pth (at d 3) 'anl 'anl 'anr))))
				(named `(exp (exp (Lmpd (Lsyl (!! cgf_fdE f a n1 j p c r) anlr) ,(elim '(f a n1 j p c r) `(Lmpd ,(snd 'anr) (eord
					,(back-read 5 'cgf_fdReadE fd-window 'obl_fdReadAny 'cgf_fdReadI at-p at-c)
					,(back-write 6 'cgf_fdWriteE fd-window 'obl_fdWriteOut 'cgf_fdWriteI at-p at-c))))))))))
		))
