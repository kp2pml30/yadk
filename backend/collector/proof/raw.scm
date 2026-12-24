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
		(define F (congr-lemmas F '((mem_raw_op 5 #t) (linux_amd64_op 6 #t))))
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
			(named (exs '(n c r) `(animd (anim1d ,at-word) (orimd ,(exs '(f a x p) `(anim1d (animd ,at-word ,at-word))) (La1i Lid))))))

		# --The ops by their forms: what one asks for, and one with that
		(theorem F cgf_memUp ((F X G M V N class)) #"F = pr u2 X -> mem_raw_op F G M V N -> yb_op mz mz (pr u2 X) G M V N mz"
			`(exp (mpbid ,(congr 'congr_yb_op same same 'anl same same same same same) ,(fst (mps '(! obl_memDown (mz) (mz)) 'anl '(Lsyl (! obp_opMem (mz) _ (mz)) anr))))))
		(theorem F cgf_sysUp ((F X G M V N E class)) #"F = pr u4 X -> linux_amd64_op F G M V N E -> yb_op mz mz (pr u4 X) G M V N E"
			`(exp (mpbid ,(congr 'congr_yb_op same same 'anl same same same same same) ,(mps '(! obl_sysDown (mz) (mz)) 'anl '(Lsyl (! obp_opSys (mz) _ (mz)) anr)))))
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
		(theorem F cgf_mmapE ((F G M V N E class) (n set) (bound c r set))
			#"F = linux_amd64_mmap n -> linux_amd64_op F G M V N E -> E = mz /\ E. c E. r ((yb_at G n (yb_bv u40) c /\ linux_amd64_mmapRel M c r N) /\ V = pr (yb_bv u40) r)"
			`(syl6 (!! obl_mmapOf c r ,V) cgf_sysUp))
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
		(define (call-op i p)
			(named (ex '(n c r) `(iand (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr 'anr)) (orld ,(ex '(f a x p) `(iand ,(pth 'anr 'anl 'anl) ,(dis i 2 p))))))))
		(theorem F cgf_readI ((F G M V N E class) (bound f a n x p c r set))
			(str "F = linux_amd64_read f a n /\\ (" call-at " /\\ (linux_amd64_readRel M x p c r N E /\\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E")
			(call-op 0 `(iand anl ,(pth 'anr 'anr 'anl))))
		(theorem F cgf_writeI ((F G M V N E class) (bound f a n x p c r set))
			(str "F = linux_amd64_write f a n /\\ (" call-at " /\\ ((linux_amd64_writeRel M x p c r E /\\ N = M) /\\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E")
			(call-op 1 `(iand anl ,(pth 'anr 'anr 'anl))))
		(theorem F cgf_mmapI ((F G M V N E class) (bound n c r set))
			#"F = linux_amd64_mmap n /\ (yb_at G n (yb_bv u40) c /\ ((linux_amd64_mmapRel M c r N /\ E = mz) /\ V = pr (yb_bv u40) r)) -> linux_amd64_op F G M V N E"
			(named (ex '(n c r) `(iand (iand ,(fst 'anr) ,(pth 'anr 'anr 'anr)) (orrd (iand anl ,(pth 'anr 'anr 'anl)))))))
		(theorem F cgf_memE ((F G M V N class) (bound a p k b x set))
			#"mem_raw_op F G M V N -> E. a E. p E. k E. b E. x (yb_at G a (yb_bv u40) p /\ (F = mem_raw_load a k /\ (mem_raw_loadRel M p k x /\ (V = pr (yb_bv (pMul u8 k)) x /\ N = M)) \/ F = mem_raw_store a k b /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ (mem_raw_storeRel M p k x N /\ V = mz)) \/ F = mem_raw_forget a b /\ (yb_at G b (yb_bv u40) x /\ (mem_raw_forgetRel M p x N /\ V = mz))))"
			'Lid)
		(theorem F cgf_sysE ((F G M V N E class) (bound f a n x p c r set))
			#"linux_amd64_op F G M V N E -> E. n E. c E. r ((yb_at G n (yb_bv u40) c /\ V = pr (yb_bv u40) r) /\ (E. f E. a E. x E. p ((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ (F = linux_amd64_read f a n /\ linux_amd64_readRel M x p c r N E \/ F = linux_amd64_write f a n /\ (linux_amd64_writeRel M x p c r E /\ N = M))) \/ F = linux_amd64_mmap n /\ (linux_amd64_mmapRel M c r N /\ E = mz)))"
			'Lid)

		# --Values
		(theorem F pub cgf_memVal ((A F G M V N class)) #"mem_raw_op F G M V N -> cgf_val A V V"
			(let* ((none (pth 'anr 'anr 'anr 'anr)) (null `(exp (mpbird ,(congr 'congr_cgf_val same same none) (Lsyl cgf_valNull ,none)))))
				(named `(ax_mp tru ,(elim '(a p k b x) `(Lmpd ,(snd 'anr) (eord (eord
					(exp ,(mps `(cgf_valBits ,V) (pth 'anr 'anr 'anl 'anr 'anl) (pth 'anr 'anr 'anr 'anl))) ,null) ,null)))))))
		(theorem F cgf_sysIs ((F G M V N E class) (bound n c r set)) #"linux_amd64_op F G M V N E -> E. r V = pr (yb_bv u40) r"
			(named '(!! eex n (!! eex c (!! eximi r (Lsyl anr anl))))))
		(theorem F pub cgf_sysVal ((A F G M V N E class)) #"linux_amd64_op F G M V N E -> cgf_val A V V"
			(named `(Lsyl (!! eex r (sylc (cgf_valSelf ,word ,V) (La1i (cgf_bvNe ,(num 64))) Lid)) (!! cgf_sysIs n c r))))
		(theorem F cgf_sysSome ((F G M V N E class)) #"linux_amd64_op F G M V N E -> ~ V = mz"
			(named `(Lsyl (!! eex r (mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i (xPairNe ,word)))) (!! cgf_sysIs n c r))))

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
		(theorem F cgf_sysMay ((F W class) (n m g v u e set) (bound w y i set))
			(str states "linux_amd64_op F g m v u e -> E. w E. y E. i linux_amd64_op F g n w y i")
			(let* ((at-c (fst (at 4 2))) (v-is (snd (at 4 2))) (at-p (pth (at 4 3) 'anl 'anr)) (r (snd 'anr)) (args `(iand ,(fst (at 4 3)) ,at-c))
					(there (λ (p) (mps 'obl_readable (in-split 4 at-p) p)))
					(may (λ (value event op) (put-names '() `((w ,value) (y ,V) (i ,event)) (λ (lf eq) (lf '(linux_amd64_op F g n w y i) op))))))
				(named `(exp (Lmpd (Lsyl (!! cgf_sysE f a n1 j p c r) anr) ,(elim-in '(n1 c r) `(eord
					,(elim '(f a j p) `(Lmpd ,(snd 'anr) (eord
						(exp (Lmpd ,(mps '(!! obl_readCan l) (address 4 at-p) (there (fst r)) r) ,(elim '(l)
							(may V V `(Lsyl (!! cgf_readI f a n1 j p c r) ,(ands (down (fst 'anr)) (down args) 'anr (down v-is)))))))
						(exp ,(may V V `(Lsyl (!! cgf_writeI f a n1 j p c r) (iand ,(fst 'anr) (iand ,args (iand
							(iand (mpbird ,(mps 'obl_writeOut (in-split 4 at-p) (pth r 'anl 'anl)) ,(fst r)) ,same) ,v-is)))))))))
					(exp (Lmpd (La1i (!! obl_mmapCan l)) ,(elim '(l)
						`(!! opsUse h (La1i ,(pS word V)) ,(may V (num 0) `(Lsyl (!! cgf_mmapI n1 c l) ,(ands (fst (at 5 3)) (down at-c) `(iand anlr ,same) 'anr))))))))))))))
		(theorem F pub cgf_sysGo ((F W class) (n m g v u e set) (bound w y i set))
			(str states "linux_amd64_op F g m v u e -> ~ v = mz /\\ E. w E. y E. i (~ w = mz /\\ linux_amd64_op F g n w y i)")
			`(exp (iand (Lsyl cgf_sysSome anr)
				(Lsyl (!! eximi w (!! eximi y (!! eximi i (iand cgf_sysSome Lid)))) (imp (!! cgf_sysMay w y i))))))

		# --What the ghost does. Fact 1 is the op of the program, 2 of the ghost, 3 the operands of the program, then its case; then
		# those of the ghost, and at last the memory of the program after it, z
		(define (there rel at0 at1 size) `(mpbid ,(congr 'congr_mem_raw_writable same (same-word 6 at0 at1) size) ,rel))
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
									(down `(mpbid ,(mps 'obl_loadIn (in-split 6 at-q) (there (of 6 'anl 'anl 'anr) at-p at-q same)) ,(own 'anl 'anr))) (down (own 'anr)) 'anr))
								(mpbird ,(congr 'congr_obl_split (none 7) 'anr same) ,(split-at 7))))))
					,(ghost '(!! cgf_storeE q s)
						`(Lmpd ,(mps 'obl_storeIn (in-split 6 at-q) (there (of 6 'anr 'anl 'anl 'anr) at-p at-q same) (own 'anr 'anr))
							(exp ,(put-z (mps `(obl_storeSet ,V) (address 7 (did 7 'anl)) (fst 'anr))
								`(Lsyl (!! cgf_storeI a q k b s) ,(ands (form 8) (did 8 'anl) (did 8 'anr 'anl) (z-in 'congr_mem_raw_storeRel same same same same 'anr) (none 8))) split-z)))))
					,(ghost '(!! cgf_forgetE q s)
						(after (mps '(!! obl_forgetIn o) (in-split 6 at-q) (there (of 6 'anr 'anl 'anl) at-p at-q (same-word 6 (of 6 'anl) (own 'anr 'anl))) (own 'anr 'anr)) '(o)
							(mps `(obl_forgetSet ,V) (address 7 (did 7 'anl)) (fst 'anr))
							`(Lsyl (!! cgf_forgetI a q b s k) ,(ands (form 8) (did 8 'anl) (did 8 'anr 'anl) (z-in 'congr_mem_raw_forgetRel same same same 'anr) (none 8))))))))))))))
		(theorem F pub cgf_sysBack ((F W class) (n m g v u e w y i set) (bound z set))
			(str states "linux_amd64_op F g m v u e -> linux_amd64_op F g n w y i -> E. z (linux_amd64_op F g m w z i /\\ obl_split y z W)")
			(let* ((form (λ (d) (fst (at d 5)))) (rel (snd (at 6 5))) (at-c (fst (at 6 3))) (at-p (pth (at 6 4) 'anl 'anr))
					(window (λ (r at-args) (there r at-p (pth at-args 'anl 'anr) (same-word 6 at-c (snd at-args))))))
				(named `(exp (exp (Lmpd (Lsyl (!! cgf_sysE f a n1 j p c r) anlr) ,(elim-in '(n1 c r) `(eord
					,(elim '(f a j p) `(Lmpd ,(snd 'anr) (eord
						(exp (Lmpd ,(mps '(!! cgf_readE h q s o) (fst 'anr) (at 5 2)) ,(elim '(h q s o)
							(let ((at-q (λ (d) (pth (at d 6) 'anl 'anl 'anl 'anr))))
								(after (mps '(!! obl_readIn l) (in-split 6 (at-q 6)) (window (fst rel) (pth 'anr 'anl 'anl)) (pth 'anr 'anl 'anr)) '(l)
									(mps `(obl_readSet ,V) (address 7 (at-q 7)) (fst 'anr))
									`(Lsyl (!! cgf_readI f a n1 h q s o) ,(ands (form 8) (pth (at 8 6) 'anl 'anl) (z-in 'congr_linux_amd64_readRel same same same same same 'anr same) (snd (at 8 6)))))))))
						(exp (Lmpd ,(mps '(!! cgf_writeE h q s o) (fst 'anr) (at 5 2)) ,(apart (elim '(h q s o)
							(let* ((asks (λ (d . path) (apply pth (cons (at d 7) path)))) (args (asks 7 'anl 'anl)) (at-q (pth args 'anl 'anr)))
								`(!! xPut z ,V (iand
									(Lsyl (!! cgf_writeI f a n1 h q s o) ,(ands (form 8) (down args)
										`(iand ,(down `(mpbid ,(mps 'obl_writeOut (in-split 7 at-q)
											`(mpbid ,(congr 'congr_mem_raw_writable same (same-word 7 (pth (at 7 4) 'anl 'anr) at-q) (same-word 7 (fst (at 7 3)) (snd args)))
												,(pth (at 7 5) 'anr 'anl 'anl))) ,(asks 7 'anl 'anr))) anr) (down (asks 7 'anr))))
									(mpbird ,(congr 'congr_obl_split (at 8 6) 'anr same) ,(split-at 8))))))))))))
					(exp (Lmpd ,(mps '(!! cgf_mmapE s o) (fst 'anr) (at 4 2)) ,(apart (elim '(s o)
						(let ((done (λ (set) `(exp ,(put-z set
								`(Lsyl (!! cgf_mmapI n1 s o) ,(ands (fst (at 8 4)) (pth (at 8 6) 'anl 'anl) `(iand ,(z-in 'congr_linux_amd64_mmapRel same same same 'anr) ,(at 8 5)) (snd (at 8 6)))) split-z)))))
							`(Lmpd ,(mps 'obl_mmapIn (split-at 6) (pth 'anr 'anl 'anr)) (eord ,(done `(La1i ,V)) ,(done `(Lsyl (obl_mmapSet ,V) ,(fst 'anr))))))))))))))))))))
