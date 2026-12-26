# A system call of the process is matched by the bottom's
(define-library (backend amd64-baseline proof calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof leap) F) backend/amd64-baseline/proof/leap:)
		(prefix (only (backend amd64-baseline proof back) F) backend/amd64-baseline/proof/back:)
		(prefix (only (backend amd64-bootstrap proof callbot) F) backend/amd64-bootstrap/proof/callbot:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/calls"))
		(import-unit F backend/amd64-baseline/proof/leap:F)
		(import-unit F backend/amd64-baseline/proof/back:F)
		(import-unit F backend/amd64-bootstrap/proof/callbot:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define step "(yb_step (sxd_prog B) L)")
		(define elf "(elf_regStep (x_len V))")
		(define next (s "E. y (pr b (pr e y) e. " step " /\\ abp_simAhead " elf " " step " (abl_rel (x_len V) V B L Ls) c y)"))
		(define outcome (s "(E. w pr (elf_state p r k) w e. " elf " /\\ (pr (elf_state p r k) (pr e c) e. " elf " -> " next ")) \\/ run_ub " step " b"))
		(define base "((abl_bodiesOk V B L Ls /\\ ((sx_isLabels Ls /\\ abs_lb Ls) /\\ (pNat (x_len V) /\\ ~ paLT elf_codeEnd (pAdd u400000 (x_len V))))) /\\ xSet V)")
		(define known (s "(" base " /\\ (abp_ybEnv g /\\ (abl_mem (x_len V) V m r k /\\ (abp_cSys V p /\\ pNat p))))"))
		(define site (s "(((sx_isNat x /\\ paLT (natv x) u1000) /\\ abl_fits B j P E) /\\ "
			"(((abl_names Ls P r k (abl_but g (natv x)) /\\ abl_widths E (abl_but g (natv x))) /\\ natv (ab_width E x) = u40) /\\ "
			"((bl_place (sx_arg1 P) x = sx_pReg d /\\ abj_lost (sx_arg1 P) x r) /\\ "
			"((pNat i /\\ p = x_addr i) /\\ abl_code V Ls (bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) d sx_Z sx_Nil) j P i u2))))"))
		(define bv-set (pS (num 0) (num 64)))
		(define term-set '(ax_mp sxd_trSet Lid))

		# -- The bottom's step, with the same outcome

		(theorem F abj_letStep ((P L F X J V class) (m g n e set) (hf #"xSet F") (hx #"xSet X") (hj #"xSet J") (hv #"xSet V"))
			#"yb_op P L F g m V n e /\ ~ V = mz -> pr (yb_state m g (yb_let X F J)) (pr e (yb_state n (yb_set g X V) J)) e. yb_step P L"
			`(ax_mp tru (!! opsUse x (La1i hx) (!! opsUse j (La1i hj)
				(mpbid (Lsyl abp_scLetC (iand (iand (iand ,same ,same) (iand anlr ,same)) (iand (iand anr ,same) (iand ,same ,same)))) (La1i (abp_scYbLet hf hv)))))))
		(theorem F abj_stepCg ((A B C D E S class)) #"A = B /\ C = D -> (pr A (pr E C) e. S <-> pr B (pr E D) e. S)" '(:steps (by congr)))
		(theorem F abj_done ((V B L Ls P E F class) (b e c p r k m n g x j d i s q set) (bound y set) (hf #"xSet F"))
			(s "(" base " /\\ " site ") /\\ (b = yb_state m g (yb_let (natv x) F (sxd_term j)) /\\ ((abl_back (x_len V) V p r k c s q n /\\ x_word (x_reg s x_rax)) /\\ "
				"yb_op (sxd_prog B) L F g m (pr (yb_bv u40) (x_reg s x_rax)) n e)) -> " next)
			`(!! xPut y (xSetP xSetS (xSetP (abp_setSet xSetS (xSetP sxd_natvSet (xSetP ,bv-set abl_regSet))) ,term-set)) (iand
				(mpbird (Lsyl abj_stepCg (iand ,(pth 'anl 'anr 'anl) anr))
					(Lsyl (abj_letStep hf sxd_natvSet ,term-set (xSetP ,bv-set abl_regSet)) (iand ,(pth 'anl 'anr 'anr 'anr) (La1i (xPairNe ,bv-set)))))
				(Lsyl abj_back (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anr 'anl) anr))))))

		# -- The op of a step, and its result is a word

		(theorem F abj_opCg ((P L F H G M R S N E class)) #"F = H /\ R = S -> (yb_op P L F G M (pr (yb_bv u40) R) N E <-> yb_op P L H G M (pr (yb_bv u40) S) N E)" '(:steps (by congr)))
		(theorem F abj_readCg ((M X A N R S K E class)) #"R = S -> (linux_amd64_readRel M X A N R K E <-> linux_amd64_readRel M X A N S K E)" '(:steps (by congr)))
		(theorem F abj_listCg ((M X A N R S K E class)) #"R = S -> (linux_amd64_listRel M X A N R K E <-> linux_amd64_listRel M X A N S K E)" '(:steps (by congr)))
		(theorem F abj_askCg ((M C X A N W R S E class)) #"R = S -> (linux_amd64_askRel M C X A N W R E <-> linux_amd64_askRel M C X A N W S E)" '(:steps (by congr)))
		(theorem F abj_writeCg ((M X A N R S E class)) #"R = S -> (linux_amd64_writeRel M X A N R E <-> linux_amd64_writeRel M X A N S E)" '(:steps (by congr)))
		(theorem F abj_mmapCg ((M N R S K class)) #"R = S -> (linux_amd64_mmapRel M N R K <-> linux_amd64_mmapRel M N S K)" '(:steps (by congr)))
		(theorem F abj_op0Cg ((P L F G M V N E H class)) #"E = H -> (yb_op P L F G M V N E <-> yb_op P L F G M V N H)" '(:steps (by congr)))
		(define ats "((yb_at g f (yb_bv u40) u /\\ yb_at g a (yb_bv u40) q) /\\ yb_at g o (yb_bv u40) l)")
		(define (op-proof thm rel) `(!! opsUse z (La1i hr) (mpbird (Lsyl abj_opCg (iand ,(pth 'anl 'anl) (opsSym anr)))
			(Lsyl ,thm (iand ,(pth 'anl 'anr 'anl) (mpbird (Lsyl ,rel anr) ,(pth 'anl 'anr 'anr)))))))
		(theorem F abj_readOp ((P L F R class) (g m f a o u q l n e set) (hr #"xSet R"))
			(s "F = linux_amd64_read f a o /\\ (" ats " /\\ linux_amd64_readRel m u q l R n e) -> yb_op P L F g m (pr (yb_bv u40) R) n e") (op-proof 'abp_opRead 'abj_readCg))
		(theorem F abj_listOp ((P L F R class) (g m f a o u q l n e set) (hr #"xSet R"))
			(s "F = linux_amd64_list f a o /\\ (" ats " /\\ linux_amd64_listRel m u q l R n e) -> yb_op P L F g m (pr (yb_bv u40) R) n e") (op-proof 'abp_opList 'abj_listCg))
		(theorem F abj_askOp ((P L F R class) (g m h f a o v u q l t e set) (hr #"xSet R"))
			(s "F = linux_amd64_ask h f a o v /\\ (" ats " /\\ (yb_at g v (yb_bv u40) t /\\ linux_amd64_askRel m h u q l t R e)) -> yb_op P L F g m (pr (yb_bv u40) R) m e")
			`(!! opsUse z (La1i hr) (mpbird (Lsyl abj_opCg (iand ,(pth 'anl 'anl) (opsSym anr)))
				(Lsyl abp_opAsk (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anl 'anr 'anr 'anl) (mpbird (Lsyl abj_askCg anr) ,(pth 'anl 'anr 'anr 'anr))))))))
		(theorem F abj_writeOp ((P L F R class) (g m f a o u q l e set) (hr #"xSet R"))
			(s "F = linux_amd64_write f a o /\\ (" ats " /\\ linux_amd64_writeRel m u q l R e) -> yb_op P L F g m (pr (yb_bv u40) R) m e") (op-proof 'abp_opWrite 'abj_writeCg))
		(theorem F abj_mmapOp ((P L F R class) (g m o l n e set) (hr #"xSet R"))
			"(F = linux_amd64_mmap o /\\ yb_at g o (yb_bv u40) l) /\\ (linux_amd64_mmapRel m l R n /\\ e = mz) -> yb_op P L F g m (pr (yb_bv u40) R) n e"
			`(!! opsUse z (La1i hr) (mpbird (Lsyl abj_op0Cg ,(pth 'anl 'anr 'anr)) (mpbird (Lsyl abj_opCg (iand ,(pth 'anl 'anl 'anl) (opsSym anr)))
				(Lsyl abp_opMmap (iand ,(pth 'anl 'anl 'anr) (mpbird (Lsyl abj_mmapCg anr) ,(pth 'anl 'anr 'anl))))))))
		(theorem F abj_countWord ((N R class)) #"linux_amd64_count N R /\ x_word N -> x_word R"
			`(iand ,(pth 'anl 'anl) (abp_scLe ,(pth 'anl 'anl) ,(pth 'anr 'anl) ,(pth 'anl 'anr) ,(pth 'anr 'anr))))
		(theorem F abj_readWord ((M X A N R K E class)) #"linux_amd64_readRel M X A N R K E /\ x_word N -> x_word R"
			`(Lmpd ,(pth 'anl 'anr) (!! opsElim v (!! opsElim d (exp (Lmpd ,(pth 'anr 'anr 'anr) (eord
				(exp (Lsyl abj_countWord (iand (Lsyl anl anr) ,(pth (up 2) 'anr)))) (exp (Lsyl abp_mmErrWord (Lsyl anl anr))))))))))
		(theorem F abj_listWord ((M X A N R K E class)) #"linux_amd64_listRel M X A N R K E /\ x_word N -> x_word R"
			`(Lmpd anl (!! opsElim d (exp (Lsyl abj_readWord (iand (Lsyl anl anr) ,(pth 'anl 'anr)))))))
		(theorem F abj_writeWord ((M X A N R E class)) #"linux_amd64_writeRel M X A N R E /\ x_word N -> x_word R"
			`(Lmpd ,(pth 'anl 'anr 'anr) (eord (exp (Lsyl abj_countWord (iand anr ,(pth 'anl 'anr)))) (exp (Lsyl abp_mmErrWord anr)))))

		# -- Read and write: where the octets are not there the bottom is undefined

		(theorem F abj_letCg ((M G X F J Y H K class)) #"(X = Y /\ F = H) /\ J = K -> yb_state M G (yb_let X F J) = yb_state M G (yb_let Y H K)" '(:steps (by congr)))
		(theorem F abj_thereCg ((M A N B K class)) #"A = B /\ N = K -> (mem_raw_readable M A N <-> mem_raw_readable M B K)" '(:steps (by congr)))
		(define one `(abj_oneWord ,bv-set ,bv-set))
		(define (there-proof cells)
			`(abj_orStuck (Lsyl abj_someState ,(pth 'anr 'anr)) (imp (!! opsElim t (exp (!! opsUse x (La1i hx) (!! opsUse j (La1i hj)
				(Lmpd (Lsyl (!! ,cells v h z) (mpbid (Lsyl abj_posCg ,(tr (pth (up 3) 'anr 'anr)
						`(Lsyl abj_letCg (iand (iand (opsSym anlr) ,(pth (up 3) 'anr 'anl)) (opsSym anr))))) ,(at 3 1)))
					(!! opsElim v (!! opsElim h (!! opsElim z (exp (mpbid (Lsyl abj_thereCg (iand
						(Lsyl ,one (iand ,(pth (up 4) 'anl 'anl) (iand ,(pth 'anr 'anl 'anl 'anr) ,(pth (up 4) 'anl 'anr 'anl 'anr))))
						(Lsyl ,one (iand ,(pth (up 4) 'anl 'anl) (iand ,(pth 'anr 'anl 'anr) ,(pth (up 4) 'anl 'anr 'anr)))))) (Lsyl anr anr))))))))))))))
		(define (there-stmt op) (s "(abp_ybMap g /\\ " ats ") /\\ (F = " op " f a o /\\ b = yb_state m g (yb_let X F J)) -> mem_raw_readable m q l \\/ run_ub (yb_step P L) b"))
		(theorem F abj_readThere ((P L F X J class) (b m g f a o u q l set) (hx #"xSet X") (hj #"xSet J")) (there-stmt "linux_amd64_read") (there-proof 'abp_scCellsR))
		(theorem F abj_writeThere ((P L F X J class) (b m g f a o u q l set) (hx #"xSet X") (hj #"xSet J")) (there-stmt "linux_amd64_write") (there-proof 'abp_scCellsW))
		(theorem F abj_listThere ((P L F X J class) (b m g f a o u q l set) (hx #"xSet X") (hj #"xSet J")) (there-stmt "linux_amd64_list") (there-proof 'abp_scCellsL))
		(theorem F abj_askAs ((M C A B N K A2 B2 N2 K2 R E class))
			#"(A = A2 /\ B = B2) /\ (N = N2 /\ K = K2) -> (linux_amd64_askRel M C A B N K R E <-> linux_amd64_askRel M C A2 B2 N2 K2 R E)" '(:steps (by congr)))
		# the other calls have an outcome there
		(theorem F abj_askThere ((P L F X J class) (b m g h f a o i u q l t set) (bound c e set) (hx #"xSet X") (hj #"xSet J"))
			(s "(abp_ybMap g /\\ (" ats " /\\ yb_at g i (yb_bv u40) t)) /\\ (F = linux_amd64_ask h f a o i /\\ b = yb_state m g (yb_let X F J)) -> E. c E. e linux_amd64_askRel m h u q l t c e \\/ run_ub (yb_step P L) b")
			(let* ((d (up 4)) (its (λ path (apply pth (append '(anr anl) path)))) (own (λ path (apply pth (append (list d 'anl 'anr) path))))
					(eq (λ (new old) `(Lsyl ,one (iand ,(pth d 'anl 'anl) (iand ,new ,old))))))
				`(abj_orStuck (Lsyl abj_someState ,(pth 'anr 'anr)) (imp (!! opsElim y (exp (!! opsUse x (La1i hx) (!! opsUse j (La1i hj)
					(Lmpd (Lsyl (!! abp_scCellsA v w z k c e) (mpbid (Lsyl abj_posCg ,(tr (pth (up 3) 'anr 'anr)
							`(Lsyl abj_letCg (iand (iand (opsSym anlr) ,(pth (up 3) 'anr 'anl)) (opsSym anr))))) ,(at 3 1)))
						(!! opsElim v (!! opsElim w (!! opsElim z (!! opsElim k (!! eximd c (!! eximd e (exp (mpbid (Lsyl abj_askAs (iand
							(iand ,(eq (its 'anl 'anl 'anl) (own 'anl 'anl 'anl)) ,(eq (its 'anl 'anl 'anr) (own 'anl 'anl 'anr)))
							(iand ,(eq (its 'anl 'anr) (own 'anl 'anr)) ,(eq (its 'anr) (own 'anr))))) (Lsyl anr anr))))))))))))))))))

		(theorem F abj_natIs ((G class) (bound a v t x set)) #"abp_ybNat G <-> A. a A. v (pr a v e. G -> E. t E. x (v = pr t x /\ pNat x))" 'biid)
		(theorem F abj_natCg2 ((A V G class) (a v set) (bound t x set))
			#"a = A /\ v = V -> ((pr a v e. G -> E. t E. x (v = pr t x /\ pNat x)) <-> (pr A V e. G -> E. t E. x (V = pr t x /\ pNat x)))" '(:steps (by congr)))
		(theorem F abj_natAt ((G S class) (o l set) (hs #"xSet S")) #"abp_ybNat G /\ yb_at G o S l -> pNat l"
			`(!! opsUse a (La1i xSetS) (!! opsUse v (La1i (xSetP hs xSetS)) (Lmpd
				(Lmpd ,(pth (up 2) 'anr) (mpbid (Lsyl (!! abj_natCg2 t x) (iand anlr anr)) (Lsyl (!! eal v) (Lsyl (!! eal a) (Lsyl (bi1i (!! abj_natIs a v t x)) ,(pth (up 2) 'anl))))))
				(!! opsElim t (!! opsElim x (exp (mpbird (Lsyl bNatCong (Lsyl anr (xInjD hs xSetS xSetS xSetS (Lsyl anl anr)))) (Lsyl anr anr)))))))))

		(theorem F abj_memE ((N V M R K class)) #"abl_mem N V M R K -> ((xSet V /\ elf_image K N = V) /\ abp_mem N K M) /\ pNat (x_reg R x_rax)" 'Lid)
		(theorem F abj_askI ((N V M P R K X B L C class))
			#"((abp_cSys V P /\ pNat P) /\ ((xSet V /\ elf_image K N = V) /\ abp_mem N K M)) /\ ((x_reg R x_rdi = X /\ x_reg R x_rsi = B) /\ (x_reg R x_rdx = L /\ x_reg R x_rax = C)) -> abl_ask N V M P R K X B L C" 'Lid)
		(define (io-stmt op number)
			(s "((" known " /\\ " site ") /\\ b = yb_state m g (yb_let (natv x) F (sxd_term j))) /\\ ((F = " op " f a o /\\ x_reg r x_rax = " number ") /\\ (" ats
				" /\\ ((x_reg r x_rdi = u /\\ x_reg r x_rsi = q) /\\ (x_reg r x_rdx = l /\\ x_word l)))) -> " outcome))
		(define the-known (pth 'anl 'anl 'anl))
		(define the-env (pth the-known 'anr 'anl))
		(define at-sys `(iand ,(pth the-known 'anr 'anr 'anr) (Lsyl anl (Lsyl abj_memE ,(pth the-known 'anr 'anr 'anl)))))
		(define base+site `(iand ,(pth the-known 'anl) ,(pth 'anl 'anl 'anr)))
		(define its-state (pth 'anl 'anr))
		# HAS and STEP of the process, after which NAMES are the outcome; OP and WORD of the bottom
		(define (io-proof there has step op word names)
			(let* ((ask `(Lsyl abj_askI (iand ,at-sys (iand ,(pth 'anr 'anr 'anr 'anl) (iand ,(pth 'anr 'anr 'anr 'anr 'anl) ,(pth 'anr 'anl 'anr))))))
					(may `(iand (Lsyl ,ask anl) (iand anr (Lsyl (Lsyl (abj_natAt ,bv-set) (iand (Lsyl anr ,the-env) ,(pth 'anr 'anr 'anl 'anl 'anr))) anl))))
					(old (λ (p) `(Lsyl ,p ,(up 3)))))
				`(Lmpd (Lsyl (,there sxd_natvSet ,term-set) (iand (iand (Lsyl anl ,the-env) ,(pth 'anr 'anr 'anl)) (iand ,(pth 'anr 'anl 'anl) ,its-state))) (orim1d (exp (iand
					(Lsyl (!! ,has w) ,may)
					(exp (Lmpd (Lmpd anr (Lsyl (!! ,step ,@names) (Lsyl ,may anl))) ,(foldr (λ (x p) `(!! opsElim ,x ,p))
						`(exp (Lsyl (!! abj_done y hf) (iand ,(old base+site) (iand ,(old its-state) (iand (iand (Lsyl anl anr) (Lsyl ,word (iand (Lsyl anr anr) ,(old (pth 'anr 'anr 'anr 'anr 'anr)))))
							(Lsyl (,op abl_regSet) (iand ,(old (pth 'anr 'anl 'anl)) (iand ,(old (pth 'anr 'anr 'anl)) (Lsyl anr anr)))))))))
						names)))))))))
		(theorem F abj_read ((V B L Ls P E F class) (b e c p r k m g x j d i f a o u q l set) (bound w y set) (hf #"xSet F")) (io-stmt "linux_amd64_read" "mz")
			(io-proof 'abj_readThere 'abl_readHas 'abl_readStep 'abj_readOp 'abj_readWord '(s m2 n)))
		(theorem F abj_write ((V B L Ls P E F class) (b e c p r k m g x j d i f a o u q l set) (bound w y set) (hf #"xSet F")) (io-stmt "linux_amd64_write" "u1")
			(io-proof 'abj_writeThere 'abl_writeHas 'abl_writeStep 'abj_writeOp 'abj_writeWord '(s m2)))
		(theorem F abj_list ((V B L Ls P E F class) (b e c p r k m g x j d i f a o u q l set) (bound w y set) (hf #"xSet F")) (io-stmt "linux_amd64_list" "linux_amd64_listNr")
			(io-proof 'abj_listThere 'abl_listHas 'abl_listStep 'abj_listOp 'abj_listWord '(s m2 n)))
		(theorem F abj_ask ((V B L Ls P E F class) (b e c p r k m g x j d i h f a o v u q l t set) (bound w y set) (hf #"xSet F"))
			(s "((" known " /\\ " site ") /\\ b = yb_state m g (yb_let (natv x) F (sxd_term j))) /\\ ((F = linux_amd64_ask h f a o v /\\ x_reg r x_rax = h) /\\ ((" ats
				" /\\ yb_at g v (yb_bv u40) t) /\\ (((x_reg r x_rdi = u /\\ x_reg r x_rsi = q) /\\ x_reg r x_rdx = l) /\\ x_reg r cpu_r10 = t))) -> " outcome)
			(let* ((says (λ path (apply pth (append '(anr anr anr) path)))) (its-ats (pth 'anr 'anr 'anl))
					(nat (λ (its) `(Lsyl (abj_natAt ,bv-set) (iand (Lsyl anr ,the-env) ,its))))
					(ask `(iand (iand (Lsyl abj_askI (iand ,at-sys (iand ,(says 'anl 'anl) (iand ,(says 'anl 'anr) ,(pth 'anr 'anl 'anr))))) ,(says 'anr))
						(iand ,(nat (pth its-ats 'anl 'anl 'anr)) ,(nat (pth its-ats 'anr)))))
					(may `(iand (Lsyl ,ask anl) anr)) (old (λ (p) `(Lsyl ,p ,(up 3)))))
				`(Lmpd (Lsyl (!! abj_askThere c2 e2 sxd_natvSet ,term-set) (iand (iand (Lsyl anl ,the-env) ,its-ats) (iand ,(pth 'anr 'anl 'anl) ,its-state)))
					(orim1d (!! opsElim c2 (!! opsElim e2 (exp (iand
						(Lsyl (!! abl_askHas w) ,may)
						(exp (Lmpd (Lmpd anr (Lsyl (!! abl_askStep s m2) (Lsyl ,may anl))) (!! opsElim s (!! opsElim m2
							(exp (Lsyl (!! abj_done y hf) (iand ,(old base+site) (iand ,(old its-state) (iand (iand (Lsyl anl anr) (Lsyl ask_relWord (Lsyl anr anr)))
								(Lsyl (abj_askOp abl_regSet) (iand ,(old (pth 'anr 'anl 'anl)) (iand ,(old (pth its-ats 'anl)) (iand ,(old (pth its-ats 'anr)) (Lsyl anr anr))))))))))))))))))))))

		# -- mmap, which the bottom always may do

		(theorem F abj_sysI ((N V M P K class)) #"(abp_cSys V P /\ pNat P) /\ ((xSet V /\ elf_image K N = V) /\ abp_mem N K M) -> abl_atSys N V M P K" 'Lid)
		(theorem F abj_mmap ((V B L Ls P E F class) (b e c p r k m g x j d i o l set) (bound w y set) (hf #"xSet F"))
			(s "((" known " /\\ " site ") /\\ b = yb_state m g (yb_let (natv x) F (sxd_term j))) /\\ ((F = linux_amd64_mmap o /\\ yb_at g o (yb_bv u40) l) /\\ "
				"((x_reg r x_rax = Tb1 u4 /\\ elf_mmapAsk r) /\\ x_reg r x_rsi = l)) -> " outcome)
			(let ((sys `(Lsyl abj_sysI ,at-sys)) (old (λ (p) `(Lsyl ,p ,(up 2)))) (nat-l `(Lsyl (abj_natAt ,bv-set) (iand (Lsyl anr ,the-env) ,(pth 'anr 'anl 'anr)))))
				`(orld (iand (Lsyl (!! abl_mmapHas w) (iand ,sys ,(pth 'anr 'anr 'anl)))
					(exp (Lmpd (Lmpd anr (Lsyl (!! abl_mmapStep s m2 n) (Lsyl (iand (iand ,sys ,(pth the-known 'anl 'anl 'anr 'anr 'anl)) ,(pth 'anr 'anr)) anl)))
						(!! opsElim s (!! opsElim m2 (!! opsElim n (exp (Lsyl (!! abj_done y hf) (iand ,(old base+site) (iand ,(old its-state) (iand
							(iand (Lsyl anl anr) ,(mp* 'abp_mmWord (old nat-l) (pth 'anr 'anr 'anl)))
							(Lsyl (abj_mmapOp abl_regSet) (iand ,(old (pth 'anr 'anl)) (Lsyl anr anr)))))))))))))))))

		# -- From a system call, as the relation has it

		(theorem F abj_asksIs ((G O R class) (bound f a n u p c set)) (s "abl_asks G O R <-> E. f E. a E. n E. u E. p E. c ("
				"abl_callOf G O R f a n /\\ "
				"(((yb_at G f (yb_bv u40) u /\\ yb_at G a (yb_bv u40) p) /\\ yb_at G n (yb_bv u40) c) /\\ ((x_reg R x_rdi = u /\\ x_reg R x_rsi = p) /\\ (x_reg R x_rdx = c /\\ x_word c)))) \\/ "
				"E. n E. c ((O = linux_amd64_mmap n /\\ yb_at G n (yb_bv u40) c) /\\ ((x_reg R x_rax = Tb1 u4 /\\ elf_mmapAsk R) /\\ x_reg R x_rsi = c))") 'biid)
		(theorem F abj_callOfIs ((G O R F A N class) (bound k j y set))
			(s "abl_callOf G O R F A N <-> (O = linux_amd64_read F A N /\\ x_reg R x_rax = mz \\/ O = linux_amd64_write F A N /\\ x_reg R x_rax = u1) \\/ "
				"(O = linux_amd64_list F A N /\\ x_reg R x_rax = linux_amd64_listNr \\/ "
				"E. k E. j E. y (yb_at G j (yb_bv u40) y /\\ ((O = linux_amd64_ask k F A N j /\\ x_reg R x_rax = k) /\\ x_reg R cpu_r10 = y)))") 'biid)
		(define mov "(bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) d sx_Z sx_Nil)")
		(theorem F abj_atCallIs ((V B Ls G J P R K class) (bound x f j s e d i set))
			(s "abl_atCall V B Ls G J P R K <-> E. x E. f E. j E. s E. e E. d E. i (((J = yb_let (natv x) (sxd_op f) (sxd_term j) /\\ (sx_isNat x /\\ paLT (natv x) u1000)) /\\ "
				"(abl_asks G (sxd_op f) R /\\ abl_fits B j s e)) /\\ (((abl_names Ls s R K (abl_but G (natv x)) /\\ abl_widths e (abl_but G (natv x))) /\\ natv (ab_width e x) = u40) /\\ "
				"((bl_place (sx_arg1 s) x = sx_pReg d /\\ abj_lost (sx_arg1 s) x R) /\\ ((pNat i /\\ P = x_addr i) /\\ abl_code V Ls " mov " j s i u2))))") 'biid)
		(theorem F pub abj_call ((V B L Ls class) (b e c p r k m g j set) (bound w y set))
			(s "(" known " /\\ abl_atCall V B Ls g j p r k) /\\ b = yb_state m g j -> " outcome)
			(let* ((elims (λ (names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))) (own (pth 'anr 'anl))
					# within the call's parts; each arm has 1 more hypothesis or 2
					(all `(iand (iand ,(pth 'anl 'anl 'anl) (iand (iand (Lsyl anr (Lsyl anl ,own)) (Lsyl anr (Lsyl anr ,own))) (Lsyl anr anr)))
						,(tr (pth 'anl 'anr) `(Lsyl abj_restCg (Lsyl anl (Lsyl anl ,own))))))
					(io (λ (thm) `(exp (Lsyl (!! ,thm w y sxd_opSet) (iand (Lsyl ,all ,(up 2)) (iand anr ,(pth 'anl 'anr 'anr)))))))
					(regs (pth 'anl 'anr 'anr 'anr))
					(ask `(exp (Lsyl (!! abj_ask w y sxd_opSet) (iand (Lsyl ,all ,(up 2)) (iand ,(pth 'anr 'anr 'anl)
						(iand (iand ,(pth 'anl 'anr 'anr 'anl) ,(pth 'anr 'anl)) (iand (iand ,(pth regs 'anl) ,(pth regs 'anr 'anl)) ,(pth 'anr 'anr 'anr)))))))))
				`(Lmpd (Lsyl (bi1i (!! abj_atCallIs x f z h v d i)) ,(pth 'anl 'anr)) ,(elims '(x f z h v d i) `(exp
					(Lmpd (Lsyl (bi1i (!! abj_asksIs t a n u q l)) (Lsyl anl (Lsyl anr ,own))) (eord
						,(elims '(t a n u q l) `(exp (Lmpd (Lsyl (bi1i (!! abj_callOfIs j2 k2 y2)) (Lsyl anl anr)) (eord
							(eord ,(io 'abj_read) ,(io 'abj_write))
							(eord ,(io 'abj_list) ,(elims '(j2 k2 y2) ask))))))
						,(elims '(n l) `(exp (Lsyl (!! abj_mmap w y sxd_opSet) (iand (Lsyl ,all anl) anr)))))))))))
))
