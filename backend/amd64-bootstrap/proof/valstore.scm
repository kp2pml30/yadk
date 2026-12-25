# The stores of the bottom's memory seen in the ELF's memory
(define-library (backend amd64-bootstrap proof valstore)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (model amd64 mem sem) bkM-nat bkM-mul bkM-add bkM-lt)
		(prefix (only (backend amd64-bootstrap proof valload) F) backend/amd64-bootstrap/proof/valload:)
		(prefix (only (backend amd64-bootstrap proof frame) F) backend/amd64-bootstrap/proof/frame:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/valstore"))
		(import-unit F backend/amd64-bootstrap/proof/valload:F)
		(import-unit F backend/amd64-bootstrap/proof/frame:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		# F applied to the proofs A, then BS
		(define (ap f a . bs) (fold (λ (acc b) `(Lmpd ,b ,acc)) `(Lsyl ,f ,a) bs))
		(define (str . xs) (fold string-append "" xs))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define n8 (n 8))
		(define nC (n elf-cells))
		(define (cell-nat y) `(sylc pAddNat ,nC (sylc pMulNat ,n8 ,y)))
		# an octet of the cell of a name below 4096 is in the frame
		(theorem F abp_cellFr ((N Y class) (i j set))
			#"pNat Y -> paLT Y u1000 -> word_below u8 i -> pAdd (abp_cell Y) i = j -> abp_frame N j"
			(let* ((ci `(Lmpd ,(at 3 1) (Lsyl abp_cellIn ,(up 3)))) (nB (cell-nat (up 3)))
					(ni `(word_belowNat ,(at 3 2))) (e (at 3 3))
					(nj `(mpbird (Lsyl bNatCong (opsSym ,e)) (sylc pAddNat ,nB ,ni)))
					(lo `(mtd ,(fst ci) (exp (abp_leLt (anwl ,nB) (anwl ,ni) (anwl ,e) anr))))
					(lt8 `(Lmpd ,(snd (at 3 2)) (sylc ordAddL ,ni ,nB)))
					(ltj `(mpbid (Lsyl word_ltCongL ,e) ,lt8))
					(hi `(abp_ltLe ,nj (sylc pAddNat ,nB ,n8) (sylc pAddNat ,nC ,(n #x10000)) ,ltj ,(snd ci))))
				(exps 3 `(orrd (iand ,lo ,hi)))))
		(theorem F abp_winC ((B L A K class) (j X set))
			#"j =s X -> ((seq_win B L j -> ~ seq_win A K j) <-> (seq_win B L X -> ~ seq_win A K X))"
			'(imeqd (Lsyl seq_winCong id) (noteqd (Lsyl seq_winCong id))))
		(theorem F abp_winSpecJ ((B L A K class) (j X set))
			#"(seq_win B L j -> ~ seq_win A K j) -> j =s X -> (seq_win B L X -> ~ seq_win A K X)"
			'(exp @ mpbid (Lsyl abp_winC anr) anl))
		(theorem F abp_winSpec ((B L A K class) (bound v set) (X set))
			#"A. v (seq_win B L v -> ~ seq_win A K v) -> seq_win B L X -> ~ seq_win A K X"
			(inst 'ax_6 'abp_winSpecJ))
		# `abp_sliceAt` where the window of the write has no octet of the window read
		(theorem F abp_sliceAt2
			((bound i v set) (G (wff v)) (S A W K B L class) (b set) (na #"G -> pNat A") (nb #"G -> pNat B")
				(nw #"G -> A. v (seq_win B L v -> ~ seq_win A K v)"))
			#"G -> (bytes_at (bytes_slice (seq_write S A W K) B L) i b <-> bytes_at (bytes_slice S B L) i b)"
			'(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))) (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q)))
				(exp @ !! opsUseNat j (sylc pAddNat (anwl nb) (word_belowNat anr)) @
					bitrd (abp_ix anlr (opsSym anrr)) @ bitrd
					(Lsyl seq_writeOut @ Lmpd (Lsyl (!! iex i) (iand anlr (opsSym anrr))) @ Lsyl abp_winSpec (anwll nw))
					(Lsyl bicom (abp_ix anlr (opsSym anrr))))))
		(theorem F abp_sliceEq2
			((bound v set) (G (wff v)) (S A W K B L class) (na #"G -> pNat A") (nb #"G -> pNat B")
				(nw #"G -> A. v (seq_win B L v -> ~ seq_win A K v)"))
			#"G -> bytes_slice (seq_write S A W K) B L = bytes_slice S B L"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(abp_sliceAt2 na nb nw) (La1i (!! bytes_sliceAt j))))
		(theorem F abp_loadKeep2 ((M A K X M2 B L Y class) (bound w set))
			#"pNat A -> pNat B -> A. w (seq_win B L w -> ~ seq_win A K w) -> mem_raw_storeRel M A K X M2 -> mem_raw_loadRel M B L Y -> mem_raw_loadRel M2 B L Y"
			(let ((e `(mEqTrd (Lsyl xSliceC (Lsyl anr (Lsyl anr anlr))) (abp_sliceEq2 an4l an3lr anllr))))
				`(exp @ exp @ exp @ exp @ iand (iand (Lsyl anll anr) (mpbird (Lsyl xSeqC ,e) (Lsyl anlr anr)))
					(iand (Lsyl anrl anr) (mEqTrd ,e (Lsyl anrr anr))))))
		(theorem F pub abp_stWin ((N B M P class) (bound i j o set))
			#"abp_mem N B M -> mem_raw_writable M P u8 -> A. i (seq_win P u8 i -> ~ abp_frame N i)"
			(let* ((seq `(Lsyl (bi1i seq_bytes) ,(at 2 1)))
					(tot `(sylc (!! seq_total o) ,seq ,(fst (at 2 2))))
					(atM `(mpbid (abp_ix ,(fst (at 3 2)) ,(snd (at 3 2))) ,(at 3 3)))
					(mem `(Lsyl (!! eal o) (Lsyl (!! eal i) (Lsyl anr ,(up 3)))))
					(w (snd `(Lmpd ,atM ,mem))))
				(with-dummies (s1) `(exp (!! iald i ,(cases '(j) (drop tot '(o) w)))))))
		(theorem F abp_frC ((N A B class)) #"A = B -> (abp_frame N A <-> abp_frame N B)" (proof (by congr)))
		(theorem F abp_frSpecJ ((N P class) (j X set))
			#"(seq_win P u8 j -> ~ abp_frame N j) -> j =s X -> (seq_win P u8 X -> ~ abp_frame N X)"
			'(exp @ mpbid (imeqd (Lsyl seq_winCong anr) (noteqd (Lsyl abp_frC (Lsyl (bi2i mSetEq) anr)))) anl))
		(theorem F abp_frSpec ((N P class) (bound j set) (X set))
			#"A. j (seq_win P u8 j -> ~ abp_frame N j) -> seq_win P u8 X -> ~ abp_frame N X"
			(inst 'ax_6 'abp_frSpecJ))
		# the window of a store in the bottom's memory has no octet of a cell
		(theorem F abp_cellApart ((N P Y class) (bound i k v set))
			#"A. i (seq_win P u8 i -> ~ abp_frame N i) -> pNat Y -> paLT Y u1000 -> A. v (seq_win (abp_cell Y) u8 v -> ~ seq_win P u8 v)"
			(let ((fr (ap 'abp_cellFr (at 4 1) (at 4 2) (fst (at 4 4)) (snd (at 4 4)))))
				`(exp @ exp @ !! iald v @ exp
					,(drop (at 3 3) '(k) `(Lmpd ,fr (con2d (Lsyl abp_frSpec ,(up 4))))))))
		# the steps applied in order
		(define (pth . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (st-eq p) (pth p 'anr 'anr))
		(define (st-wr p) (pth p 'anl 'anr))
		# the octets of the store in the bottom's memory are those of the ELF's
		(theorem F abp_octIn ((N B M P X K2 M2 class) (i o set) (bound a1 a2 a3 j set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel M P u8 X M2 -> mem_raw_storeRel B P u8 X K2 -> word_below u8 j -> pAdd P j = i -> bytes_at (mem_raw_le u8 X) j o -> bytes_at K2 i o /\ ~ abp_frame N i"
			(let* ((bl (at 6 4)) (eqj (at 6 5))
					(kb `(mpbird (Lsyl xEdgeC ,(st-eq (at 6 3))) (mpbird ,(ap 'seq_writeIn (up 6) bl eqj) ,(at 6 6))))
					(win `(Lsyl (!! iex j) (iand ,bl ,eqj)))
					(stw (ap '(!! abp_stWin a1 a2 a3) (at 6 1) (st-wr (at 6 2)))))
				(exps 6 `(iand ,kb (Lmpd ,win (Lsyl (!! abp_frSpec a1) ,stw))))))
		(theorem F abp_octOut ((N B M P X K2 class) (bound i o set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel B P u8 X K2 -> ~ seq_win P u8 i -> bytes_at M i o -> bytes_at K2 i o /\ ~ abp_frame N i"
			(let* ((me `(Lmpd ,(at 4 4) (Lsyl (!! eal o) (Lsyl (!! eal i) (Lsyl anr ,(at 4 1))))))
					(kb `(mpbird (Lsyl xEdgeC ,(st-eq (at 4 2))) (mpbird (Lsyl seq_writeOut ,(at 4 3)) ,(fst me)))))
				(with-dummies (s1 s2) (exps 4 `(iand ,kb ,(snd me))))))
		(theorem F abp_octNew ((N B M P X K2 M2 class) (bound i o j a1 a2 a3 c1 set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel M P u8 X M2 -> mem_raw_storeRel B P u8 X K2 -> A. i A. o (bytes_at M2 i o -> bytes_at K2 i o /\ ~ abp_frame N i)"
			(let* ((w1 `(mpbid (Lsyl xEdgeC ,(st-eq (at 4 2))) ,(at 4 4)))
					(w2 `(mpbid (La1i seq_writeAt) ,w1))
					(case1 `(!! opsElim j @ exp ,(ap '(!! abp_octIn a1 a2 a3 j) (up 5) (at 5 1) (at 5 2) (at 5 3) (fst (fst (at 5 5))) (snd (fst (at 5 5))) (snd (at 5 5)))))
					(case2 `(exp ,(ap 'abp_octOut (up 5) (at 5 1) (at 5 3) (fst (at 5 5)) (snd (at 5 5))))))
				(exps 3 `(!! iald i @ !! iald o @ exp @ Lmpd ,w2 @ eord ,case1 ,case2))))
		# the ELF's memory after the store has the bottom's after it
		(theorem F pub abp_storeMem ((N B M P X K2 M2 class) (bound i o p j a1 a2 a3 c1 set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel M P u8 X M2 -> mem_raw_storeRel B P u8 X K2 -> abp_mem N K2 M2"
			(let ((nA (up 3)))
				(exps 3 `(Lmpd ,(at 3 1) @ animd
					(animd (sylc abp_readKeep ,nA anr)
						(exp @ Lmpd (anwl anr) @ Lmpd anr @ Lsyl (!! abp_funKeep i o p) (anwl ,nA)))
					(Lsyl ax_1 ,(ap '(!! abp_octNew i o j a1 a2 a3 c1) nA (at 3 1) (at 3 2) (at 3 3)))))))
		# a store into the bottom's memory keeps the cells
		(theorem F pub abp_storeCells ((N B M P X K2 class) (bound y v w i j k o set))
			#"pNat P -> abp_mem N B M -> mem_raw_writable M P u8 -> mem_raw_storeRel B P u8 X K2 -> abp_cellsEq B K2"
			(let* ((ny (fst (at 5 4))) (ly (snd (at 5 4)))
					(apart (ap '(!! abp_cellApart i j w) (ap '(!! abp_stWin i j o) (at 5 1) (at 5 2)) ny ly)))
				(exps 3 `(!! iald y @ !! iald v @ exp @ exp
					,(ap '(!! abp_loadKeep2 w) (up 5) (cell-nat ny) apart (at 5 3) (at 5 5))))))
		# what the end of the ELF within a store of a word says of the memories, from the memory it stores to
		(theorem F pub abp_stoEnd ((N M K K2 A B M2 class) (bound b i o p j a1 a2 a3 c1 y v w k o2 set))
			#"(pNat A /\ paLT A word_mod64) -> mem_raw_storeRel M A u8 B M2 -> E. b ((abp_mem N b M /\ abp_cellsEq K b) /\ mem_raw_storeRel b (a64_wrap (pAdd A mz)) u8 B K2) -> abp_cellsEq K K2 /\ abp_mem N K2 M2"
			(let* ((nA (fst (up 2))) (st (at 2 1)) (bm (at 2 2))
					(memB (fst (fst bm))) (ceq (snd (fst bm)))
					(wid (ap 'abp_wrapId nA (snd (up 2))))
					(stb `(mpbid (Lsyl congr_mem_raw_storeRel (iand ,same (iand ,wid (iand ,same (iand ,same ,same))))) ,(snd bm)))
					(sMem (ap '(!! abp_storeMem i o p j a1 a2 a3 c1) nA memB st stb))
					(sCells (ap '(!! abp_storeCells y v w i j k o2) nA memB (pth st 'anl 'anr) stb)))
				(exps 1 (cases '(b) `(iand ,(ap 'abp_cellsTr ceq sCells) ,sMem)))))
		(theorem F pub abp_rdC ((K A B Kn class)) #"A = B -> (mem_raw_readable K A Kn <-> mem_raw_readable K B Kn)" (proof (by congr)))
		(theorem F pub abp_opVC ((P L F G M V N E V2 E2 class))
			#"V = V2 /\ E = E2 -> (yb_op P L F G M V N E <-> yb_op P L F G M V2 N E2)" (proof (by congr)))
		(theorem F abp_opSC ((P L G M V M2 E A K B A2 K2 B2 class))
			#"(A = A2 /\ K = K2) /\ B = B2 -> (yb_op P L (mem_raw_store A K B) G M V M2 E <-> yb_op P L (mem_raw_store A2 K2 B2) G M V M2 E)"
			(proof (by congr)))
		(theorem F abp_opSR ((G M V M2 E A K B A2 K2 B2 class) (bound p x set))
			#"(A = A2 /\ K = K2) /\ B = B2 -> (((V = mz /\ E = mz) /\ E. p E. x (yb_at G A (yb_bv u40) p /\ (yb_at G B (yb_bv (pMul u8 K)) x /\ mem_raw_storeRel M p K x M2))) <-> ((V = mz /\ E = mz) /\ E. p E. x (yb_at G A2 (yb_bv u40) p /\ (yb_at G B2 (yb_bv (pMul u8 K2)) x /\ mem_raw_storeRel M p K2 x M2))))"
			(proof (by congr)))
		(theorem F pub abp_opStoreC ((P L G M V M2 E A K B class) (bound p x set) (hA #"xSet A") (hB #"xSet B") (hK #"xSet K"))
			#"yb_op P L (mem_raw_store A K B) G M V M2 E -> (V = mz /\ E = mz) /\ E. p E. x (yb_at G A (yb_bv u40) p /\ (yb_at G B (yb_bv (pMul u8 K)) x /\ mem_raw_storeRel M p K x M2))"
			(let ((ea (at 3 1)) (eb (at 3 2)) (ek (at 3 3)))
				`(!! opsUse a (La1i hA) (!! opsUse b (La1i hB) (!! opsUse k (La1i hK)
					(mpbid (Lsyl abp_opSR (iand (iand ,ea ,ek) ,eb))
						(Lsyl (!! abp_opStoreE p x) (mpbid (Lsyl abp_opSC (iand (iand (opsSym ,ea) (opsSym ,ek)) (opsSym ,eb))) ,(up 3)))))))))
		(define (stq v u) (str "E. b ((abp_mem N b M /\\ abp_cellsEq K b) /\\ mem_raw_storeRel b (a64_wrap (pAdd " v " mz)) u8 " u " K2)"))
		(theorem F abp_stC1 ((K K2 N M Z V B class) (u set) (bound b set))
			(str "u = B -> ((mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "V" "u") ") <-> (mem_raw_loadRel K (abp_cell Z) u8 B -> " (stq "V" "B") "))")
			(proof (by congr)))
		(theorem F abp_stJ1 ((K K2 N M Z V B class) (u set) (bound b set))
			(str "(mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "V" "u") ") -> u = B -> (mem_raw_loadRel K (abp_cell Z) u8 B -> " (stq "V" "B") ")")
			'(exp @ mpbid (Lsyl abp_stC1 anr) anl))
		(theorem F abp_stI1 ((K K2 N M Z V B class) (bound u b set) (hB #"xSet B"))
			(str "A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "V" "u") ") -> mem_raw_loadRel K (abp_cell Z) u8 B -> " (stq "V" "B"))
			(inst 'hB 'abp_stJ1))
		(theorem F abp_stC2 ((K K2 N M Y Z A class) (v set) (bound u b set))
			(str "v = A -> ((mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "v" "u")
				")) <-> (mem_raw_loadRel K (abp_cell Y) u8 A -> A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "A" "u") ")))")
			(proof (by congr)))
		(theorem F abp_stJ2 ((K K2 N M Y Z A class) (v set) (bound u b set))
			(str "(mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "v" "u")
				")) -> v = A -> (mem_raw_loadRel K (abp_cell Y) u8 A -> A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "A" "u") "))")
			'(exp @ mpbid (Lsyl abp_stC2 anr) anl))
		(theorem F abp_stI2 ((K K2 N M Y Z A class) (bound v u b set) (hA #"xSet A"))
			(str "A. v (mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "v" "u")
				")) -> mem_raw_loadRel K (abp_cell Y) u8 A -> A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "A" "u") ")")
			(inst 'hA 'abp_stJ2))
		(theorem F pub abp_stInst ((K K2 N M Y Z A B class) (bound v u b set) (hA #"xSet A") (hB #"xSet B"))
			(str "A. v (mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (abp_cell Z) u8 u -> " (stq "v" "u")
				")) -> mem_raw_loadRel K (abp_cell Y) u8 A -> mem_raw_loadRel K (abp_cell Z) u8 B -> " (stq "A" "B"))
			'(exp @ exp @ Lmpd anr (Lsyl (abp_stI1 hB) (Lmpd (Lsyl anr anl) (Lsyl (abp_stI2 hA) (Lsyl anl anl))))))
		))
