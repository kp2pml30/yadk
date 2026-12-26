# The stores of 1 octet of the bottom's memory seen in the ELF's memory
(define-library (backend amd64-bootstrap proof valstore1)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (model amd64 mem sem) bkM-nat bkM-mul bkM-add bkM-lt bkM-suc)
		(prefix (only (backend amd64-bootstrap proof valload) F) backend/amd64-bootstrap/proof/valload:)
		(prefix (only (backend amd64-bootstrap proof opstore1) F) backend/amd64-bootstrap/proof/opstore1:)
		(prefix (only (backend amd64-bootstrap proof frame) F) backend/amd64-bootstrap/proof/frame:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/valstore1"))
		(import-unit F backend/amd64-bootstrap/proof/valload:F)
		(import-unit F backend/amd64-bootstrap/proof/opstore1:F)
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
		(define (n k) `(La1i ,(bkM-nat k)))
		(define n8 (n 8))
		(define nC (n elf-cells))
		(define (cell-nat y) `(sylc pAddNat ,nC (sylc pMulNat ,n8 ,y)))
		# an octet of the cell of a name below 4096 is in the frame
		(theorem F abp_cellFr1 ((N Y class) (i j set))
			#"pNat Y -> paLT Y u1000 -> word_below u8 i -> pAdd (abp_cell Y) i = j -> abp_frame N j"
			(let* ((ci `(Lmpd ,(at 3 1) (Lsyl abp_cellIn ,(up 3)))) (nB (cell-nat (up 3)))
					(ni `(word_belowNat ,(at 3 2))) (e (at 3 3))
					(nj `(mpbird (Lsyl bNatCong (opsSym ,e)) (sylc pAddNat ,nB ,ni)))
					(lo `(mtd ,(fst ci) (exp (abp_leLt (anwl ,nB) (anwl ,ni) (anwl ,e) anr))))
					(lt8 `(Lmpd ,(snd (at 3 2)) (sylc ordAddL ,ni ,nB)))
					(ltj `(mpbid (Lsyl word_ltCongL ,e) ,lt8))
					(hi `(abp_ltLe ,nj (sylc pAddNat ,nB ,n8) (sylc pAddNat ,nC ,(n #x10000)) ,ltj ,(snd ci))))
				(exps 3 `(orrd (iand ,lo ,hi)))))
		(theorem F abp_winC1 ((B L A K class) (j X set))
			#"j =s X -> ((seq_win B L j -> ~ seq_win A K j) <-> (seq_win B L X -> ~ seq_win A K X))"
			'(imeqd (Lsyl seq_winCong id) (noteqd (Lsyl seq_winCong id))))
		(theorem F abp_winSpecJ1 ((B L A K class) (j X set))
			#"(seq_win B L j -> ~ seq_win A K j) -> j =s X -> (seq_win B L X -> ~ seq_win A K X)"
			'(exp @ mpbid (Lsyl abp_winC1 anr) anl))
		(theorem F abp_winSpec1 ((B L A K class) (bound v set) (X set))
			#"A. v (seq_win B L v -> ~ seq_win A K v) -> seq_win B L X -> ~ seq_win A K X"
			(inst 'ax_6 'abp_winSpecJ1))
		# `abp_sliceAt` where the window of the write has no octet of the window read
		(theorem F abp_sliceAt21
			((bound i v set) (G (wff v)) (S A W K B L class) (b set) (na #"G -> pNat A") (nb #"G -> pNat B")
				(nw #"G -> A. v (seq_win B L v -> ~ seq_win A K v)"))
			#"G -> (bytes_at (bytes_slice (seq_write S A W K) B L) i b <-> bytes_at (bytes_slice S B L) i b)"
			'(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))) (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q)))
				(exp @ !! opsUseNat j (sylc pAddNat (anwl nb) (word_belowNat anr)) @
					bitrd (abp_ix anlr (opsSym anrr)) @ bitrd
					(Lsyl seq_writeOut @ Lmpd (Lsyl (!! iex i) (iand anlr (opsSym anrr))) @ Lsyl abp_winSpec1 (anwll nw))
					(Lsyl bicom (abp_ix anlr (opsSym anrr))))))
		(theorem F abp_sliceEq21
			((bound v set) (G (wff v)) (S A W K B L class) (na #"G -> pNat A") (nb #"G -> pNat B")
				(nw #"G -> A. v (seq_win B L v -> ~ seq_win A K v)"))
			#"G -> bytes_slice (seq_write S A W K) B L = bytes_slice S B L"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(abp_sliceAt21 na nb nw) (La1i (!! bytes_sliceAt j))))
		(theorem F abp_loadKeep21 ((M A K X M2 B L Y class) (bound w set))
			#"pNat A -> pNat B -> A. w (seq_win B L w -> ~ seq_win A K w) -> mem_raw_storeRel M A K X M2 -> mem_raw_loadRel M B L Y -> mem_raw_loadRel M2 B L Y"
			(let ((e `(mEqTrd (Lsyl xSliceC (Lsyl anr (Lsyl anr anlr))) (abp_sliceEq21 an4l an3lr anllr))))
				`(exp @ exp @ exp @ exp @ iand (iand (Lsyl anll anr) (mpbird (Lsyl xSeqC ,e) (Lsyl anlr anr)))
					(iand (Lsyl anrl anr) (mEqTrd ,e (Lsyl anrr anr))))))
		# the window of a store of 1 in the bottom's memory has no octet in the frame
		(theorem F abp_stWin1 ((N B M P class) (bound i j o set))
			#"abp_mem N B M -> mem_raw_writable M P u1 -> A. i (seq_win P u1 i -> ~ abp_frame N i)"
			(let* ((seq `(Lsyl (bi1i seq_bytes) ,(at 2 1)))
					(tot `(sylc (!! seq_total o) ,seq ,(fst (at 2 2))))
					(atM `(mpbid (abp_ix ,(fst (at 3 2)) ,(snd (at 3 2))) ,(at 3 3)))
					(mem `(Lsyl (!! eal o) (Lsyl (!! eal i) (Lsyl anr ,(up 3)))))
					(w (snd `(Lmpd ,atM ,mem))))
				(with-dummies (s1) `(exp (!! iald i ,(cases '(j) (drop tot '(o) w)))))))
		(theorem F abp_frC1 ((N A B class)) #"A = B -> (abp_frame N A <-> abp_frame N B)" (proof (by congr)))
		(theorem F abp_frSpecJ1 ((N P class) (j X set))
			#"(seq_win P u1 j -> ~ abp_frame N j) -> j =s X -> (seq_win P u1 X -> ~ abp_frame N X)"
			'(exp @ mpbid (imeqd (Lsyl seq_winCong anr) (noteqd (Lsyl abp_frC1 (Lsyl (bi2i mSetEq) anr)))) anl))
		(theorem F abp_frSpec1 ((N P class) (bound j set) (X set))
			#"A. j (seq_win P u1 j -> ~ abp_frame N j) -> seq_win P u1 X -> ~ abp_frame N X"
			(inst 'ax_6 'abp_frSpecJ1))
		# the window of a store in the bottom's memory has no octet of a cell
		(theorem F abp_cellApart1 ((N P Y class) (bound i k v set))
			#"A. i (seq_win P u1 i -> ~ abp_frame N i) -> pNat Y -> paLT Y u1000 -> A. v (seq_win (abp_cell Y) u8 v -> ~ seq_win P u1 v)"
			(let ((fr (ap 'abp_cellFr1 (at 4 1) (at 4 2) (fst (at 4 4)) (snd (at 4 4)))))
				`(exp @ exp @ !! iald v @ exp
					,(drop (at 3 3) '(k) `(Lmpd ,fr (con2d (Lsyl abp_frSpec1 ,(up 4))))))))
		# the steps applied in order
		(define (pth . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (st-eq p) (pth p 'anr 'anr))
		(define (st-wr p) (pth p 'anl 'anr))
		# the octet of the store in the bottom's memory is that of the ELF's
		(theorem F abp_octIn1 ((N B M P X K2 M2 class) (i o set) (bound a1 a2 a3 j set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel M P u1 X M2 -> mem_raw_storeRel B P u1 X K2 -> word_below u1 j -> pAdd P j = i -> bytes_at (mem_raw_le u1 X) j o -> bytes_at K2 i o /\ ~ abp_frame N i"
			(let* ((bl (at 6 4)) (eqj (at 6 5))
					(kb `(mpbird (Lsyl xEdgeC ,(st-eq (at 6 3))) (mpbird ,(ap 'seq_writeIn (up 6) bl eqj) ,(at 6 6))))
					(win `(Lsyl (!! iex j) (iand ,bl ,eqj)))
					(stw (ap '(!! abp_stWin1 a1 a2 a3) (at 6 1) (st-wr (at 6 2)))))
				(exps 6 `(iand ,kb (Lmpd ,win (Lsyl (!! abp_frSpec1 a1) ,stw))))))
		(theorem F abp_octOut1 ((N B M P X K2 class) (bound i o set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel B P u1 X K2 -> ~ seq_win P u1 i -> bytes_at M i o -> bytes_at K2 i o /\ ~ abp_frame N i"
			(let* ((me `(Lmpd ,(at 4 4) (Lsyl (!! eal o) (Lsyl (!! eal i) (Lsyl anr ,(at 4 1))))))
					(kb `(mpbird (Lsyl xEdgeC ,(st-eq (at 4 2))) (mpbird (Lsyl seq_writeOut ,(at 4 3)) ,(fst me)))))
				(with-dummies (s1 s2) (exps 4 `(iand ,kb ,(snd me))))))
		(theorem F abp_octNew1 ((N B M P X K2 M2 class) (bound i o j a1 a2 a3 c1 set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel M P u1 X M2 -> mem_raw_storeRel B P u1 X K2 -> A. i A. o (bytes_at M2 i o -> bytes_at K2 i o /\ ~ abp_frame N i)"
			(let* ((w1 `(mpbid (Lsyl xEdgeC ,(st-eq (at 4 2))) ,(at 4 4)))
					(w2 `(mpbid (La1i seq_writeAt) ,w1))
					(case1 `(!! opsElim j @ exp ,(ap '(!! abp_octIn1 a1 a2 a3 j) (up 5) (at 5 1) (at 5 2) (at 5 3) (fst (fst (at 5 5))) (snd (fst (at 5 5))) (snd (at 5 5)))))
					(case2 `(exp ,(ap '(!! abp_octOut1 i o) (up 5) (at 5 1) (at 5 3) (fst (at 5 5)) (snd (at 5 5))))))
				(exps 3 `(!! iald i @ !! iald o @ exp @ Lmpd ,w2 @ eord ,case1 ,case2))))
		# a store into the bottom's memory keeps the cells
		(theorem F pub abp_storeCells1 ((N B M P X K2 M2 class) (bound y v w i j k o set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel M P u1 X M2 -> mem_raw_storeRel B P u1 X K2 -> abp_cellsEq B K2"
			(let* ((ny (fst (at 5 4))) (ly (snd (at 5 4)))
					(apart (ap '(!! abp_cellApart1 i j w) (ap '(!! abp_stWin1 i j o) (at 5 1) (st-wr (at 5 2))) ny ly)))
				(exps 3 `(!! iald y @ !! iald v @ exp @ exp
					,(ap '(!! abp_loadKeep21 w) (up 5) (cell-nat ny) apart (at 5 3) (at 5 5))))))
		(theorem F pub abp_memStore1 ((N B M P X K2 M2 class) (bound i o p j a1 a2 a3 c1 set))
			#"pNat P -> abp_mem N B M -> mem_raw_storeRel M P u1 X M2 -> mem_raw_storeRel B P u1 X K2 -> abp_mem N K2 M2"
			(let* ((mem (at 3 1))
					(rd (ap 'abp_readKeep (up 3) (at 3 3) (fst (fst mem))))
					(fn (ap '(!! abp_funKeep i o p) (up 3) (snd (fst mem)) (at 3 3)))
					(oc (ap '(!! abp_octNew1 i o j a1 a2 a3 c1) (up 3) (at 3 1) (at 3 2) (at 3 3))))
				(with-dummies (v1 v2 v3) (exps 3 `(iand (iand ,rd ,fn) ,oc)))))
		(theorem F abp_leNot ((C P class) (bound k set)) #"pNat C -> pNat P -> word_le C P -> ~ paLT P C"
			(exps 1 (cases '(k) `(mtbird (Lsyl word_ltCongL (opsSym ,(snd (at 2 2)))) (sylc ordAddNot ,(up 2) (Lsyl indNatCv ,(fst (at 2 2))))))))
		# the octet after `A` is not below an address above `A`
		(theorem F abp_ltSuc1 ((A B class)) #"pNat A -> pNat B -> paLT A B -> ~ paLT B (pAdd A u1)"
			(let* ((nA `(sylc pAddNat ,(up 2) (La1i pZeroNat)))
					(lt `(mpbird (Lsyl word_ltCongL (Lsyl pAdd0 ,(up 2))) ,(at 2 2)))
					(sA `(mEqTrd (sylc pAddEq ,same (La1i (Teqcom ,(bkM-suc 0)))) (sylc pAddS ,(up 2) (La1i pZeroNat)))))
				(exps 2 `(mtbird (Lsyl ordLtCongR ,sA) (Lmpd (sylc ordSuccBound ,nA ,lt) (eord
					(exp (mtbird (Lsyl ordLtCongR ,(at 3 3)) (Lsyl ordIrrefl ,(at 3 1))))
					(exp (abp_ltAsym (Lsyl pSuccNat (sylc pAddNat ,(up 3) (La1i pZeroNat))) ,(at 3 3)))))))))
		# an address outside the frame is apart from the image
		(theorem F abp_noFrame1 ((N P class))
			#"pNat N -> pNat P -> ~ abp_frame N P -> ~ paLT u400000 (pAdd P u1) \/ ~ paLT P (pAdd u400000 N)"
			(let* ((n4 (n #x400000)) (nC (λ (d) `(sylc pAddNat ,n4 ,(up d)))))
				(with-dummies (k1 k2) (exps 2 `(Lmpd (sylc word_compare ,(at 2 1) ,(nC 2)) (eord
					(exp (orrd ,(ap 'abp_leNot (nC 3) (at 3 1) (at 3 3))))
					(exp (Lmpd (sylc word_compare ,(at 3 1) ,n4) (eord
						(exp (sylc absurd ,(at 4 2) (orld (iand ,(ap 'abp_leNot n4 (at 4 1) (at 4 4)) ,(at 4 3)))))
						(exp (orld ,(ap 'abp_ltSuc1 (at 4 1) n4 (at 4 4)))))))))))))
		(theorem F pub abp_storeImage1 ((N K P X K2 class))
			#"pNat N -> pNat P -> ~ abp_frame N P -> mem_raw_storeRel K P u1 X K2 -> elf_image K2 N = elf_image K N"
			(exps 3 `(mEqTrd (Lsyl xSliceC ,(snd (snd (at 3 3))))
				,(ap 'abp_sliceKeep (at 3 1) (n #x400000) (ap 'abp_noFrame1 (up 3) (at 3 1) (at 3 2))))))
		))
