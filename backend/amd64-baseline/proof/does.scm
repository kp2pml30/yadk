# What instructions do, wherever in the code they lie: from the registers and the memory before them, the process comes to X
(define-library (backend amd64-baseline proof does)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat suc)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof text) F) backend/amd64-baseline/proof/text:)
		(prefix (only (backend amd64-baseline proof number) F) backend/amd64-baseline/proof/number:))
	(export F c-i c-p c-sets c-code raw two)
	(begin
		(define F (unit "backend/amd64-baseline/proof/does"))
		(import-unit F backend/amd64-baseline/proof/text:F)
		(import-unit F backend/amd64-baseline/proof/number:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))

		# the octets of a raw instruction 1 by 1: K are done, HERE is the place of the rest
		(define (raw-proof count)
			(let* ((nI (pth 'anl 'anl)) (puts `(Lsyl abl_putsRaw ,(pth 'anl 'anr))) (sL (pth 'anl 'anr 'anr 'anl)) (sT (pth 'anl 'anr 'anr 'anr))
					(ty (snd (fst puts))) (sR `(Lmpd ,sT (Lmpd ,sL (Lsyl ab_putsSet (Lsyl sx_indSet ,ty))))))
				(let loop ((k 0) (rest `(iand (iand ,(fst (fst puts)) ,sR) (mpbid (Lsyl abl_textEq ,(snd puts)) anr))) (obs '()))
					(if (= k count)
						`(iand ,(ands (reverse obs)) (iand ,ty (mpbid (Lsyl abl_textEq (Lsyl abs_appNilT ,(snd (fst rest)))) ,(snd rest))))
						(let ((one `(Lsyl abl_textRaw (iand (iand ,nI (iand ,(n k) (La1i ,(suc k)))) ,rest))))
							(loop (+ k 1) (snd one) (cons (fst one) obs)))))))
		(theorem F pub abl_raw1 ((V E A J L T I class))
			#"(pNat I /\ (sx_isList abs_ins (ab_raw (sx_Cons A sx_Nil) J) /\ (ws_isSet L /\ ws_isSet T))) /\ abl_text V E (ab_puts (ab_raw (sx_Cons A sx_Nil) J) L T) I mz -> abs_ob V (pAdd I mz) (natv A) /\ (sx_isList abs_ins J /\ abl_text V E (ab_puts J L T) I u1)"
			(raw-proof 1))
		(theorem F pub abl_raw2 ((V E A B J L T I class))
			#"(pNat I /\ (sx_isList abs_ins (ab_raw (sx_Cons A (sx_Cons B sx_Nil)) J) /\ (ws_isSet L /\ ws_isSet T))) /\ abl_text V E (ab_puts (ab_raw (sx_Cons A (sx_Cons B sx_Nil)) J) L T) I mz -> (abs_ob V (pAdd I mz) (natv A) /\ abs_ob V (pAdd I u1) (natv B)) /\ (sx_isList abs_ins J /\ abl_text V E (ab_puts J L T) I u2)"
			(raw-proof 2))
		(theorem F pub abl_raw3 ((V E A B C J L T I class))
			#"(pNat I /\ (sx_isList abs_ins (ab_raw (sx_Cons A (sx_Cons B (sx_Cons C sx_Nil))) J) /\ (ws_isSet L /\ ws_isSet T))) /\ abl_text V E (ab_puts (ab_raw (sx_Cons A (sx_Cons B (sx_Cons C sx_Nil))) J) L T) I mz -> (abs_ob V (pAdd I mz) (natv A) /\ (abs_ob V (pAdd I u1) (natv B) /\ abs_ob V (pAdd I u2) (natv C))) /\ (sx_isList abs_ins J /\ abl_text V E (ab_puts J L T) I (Tb1 u1))"
			(raw-proof 3))
		(theorem F pub abl_raw4 ((V E A B C D J L T I class))
			#"(pNat I /\ (sx_isList abs_ins (ab_raw (sx_Cons A (sx_Cons B (sx_Cons C (sx_Cons D sx_Nil)))) J) /\ (ws_isSet L /\ ws_isSet T))) /\ abl_text V E (ab_puts (ab_raw (sx_Cons A (sx_Cons B (sx_Cons C (sx_Cons D sx_Nil)))) J) L T) I mz -> (abs_ob V (pAdd I mz) (natv A) /\ (abs_ob V (pAdd I u1) (natv B) /\ (abs_ob V (pAdd I u2) (natv C) /\ abs_ob V (pAdd I (Tb1 u1)) (natv D)))) /\ (sx_isList abs_ins J /\ abl_text V E (ab_puts J L T) I u4)"
			(raw-proof 4))
		(theorem F pub abl_raw5 ((V E A B C D O J L T I class))
			#"(pNat I /\ (sx_isList abs_ins (ab_raw (sx_Cons A (sx_Cons B (sx_Cons C (sx_Cons D (sx_Cons O sx_Nil))))) J) /\ (ws_isSet L /\ ws_isSet T))) /\ abl_text V E (ab_puts (ab_raw (sx_Cons A (sx_Cons B (sx_Cons C (sx_Cons D (sx_Cons O sx_Nil))))) J) L T) I mz -> (abs_ob V (pAdd I mz) (natv A) /\ (abs_ob V (pAdd I u1) (natv B) /\ (abs_ob V (pAdd I u2) (natv C) /\ (abs_ob V (pAdd I (Tb1 u1)) (natv D) /\ abs_ob V (pAdd I u4) (natv O))))) /\ (sx_isList abs_ins J /\ abl_text V E (ab_puts J L T) I (Tb1 u2))"
			(raw-proof 5))

		(def F abl_set ((N V L T K class)) wff
			#"((xSet V /\ elf_image K N = V) /\ (mem_raw_readable K elf_cells u10000 /\ (pNat N /\ ~ paLT elf_codeEnd (pAdd u400000 N)))) /\ ((sx_isLabels L /\ abs_lb L) /\ sx_isList abs_byte T)")
		(def F abl_does ((N X V E L T J R K class) (dummy i set)) wff
			#"abl_set N V L T K /\ sx_isList abs_ins J -> A. i (finiteNat i /\ abl_text V E (ab_puts J L T) i mz -> abl_go N X (x_addr i) R K)")
		(theorem F abl_textAt ((V E L I J K class)) #"I = J -> (abl_text V E L I K <-> abl_text V E L J K)" '(:steps (by congr)))
		(theorem F abl_addrSet ((J class)) #"pNat J -> xSet (x_addr J)" `(Lsyl abl_natSet (sylc pAddNat ,(n #x400000) Lid)))
		(theorem F pub abl_doesI ((G wff) (N X V E L T J class) (r k set) (bound i p set)
				(h #"G /\ ((abl_set N V L T k /\ sx_isList abs_ins J) /\ ((pNat i /\ p = x_addr i) /\ abl_text V E (ab_puts J L T) i mz)) -> abl_go N X p r k"))
			#"G -> abl_does N X V E L T J r k"
			(let ((nat-i '(Lsyl indNatCv (Lsyl anl anr))))
				`(exp (!! ialda i (!! opsUse p (Lsyl abl_addrSet ,nat-i) (mpbid (Lsyl abl_goEq (iand anr (iand ,same ,same)))
					(Lsyl h (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr) (iand (iand (Lsyl ,nat-i anl) anr) ,(pth 'anl 'anr 'anr)))))))))))
		(theorem F abl_doesEq ((N X V E L T J S M class) (i j set))
			#"i =s j -> ((finiteNat i /\ abl_text V E (ab_puts J L T) i mz -> abl_go N X (x_addr i) S M) <-> (finiteNat j /\ abl_text V E (ab_puts J L T) j mz -> abl_go N X (x_addr j) S M))"
			`(imeqd (aneqd bFin (Lsyl abl_textAt (bi2i mSetEq))) (Lsyl abl_goEq (iand (sylc pAddEq ,same (bi2i mSetEq)) (iand ,same ,same)))))
		(theorem F abl_doesNow ((N X V E L T J S M class) (j set))
			#"abl_does N X V E L T J S M -> abl_set N V L T M /\ sx_isList abs_ins J -> finiteNat j /\ abl_text V E (ab_puts J L T) j mz -> abl_go N X (x_addr j) S M"
			'(imim2i (!! get i (bi1d abl_doesEq))))
		(theorem F abl_doesAt((N X V E L T J I S M class))
			#"abl_does N X V E L T J S M -> (abl_set N V L T M /\ sx_isList abs_ins J) /\ (pNat I /\ abl_text V E (ab_puts J L T) I mz) -> abl_go N X (x_addr I) S M"
			`(exp (!! opsUseNat j ,(pth 'anr 'anr 'anl) (mpbid (Lsyl abl_goEq (iand (sylc pAddEq ,same ,(pth 'anr 'anr)) (iand ,same ,same)))
				(Lmpd (iand ,(pth 'anr 'anl) (mpbird (Lsyl abl_textAt ,(pth 'anr 'anr)) ,(pth 'anl 'anr 'anr 'anr)))
					(Lmpd ,(pth 'anl 'anr 'anl) (Lsyl abl_doesNow ,(pth 'anl 'anl))))))))
		(theorem F pub abl_doesOn ((N X V E L T J K S M class) (i p set))
			#"abl_does N X V E L T J S M -> (abl_set N V L T M /\ sx_isList abs_ins J) /\ (((pNat i /\ p = x_addr i) /\ pNat K) /\ abl_text V E (ab_puts J L T) i K) -> abl_go N X (pAdd p K) S M"
			(let ((ni (pth 'anr 'anr 'anl 'anl 'anl)) (nK (pth 'anr 'anr 'anl 'anr)))
				`(exp (mpbird (Lsyl abl_goEq (iand ,(tr `(sylc pAddEq ,(pth 'anr 'anr 'anl 'anl 'anr) ,same) `(Daddass ,(n #x400000) ,ni ,nK)) (iand ,same ,same)))
					(Lmpd (iand ,(pth 'anr 'anl) (iand (sylc pAddNat ,ni ,nK) (Lsyl abl_textOn (iand (iand ,ni ,nK) ,(pth 'anr 'anr 'anr))))) (Lsyl abl_doesAt anl))))))

		# In the context G /\ ((set /\ instructions) /\ ((pNat i /\ p = x_addr i) /\ here)) of `abl_doesI`
		(define c-set (pth 'anr 'anl 'anl))
		(define c-ins (pth 'anr 'anl 'anr))
		(define c-i (pth 'anr 'anr 'anl 'anl))
		(define c-p (pth 'anr 'anr 'anl 'anr))
		(define c-here (pth 'anr 'anr 'anr))
		(define c-code `(iand ,(pth 'anr 'anl 'anl 'anl 'anl) (mpbird (Lsyl bNatCong ,c-p) (sylc pAddNat ,(n #x400000) ,c-i))))
		(define c-sets `(iand (Lsyl sx_indSet ,(pth 'anr 'anl 'anl 'anr 'anl 'anl)) (Lsyl sx_indSet ,(pth 'anr 'anl 'anl 'anr 'anr))))
		(define (raw f) `(Lsyl ,f (iand (iand ,c-i (iand ,c-ins ,c-sets)) ,c-here)))
		# octet K at p, from its place; registers by the ModRM base M at octet I
		(define (octet k ob) `(mpbird ,(cg 'congr_a64_at same c-p same same) ,(mp* 'abs_a64 c-i (n k) ob)))
		(define (two m i nums rex modrm)
			`(mpbird ,(cg 'congr_cpu_two same c-p same (sym (sxb-natv m)) same same)
				(Lmpd (iand ,rex ,modrm) (Lsyl abl_twoAt (iand (iand ,c-i ,(n i)) (iand (La1i ,(sxb-isnat m)) ,nums))))))
		# the rest J at p + K, in the context /\ what the instruction does, from its `abl_does`
		(define (rest k rw does)
			`(Lmpd (Lsyl (iand (iand ,c-set ,(fst (snd rw))) (iand (iand ,(pth 'anr 'anr 'anl) ,(n k)) ,(snd (snd rw)))) anl) (Lsyl abl_doesOn ,does)))
		(theorem F pub abl_doRR ((G wff) (N X V E L T O R B J class) (r k set) (bound s s3 set)
				(hr #"G -> (sx_isNat O /\ abl_quad (natv O)) /\ (abl_num R /\ abl_num B)")
				(hs #"G -> E. s3 cpu_quadOp r s3 (natv O) (natv R) (x_reg r (natv B))")
				(hx #"G /\ cpu_quadOp r s (natv O) (natv R) (x_reg r (natv B)) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_rr O R B J) r k"
			(let* ((rw (raw 'abl_raw3)) (ob (fst rw)) (hn (λ path `(Lsyl (Lsyl ,(apply pth path) hr) anl))) (natv-of (λ path `(Lsyl natvNat ,(apply hn path)))))
				`(!! abl_doesI i p (!! abl_goRR s s3 ,c-code
					(iand (iand ,(octet 1 (fst (snd ob))) ,(two 192 2 (hn 'anr) (fst ob) (snd (snd ob))))
						(iand ,(hn 'anl 'anr) (iand ,(natv-of 'anl 'anl) (iand ,(natv-of 'anr 'anl 'anl) ,(natv-of 'anr 'anr 'anl)))))
					(Lsyl hs anl)
					,(rest 3 rw '(Lsyl hx (iand (Lsyl anl anl) anr)))))))
))
