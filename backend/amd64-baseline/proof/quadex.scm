# The registers after an operation on one of them exist
(define-library (backend amd64-baseline proof quadex)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat add mul lt)
		(prefix (only (backend amd64-bootstrap proof progcmp) F) backend/amd64-bootstrap/proof/progcmp:)
		(prefix (only (backend amd64-bootstrap proof progtail) F) backend/amd64-bootstrap/proof/progtail:)
		(prefix (only (backend amd64-baseline proof shiftop) F) backend/amd64-baseline/proof/shiftop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/quadex"))
		(import-unit F backend/amd64-bootstrap/proof/progcmp:F)
		(import-unit F backend/amd64-bootstrap/proof/progtail:F)
		(import-unit F backend/amd64-baseline/proof/shiftop:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (some x p body) `(Lmpd ,p (!! eximd ,x (exp ,body))))
		(define word0 `(iani pZeroNat ,(lt 0 (expt 2 64))))

		(def F abl_dest ((J class)) wff #"xSet J /\ ~ J = x_flags")
		(theorem F abl_arithCg ((R S J K V U class)) #"J = K /\ V = U -> (a64_arith R S J V <-> a64_arith R S K U)" '(:steps (by congr)))
		(theorem F abl_exArith((J V class) (r set) (bound j v s set)) #"abl_dest J /\ xSet V -> E. s a64_arith r s J V"
			`(!! opsUse j ,(pth 'anl 'anl) (!! opsUse v (Lsyl anr anl) ,(some 's
				`(Lmpd (mpbird (noteqd (Lsyl Teqeq1 (Lsyl anr anl))) ,(pth 'anl 'anl 'anl 'anr)) (La1i (ax_mp ,word0 (!! abp_arithSet s xSetS xSetS xSetS))))
				`(mpbid ,(cg 'abl_arithCg (at 3 1) (at 3 2)) anr)))))
		(theorem F pub abl_exAdd ((J X class) (r set) (bound s set)) #"abl_dest J -> E. s cpu_quadOp r s cpu_x03 J X"
			(with-dummies (y f) (some 's '(Lsyl (!! abl_exArith j v s) (iand Lid (La1i abpP_wrapSet))) `(orld (orrd (iand ,same anr))))))
		(theorem F abl_exDiff ((A B class) (bound a b y n set)) #"x_word A /\ x_word B -> E. y (x_word y /\ a64_wrap (pAdd y B) = A)"
			(let ((word (λ (d i side) `(mpbird (Lsyl congr_x_word ,(at d i)) (Lsyl ,side ,(up d))))))
				`(!! opsUse a (Lsyl abl_natSet ,(pth 'anl 'anl)) (!! opsUse b (Lsyl (Lsyl abl_natSet ,(pth 'anr 'anl)) anl)
					,(some 'y (mp* '(!! abp_subEx y n) (word 2 1 'anl) (word 2 2 'anr))
						`(iand (Lsyl anl anr) ,(tr `(Lsyl bkM_wrapCong (sylc pAddEq ,same ,(sym (at 3 2)))) '(Lsyl anr anr) (at 3 1))))))))
		(theorem F pub abl_exSub ((J X class) (r set) (bound s set)) #"abl_dest J /\ (x_word (x_reg r J) /\ x_word X) -> E. s cpu_quadOp r s cpu_x2B J X"
			(with-dummies (f) (cases-ex '(Lsyl (!! abl_exDiff a b y n) anr) '(y)
				(some 's '(Lsyl (!! abl_exArith j v s) (iand (Lsyl anl anl) (La1i xSetS)))
					`(orrd (orld (iand ,same (Lsyl (!! iex y) (iand (Lsyl anr anl) anr)))))))))

		# -- Flags of a comparison: CF 1, ZF 64, SF 128 and OF 0

		# the bit B of the power P of 2 in F
		(define (bit f p)
			(let* ((q (quotient f (* 2 p))) (b (remainder (quotient f p) 2)) (r (remainder f p)) (h (+ (* 2 q) b))
					(val (λ (e . to) (tr e `(La1i ,@to)))))
				(mp* '(!! abp_bitI a b)(n q) (n r) `(La1i ,(lt r p))
					(sym (tr `(sylc pAddEq ,(tr `(sylc pMulEq ,(tr `(sylc pAddEq (La1i ,(mul 2 q)) ,same) `(La1i ,(add (* 2 q) b))) ,same) `(La1i ,(mul h p))) ,same)
						`(La1i ,(add (* h p) r)))))))
		(theorem F abl_lessI ((F S O B class) (bound s o set))
			#"((a64_bit S /\ a64_bit O) /\ (cpu_bit F u80 S /\ cpu_bit F u800 O)) /\ (S = O /\ B = mz \/ ~ S = O /\ B = u1) -> cpu_less F B"
			(let* ((is (λ (i f) `(mpbird (oreqd (Lsyl Teqeq1 ,(at 2 i)) (Lsyl Teqeq1 ,(at 2 i))) (Lsyl ,f ,(up 2)))))
					(eq (cg 'congr_eq (at 2 1) (at 2 2))) (set (λ (f k) `(Lsyl (Lsyl abl_natSet (Lsyl abp_bitNat ,f)) ,(up k)))))
				`(!! abl_put s ,(set (pth 'anl 'anl 'anl) 0) (!! abl_put o ,(set (pth 'anl 'anl 'anr) 1) (iand
					(iand (iand ,(is 1 (pth 'anl 'anl 'anl)) ,(is 2 (pth 'anl 'anl 'anr)))
						(iand (mpbird ,(cg 'congr_cpu_bit same same (at 2 1)) (Lsyl ,(pth 'anl 'anr 'anl) ,(up 2)))
							(mpbird ,(cg 'congr_cpu_bit same same (at 2 2)) (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2)))))
					(mpbird (oreqd (aneqd (Teqeqd ,(at 2 1) ,(at 2 2)) (La1i Lbiid)) (aneqd (noteqd (Teqeqd ,(at 2 1) ,(at 2 2))) (La1i Lbiid))) (Lsyl anr ,(up 2))))))))
		(theorem F abl_exFlags ((A C class) (bound f set)) #"E. f cpu_cmpSigned f A C"
			(let* ((side (λ (yes ctx p) `(,(if yes 'orld 'orrd) (iand ,ctx ,p))))
					(flags (λ (lt? eq? less?)
						(let ((f (+ (if lt? 1 0) (if eq? 64 0) (if less? 128 0))))
							`(!! abl_put f (La1i (xSetN ,(nat f))) (mpbird ,(cg 'congr_cpu_cmpSigned 'anr same same) (Lsyl (iand
								(iand (La1i (iani ,(nat f) ,(lt f (expt 2 64)))) (iand ,(side lt? (pth 'anl 'anl 'anr) (bit f 1)) ,(side eq? (pth 'anl 'anr) (bit f 64))))
								,(side less? 'anr `(Lsyl (!! abl_lessI s o) (iand
									(iand (iand (,(if less? 'orrd 'orld) ,same) (orld ,same)) (iand ,(bit f 128) ,(bit f 2048)))
									,(if less? `(orrd (iand (La1i ,(bkM-ne 1 0)) ,same)) `(orld (iand ,same ,same)))))))
								anl)))))))
				`(ax_mp tru (casesda ,@(map (λ (lt?) `(casesda ,@(map (λ (eq?) `(casesda ,(flags lt? eq? #t) ,(flags lt? eq? #f))) '(#t #f)))) '(#t #f))))))
		(theorem F pub abl_exCmp ((J X class) (r set) (bound s set)) #"E. s cpu_quadOp r s cpu_x3B J X"
			(with-dummies (y) `(ax_mp tru ,(cases-ex '(La1i (!! abl_exFlags f)) '(f)
				(some 's `(La1i (!! abp_movSet s xSetS (xSetN ,(nat 16)) xSetS))
					`(orrd (orrd (orrd (orrd (iand ,same (Lsyl (!! iex f) (iand (Lsyl anr anl) anr))))))))))))

		# -- Shifts

		(theorem F pub abl_exShl ((J C class) (r set) (bound s set)) #"abl_dest J -> E. s abl_shOp r s u4 J C"
			(with-dummies (q t) (some 's '(Lsyl (!! abl_exArith j v s) (iand Lid (La1i abpP_wrapSet))) `(orld (iand ,same anr)))))
		(theorem F pub abl_exShr ((J C class) (r set) (bound s set)) #"abl_dest J /\ (pNat (x_reg r J) /\ pNat C) -> E. s abl_shOp r s (Tb1 u2) J C"
			(with-dummies (a b c) (let ((nC (pth 'anr 'anr)))
				(cases-ex (mp* '(!! abpT_divEx t q) '(La1i pTheNat) `(abpT_aPow ,nC (Lsyl abp_pow2Eq ,nC)) (pth 'anr 'anl)) '(t q)
					(some 's '(Lsyl (!! abl_exArith j v s) (iand (Lsyl anl anl) (La1i xSetS)))
						`(orrd (iand ,same (Lsyl (!! iex q) (Lsyl (!! iex t) (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anl 'anr 'anr) anr)))))))))))))
