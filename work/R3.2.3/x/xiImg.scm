# Transpiled once from R3.2.3/x/xiImg.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x xiImg)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 x xsLib) F) R3.2.3/x/xsLib:)
		(prefix (only (R3.2.3 x elf) F) R3.2.3/x/elf:)
		(prefix (only (R3.2.3 x folds) F) R3.2.3/x/folds:)
		(prefix (only (R3.2.3 x xsPf) F) R3.2.3/x/xsPf:)
		(prefix (only (R3.2.3 x xsLib) xic-tab) xsLib:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-suc)
		(only (R3.2.3 x xiLib) xiAdd xiLt xiMul xiNat xiSuc xic-c xic-cong xic-lemma xic-w)
		(only (R3.2.3 x xsLib) xs-dbody xs-disj xs-ex xs-injc xs-len xs-suba xs-tr xs-under xs-uses xs-wb xsH)
		(only (R3.2.3 x xsPf) xf-pf))
	(export F xic-tab xg-pad xg-hd xg-body xg-num xg-seqtab xg-sq xg-seq xg-hit xg-wb xg-cb xg-ne68 xg-agq xg-agchain xg-dm xg-pow xg-hiE xg-loE xg-o xg-c xg-le64 xz-pf xz-node xg-ev xg-pre xg-pf xs-bvs xs-jc xsI xs-ins xs-fin xs-op xs-bin xs-get xs-set xs-exit xs-jmp xs-br xs-sC64 xs-sC1 xs-sAd xs-sTb xs-sAdd xs-sSub xs-sEq xs-eq xs-mc xs-dcB xs-dcF xs-dcT)
	(begin
		(define F (unit "R3.2.3/x/xiImg"))
		# xsLib's table
		(define xic-tab xsLib:xic-tab)
		(import-unit F R3.2.3/x/xsLib:F)
		(import-unit F R3.2.3/x/elf:F)
		(import-unit F R3.2.3/x/folds:F)
		(import-unit F R3.2.3/x/xsPf:F)
		# NOP runs: `bk_pad (A + B)` is `bk_pad A` followed by `bk_pad B`
		(theorem F xg_padBody ((A B class) (i b set) (bound k set) (na #"pNat A") (nb #"pNat B"))
			#"(word_below (pAdd A B) i /\ b = bk_nopB) <-> ((word_below A i /\ b = bk_nopB) \/ E. k ((word_below B k /\ b = bk_nopB) /\ pAdd A k = i))"
			'(ibii
				(Lmpd (sylc word_compare (Lsyl indNatCv anll) (La1i na))
					(eord
						(syl6 orr
							(!! eximd k
								(exp (iand (iand (iand anrl (bytes_catUnshift (La1i na) (Lsyl indNatCv anrl) (La1i nb) anrr (Lsyl anlr anl))) (Lsyl anr anl)) anrr))))
						(exp (orld (iand (iand (Lsyl anll anl) anr) (Lsyl anr anl))))))
				(ax_mp tru
					(eord
						(La1i
							(iand (iand anll (Lmpd anlr (sylc wrW_ltAddR (Lsyl indNatCv anll) (La1i nb)))) anr))
						(La1i
							(!! eex k
								(iand (iand (bytes_catFin (sylc pAddNat (La1i na) (Lsyl indNatCv an3l)) anr) (mpbid (Lsyl word_ltCongL anr) (Lmpd anllr (sylc wrW_ltAddL (Lsyl indNatCv an3l) (La1i na))))) anlr)))))))
		(theorem F xg_padSplit ((A B class) (na #"pNat A") (nb #"pNat B"))
			#"bk_pad (pAdd A B) = bytes_cat (bk_pad A) A (bk_pad B)"
			'(ax_mp tru
				(!! mAbsCond aux1
					(exeqd
						(exeqd
							(aneq2d (La1i (bitr (! xg_padBody _ _ aux2 aux3 aux4 na nb) (ax_mp tru (oreqd (La1i (bicom bkMe_padAt)) (exeqd (aneq1d (La1i (bicom bkMe_padAt))))))))))))))
		(theorem F xg_padOne () #"bk_pad u1 = bytes_one bk_nopB"
			`(ax_mp tru
				(!! mAbsCond aux1
					(!! exeqd aux3
						(!! exeqd aux2
							(aneq2d (La1i (aneq1i (ibii (sylc bkL_lt1 (Lsyl indNatCv anl) anr) (iand (bytes_catFin (La1i pZeroNat) Teqcom) (mpbird word_ltCongL (La1i ,(xiLt 0 1)))))))))))))
		(theorem F xg_padCong ((Xc Yc class)) #"Xc = Yc -> bk_pad Xc = bk_pad Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_pad 0))))
		(define (xg-pad n)
			(if (= n 1) 'xg_padOne
				(let* ((h (quotient n 2)))
					(list 'Teqtr (list 'xg_padCong (list 'Teqcom (xiAdd h (- n h))))
						(list 'Teqtr (list 'xg_padSplit (xiNat h) (xiNat (- n h)))
							(list 'Teqtr (list 'xi_k_bytes_cat_0 (xg-pad h))
								(list 'xi_k_bytes_cat_2 (xg-pad (- n h)))))))))
		(theorem F xg_pad2 () #"bk_pad u2 = xc_pad2"
			(xg-pad 2))
		(theorem F xg_pad6 () #"bk_pad (Tb0 (Tb1 u1)) = xc_pad6"
			(xg-pad 6))
		(theorem F xg_pad7 () #"bk_pad (Tb1 (Tb1 u1)) = xc_pad7"
			(xg-pad 7))
		(theorem F xg_pad8 () #"bk_pad u8 = xc_pad8"
			(xg-pad 8))
		# Literal octet trees: `(xg-seq xg-seqtab e)` proves `bytes_seq e n`; `(xg-hit e k)` is `(p v)`, `p` a proof of `lit_hit e k v`
		(define (xg-hd e) (if (mm1-atom? e) e (car e)))
		(define (xg-body h) (mm1-lazy (tac-bind (mm1-get-decl h) (lambda (%v2) (tac-return (nth 6 %v2))))))
		(define (xg-num e)
			(mm1-lazy
				(let* ((h (xg-hd e)))
					(if (mm1-equal? h 'mz) (tac-return 0)
						(if (mm1-equal? h 'Tb0)
							(tac-bind (xg-num (nth 1 e)) (lambda (%v7) (tac-return (* 2 %v7))))
							(if (mm1-equal? h 'Tb1)
								(tac-bind (tac-bind (xg-num (nth 1 e)) (lambda (%v8) (tac-return (* 2 %v8)))) (lambda (%v9) (tac-return (+ %v9 1))))
								(tac-bind (xg-body h) (lambda (%v10) (xg-num %v10)))))))))
		# Proofs of byte sequences of known lengths by definition, for xg-sq not to unfold it: empty, then 5 entries
		(define xg-seqtab empty)
		(define (xg-sq xg-seqtab e)
			(mm1-lazy
				(let* ((h (xg-hd e)))
					(if (mm1-equal? h 'bytes_cat)
						(tac-bind (xg-sq xg-seqtab (nth 1 e))
							(lambda (a)
								(tac-bind (xg-num (nth 2 e)) (lambda (n) (tac-bind (xg-sq xg-seqtab (nth 3 e)) (lambda (b) (tac-return (if (= n (nth 1 a)) (list (list 'mpbi (list 'xSqCong (xiAdd n (nth 1 b))) (list 'bytes_catSeq (car a) (car b))) (+ n (nth 1 b))) (error "xg-seq: left part length mismatch")))))))))
						(if (mm1-equal? h 'bytes_one)
							(tac-bind (xg-num (nth 1 e))
								(lambda (v) (tac-return (list (list 'ax_mp (list 'iani (xiNat v) (xiLt v 256)) 'wrLe_one) 1))))
							(if (mm1-equal? h 'bytes_empty) (tac-return '(bytes_emptySeq 0))
								(tac-bind (tac-return (get xg-seqtab h mm1-undef)) (lambda (r) (if (mm1-def? r) (tac-return r) (tac-bind (xg-body h) (lambda (%v12) (xg-sq xg-seqtab %v12))))))))))))
		(define (xg-seq xg-seqtab e) (mm1-lazy (tac-bind (xg-sq xg-seqtab e) (lambda (%v14) (tac-return (car %v14))))))
		(define (xg-hit e k)
			(mm1-lazy
				(let* ((h (xg-hd e)))
					(if (mm1-equal? h 'bytes_cat)
						(tac-bind (xg-num (nth 2 e))
							(lambda (n)
								(if (< k n) (tac-bind (xg-hit (nth 1 e) k) (lambda (r) (tac-return (list (list 'lit_left (car r)) (nth 1 r))))) (tac-bind (xg-hit (nth 3 e) (- k n)) (lambda (r) (tac-return (list (list 'lit_right (xiNat (- k n)) (xiAdd n (- k n)) (car r)) (nth 1 r))))))))
						(if (mm1-equal? h 'bytes_one)
							(if (= k 0)
								(tac-bind (xg-num (nth 1 e)) (lambda (%v17) (tac-return (list 'lit_hitOne %v17))))
								(mm1-error "xg-hit: index out of range"))
							(tac-bind (xg-body h) (lambda (%v18) (xg-hit %v18 k))))))))
		(theorem F xg_sPad2 () #"bytes_seq xc_pad2 (Tb0 (Tb1 mz))"
			(mm1-proof (xg-seq xg-seqtab 'xc_pad2)))
		(theorem F xg_sPad6 () #"bytes_seq xc_pad6 (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof (xg-seq xg-seqtab 'xc_pad6)))
		(theorem F xg_sPad7 () #"bytes_seq xc_pad7 (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof (xg-seq xg-seqtab 'xc_pad7)))
		(theorem F xg_sPad8 () #"bytes_seq xc_pad8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof (xg-seq xg-seqtab 'xc_pad8)))
		(theorem F xg_sAlign () #"bytes_seq wr_align (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof (xg-seq xg-seqtab 'wr_align)))
		(define xg-seqtab (put xg-seqtab 'xc_pad2 '(xg_sPad2 2)))
		(define xg-seqtab (put xg-seqtab 'xc_pad6 '(xg_sPad6 6)))
		(define xg-seqtab (put xg-seqtab 'xc_pad7 '(xg_sPad7 7)))
		(define xg-seqtab (put xg-seqtab 'xc_pad8 '(xg_sPad8 8)))
		(define xg-seqtab (put xg-seqtab 'wr_align '(xg_sAlign 8)))
		(theorem F xg_sEntry () #"bytes_seq xc_entry (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof (tac-bind (xg-body 'xc_entry) (lambda (%v19) (xg-seq xg-seqtab %v19)))))
		# The patch at octet `0x44`: past a left part of more octets it patches the left part
		(theorem F xg_addZ ((A B class)) #"~ pNat B -> pAdd A B = mz"
			'(!! iald i @ binthd
				(ax_mp
					(Lsyl
						(!! eex a @ !! eex b @ !! eex c @ mpbid (Lsyl bNatCong (Lsyl anr anll))
							(Lsyl bNatCv (Lsyl xi_foldFin anlr))) (bi1i (!! opsBit a b c))) con3)
				(La1i (mtbir mEmptyBit (notnot1 tru)))))
		(theorem F xg_rNe ((N I J class) (ni #"pNat I") (lt #"paLT I N") (nz #"~ I = mz")) #"~ pAdd N J = I"
			'(ax_mp tru
				(casesd
					(La1i
						(mtd (La1i (ordIrrefl ni))
							(exp
								(mpbid (Lsyl ordLtCongR anr) (Lmpd (La1i lt) (sylc wrW_ltAddR (La1i ni) anl))))))
					(La1i (mtd (La1i nz) (exp (mEqTrd (Lsyl Teqcom anr) (Lsyl xg_addZ anl))))))))
		(theorem F xg_prop ((x p a r wff) (h #"r -> ~ p"))
			#"x \/ (~ p /\ (a \/ r)) <-> (x \/ (~ p /\ a)) \/ r"
			'(ibii
				(ax_mp tru
					(eord (La1i (Lsyl orl orl))
						(La1i (Lmpd anr (eord (exp (orld (orrd (iand anll anr)))) (exp (orrd anr)))))))
				(ax_mp tru
					(eord (La1i (ax_mp tru (eord (La1i orl) (La1i (Lsyl orr (iand anl (Lsyl orl anr)))))))
						(La1i (Lsyl orr (iand h orr)))))))
		(theorem F xg_ptCatBit ((A N B class) (i b set) (bound j set) (lt #"paLT (Tb0 (Tb0 (Tb1 u8))) N"))
			#"(i = Tb0 (Tb0 (Tb1 u8)) /\ b = Tb1 (Tb1 u1)) \/ (~ i = Tb0 (Tb0 (Tb1 u8)) /\ bytes_at (bytes_cat A N B) i b) <-> bytes_at (bk_patch A) i b \/ E. j (bytes_at B j b /\ pAdd N j = i)"
			`(bitr (ax_mp tru (oreqd biidd (aneqd biidd (La1i bytes_catAt))))
				(bitr
					(xg_prop
						(!! eex j
							(Lsyl (mtd (La1i (xg_rNe ,(xiNat 68) lt (mt Teqcom (lit_lessNe pZeroNat ,(xiLt 0 68))))) (exp (mEqTrd anl anr))) anr)))
					(ax_mp tru (oreqd (La1i (bicom bkI_pAt)) biidd)))))
		(theorem F xg_ptCat ((A N B class) (lt #"paLT (Tb0 (Tb0 (Tb1 u8))) N"))
			#"bk_patch (bytes_cat A N B) = bytes_cat (bk_patch A) N B"
			'(ax_mp tru (!! mAbsCond aux1 (exeqd (exeqd (aneq2d (La1i (! xg_ptCatBit _ _ _ aux2 aux3 aux4 lt))))))))
		# Octet reads of the patched header
		(theorem F xg_hitP0 ((M class)) #"lit_hit (bk_patch M) (Tb0 (Tb0 (Tb1 u8))) (Tb1 (Tb1 u1))"
			'(!! ax_gen i (!! ax_gen b (exp (Lsyl (bi2i bkI_pAt) orl)))))
		(theorem F xg_hitP ((M K W class) (ne #"~ K = Tb0 (Tb0 (Tb1 u8))") (h #"lit_hit M K W"))
			#"lit_hit (bk_patch M) K W"
			'(!! ax_gen i
				(!! ax_gen b
					(exp
						(Lsyl (bi2i bkI_pAt)
							(orrd (iand (mtd (La1i ne) (exp (mEqTrd (Lsyl Teqcom anll) anr))) (sylc (!! lit_get i b h) anl anr))))))))
		(theorem F xg_rdIff
			((A N K V class) (bound i b set) (s #"bytes_seq A N") (n #"pNat V") (h #"lit_hit A K V"))
			#"i = K -> (bytes_at A i b <-> b = V)"
			'(ibid
				(exp
					(!! opsUseNat c (La1i n)
						(mEqTrd
							(Lsyl (bi2i mSetEq) (sylc (ax_mp s bytes_unique) (Lsyl anr anl) (sylc (!! lit_get i c h) (Lsyl anl anl) anrr)))
							anrr))) (exp (sylc (!! lit_get i b h) anl anr))))
		# Two octet sequences agree at index `K`; agreeing below their common length they are equal
		(def F xg_ag ((A B K class) (dummy b i set)) wff
			#"A. i A. b (i = K -> (bytes_at A i b <-> bytes_at B i b))")
		(theorem F xg_agCong ((A B Xc Yc class)) #"Xc = Yc -> (xg_ag A B Xc <-> xg_ag A B Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'xg_ag 2))))
		(theorem F xg_agI
			((A N B M K V class) (sa #"bytes_seq A N") (sb #"bytes_seq B M") (nv #"pNat V")
				(ha #"lit_hit A K V") (hb #"lit_hit B K V"))
			#"xg_ag A B K"
			'(!! ax_gen i (!! ax_gen b (bitrd (xg_rdIff sa nv ha) (bicomd (xg_rdIff sb nv hb))))))
		(theorem F xg_ext
			((A B N class) (bound i set) (sa #"bytes_seq A N") (sb #"bytes_seq B N")
				(h #"A. i (word_below N i -> xg_ag A B i)"))
			#"A = B"
			(mm1-proof
				(let*
					((at
							'(!! lit_pick x y
								(exp (exp (bitrd (bicomd (bitrd (Lsyl edgeL anll) (Lsyl edgeR anlr))) (bitrd (Lmpd (Lsyl (bi2i mSetEq) anll) anr) (bitrd (Lsyl edgeL anll) (Lsyl edgeR anlr)))))))))
					(refine
						`(ax_mp
							(!! ax_gen i
								(!! ax_gen b (ibii (mpbid (Lsyl ,at (Lsyl (ax_mp h (!! eal i)) (Lsyl anl (ax_mp sa bytes_bound)))) Lid) (mpbird (Lsyl ,at (Lsyl (ax_mp h (!! eal i)) (Lsyl anl (ax_mp sb bytes_bound)))) Lid))))
							(ax_mp sb (ax_mp sa bytes_ext)))))))
		(theorem F xg_sEhdrW () #"bytes_seq wr_ehdr (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			(mm1-proof (xg-seq xg-seqtab 'wr_ehdr)))
		(theorem F xg_sEhdrC () #"bytes_seq xc_ehdr (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			(mm1-proof (xg-seq xg-seqtab 'xc_ehdr)))
		(theorem F xg_sEhdrP () #"bytes_seq (bk_patch wr_ehdr) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			(list 'ax_mp (xiLt 68 96) '(ax_mp xg_sEhdrW bkI_pSeq)))
		# MM1 kept these bodies (and xs-dcB, xs-dcF, xs-dcT below) as values computed once; here each is computed where used
		(define (xg-wb) (xg-body 'wr_ehdr))
		(define (xg-cb) (xg-body 'xc_ehdr))
		(define (xg-ne68 k)
			(if (< k 68) (list 'lit_lessNe (xiNat k) (xiLt k 68))
				(list 'mt 'Teqcom (list 'lit_lessNe (xiNat 68) (xiLt 68 k)))))
		(define (xg-agq k)
			(mm1-lazy
				(tac-bind (tac-bind (xg-cb) (lambda (%v25) (xg-hit %v25 k)))
					(lambda (c)
						(tac-bind
							(if (= k 68) (tac-return 'xg_hitP0)
								(tac-bind (tac-bind (tac-bind (xg-wb) (lambda (%v26) (xg-hit %v26 k))) (lambda (%v27) (tac-return (car %v27)))) (lambda (%v28) (tac-return (list 'xg_hitP (xg-ne68 k) %v28)))))
							(lambda (%v29)
								(tac-return (list 'xg_agI 'xg_sEhdrP 'xg_sEhdrC (xiNat (nth 1 c)) %v29 (car c)))))))))
		(define (xg-agchain n)
			(mm1-lazy
				(if (= n 0) (tac-return 'xs_b0)
					(let* ((k (- n 1)))
						(tac-bind (xg-agchain k)
							(lambda (%v32)
								(tac-bind (xg-agq k) (lambda (%v33) (tac-return (list 'xs_bS (xiNat k) (xiSuc k) 'xg_agCong %v32 %v33))))))))))
		(theorem F xg_ehdrAg ((bound i set))
			#"A. i (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) i -> xg_ag (bk_patch wr_ehdr) xc_ehdr i)"
			(mm1-proof (xg-agchain 96)))
		(theorem F xg_ehdr () #"bk_patch wr_ehdr = xc_ehdr"
			'(!! xg_ext aux1 xg_sEhdrP xg_sEhdrC xg_ehdrAg))
		(theorem F xg_patch ((S W R class) (hw #"wr_le64 S = W"))
			#"bk_patch (bytes_cat (wr_header S) x_elf78 R) = bytes_cat (bytes_cat (bytes_cat xc_ehdr (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) W) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))) (bytes_cat W (Tb0 (Tb0 (Tb0 (Tb1 mz)))) wr_align)) x_elf78 R"
			`(Teqtr (xg_ptCat ,(xiLt 68 120))
				(xi_k_bytes_cat_0
					(Teqtr (xg_ptCat ,(xiLt 68 104))
						(Teqtr
							(xi_k_bytes_cat_0
								(Teqtr (xg_ptCat ,(xiLt 68 96)) (Teqtr (xi_k_bytes_cat_0 xg_ehdr) (xi_k_bytes_cat_2 hw))))
							(xi_k_bytes_cat_2 (xi_k_bytes_cat_0 hw)))))))
		# Literal little-endian octets: `(xg-le64 xic-tab v)` proves `wr_le64 v = ` its eight octets (the last one the rest)
		(define (xg-dm xic-tab x)
			(let* ((d (modulo x 256)) (q (quotient x 256)))
				(list 'ax_mp (list 'Teqtr (list 'Taddeq2 (xiMul 256 q)) (xiAdd d (* 256 q)))
					(list 'ax_mp (xiNat q) (list 'ax_mp (xiLt d 256) (list 'ax_mp (xiNat d) 'wr_divmodEq))))))
		(define (xg-pow k) (if (= k 0) 1 (* 256 (xg-pow (- k 1)))))
		(define (xg-hiE xic-tab v k)
			(if (= k 1) (list 'anri (xg-dm xic-tab v))
				(list 'Teqtr (list 'wrCode_hiCong (xg-hiE xic-tab v (- k 1)))
					(list 'anri (xg-dm xic-tab (quotient v (xg-pow (- k 1))))))))
		(define (xg-loE xic-tab v k)
			(if (= k 0) (list 'anli (xg-dm xic-tab v))
				(list 'Teqtr (list 'wrCode_loCong (xg-hiE xic-tab v k)) (list 'anli (xg-dm xic-tab (quotient v (xg-pow k)))))))
		(define (xg-o p) (list 'xi_k_bytes_one_0 p))
		(define (xg-c p q) (list 'Teqtr (list 'xi_k_bytes_cat_0 p) (list 'xi_k_bytes_cat_2 q)))
		(define (xg-le64 xic-tab v)
			(xg-c
				(xg-c (xg-c (xg-o (xg-loE xic-tab v 0)) (xg-o (xg-loE xic-tab v 1)))
					(xg-c (xg-o (xg-loE xic-tab v 2)) (xg-o (xg-loE xic-tab v 3))))
				(xg-c (xg-c (xg-o (xg-loE xic-tab v 4)) (xg-o (xg-loE xic-tab v 5)))
					(xg-c (xg-o (xg-loE xic-tab v 6)) (xg-o (xg-hiE xic-tab v 7))))))
		# The writer's entry instruction `mov rax, 0` and its list
		(theorem F xg_ne1 () #"~ u1 = mz"
			(list 'mt 'Teqcom (list 'lit_lessNe 'pZeroNat (xiLt 0 1))))
		(theorem F xg_off () #"wr_off bk_T0 u1 = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(Teqtr (wrCode_offCong Tb10)
				(Teqtr (wr_offSucc pZeroNat)
					(Teqtr (pAddEq wr_offZero (wr_insLenMov bkI_notSys)) ,(xiAdd 0 10)))))
		(theorem F xg_entry () #"wr_code bk_T0 bk_Z0 bk_Z0 u1 u1 = xc_entry"
			`(Teqtr (wrCode_codeCong Tb10)
				(Teqtr (wr_codeSucc pZeroNat)
					(Teqtr (xi_k_bytes_cat_0 wr_codeZero)
						(Teqtr (xi_k_bytes_cat_1 wr_offZero)
							(Teqtr (bytes_catEmptyL (mpbir (wrCode_seqCongL (wr_encMovEq bkI_notSys)) (wrCode_movSeq (ax_mp bkI_T0 (Lsyl orl orl)) (mpbir (bNatCong bkI_wimm) pZeroNat) (mpbir (word_ltCongL bkI_wimm) word_m64Positive)))) (Teqtr (wr_encMovEq bkI_notSys) (Teqtr (ax_mp tru (wrCode_movCong (La1i bkI_T0) (La1i bkI_wimm))) (xi_k_bytes_cat_2 ,(xg-le64 xic-tab 0))))))))))
		(theorem F xg_list () #"wr_list bk_T0 bk_Z0 bk_Z0 u1"
			'(iani tu1
				(!! ax_gen k
					(mpbird (Lsyl wrCode_insOkCong (sylc bkL_lt1 (Lsyl indNatCv anl) anr))
						(La1i
							(iani (iani (ax_mp bkI_T0 (Lsyl orl (Lsyl orl orl))) (ax_mp bkI_Z0 orl)) (iani (iani (mpbir (bNatCong bkI_Z0) pZeroNat) (mpbir (word_ltCongL bkI_wimm) word_m64Positive)) (La1i (iani bkI_Z0 bkI_Z0)))))))))
		# Slot counts at node terms built from sets: `(xz-pf specs mk)` takes sets `v = V` (`specs` = `((v sV) ..)`) and
		# `(mk h)` the proof in the context, `(h i)` proving `v_i = V_i` there
		(define (xz-pf specs mk)
			(mm1-lazy
				(let* ((n (xs-len specs)))
					(tac-bind
						(tac-bind (mm1-call mk (lambda (i) (xsH (+ n 1) (+ i 1))))
							(lambda (%v34) (tac-return (xs-uses specs %v34))))
						(lambda (%v35) (tac-return (list 'ax_mp 'tru %v35)))))))
		(define (xz-node xic-tab shape vs)
			(mm1-lazy
				(tac-bind (tac-bind (xic-c xic-tab shape vs) (lambda (%v39) (tac-return (list 'opsSym %v39))))
					(lambda (%v40) (tac-return (list 'mEqTrd '(La1i hn) %v40))))))
		(theorem F xs_szC64
			((L J M T X K class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst64 X) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xz-pf '((f (ir_pairIsSet ir_n1IsSet sX)) (a ir_czIsSet) (k sK) (l sX))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v41) (tac-return (list 'f %v41)))) (lambda (%v44) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v42) (tac-return (list 'a %v42)))) (lambda (%v45) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v43) (tac-return (list 'k %v43)))) (lambda (%v46) (tac-return (list %v44 %v45 %v46)))))))) (lambda (%v47) (xz-node xic-tab '(ir_op (cv f) (cv a) (cv k)) %v47))) (lambda (%v61) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v52) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v48) (tac-return (list 'l %v48)))) (lambda (%v49) (tac-return (list %v49)))) (lambda (%v50) (xic-c xic-tab '(ir_fConst64 (cv l)) %v50))) (lambda (%v51) (tac-return (list 'opsSym %v51)))) (lambda (%v53) (tac-return (list 'mEqTrd %v52 %v53)))))) (lambda (%v54) (tac-return (list 'Lsyl 'orr %v54)))) (lambda (%v56) (tac-bind (tac-bind (mm1-call h 4) (lambda (%v55) (tac-return (list 'opsSym %v55)))) (lambda (%v57) (tac-return (list 'iand %v56 %v57)))))) (lambda (%v58) (tac-return (list 'Lsyl '(!! iex l) %v58)))) (lambda (%v59) (tac-return (list 'Lsyl 'orl %v59)))) (lambda (%v60) (tac-return (list 'Lsyl 'orl %v60)))) (lambda (%v62) (tac-return (list 'sylc '(! bk_sizeImm L cz J M T X f a k) %v61 %v62)))))))))))))
		(theorem F xs_szC1
			((L J M T X K class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst1 X) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xz-pf '((f (ir_pairIsSet ir_czIsSet sX)) (a ir_czIsSet) (k sK) (l sX))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v63) (tac-return (list 'f %v63)))) (lambda (%v66) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v64) (tac-return (list 'a %v64)))) (lambda (%v67) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v65) (tac-return (list 'k %v65)))) (lambda (%v68) (tac-return (list %v66 %v67 %v68)))))))) (lambda (%v69) (xz-node xic-tab '(ir_op (cv f) (cv a) (cv k)) %v69))) (lambda (%v83) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v74) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v70) (tac-return (list 'l %v70)))) (lambda (%v71) (tac-return (list %v71)))) (lambda (%v72) (xic-c xic-tab '(ir_fConst1 (cv l)) %v72))) (lambda (%v73) (tac-return (list 'opsSym %v73)))) (lambda (%v75) (tac-return (list 'mEqTrd %v74 %v75)))))) (lambda (%v76) (tac-return (list 'Lsyl 'orl %v76)))) (lambda (%v78) (tac-bind (tac-bind (mm1-call h 4) (lambda (%v77) (tac-return (list 'opsSym %v77)))) (lambda (%v79) (tac-return (list 'iand %v78 %v79)))))) (lambda (%v80) (tac-return (list 'Lsyl '(!! iex l) %v80)))) (lambda (%v81) (tac-return (list 'Lsyl 'orl %v81)))) (lambda (%v82) (tac-return (list 'Lsyl 'orl %v82)))) (lambda (%v84) (tac-return (list 'sylc '(! bk_sizeImm L cz J M T X f a k) %v83 %v84)))))))))))))
		(theorem F xs_szAd
			((L J M T V S K class) (sV #"ir_isSet V") (sS #"ir_isSet S") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fAddr V S) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xz-pf
						'((f (ir_pairIsSet ir_n8IsSet (ir_pairIsSet sV sS))) (a ir_czIsSet) (k sK) (v sV) (s sS))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v85) (tac-return (list 'f %v85)))) (lambda (%v88) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v86) (tac-return (list 'a %v86)))) (lambda (%v89) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v87) (tac-return (list 'k %v87)))) (lambda (%v90) (tac-return (list %v88 %v89 %v90)))))))) (lambda (%v91) (xz-node xic-tab '(ir_op (cv f) (cv a) (cv k)) %v91))) (lambda (%v110) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v98) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v92) (tac-return (list 'v %v92)))) (lambda (%v94) (tac-bind (tac-bind (mm1-call h 5) (lambda (%v93) (tac-return (list 's %v93)))) (lambda (%v95) (tac-return (list %v94 %v95)))))) (lambda (%v96) (xic-c xic-tab '(ir_fAddr (cv v) (cv s)) %v96))) (lambda (%v97) (tac-return (list 'opsSym %v97)))) (lambda (%v99) (tac-return (list 'mEqTrd %v98 %v99)))))) (lambda (%v104) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v100) (tac-return (list 'v %v100)))) (lambda (%v101) (tac-return (list %v101)))) (lambda (%v102) (xic-c xic-tab '(bk_cv L (cv v)) %v102))) (lambda (%v103) (tac-return (list 'opsSym %v103)))) (lambda (%v105) (tac-return (list 'iand %v104 %v105)))))) (lambda (%v106) (tac-return (list 'Lsyl '(!! iex s) %v106)))) (lambda (%v107) (tac-return (list 'Lsyl '(!! iex v) %v107)))) (lambda (%v108) (tac-return (list 'Lsyl 'orr %v108)))) (lambda (%v109) (tac-return (list 'Lsyl 'orl %v109)))) (lambda (%v111) (tac-return (list 'sylc '(! bk_sizeImm L cz J M T (bk_cv L V) f a k) %v110 %v111)))))))))))))
		(theorem F xs_szTb
			((L J M T H E K class) (sH #"ir_isSet H") (sE #"ir_isSet E") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fTable H E) cz K"))
			#"bk_size L J M T = u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xz-pf
						'((f (ir_pairIsSet ir_n10IsSet (ir_pairIsSet sH sE))) (a ir_czIsSet) (k sK) (h sH) (e sE))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v112) (tac-return (list 'f %v112)))) (lambda (%v115) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v113) (tac-return (list 'a %v113)))) (lambda (%v116) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v114) (tac-return (list 'k %v114)))) (lambda (%v117) (tac-return (list %v115 %v116 %v117)))))))) (lambda (%v118) (xz-node xic-tab '(ir_op (cv f) (cv a) (cv k)) %v118))) (lambda (%v136) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v125) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v119) (tac-return (list 'h %v119)))) (lambda (%v121) (tac-bind (tac-bind (mm1-call h 5) (lambda (%v120) (tac-return (list 'e %v120)))) (lambda (%v122) (tac-return (list %v121 %v122)))))) (lambda (%v123) (xic-c xic-tab '(ir_fTable (cv h) (cv e)) %v123))) (lambda (%v124) (tac-return (list 'opsSym %v124)))) (lambda (%v126) (tac-return (list 'mEqTrd %v125 %v126)))))) (lambda (%v131) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 4) (lambda (%v127) (tac-return (list 'h %v127)))) (lambda (%v128) (tac-return (list %v128)))) (lambda (%v129) (xic-c xic-tab '(bk_ta L cz (bk_tix cz (cv h))) %v129))) (lambda (%v130) (tac-return (list 'opsSym %v130)))) (lambda (%v132) (tac-return (list 'iand %v131 %v132)))))) (lambda (%v133) (tac-return (list 'Lsyl '(!! iex e) %v133)))) (lambda (%v134) (tac-return (list 'Lsyl '(!! iex h) %v134)))) (lambda (%v135) (tac-return (list 'Lsyl 'orr %v135)))) (lambda (%v137) (tac-return (list 'sylc '(! bk_sizeImm L cz J M T (bk_ta L cz (bk_tix cz H)) f a k) %v136 %v137)))))))))))))
		(theorem F xs_szAS
			((L J M T F A K class) (sF #"ir_isSet F") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hf #"F = ir_fAdd64 \/ F = ir_fSub64") (hn #"bk_node L J M T = ir_op F A K"))
			#"bk_size L J M T = u4"
			(mm1-proof
				(xz-pf '((f sF) (a sA) (k sK))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v138) (tac-return (list 'f %v138)))) (lambda (%v141) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v139) (tac-return (list 'a %v139)))) (lambda (%v142) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v140) (tac-return (list 'k %v140)))) (lambda (%v143) (tac-return (list %v141 %v142 %v143)))))))) (lambda (%v144) (xz-node xic-tab '(ir_op (cv f) (cv a) (cv k)) %v144))) (lambda (%v150) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v145) (tac-return (list 'Lsyl 'Teqeq1 %v145)))) (lambda (%v147) (tac-bind (tac-bind (mm1-call h 1) (lambda (%v146) (tac-return (list 'Lsyl 'Teqeq1 %v146)))) (lambda (%v148) (tac-return (list 'oreqd %v147 %v148)))))) (lambda (%v149) (tac-return (list 'mpbird %v149 '(La1i hf))))) (lambda (%v151) (tac-return (list 'sylc 'bk_sizeAS %v150 %v151))))))))))))
		(theorem F xs_szEq
			((L J M T A K class) (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fEq64 A K"))
			#"bk_size L J M T = Tb1 (Tb1 u1)"
			(mm1-proof
				(xz-pf '((a sA) (k sK))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v152) (tac-return (list 'a %v152)))) (lambda (%v154) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v153) (tac-return (list 'k %v153)))) (lambda (%v155) (tac-return (list %v154 %v155)))))) (lambda (%v156) (xz-node xic-tab '(ir_op (ir_fEq64) (cv a) (cv k)) %v156))) (lambda (%v157) (tac-return (list 'Lsyl 'bk_sizeEq %v157))))))))))
		(theorem F xs_szLt
			((L J M T A K class) (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fLtU64 A K"))
			#"bk_size L J M T = bk_ltN"
			(mm1-proof
				(xz-pf '((a sA) (k sK))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v158) (tac-return (list 'a %v158)))) (lambda (%v160) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v159) (tac-return (list 'k %v159)))) (lambda (%v161) (tac-return (list %v160 %v161)))))) (lambda (%v162) (xz-node xic-tab '(ir_op (ir_fLtU64) (cv a) (cv k)) %v162))) (lambda (%v163) (tac-return (list 'Lsyl 'bk_sizeLt %v163))))))))))
		(theorem F xs_szGet
			((L J M T E A K class) (sE #"ir_isSet E") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fGet E) A K"))
			#"bk_size L J M T = Tb1 u4"
			(mm1-proof
				(xz-pf '((e sE) (a sA) (k sK))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v164) (tac-return (list 'e %v164)))) (lambda (%v167) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v165) (tac-return (list 'a %v165)))) (lambda (%v168) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v166) (tac-return (list 'k %v166)))) (lambda (%v169) (tac-return (list %v167 %v168 %v169)))))))) (lambda (%v170) (xz-node xic-tab '(ir_op (ir_fGet (cv e)) (cv a) (cv k)) %v170))) (lambda (%v171) (tac-return (list 'Lsyl 'bk_sizeGet %v171))))))))))
		(theorem F xs_szSet
			((L J M T F A K class) (sF #"ir_isSet F") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_eff F A K"))
			#"bk_size L J M T = Tb1 u4"
			(mm1-proof
				(xz-pf '((f sF) (a sA) (k sK))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v172) (tac-return (list 'f %v172)))) (lambda (%v175) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v173) (tac-return (list 'a %v173)))) (lambda (%v176) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v174) (tac-return (list 'k %v174)))) (lambda (%v177) (tac-return (list %v175 %v176 %v177)))))))) (lambda (%v178) (xz-node xic-tab '(ir_eff (cv f) (cv a) (cv k)) %v178))) (lambda (%v179) (tac-return (list 'Lsyl 'bk_sizeSet %v179))))))))))
		(theorem F xs_szExit ((L J M T X class) (sX #"ir_isSet X") (hn #"bk_node L J M T = ir_exit X"))
			#"bk_size L J M T = Tb1 u1"
			(mm1-proof
				(xz-pf '((x sX))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v180) (tac-return (list 'x %v180)))) (lambda (%v181) (tac-return (list %v181)))) (lambda (%v182) (xz-node xic-tab '(ir_exit (cv x)) %v182))) (lambda (%v183) (tac-return (list 'Lsyl 'bk_sizeExit %v183))))))))))
		(theorem F xs_szJmp
			((L J M T X A N class) (sX #"ir_isSet X") (sA #"ir_isSet A") (hl #"bk_len A = N")
				(hn #"bk_node L J M T = ir_jmp X A"))
			#"bk_size L J M T = pAdd (pMul u4 N) u2"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xz-pf '((x sX) (a sA))
						(mm1-efn
							(lambda (h)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v184) (tac-return (list 'x %v184)))) (lambda (%v186) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v185) (tac-return (list 'a %v185)))) (lambda (%v187) (tac-return (list %v186 %v187)))))) (lambda (%v188) (xz-node xic-tab '(ir_jmp (cv x) (cv a)) %v188))) (lambda (%v189) (tac-return (list 'Lsyl 'bk_sizeJmp %v189)))) (lambda (%v194) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 2) (lambda (%v190) (tac-return (list 'a %v190)))) (lambda (%v191) (tac-return (list %v191)))) (lambda (%v192) (xic-c xic-tab '(pAdd (pMul (u4) (bk_len (cv a))) (u2)) %v192))) (lambda (%v193) (tac-return (list 'mEqTrd %v193 '(La1i (Taddeq1 (Tmuleq2 hl))))))) (lambda (%v195) (tac-return (list 'mEqTrd %v194 %v195)))))))))))))
		(theorem F xs_szBr
			((L J M T X B C class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C"))
			#"bk_size L J M T = Tb0 (Tb1 u1)"
			(mm1-proof
				(xz-pf '((x sX) (b sB) (c sC))
					(mm1-efn
						(lambda (h)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call h 1) (lambda (%v196) (tac-return (list 'x %v196)))) (lambda (%v199) (tac-bind (tac-bind (mm1-call h 2) (lambda (%v197) (tac-return (list 'b %v197)))) (lambda (%v200) (tac-bind (tac-bind (mm1-call h 3) (lambda (%v198) (tac-return (list 'c %v198)))) (lambda (%v201) (tac-return (list %v199 %v200 %v201)))))))) (lambda (%v202) (xz-node xic-tab '(ir_br (cv x) (cv b) (cv c)) %v202))) (lambda (%v203) (tac-return (list 'Lsyl 'bk_sizeBr %v203))))))))))
		# Registers below 8: no REX bit, the low three bits are the register
		(theorem F xs_k_bk_hi ((A B class)) #"A = B -> bk_hi A = bk_hi B"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_hi 0))))
		(theorem F xs_k_bk_lo ((A B class)) #"A = B -> bk_lo A = bk_lo B"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'bk_lo 0))))
		(theorem F xs_hiLt ((G class) (l #"paLT G u8")) #"bk_hi G = mz"
			'(ax_mp l wr_iteT))
		(theorem F xs_loLt ((G class) (n #"pNat G") (h #"bk_hi G = mz")) #"bk_lo G = G"
			'(ax_mp (iani n (Teqtr (Taddeq1 (Teqtr (Tmuleq2 h) (Tmul0 tu8))) (Tadd01 n))) bkMe_loEq))
		# `(xg-ev e)`: `(v p)` with `p` proving `e = v` for the binary numeral `v`, through `pAdd`, `pMul`, `ms`, `wr_lo`,
		# `wr_hi`, `bk_hi`, `bk_lo` (registers below 8) and unfolded definitions
		(define (xg-ev e)
			(mm1-lazy
				(let* ((e (if (mm1-atom? e) (list e) e)))
					(let* ((f (car e)))
						(if (mm1-equal? f 'mz) (tac-return (list 0 'mEqId))
							(if (mm1-equal? f 'cz) (tac-return (list 0 '(Teqcom xi_mzCz)))
								(if (mm1-equal? f 'Tb0) (tac-bind (xg-ev (nth 1 e)) (lambda (r) (tac-return (list (* 2 (car r)) (list 'Tb0eq (nth 1 r)))))) (if (mm1-equal? f 'Tb1) (tac-bind (xg-ev (nth 1 e)) (lambda (r) (tac-return (list (+ (* 2 (car r)) 1) (list 'Tb1eq (nth 1 r)))))) (if (or (mm1-equal? f 'ms) (mm1-equal? f 'cS)) (tac-bind (xg-ev (nth 1 e)) (lambda (r) (tac-return (list (+ (car r) 1) (list 'Teqtr (list 'Tsuceq (nth 1 r)) (bkM-suc (car r))))))) (if (mm1-equal? f 'pAdd) (tac-bind (xg-ev (nth 1 e)) (lambda (a) (tac-bind (xg-ev (nth 2 e)) (lambda (b) (tac-return (list (+ (car a) (car b)) (list 'Teqtr (list 'pAddEq (nth 1 a) (nth 1 b)) (bkM-add (car a) (car b))))))))) (if (mm1-equal? f 'pMul) (tac-bind (xg-ev (nth 1 e)) (lambda (a) (tac-bind (xg-ev (nth 2 e)) (lambda (b) (tac-return (list (* (car a) (car b)) (list 'Teqtr (list 'pMulEq (nth 1 a) (nth 1 b)) (bkM-mul (car a) (car b))))))))) (if (or (mm1-equal? f 'wr_lo) (mm1-equal? f 'wr_hi)) (tac-bind (xg-ev (nth 1 e)) (lambda (r) (tac-return (let* ((n (car r))) (let* ((lo (modulo n 256)) (hi (quotient n 256))) (let* ((dm (list 'wr_divmodEq (bkM-nat lo) (bkM-lt lo 256) (bkM-nat hi) (list 'Teqtr (list 'Taddeq2 (bkM-mul 256 hi)) (bkM-add lo (* 256 hi)))))) (if (mm1-equal? f 'wr_lo) (list lo (list 'Teqtr (list 'wrCode_loCong (nth 1 r)) (list 'ax_mp dm 'anl))) (list hi (list 'Teqtr (list 'wrCode_hiCong (nth 1 r)) (list 'ax_mp dm 'anr)))))))))) (if (mm1-equal? f 'bk_hi) (tac-bind (xg-ev (nth 1 e)) (lambda (r) (tac-return (list 0 (list 'Teqtr (list 'xs_k_bk_hi (nth 1 r)) (list 'xs_hiLt (bkM-lt (car r) 8))))))) (if (mm1-equal? f 'bk_lo) (tac-bind (xg-ev (nth 1 e)) (lambda (r) (tac-return (list (car r) (list 'Teqtr (list 'xs_k_bk_lo (nth 1 r)) (list 'xs_loLt (bkM-nat (car r)) (list 'xs_hiLt (bkM-lt (car r) 8)))))))) (tac-bind (sem-unfold f (cdr e)) (lambda (%v205) (xg-ev %v205)))))))))))))))))
		(define (xg-pre e)
			(mm1-lazy
				(if (mm1-not (mm1-pair? e)) (tac-return e)
					(if (mm1-null? e) (tac-return e)
						(if (mm1-equal? (car e) 'MUL) (tac-return (bkM-mul (nth 1 e) (nth 2 e)))
							(if (mm1-equal? (car e) 'EV)
								(tac-bind (xg-ev (nth 1 e)) (lambda (%v207) (tac-return (nth 1 %v207))))
								(mm1-map (mm1-efn xg-pre) e)))))))
		(define (xg-pf e) (mm1-lazy (tac-bind (xg-pre e) (lambda (%v209) (xf-pf %v209)))))
		# Slot encodings as octet trees, given their octets
		(theorem F xs_k4_0 ((B C D A1 A2 class)) #"A1 = A2 -> bk_4 A1 B C D = bk_4 A2 B C D"
			(mm1-proof (xic-cong xic-tab 'bk_4 0)))
		(theorem F xs_k4_1 ((B C D A1 A2 class)) #"A1 = A2 -> bk_4 B A1 C D = bk_4 B A2 C D"
			(mm1-proof (xic-cong xic-tab 'bk_4 1)))
		(theorem F xs_k4_2 ((B C D A1 A2 class)) #"A1 = A2 -> bk_4 B C A1 D = bk_4 B C A2 D"
			(mm1-proof (xic-cong xic-tab 'bk_4 2)))
		(theorem F xs_k4_3 ((B C D A1 A2 class)) #"A1 = A2 -> bk_4 B C D A1 = bk_4 B C D A2"
			(mm1-proof (xic-cong xic-tab 'bk_4 3)))
		(theorem F xs_b4
			((A B C D A2 B2 C2 D2 class) (ha #"A = A2") (hb #"B = B2") (hc #"C = C2") (hd #"D = D2"))
			#"bk_4 A B C D = bk_4 A2 B2 C2 D2"
			'(Teqtr (xs_k4_0 ha) (Teqtr (xs_k4_1 hb) (Teqtr (xs_k4_2 hc) (xs_k4_3 hd)))))
		(theorem F xs_eAbsI
			((O G A M B0 B1 B2 B3 class) (hm #"pAdd (pMul u8 G) u4 = M") (h0 #"wr_lo A = B0")
				(h1 #"wr_lo (wr_hi A) = B1") (h2 #"wr_lo (wr_hi (wr_hi A)) = B2")
				(h3 #"wr_lo (wr_hi (wr_hi (wr_hi A))) = B3"))
			#"bk_eAbs O G A = bytes_cat (bytes_cat (bk_4 x_rexW O M (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))) u4 (bk_4 B0 B1 B2 B3)) u8 (bk_pad u2)"
			'(xi_k_bytes_cat_0 (Teqtr (xi_k_bytes_cat_0 (xs_k4_2 hm)) (xi_k_bytes_cat_2 (xs_b4 h0 h1 h2 h3)))))
		(theorem F xs_le64I
			((X B0 B1 B2 B3 B4 B5 B6 B7 class) (h0 #"wr_lo X = B0") (h1 #"wr_lo (wr_hi X) = B1")
				(h2 #"wr_lo (wr_hi (wr_hi X)) = B2") (h3 #"wr_lo (wr_hi (wr_hi (wr_hi X))) = B3")
				(h4 #"wr_lo (wr_hi (wr_hi (wr_hi (wr_hi X)))) = B4")
				(h5 #"wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))) = B5")
				(h6 #"wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) = B6")
				(h7 #"wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) = B7"))
			#"wr_le64 X = bytes_cat (bk_4 B0 B1 B2 B3) u4 (bk_4 B4 B5 B6 B7)"
			'(Teqtr (xi_k_bytes_cat_0 (xs_b4 h0 h1 h2 h3)) (xi_k_bytes_cat_2 (xs_b4 h4 h5 h6 h7))))
		(theorem F xs_eMovII
			((G X B0 B1 W class) (h0 #"a64_rex mz (bk_hi G) = B0") (h1 #"pAdd x_movRax (bk_lo G) = B1")
				(hw #"wr_le64 X = W"))
			#"bk_eMovI G X = bytes_cat (bytes_cat (bytes_one B0) u1 (bytes_one B1)) u2 W"
			'(Teqtr
				(xi_k_bytes_cat_0
					(Teqtr (xi_k_bytes_cat_0 (xi_k_bytes_one_0 h0)) (xi_k_bytes_cat_2 (xi_k_bytes_one_0 h1))))
				(xi_k_bytes_cat_2 hw)))
		(theorem F xs_e3I ((B C D B2 D2 class) (hb #"B = B2") (hd #"D = D2"))
			#"bk_e3 B C D = bytes_cat (bytes_cat (bytes_cat (bytes_one B2) u1 (bytes_one C)) u2 (bytes_one D2)) (Tb1 u1) (bk_pad (Tb1 (Tb1 u1)))"
			'(xi_k_bytes_cat_0
				(Teqtr (xi_k_bytes_cat_0 (xi_k_bytes_cat_0 (xi_k_bytes_one_0 hb)))
					(xi_k_bytes_cat_2 (xi_k_bytes_one_0 hd)))))
		# Congruences for the slot terms
		(define xic-tab
			(xic-lemma xic-tab 'bk_mcode mm1-undef mm1-undef 'xi_k_bk_mcode_2 'bkP2_mcX 'bkP2_mcY 'xi_k_bk_mcode_5
				mm1-undef))
		(define xic-tab (xic-lemma xic-tab 'pMul 'Tmuleq1 'Tmuleq2))
		(define xic-tab (xic-lemma xic-tab 'bk_enc mm1-undef mm1-undef 'bkS_fencCong 'bkS_fencCongX))
		(theorem F xs_jcA ((L N Q E Xc Yc class)) #"Xc = Yc -> (bk_jcode L N Xc Q E <-> bk_jcode L N Yc Q E)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_jcode 2))))
		(define xic-tab (xic-lemma xic-tab 'bk_jcode mm1-undef 'xi_k_bk_jcode_1 'xs_jcA 'xi_k_bk_jcode_3 mm1-undef))
		# `(xs-ins xic-tab Q spec)` proves `bk_ins L D J M T Q E` along `spec`: `(OR n i s)` disjunct `i` of a left-nested `n`,
		# `(EX vals sets s)` witnesses with their `ir_isSet` proofs, `(AND s1 s2)`, `(JC i)` jump copy `i` of argument `I`, `(PF p)`
		(define (xs-bvs e n) (if (= n 0) '() (cons (nth 1 e) (xs-bvs (nth 2 e) (- n 1)))))
		(define (xs-jc xic-tab e i)
			(mm1-lazy
				(tac-bind (sem-unfold (car e) (cdr e))
					(lambda (u)
						(tac-bind
							(tac-bind
								(xs-tr xic-tab (nth 2 (nth 2 u)) (nth 1 u) 'anr (xs-injc 4 i '(iani (Teqcom hq) (Teqcom he))))
								(lambda (%v212) (tac-return (list 'iand (xs-wb 'lI) %v212))))
							(lambda (%v213) (tac-return (list 'xs_exN 'nI %v213))))))))
		(define (xsI xic-tab e s)
			(mm1-lazy
				(let* ((h (car s)))
					(if (mm1-equal? h 'OR)
						(tac-bind (xsI xic-tab (xs-disj e (nth 1 s) (nth 2 s)) (nth 3 s))
							(lambda (%v218) (tac-return (xs-injc (nth 1 s) (nth 2 s) %v218))))
						(if (mm1-equal? h 'EX)
							(let* ((vals (nth 1 s)))
								(tac-bind (xsI xic-tab (xs-under e (xs-bvs e (xs-len vals)) vals) (nth 3 s)) (lambda (%v219) (xs-ex xic-tab e vals (nth 2 s) %v219))))
							(if (mm1-equal? h 'AND)
								(tac-bind (xsI xic-tab (nth 1 e) (nth 1 s)) (lambda (%v220) (tac-bind (xsI xic-tab (nth 2 e) (nth 2 s)) (lambda (%v221) (tac-return (list 'iani %v220 %v221))))))
								(if (mm1-equal? h 'JC) (xs-jc xic-tab e (nth 1 s)) (tac-return (nth 1 s)))))))))
		(define (xs-ins xic-tab Q s)
			(mm1-lazy
				(tac-bind (tac-bind (xs-dbody 'bk_ins) (lambda (%v225) (tac-return (xs-suba %v225 'Q Q))))
					(lambda (%v226) (xsI xic-tab %v226 s)))))
		(define xs-fin '(AND (PF mEqId) (PF (Teqcom he))))
		(define (xs-op F% sF A sA j s)
			(list 'OR 5 1 (list 'EX (list F% A 'K) (list sF sA 'sK) (list 'AND '(PF hn) (list 'OR 5 j s)))))
		(define (xs-bin F% sF j s)
			(xs-op F% sF '(ir_l2 X Y) '(ir_pairIsSet sX (ir_pairIsSet sY ir_czIsSet)) 5
				(list 'EX '(X Y) '(sX sY) (list 'AND '(PF mEqId) (list 'OR 6 j s)))))
		(define (xs-get j s)
			(xs-bin '(ir_fGet Et) '(ir_pairIsSet ir_n7IsSet sEt) 6
				(list 'OR 2 1 (list 'EX '(Et) '(sEt) (list 'AND '(PF mEqId) (list 'OR 3 j s))))))
		(define (xs-set j s)
			(list 'OR 5 2
				(list 'EX '((ir_eSet Et) (ir_l3 X Y Z) K)
					'((ir_pairIsSet ir_n1IsSet sEt)
						(ir_pairIsSet sX (ir_pairIsSet sY (ir_pairIsSet sZ ir_czIsSet))) sK)
					(list 'AND '(PF hn)
						(list 'EX '(Et) '(sEt)
							(list 'AND '(PF mEqId)
								(list 'EX '(X Y Z) '(sX sY sZ) (list 'AND '(PF mEqId) (list 'OR 3 j s)))))))))
		(define (xs-exit j) (list 'OR 5 3 (list 'EX '(X) '(sX) (list 'AND '(PF hn) (list 'OR 3 j xs-fin)))))
		(define (xs-jmp j s) (list 'OR 5 4 (list 'EX '(X A) '(sX sA) (list 'AND '(PF hn) (list 'OR 3 j s)))))
		(define (xs-br j)
			(list 'OR 5 5 (list 'EX '(X B C) '(sX sB sC) (list 'AND '(PF hn) (list 'OR 6 j xs-fin)))))
		(define xs-sC64 '(ir_pairIsSet ir_n1IsSet sX))
		(define xs-sC1 '(ir_pairIsSet ir_czIsSet sX))
		(define xs-sAd '(ir_pairIsSet ir_n8IsSet (ir_pairIsSet sV sS)))
		(define xs-sTb '(ir_pairIsSet ir_n10IsSet (ir_pairIsSet sH sEt)))
		(define xs-sAdd '(ir_pairIsSet ir_n3IsSet ir_czIsSet))
		(define xs-sSub '(ir_pairIsSet ir_n4IsSet ir_czIsSet))
		(define xs-sEq '(ir_pairIsSet ir_n2IsSet ir_czIsSet))
		# Immediates: `mov rax, imm`, then the store of `rax`
		(theorem F xs_iC64a
			((L D J M T X K E class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst64 X) cz K") (he #"bk_eMovI x_rax X = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz)
						(xs-op '(ir_fConst64 X) xs-sC64 '(cz) 'ir_czIsSet 1
							(list 'EX '(X) '(sX) (list 'AND '(OR 2 2 (PF mEqId)) xs-fin)))))))
		(theorem F xs_iC1a
			((L D J M T X K E class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst1 X) cz K") (he #"bk_eMovI x_rax X = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz)
						(xs-op '(ir_fConst1 X) xs-sC1 '(cz) 'ir_czIsSet 1
							(list 'EX '(X) '(sX) (list 'AND '(OR 2 1 (PF mEqId)) xs-fin)))))))
		(theorem F xs_iAda
			((L D J M T V S K E class) (sV #"ir_isSet V") (sS #"ir_isSet S") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fAddr V S) cz K") (he #"bk_eMovI x_rax (bk_cv L V) = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz)
						(xs-op '(ir_fAddr V S) xs-sAd '(cz) 'ir_czIsSet 2
							(list 'EX '(V S) '(sV sS) (list 'AND '(PF mEqId) xs-fin)))))))
		(theorem F xs_iTba
			((L D J M T H Et K E class) (sH #"ir_isSet H") (sEt #"ir_isSet Et") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fTable H Et) cz K")
				(he #"bk_eMovI x_rax (bk_ta L D (bk_tix D H)) = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz)
						(xs-op '(ir_fTable H Et) xs-sTb '(cz) 'ir_czIsSet 3
							(list 'EX '(H Et) '(sH sEt) (list 'AND '(PF mEqId) xs-fin)))))))
		(theorem F xs_iC64b
			((L D J M T X K E class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst64 X) cz K")
				(he #"bk_eSt x_rax (bk_ca L (bk_en L J M T)) = E"))
			#"bk_ins L D J M T u1 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u1)
						(xs-op '(ir_fConst64 X) xs-sC64 '(cz) 'ir_czIsSet 4
							(list 'AND '(OR 2 1 (EX (X) (sX) (OR 2 2 (PF mEqId)))) xs-fin))))))
		(theorem F xs_iC1b
			((L D J M T X K E class) (sX #"ir_isSet X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst1 X) cz K")
				(he #"bk_eSt x_rax (bk_ca L (bk_en L J M T)) = E"))
			#"bk_ins L D J M T u1 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u1)
						(xs-op '(ir_fConst1 X) xs-sC1 '(cz) 'ir_czIsSet 4
							(list 'AND '(OR 2 1 (EX (X) (sX) (OR 2 1 (PF mEqId)))) xs-fin))))))
		(theorem F xs_iAdb
			((L D J M T V S K E class) (sV #"ir_isSet V") (sS #"ir_isSet S") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fAddr V S) cz K")
				(he #"bk_eSt x_rax (bk_ca L (bk_en L J M T)) = E"))
			#"bk_ins L D J M T u1 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u1)
						(xs-op '(ir_fAddr V S) xs-sAd '(cz) 'ir_czIsSet 4
							(list 'AND '(OR 2 2 (OR 2 1 (EX (V S) (sV sS) (PF mEqId)))) xs-fin))))))
		(theorem F xs_iTbb
			((L D J M T H Et K E class) (sH #"ir_isSet H") (sEt #"ir_isSet Et") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fTable H Et) cz K")
				(he #"bk_eSt x_rax (bk_ca L (bk_en L J M T)) = E"))
			#"bk_ins L D J M T u1 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u1)
						(xs-op '(ir_fTable H Et) xs-sTb '(cz) 'ir_czIsSet 4
							(list 'AND '(OR 2 2 (OR 2 2 (EX (H Et) (sH sEt) (PF mEqId)))) xs-fin))))))
		# `add`, `sub`, `eq`
		(theorem F xs_iBa
			((L D J M T F X Y K E class) (sF #"ir_isSet F") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hf #"F = ir_fAdd64 \/ F = ir_fSub64 \/ F = ir_fEq64")
				(hn #"bk_node L J M T = ir_op F (ir_l2 X Y) K")
				(he #"bk_eLd x_rax (bk_xa L (bk_en L J M T) X) = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz) (xs-bin 'F 'sF 1 (list 'AND '(PF hf) (list 'OR 2 1 xs-fin)))))))
		(theorem F xs_iBb
			((L D J M T F X Y K E class) (sF #"ir_isSet F") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hf #"F = ir_fAdd64 \/ F = ir_fSub64 \/ F = ir_fEq64")
				(hn #"bk_node L J M T = ir_op F (ir_l2 X Y) K")
				(he #"bk_eLd x_rcx (bk_xa L (bk_en L J M T) Y) = E"))
			#"bk_ins L D J M T u1 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u1) (xs-bin 'F 'sF 1 (list 'AND '(PF hf) (list 'OR 2 2 xs-fin)))))))
		(theorem F xs_iAS3
			((L D J M T F X Y K E class) (sF #"ir_isSet F") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hf #"F = ir_fAdd64 \/ F = ir_fSub64")
				(hn #"bk_node L J M T = ir_op F (ir_l2 X Y) K")
				(he #"bk_eSt x_rax (bk_ca L (bk_en L J M T)) = E"))
			#"bk_ins L D J M T (Tb1 u1) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb1 (u1)) (xs-bin 'F 'sF 4 (list 'AND '(PF hf) xs-fin))))))
		(theorem F xs_iAdd2
			((L D J M T X Y K E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fAdd64 (ir_l2 X Y) K") (he #"bk_eAdd x_rcx x_rax = E"))
			#"bk_ins L D J M T u2 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u2) (xs-bin '(ir_fAdd64) xs-sAdd 2 (list 'AND '(PF mEqId) xs-fin))))))
		(theorem F xs_iSub2
			((L D J M T X Y K E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fSub64 (ir_l2 X Y) K") (he #"bk_eSub x_rcx x_rax = E"))
			#"bk_ins L D J M T u2 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u2) (xs-bin '(ir_fSub64) xs-sSub 3 (list 'AND '(PF mEqId) xs-fin))))))
		(define (xs-eq i) (xs-bin '(ir_fEq64) xs-sEq 5 (list 'AND '(PF mEqId) (list 'OR 5 i xs-fin))))
		(theorem F xs_iEq2
			((L D J M T X Y K E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fEq64 (ir_l2 X Y) K") (he #"bk_eSub x_rax x_rcx = E"))
			#"bk_ins L D J M T u2 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u2) (xs-eq 1)))))
		(theorem F xs_iEq3
			((L D J M T X Y K E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fEq64 (ir_l2 X Y) K") (he #"bk_eMovI x_rax u1 = E"))
			#"bk_ins L D J M T (Tb1 u1) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb1 (u1)) (xs-eq 2)))))
		(theorem F xs_iEq4
			((L D J M T X Y K E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fEq64 (ir_l2 X Y) K") (he #"bk_eJrcxz (Tb0 (Tb1 u4)) = E"))
			#"bk_ins L D J M T u4 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u4) (xs-eq 3)))))
		(theorem F xs_iEq5
			((L D J M T X Y K E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fEq64 (ir_l2 X Y) K") (he #"bk_eMovI x_rax mz = E"))
			#"bk_ins L D J M T (Tb1 u2) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb1 (u2)) (xs-eq 4)))))
		(theorem F xs_iEq6
			((L D J M T X Y K E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fEq64 (ir_l2 X Y) K")
				(he #"bk_eSt x_rax (bk_ca L (bk_en L J M T)) = E"))
			#"bk_ins L D J M T (Tb0 (Tb1 u1)) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb0 (Tb1 (u1))) (xs-eq 5)))))
		# Table `get` and `set`
		(theorem F xs_iLt
			((L D J M T X Y K Q E class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fLtU64 (ir_l2 X Y) K")
				(h
					#"bk_ltCode (bk_xa L (bk_en L J M T) X) (bk_xa L (bk_en L J M T) Y) (bk_ca L (bk_en L J M T)) Q E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab 'Q
						(xs-bin '(ir_fLtU64) '(ir_pairIsSet ir_n11IsSet ir_czIsSet) 6
							'(OR 2 2 (AND (PF mEqId) (PF h))))))))
		(theorem F xs_iGm
			((L D J M T Et X Y K Q E class) (sEt #"ir_isSet Et") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hn #"bk_node L J M T = ir_op (ir_fGet Et) (ir_l2 X Y) K")
				(h #"bk_mcode L D (bk_en L J M T) X Y Q E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab 'Q (xs-get 1 '(PF h))))))
		(theorem F xs_iG7
			((L D J M T Et X Y K E class) (sEt #"ir_isSet Et") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hn #"bk_node L J M T = ir_op (ir_fGet Et) (ir_l2 X Y) K")
				(he #"bk_eLdx = E"))
			#"bk_ins L D J M T (Tb1 (Tb1 u1)) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb1 (Tb1 (u1))) (xs-get 2 xs-fin)))))
		(theorem F xs_iG8
			((L D J M T Et X Y K E class) (sEt #"ir_isSet Et") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hn #"bk_node L J M T = ir_op (ir_fGet Et) (ir_l2 X Y) K")
				(he #"bk_eSt x_rax (bk_ca L (bk_en L J M T)) = E"))
			#"bk_ins L D J M T u8 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u8) (xs-get 3 xs-fin)))))
		(theorem F xs_iSm
			((L D J M T Et X Y Z K Q E class) (sEt #"ir_isSet Et") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sZ #"ir_isSet Z") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_eff (ir_eSet Et) (ir_l3 X Y Z) K")
				(h #"bk_mcode L D (bk_en L J M T) X Y Q E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab 'Q (xs-set 1 '(PF h))))))
		(theorem F xs_iS7
			((L D J M T Et X Y Z K E class) (sEt #"ir_isSet Et") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sZ #"ir_isSet Z") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_eff (ir_eSet Et) (ir_l3 X Y Z) K")
				(he #"bk_eLd x_rax (bk_xa L (bk_en L J M T) Z) = E"))
			#"bk_ins L D J M T (Tb1 (Tb1 u1)) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb1 (Tb1 (u1))) (xs-set 2 xs-fin)))))
		(theorem F xs_iS8
			((L D J M T Et X Y Z K E class) (sEt #"ir_isSet Et") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sZ #"ir_isSet Z") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_eff (ir_eSet Et) (ir_l3 X Y Z) K") (he #"bk_eStx = E"))
			#"bk_ins L D J M T u8 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u8) (xs-set 3 xs-fin)))))
		# The table access prefix
		(define (xs-mc i) (mm1-lazy (refine (xs-injc 7 i '(iani mEqId (Teqcom he))))))
		(theorem F xs_mc0 ((L D N X Y E class) (he #"bk_eLd x_rcx (bk_xa L N Y) = E"))
			#"bk_mcode L D N X Y mz E"
			(mm1-proof (xs-mc 1)))
		(theorem F xs_mc1 ((L D N X Y E class) (he #"bk_eShr (bk_dk D) = E")) #"bk_mcode L D N X Y u1 E"
			(mm1-proof (xs-mc 2)))
		(theorem F xs_mc2 ((L D N X Y E class) (he #"bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1)))) = E"))
			#"bk_mcode L D N X Y u2 E"
			(mm1-proof (xs-mc 3)))
		(theorem F xs_mc3 ((L D N X Y E class) (he #"bk_eMovI x_rcx mz = E")) #"bk_mcode L D N X Y (Tb1 u1) E"
			(mm1-proof (xs-mc 4)))
		(theorem F xs_mc4 ((L D N X Y E class) (he #"bk_eJmp = E")) #"bk_mcode L D N X Y u4 E"
			(mm1-proof (xs-mc 5)))
		(theorem F xs_mc5 ((L D N X Y E class) (he #"bk_eLd x_rcx (bk_xa L N Y) = E"))
			#"bk_mcode L D N X Y (Tb1 u2) E"
			(mm1-proof (xs-mc 6)))
		(theorem F xs_mc6 ((L D N X Y E class) (he #"bk_eLd x_rdx (bk_xa L N X) = E"))
			#"bk_mcode L D N X Y (Tb0 (Tb1 u1)) E"
			(mm1-proof (xs-mc 7)))
		# `exit`
		(theorem F xs_iXa
			((L D J M T X E class) (sX #"ir_isSet X") (hn #"bk_node L J M T = ir_exit X")
				(he #"bk_eLd x_rdi (bk_xa L (bk_en L J M T) X) = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz) (xs-exit 1)))))
		(theorem F xs_iXb
			((L D J M T X E class) (sX #"ir_isSet X") (hn #"bk_node L J M T = ir_exit X")
				(he #"bk_eMovI x_rax x_exitNr = E"))
			#"bk_ins L D J M T u1 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u1) (xs-exit 2)))))
		(theorem F xs_iXc
			((L D J M T X E class) (sX #"ir_isSet X") (hn #"bk_node L J M T = ir_exit X") (he #"bk_eSys = E"))
			#"bk_ins L D J M T u2 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u2) (xs-exit 3)))))
		# Jumps: the target load, the argument copies, `jmp rcx`
		(theorem F xs_iJa
			((L D J M T X A E class) (sX #"ir_isSet X") (sA #"ir_isSet A")
				(hn #"bk_node L J M T = ir_jmp X A") (he #"bk_eLd x_rcx (bk_xa L (bk_en L J M T) X) = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz) (xs-jmp 1 xs-fin)))))
		(theorem F xs_iJ1
			((L D J M T X A I Q E class) (sX #"ir_isSet X") (sA #"ir_isSet A")
				(hn #"bk_node L J M T = ir_jmp X A") (nI #"pNat I") (lI #"paLT I (bk_len A)")
				(hq #"pAdd (pMul u2 I) u1 = Q") (he #"bk_eLd x_rax (bk_xa L (bk_en L J M T) (bk_at A I)) = E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xs-ins xic-tab 'Q (xs-jmp 2 '(JC 1))))))
		(theorem F xs_iJ2
			((L D J M T X A I Q E class) (sX #"ir_isSet X") (sA #"ir_isSet A")
				(hn #"bk_node L J M T = ir_jmp X A") (nI #"pNat I") (lI #"paLT I (bk_len A)")
				(hq #"pAdd (pMul u2 I) u2 = Q") (he #"bk_eSt x_rax (bk_ca L (pAdd (bk_en L J M T) I)) = E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xs-ins xic-tab 'Q (xs-jmp 2 '(JC 2))))))
		(theorem F xs_iJ3
			((L D J M T X A I Q E class) (sX #"ir_isSet X") (sA #"ir_isSet A")
				(hn #"bk_node L J M T = ir_jmp X A") (nI #"pNat I") (lI #"paLT I (bk_len A)")
				(hq #"pAdd (pMul u2 (pAdd (bk_len A) I)) u1 = Q")
				(he #"bk_eLd x_rax (bk_ca L (pAdd (bk_en L J M T) I)) = E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xs-ins xic-tab 'Q (xs-jmp 2 '(JC 3))))))
		(theorem F xs_iJ4
			((L D J M T X A I Q E class) (sX #"ir_isSet X") (sA #"ir_isSet A")
				(hn #"bk_node L J M T = ir_jmp X A") (nI #"pNat I") (lI #"paLT I (bk_len A)")
				(hq #"pAdd (pMul u2 (pAdd (bk_len A) I)) u2 = Q") (he #"bk_eSt x_rax (bk_ca L I) = E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xs-ins xic-tab 'Q (xs-jmp 2 '(JC 4))))))
		(theorem F xs_iJz
			((L D J M T X A Q E class) (sX #"ir_isSet X") (sA #"ir_isSet A")
				(hn #"bk_node L J M T = ir_jmp X A") (hq #"pAdd (pMul u4 (bk_len A)) u1 = Q")
				(he #"bk_eJmp = E"))
			#"bk_ins L D J M T Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab 'Q (xs-jmp 3 '(AND (PF (Teqcom hq)) (PF (Teqcom he))))))))
		# Branches
		(theorem F xs_iRa
			((L D J M T X B C E class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C") (he #"bk_eLd x_rcx (bk_xa L (bk_en L J M T) X) = E"))
			#"bk_ins L D J M T mz E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(mz) (xs-br 1)))))
		(theorem F xs_iRb
			((L D J M T X B C E class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C") (he #"bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1)))) = E"))
			#"bk_ins L D J M T u1 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u1) (xs-br 2)))))
		(theorem F xs_iRc
			((L D J M T X B C E class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C")
				(he #"bk_eMovI x_rcx (bk_addr (bk_idx L J M u1 mz)) = E"))
			#"bk_ins L D J M T u2 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u2) (xs-br 3)))))
		(theorem F xs_iRd
			((L D J M T X B C E class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C") (he #"bk_eJmp = E"))
			#"bk_ins L D J M T (Tb1 u1) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb1 (u1)) (xs-br 4)))))
		(theorem F xs_iRe
			((L D J M T X B C E class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C")
				(he #"bk_eMovI x_rcx (bk_addr (bk_idx L J (ms M) mz mz)) = E"))
			#"bk_ins L D J M T u4 E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(u4) (xs-br 5)))))
		(theorem F xs_iRf
			((L D J M T X B C E class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(hn #"bk_node L J M T = ir_br X B C") (he #"bk_eJmp = E"))
			#"bk_ins L D J M T (Tb1 u2) E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-ins xic-tab '(Tb1 (u2)) (xs-br 6)))))
		# Data cells: frame entries, other frame cells, table cells; the cell values
		(theorem F xs_exND
			((bound x set) (G wff) (A class) (P (wff x)) (n #"pNat A") (h #"G /\ (finiteNat x /\ x = A) -> P"))
			#"G -> E. x P"
			'(Lmpd (La1i n) (eximd (exp h))))
		(define (xs-dcB) (xs-dbody 'bk_dcell))
		(define (xs-dcF)
			(tac-bind
				(tac-bind (tac-bind (xs-dcB) (lambda (%v228) (tac-return (nth 1 %v228))))
					(lambda (%v229) (tac-return (nth 2 %v229))))
				(lambda (%v230) (tac-return (nth 1 %v230)))))
		(define (xs-dcT)
			(tac-bind
				(tac-bind
					(tac-bind (tac-bind (xs-dcB) (lambda (%v231) (tac-return (nth 2 %v231))))
						(lambda (%v232) (tac-return (nth 2 %v232))))
					(lambda (%v233) (tac-return (nth 2 %v233))))
				(lambda (%v234) (tac-return (nth 2 %v234)))))
		(theorem F xs_dcFr
			((L D C I V class) (lc #"paLT C bk_fs") (nI #"pNat I") (lI #"paLT I (bk_k L mz)")
				(hs #"pAdd (pAdd C I) u1 = bk_k L mz")
				(hv #"bk_enc L D (bk_at (bk_sig L mz) I) (bk_at (bk_dp D) I) = V"))
			#"bk_dcell L D C V"
			(mm1-proof
				(tac-bind (tac-bind (xs-dcF) (lambda (%v235) (tac-return (nth 1 %v235))))
					(lambda (i)
						(tac-bind (tac-bind (xs-dcF) (lambda (%v236) (tac-return (nth 2 %v236))))
							(lambda (X)
								(mm1-with-dummies (aux1 aux2) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xs-tr xic-tab (nth 2 (nth 1 X)) i 'anr 'hs) (lambda (%v237) (tac-return (list 'iand (xs-wb 'lI) %v237)))) (lambda (%v238) (tac-bind (xs-tr xic-tab (nth 2 X) i 'anr '(Teqcom hv)) (lambda (%v239) (tac-return (list 'iand %v238 %v239)))))) (lambda (%v240) (tac-return (list 'xs_exN 'nI %v240)))) (lambda (%v241) (tac-return (xs-injc 2 1 %v241)))) (lambda (%v242) (tac-return (list 'iani 'lc %v242)))) (lambda (%v243) (tac-return (xs-injc 2 1 %v243)))))))))))
		(theorem F xs_dcZ ((L D C class) (lc #"paLT C bk_fs") (nl #"~ paLT C (bk_k L mz)"))
			#"bk_dcell L D C mz"
			(with-dummies (aux1 aux2) (xs-injc 2 1 (list 'iani 'lc (xs-injc 2 2 '(iani nl mEqId))))))
		(theorem F xs_dcT
			((L D C R I V class) (nR #"pNat R") (lR #"paLT R (bk_nt D)") (nI #"pNat I")
				(lI #"paLT I (bk_ncell D)") (hc #"pAdd bk_fs (pAdd (pMul R (bk_ncell D)) I) = C")
				(hv #"bk_enc L D (bk_te D R) (bk_at (bk_tc D R) I) = V"))
			#"bk_dcell L D C V"
			(mm1-proof
				(tac-bind
					(tac-bind (tac-bind (xs-dcB) (lambda (%v245) (tac-return (nth 2 %v245))))
						(lambda (%v246) (tac-return (nth 1 %v246))))
					(lambda (r)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (xs-dcB) (lambda (%v247) (tac-return (nth 2 %v247)))) (lambda (%v248) (tac-return (nth 2 %v248))))
								(lambda (%v249) (tac-return (nth 1 %v249))))
							(lambda (i)
								(mm1-with-dummies (aux1 aux2) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xs-dcT) (lambda (%v250) (xic-w xic-tab %v250 (list (list r '(Lsyl anr anl)) (list i '(Lsyl anr anr)))))) (lambda (%v251) (tac-return (list 'mpbird %v251 '(La1i (iani (Teqcom hc) (Teqcom hv))))))) (lambda (%v252) (tac-return (list 'iand '(iand (iand (Lsyl anl anl) (mpbird (Lsyl word_ltCongL (Lsyl anr anl)) (La1i lR))) (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i lI)))) %v252)))) (lambda (%v253) (tac-return (list 'xs_exND 'nI %v253)))) (lambda (%v254) (tac-return (list 'xs_exN 'nR %v254)))) (lambda (%v255) (tac-return (xs-injc 2 2 %v255)))))))))))
		(theorem F xs_dvAt
			((L D C V class) (src #"bk_src L D") (nC #"pNat C") (sV #"ir_isSet V") (hd #"bk_dcell L D C V"))
			#"x_at (bk_DV L D) C = V"
			(mm1-proof
				(let*
					((FW
							'(!! opsUse w (La1i sV)
								(mEqTrd (Lmpd (mpbird (Lsyl bkSc_k_bk_dcell_3 anr) (La1i hd)) (Lmpd (Lsyl anr anl) (Lmpd (La1i nC) (La1i (ax_mp src bkS_dcFun))))) anr)))
						(BW '(mpbird (Lsyl bkSc_k_bk_dcell_3 anr) (La1i hd))))
					(refine
						(list 'ax_mp
							(list 'ax_mp 'tru (list '!! 'iald 'c (list 'ibid (list 'exp FW) (list 'exp BW))))
							'(ax_mp nC (ax_mp sV (!! bkS_fdvAt aux1))))))))
		(theorem F xs_encW1 ((L D X class)) #"bk_enc L D (ir_tWord ir_w1) X = X"
			'bkS_encW1)
		(theorem F xs_encC ((L D S X class) (sS #"ir_isSet S")) #"bk_enc L D (ir_tCode S) X = bk_cv L X"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind
						(tac-bind (xic-w xic-tab '(wceq (ir_tCode S) (ir_tCode (cv s))) '((s Lid)))
							(lambda (%v257) (tac-return (list 'xs_ex1 'sS %v257 'mEqId))))
						(lambda (%v258) (tac-return (list 'ax_mp %v258 'wr_iteT)))))))
		(theorem F xs_cvI
			((L D V J class) (src #"bk_src L D") (nJ #"pNat J") (lJ #"paLT J (bk_nb L)") (hv #"bk_bv L J = V"))
			#"bk_cv L V = bk_addr (bk_bs L J)"
			'(ax_mp tru @ !! opsUseNat r (La1i nJ) @ Lsyl bkLc_k_bk_addr_0 @ Lsyl bkLc_k_bk_bs_1 @ mEqTrd
				(Lmpd (mEqTrd (Lsyl xi_k_bk_bv_1 (Lsyl anr anr)) (La1i hv))
					(Lmpd (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i lJ)))
						(La1i (ax_mp src bkS_jBlkEq)))) (Lsyl anr anr)))
		(theorem F xs_tixI
			((L D H R class) (src #"bk_src L D") (nR #"pNat R") (lR #"paLT R (bk_nt D)") (hh #"bk_th D R = H"))
			#"bk_tix D H = R"
			'(ax_mp tru @ !! opsUseNat r (La1i nR) @ mEqTrd
				(Lmpd (mEqTrd (Lsyl xs_thC (Lsyl anr anr)) (La1i hh))
					(Lmpd (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i lR)))
						(La1i (ax_mp src bkS_ftix)))) (Lsyl anr anr)))))
