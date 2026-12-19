# Byte-string bridges of R3.1.3's `bk/defs` emitters: `sxb_bytes c_bk_eK = bk_eK`, pads as `seq_rep` blocks
(define-library (SX bridge cc emit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX bridge bridge) sxb-isnat sxb-natv)
		(only (SX bridge bytes) sxb-bridge sxb-sx-numv sxb-numv sxb-num-nat sxb-decl-value sxb-proj sxb-exps)
		(prefix (only (SX bridge cc bytes) F) SX/bridge/cc/bytes:)
		(prefix (only (SX bridge cc bk) F) SX/bridge/cc/bk:)
		(prefix (only (SX bridge cc list) F) SX/bridge/cc/list:)
		(prefix (only (SX cc export rec bk emit) F) SX/cc/export/rec/bk/emit:))
	(export F sxe-emit)
	(begin
		(define F (unit "SX/bridge/cc/emit"))
		(import-unit F SX/bridge/cc/bytes:F)
		(import-unit F SX/bridge/cc/bk:F)
		(import-unit F SX/bridge/cc/list:F)
		(import-unit F SX/cc/export/rec/bk/emit:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(theorem F sxc_padRep ((N class)) #"bk_pad N = seq_rep bk_nopB N" '(ax_mp tru @ !! wrCode_relCong i b @ La1i biid))
		(theorem F pub sxc_padEq ((A B class)) #"A = B -> bk_pad A = bk_pad B"
			(tr '(La1i sxc_padRep) '(Lsyl ws_repEq Lid) '(La1i (ax_mp sxc_padRep Teqcom))))
		(theorem F pub sxc_padSeq ((N class)) #"pNat N -> seq_of (bk_pad N) N seq_univ"
			`(mpbird (La1i (ax_mp sxc_padRep seq_ofCong)) (sylc sxb_repSeq Lid (La1i (ax_mp ,(sxb-num-nat 144) ws_natSet)))))
		(theorem F pub sxc_bk_pad ((N class))
			#"sx_isNat N -> sx_isList sxt_Nat (c_bk_pad N) /\ sxb_bytes (c_bk_pad N) = bk_pad (natv N)"
			(lets ((l `(sylc sxc_listRep Lid (La1i ,(sxb-isnat 144)))))
				`(iand (Lsyl anl ,l) ,(tr `(Lsyl anr ,l) '(La1i (ax_mp sxc_bk_nopB sxb_repX)) '(La1i (ax_mp sxc_padRep Teqcom))))))
		(theorem F pub sxc_bk_eNop () #"sxb_bytes c_bk_eNop = bk_eNop"
			'(mEqTr (ax_mp (ax_mp c_x_lenMovTy sxc_bk_pad) anr) (ax_mp sxc_bk_ten sxc_padEq)))
		# SX lists as `sx_Cons` chains: literals are elements by themselves, other elements by TBL `(TERM TP EP)`, TP proving
		# `G -> sx_isNat TERM`, EP `G -> natv TERM = OLD` for the old leaf OLD at its place
		(define (lit? t) (or (equal? t '(sx_Z)) (and (pair? t) (memq (car t) '(sx_B0 sx_B1)) (lit? (cadr t)))))
		(define (row e tbl)
			(cond ((assoc e tbl) => cdr) (else (error "sxe: no element proof for" e))))
		(define (tp-of e tbl) (if (lit? e) `(La1i ,(sxb-isnat (sxb-sx-numv e))) (car (row e tbl))))
		(define (ep-of e tbl) (if (lit? e) (sxb-natv (sxb-sx-numv e)) (cadr (row e tbl))))
		(define (chain es tail) (if (null? es) tail (list 'sx_Cons (car es) (chain (cdr es) tail))))
		(define (chain-typ es tbl tt)
			(if (null? es) tt `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(tp-of (car es) tbl)) ,(chain-typ (cdr es) tbl tt))))
		# a tail: `sx_Nil`, or a pad of literal length; `(TYPING BYTES)`, BYTES against `bk_pad` of the canonical length
		(define (pad? t) (and (pair? t) (eq? (car t) 'c_bk_pad) (lit? (cadr t))))
		(define (tail-of t)
			(cond
				((equal? t '(sx_Nil)) '((La1i sx_isList_Nil) (La1i sxb_bytesNil)))
				((pad? t)
					(lets ((n (sxb-sx-numv (cadr t))) (p `(La1i (ax_mp ,(sxb-isnat n) sxc_bk_pad))))
						(list `(Lsyl anl ,p) `(mEqTrd (Lsyl anr ,p) (Lsyl sxc_padEq ,(sxb-natv n))))))
				(else (error "sxe: not a tail:" t))))
		# `(ELEMS TAIL EQ)`, EQ proving `G -> T = chain`: `sx_Cons` and `list_append` normalized
		(define (norm t tbl)
			(cond
				((and (pair? t) (eq? (car t) 'sx_Cons))
					(lets ((r (norm (caddr t) tbl)))
						(list (cons (cadr t) (car r)) (cadr r) `(sylc sx_Cons_eq ,refl ,(caddr r)))))
				((and (pair? t) (eq? (car t) 'list_append))
					(lets ((ra (norm (cadr t) tbl)) (rb (norm (caddr t) tbl))
							(_ (if (not (equal? (cadr ra) '(sx_Nil))) (error "sxe: an append's left part has a tail:" t)))
							(tb (chain-typ (car rb) tbl (car (tail-of (cadr rb)))))
							(sb `(Lsyl sx_indSet ,tb))
							(ev (let ev ((es (car ra)))
								(if (null? es) `(Lsyl sxb_appNil ,sb)
									`(mEqTrd (sylc (!! sxb_appCons i y z b e8 c d) (Lsyl sx_isNat_el ,(tp-of (car es) tbl))
											,(chain-typ (cdr es) tbl '(La1i sx_isList_Nil)))
										(sylc sx_Cons_eq ,refl ,(ev (cdr es))))))))
						(list (append (car ra) (car rb)) (cadr rb)
							(tr `(sylc list_appendEq ,(caddr ra) ,(caddr rb))
								`(sylc (!! sxc_listAppend a (Lsyl sx_natSized sxb_natTE)) ,(chain-typ (car ra) tbl '(La1i sx_isList_Nil)) ,sb)
								ev))))
				(else (list '() t refl))))
		(define (rightmost t) (if (and (pair? t) (eq? (car t) 'bytes_cat)) (rightmost (cadddr t)) t))
		# `G -> sxb_bytes SX = OLD`, both sides expanded already
		(define (sxe-proof sx old tbl)
			(lets ((r (norm sx tbl))
					(elems (map (λ (e) (cons (tp-of e tbl) (ep-of e tbl))) (car r)))
					(br (if (equal? (cadr r) '(sx_Nil)) (sxb-bridge elems old)
						(lets ((tl (tail-of (cadr r))) (blk (rightmost old)))
							(if (not (and (pair? blk) (eq? (car blk) 'bk_pad))) (error "sxe: the old tree ends in no pad:" old))
							(sxb-bridge elems old
								(list (car tl) (cadr tl) blk `(La1i (ax_mp ,(sxb-num-nat (sxb-numv (cadr blk))) sxc_padSeq))))))))
				`(mEqTrd (Lsyl sxb_bytesEq ,(caddr r)) ,br)))
		# T with every def application whose head is in NAMES replaced by its value, as a tactic
		(define (expand t names)
			(letrec ((ex (λ (t)
						(if (not (pair? t)) (tac-return t)
							(tac-bind (exs (cdr t))
								(λ (as) (if (memq (car t) names)
									(tac-bind (sxb-decl-value (car t) as) ex)
									(tac-return (cons (car t) as))))))))
					(exs (λ (l)
						(if (null? l) (tac-return '())
							(tac-bind (ex (car l)) (λ (h) (tac-bind (exs (cdr l)) (λ (r) (tac-return (cons h r))))))))))
				(ex t)))
		# the proof of `sx_isNat V1 -> .. -> sxb_bytes SX = OLD` for N premises: VARS `(V TP EP)` of the elements V,
		# SNAMES ONAMES the defs to expand on either side
		(define (sxe-emit sx snames old onames n tbl)
			(mm1-proof
				(mm1-lazy
					(tac-bind (expand sx snames)
						(λ (s) (tac-bind (expand old onames)
							(λ (o) (tac-return
								(let ((p (sxe-proof s o tbl))) (if (= n 0) `(ax_mp tru ,p) (sxb-exps (- n 1) p)))))))))))
		(define (vars vs)
			(let ((n (length vs))) (let loop ((vs vs) (k 1)) (if (null? vs) '() (cons (list (car vs) (sxb-proj k n) refl) (loop (cdr vs) (+ k 1)))))))
		(define emits '(c_bk_e2 c_bk_e3 c_bk_e4 c_bk_4 c_x_rexW c_x_escape c_x_syscall c_bk_oLd c_bk_oSt))
		(define olds '(bk_e2 bk_e3 bk_e4 bk_4))
		(theorem F pub sxc_bk_e2 ((B C class)) #"sx_isNat B -> sx_isNat C -> sxb_bytes (c_bk_e2 B C) = bk_e2 (natv B) (natv C)"
			(sxe-emit '(c_bk_e2 B C) emits '(bk_e2 (natv B) (natv C)) olds 2 (vars '(B C))))
		(theorem F pub sxc_bk_e3 ((B C D class))
			#"sx_isNat B -> sx_isNat C -> sx_isNat D -> sxb_bytes (c_bk_e3 B C D) = bk_e3 (natv B) (natv C) (natv D)"
			(sxe-emit '(c_bk_e3 B C D) emits '(bk_e3 (natv B) (natv C) (natv D)) olds 3 (vars '(B C D))))
		(theorem F pub sxc_bk_e4 ((B C D E class))
			#"sx_isNat B -> sx_isNat C -> sx_isNat D -> sx_isNat E -> sxb_bytes (c_bk_e4 B C D E) = bk_e4 (natv B) (natv C) (natv D) (natv E)"
			(sxe-emit '(c_bk_e4 B C D E) emits '(bk_e4 (natv B) (natv C) (natv D) (natv E)) olds 4 (vars '(B C D E))))
		(theorem F pub sxc_bk_eJmp () #"sxb_bytes c_bk_eJmp = bk_eJmp" (sxe-emit '(c_bk_eJmp) (cons 'c_bk_eJmp emits) '(bk_eJmp) (cons 'bk_eJmp olds) 0 '()))
		(theorem F pub sxc_bk_eJrcxz ((B class)) #"sx_isNat B -> sxb_bytes (c_bk_eJrcxz B) = bk_eJrcxz (natv B)"
			(sxe-emit '(c_bk_eJrcxz B) (cons 'c_bk_eJrcxz emits) '(bk_eJrcxz (natv B)) (cons 'bk_eJrcxz olds) 1 (vars '(B))))
		(theorem F pub sxc_bk_eSys () #"sxb_bytes c_bk_eSys = bk_eSys" (sxe-emit '(c_bk_eSys) (cons 'c_bk_eSys emits) '(bk_eSys) (cons 'bk_eSys olds) 0 '()))
		(theorem F pub sxc_bk_eLdx () #"sxb_bytes c_bk_eLdx = bk_eLdx" (sxe-emit '(c_bk_eLdx) (cons 'c_bk_eLdx emits) '(bk_eLdx) (cons 'bk_eLdx olds) 0 '()))
		(theorem F pub sxc_bk_eStx () #"sxb_bytes c_bk_eStx = bk_eStx" (sxe-emit '(c_bk_eStx) (cons 'c_bk_eStx emits) '(bk_eStx) (cons 'bk_eStx olds) 0 '()))
		(theorem F pub sxc_bk_eShr ((K class)) #"sx_isNat K -> sxb_bytes (c_bk_eShr K) = bk_eShr (natv K)"
			(sxe-emit '(c_bk_eShr K) (cons 'c_bk_eShr emits) '(bk_eShr (natv K)) (cons 'bk_eShr olds) 1 (vars '(K))))
		# little-endian octets: `c-wr-lo`, `c-wr-hi` against `wr_lo`, `wr_hi` at each step as premises
		(theorem F sxc_loEq ((X Y class)) #"X = Y -> wr_lo X = wr_lo Y"
			'(Lsyl wrCode_theCong @ !! mAbsCond r @ aneq2d @ aneq2d @ !! exeqd q @ aneq2d Teqeq2))
		(theorem F sxc_hiEq ((X Y class)) #"X = Y -> wr_hi X = wr_hi Y"
			`(Lsyl wrCode_theCong @ !! mAbsCond q @ aneq2d @ bitrd (Lsyl Teqeq1 (sylc pAddEq (Lsyl sxc_loEq Lid) ,refl)) (Lsyl Teqeq2 Lid)))
		(def F sxc_wrOct ((X class)) wff #"natv (c_wr_lo X) = wr_lo (natv X) /\ natv (c_wr_hi X) = wr_hi (natv X)")
		# the rows of the octets `c_wr_lo H0 .. c_wr_lo H(K-1)` and, if TOP, `HK`, `H(j+1) = c_wr_hi Hj`, `H0` X; premise 1
		# `sx_isNat X`, premise j + 2 `sxc_wrOct Hj`, of N
		(define (octs x k top n)
			(let loop ((j 0) (h x) (tp (sxb-proj 1 n)) (v refl))
				(lets ((oct (sxb-proj (+ j 2) n))
						(lo (list (list 'c_wr_lo h) `(Lsyl c_wr_loTy ,tp) `(mEqTrd (Lsyl anl ,oct) (Lsyl sxc_loEq ,v)))))
					(cond
						((< j (- k 1))
							(cons lo (loop (+ j 1) (list 'c_wr_hi h) `(Lsyl c_wr_hiTy ,tp) `(mEqTrd (Lsyl anr ,oct) (Lsyl sxc_hiEq ,v)))))
						(top (list lo (list (list 'c_wr_hi h) `(Lsyl c_wr_hiTy ,tp) `(mEqTrd (Lsyl anr ,oct) (Lsyl sxc_hiEq ,v)))))
						(else (list lo))))))
		(theorem F pub sxc_wr_le64 ((X class))
			#"sx_isNat X -> sxc_wrOct X -> sxc_wrOct (c_wr_hi X) -> sxc_wrOct (c_wr_hi (c_wr_hi X)) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi X))) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi X)))) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi X))))) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi X)))))) -> sxb_bytes (c_wr_le64 X) = wr_le64 (natv X)"
			(sxe-emit '(c_wr_le64 X) '(c_wr_le64 c_wr_le64_h1 c_wr_le64_h2 c_wr_le64_h3 c_wr_le64_h4 c_wr_le64_h5 c_wr_le64_h6 c_wr_le64_h7)
				'(wr_le64 (natv X)) '(wr_le64) 8 (octs 'X 7 #t 8)))
		(theorem F pub sxc_bk_le32 ((X class))
			#"sx_isNat X -> sxc_wrOct X -> sxc_wrOct (c_wr_hi X) -> sxc_wrOct (c_wr_hi (c_wr_hi X)) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi X))) -> sxb_bytes (c_bk_le32 X) = bk_le32 (natv X)"
			(sxe-emit '(c_bk_le32 X) '(c_bk_le32 c_bk_4) '(bk_le32 (natv X)) '(bk_le32 bk_4) 5 (octs 'X 4 #f 5)))
		(define ab-cong `(exp @ sylc pAddEq ,refl (sylc pAddEq (sylc pMulEq ,refl anl) anr)))
		(theorem F sxc_rexCong ((A B C D class)) #"A = C -> B = D -> a64_rex A B = a64_rex C D" ab-cong)
		(theorem F sxc_modrmCong ((A B C D class)) #"A = C -> B = D -> a64_modrm A B = a64_modrm C D" ab-cong)
		# register-register emitters, the Nat bridges of `c-bk-hi`, `c-bk-lo`, `c-a64-rex`, `c-a64-modrm` as premises
		(define (two-reg sx old)
			(lets ((p (λ (k) (sxb-proj k 8))))
				(sxe-emit `(,sx S D) (list sx 'c_bk_e3) `(,old (natv S) (natv D)) (list old 'bk_e3) 8
					`(((c_a64_rex (c_bk_hi S) (c_bk_hi D)) (sylc c_a64_rexTy (Lsyl c_bk_hiTy ,(p 1)) (Lsyl c_bk_hiTy ,(p 2)))
							(mEqTrd ,(p 7) (sylc sxc_rexCong ,(p 3) ,(p 4))))
						((c_a64_modrm (c_bk_lo S) (c_bk_lo D)) (sylc c_a64_modrmTy (Lsyl c_bk_loTy ,(p 1)) (Lsyl c_bk_loTy ,(p 2)))
							(mEqTrd ,(p 8) (sylc sxc_modrmCong ,(p 5) ,(p 6))))))))
		(theorem F pub sxc_bk_eAddS ((S D class))
			#"sx_isNat S -> sx_isNat D -> natv (c_bk_hi S) = bk_hi (natv S) -> natv (c_bk_hi D) = bk_hi (natv D) -> natv (c_bk_lo S) = bk_lo (natv S) -> natv (c_bk_lo D) = bk_lo (natv D) -> natv (c_a64_rex (c_bk_hi S) (c_bk_hi D)) = a64_rex (natv (c_bk_hi S)) (natv (c_bk_hi D)) -> natv (c_a64_modrm (c_bk_lo S) (c_bk_lo D)) = a64_modrm (natv (c_bk_lo S)) (natv (c_bk_lo D)) -> sxb_bytes (c_bk_eAdd S D) = bk_eAdd (natv S) (natv D)"
			(two-reg 'c_bk_eAdd 'bk_eAdd))
		(theorem F pub sxc_bk_eSubS ((S D class))
			#"sx_isNat S -> sx_isNat D -> natv (c_bk_hi S) = bk_hi (natv S) -> natv (c_bk_hi D) = bk_hi (natv D) -> natv (c_bk_lo S) = bk_lo (natv S) -> natv (c_bk_lo D) = bk_lo (natv D) -> natv (c_a64_rex (c_bk_hi S) (c_bk_hi D)) = a64_rex (natv (c_bk_hi S)) (natv (c_bk_hi D)) -> natv (c_a64_modrm (c_bk_lo S) (c_bk_lo D)) = a64_modrm (natv (c_bk_lo S)) (natv (c_bk_lo D)) -> sxb_bytes (c_bk_eSub S D) = bk_eSub (natv S) (natv D)"
			(two-reg 'c_bk_eSub 'bk_eSub))
		(theorem F pub sxc_bk_eMovRS ((S D class))
			#"sx_isNat S -> sx_isNat D -> natv (c_bk_hi S) = bk_hi (natv S) -> natv (c_bk_hi D) = bk_hi (natv D) -> natv (c_bk_lo S) = bk_lo (natv S) -> natv (c_bk_lo D) = bk_lo (natv D) -> natv (c_a64_rex (c_bk_hi S) (c_bk_hi D)) = a64_rex (natv (c_bk_hi S)) (natv (c_bk_hi D)) -> natv (c_a64_modrm (c_bk_lo S) (c_bk_lo D)) = a64_modrm (natv (c_bk_lo S)) (natv (c_bk_lo D)) -> sxb_bytes (c_bk_eMovR S D) = bk_eMovR (natv S) (natv D)"
			(two-reg 'c_bk_eMovR 'bk_eMovR))))
