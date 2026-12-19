# natv of the SX Nat arithmetic: the exported functions against pAdd, pMul, paLT, by binary induction
(define-library (SX bridge nat arith)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX bridge nat case) F) SX/bridge/nat/case:)
		(prefix (only (SX bridge bridge) F) SX/bridge/bridge:))
	(export F)
	(begin
		(define F (unit "SX/bridge/nat/arith"))
		(import-unit F SX/bridge/nat/case:F)
		(import-unit F SX/bridge/bridge:F)
		# (an 'l 'r ..): the conjunct of a left-nested context, outermost step first
		(define (an . ps) (fold (λ (acc p) (if acc (list 'Lsyl (if (eq? p 'l) 'anl 'anr) acc) (if (eq? p 'l) 'anl 'anr))) #f ps))
		(define (tr . ps) (fold (λ (acc p) (if acc (list 'mEqTrd acc p) p)) #f ps))
		(define (sym p) (list 'Lsyl 'Teqcom p))
		(define (mp* f . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl f (car ps)) (cdr ps)))
		(define cw '(Lsyl sxx_elEq (sylc ws_prEq (La1i mEqId) Lid)))
		(define ck '(imeqd (La1i biid) sxx_elEq))
		# induction on Nat under a context G
		(theorem F pub sxn_natIndD ((G wff) (K Y class) (bound x set)
				(hz #"G -> sx_Z e. K") (h0 #"G -> sx_isNat x -> x e. K -> ~ x = sx_Z -> sx_B0 x e. K")
				(h1 #"G -> sx_isNat x -> x e. K -> sx_B1 x e. K"))
			#"G -> sx_isNat Y -> Y e. K"
			(let ((ih `(Lsyl (bi1i (!! mBeta w (Lsyl ,ck (bi2i mSetEq)))) ,(an 'l 'l 'r))))
				`(Lcom12 (Lsyl (!! sx_abE w v ,ck)
						(!! sx_isNatInd x (ax_mp hz (ax_mp sx_Z_set (!! sx_abI w v ,ck)))
							(exp @ exp @ sylc (!! sx_abI w v ,ck) (Lsyl sx_B0_set (Lsyl sx_indSet anll))
								(exp ,(mp* 'h0 'anr (an 'l 'l 'l) `(Lmpd anr ,ih) (an 'l 'r))))
							(exp @ sylc (!! sx_abI w v ,ck) (Lsyl sx_B1_set (Lsyl sx_indSet anl))
								(exp ,(mp* 'h1 'anr (an 'l 'l) `(Lmpd anr (Lsyl (bi1i (!! mBeta w (Lsyl ,ck (bi2i mSetEq)))) ,(an 'l 'r))))))))
					)))
		(theorem F sxn_qc ((P A class) (bound x y set))
			#"x = A -> (A. y (sx_isNat y -> ws_pr x y e. P) <-> A. y (sx_isNat y -> ws_pr A y e. P))"
			'(!! aleqd y (imeqd (La1i biid) (Lsyl sxx_elEq (sylc ws_prEq Lid (La1i mEqId))))))
		(theorem F sxn_qy ((P X A class) (y set))
			#"y = A -> ((sx_isNat y -> ws_pr X y e. P) <-> (sx_isNat A -> ws_pr X A e. P))"
			`(imeqd (Lsyl sx_indCong Lid) ,cw))
		(define get-at '(exp @ mpbid (Lsyl sxn_qy (Lsyl (bi2i mSetEq) anl)) anr))
		(theorem F sxn_i2s ((P X Y class) (bound y set))
			#"A. y (sx_isNat y -> ws_pr X y e. P) -> sx_isNat Y -> ws_pr X Y e. P"
			`(exp @ !! opsUse a (Lsyl sx_indSet anr) @ Lmpd ,(an 'l 'r) @ mpbid (Lsyl sxn_qy anr) @
				Lsyl (!! get y ,get-at) ,(an 'l 'l)))
		(def F local sxn_q2 ((P class) (dummy q u set)) class #"{q | A. u (sx_isNat u -> ws_pr q u e. P)}")
		(define (abI-w set q) `(sylc (!! sx_abI w v ,cw) ,set ,q))
		(define (abI-q set q) `(sylc (!! sx_abI q v (!! sxn_qc q u)) ,set ,q))
		(define (ih-at c0 ihc0 ny) `(Lmpd ,ny (Lsyl (!! get u ,get-at) (Lsyl ,ihc0 ,c0))))
		# the inner induction on y under the outer context: Z, B0 and B1 cases from the hypotheses
		(define (inner hzc h0c h1c xs0 xs1 ihc0)
			`(!! sxn_natIndD y
				(Lsyl (ax_mp sx_Z_set (!! sx_abI w v ,cw)) ,hzc)
				(exp @ exp @ exp ,(abI-w '(Lsyl sx_B0_set (Lsyl sx_indSet anllr))
					(apply mp* (cons h0c (append (map (λ (p) (list 'Lsyl p (an 'l 'l 'l))) xs0) (list 'anllr 'anr (ih-at (an 'l 'l 'l) ihc0 'anllr)))))))
				(exp @ exp ,(abI-w '(Lsyl sx_B1_set (Lsyl sx_indSet anlr))
					(apply mp* (cons h1c (append (map (λ (p) (list 'Lsyl p (an 'l 'l))) xs1) (list 'anlr (ih-at (an 'l 'l) ihc0 'anlr)))))))))
		(define (all-u in) `(!! iald u @ exp @ Lsyl (!! sx_abE w v ,cw) @ Lmpd anr @ Lsyl ,in anl))
		# induction on 2 Nats along their bits together
		(theorem F pub sxn_ind2 ((P X Y class) (bound x y set)
				(hZ #"sx_isNat y -> ws_pr sx_Z y e. P")
				(h0Z #"sx_isNat x -> ~ x = sx_Z -> ws_pr (sx_B0 x) sx_Z e. P")
				(h00 #"sx_isNat x -> ~ x = sx_Z -> sx_isNat y -> ~ y = sx_Z -> ws_pr x y e. P -> ws_pr (sx_B0 x) (sx_B0 y) e. P")
				(h01 #"sx_isNat x -> ~ x = sx_Z -> sx_isNat y -> ws_pr x y e. P -> ws_pr (sx_B0 x) (sx_B1 y) e. P")
				(h1Z #"sx_isNat x -> ws_pr (sx_B1 x) sx_Z e. P")
				(h10 #"sx_isNat x -> sx_isNat y -> ~ y = sx_Z -> ws_pr x y e. P -> ws_pr (sx_B1 x) (sx_B0 y) e. P")
				(h11 #"sx_isNat x -> sx_isNat y -> ws_pr x y e. P -> ws_pr (sx_B1 x) (sx_B1 y) e. P"))
			#"sx_isNat X -> sx_isNat Y -> ws_pr X Y e. P"
			`(exp @ sylc sxn_i2s
				(Lsyl (!! sx_abE q v (!! sxn_qc q u)) (Lsyl (ax_mp tru
					(! sxn_natIndD (wtru) (sxn_q2 P) X x
						(La1i (ax_mp (!! ax_gen u (ax_mp (!! ax_gen y hZ) (!! get y ,get-at))) (ax_mp sx_Z_set (!! sx_abI q v (!! sxn_qc q u)))))
						(La1i @ exp @ exp ,(abI-q '(Lsyl sx_B0_set (Lsyl sx_indSet anll))
							(all-u (inner '(sylc h0Z anll anr) 'h00 'h01 '(anll anr) '(anll anr) '(Lsyl (!! sx_abE q v (!! sxn_qc q u)) anlr)))))
						(La1i @ exp ,(abI-q '(Lsyl sx_B1_set (Lsyl sx_indSet anl))
							(all-u (inner '(Lsyl h1Z anl) 'h10 'h11 '(anl) '(anl) '(Lsyl (!! sx_abE q v (!! sxn_qc q u)) anr)))))))
					anl))
				anr))))
