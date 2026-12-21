(import (core file) (core main) (core word-norm)
	(prefix (only (e2e forward path) F) path:)
	(only (model amd64 mem sem) bkM-nat bkM-add bkM-mul bkM-lt))

(define F (proof-file "page.mm0"))
# The fwd path unit brings in backend/amd64/layout/sys, staged flow, and bk/exec (p4cX_puD).
(import-unit F path:F)

(def F wn_4095 () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))")

(theorem F pub wn_page_aligned
	((G wff) (X class) (bound q set) (nx #"G -> pNat X"))
	#"G -> E. q (pNat q /\ x_pageUp X = pMul u1000 q)"
	(wn-page-fact 'nx 'q 'aligned))

(theorem F pub wn_page_le ((G wff) (X class) (bound k set) (nx #"G -> pNat X"))
	#"G -> E. k (finiteNat k /\ pAdd X k = x_pageUp X)"
	(wn-page-fact 'nx 'q 'le))

(theorem F pub wn_layout_pages
	((G wff) (H X Y class) (nh #"G -> pNat H") (nx #"G -> pNat X") (ny #"G -> pNat Y"))
	#"G -> pAdd (pAdd H (x_pageUp X)) (x_pageUp Y) = pAdd H (pAdd (x_pageUp X) (x_pageUp Y))"
	(let ((h (wn-atom 'H 'nh)) (x (wn-page (wn-atom 'X 'nx) 'q)) (y (wn-page (wn-atom 'Y 'ny) 'r)))
		(wn-eq (wn-add (wn-add h x) y) (wn-add h (wn-add x y)) bkM-nat)))

(theorem F pub wn_page_4095 ((G wff)) #"G -> x_pageUp wn_4095 = u1000"
	(wn-page-round 4095 'q 'a bkM-nat bkM-add bkM-mul bkM-lt))

(theorem F pub wn_page_4096 ((G wff)) #"G -> x_pageUp u1000 = u1000"
	(wn-page-round 4096 'q 'a bkM-nat bkM-add bkM-mul bkM-lt))

(theorem F pub wn_page_4097 ((G wff)) #"G -> x_pageUp (Tb1 u800) = u2000"
	(wn-page-round 4097 'q 'a bkM-nat bkM-add bkM-mul bkM-lt))

(theorem F pub wn_page_arg
	((G wff) (H X Y class) (nh #"G -> pNat H") (nx #"G -> pNat X") (ny #"G -> pNat Y"))
	#"G -> x_pageUp (pAdd (pAdd H (pAdd X mz)) Y) = x_pageUp (pAdd H (pAdd X Y))"
	(let ((h (wn-atom 'H 'nh)) (x (wn-atom 'X 'nx)) (y (wn-atom 'Y 'ny)))
		(wn-eq (wn-page (wn-add (wn-add h (wn-add x (wn-lit 0))) y) 'q)
			(wn-page (wn-add h (wn-add x y)) 'q) bkM-nat)))

(define main (proof-main F))
