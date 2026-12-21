# The exported slot lists of the image (`c_bk_ltCode` ..) decoded by an element decoder `Ed` are the old slot
# relations, given each distinct element's typing and its decoded value (premises, the byte writers' bridges)
(define-library (bootstrap sx-compiler bridge codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler bridge slots) F) bootstrap/sx-compiler/bridge/slots:)
		(prefix (only (bootstrap sx-compiler export bk image) F) bootstrap/sx-compiler/export/bk/image:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/codes"))
		(import-unit F bootstrap/sx-compiler/bridge/slots:F)
		(import-unit F bootstrap/sx-compiler/export/bk/image:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (iota0 n) (let loop ((k (- n 1)) (out '())) (if (< k 0) out (loop (- k 1) (cons k out)))))
		(define (index x l) (let loop ((l l) (k 0)) (if (equal? (car l) x) k (loop (cdr l) (+ k 1)))))
		(define (dedup l) (reverse (fold (λ (acc x) (if (member x acc) acc (cons x acc))) '() l)))
		(theorem F sxbs_setEq ((A B class)) #"A = B -> ws_isSet A -> ws_isSet B"
			'(exp @ Lmpd anr @ !! eximd a @ exp @ mEqTrd anr (Lsyl anl anl)))
		# (statement . proof): for the chain `vs` of SX elements (strings) whose decoded values are `as`, the slot lemma
		# `slot` read through `sxb_irl Ed` of `sx` (an exported def unfolding to the chain); premises the distinct
		# elements' `V e. T`, then their `sxb_ap Ed V = A`, under binders `(T Ed class) (bound i y z b a c d set) (hE ..)`
		(define (codes vs as sx slot rel)
			(lets ((ds (dedup vs)) (m (length ds)) (n (length vs)) (p (* 2 m))
					(old (λ (v) (list-ref as (index v vs))))
					(pr (λ (i) (Ll (append (if (= i 0) (rep 'anl (- p 1)) (cons 'anr (rep 'anl (- p 1 i)))) '(Lid)))))
					(ty (λ (k) (pr (index (list-ref vs k) ds))))
					(eqp (λ (k) (pr (+ m (index (list-ref vs k) ds)))))
					(irlc '(!! sxb_irlCons i y z b a c d hE)))
				(define (isl k) (if (= k n) '(La1i sx_isList_Nil) `(sylc sx_isList_Cons ,(ty k) ,(isl (+ k 1)))))
				(define (eq k)
					(if (= k n) '(La1i sxb_irlNil)
						`(mEqTrd (sylc ,irlc ,(ty k) ,(isl (+ k 1))) (sylc ir_pairEq ,(eqp k) ,(eq (+ k 1))))))
				(define (st k) `(sylc sxbs_setEq ,(eqp k) (Lsyl (sxb_apSet1T hE) ,(ty k))))
				(define (exps k x) (if (= k 0) x `(exp ,(exps (- k 1) x))))
				(cons
					(string-append
						(string-concatenate (map (λ (v) (string-append "(" v ") e. T -> ")) ds))
						(string-concatenate (map (λ (v) (string-append "sxb_ap Ed (" v ") = " (old v) " -> ")) ds))
						"(bk_nth (sxb_irl Ed (" sx ")) Q E <-> " rel ")")
					(exps (- p 1)
						`(bitrd (Lsyl sxb_nthEq ,(eq 0))
							,(fold (λ (acc s) `(Lmpd ,s ,acc)) `(La1i ,slot) (map st (iota0 n))))))))
		(define ucode
			(codes '("c_bk_eLd (c_p4c_ureg X1) X2" "c_p4c_uop X1" "c_bk_eSt (c_p4c_ureg X1) X3")
				'("bk_eLd (p4c_ureg F) X" "p4c_uop F" "bk_eSt (p4c_ureg F) Z")
				"c_p4c_ucode X1 X2 X3" 'sxbs_ucode "p4c_ucode F X Z Q E"))
		(theorem F pub sxbs_ucodeL ((F X Z X1 X2 X3 Q E T Ed class) (bound i y z b a c d set)
				(hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			(car ucode) (cdr ucode))
		(define ltCode
			(lets ((ld1 "c_bk_eLd c_x_rcx X1") (sub "c_bk_eSub c_x_rax c_x_rcx") (shr "c_bk_eShr c_bk_sh63")
					(ld1o "bk_eLd x_rcx X") (subo "bk_eSub x_rax x_rcx") (shro "bk_eShr bk_sh63"))
				(codes
					(list ld1 "c_bk_eLd c_x_rax X2" sub shr "c_bk_eMovR c_x_rcx c_x_rdx" "c_bk_eMovR c_x_rax c_x_rcx" shr
						"c_bk_eMovR c_x_rcx c_x_rax" ld1 shr sub "c_bk_eJrcxz (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))"
						"c_bk_eMovR c_x_rax c_x_rdx" "c_bk_eSt c_x_rdx X3")
					(list ld1o "bk_eLd x_rax Y" subo shro "bk_eMovR x_rcx x_rdx" "bk_eMovR x_rax x_rcx" shro
						"bk_eMovR x_rcx x_rax" ld1o shro subo "bk_eJrcxz (Tb0 (Tb1 u4))" "bk_eMovR x_rax x_rdx" "bk_eSt x_rdx Z")
					"c_bk_ltCode X1 X2 X3" 'sxbs_ltCode "bk_ltCode X Y Z Q E")))
		(theorem F pub sxbs_ltCodeL ((X Y Z X1 X2 X3 Q E T Ed class) (bound i y z b a c d set)
				(hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			(car ltCode) (cdr ltCode))
		(define mcode
			(lets ((ldy "c_bk_eLd c_x_rcx (c_p4c_xa X1 X3 X5)") (ldyo "bk_eLd x_rcx (p4c_xa L N Y)"))
				(codes
					(list ldy "c_bk_eShr (c_bk_dk (c_p4_old X2))" "c_bk_eJrcxz (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))"
						"c_bk_eMovI c_x_rcx sx_Z" "c_bk_eJmp" ldy "c_bk_eLd c_x_rdx (c_p4c_xa X1 X3 X4)")
					(list ldyo "bk_eShr (bk_dk (p4_old D))" "bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))" "bk_eMovI x_rcx mz" "bk_eJmp"
						ldyo "bk_eLd x_rdx (p4c_xa L N X)")
					"c_p4c_mcode X1 X2 X3 X4 X5" 'sxbs_mcode "p4c_mcode L D N X Y Q E")))
		(theorem F pub sxbs_mcodeL ((L D N X Y X1 X2 X3 X4 X5 Q E T Ed class) (bound i y z b a c d set)
				(hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			(car mcode) (cdr mcode))
		(define gcode
			(lets ((ld "c_bk_eLd c_x_rcx X2") (shr "c_bk_eShr c_bk_sh63") (jz "c_bk_eJrcxz (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))")
					(mz "c_bk_eMovI c_x_rcx sx_Z") (sub "c_bk_eSub c_x_rax c_x_rcx")
					(ldo "bk_eLd x_rcx Y") (shro "bk_eShr bk_sh63") (jzo "bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))")
					(mzo "bk_eMovI x_rcx mz") (subo "bk_eSub x_rax x_rcx"))
				(codes
					(list ld shr jz mz "c_bk_eJmp" ld "c_bk_eMovI c_x_rax X3" sub shr "c_bk_eMovI c_x_rax (sx_B1 sx_Z)" sub jz mz
						"c_bk_eJmp" "c_bk_eLd c_x_rdx X1" ld)
					(list ldo shro jzo mzo "bk_eJmp" ldo "bk_eMovI x_rax Z" subo shro "bk_eMovI x_rax u1" subo jzo mzo "bk_eJmp"
						"bk_eLd x_rdx X" ldo)
					"c_p4c_gcode X1 X2 X3" 'sxbs_gcode "p4c_gcode X Y Z Q E")))
		(theorem F pub sxbs_gcodeL ((X Y Z X1 X2 X3 Q E T Ed class) (bound i y z b a c d set)
				(hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			(car gcode) (cdr gcode))))
