# What an item of the source binds a name to is an instruction of the program
(define-library (backend baseline proof letops)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof terms) str)
		(prefix (only (backend baseline proof shows) F) backend/baseline/proof/shows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/letops"))
		(import-unit F backend/baseline/proof/shows:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (lift d p) (if (= d 0) p `(Lsyl ,p ,(up d))))
		(theorem F blt_isOpFor ((G H class)) "G = H -> (sx_isBOp G <-> sx_isBOp H)" (proof (by congr)))
		# P is `a \/ (b \/ (c ..`, and each of KS is in the context with its case more
		(define (either p ks) `(Lmpd ,p ,(let loop ((ks ks)) (if (null? (cdr ks)) `(exp ,(car ks)) `(eord (exp ,(car ks)) ,(loop (cdr ks)))))))
		# the op NAME from the equation at the end of WAY, with the proofs PS that its arguments are right, in the context at DEPTH
		(define (made depth name way . ps)
			`(mpbird (Lsyl blt_isOpFor ,(apply on way)) ,(fold (λ (f p) `(Lmpd ,(lift depth p) ,f)) `(La1i ,(string->symbol (str "sx_isBOp_b" name))) ps)))
		(define deep '(anr anr anr anl))
		(define pure '(anr anr anr))
		(define flat '(anr anr anl))
		(theorem F blt_noneOp ((I N B V G W class) (bound m k set)) "blt_none I N B V G W -> sx_isBOp G"
			(let ((m (on 'anl 'anl 'anl)) (k (on 'anl 'anr)))
				(named `(!! eex m (!! eex k ,(either 'anr (list (made 1 "Const" deep m k) (made 1 "Addr" deep k))))))))
		(theorem F blt_codeOp ((Y G class) (bound t set)) #"E. t (sx_isList sxt_BTy t /\ G = sx_bCode t Y) -> (sx_isNat Y -> sx_isBOp G)"
			`(!! eex t (exp (mpbird (Lsyl blt_isOpFor ,(on 'anl 'anr)) (Lmpd anr (Lmpd ,(on 'anl 'anl) (La1i sx_isBOp_bCode)))))))
		(theorem F blt_unaryOp((D I N V Y G W class) (bound m k t set)) "blt_unary D I N V Y G W -> (sx_isNat Y -> sx_isBOp G)"
			(let ((m (on 'anl 'anl 'anl 'anl)) (k (on 'anl 'anl 'anr 'anl)) (y 'anr))
				(named `(!! eex m (!! eex k (exp ,(either (on 'anl 'anr) (list
					(made 1 "Zext" deep m y) (made 1 "Trunc" deep m y) (made 1 "Shl" deep m k y) (made 1 "Lshr" pure k y) (made 1 "Ashr" deep m k y) (made 1 "Sext" deep m y) (made 1 "Word" flat y)
					`(Lmpd ,(lift 1 y) (Lsyl (!! blt_codeOp t) ,(on 'anr 'anr 'anl)))
					(made 1 "Load" deep y m) (made 1 "Mmap" flat y)))))))))
		(theorem F blt_binaryOp ((D I N Y X G W class) (bound m set)) #"blt_binary D I N Y X G W -> (sx_isNat Y /\ sx_isNat X -> sx_isBOp G)"
			(let ((m (on 'anl 'anl 'anl)) (y (on 'anr 'anl)) (x (on 'anr 'anr)) (last '(anr anr)))
				(named `(!! eex m (exp ,(either (on 'anl 'anr) (list
					(made 1 "Add" deep m y x) (made 1 "Sub" deep m y x) (made 1 "Mul" deep m y x) (made 1 "Divu" pure y x) (made 1 "Remu" pure y x)
					(either (on 'anr 'anr) (map (λ (name) (made 2 name last y x)) '("And" "Or" "Xor")))
					(either (on 'anr 'anr) (list (either (on 'anr 'anr) (map (λ (name) (made 3 name last m y x)) '("ShlBy" "LshrBy" "AshrBy" "Divs" "Rems"))) (made 2 "Lts" flat m y x)))
					(made 1 "Eq" flat y x) (made 1 "Ltu" flat y x))))))))
		(theorem F blt_ternaryOp ((I Y X U G W class)) #"blt_ternary I Y X U G W -> (((sx_isNat Y /\ sx_isNat X) /\ sx_isNat U) -> sx_isBOp G)"
			(let ((args (list (on 'anr 'anl 'anl) (on 'anr 'anl 'anr) (on 'anr 'anr))))
				`(exp ,(either (on 'anl 'anl) (map (λ (name) (apply made (append (list 1 name '(anr anr)) args))) '("Read" "Write"))))))
		# from the 3rd name on, from the 2nd on, and from the 1st on: each with the names in front of it
		(define names-3 #"E. u ((blt_isName u /\ natv u = E) /\ blt_ternary I Y X u G W)")
		(define names-2 (str #"E. x ((blt_isName x /\ natv x = C) /\ (blt_binary D I N Y x G W \/ E. u ((blt_isName u /\ natv u = E) /\ blt_ternary I Y x u G W)))"))
		(define names-1 (str #"E. y ((blt_isName y /\ natv y = B) /\ (blt_unary D I N V y G W \/ E. x ((blt_isName x /\ natv x = C) /\ "
			#"(blt_binary D I N y x G W \/ E. u ((blt_isName u /\ natv u = E) /\ blt_ternary I y x u G W)))))"))
		(define name-is (fst (on 'anl 'anl 'anl)))
		(theorem F blt_thirdOp ((I E Y X G W class) (bound u set)) (str names-3 #" -> (sx_isNat Y /\ sx_isNat X -> sx_isBOp G)")
			(named `(!! eex u (exp (Lmpd (iand anr ,name-is) (Lsyl blt_ternaryOp ,(on 'anl 'anr)))))))
		(theorem F blt_secondOp ((D I N C E Y G W class) (bound x u set)) (str names-2 " -> (sx_isNat Y -> sx_isBOp G)")
			(let ((both (lift 1 `(iand anr ,name-is))))
				(named `(!! eex x (exp ,(either (on 'anl 'anr) `((Lmpd ,both (Lsyl blt_binaryOp anr)) (Lmpd ,both (Lsyl (!! blt_thirdOp u) anr)))))))))
		(theorem F blt_firstOp ((D I N V B C E G W class) (bound y x u set)) (str names-1 " -> sx_isBOp G")
			(let ((own (lift 1 (fst (on 'anl 'anl)))))
				(named `(!! eex y ,(either 'anr `((Lmpd ,own (Lsyl blt_unaryOp anr)) (Lmpd ,own (Lsyl (!! blt_secondOp x u) anr))))))))
		(theorem F pub blt_letNat((D F X G W class) (bound i n b c d v set)) "blt_let D F X G W -> sx_isNat X"
			(named `(!! eex i (!! eex n (!! eex b (!! eex c (!! eex d (!! eex v ,(on 'anl 'anr 'anl)))))))))
		(theorem F pub blt_letIsOp((D F X G W class) (bound i n b c d v y x u set)) "blt_let D F X G W -> sx_isBOp G"
			(named `(!! eex i (!! eex n (!! eex b (!! eex c (!! eex d (!! eex v ,(either 'anr '((Lsyl blt_noneOp anr) (Lsyl (!! blt_firstOp y x u) anr)))))))))))
))
