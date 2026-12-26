# The contracts of the procedures that emit an instruction or a few: `emit-constant`, `fetch`, `move`, `alu`, `narrow`
(define-library (backend baseline proof emits)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof ways) way-steps)
		(only (backend baseline proof constants) const-low const-high const-long)
		(backend baseline proof calls)
		(prefix (only (backend baseline proof constants) F) backend/baseline/proof/constants:)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:))
	(export F const-contract)
	(begin
		(define F (unit "backend/baseline/proof/emits"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/constants:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define up1 (λ (p) `(Lsyl ,p anl)))
		(define core (given-of 'core))
		(define (contract-theorem F name classes text proof) (add-theorem F name (cons (append classes '(class)) call-binders) text proof))
		# a case of a contract: what PRE says and EXTRA
		(define (with-extra pre extra) (if extra (str "(" pre #" /\ " extra ")") pre))

		# --Registers as 8 U + V
		(theorem F blr_bitLess ((H class)) #"a64_bit H -> pNat H /\ paLT H u2"
			(let ((as (λ (k) `(exp (mpbird (Lsyl (aneqd bNatCong word_ltCongL) anr) (La1i (iani ,(bkM-nat k) ,(bkM-lt k 2)))))))) `(Lmpd Lid (eord ,(as 0) ,(as 1)))))
		(theorem F blr_regLow ((R B D class)) #"(B = mz /\ pNat D) /\ R = pAdd (pMul u8 B) D -> D = R" (proof (by lia :cert ((1 -1) (0 -8)))))
		(theorem F blr_regHigh ((R B D class)) #"(B = u1 /\ pNat D) /\ R = pAdd (pMul u8 B) D -> pAdd u8 D = R" (proof (by lia :cert ((1 -1) (0 -8)))))
		(theorem F blr_notLow ((D class)) #"pNat D -> ~ paLT (pAdd u8 D) u8" (proof (by lia)))
		# the parts of the register R, from `abl_num R`
		(define (hi-bit num) (pth `(Lsyl abl_numParts ,num) 'anl 'anl))
		(define (lo-less num) (pth `(Lsyl abl_numParts ,num) 'anl 'anr))
		(define (reg-is num) `(Lsyl anr (Lsyl abl_numParts ,num)))

		# --emit-constant
		(define max32 (number-text (expt 2 32)))
		(define const-pre (str #"(abl_num Rg /\ (sx_isNat Cn /\ paLT (natv Cn) " (number-text (expt 2 64)) "))"))
		(define const-max (apply max (map (λ (w) (apply way-steps w)) (list const-low const-high const-long))))
		(define const-contract (list 'blr_const "emit-constant" 10 const-max 4))
		(define (const-text extra) (call-text "emit-constant" '("A" "(natv Rg)" "(natv Cn)") 10 "(bl_const Rg Cn X)" const-max '("A") (with-extra const-pre extra)))
		(define (const-case F name way count k extra reg-eq keyed text)
			(define num (pth 'anr 'anl 'anl))
			(define nC (pth 'anr 'anl 'anr 'anl))
			(contract-theorem F name '(Rg Cn) (const-text extra)
				(more-steps (apply way-steps way) const-max (list `(Lsyl bls_natA (Lsyl anl (Lsyl anl ,(fst core)))) `(Lsyl natvNat (Lsyl anl ,num)) `(Lsyl natvNat ,nC))
					(with-args (list #false (reg-eq num) #false)
						(emission "emit-constant" (string->symbol (str (car way) "_in")) (list-ref way 2) count 16 k 10
							(append (keyed num nC) (list (cons '(below V) (lo-less num)))) (text num nC))))))
		(define F
			(const-case F 'blr_constLow const-low 2 5 (str "(abl_hi Rg = mz /\\ paLT (natv Cn) " max32 ")")
				(λ (num) `(Lsyl blr_regLow (iand (iand ,(on 'anr 'anr 'anl) ,(fst (lo-less num))) ,(reg-is num))))
				(λ (num nC) (list (cons '(below C) `(iand (Lsyl natvNat ,nC) ,(on 'anr 'anr 'anr))) (cons '(fact (ltu V 8)) (snd (lo-less num))) (cons '(fact) (on 'anr 'anr 'anr))))
				(λ (num nC) (λ (to post) `(Lsyl blo_doConst (iand (iand ,to ,(up1 `(iand (iand ,num ,(on 'anr 'anr 'anl)) (iand ,nC ,(on 'anr 'anr 'anr))))) ,(post 1)))))))
		(define F
			(const-case F 'blr_constHigh const-high 3 6 (str "(abl_hi Rg = u1 /\\ paLT (natv Cn) " max32 ")")
				(λ (num) `(Lsyl blr_regHigh (iand (iand ,(on 'anr 'anr 'anl) ,(fst (lo-less num))) ,(reg-is num))))
				(λ (num nC) (list (cons '(below C) `(iand (Lsyl natvNat ,nC) ,(on 'anr 'anr 'anr))) (cons '(fact (ltu (lin 8 (1 V)) 8)) `(Lsyl blr_notLow ,(fst (lo-less num)))) (cons '(fact) (on 'anr 'anr 'anr))))
				(λ (num nC) (λ (to post) `(Lsyl blo_doConstHigh (iand (iand ,to ,(up1 `(iand (iand ,num ,(on 'anr 'anr 'anl)) (iand ,nC ,(on 'anr 'anr 'anr))))) (iand ,(post 1) ,(post 2))))))))
		(define F
			(const-case F 'blr_constLong const-long 3 10 (str "~ paLT (natv Cn) " max32)
				(λ (num) (sym (reg-is num)))
				(λ (num nC) (list (cons '(below U) `(Lsyl blr_bitLess ,(hi-bit num))) (cons '(word C) `(Lsyl blm_bitsOf (iand (Lsyl natvNat ,nC) ,(on 'anr 'anl 'anr 'anr)))) (cons '(fact) (on 'anr 'anr))))
				(λ (num nC) (λ (to post) `(Lsyl blo_doConstLong (iand (iand ,to ,(up1 `(iand ,num (iand ,nC ,(on 'anr 'anr))))) (iand ,(post 1) ,(post 2))))))))
		# all cases
		(define (case-of name depth extra) `(Lsyl ,name (iand (Lsyl anl ,(up depth)) (iand (Lsyl anr ,(up depth)) ,extra))))
		(define const-sets '(hM hA hB hC hO hG))
		(define F
			(contract-theorem F 'blr_const '(Rg Cn) (const-text #false)
				(let ((use (λ (name) `(!! ,name m i g j ,@const-sets))))
					`(casesd
						(exp (Lmpd ,(up1 (hi-bit (on 'anr 'anl))) (eord (exp ,(case-of (use 'blr_constLow) 2 '(iand anr anlr))) (exp ,(case-of (use 'blr_constHigh) 2 '(iand anr anlr))))))
						(exp ,(case-of (use 'blr_constLong) 1 'anr))))))
))
