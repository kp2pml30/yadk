# The ops whose result always comes to a register: where the bottom does its step, the code of the op does it too
(define-library (backend amd64-baseline proof letops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth up)
		(only (bootstrap sx lib context) tr mp*)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:)
		(prefix (only (backend amd64-baseline proof divop) F) backend/amd64-baseline/proof/divop:)
		(prefix (only (backend amd64-baseline proof invop) F) backend/amd64-baseline/proof/invop:))
	(export F op-proof has-of has clear next both nat-at op-at fits-at now-at cont-at bv word-type g in-code step)
	(begin
		(define F (unit "backend/amd64-baseline/proof/letops"))
		(import-unit F backend/amd64-baseline/proof/opstate:F)
		(import-unit F backend/amd64-baseline/proof/divop:F)
		(import-unit F backend/amd64-baseline/proof/invop:F)
		(define same '(La1i mEqId))
		# apart, as a theorem has at most 55 bound variables
		(define F (congr-lemmas F '((yb_op 8 #t) (sxd_op 1 #f))))

		(def F abl_atStep ((N X V E Ls T S A Z D H M F R K P L W O J class)) wff
			(string-append #"abl_atOp N V Ls S A Z D H M F R K /\ "
				#"(yb_op P L (sxd_op F) H M W O J /\ abl_cont N X V E Ls T (sx_arg1 (bl_after S A F)) (yb_set H (natv A) W) O)"))
		(theorem F abl_opOf ((P L F Q H M W O J class)) #"F = Q -> (yb_op P L F H M W O J <-> yb_op P L Q H M W O J)" '(:steps (by congr)))
		(theorem F abl_bitsOf ((A B X class)) #"A = B -> (yb_bits A X <-> yb_bits B X)" '(:steps (by congr)))
		(theorem F abl_remOf ((A B X U class)) #"A = B -> (paRem X (pow2 A) U <-> paRem X (pow2 B) U)" '(:steps (by congr)))
		(theorem F abl_flagWord ((p q wff) (U class)) #"p /\ U = u1 \/ q /\ U = mz -> x_word U"
			(let ((word (λ (k) `(mpbird (Lsyl abl_wordIs anr) (La1i (iani ,(nat k) ,(lt k (expt 2 64))))))))
				`(eori ,(word 1) ,(word 0))))

		# -- The parts of a proof in the context G, which is TYPES /\ `abl_atStep`, behind the proof D that gets there

		(define (nat-at d . path) `(Lsyl natvNat (Lsyl ,(apply pth (cons 'anl path)) ,d)))
		(define both `(iand ,(nat-at 'Lid 'anl) ,(nat-at 'Lid 'anr)))
		(define (op-at d)`(Lsyl ,(pth 'anr 'anl) ,d))
		(define (now-at d) (pth (op-at d) 'anl))
		(define (fits-at d) (pth (op-at d) 'anr 'anr))
		(define (cont-at d) `(Lsyl ,(pth 'anr 'anr 'anr) ,d))
		# the op's step by INVERT, whose op is by DECODE that of numbers, NATS: for the EXS the value is as VALUE proves, and
		# INNER are bound inside
		(define (op-proof invert decode exs nats value main . inner)
			(let ((inv `(Lsyl (!! ,invert ,@(append exs inner)) (iand ,nats (mpbid (Lsyl abl_opOf (La1i ,decode)) ,(pth 'anr 'anr 'anl))))))
				`(Lmpd ,(snd inv) ,(foldr (λ (x p) `(!! opsElim ,x ,p))
					`(exp ,(main `(Lsyl abl_contTo (iand ,(cont-at 'anl) (iand (iand ,value (Lsyl ,(pth inv 'anl 'anl) anl)) ,same))))) exs))))
		# what is known where the code of the op begins, in the context (G /\ BODY) /\ (`abl_ready` /\ _)
		(define clear `(Lsyl abl_readyClear ,(pth 'anr 'anl)))
		(define rax (pth 'anr 'anl 'anr 'anr 'anr))
		(define (has-of set type at) `(Lsyl abl_readyHas (iand ,(pth 'anr 'anl) (iand (iand ,type (iand (La1i ,set) (La1i xSetS))) (Lsyl ,at (Lsyl anr anl))))))
		(define (has type at) (has-of '(xSetP (xSetN pZeroNat) xSetS) type at))
		(define word-type `(xSetP (xSetN pZeroNat) (xSetN ,(nat 64))))
		(define (in-code p) `(Lsyl ,p anl))
		(define next `(Lsyl (!! abl_inRegAt v) (iand ,(pth 'anl 'anr 'anr) anr)))
		(define (g . path) `(Lsyl ,(apply pth (cons 'anl path)) (Lsyl anl anl)))
		(define (bv size) `(La1i (xSetP (xSetN pZeroNat) ,size)))
		(define (step op after type word cont code)
			`(!! abl_letStep v m (La1i ,op) (La1i ,after) ,(now-at 'anl) (iand ,type ,word) ,cont ,code))

		# the width of the first operand is that of the op
		(define (alu-proof invert decode fop op after to)
			(op-proof invert decode '(w a b s) `(iand ,(nat-at 'Lid 'anr 'anl) ,(nat-at 'Lid 'anr 'anr)) (pth 'anr 'anl) (λ (cont)
				(let* ((nI (pth 'anl 'anl 'anl)) (nY (pth 'anl 'anl 'anr 'anl)) (binds (pth (op-at 'anl) 'anr 'anl))
						(as (fst (mp* 'abs_boolT (mp* 'ab_asTy nI (fst binds) nY) (tr `(opsSym (La1i ,fop)) (fits-at 'anl)))))
						(width `(Lsyl abl_widthIs (iand (iand (iand ,nI ,nY) ,binds) (iand ,as ,(pth 'anr 'anr 'anl 'anr 'anl)))))
						(bits (pth 'anr 'anr 'anl 'anl)))
					(step op after (bv 'xSetS) `(Lsyl (!! abl_bitsWord d) ,bits) cont
						`(!! ,to v (iand (iand ,clear (iand ,(has (g 'anr 'anl) (pth 'anr 'anl 'anr 'anl)) ,(has (g 'anr 'anr) (pth 'anr 'anl 'anr 'anr))))
								(iand ,(g 'anr 'anr) (iand ,(g 'anl) ,(in-code `(mpbid (Lsyl abl_bitsOf ,width) ,bits)))))
							,(in-code `(mpbid (Lsyl abl_remOf ,width) ,(pth 'anr 'anr 'anr))) ,next))))))
		(theorem F pub abl_letAdd ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set))
			#"(sx_isNat I /\ (sx_isNat Y /\ sx_isNat C)) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bAdd I Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bAdd I Y C)) r k"
			(alu-proof 'abl_invAdd 'sxd_opAdd 'abs_fopAdd 'abl_opAdd 'abl_afterAdd 'abl_toAdd))
		(theorem F pub abl_letSub ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set))
			#"(sx_isNat I /\ (sx_isNat Y /\ sx_isNat C)) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bSub I Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bSub I Y C)) r k"
			(alu-proof 'abl_invSub 'sxd_opSub 'abs_fopSub 'abl_opSub 'abl_afterSub 'abl_toSub))
		(theorem F pub abl_letMul ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set))
			#"(sx_isNat I /\ (sx_isNat Y /\ sx_isNat C)) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bMul I Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bMul I Y C)) r k"
			(alu-proof 'abl_invMul 'sxd_opMul 'abs_fopMul 'abl_opMul 'abl_afterMul 'abl_toMul))
		(define (divide-proof invert decode op after to)
			(op-proof invert decode '(w a b s) both (pth 'anr 'anl) (λ (cont)
				(let ((word `(Lsyl (!! abl_bitsWord d) ,(pth 'anr 'anr 'anl 'anl))))
					(step op after (bv 'xSetS) word cont
						`(!! ,to v (iand (iand ,clear (iand ,(has (g 'anl) (pth 'anr 'anl 'anr 'anl)) ,(has (g 'anr) (pth 'anr 'anl 'anr 'anr)))) (iand ,(g 'anl) ,(in-code word)))
							,(in-code (pth 'anr 'anr 'anr)) ,next))))))
		(theorem F pub abl_letDivu ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set))
			#"(sx_isNat Y /\ sx_isNat C) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bDivu Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bDivu Y C)) r k"
			(divide-proof 'abl_invDivu 'sxd_opDivu 'abl_opDivu 'abl_afterDivu 'abl_toDivu))
		(theorem F pub abl_letRemu ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set))
			#"(sx_isNat Y /\ sx_isNat C) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bRemu Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bRemu Y C)) r k"
			(divide-proof 'abl_invRemu 'sxd_opRemu 'abl_opRemu 'abl_afterRemu 'abl_toRemu))
		(define (compare-proof invert decode op after to)
			(op-proof invert decode '(w a b s) both (pth 'anr 'anl) (λ (cont)
				(step op after (bv `(xSetN ,(nat 1))) `(Lsyl abl_flagWord ,(pth 'anr 'anr 'anr)) cont
					`(!! ,to v (iand (iand ,clear (iand ,(has (g 'anl) (pth 'anr 'anl 'anl)) ,(has (g 'anr) (pth 'anr 'anl 'anr)))) ,rax)
						,(in-code (pth 'anr 'anr 'anr)) ,next)))))
		(theorem F pub abl_letEq ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set))
			#"(sx_isNat Y /\ sx_isNat C) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bEq Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bEq Y C)) r k"
			(compare-proof 'abl_invEq 'sxd_opEq 'abl_opEq 'abl_afterEq 'abl_toEq))
		(theorem F pub abl_letLtu ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set))
			#"(sx_isNat Y /\ sx_isNat C) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bLtu Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bLtu Y C)) r k"
			(compare-proof 'abl_invLtu 'sxd_opLtu 'abl_opLtu 'abl_afterLtu 'abl_toLtu))
		(theorem F pub abl_letTrunc ((N X V E Ls T S A Z D H M P L W O J I Y class) (r k set))
			#"(sx_isNat I /\ sx_isNat Y) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bTrunc I Y) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bTrunc I Y)) r k"
			(op-proof 'abl_invTrunc 'sxd_opTrunc '(w a s) both (pth 'anr 'anl) (λ (cont)
				(let ((bits (pth 'anr 'anr 'anl 'anl)))
					(step 'abl_opTrunc 'abl_afterTrunc (bv 'sxd_natvSet) `(Lsyl (!! abl_bitsWord d) ,bits) cont
						`(!! abl_toTrunc v (iand (iand ,clear ,(has (g 'anr) (pth 'anr 'anl 'anr))) (iand ,(g 'anl) ,(in-code bits)))
							,(in-code (pth 'anr 'anr 'anr 'anr)) ,next))))))
		(theorem F pub abl_letLoad ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set))
			#"(sx_isNat Y /\ sx_isNat C) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bLoad Y C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bLoad Y C)) r k"
			(op-proof 'abl_invLoad 'sxd_opLoad '(a s) both (pth 'anr 'anr) (λ (cont)
				(let* ((nC (pth 'anl 'anl 'anr)) (octets (mp* 'abs_octetsT nC (fst (mp* 'abs_boolT `(Lsyl ab_octetsTy ,nC) (tr '(opsSym (La1i abs_fopLoad)) (fits-at 'anl))))))
						(load (pth 'anr 'anl 'anr)))
					(step 'abl_opLoad 'abl_afterLoad `(Lsyl (!! abpD_prSetS c d e) (iand (La1i (xSetN pZeroNat)) (Lsyl abpD_natSet (sylc pMulNat (La1i ,(nat 8)) (Lsyl natvNat ,nC)))))
						`(Lsyl (!! abl_bitsWord d) ,(pth load 'anr 'anl)) cont
						`(!! abl_toLoad v (iand (iand ,clear ,(has-of word-type (g 'anl) (pth 'anl 'anl))) ,(in-code octets))
							(iand ,(pth 'anr 'anl 'anr 'anr 'anl 'anr) ,(in-code load)) ,next))))))
))
