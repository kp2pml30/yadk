# The steps of the forms with an operand in memory, by their ModRM: the address, the next rip and the effect
(define-library (backend amd64-bootstrap proof rm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne bkM-add bkM-mul)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (backend amd64-bootstrap proof cpu) F) backend/amd64-bootstrap/proof/cpu:)
		(prefix (only (backend amd64-bootstrap proof ea) F) backend/amd64-bootstrap/proof/ea:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/rm"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-bootstrap/proof/cpu:F)
		(import-unit F backend/amd64-bootstrap/proof/ea:F)
		(define (pth steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (strs . l) (fold string-append "" l))
		# `pAdd BASE (pAdd (pMul u8 G) B)` is its value, and is not the octet O
		(define (modrm base g b)
			`(mEqTrd (Taddeq2d (mEqTrd (Lsyl Taddeq1 (La1i ,(bkM-mul 8 g))) (La1i ,(bkM-add (* 8 g) b))))
				(La1i ,(bkM-add base (+ (* 8 g) b)))))
		(define (ne-oct base g b o) `(mtd (La1i ,(bkM-ne (+ base (* 8 g) b) o)) (exp (sylc Teqtr3 ,(modrm base g b) anr))))
		# the existentials VS of a form, each `(v . kept)`, those not kept dropped
		(define (chain vs inner)
			(cond
				((null? vs) inner)
				((cdar vs) `(!! eximd ,(caar vs) ,(chain (cdr vs) inner)))
				(else `(Lcom12 (!! eex ,(caar vs) (Lcom12 ,(chain (cdr vs) inner)))))))
		(theorem F abp_eaB ((V P R I G B C A J class)) #"B = C -> (cpu_ea V P R I G B A J <-> cpu_ea V P R I G C A J)" (proof (by congr)))

		# the displacement after the ModRM at I, of 1 octet if NEAR, else of 4; the address on register REG and the next rip
		(define (disp near i) (if near
			(strs "(x_fetchAt V P (pAdd " i " u1) /\\ cpu_sx (x_codeAt V P (pAdd " i " u1)) u80 d)")
			(strs "(cpu_four V P (pAdd " i " u1) /\\ cpu_sx (cpu_d4 V P (pAdd " i " u1)) u80000000 d)")))
		(define (addr near i reg)
			(strs "(" (disp near i) " /\\ (a = a64_wrap (pAdd (x_reg R " reg ") d) /\\ N = pAdd P (pAdd (pAdd " i " u1) "
				(if near "u1" "u4") ")))"))
		(define (form-stmt octets vs near i reg rest)
			(strs octets " -> cpu_ins V P R K N S K2 -> " vs " (" (addr near i reg) " /\\ " rest ")"))

		(theorem F pub abp_rm83 ((V P R O A N class) (bound d set))
			(strs "a64_at V P u2 (Tb1 (Tb1 u20)) -> cpu_rm V P R O A N -> E. d "
				"((cpu_four V P (pAdd u2 u1) /\\ cpu_sx (cpu_d4 V P (pAdd u2 u1)) u80000000 d) /\\ "
				"(A = a64_wrap (pAdd (x_reg R cpu_rbx) d) /\\ N = pAdd P (pAdd (pAdd u2 u1) u4)))")
			`(exp (Lmpd (Lsyl anr anr) (Lcom12 (!! eex je (Lcom12 (exp
				(Lmpd (sylc abp_eaFar (iand ,(ne-oct 64 0 3 131) (Lsyl anl anl)) (Lsyl anl anr))
					(!! eximd d (exp
						(iand ,(pth '(anr anl)) (iand ,(pth '(anr anr anl)) (mEqTrd ,(pth '(anl anr anr)) (Taddeq2d ,(pth '(anr anr anr))))))))))))))))
		# INV, then the ModRM by RML in the branch: RM the path to `cpu_rm` in it, REST the rest of the conclusion
		(define (step inv rml rm rest)
			`(exp (Lmpd (sylc ,inv (Lsyl anl anl) anr) (!! eximd a (!! eximd x (exp
				(Lmpd (sylc ,rml ,(pth '(anl anl anr)) ,(pth (cons 'anr rm)))
					(!! eximd d (exp (iand anr ,rest))))))))))
		(define load-rest `(iand ,(pth '(anl anr anl anr)) ,(pth '(anl anr anr))))
		(define (quad-octets op m) (strs "(a64_at V P mz x_rexW /\\ a64_at V P u1 " op ") /\\ a64_at V P u2 " m))
		(define sub-rest "(mem_raw_loadRel K a u8 x /\\ (E. y ((x_word y /\\ a64_wrap (pAdd y x) = x_reg R x_rax) /\\ a64_arith R S x_rax y) /\\ K2 = K))")
		(define cmp-rest "(mem_raw_loadRel K a u8 x /\\ (E. f (cpu_cmpFlags f (x_reg R x_rax) x /\\ x_movEffect R S x_flags f) /\\ K2 = K))")
		(define (far83 op rest) (form-stmt (quad-octets op "(Tb1 (Tb1 u20))") "E. a E. x E. d" #f "u2" "cpu_rbx" rest))
		(theorem F pub abp_ldCell ((V P R K N S K2 class) (bound a x d set))
			(far83 "cpu_x8B" "(mem_raw_loadRel K a u8 x /\\ (x_movEffect R S x_rax x /\\ K2 = K))")
			(step 'abp_ldInv 'abp_rm83 '(anl anl) load-rest))
		(theorem F pub abp_addCell ((V P R K N S K2 class) (bound a x d set))
			(far83 "cpu_x03" "(mem_raw_loadRel K a u8 x /\\ (a64_arith R S x_rax (a64_wrap (pAdd (x_reg R x_rax) x)) /\\ K2 = K))")
			(step 'abp_addInv 'abp_rm83 '(anl anl) load-rest))
		(theorem F pub abp_stCell ((V P R K N S K2 class) (bound a x d set))
			(far83 "cpu_x89" "(mem_raw_storeRel K a u8 (x_reg R x_rax) K2 /\\ S = R)")
			(step 'abp_stInv 'abp_rm83 '(anl) (pth '(anl anr anr))))
		(theorem F pub abp_subCell ((V P R K N S K2 class) (bound a x d y set)) (far83 "cpu_x2B" sub-rest)
			(step 'abp_subInv 'abp_rm83 '(anl anl) load-rest))
		(theorem F pub abp_cmpCell ((V P R K N S K2 class) (bound a x d f set)) (far83 "cpu_x3B" cmp-rest)
			(step 'abp_cmpInv 'abp_rm83 '(anl anl) load-rest))

		# The form by OF from the octets at OF-H, its existentials VARS; the base register at BP in its body, if any of rax and
		# rbx, is BASE; at EAP its `cpu_ea` with reg G, ModRM O at AT in the octets; FIN the conclusion from the paths into the
		# body and into the address
		(define (ea-form of of-h vars bp eap g base o near at fin)
			(let* ((up (if bp '(anl) '()))
					(in2 (λ (s) (pth (append up s))))
					(ea (let ((e (in2 (cons 'anr eap)))) (if bp `(mpbird (Lsyl abp_eaB (opsSym anr)) ,e) e)))
					(at2 (in2 (append '(anl anl) at)))
					(hit `(Lmpd (sylc ,(if near 'abp_eaNear 'abp_eaFar) (iand ,(ne-oct (if near 128 64) g base o) ,at2) ,ea)
						(!! eximd d (exp ,(fin (λ (s) (pth (append '(anl) up '(anr) s))) (λ (s) (pth (cons 'anr s))))))))
					(miss (λ (b) `(sylc absurd (Lsyl abp_eaNot (iand (iand ,(ne-oct 64 g b o) ,(ne-oct 128 g b o)) ,at2)) ,ea)))
					(arm (λ (b) `(exp ,(if (= b base) hit (miss b)))))
					(body (if bp `(Lmpd ,(pth (cons 'anr bp)) (eord ,(arm 0) ,(arm 3))) hit)))
				`(exp (Lmpd (sylc ,of ,(pth of-h) anr) ,(chain vars `(exp ,body))))))
		# the address and the next rip, from `N = P + j` at NEQ in the body
		(define (ea-fin body r neq) `(iand ,(r '(anl)) (iand ,(r '(anr anl)) (mEqTrd ,(body neq) (Taddeq2d ,(r '(anr anr)))))))
		(define (stack-fin body r) `(iand ,(ea-fin body r '(anr anl anr)) ,(body '(anr anr))))
		(define (push-m o near) (ea-form 'abp_pushMOf '(anl anl) '((a . #t) (je . #f) (be . #f) (x . #t)) '(anl anr) '(anr anl anl) 6
			(modulo o 8) o near '(anr) stack-fin))
		(define (pop-m o near) (ea-form 'abp_popMOf '(anl anl) '((a . #t) (je . #f) (be . #f) (x . #t) (t . #t)) '(anl anr) '(anr anl anl) 0
			(modulo o 8) o near '(anr) stack-fin))
		(define (stack-stmt op m near reg rest) (form-stmt (strs "a64_at V P mz " op " /\\ a64_at V P u1 " m) "E. a E. x E. d" near "u1" reg rest))
		(define push-rest "(mem_raw_loadRel K a u8 x /\\ cpu_push K R x K2 S)")
		(define pop-rest "((cpu_pop K R x t /\\ x_movEffect R S cpu_rsp t) /\\ mem_raw_storeRel K a u8 x K2)")
		(define (pop-stmt m near reg)
			(form-stmt (strs "a64_at V P mz cpu_x8F /\\ a64_at V P u1 " m) "E. a E. x E. t E. d" near "u1" reg pop-rest))
		(theorem F pub abp_pushCell ((V P R K N S K2 class) (bound a x d set))
			(stack-stmt "cpu_xFF" "(Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u2))))))" #f "cpu_rbx" push-rest) (push-m #xB3 #f))
		(theorem F pub abp_pushInd ((V P R K N S K2 class) (bound a x d set))
			(stack-stmt "cpu_xFF" "(Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))" #t "x_rax" push-rest) (push-m #x70 #t))
		(theorem F pub abp_popCell ((V P R K N S K2 class) (bound a x t d set)) (pop-stmt "(Tb1 (Tb1 u20))" #f "cpu_rbx") (pop-m #x83 #f))
		(theorem F pub abp_popInd ((V P R K N S K2 class) (bound a x t d set)) (pop-stmt "u40" #t "x_rax") (pop-m #x40 #t))
		(define (mov-cl o near) (ea-form 'abp_movClOf '(anl anl) '((a . #t) (je . #f) (x . #t)) #f '(anl anr) 1 3 o near '(anr)
			(λ (body r) `(iand ,(ea-fin body r '(anr anl anl)) (iand ,(body '(anr anl anr)) ,(body '(anr anr)))))))
		(define cl-rest "(K2 = K /\\ (mem_raw_loadRel K a u1 x /\\ cpu_low8 R S x_rcx x))")
		(theorem F abp_immC ((V P I J W X class)) #"I = J -> (cpu_imm V P I W X <-> cpu_imm V P J W X)" (proof (by congr)))
		(theorem F abp_nC ((P I J W U class)) #"I = J /\ W = U -> pAdd (pAdd P I) W = pAdd (pAdd P J) U" (proof (by congr)))
		(theorem F pub abp_cmpImmCell ((V P R K N S K2 class) (bound a x y d f set))
			(strs "(a64_at V P mz x_rexW /\\ a64_at V P u1 cpu_x83) /\\ a64_at V P u2 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) -> "
				"cpu_ins V P R K N S K2 -> E. a E. x E. y E. d (((" (disp #f "u2") " /\\ a = a64_wrap (pAdd (x_reg R cpu_rbx) d)) /\\ "
				"((x_fetchAt V P (pAdd (pAdd u2 u1) u4) /\\ cpu_sx (x_codeAt V P (pAdd (pAdd u2 u1) u4)) u80 y) /\\ "
				"N = pAdd (pAdd P (pAdd (pAdd u2 u1) u4)) u1)) /\\ "
				"(mem_raw_loadRel K a u8 x /\\ (E. f (cpu_cmpFlags f x y /\\ x_movEffect R S x_flags f) /\\ K2 = K)))")
			(let* ((imm-op (λ (y) `(Lmpd ,(pth '(anr anl anl)) (Lcom12 (!! eex we (!! eex je (Lcom12 (exp ,y))))))))
					(no-add `(sylc absurd (Lsyl abp_eaNot (iand (iand ,(ne-oct 64 0 3 187) ,(ne-oct 128 0 3 187)) ,(pth '(anl anl anl anl anr))))
						,(pth '(anr anr anl anl))))
					(no-32 `(sylc absurd (La1i ,(bkM-ne 131 129))
						(sylc Teqtr3 (Lsyl anr ,(pth '(anl anl anl anl anl anl anr))) (Lsyl anr ,(pth '(anr anr))))))
					(w-eq (pth '(anl anr anl)))
					(j-eq (pth '(anr anr anr)))
					(fin `(iand
						(iand (iand ,(pth '(anr anl)) ,(pth '(anr anr anl)))
							(iand (sylc abp_imm1 ,w-eq (mpbird (Lsyl abp_immC (opsSym ,j-eq)) ,(pth '(anl anl anr anr anl anr))))
								(mEqTrd ,(pth '(anl anl anr anr anr)) (Lsyl abp_nC (iand ,j-eq ,w-eq)))))
						(iand ,(pth '(anl anl anl anr anl anr)) ,(pth '(anl anl anl anr anr)))))
					(hit-8 `(Lmpd (sylc abp_eaFar (iand ,(ne-oct 64 7 3 187) ,(pth '(anl anl anl anl anl anr))) ,(pth '(anl anr anr anl anl)))
						(!! eximd d (exp ,fin))))
					(cmp (imm-op `(Lmpd ,(pth '(anr anl anr)) (eord (exp ,hit-8) (exp ,no-32))))))
				`(exp (Lmpd (sylc abp_imm8Of (Lsyl anl anl) anr) (!! eximd a (!! eximd x (!! eximd y (exp
					(Lmpd anr (eord (exp ,(imm-op no-add)) (exp ,cmp)))))))))))
		(theorem F pub abp_movClCell ((V P R K N S K2 class) (bound a x d set))
			(stack-stmt "cpu_x8A" "(Tb1 (Tb1 (Tb0 (Tb1 u8))))" #f "cpu_rbx" cl-rest) (mov-cl #x8B #f))))
