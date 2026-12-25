# What the instruction selection makes are instructions whose raw octets are octets (`abs_ins`): for each function that gives
# instructions its typing theorem again, by the typing prover of the export, with `abs_ins` for the type of an instruction
(define-library (backend amd64-baseline proof typed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(mm0 env)
		(only (bootstrap sx rec gen) rec-cong-add)
		(bootstrap sx export util)
		(bootstrap sx export prove)
		(bootstrap sx export export)
		(only (bootstrap sx lib context) tr)
		(only (backend object proof tac) pth)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline select) sx-bl-select)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof doesconst) F) backend/amd64-baseline/proof/doesconst:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/typed"))
		(import-unit F backend/amd64-baseline/proof/doesconst:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define (is k) `(La1i ,(sxb-isnat k)))

		# -- Octets

		(define (octet k) `(ax_mp tru (sylc abs_byteI ,(is k) (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (La1i ,(lt k 256))))))
		(theorem F abl_modrmLt ((M R B class)) #"((pNat M /\ pNat R) /\ pNat B) /\ ((paLT M (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) /\ paLT R u8) /\ paLT B u8) -> paLT (pAdd M (pAdd (pMul u8 R) B)) u100"
			(proof (by lia :cert ((0 1) (1 8) (2 1)))))
		(theorem F abl_modrmByte ((M R B class))
			#"(sx_isNat M /\ paLT (natv M) (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))) /\ (sx_isNat R /\ sx_isNat B) -> bl_modrm M R B e. abs_byte"
			(let* ((nM (pth 'anl 'anl)) (low (λ (side) `(sylc nat_lowTy ,(pth 'anr side) ,(is 3)))) (l8 `(Lsyl nat_8Ty ,(low 'anl))) (low-lt (λ (side) `(Lsyl abs_lowLt3 ,(pth 'anr side))))
					(value (tr `(sylc sxa_addV ,nM (sylc nat_addTy ,l8 ,(low 'anr)))
						`(sylc pAddEq ,same ,(tr `(sylc sxa_addV ,l8 ,(low 'anr)) `(sylc pAddEq (Lsyl abs_ox8V ,(low 'anl)) ,same))))))
				`(sylc abs_byteI (sylc nat_addTy ,nM (sylc nat_addTy ,l8 ,(low 'anr))) (mpbird (Lsyl word_ltCongL ,value)
					(Lsyl abl_modrmLt (iand (iand (iand (Lsyl natvNat ,nM) (Lsyl natvNat ,(low 'anl))) (Lsyl natvNat ,(low 'anr)))
						(iand (iand ,(pth 'anl 'anr) ,(low-lt 'anl)) ,(low-lt 'anr))))))))
		(theorem F abl_lowOLt ((L class)) #"pNat L /\ paLT L u8 -> paLT (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 u1))))))) L) u100" (proof (by lia :cert ((0 1)))))
		(theorem F abl_lowOByte ((R class)) #"sx_isNat R -> bl_low_o R e. abs_byte"
			(let ((low `(sylc nat_lowTy Lid ,(is 3))))
				`(sylc abs_byteI (sylc nat_addTy ,(is 184) ,low) (mpbird (Lsyl word_ltCongL abl_lowOp) (Lsyl abl_lowOLt (iand (Lsyl natvNat ,low) abs_lowLt3))))))

		# -- The ops but for shifts by 64 or more

		(define (num k) (if (= k 0) '(sx_Z) (list (if (odd? k) 'sx_B1 'sx_B0) (num (quotient k 2)))))
		(define (small-of x)
			(string-append "nat_lt (ws_if (sx_head " x " = sym_bShl) (sx_arg2 " x ") (sx_arg1 " x #")) (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) = sx_True"))
		(define (ops-of x) (string-append "(sx_head " x #" = sym_bShl \/ sx_head " x " = sym_bLshr -> " (small-of x) ")"))
		(def F local abl_shifts ((dummy f set)) class (string-append "{f | " (ops-of "f") "}"))
		(theorem F abl_shiftsCg ((A B class)) (string-append "A = B -> (" (ops-of "A") " <-> " (ops-of "B") ")") '(:steps (by congr)))
		(theorem F abl_shiftsE ((A class)) (string-append "A e. abl_shifts -> " (ops-of "A")) '(!! sx_abE f v abl_shiftsCg))
		(theorem F abl_shiftsSmall ((A class)) (string-append #"sx_isBOp A /\ " (small-of "A") " -> A e. abl_shifts")
			'(sylc (!! sx_abI f v abl_shiftsCg) (Lsyl sx_indSet anl) (exp (Lsyl anr anl))))
		(theorem F abl_shiftsOther ((A class)) #"sx_isBOp A /\ (~ sx_head A = sym_bShl /\ ~ sx_head A = sym_bLshr) -> A e. abl_shifts"
			`(sylc (!! sx_abI f v abl_shiftsCg) (Lsyl sx_indSet anl) (eord (Lsyl absurd ,(pth 'anr 'anl)) (Lsyl absurd ,(pth 'anr 'anr)))))
		(theorem F abl_shiftsShl ((A class)) #"(A e. abl_shifts /\ sx_head A = sym_bShl) /\ sx_isNat (sx_arg2 A) -> sx_arg2 A e. abs_byte"
			`(sylc abs_kByte anr (mpbid (Lsyl Teqeq1 (sylc nat_ltEq (Lsyl ws_ifT ,(pth 'anl 'anr)) ,same)) (Lmpd (orld ,(pth 'anl 'anr)) (Lsyl abl_shiftsE ,(pth 'anl 'anl))))))
		(theorem F abl_shiftsLshr ((A class)) #"(A e. abl_shifts /\ sx_head A = sym_bLshr) /\ sx_isNat (sx_arg1 A) -> sx_arg1 A e. abs_byte"
			`(sylc abs_kByte anr (mpbid (Lsyl Teqeq1 (sylc nat_ltEq (Lsyl ws_ifF (mtd (La1i sym_bShl_ne_bLshr) (exp ,(tr '(Lsyl Teqcom anr) `(Lsyl ,(pth 'anl 'anr) anl))))) ,same)) (Lmpd (orrd ,(pth 'anl 'anr)) (Lsyl abl_shiftsE ,(pth 'anl 'anl))))))

		# -- The prover's world with the classes `abs_ins` and `abs_byte`

		(define ins '(abs_ins))
		(define byte '(abs_byte))
		(define ops '(abl_shifts))
		(define code '(sxt_List (abs_ins)))
		(define (lit x) (cond ((equal? x '(sx_Z)) 0) ((and (pair? x) (memq (car x) '(sx_B0 sx_B1))) (let ((k (lit (cadr x)))) (and k (+ (* 2 k) (if (eq? (car x) 'sx_B1) 1 0))))) (else #f)))
		(define (with w key f) (cons (cons key (f (cdr (assq key w)))) w))
		(define (refined w)
			(let* ((w (with w 'class (λ (class) (λ (K) (if (member K (list ins byte)) (list (λ (E) (list 'wcel E K)) 'Lid 'Lid) (class K)))))))
				(with w 'intro (λ (intro)
					(λ (K E)
						(cond
							((equal? K byte) (let ((k (lit E))) (and k (< k 256) (list (octet k)))))
							((equal? K ins)
								(case (car E)
									((sx_iRaw) (list 'abs_insRaw (list 'sx_isList byte (cadr E))))
									((sx_iQuad) (list 'abs_insQuad (list 'sx_isNat (cadr E))))
									((sx_iLab) (list 'abs_insLab (list 'sx_isNat (cadr E))))
									(else #f)))
							(else (intro K E))))))))
		(define (nats w ctx es k) (seq (map (λ (e) (prove-hyp w ctx (list 'sx_isNat e))) es) k))
		(define (ok pf) (list 'ok pf))
		(define (has-head w ctx E s) (eval-wff w ctx (list 'wceq (list 'sx_head E) (list s))))
		# G -> E e. abs_byte
		(define (byte-goal w ctx E)
			(define (shifted lemma s)
				(let ((f (ctx-fact ctx (list 'wcel (cadr E) ops))) (h (has-head w ctx (cadr E) s)))
					(and f (case (car h)
						((t) (nats w ctx (list E) (λ (ps) (ok `(Lsyl ,lemma (iand (iand ,f ,(cadr h)) ,(car ps)))))))
						((u) (list 'need (cadr E)))
						(else #f)))))
			(define small (ctx-fact ctx (list 'wceq (list 'nat_lt E (num 64)) '(sx_True))))
			(case (if small 'small (and (pair? E) (car E)))
				((small) (nats w ctx (list E) (λ (ps) (ok `(sylc abs_kByte ,(car ps) ,small)))))
				((bl_modrm)
					(let ((k (lit (cadr E))))
						(and k (nats w ctx (cddr E) (λ (ps)
							(ok `(Lsyl abl_modrmByte (iand (iand ,(is k) (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (La1i ,(lt k 193)))) (iand ,@ps)))))))))
				((bl_low_o) (nats w ctx (cdr E) (λ (ps) (ok (list 'Lsyl 'abl_lowOByte (car ps))))))
				((nat_add) (and (equal? (lit (cadr E)) 184) (nats w ctx (list (cadr (caddr E))) (λ (ps) (ok (list 'Lsyl 'abl_lowOByte (car ps)))))))
				((bl_mask_m) (nats w ctx (cdr E) (λ (ps) (ok (list 'Lsyl 'abs_maskByte (car ps))))))
				((sx_arg2) (shifted 'abl_shiftsShl 'sym_bShl))
				((sx_arg1) (shifted 'abl_shiftsLshr 'sym_bLshr))
				(else #f)))
		# G -> E e. abl_shifts
		(define (ops-goal w ctx E)
			(let* ((k (list 'ws_if (list 'wceq (list 'sx_head E) '(sym_bShl)) (list 'sx_arg2 E) (list 'sx_arg1 E))) (small (ctx-fact ctx (list 'wceq (list 'nat_lt k (num 64)) '(sx_True)))) (op (prove-hyp w ctx (list 'sx_isBOp E))))
				(cond
					((not (eq? (car op) 'ok)) op)
					(small (ok `(Lsyl abl_shiftsSmall (iand ,(cadr op) ,small))))
					(else
						(let ((a (has-head w ctx E 'sym_bShl)) (b (has-head w ctx E 'sym_bLshr)))
							(if (and (eq? (car a) 'f) (eq? (car b) 'f)) (ok `(Lsyl abl_shiftsOther (iand ,(cadr op) (iand ,(cadr a) ,(cadr b))))) (list 'need E)))))))

		# -- The theorems abl_FIns, for a function bl_F; those in MORE ask for an octet or an op of `abl_shifts` too

		(define more
			`((bl_rr ,byte X1) (bl_rm ,byte X1) (bl_rc ,byte X1) (bl_alu ,byte X2) (bl_bit ,byte X1) (bl_shift ,byte X3) (bl_to ,ops X3) (bl_let ,ops X2)))
		(define (as-ins e)
			(cond ((equal? e '(sxt_Ins)) ins) ((and (pair? e) (eq? (car e) 'sx_isIns)) (list 'wcel (cadr e) ins)) ((pair? e) (map as-ins e)) (else e)))
		(define (as-lemma name info)
			(let ((m (assq name more)))
				(list (sym "a" name "Ins") (cadr info) (caddr info) (append (map as-ins (cadddr info)) (if m (list (list 'wcel (caddr m) (cadr m))) '())) code #f)))
		(define (inline name xs value K) (list name 'inline xs value K))
		(define (plain w name info value)
			(let ((r (solve w (ctx-of w (cadddr info)) (λ (ctx) (tymem w ctx value code)))))
				(if (eq? (car r) 'ok)
					(list (list 'pub (list 'theorem (car info) (map (λ (x) (reg x 'class)) (caddr info)) '() (implies (cadddr info) (class-pred code (cons name (caddr info)))))
						(curry (length (cadddr info)) (list 'Lsyl 'sx_isList_elE (cadr r)))))
					(error (string-append "typed: " (symbol->string name) ":") (cadr r)))))
		(define (renamed e from to) (cond ((eq? e from) to) ((pair? e) (cons (renamed (car e) from to) (renamed (cdr e) from to))) (else e)))
		(define (recursive no env w table tys name info)
			(let* ((rname (sym name "__rc")) (body (list-ref (env-term env (sym rname "_step")) 5)) (typ (sym rname "TyP"))
					(items (rec-typing-items no w (rec-cong-add table (list (list rname (sym rname "Eq") 'c))) tys name rname info body (rec-calls body '(wtru)))))
				(if (string? items) (error (string-append "typed: " (symbol->string name) ":") items) (renamed items typ (sym "a" typ)))))
		(define (theorems env)
			(lets ((no (λ (m) (error m "")))
					(fns order w0 table (sx-exported no env sx-bl-select "" '())) (w0 (refined w0)))
				(let loop ((order order) (tys '()) (items '()))
					(if (null? order) items
						(lets ((f (car (car order))) (name (def-name f (cdr (car order))))
								(value helpers rec _ info typed (fn-exported no env fns f (cdr (car order)) tys)))
							(cond
								((memq name '(ab_raw bl_rex)) (loop (cdr order) (cons (inline name (caddr info) value (as-ins (list-ref info 4))) typed) items))
								((or (not (equal? (list-ref info 4) '(sxt_List (sxt_Ins)))) (not (prefix? "bl_" (symbol->string name)))) (loop (cdr order) typed items))
								(else
									(lets ((info (as-lemma name info))
											(tys (append (map (λ (h) (let ((i (cdr (assq (car h) typed)))) (inline (car h) (cadr h) (caddr h) (as-ins (list-ref i (if (eq? (car i) 'inline) 3 4)))))) helpers) typed))
											(w (with-calls w0 tys
												(λ (w ctx E K) (or (and (equal? K byte) (byte-goal w ctx E)) (if (equal? K ops) (ops-goal w ctx E) (call-goal tys w ctx E K))))
												(λ (w ctx E) (typeof-of tys w ctx E)))))
										(loop (cdr order) (cons (cons name info) tys)
											(append items (if rec (recursive no env w0 table tys name info) (plain w name info value))))))))))))
		(define (shown item) (cons (if (memq (cadr (cadr item)) '(abl_opIns abl_testIns abl_endIns)) 'pub 'local) (cdr item)))
		(generate F (λ (env param) (map shown (theorems env))))))
