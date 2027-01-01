# The instructions of an op as `lc_ran` has them, 1 list for each call, are those of `bl_op`
#
#   lc_join                    1 piece more in front of the rest
#   lc_let_code                an op that takes a register: the spill, and then `bl_to` with the freed places
#   lc_code_NAME               the op NAME, by the row of `sums`: its pieces, each with its front lemma and its type
(define-library (backend baseline proof loop-codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-emits) literal)
		(only (backend baseline proof regs-frees) by-items)
		(prefix (only (backend baseline proof loop-binary) F) backend/baseline/proof/loop-binary:)
		(prefix (only (backend baseline proof loop-does) F) backend/baseline/proof/loop-does:))
	(export F sums wide? pieces-of code-of-pieces form-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-codes"))
		(import-unit F backend/baseline/proof/loop-binary:F)
		(import-unit F backend/baseline/proof/loop-does:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (code x) (cat "sx_isList sxt_Ins " x))
		(define (app x y) (cat "(list_append " x " " y ")"))
		(define E0 "(sx_arg1 R)")
		(define Ef "(sx_arg1 (rl_freed R))")
		(define D0 "(sx_arg1 (rl_head_of R))")
		(define X0 "(sx_arg2 (rl_head_of R))")
		(define evicted (cat "(bl_evict " E0 " " D0 " " X0 ")"))
		# name, form, opcode and group of `alu`, and whether its width is that of the operands, and so without a mask
		(define sums '(("add" "Add" 3 0 #false) ("sub" "Sub" 43 5 #false) ("and" "And" 35 4 #true) ("or" "Or" 11 1 #true)))
		(define (wide? o) (list-ref o 4))
		(define (form-text o) (cat "(sx_b" (cadr o) (if (wide? o) "" " N") " Y B)"))
		# --The pieces of an op: a head, the lemma for its front, and its type, whose premises are PREMISES
		(define (pieces-of o)
			(define O (literal (list-ref o 2))) (define G (literal (list-ref o 3)))
			(define mask (list (cat "bl_mask N " D0) 'lc_front_mask 'bl_maskTy (list "sx_isNat N" (cat "sx_isNat " D0))))
			(ilist (list (cat "bl_spill " E0 " " D0 " " X0) 'lc_front_spill 'bl_spillTy (list (cat "sx_isPlaces " E0) (cat "sx_isNat " D0) (cat "sx_isNat " X0)))
				(list (cat "bl_mov " Ef " " D0 " Y") 'lc_front_mov 'bl_movTy (list (cat "sx_isPlaces " Ef) (cat "sx_isNat " D0) "sx_isNat Y"))
				(list (cat "bl_alu " Ef " " O " " G " " D0 " B") 'lc_front_alu 'bl_aluTy (list (cat "sx_isPlaces " Ef) (cat "sx_isNat " O) (cat "sx_isNat " G) (cat "sx_isNat " D0) "sx_isNat B"))
				(if (wide? o) '() (list mask))))
		(define (alone p) (cat "(" (car p) " sx_Nil)"))
		(define (rest-of ps) (if (null? ps) "sx_Nil" (cat "(" (car (car ps)) " " (rest-of (cdr ps)) ")")))
		# the lists of the first K calls, 1 behind the other
		(define (code-of-pieces ps k) (if (= k 0) "sx_Nil" (app (code-of-pieces ps (- k 1)) (alone (list-ref ps (- k 1))))))
		(define (from ps k) (if (= k 0) ps (from (cdr ps) (- k 1))))
		(define (tag s k) (sym s (number->string k)))
		# Q → X = the first K, and then the rest
		(define (chain ps)
			(define n (length ps))
			(define (v k) (rest-of (from ps k))) # behind the first k
			(define whole (v 0))
			(define (ty k) (let ((p (list-ref ps k))) (list (tag "ty" k) (cat (foldr (λ (x r) (cat x " → " r)) "" (list-ref p 3)) (code "sx_Nil") " → " (code (alone p))) (list-ref p 2))))
			(append (map ty (iota 0 1 n))
				(append (map (λ (k) (list (tag "c" k) (cat "Q → " (code (alone (list-ref ps k)))) (list 'by 'taut (tag "ty" k) 'pl 'hd 'nn 'nl 'on 'gn))) (iota 0 1 n))
					(append
						(cons (list (tag "v" (- n 1)) (cat "Q → " (code (v (- n 1)))) (tag "c" (- n 1)))
							(foldr append '()
								(map (λ (k) (let ((a (alone (list-ref ps k))) (j (v (+ k 1))) (x (v k)))
										(list (list (tag "f" k) (cat "Q → " x " = " (app a j)) (list 'Lsyl (list (cadr (list-ref ps k)) 'lc_front_none) (list 'iand (tag "c" k) (list 'Lsyl 'sx_indSet (tag "v" (+ k 1))))))
											(list (tag "ap" k) (cat (code a) " → (" (code j) " → " (code (app a j)) ")") 'lc_app) (list (tag "ca" k) (cat "Q → " (code (app a j))) (list 'by 'taut (tag "ap" k) (tag "c" k) (tag "v" (+ k 1))))
											(list (tag "v" k) (cat "Q → " (code x)) (list 'mpbird (list 'Lsyl 'sx_indCong (tag "f" k)) (tag "ca" k))))))
									(reverse (iota 0 1 (- n 1))))))
						(cons (list 'j0 (cat "Q → " whole " = " (app "sx_Nil" whole) " ∧ " (code "sx_Nil")) (list 'iand (list 'opsSym (list 'Lsyl 'abs_appNilT (list 'Lsyl 'sx_indSet 'v0))) '(La1i nl)))
							(map (λ (k) (list (tag "j" (+ k 1)) (cat "Q → " whole " = " (app (code-of-pieces ps (+ k 1)) (v (+ k 1))) " ∧ " (code (code-of-pieces ps (+ k 1))))
									(list 'Lsyl 'lc_join (list 'iand (list 'iand (list 'iand (list 'Lsyl 'anr (tag "j" k)) (tag "c" k)) (tag "v" (+ k 1))) (list 'iand (list 'Lsyl 'anl (tag "j" k)) (tag "f" k))))))
								(iota 0 1 (- n 1))))))))
		(define (code-theorem o)
			(define ps (pieces-of o))
			(define f (form-text o))
			(define second (rest-of (cdr ps)))
			(apply lemma
				(append
					(list (sym "lc_code_" (car o)) 'local
						(list '(Q wff) '(R N Y B class) '(qh "Q → ¬ sx_head (sx_arg2 R) = sym_Nil") (list 'pl (cat "Q → sx_isPlaces " E0 " ∧ sx_isPlaces " Ef)) (list 'hd (cat "Q → sx_isNat " D0 " ∧ sx_isNat " X0)) '(nn "Q → (sx_isNat N ∧ sx_isNat Y) ∧ sx_isNat B"))
						(cat "Q → bl_op R " f " = " (code-of-pieces ps (length ps)))
						(list 'nl (code "sx_Nil") 'sx_isList_Nil) (list 'on (cat "sx_isNat " (literal (list-ref o 2))) (sxb-isnat (list-ref o 2))) (list 'gn (cat "sx_isNat " (literal (list-ref o 3))) (sxb-isnat (list-ref o 3))))
					(append (chain ps)
						(list (list 'bo (cat "bl_op R " f " = bl_let R " f) (sym "abl_op" (cadr o))) (list 'bt (cat "bl_to " Ef " " D0 " " f " = " second) (sym "abl_toIs" (cadr o)))
							(list 'lt (cat "(¬ sx_head (sx_arg2 R) = sym_Nil ∧ bl_op R " f " = bl_let R " f ") ∧ bl_to " Ef " " D0 " " f " = " second " → bl_op R " f " = " (rest-of ps)) 'lc_let_code)
							(list 'mEqTrd '(Lsyl lt (iand (iand qh (La1i bo)) (La1i bt))) (list 'Lsyl 'anl (tag "j" (- (length ps) 1)))))))))
		(define (says-with b) (λ (x) (cat "(" (code b) " ∧ ws_isSet J → " (app (app x b) "J") " = " (app x (app b "J")) ")")))
		(define ass-says (says-with "B"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_app_ass_nil 'local '((B J class)) (ass-says "sx_Nil") '(s "sx_isList sxt_Ins B → ws_isSet B" sx_indSet) '(a "ws_isSet B → list_append sx_Nil B = B" abs_appNilT) '(t "ws_isSet B → ws_isSet J → ws_isSet (list_append B J)" list_appendSet)
						'(b "ws_isSet (list_append B J) → list_append sx_Nil (list_append B J) = list_append B J" abs_appNilT) '(c "list_append sx_Nil B = B → list_append (list_append sx_Nil B) J = list_append B J" (sylc list_appendEq Lid (La1i mEqId)))
						'(e "list_append (list_append sx_Nil B) J = list_append B J ∧ list_append sx_Nil (list_append B J) = list_append B J → list_append (list_append sx_Nil B) J = list_append sx_Nil (list_append B J)" (mEqTrd anl (opsSym anr))) '(by taut s a t b c e))
					(lemma 'lc_app_ass_cons 'local '((B J H R class)) (cat "(H ∈ sxt_Ins ∧ sx_isList sxt_Ins R) ∧ " (ass-says "R") " → " (ass-says "(sx_Cons H R)"))
						'(s "sx_isList sxt_Ins B → ws_isSet B" sx_indSet) '(t "ws_isSet B → ws_isSet J → ws_isSet (list_append B J)" list_appendSet) '(l "sx_isList sxt_Ins R → (sx_isList sxt_Ins B → sx_isList sxt_Ins (list_append R B))" lc_app)
						'(a1 "(H ∈ sxt_Ins ∧ sx_isList sxt_Ins R) ∧ ws_isSet B → list_append (sx_Cons H R) B = sx_Cons H (list_append R B)" lc_cons_append) '(a2 "(H ∈ sxt_Ins ∧ sx_isList sxt_Ins (list_append R B)) ∧ ws_isSet J → list_append (sx_Cons H (list_append R B)) J = sx_Cons H (list_append (list_append R B) J)" lc_cons_append)
						'(a3 "(H ∈ sxt_Ins ∧ sx_isList sxt_Ins R) ∧ ws_isSet (list_append B J) → list_append (sx_Cons H R) (list_append B J) = sx_Cons H (list_append R (list_append B J))" lc_cons_append)
						'(c1 "list_append (sx_Cons H R) B = sx_Cons H (list_append R B) → list_append (list_append (sx_Cons H R) B) J = list_append (sx_Cons H (list_append R B)) J" (sylc list_appendEq Lid (La1i mEqId)))
						'(c2 "list_append (list_append R B) J = list_append R (list_append B J) → sx_Cons H (list_append (list_append R B) J) = sx_Cons H (list_append R (list_append B J))" (by congr))
						'(e "((list_append (list_append (sx_Cons H R) B) J = list_append (sx_Cons H (list_append R B)) J ∧ list_append (sx_Cons H (list_append R B)) J = sx_Cons H (list_append (list_append R B) J)) ∧ sx_Cons H (list_append (list_append R B) J) = sx_Cons H (list_append R (list_append B J))) ∧ list_append (sx_Cons H R) (list_append B J) = sx_Cons H (list_append R (list_append B J)) → list_append (list_append (sx_Cons H R) B) J = list_append (sx_Cons H R) (list_append B J)"
							(mEqTrd (Lsyl (Lsyl anl anl) anl) (mEqTrd (Lsyl (Lsyl anr anl) anl) (mEqTrd (Lsyl anr anl) (opsSym anr)))))
						'(by taut s t l a1 a2 a3 c1 c2 e)))))
		(define F (by-items F "sxt_Ins" 'lc_app_ass '(V J) (says-with "V")))
		(define F
			(add-decls F
				(append
					(list
						(lemma 'lc_join 'local '((X G A V J class)) (cat "((" (code "G") " ∧ " (code "A") ") ∧ " (code "J") ") ∧ (X = list_append G V ∧ V = list_append A J) → X = list_append (list_append G A) J ∧ " (code "(list_append G A)"))
							'(s "sx_isList sxt_Ins J → ws_isSet J" sx_indSet) '(a "sx_isList sxt_Ins G → (sx_isList sxt_Ins A ∧ ws_isSet J → list_append (list_append G A) J = list_append G (list_append A J))" lc_app_ass) '(l "sx_isList sxt_Ins G → (sx_isList sxt_Ins A → sx_isList sxt_Ins (list_append G A))" lc_app)
							'(c "V = list_append A J → list_append G V = list_append G (list_append A J)" (sylc list_appendEq (La1i mEqId) Lid))
							'(e "(X = list_append G V ∧ list_append G V = list_append G (list_append A J)) ∧ list_append (list_append G A) J = list_append G (list_append A J) → X = list_append (list_append G A) J" (mEqTrd (Lsyl anl anl) (mEqTrd (Lsyl anr anl) (opsSym anr)))) '(by taut s a l c e))
						(let* ((whole (λ (x) (cat "(bl_spill " E0 " " D0 " " X0 " " x ")"))) (to (cat "(bl_to " evicted " " D0 " F)")) (to2 (cat "bl_to " Ef " " D0 " F")))
							(lemma 'lc_let_code 'local '((R F T class)) (cat "(¬ sx_head (sx_arg2 R) = sym_Nil ∧ bl_op R F = bl_let R F) ∧ " to2 " = T → bl_op R F = " (whole "T"))
								(list 'u (cat "¬ sx_head (sx_arg2 R) = sym_Nil → ws_if (sx_head (sx_arg2 R) = sym_Nil) sx_Nil " (whole to) " = " (whole to)) 'ws_ifF) (list 'u2 (cat "¬ sx_head (sx_arg2 R) = sym_Nil → bl_let R F = " (whole to)) 'u)
								(list 'e0 (cat "sx_arg1 (sx_regs " evicted " (sx_arg2 R)) = " evicted) 'sx_arg1Node) (list 'e1 (cat Ef " = " evicted) 'e0) (list 't (cat to " = " to2) '(ax_mp mEqId (ax_mp mEqId (ax_mp (ax_mp e1 Teqcom) bl_toEq))))
								(list 's (cat to2 " = T → " (whole to) " = " (whole "T")) '(Lsyl (ax_mp mEqId (ax_mp mEqId (ax_mp mEqId bl_spillEq))) (mEqTrd (La1i t) Lid)))
								(list 'g (cat "(bl_op R F = bl_let R F ∧ bl_let R F = " (whole to) ") ∧ " (whole to) " = " (whole "T") " → bl_op R F = " (whole "T")) '(mEqTrd (Lsyl anl anl) (mEqTrd (Lsyl anr anl) anr))) '(by taut u2 s g))))
					(map code-theorem sums))))
		))
