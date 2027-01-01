# What 1 call of a row leaves, as a relation that is closed under calls
#
#   lc_piece_then              2 calls one after the other write the instructions of the first in front of those of the second
#   lc_piece_none              a step that writes no octets
#   lc_piece_at                the new sites are in blocks
(define-library (backend baseline proof loop-piece)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(prefix (only (backend baseline proof loop-sizes) F) backend/baseline/proof/loop-sizes:)
		(prefix (only (backend baseline proof loop-after) F) backend/baseline/proof/loop-after:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-piece"))
		(import-unit F backend/baseline/proof/loop-sizes:F)
		(import-unit F backend/baseline/proof/loop-after:F)
		(define cat string-append)
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (pos m) (f m "pos"))
		(define (site s p l k) (cat "pair " p " (pair " l " " k ") ∈ " s))
		(define (fresh s r p l k) (cat "(" (site r p l k) " → " (site s p l k) " ∨ paLT " l " (natv Z))"))
		(define (all-fresh s r) (cat "∀ p ∀ l ∀ k " (fresh s r "p" "l" "k")))
		(define (gone m n s r) (cat "lc_gone " m " " n " A C U J Z K H B " s " " r))
		(define (less n r m s) (cat "ll_less " n " " (pos n) " " r " " m " " (pos m) " " s " H B C (natv Z)"))
		(define (front m n) (cat "yv_alike " m " " n " (pAdd A u8) (pAdd A u80)")) # `next` and the item
		(define (places m n i e) (cat "(" (front m n) " ∧ (" (pos m) " = pAdd H " i " ∧ " (pos n) " = pAdd H " e "))"))
		(define (order i e t) (cat "((pNat " i " ∧ pNat " e ") ∧ (¬ paLT " e " " i " ∧ ¬ paLT (pAdd " i " " t ") " e "))"))
		(define (puts n r i g e) (cat "lc_puts " n " " r " A H B C Z " i " " g " " e))
		(define (piece m n s r g i e t) (cat "lc_piece " m " " n " A C U J Z K H B " s " " r " " g " " i " " e " " t))
		(define (parts m n s r g i e t) (cat "((" (gone m n s r) " ∧ (" s " ⊆ " r " ∧ " (all-fresh s r) ")) ∧ " (places m n i e) ") ∧ (" (order i e t) " ∧ " (puts n r i g e) ")"))
		(def F lc_piece ((M N A C U J Z K H B S R G I E T class) (dummy p l k set)) wff (parts "M" "N" "S" "R" "G" "I" "E" "T"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_piece_is 'local '((M N A C U J Z K H B S R G I E T class) (bound p l k set)) (cat (piece "M" "N" "S" "R" "G" "I" "E" "T") " → " (parts "M" "N" "S" "R" "G" "I" "E" "T")) 'Lid)
					(lemma 'lc_piece_at 'local '((Q wff) (M N A C U J Z K H B S R G I E T class) (p l k set) (bound x y z set) (h "Q → lc_piece M N A C U J Z K H B S R G I E T")) (cat "Q → " (fresh "S" "R" "p" "l" "k"))
						(list 'a (cat "Q → ∀ x ∀ y ∀ z " (fresh "S" "R" "x" "y" "z")) '(Lsyl (Lsyl (Lsyl (Lsyl anr anr) (Lsyl anl anl)) (!! lc_piece_is x y z)) h)) '(by inst a p l k))
					(lemma 'lc_ends_ok 'local '((H I E P X class)) "P = pAdd H I ∧ X = pAdd H E → (((pNat H ∧ pNat P) ∧ pNat X ↔ (pNat H ∧ pNat (pAdd H I)) ∧ pNat (pAdd H E)) ∧ (paLT X P ↔ paLT (pAdd H E) (pAdd H I)))"
						'(iand (by congr anl anr) (by congr anr anl)))
					(lemma 'lc_orders 'local '((I E L T V W class)) "((((pNat I ∧ pNat E) ∧ (pNat L ∧ pNat T)) ∧ pNat V) ∧ ((¬ paLT E I ∧ ¬ paLT (pAdd I T) E) ∧ (¬ paLT L E ∧ ¬ paLT (pAdd E V) L))) ∧ pAdd T V = W → ¬ paLT L I ∧ ¬ paLT (pAdd I W) L"
						'(iand (by lia :cert ((1 1) (3 1))) (by lia :cert ((4 1) (0 1) (2 1)))))
					(lemma 'lc_piece_then 'local
						(list '(Q wff) '(M N O A C U J Z K H B S R X G D Y I E L T V W class) '(bound p l k x y z e v t j g q u set) '(n "Q → (pNat A ∧ pNat J) ∧ pNat H") (list 'c (cat "Q → (pNat " (f "M" "change") " ∧ pNat " (f "N" "change") ") ∧ pNat " (f "O" "change")))
							'(tn "pNat T ∧ pNat V") '(tv "pAdd T V = W") (list 'h (cat "Q → " (piece "M" "N" "S" "R" "G" "I" "E" "T"))) (list 'w (cat "Q → " (piece "N" "O" "R" "X" "D" "E" "L" "V")))
							'(fr "Q ∧ sx_isLabels l → (ab_puts Y l sx_Nil) = (list_append (ab_puts G l sx_Nil) (ab_puts D l sx_Nil))"))
						(cat "Q → " (piece "M" "O" "S" "X" "Y" "I" "L" "W"))
						(list 'h1 (cat "Q → " (parts "M" "N" "S" "R" "G" "I" "E" "T")) '(Lsyl (!! lc_piece_is p l k) h)) (list 'w1 (cat "Q → " (parts "N" "O" "R" "X" "D" "E" "L" "V")) '(Lsyl (!! lc_piece_is p l k) w))
						(list 'hg (cat "Q → " (gone "M" "N" "S" "R")) '(Lsyl (Lsyl (Lsyl anl anl) anl) h1)) (list 'wg (cat "Q → " (gone "N" "O" "R" "X")) '(Lsyl (Lsyl (Lsyl anl anl) anl) w1))
						(list 'hp (cat "Q → " (places "M" "N" "I" "E")) '(Lsyl (Lsyl anr anl) h1)) (list 'wp (cat "Q → " (places "N" "O" "E" "L")) '(Lsyl (Lsyl anr anl) w1))
						(list 'ho (cat "Q → " (order "I" "E" "T")) '(Lsyl (Lsyl anl anr) h1)) (list 'wo (cat "Q → " (order "E" "L" "V")) '(Lsyl (Lsyl anl anr) w1))
						(list 'hq (cat "Q → " (puts "N" "R" "I" "G" "E")) '(Lsyl (Lsyl anr anr) h1)) (list 'wq (cat "Q → " (puts "O" "X" "E" "D" "L")) '(Lsyl (Lsyl anr anr) w1))
						# the sites
						'(ha "Q → S ⊆ R" (Lsyl (Lsyl (Lsyl anl anr) (Lsyl anl anl)) h1)) '(wa "Q → R ⊆ X" (Lsyl (Lsyl (Lsyl anl anr) (Lsyl anl anl)) w1)) '(sa "Q → S ⊆ X" (Lsyl sub_trans (iand ha wa)))
						(list 'f1 (cat "Q → " (fresh "S" "R" "p" "l" "k")) '(!! lc_piece_at x y z h)) (list 'f2 (cat "Q → " (fresh "R" "X" "p" "l" "k")) '(!! lc_piece_at x y z w)) (list 'f3 (cat "Q → " (fresh "S" "X" "p" "l" "k")) '(by taut f1 f2))
						(list 'fa (cat "Q → " (all-fresh "S" "X")) '(!! iald p (!! iald l (!! iald k f3))))
						'(go "Q → lc_gone M O A C U J Z K H B S X" (!! lc_gone_then l v t x k g j (Lsyl anl n) c hg wg))
						# the octets
						'(le "Q → ((pNat I ∧ pNat E) ∧ (pNat L ∧ pNat H)) ∧ (¬ paLT L E ∧ ¬ paLT E I)" (by taut n ho wo)) '(a1 "pNat H → pNat E → pNat (pAdd H E)" pAddNat) '(a2 "pNat H → pNat L → pNat (pAdd H L)" pAddNat) '(up "((pNat H ∧ pNat E) ∧ pNat L) ∧ ¬ paLT L E → ¬ paLT (pAdd H L) (pAdd H E)" lc_up_same)
						(list 'po (cat "Q → " (pos "N") " = pAdd H E ∧ " (pos "O") " = pAdd H L") '(Lsyl anr wp))
						(list 'cn (cat (pos "N") " = pAdd H E ∧ " (pos "O") " = pAdd H L → ((pNat H ∧ pNat " (pos "N") ") ∧ pNat " (pos "O") " ↔ (pNat H ∧ pNat (pAdd H E)) ∧ pNat (pAdd H L)) ∧ (paLT " (pos "O") " " (pos "N") " ↔ paLT (pAdd H L) (pAdd H E))") 'lc_ends_ok)
						(list 'n1 (cat "Q → (pNat H ∧ pNat " (pos "N") ") ∧ pNat " (pos "O")) '(by taut po cn le a1 a2)) (list 'n2 (cat "Q → ¬ paLT " (pos "O") " " (pos "N")) '(by taut po cn le up))
						(list 'lw (cat "Q → " (less "O" "X" "N" "R")) '(Lsyl (Lsyl anr anr) wg)) '(ls "Q → lc_less O X N R A H B C Z" (lc_less_of n1 n2 lw))
						(list 'q1 (cat "Q → " (puts "O" "X" "I" "G" "E")) '(!! lc_puts_over e l p q ls hq)) (list 'q2 (cat "Q → " (puts "O" "X" "I" "Y" "L")) '(!! lc_puts_then e l u q x t p q1 wq fr))
						# the rest
						(list 'nx (cat "Q → " (front "M" "O")) '(yv_alike_then (Lsyl anl hp) (Lsyl anl wp)))
						'(od "((((pNat I ∧ pNat E) ∧ (pNat L ∧ pNat T)) ∧ pNat V) ∧ ((¬ paLT E I ∧ ¬ paLT (pAdd I T) E) ∧ (¬ paLT L E ∧ ¬ paLT (pAdd E V) L))) ∧ pAdd T V = W → ¬ paLT L I ∧ ¬ paLT (pAdd I W) L" lc_orders)
						(list 'ow (cat "Q → " (order "I" "L" "W")) '(by taut ho wo tn tv od))
						(list 'r0 (cat "Q → " (parts "M" "O" "S" "X" "Y" "I" "L" "W")) '(iand (iand (iand go (iand sa fa)) (iand nx (iand (Lsyl (Lsyl anl anr) hp) (Lsyl (Lsyl anr anr) wp)))) (iand ow q2)))
						(list 'r1 (cat "Q → " (piece "M" "O" "S" "X" "Y" "I" "L" "W")) 'r0) 'r1)
					# a call with the same sites
					(lemma 'lc_piece_same 'local
						(list '(Q wff) '(M N A C U J Z K H B S G I E T class) '(bound p l k set) (list 'g (cat "Q → " (gone "M" "N" "S" "S"))) (list 'pl (cat "Q → " (places "M" "N" "I" "E"))) (list 'o (cat "Q → " (order "I" "E" "T"))) (list 'u (cat "Q → " (puts "N" "S" "I" "G" "E"))))
						(cat "Q → " (piece "M" "N" "S" "S" "G" "I" "E" "T"))
						'(sa "Q → S ⊆ S" rl_refl) (list 'f3 (cat "Q → " (fresh "S" "S" "p" "l" "k")) '(by taut)) (list 'fa (cat "Q → " (all-fresh "S" "S")) '(!! iald p (!! iald l (!! iald k f3))))
						(list 'z (cat "Q → " (parts "M" "N" "S" "S" "G" "I" "E" "T")) '(iand (iand (iand g (iand sa fa)) pl) (iand o u))) (list 'zz (cat "Q → " (piece "M" "N" "S" "S" "G" "I" "E" "T")) 'z) 'zz)
					(let ((file "lc_file N A H B C Z R e l") (nil "(ab_puts sx_Nil l sx_Nil)") (has (λ (x) (cat "rl_octets empty_class e I " x " ∧ pAdd I (natv (list_len " x ")) = I"))))
						(lemma 'lc_puts_none 'local '((Q wff) (N R A H B C Z I class) (bound e l u q x t set) (n "Q → pNat I")) (cat "Q → " (puts "N" "R" "I" "sx_Nil" "I"))
							(list 'd0 (cat file " → ((x_seq e ∧ (¬ paLT (pAdd H (x_len e)) (yp_field N A blf_pos) ∧ paLT (x_addr (x_len e)) elf_codeEnd)) ∧ ((sx_isLabels l ∧ abs_lb l) ∧ ∀ u ∀ q (pair u q ∈ lc_labels l Z → paLT q elf_codeEnd))) ∧ ∃ x ∃ t ((lc_loaded e H x ∧ t = lc_labels l Z) ∧ ll_fits N H (yp_field N A blf_pos) B C (natv Z) R x t)") 'Lid)
							(list 'd (cat file " → sx_isLabels l") '(Lsyl (Lsyl anl (Lsyl anl (Lsyl anr anl))) d0)) '(s "sx_isLabels l → ws_isSet l" sx_indSet) '(zs "ws_isSet sx_Nil" sx_Nil_set) (list 'p (cat "ws_isSet l → ws_isSet sx_Nil → " nil " = sx_Nil") 'abs_oxPutsN)
							'(o "pNat I → rl_octets empty_class e I sx_Nil" rl_octets_none) '(l0 "natv (list_len sx_Nil) = mz" abg_lenNil) '(c0 "natv (list_len sx_Nil) = mz → (pAdd I (natv (list_len sx_Nil)) = I ↔ pAdd I mz = I)" (by congr)) '(i0 "pNat I → pAdd I mz = I" (by lia))
							(list 'c (cat nil " = sx_Nil → (rl_octets empty_class e I " nil " ↔ rl_octets empty_class e I sx_Nil) ∧ (pAdd I (natv (list_len " nil ")) = I ↔ pAdd I (natv (list_len sx_Nil)) = I)") 'lc_octets_as)
							(list 'w (cat "Q ∧ " file " → " (has nil)) '(by taut n d s zs p o l0 c0 i0 c)) (list 'y (cat "Q → ∀ e ∀ l (" file " → " (has nil) ")") '(!! iald e (!! iald l (exp w)))) (list 'z (cat "Q → " (puts "N" "R" "I" "sx_Nil" "I")) 'y) 'z))
					(lemma 'lc_piece_none 'local
						(list '(Q wff) '(M N A C U J Z K H B S I class) '(bound p l k e u q x t set) '(h0 "Q → pNat H ∧ pNat I") (list 'pm (cat "Q → " (pos "M") " = pAdd H I")) (list 'g (cat "Q → " (gone "M" "N" "S" "S"))) (list 'nx (cat "Q → " (front "M" "N"))) (list 'ps (cat "Q → " (pos "N") " = " (pos "M"))))
						(cat "Q → " (piece "M" "N" "S" "S" "sx_Nil" "I" "I" "mz"))
						'(ir "pNat I → ¬ paLT I I" ordIrrefl) '(z0 "pNat I → ¬ paLT (pAdd I mz) I" (by lia)) (list 'o (cat "Q → " (order "I" "I" "mz")) '(by taut h0 ir z0))
						'(!! lc_piece_same p l k g (iand nx (iand pm (mEqTrd ps pm))) o (!! lc_puts_none e l u q x t (Lsyl anr h0)))))))
		))
