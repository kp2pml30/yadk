# `compile` up to `compile+996`, for a header of rank 2 whose program is an ELF, with J times 64 octets of input and H blocks: the checks of the header pass
(define-library (backend baseline proof headerway)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof ways) way way-steps)
		(prefix (only (backend baseline proof sums) F) backend/baseline/proof/sums:)
		(prefix (only (backend baseline proof clearblocks) F) backend/baseline/proof/clearblocks:))
	(export F header-steps header-items header-loads header-size most-parts)
	(begin
		(define F (unit "backend/baseline/proof/headerway"))
		(import-unit F backend/baseline/proof/clearblocks:F)
		(import-unit F backend/baseline/proof/sums:F)
		(theorem F blm_doesEqBit ((P L G M A B X Y Z class) (hA "xSet A") (hB "xSet B") (hX "xSet X") (hY "xSet Y") (hZ "xSet Z"))
			#"yb_at G A (yb_bv u1) X /\ yb_at G B (yb_bv u1) Y -> X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz -> obl_does P L (yb_eq A B) G M (yb_bv u1) Z"
			(of-names (list (list 'w (num 1)) '(a hA) '(b hB) '(x hX) '(y hY) '(z hZ))
				'(imp (and (yb_at G a (yb_bv w) x) (yb_at G b (yb_bv w) y)) (imp (or (and (= x y) (= z (u1))) (and (not (= x y)) (= z (mz)))) (obl_does P L (yb_eq a b) G M (yb_bv (u1)) z)))
				'obl_doesEq1))

		(define arena (offset "blc_size_arena"))
		(define header-size (offset "blc_size_head"))
		(define up (offset "blc_up"))
		(define most-parts (expt 2 42))
		(define header-items
			(list (list 'below 'Jv most-parts) (list 'below 'Hv most-parts) (list 'below 'Gv most-parts) '(word Nv) '(word Kv)
				(list 'base 'I header-size) (list 'apart 'A 0 arena 'I 0 header-size)
				'(load I 0 1) '(load I 8 Hv) '(load I 16 2) '(load I 24 0) '(load I 32 0) '(load I 40 0) '(load I 48 0) '(load I 56 0)
				'(fact (ltu Nv 64) no "~ paLT Nv u40") '(fact (shr 6 Nv) Jv "cgr_shr u40 Nv Jv")
				'(fact (sub Hv 1) Gv #"pAdd Gv u1 = Hv /\ (yb_bits u40 Hv /\ yb_bits u40 Gv)") '(fact (ltu Gv Jv) yes "paLT Gv Jv")))
		(define header-loads
			(list '(load A "records" 0) '(load A "rank" 2) (list 'load 'A "lowest" up) (list 'load 'A "ops" (- (offset "blc_op-start") up)) (list 'load 'A "final" up)
				'(load A "shift" 1) (list 'load 'A "longest" (offset "blc_most"))))
		(define (word-of name) (list 'A (field name) (+ (field name) 8)))
		(define header-way
			(list "blr_headerWay" "compile" header-items '((at A 0) (at I 0) Nv Kv) '("compile+1016" "compile+1012" "compile+1009" "compile+1006" "compile+1001" "clear-header")
				(list 'spans '(A "records" "top") (word-of "shift") (word-of "longest")) header-loads
				# the first parameter is a bit, the others are words
				(cons "blp_ok P L R bln_compile_996 m (sxd_from1 (sxd_cons (pr (yb_bv u1) u1) (cgr_w A (cgr_w I (cgr_w Nv (cgr_w Kv (cgr_w mz (cgr_w Hv (cgr_w Jv mz))))))))) b N"
					'(blp_ok P L R (bln_compile_996) m
						(sxd_from1 (sxd_cons (pr (yb_bv (u1)) (u1)) (cgr_w A (cgr_w I (cgr_w Nv (cgr_w Kv (cgr_w (mz) (cgr_w Hv (cgr_w Jv (mz)))))))))) b N))))
		(define header-steps (apply way-steps header-way))
		(define F (apply way (cons F header-way)))
))
