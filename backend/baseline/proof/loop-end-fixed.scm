(define-library (backend baseline proof loop-end-fixed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof regs-calls) in-arena field-area)
		(prefix (only (backend baseline proof elf-finish-layout) F) backend/baseline/proof/elf-finish-layout:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-fixed"))
		(import-unit F backend/baseline/proof/elf-finish-layout:F)

		# Conjuncts of yv_run and yv_fixed counted from one
		(define (lce_fact n) (if (= n 1) 'anl `(Lsyl ,(lce_fact (- n 1)) anr)))
		(define (lce_nat n) `(yz_nat (Lsyl ,(lce_fact n) run)))
		(define (lce_get name) `(yz_get anl ,(field-area (field name) 'area 'base)))
		(define (lce_addr name) `(ys_m1_is base (La1i ,(bkM-nat (field name))) (La1i mEqId) (La1i mEqId)))
		(define (lce_zero n) `(ys_m0_is ,n (La1i mEqId)))
		(define (lce_word address i value word)
			`(yv_word_is (ys_get_as (opsSym ,address) (mEqTrd (Lsyl ,(lce_fact i) fixed) ,value)) ,word))
		(define (lce_fixed name i value) (lce_word (lce_addr name) i value (lce_get name)))

		(theorem F pub lce_bases ((L M A In Stop Blocks Count Opens Opens_end Out End Source class))
			#"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → pNat In ∧ pNat Opens"
			`(:steps
				(run #"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → yv_run A In Stop Blocks Count Opens Opens_end Out End" (Lsyl anrl anrl))
				(iand ,(lce_nat 2) ,(lce_nat 6))))
		(theorem F lce_stack ((A class)) #"pNat A → ya_off (pAdd A blf_stack) A blf_stack blf_blocks"
			`(:steps
				(n #"pNat A → pNat (pAdd A blf_stack)" (ys_nat_add Lid (La1i ,(bkM-nat (field "stack")))))
				(u #"pNat A → ¬ paLT (pAdd A blf_blocks) (pAdd A blf_stack)" (by lia))
				(yv_off n Lid ,(bkM-nat (field "stack")) ,(bkM-nat (field "blocks")) (Lsyl ordIrrefl n) u)))
		(define lce_steps
			'((base #"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → pNat A" (yz_nat anrr))
				(s #"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source" Lid)
				(area #"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → ya_area M A blc_size_arena" (Lsyl (Lsyl anr anll) (Lsyl ef_layout_of s)))
				(run #"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → yv_run A In Stop Blocks Count Opens Opens_end Out End" (Lsyl anrl anrl))
				(fixed #"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → yv_fixed M A In Stop Blocks Count Opens Opens_end Out End" (Lsyl (Lsyl anl anrr) anrl))))
		(theorem F pub lce_next_words ((L M A In Stop Blocks Count Opens Opens_end Out End Source class))
			#"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → (ya_word M (pAdd A blf_top) u8 (pAdd A blf_stack) ∧ ya_off (pAdd A blf_stack) A blf_stack blf_blocks) ∧ (ya_word M (pAdd A blf_next) u8 (yp_field M A blf_next) ∧ ya_word M A u8 Stop)"
			`(:steps ,@lce_steps
				(iand (iand ,(lce_fixed "top" 9 (lce_addr "stack")) (Lsyl lce_stack base))
					(iand ,(lce_get "next") ,(lce_word (lce_zero 'base) 1 (lce_zero (lce_nat 3)) `(yz_get anl ,(in-arena '(0 0 8 (ya_off_here base)) 'area)))))))
		(theorem F pub lce_finish_words ((L M A In Stop Blocks Count Opens Opens_end Out End Source class))
			#"yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source → ((ya_word M (pAdd A blf_body) u8 (yp_field M A blf_body) ∧ ya_word M (pAdd A blf_rank) u8 mz) ∧ (ya_word M (pAdd A blf_open) u8 (yp_field M A blf_open) ∧ ya_word M (pAdd A blf_opens) u8 Opens)) ∧ (ya_word M (pAdd A blf_blocks_seen) u8 (yp_field M A blf_blocks_seen) ∧ ya_word M (pAdd A blf_block_count) u8 Count)"
			`(:steps ,@lce_steps
				(iand (iand (iand ,(lce_get "body") ,(lce_fixed "rank" 5 '(La1i mEqId)))
						(iand ,(lce_get "open") ,(lce_fixed "opens" 18 (lce_zero (lce_nat 6)))))
					(iand ,(lce_get "blocks_seen") ,(lce_fixed "block_count" 11 (lce_zero (lce_nat 5)))))))
	))
