# The related states, and what those at an exit consist of
(define-library (backend wasm proof related)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend wasm proof hosted) F) backend/wasm/proof/hosted:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/related"))
		(import-unit F backend/wasm/proof/hosted:F)
		(define any '(La1i xSetS))

		(define (related a b) (string-append a #" = mz \/ (bwd_atJump F " a " " b #" \/ bwd_atExit F " a " " b #") \/ (bwd_atCall P F " a " " b #" \/ bwd_atGrow P F " a " " b ")"))
		(theorem F bwd_relC ((P F class) (x y a b set)) (string-append #"x = a /\ y = b -> (" (related "x" "y") " <-> " (related "a" "b") ")") (proof (by congr)))
		(theorem F bwd_relI ((P F class) (a b set) (bound x y set)) (string-append (related "a" "b") " -> a ec. abp_simTo (bwd_rel P F) b")
			`(Lsyl (bi2i ahhToAt) (!! opsUse x ,any (!! opsUse y ,any (Lsyl (!! xRelI x y xSetS xSetS) (Lsyl (!! iex x) (Lsyl (!! iex y)
				(iand (iand anlr anr) (mpbird (Lsyl bwd_relC (iand anlr anr)) ,(up 2))))))))))
		(define (to state) (string-append state " -> a ec. abp_simTo (bwd_rel P F) b"))
		(theorem F pub bwd_toEnded ((P F class) (a b set)) (to "a = mz") '(Lsyl (!! bwd_relI x y) (orld (orld Lid))))
		(theorem F pub bwd_toJump ((P F class) (a b set)) (to "bwd_atJump F a b") '(Lsyl (!! bwd_relI x y) (orld (orrd (orld Lid)))))
		(theorem F pub bwd_toExit ((P F class) (a b set)) (to "bwd_atExit F a b") '(Lsyl (!! bwd_relI x y) (orld (orrd (orrd Lid)))))
		(theorem F pub bwd_toCall ((P F class) (a b set)) (to "bwd_atCall P F a b") '(Lsyl (!! bwd_relI x y) (orrd (orld Lid))))
		(theorem F pub bwd_toGrow ((P F class) (a b set)) (to "bwd_atGrow P F a b") '(Lsyl (!! bwd_relI x y) (orrd (orrd Lid))))

		(define few "(Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))")
		(theorem F bwd_exitAt ((F class) (a b set) (bound m g e w k i r l n set))
			(string-append #"(b = yb_state m g (linux_amd64_exit e) /\ yb_at g e (yb_bv u40) w) /\ (bytes_seq k (w32_len k) /\ paLT w " few #" /\ E. i E. r "
				#"a = w32_pending (w32_importId u2 wp1_module wp1_exit) (w32_sig (bytes_one u20) mz) (bytes_one (w32_val u20 w)) mz (w32_store k (bwd_table F) mz) r \/ "
				#"E. l E. r E. n (bwd_labels r /\ a = bwd_run F k (seq_cons (w32_returnCall u4) mz) mz l r)) -> bwd_atExit F a b")
			'(Lsyl (!! iex m) (Lsyl (!! iex g) (Lsyl (!! iex e) (Lsyl (!! iex w) (!! iex k))))))
		(define tail-ins `(mEqTr bwv_iwTail (ax_mp (mEqTr (ax_mp sx_arg1Node natvEq) (ax_mp tru ,(sxb-natv 4))) congr_w32_returnCall)))
		(theorem F bwd_hangCode () "bwd_code (sx_wThen (sx_wTail (sx_B0 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd) = seq_cons (w32_returnCall u4) mz"
			`(mEqTr (ax_mp sx_isWCode_wEnd (ax_mp (ax_mp ,(sxb-isnat 4) sx_isWIns_wTail) bwd_codeThen)) (ax_mp (iani ,tail-ins bwd_codeEnd) congr_seq_cons)))
		(theorem F bwd_fewLow ((A class)) (string-append #"pNat A /\ paLT A " few " -> paLT A u100000000") (proof (by lia :cert ((0 1)))))
		(theorem F bwd_fewBits ((A class)) (string-append #"pNat A /\ paLT A " few " -> yb_bits u20 A") '(sylc w32ex_bits32 anl bwd_fewLow))
	))
