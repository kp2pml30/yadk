(define-library (example link choice)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) uses up at fst snd pS num ne named wits cong2)
		(only (model yair link tac) el-ex el-and el-or leaf el)
		(only (model yair link step) V inj clash)
		(prefix (only (example link exits) F) example/link/exits:)
		(prefix (only (model yair link once) F) model/yair/link/once:))
	(export F)
	(begin
		(define F (unit "example/link/choice"))
		(import-unit F example/link/exits:F)
		(import-unit F model/yair/link/once:F)
		(define Z '(xSetN pZeroNat))
		(define TAG (num 60))
		# An event with the tag of an exit is alike only itself
		(theorem F chExit ((A B class) (hA #"xSet A") (hB #"xSet B")) #"pr (linux_amd64_exitEvent A) (linux_amd64_exitEvent B) e. yl_alike -> A = B"
			(named (el `(!! xRelE a1 b1 (xSetP ,TAG hA) (xSetP ,TAG hB)) (el-ex '(a1 b1) (el-and (el-or
				(leaf (snd (inj TAG 'hA TAG 'hB `(mEqTrd (opsSym ,(fst (at 2 1))) (mEqTrd anr ,(snd (at 2 1)))))))
				(el-or
					(el-ex '(f n r s d o) (leaf (clash 60 0 (fst (at 2 1)) (fst 'anr))))
					(el-ex '(f d r s) (leaf (clash 60 1 (fst (at 2 1)) (fst 'anr)))))))))))
		(theorem F pub ma_notOnce () #"~ yl_once (yo_traces (yl_or ma_prog ac_prog)) yl_alike"
			(let ((in (λ (p) `(mpbird (Lsyl ylElL (Lsyl xEq2 anr)) ,p))))
				(named `(ax_mp
					,(uses '(e1) '(La1i ma_exits3) (uses '(e2) '(La1i ma_exits1) (wits `((z ,Z))
						`(sylc absurd (La1i ,(ne 3 1)) (Lsyl (chExit ,(num 3) ,(num 1))
							(mpbid (Lsyl ylElL ,(cong2 (fst (at 3 1)) (fst (at 3 2)))) (Lsyl onOnce (iand ,(up 3) (iand ,(in (snd (at 3 1))) ,(in (snd (at 3 2))))))))))))
					inot))))
))
