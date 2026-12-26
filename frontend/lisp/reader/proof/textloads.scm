# The octets of the text as loads of 1 octet
(define-library (frontend lisp reader proof textloads)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le)
		(only (frontend lisp reader proof lifts) lifted)
		(prefix (only (frontend lisp reader proof fills) F) frontend/lisp/reader/proof/fills:)
		(prefix (only (frontend lisp reader proof copydown) F) frontend/lisp/reader/proof/copydown:)
		(prefix (only (frontend lisp reader proof kept) F) frontend/lisp/reader/proof/kept:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/textloads"))
		(import-unit F frontend/lisp/reader/proof/fills:F)
		(import-unit F frontend/lisp/reader/proof/copydown:F)
		(import-unit F frontend/lisp/reader/proof/kept:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))

		# -- An octet that can be read has a value
		(theorem F lrcOctetWord ((s set) (bound x t y b n m u i k c set)) #"bytes_seq s (ms mz) -> E. x ((finiteNat x /\ paLT x u100) /\ s = mem_raw_le (ms mz) x)"
			`(!! obl_wordStep x t y b n m u pZeroNat ,(bkM-nat 1) ,(bkM-mul 256 1) (!! obl_wordNone y i k c)))
		(theorem F lrc_octetHas ((M Q class) (bound x s t y b n m u i k c set)) "mem_raw_readable M Q u1 -> E. x mem_raw_loadRel M Q u1 x"
			`(Lmpd (Lsyl (!! seq_materialize s) (bi1i seq_bytes)) (!! opsElim s (exp (Lmpd (Lsyl (!! lrcOctetWord x t y b n m u i k c) (mpbird (Lsyl obl_seqC (iand anr (La1i obl_oneIs))) anl)) (!! eximd x (exp
				(iand (iand (La1i (ax_mp mEqId orl)) ,(on 'anl 'anl))
					(iand
						(mpbird ,(congr 'congr_yb_bits `(La1i ,(bkM-mul 8 1)) same) (iand (La1i (iani (iani ,(bkM-nat 8) ,(bkM-lt 0 8)) ,(le 8 64)))
							(iand (Lsyl indNatCv ,(on 'anr 'anl 'anl)) (mpbird (La1i (ordLtCongR blm_pow8)) ,(on 'anr 'anl 'anr)))))
						(mEqTrd (opsSym ,(on 'anl 'anr)) (mEqTrd ,(on 'anr 'anr) (Lsyl obl_leLen (La1i obl_oneIs)))))))))))))

		# -- The octet C at the index I of the text, which is at X
		(theorem F lrcLoadIs ((M A class) (x c set) (bound q k set)) #"(mem_raw_loadRel M A u1 x /\ pNat A) /\ (q = A /\ bytes_at M q c) -> x = c"
			`(!! opsUseZero k (opsSym (Lsyl anr (Lsyl (bi1i bytes_oneAt) (mpbid (Lsyl bkM_atCongM (Lsyl sknLe1 (Lsyl (iand (Lsyl lit_fin anl) anr) (Lsyl blm_octetBelow ,(on 'anl 'anl 'anl)))))
				(mpbid (Lsyl bkM_atCongM ,(on 'anl 'anl 'anl 'anr 'anr)) (mpbird (Lsyl bytes_sliceIndex (mEqTrd ,(congr 'congr_pAdd same '(Lsyl mZeroBridge anr)) (mEqTrd (opsSym (Lsyl lrcAtPlus0 ,(on 'anl 'anl 'anr))) (opsSym ,(on 'anl 'anr 'anl)))))
					(iand (Lsyl lrcZeroIndex (Lsyl mZeroBridge anr)) ,(on 'anl 'anr 'anr))))))))))
		(theorem F lrcTextAt ((M X Q T class) (bound i c b set)) #"(lrc_octets M X Q T /\ pr i c e. T) /\ b = pAdd X i -> (pNat i /\ paLT i Q) /\ bytes_at M b c"
			`(Lmpd (iand ,(on 'anl 'anr) anr) (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal i) ,(on 'anl 'anl))))))
		(theorem F lrcTextPart ((X Q I class)) #"(pNat X /\ pNat Q) /\ (pNat I /\ paLT I Q) -> pNat (pAdd X I) /\ (~ paLT (pAdd X I) X /\ ~ paLT (pAdd X Q) (pAdd (pAdd X I) u1))" (proof (by lia :cert (#false (#false ((0 1)))))))
		(define (loaded i c)
			(string-append #"(blm_area M X Q /\ lrc_octets M X Q T) /\ pr " i " " c " e. T -> blm_area M (pAdd X " i #") u1 /\ mem_raw_loadRel M (pAdd X " i ") u1 " c))
		(theorem F lrcTextLoad ((M X Q T class) (bound i c b x s t y w n m u q k d set)) (loaded "i" "c")
			`(!! opsUse b (La1i blm_addSet) ,(let* ((at '(Lsyl (!! lrcTextAt i c b) (iand (iand (Lsyl (Lsyl anr anl) anl) (Lsyl anr anl)) anr))) (area (on 'anl 'anl 'anl)) (part `(Lsyl lrcTextPart (iand ,(fst (fst area)) ,(fst at)))))
				`(Lmpd (Lsyl blk_part (iand ,area (iand (iand ,(fst part) ,(n 1)) ,(snd part))))
					(exp (iand anr (Lmpd (Lsyl (!! lrc_octetHas x s t y w n m u q k d) (Lsyl anr anr)) (!! opsElim x (exp
						(mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl (!! lrcLoadIs b k) (iand (iand anr (Lsyl ,(fst part) ,(on 'anl 'anl))) (iand ,(on 'anl 'anl 'anr) (Lsyl ,(snd at) ,(on 'anl 'anl)))))) anr))))))))))
		(define F (lifted F 'lrc_textLoad '(M X Q T) '() '((i I) (c C)) loaded '(!! lrcTextLoad i c b x s t y w n m u q k d)))
))
