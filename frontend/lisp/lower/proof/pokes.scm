# The runtime's writes to an object that is still being made
(define-library (frontend lisp lower proof pokes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof fills) F) frontend/lisp/lower/proof/fills:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/pokes"))
		(import-unit F frontend/lisp/lower/proof/fills:F)
		(define V 'xSetS)

		(theorem F lzPokedC ((D W class) (d e set)) #"d = D -> (mem_raw_storeRel d mz u8 W e <-> mem_raw_storeRel D mz u8 W e)" (proof (by congr)))
		(theorem F lzPokedSeqC ((D N class) (d set)) #"d = D -> (bytes_seq d N <-> bytes_seq D N)" (proof (by congr)))
		(theorem F lzPoked ((D W class) (bound e d set)) #"xSet D /\ (bytes_seq D u8 /\ (pNat W /\ paLT W word_mod64)) -> E. e mem_raw_storeRel D mz u8 W e"
			`(!! opsUse d anl (Lmpd
				(Lmpd
					(iand
						(iand (orrd ,refl) (Lsyl skmTakeSeq (iand (mpbird (Lsyl lzPokedSeqC anr) ,(pth 'anl 'anr 'anl)) (La1i (iani ,(bkM-nat 8) skvNoLt8)))))
						(mpbird (La1i (ax_mp skv64 skvBitsC)) (Lsyl skxBits ,(pth 'anl 'anr 'anr))))
					(La1i (ax_mp ,(bkM-nat 0) (!! abp_storeSet e ,V))))
				(!! eximd e (Lsyl bi1 (Lsyl lzPokedC anr))))))

		(define sets '(anl anr anr anl anr anr))
		(define (as-h h-set o-set go)
			`(!! opsUse h (Lsyl skvSetSet (iand ,h-set (iand (La1i ,V) (Lsyl lzObjectSet ,o-set)))) (mpbird (Lsyl lzRunSame (iand (opsSym anr) ,refl)) ,go)))
		(define (made p) `(mpbird (Lsyl lzMakingC anr) (Lsyl lzMakingSet ,p)))
		(theorem F pub lz_putWord ((Q wff) (I T P X K H M G A V C R S D W J B class) (o set) (bound h d e d1 set)
				(hA #"xSet A") (hV #"xSet V") (hC #"xSet C") (hJ #"xSet J")
				(is #"Q -> (skv_is G A (pr yo_any (yo_ofObj o)) /\ lz_making K H R S D o) /\ ((skv_is G V (pr (yb_bv u40) mz) /\ skv_is G C (pr (yb_bv u40) W)) /\ (bytes_seq D u8 /\ (pNat W /\ paLT W word_mod64)))")
				(go #"Q /\ ((lz_making K h R S d o /\ mem_raw_loadRel d mz u8 W) /\ bytes_seq d u8) -> skr_run I T P X h M G J B"))
			#"Q -> skr_run I T P X H M G (yb_do (yo_writeOctets u8 A V C) J) B"
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (set-at (λ (d side) (apply base (cons d (append sets (list side))))))
					(worded `(Lsyl lz_worded (iand (iand ,(base 3 'anr 'anr 'anl) (La1i (iani ,(bkM-nat 0) lzEight0))) ,(at 2 1)))))
				`(skr_sets
					,(uses '(d) `(Lsyl (!! lzPoked d d1) (iand ,(set-at 1 'anr) ,(base 1 'anr 'anr)))
						`(skr_do ,(pS (num 10) (num 9) (num 8) 'hA 'hV 'hC) hJ
							(Lsyl (skv_opWriteOctets hA hV hC ,(num 8) ,(num 64) lzEight8)
								(iand ,(at 2 1) (iand
									(iand (iand ,(base 2 'anl 'anl) ,(base 2 'anl 'anr 'anr)) (iand ,(base 2 'anr 'anl) anr))
									(iand (iand (La1i ,(num 0)) (Lsyl abpD_natSet ,(base 2 'anr 'anr 'anr 'anl))) (La1i ,V)))))
							,(as-h (fst (at 2 1)) `(La1i ,V)
								`(Lsyl go (iand ,(up 3) (iand
									(iand ,(made `(iand ,(base 3 'anl 'anr) (iand ,(set-at 3 'anl) (La1i ,V)))) ,(snd worded))
									,(fst worded))))))))))
		(theorem F pub lz_putSlot ((Q wff) (I T P X K H M G A V C R S D W Z J B class) (o set) (bound h set)
				(hA #"xSet A") (hV #"xSet V") (hC #"xSet C") (hW #"xSet W") (hZ #"xSet Z") (hJ #"xSet J")
				(is #"Q -> (skv_is G A (pr yo_any (yo_ofObj o)) /\ lz_making K H R S D o) /\ ((skv_is G V (pr (yb_bv u40) W) /\ paLT W R) /\ skv_is G C (pr yo_any Z))")
				(go #"Q /\ lz_making K h R (yb_set S W Z) D o -> skr_run I T P X h M G J B"))
			#"Q -> skr_run I T P X H M G (yb_do (yo_writeSlot A V C) J) B"
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (set-at (λ (d side) (apply base (cons d (append sets (list side)))))))
				`(skr_sets
					(skr_do ,(pS (num 10) (num 7) 'hA 'hV 'hC) hJ
						(Lsyl (skv_opWriteSlot hA hV hC)
							(iand anr (iand
								(iand (iand ,(base 1 'anl 'anl) ,(base 1 'anl 'anr 'anr)) ,(base 1 'anr))
								(La1i (iani hW hZ)))))
						,(as-h (fst 'anr) (set-at 1 'anr)
							`(Lsyl go (iand ,(up 2)
								,(made `(iand ,(base 2 'anl 'anr) (iand (Lsyl skvSetSet (iand ,(set-at 2 'anl) (La1i (iani hW hZ)))) ,(set-at 2 'anr)))))))))))
))
