# The popped cursor guarantees one slot. Split on whether there is a second.
(define-library (frontend lisp reader proof armdispatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof armresume) F) frontend/lisp/reader/proof/armresume:)
		(prefix (only (frontend lisp reader proof armshort) F) frontend/lisp/reader/proof/armshort:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/armdispatch"))
		(import-unit F frontend/lisp/reader/proof/armresume:F)
		(import-unit F frontend/lisp/reader/proof/armshort:F)
		(theorem F pub lrl_choiceReturn ((P L R M A Q O Y T F U K W class) (b o p y q v w s d u set) (bound h i j n z a l g k f x set)
			(hM "xSet M") (hA "xSet A") (hK "pNat K"))
			(flat #"(((lrl_goesOn P L R A Q O Y T F o w K b /\ o = lra_st (pr h i) j n z a l) /\ w = pAdd d v) /\
				lrl_armAt P L M A Q O Y T F U (pr (ms f) (pr (ms f) q)) q v w s i (lra_one f (lra_let f (ll_isFalse x) j)) n z a l p g k f x y h d u) /\
				((yb_bits u40 W /\ yb_bits u40 (ms f)) /\ lrl_refuses P L R A Q K b) ->
				blp_leads P L R (blm_word L bln_row_choice_71) M (sxd_from1 (cgr_w A (cgr_w W mz))) b (pAdd u100 (lrl_left Q w K))")
			(let* ((state (snd 'anl)) (arena `(Lsyl lrlArmArena ,(fst (fst state)))) (words (fst 'anr))
					(nats `(iand ,(snd `(Lsyl lrc_readyNats ,(fst (fst 'anr)))) ,(downs 2 (snd arena))))
					(short (open (down (fst arena)) (list '(e1 t1)
						`(Lsyl (lrl_choiceShort hM hA) (iand (iand (iand ,(fst 'anr) (iand (Lsyl (lrlLeftNat hK) ,nats)
							(Lsyl (lrl_rowRefuses hK) (iand ,nats ,(downs 2 (snd 'anr)))))) ,(downs 2 (snd state)))
							(iand ,(downs 2 words) ,(down 'anr)))))))
					(both `(Lsyl (!! lrl_choiceBoth h i j n z a l g k f x hM hA hK) (iand ,(down 'anl) (iand ,(down words) anr)))))
				`(casesd (exp ,short) (exp ,both))))
))
