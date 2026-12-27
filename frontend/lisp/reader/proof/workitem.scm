# Keep the meaning of the item that is no longer in lrl_means
(define-library (frontend lisp reader proof workitem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof working) F) frontend/lisp/reader/proof/working:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/workitem"))
		(import-unit F frontend/lisp/reader/proof/working:F)
		(define work "lrl_working P L M A Q O Y T F U C h V W s i J n x Z B")
		(define bounds #"(pNat A /\ pNat Q) /\ (pNat U /\ ~ paLT U (lrc_out A Q))")
		(define (over x y z yx zy) `(Lsyl lrlInsideLow (iand (iand ,x (iand ,y ,z)) (iand ,yx ,zy))))
		(theorem F lrlItemBounds ((P L M A Q O Y T F U C V W J Z B class) (h s i n x set)) (string-append work " -> " bounds)
			(open 'Lid (list '(g1 c1 d1 k1) (open (fst (snd (snd 'anr))) (list '(h1 w1 a1 v1 l1 j1 t1)
				(let* ((nats `(Lsyl lrlBaseNats ,(snd (fst (fst (down 'anr)))))) (out `(Lsyl lrc_nat_out ,nats))
						(u (fst (snd `(Lsyl blm_loadBits ,(fst (fst 'anr)))))) (outer (snd (snd (fst 'anr))))
						(from `(Lsyl (lrl_nestedFrom blm_addSet) (iand ,out ,(fst (snd (fst 'anr)))))) (g (snd (fst from)))
						(g-out (over out (fst (fst from)) g (snd (snd from)) (fst (snd from)))))
					`(iand ,nats (iand ,u ,(over out g u g-out (fst outer))))))))))

		# The remaining endpoints may all be the end of the write, even if it would be refused.
		(define (nodes lemma given end)
			(let* ((last `(iand ,(fst end) (Lsyl ordIrrefl ,(fst end))))
					(fars `(Lsyl ,lemma (iand ,(fst given) (iand ,(snd given) (iand ,end (iand ,last ,last)))))))
				(fst (snd (snd (snd (snd (snd (snd fars)))))))))
		(define (carry bounds same far does)
			`(Lsyl lrlDoesGo (iand (iand (iand (Lsyl lrc_nat_nodes ,(fst bounds)) (Lsyl lrc_nat_symbols ,(fst bounds))) (iand ,same ,far)) ,does)))
		(theorem F pub lrl_itemSpare ((D P L M N A Q O Y T F U C V W J Z B R G K H X Y1 I S class) (h s i n x p set) (hA "xSet A"))
			(flat #"((blm_same D M N /\ blm_less D (lrl_spare A Q)) /\ lrl_working P L M A Q O Y T F U C h V W s i J n x Z B) /\
				lrl_does M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) R p G K H X Y1 I S ->
				lrl_working P L N A Q O Y T F U C h V W s i J n x Z B /\
				lrl_does N (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) R p G K H X Y1 I S")
			(let* ((bounds `(Lsyl lrlItemBounds ,(snd 'anl))) (u (fst (snd bounds)))
					(same `(Lsyl blm_sameLess (iand ,(snd (fst 'anl)) ,(fst (fst 'anl)))))
					(far (nodes 'lrlSpareFars bounds `(iand ,u (Lsyl ordIrrefl ,u)))))
				`(iand (Lsyl (lrl_workKept hA) anl) ,(carry bounds same far 'anr))))
		(theorem F pub lrl_itemRecord ((P L R M A Q O Y T F U C V W J Z B E G Xo Xa Xb Xc Xd Xv K D N R1 G1 K1 H1 X1 Y1 I S class)
			(b h s i n x p set) (bound m set) (hM "xSet M") (hA "xSet A") (hF "pNat F"))
			(flat #"(((lrl_working P L M A Q O Y T F U C h V W s i J n x Z B /\ lrl_recordStep P L M A Q O Y T F U C J E Xo Xa Xb Xc Xd Xv K D) /\ pNat N) /\
				  (((yb_bits u40 Xo /\ (pNat E /\ paLT E u100000000)) /\ ((yb_bits u40 Xa /\ yb_bits u40 Xb) /\ (yb_bits u40 Xc /\ (yb_bits u40 Xd /\ yb_bits u40 Xv)))) /\
				    lrc_field M A blf_reader_put_frame G)) /\
				(lrl_does M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) R1 p G1 K1 H1 X1 Y1 I S /\
				  ((A. m ((blm_same (lrl_recordWrites A U E) M m /\ lrl_working P L m A Q O Y T F (lrl_wrote U E) K h V W s i D n x Z B) /\
				    lrl_does m (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) R1 p G1 K1 H1 X1 Y1 I S ->
				    blp_leads P L R G m (sxd_from1 (cgr_w A (cgr_w U mz))) b N)) /\ lrl_refuses P L R A Q N b)) ->
				blp_ok P L R bln_write_record M (sxd_from1 (cgr_w A (cgr_w Xo (cgr_w E (cgr_w Xa (cgr_w Xb (cgr_w Xc (cgr_w Xd (cgr_w Xv mz))))))))) b
				  (pAdd (pAdd u100 (pMul u20 E)) N)")
			(let* ((bounds `(Lsyl lrlItemBounds ,(down (fst (fst (fst 'anl)))))) (len (down (fst (snd (fst (fst (snd 'anl)))))))
					(end `(Lsyl lrlWorkEnd (iand ,(fst (snd bounds)) ,len))) (far (nodes 'lrlNewFars bounds end))
					(kept (carry bounds (fst 'anr) far (down 'anr)))
					# Keep the quantified continuation out of the context generalized over m.
					(go `(Lsyl (!! alimd m (imim1d (exp (iand anr ,kept)))) (iand anl ,(fst 'anr)))))
				`(Lsyl (lrl_workRecord hM hA hF) (iand anl (iand (Lmpd ,(fst (snd 'anr)) ,go) ,(snd (snd 'anr)))))))
))
