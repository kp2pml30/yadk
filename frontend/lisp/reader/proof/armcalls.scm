# The two calls of write-record from row-choice
(define-library (frontend lisp reader proof armcalls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp source machine) flat)
		(only (backend baseline proof walk) bits-of)
		(prefix (only (frontend lisp reader proof armframes) F) frontend/lisp/reader/proof/armframes:)
		(prefix (only (frontend lisp reader proof rowrecords) F) frontend/lisp/reader/proof/rowrecords:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/armcalls"))
		(import-unit F frontend/lisp/reader/proof/armframes:F)
		(import-unit F frontend/lisp/reader/proof/rowrecords:F)
		(define str string-append)
		(def F lrl_armAt ((P L M A Q O Y T F U C H V W S I J D Z1 Z B R G K X N Y1 I1 E U1 class)) wff
			(flat #"(lrl_working P L M A Q O Y T F U C H V W S I J D Z1 Z B /\
				lrl_does M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) u2 R G K X N Y1 I1 E) /\
				(lrl_popped M A Q U1 S /\ lrl_savedArms M A R G K X)"))
		(define (branch t)
			(str "lrl_recordStep P L M A Q O Y T F U (pr " t " q) J mz (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz f mz mz mz (pr " t " (pr " t " q)) (lra_one f J)"))
		(define F (lifted F 'lrlBranchName '(P L M A Q O Y T F U J) '((q f set) (hJ "xSet J")) '((t V)) branch '(lrl_recordBranch hJ)))
		(define (bits n) `(La1i ,(bits-of 64 n)))
		(define (call op step a b)
			(let* ((state (fst 'anl)) (work (fst (fst state))) (does (snd (fst state))) (args (snd 'anl))
					(size `(La1i (iani ,(nat 0) ,(lt 0 (expt 2 32)))))
					(inputs `(iand (iand ,(bits op) ,size) (iand (iand ,a ,b) (iand ,(bits 0) (iand ,(bits 0) ,(bits 0))))))
					# Lift the return condition only under the original arm state, not under its own quantifier.
					(saved `(Lsyl lrl_armSaved (iand (iand (iand ,(down (fst (fst 'Lid))) (La1i ,(nat 0))) ,(fst (fst 'anr))) ,(down (snd 'Lid)))))
					(after `(iand (iand ,(snd (fst 'anr)) ,(snd 'anr)) ,saved))
					(go `(Lmpd ,(fst 'anr) (Lsyl (!! alimd m (imim1d (exp ,after))) ,state))))
				`(Lsyl (!! lrl_itemRecord m hM hA hF) (iand
					(iand (iand (iand ,work ,step) ,(fst (if (= op 92) (fst args) args))) (iand ,inputs ,(snd (if (= op 92) (fst args) args))))
					(iand ,does (iand ,go ,(snd 'anr)))))))
		(define name-bits `(Lsyl blm_loadBits ,(snd (snd (snd (snd (snd (fst 'anl))))))))
		(theorem F pub lrl_callTest ((P L R M A Q O Y T F U J B D G N class) (b q v w s i n z p g k f x y h d u set) (bound m set)
			(hM "xSet M") (hA "xSet A") (hJ "xSet J") (hF "pNat F"))
			(flat #"(lrl_armAt P L M A Q O Y T F U (pr f q) q v w s i J n z B D p g k f x y h d u /\
				  ((pNat N /\ lrc_field M A blf_reader_put_frame G) /\ yb_bits u40 x)) /\
				((A. m (lrl_armAt P L m A Q O Y T F (lrl_wrote U mz) (pr (ms f) q) q v w s i (lra_let f (ll_isFalse x) J) n z B D p g k f x y h d u ->
				  blp_leads P L R G m (sxd_from1 (cgr_w A (cgr_w U mz))) b N)) /\ lrl_refuses P L R A Q N b) ->
				blp_ok P L R bln_write_record M (sxd_from1 (cgr_w A (cgr_w (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2))))) (cgr_w mz (cgr_w f (cgr_w x (cgr_w mz (cgr_w mz (cgr_w mz mz))))))))) b
				  (pAdd (pAdd u100 (pMul u20 mz)) N)")
			(call 92 `(Lsyl (lrl_recordTest hJ) ,(fst (snd name-bits))) name-bits (snd (snd 'anl))))
		(theorem F pub lrl_callBranch ((P L R M A Q O Y T F U J B D G N class) (b q v w s i n z p g k f x y h d u set) (bound m set)
			(hM "xSet M") (hA "xSet A") (hJ "xSet J") (hF "pNat F"))
			(flat #"(lrl_armAt P L M A Q O Y T F U (pr (ms f) q) q v w s i J n z B D p g k f x y h d u /\
				  (pNat N /\ lrc_field M A blf_reader_put_frame G)) /\
				((A. m (lrl_armAt P L m A Q O Y T F (lrl_wrote U mz) (pr (ms f) (pr (ms f) q)) q v w s i (lra_one f J) n z B D p g k f x y h d u ->
				  blp_leads P L R G m (sxd_from1 (cgr_w A (cgr_w U mz))) b N)) /\ lrl_refuses P L R A Q N b) ->
				blp_ok P L R bln_write_record M (sxd_from1 (cgr_w A (cgr_w (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (cgr_w mz (cgr_w mz (cgr_w f (cgr_w mz (cgr_w mz (cgr_w mz mz))))))))) b
				  (pAdd (pAdd u100 (pMul u20 mz)) N)")
			(call 97 '(La1i (lrlBranchName hJ lrlNextNameSet)) (bits 0) name-bits))
))
