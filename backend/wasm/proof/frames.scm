# The locals at the start of a function: its arguments, then zeros
(define-library (backend wasm proof frames)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth named)
		(backend wasm proof valtac)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(prefix (only (backend wasm proof masks) F) backend/wasm/proof/masks:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/frames"))
		(import-unit F backend/wasm/proof/masks:F)
		(define wide '(orr mEqId))

		# -- Zeros

		(theorem F bwd_repAt ((N class) (i w set)) #"bytes_at (seq_rep u40 N) i w <-> word_below N i /\ w = u40" 'seq_repAt)
		(theorem F bwd_zeroC ((N class) (i v a b set) (bound w set))
			#"i = a /\ v = b -> (E. w (bytes_at (seq_rep u40 N) i w /\ v = w32_val w mz) <-> E. w (bytes_at (seq_rep u40 N) a w /\ b = w32_val w mz))"
			`(!! exeqd w (aneqd (Lsyl bwv_edge (iand ,same (iand anl ,same))) (Lsyl Teqeq1 anr))))
		(theorem F bwd_valW ((A B X class)) "A = B -> w32_val A X = w32_val B X" (proof (by congr)))
		(theorem F bwd_zeroOf ((N class) (i v set) (bound w set)) #"E. w (bytes_at (seq_rep u40 N) i w /\ v = w32_val w mz) <-> word_below N i /\ v = w32_val u40 mz"
			`(ibii (!! eex w (iand (Lsyl anl (Lsyl (bi1i bwd_repAt) anl)) (mEqTrd anr (Lsyl bwd_valW (Lsyl anr (Lsyl (bi1i bwd_repAt) anl))))))
				(!! bwv_put w (La1i (xSetN bwd_nat40)) (iand (Lsyl (bi2i bwd_repAt) (iand ,(pth 'anl 'anl) anr)) (mEqTrd ,(pth 'anl 'anr) (Lsyl bwd_valW (opsSym anr)))))))
		(theorem F bwd_zeroAt ((N class) (i v set)) #"bytes_at (w32_zeros (seq_rep u40 N)) i v <-> word_below N i /\ v = w32_val u40 mz"
			(named '(ax_mp tru (bitrd (La1i (relationAt (exp (Lsyl bwd_zeroC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))) (La1i bwd_zeroOf)))))		(theorem F bwd_zeroSeq ((N class)) "pNat N -> seq_of (w32_zeros (seq_rep u40 N)) N seq_univ"
			(named '(bwv_fnSeq bwd_zeroAt bwd_zeroAt (La1i (xSetP (xSetN bwd_nat40) (xSetN pZeroNat))) bytes_cleanRel)))

		# -- Values that are all of 64 bits

		(define some "E. x w32_valRel v u40 x")
		(theorem F bwd_relW ((V A B X class)) "A = B -> (w32_valRel V A X <-> w32_valRel V B X)" (proof (by congr)))
		(theorem F bwd_typedVec ((V W class)) "w32_typed V W -> w32_vec V" (named `(!! eex n (Lsyl w32ex_vecOf ,(pth 'anl 'anl)))))
		(define reps "(seq_rep u40 (w32_len V))")
		(theorem F bwd_typedGet ((V class) (bound i v w x set)) (string-append "w32_typed V " reps #" /\ bytes_at V i v -> " some)
			(named `(!! opsUse w (La1i (xSetN bwd_nat40)) (mpbid (!! exeqd x (Lsyl bwd_relW anr)) (Lsyl
				(Lmpd (iand anr (Lsyl (bi2i bwd_repAt) (iand (Lsyl anl (sylc seq_bound (Lsyl bwd_typedVec ,(pth 'anl 'anl)) anr)) anlr)))
					(Lmpd ,(pth 'anl 'anl) (La1i (!! eex n (Lsyl (!! eal w) (Lsyl (!! eal v) (Lsyl (!! eal i) anr)))))))
				(iand (iand (Lsyl anl anl) anr) (Lsyl anr anl)))))))
		(def F local bwd_all64 ((V class) (dummy i v x set)) wff (string-append "A. i A. v (bytes_at V i v -> " some ")"))
		(theorem F bwd_all64At ((V class) (bound i v x set)) (string-append #"bwd_all64 V /\ bytes_at V i v -> " some) '(Lmpd anr (Lsyl (!! eal v) (Lsyl (!! eal i) anl))))
		(theorem F bwd_typedI ((V class) (bound i v w x set)) #"w32_vec V /\ bwd_all64 V -> w32_typed V (seq_rep u40 (w32_len V))"
			(named `(!! bwv_put n (Lsyl ws_natSet (Lsyl seq_nat anl)) (iand
				(iand (mpbird (Lsyl seq_lenCong anr) (Lsyl anl anl)) (mpbird (Lsyl seq_lenCong anr) (Lsyl (ax_mp (ax_mp (xSetN bwd_nat40) ws_univ) bwv_repOf) (Lsyl seq_nat (Lsyl anl anl)))))
				(!! iald i (!! iald v (!! iald w (exp (mpbird (!! exeqd x (Lsyl bwd_relW (Lsyl anr (Lsyl (bi1i bwd_repAt) (Lsyl anr anr)))))
					(Lsyl (!! bwd_all64At i v x) (iand ,(pth 'anl 'anl 'anr) (Lsyl anl anr))))))))))))
		(theorem F bwd_revSeq ((V class)) "w32_vec V -> seq_of (w32_rev V) (w32_len V) seq_univ" 'seq_revSeq)
		(theorem F bwd_revLen ((V class)) "w32_vec V -> w32_len (w32_rev V) = w32_len V" '(Lsyl w32ex_lenOf bwd_revSeq))
		(theorem F bwd_revFrom ((V class) (i v set) (bound j set)) "bytes_at (w32_rev V) i v -> E. j bytes_at V j v" '(Lmpd (Lsyl anr (bi1i seq_revAt)) (!! eximd j (exp (Lsyl anr anr)))))
		(theorem F bwd_revRel ((V class) (bound i v j w x set)) (string-append "w32_typed V " reps #" /\ bytes_at (w32_rev V) i v -> " some)
			`(Lmpd (Lsyl (!! bwd_revFrom j) anr) (Lsyl (!! opsElim j (exp (!! bwd_typedGet j v w x))) anl)))
		(theorem F bwd_repLenC ((V N K class)) "N = K -> (w32_typed V (seq_rep u40 N) <-> w32_typed V (seq_rep u40 K))" (proof (by congr)))
		(theorem F bwd_revTyped ((V class)) (string-append "w32_typed V " reps " -> w32_typed (w32_rev V) " reps)
			(named `(mpbid (Lsyl bwd_repLenC (Lsyl bwd_revLen bwd_typedVec)) (Lsyl bwd_typedI (iand (Lsyl w32ex_vecOf (Lsyl bwd_revSeq bwd_typedVec))
				(iald (iald (exp bwd_revRel))))))))
		(theorem F bwd_takeAll ((V class) (bound i b set)) "w32_vec V -> seq_take V (w32_len V) = V"
			`(Lmpd (!! iald i (!! iald b (ibid (exp (Lsyl anr (Lsyl (bi1i seq_takeAt) anr))) (exp (Lsyl (bi2i seq_takeAt) (iand (Lsyl anl (sylc seq_bound anl anr)) anr))))))
				(Lmpd Lid (Lsyl (!! seq_ext i b) (Lmpd (Lsyl pAdd0 seq_nat)(Lmpd (La1i pZeroNat) (Lmpd seq_nat seq_takeSeq)))))))
		(theorem F bwd_takeC ((V N K class)) "N = K -> w32_rev (seq_take V N) = w32_rev (seq_take V K)" (proof (by congr)))
		(theorem F bwd_revC ((V W class)) "V = W -> w32_rev V = w32_rev W" (proof (by congr)))
		(theorem F bwd_startFitsC ((V N K class)) "N = K -> (w32_fits V mz N <-> w32_fits V mz K)" (proof (by congr)))
		(theorem F bwd_fitsAll ((V class)) "w32_vec V -> w32_fits V mz (w32_len V)"
			`(iand Lid (iand (iand (La1i pZeroNat) seq_nat) (mtbird (Lsyl ordLtCongR (Dadd01 seq_nat)) (Lsyl ordIrrefl seq_nat)))))
		(theorem F pub bwd_takeTyped ((V class)) (string-append "w32_typed V " reps " -> w32_takeTyped V " reps " (w32_rev V)")
			(let ((len '(Lsyl bwv_repLen (Lsyl seq_nat bwd_typedVec))))
				(named `(iand (iand (mpbird (Lsyl bwd_startFitsC ,len) (Lsyl bwd_fitsAll bwd_typedVec))
					(opsSym (mEqTrd (Lsyl bwd_takeC ,len) (Lsyl bwd_revC (Lsyl bwd_takeAll bwd_typedVec))))) bwd_revTyped))))

		# -- The locals

		(define frame "(w32_cat (w32_rev V) (w32_zeros (seq_rep u40 N)))")
		(define fit #"(pNat N /\ pAdd (w32_len V) N = u1000)")
		(theorem F bwd_catK ((A B N K class)) "K = N -> bytes_cat A K B = bytes_cat A N B" (proof (by congr)))
		(theorem F bwd_catN ((A B N class)) "w32_len A = N -> w32_cat A B = bytes_cat A N B" 'bwd_catK)
		(theorem F bwd_valX ((A B class)) "A = B -> w32_val u40 A = w32_val u40 B" (proof (by congr)))
		(theorem F bwd_seqAll ((A B N M V class)) #"A = B /\ N = M -> (seq_of A N V <-> seq_of B M V)" (proof (by congr)))
		(theorem F bwd_zeroBits () "yb_bits u40 mz" `(ax_mp (iani pZeroNat ,(hi-lt 0 64)) bwd_countBits))
		(theorem F bwd_frameIs((V Z class)) "w32_vec V -> w32_cat (w32_rev V) Z = bytes_cat (w32_rev V) (w32_len V) Z" '(Lsyl bwd_catN bwd_revLen))
		(theorem F bwd_frameSeq ((V N class)) (string-append #"w32_vec V /\ " fit " -> seq_of " frame " u1000 seq_univ")
			`(mpbird (Lsyl bwd_seqAll(iand (Lsyl bwd_frameIs anl) (opsSym ,(pth 'anr 'anr)))) (sylc seq_catSeq (Lsyl bwd_revSeq anl) (Lsyl bwd_zeroSeq (Lsyl anl anr)))))
		(theorem F bwd_frameAt ((V N class) (i v set) (bound j set))
			(string-append #"w32_vec V -> (bytes_at " frame #" i v <-> bytes_at (w32_rev V) i v \/ E. j (bytes_at (w32_zeros (seq_rep u40 N)) j v /\ pAdd (w32_len V) j = i))")
			`(bitrd (Lsyl bwv_edge (iand bwd_frameIs (iand ,same ,same))) (La1i bytes_catAt)))
		(theorem F bwd_zeroRel ((v set) (bound x set)) "v = w32_val u40 mz -> E. x w32_valRel v u40 x"
			`(!! bwv_put x (La1i (xSetN pZeroNat)) (iand (iand (La1i ,wide) (mpbird (Lsyl xBits (iand ,same anr)) (La1i bwd_zeroBits)))(mEqTrd anl (Lsyl bwd_valX (opsSym anr))))))
		(theorem F bwd_frameAny ((V N class) (bound i v j k w x set)) (string-append "w32_typed V " reps #" /\ bytes_at " frame " i v -> " some)
			`(Lmpd (mpbid (Lsyl (!! bwd_frameAt k) (Lsyl bwd_typedVec anl)) anr) (eord
				(exp (Lsyl (!! bwd_revRel i v j w x) (iand (Lsyl anl anl) anr)))
				(!! opsElim k (exp (Lsyl (!! bwd_zeroRel x) (Lsyl anr (Lsyl (bi1i bwd_zeroAt) (Lsyl anl anr)))))))))
		(theorem F bwd_frameHas ((V N I X class)) (string-append "w32_vec V -> w32_hasAt (w32_rev V) I X -> w32_hasAt " frame " I X")
			(named `(eximd (eximd (exp (iand (Lsyl anl anr) (mpbird (Lsyl bwd_frameAt anl) (orld (Lsyl anr anr)))))))))
		(theorem F bwd_frameAll ((V N class)) (string-append "w32_typed V " reps " -> bwd_all64 " frame)
			(with-dummies (i v j k w x) '(iald (iald (exp bwd_frameAny)))))
		(theorem F bwd_argHas ((V G A class) (bound i t x set)) "bwd_args V G A -> yb_at (yb_args G A) i t x -> w32_hasAt (w32_rev V) i (w32_val u40 x)"
			(named `(Lsyl (!! eal x) (Lsyl (!! eal t) (Lsyl (!! eal i) ,(pth 'anr 'anr))))))
		(theorem F pub bwd_frameLocals ((V G A N class)) (string-append #"bwd_args V G A /\ " fit " -> bwd_locals " frame " (yb_args G A)")
			(let ((typed (pth 'anl 'anl 'anl 'anl)))
				(named `(iand (iand (Lsyl bwd_frameSeq (iand (Lsyl bwd_typedVec ,typed) anr)) (Lsyl bwd_frameAll ,typed))
					(iald (iald (iald (syld (Lsyl bwd_argHas anl) (Lsyl bwd_frameHas (Lsyl bwd_typedVec ,typed))))))))))
	))
