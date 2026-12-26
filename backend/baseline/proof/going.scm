# Where the run goes on behind a procedure that may write labels: from any state with the text to come, whatever then waits for the blocks. And a label in the text
(define-library (backend baseline proof going)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof calls) core-text back-text args-text)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof emitlabel) F) backend/baseline/proof/emitlabel:))
	(export F going-text change-text rest-text)
	(begin
		(define F (unit "backend/baseline/proof/going"))
		(import-unit F backend/baseline/proof/emitlabel:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define order "bls_order A B C O S")
		(define blocks "(blm_span (pAdd A blc_size_arena) B)")
		(define emits '(("pos" "out-end") ("head-frame" "args") (O End)))

		# --Where the run goes on
		(define (rest-text v m i k) (str "blr_rest J " v " Vf " m " A B O " i " H Ls Ad Nb " k))
		# from M with I octets to N with P: only the words of the blocks and what is in SX may differ
		(define (change-text sx m i n p) (str "((blm_same (blm_and " blocks " " sx ") " m " " n #" /\ ~ paLT " p " " i #") /\ blr_blocks " m " " n " A Nb)"))
		(define (state-text v m k i) (str "(bls_core J " v " " m " A B C O S G " i " Q H U D E X Ls T /\\ " (rest-text v m i k) ")"))
		(def F blr_going ((J Vf M A B C O S G I Q H U D E X Ls T Ad Nb Sx P L R W Rs N class) (b set) (dummy m v k i set)) wff
			(str "A. m A. v A. k A. i ((" (state-text "v" "m" "k" "i") #" /\ " (change-text "Sx" "M" "I" "m" "i") ") -> blp_leads P L R W m Rs b N)"))
		(define (going-text sx x rs) (str "blr_going J Vf M A B C O S G I Q H U D E " x " Ls T Ad Nb " sx " P L R W " rs " N b"))
		(define going (going-text "Sx" "X" "Rs"))
		(theorem F blr_goingTo ((J V Vf M A B C O S G I Ij Q H U D E X Ls T Ad Nb K Sx P L R W Rs N class) (b set) (bound m v k i set) (hV "xSet V") (hK "xSet K"))
			(str going #" /\ (" (state-text "V" "m" "K" "Ij") #" /\ " (change-text "Sx" "M" "I" "m" "Ij") ") -> blp_leads P L R W m Rs b N")
			(let* ((v-is (on 'anl 'anl 'anr)) (k-is (on 'anl 'anr)) (i-is (on 'anr 'anr)) (g (λ path (apply on (append '(anl anl anl) path)))))
				`(!! opsUse v (La1i hV) (!! opsUse k (La1i hK) (!! opsUseNat i ,(core-of (on 'anl 'anl 'anr 'anl 'anl) 'nat-i) (Lmpd
					(iand (iand (mpbird ,(congr 'congr_bls_core same v-is same same same same same same same i-is same same same same same same same same) ,(g 'anr 'anl 'anl))
							(mpbird ,(congr 'congr_blr_rest same v-is same same same same same i-is same same same same k-is) ,(g 'anr 'anl 'anr)))
						(iand (iand ,(g 'anr 'anr 'anl 'anl) (mpbird (noteqd ,(congr 'congr_paLT i-is same)) ,(g 'anr 'anr 'anl 'anr))) ,(g 'anr 'anr 'anr)))
					(Lsyl (!! eal i) (Lsyl (!! eal k) (Lsyl (!! eal v) (Lsyl (!! eal m) ,(g 'anl)))))))))))

		# --An emission without a label
		(define args (field "args"))
		(theorem F blr_goingBack ((J V Vf M A B C O S G I Kx Q H U D E Y X Ls T Ad Nb K F P L R W Rs N class) (b set) (bound m v k i j set) (hV "xSet V") (hK "xSet K") (hF #"pNat F /\ ~ paLT blf_args F"))
			(str "(" (going-text "(bls_emits A O S F)" "X" "Rs") #" /\ " (core-text "M" "I" "Kx" "Y") #") /\ " (rest-text "V" "M" "I" "K") " -> " (back-text "F" "Rs" "N" "X"))
			(let* ((old (λ path (apply on (cons 'anl path)))) (new (λ path (apply on (cons 'anr path)))) (start (λ (k) (core-of (old 'anl 'anr) k))) (ord (start 'order)) (rest (old 'anr))
					(wide `(Lsyl blm_sameLess (iand (Lsyl (bls_emitsMore (ax_mp hF anl) ,(bkM-nat args) (ax_mp hF anr)) ,ord) ,(new 'anr 'anl)))))
				(named `(!! iald m (!! iald i (exp (Lsyl (!! blr_goingTo m v k j hV hK) (iand ,(old 'anl 'anl) (iand
					(iand ,(new 'anl) (Lsyl blr_restOn (iand (iand (iand ,ord (Lsyl blm_sameLess (iand (Lsyl bls_emitsWrites ,ord) ,wide))) (iand (iand ,(start 'nat-i) ,(core-of (new 'anl) 'nat-i)) ,(new 'anr 'anr))) ,rest)))
					(iand (iand (Lsyl blm_sameLess (iand (Lsyl blm_lessRight (Lsyl (bls_emitsMore (ax_mp hF anl) (ax_mp hF anl) (ax_mp (ax_mp hF anl) ordIrrefl)) ,ord)) ,(new 'anr 'anl))) ,(new 'anr 'anr))
						(Lsyl blr_blocksFar (iand (iand ,ord (iand ,(region-far ord emits '(("arena" B))) ,wide)) ,(pth rest 'anr 'anl)))))))))))))

		# --Changes, 1 after another
		(define word #"(pAdd (pAdd A blc_size_arena) (pMul u8 l))")
		(define (block-at m n e f) (str #"((pNat l /\ paLT l Nb) /\ mem_raw_loadRel " m " " word " u8 " e ") -> E. " f " (mem_raw_loadRel " n " " word " u8 " f #" /\ (blr_odd " e " <-> blr_odd " f "))"))
		(theorem F blr_blocksAt ((M N A Nb class) (bound l e f set)) (str "blr_blocks M N A Nb -> " (block-at "M" "N" "e" "f")) (named '(Lsyl (!! eal e) (!! eal l))))
		(theorem F blr_blocksStep ((M N O A Nb class) (bound l e g f set)) (str #"(blr_blocks M N A Nb /\ blr_blocks N O A Nb) /\ ((pNat l /\ paLT l Nb) /\ mem_raw_loadRel M " word " u8 e) -> E. f (mem_raw_loadRel O " word #" u8 f /\ (blr_odd e <-> blr_odd f))")
			`(Lmpd (Lmpd anr (Lsyl (!! blr_blocksAt l e g) anll)) (!! opsElim g (exp (Lmpd (Lmpd (iand ,(on 'anl 'anr 'anl) anrl) (Lsyl (!! blr_blocksAt l g f) ,(on 'anl 'anl 'anr)))
				(!! eximd f (exp (iand anrl (bitrd ,(on 'anl 'anr 'anr) anrr)))))))))
		(theorem F blr_blocksThen ((M N O A Nb class) (bound l e g f set)) #"blr_blocks M N A Nb /\ blr_blocks N O A Nb -> blr_blocks M O A Nb"
			(named '(!! iald l (!! iald e (exp (!! blr_blocksStep l e g f))))))
		(theorem F blr_changeThen ((A B Sx M I m Ij N Ik Nb class) (bound l e g f set))
			(str #"((pNat I /\ pNat Ij) /\ pNat Ik) /\ (" (change-text "Sx" "M" "I" "m" "Ij") #" /\ " (change-text "Sx" "m" "Ij" "N" "Ik") ") -> " (change-text "Sx" "M" "I" "N" "Ik"))
			`(iand (iand (Lsyl blm_sameThen (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anr 'anr 'anl 'anl))) (Lsyl blr_further (iand anl (iand ,(on 'anr 'anl 'anl 'anr) ,(on 'anr 'anr 'anl 'anr)))))
				(Lsyl (!! blr_blocksThen l e g f) (iand ,(on 'anr 'anl 'anr) ,(on 'anr 'anr 'anr)))))
		(theorem F blr_changeLess ((A B C O S Sx Sy M I N Ij Nb class)) (str "(" order #" /\ blm_less Sx Sy) /\ " (change-text "Sx" "M" "I" "N" "Ij") " -> " (change-text "Sy" "M" "I" "N" "Ij"))
			`(iand (iand (Lsyl blm_sameLess (iand (Lsyl blm_lessAnd (iand (Lsyl blm_lessLeft ,(region-less (on 'anl 'anl) '(("arena" B)) '(("arena" B)))) (Lsyl blm_lessRight ,(on 'anl 'anr)))) ,(on 'anr 'anl 'anl))) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr)))

		# --A label in the text
		(theorem F blt_labelText ((V M O I H E Y N J L T class))
			#"blo_to V M O I H E (sx_Cons (sx_iLab Y) J) L T /\ (sx_isNat N /\ ab_quad_at L Y = ab_quad N) -> blo_to V M O I H E (sx_Cons (sx_iQuad N) J) L T"
			(let* ((ty (on 'anl 'anr 'anl)) (inv `(Lsyl abs_oxInv ,(fst ty))) (insq `(Lsyl abs_insQuad ,(on 'anr 'anl))) (puts (λ (ins) (mps 'abs_oxPutsC ins (snd inv) (fst (snd ty)) (snd (snd ty))))))
				`(iand ,(on 'anl 'anl) (iand (iand (sylc sx_isList_Cons ,insq ,(snd inv)) ,(snd ty))
					(mpbid (Lsyl abl_textEq ,(tr (puts (fst inv)) `(Lsyl abs_oxLabQ ,(on 'anr 'anr)) (sym (puts insq)))) ,(on 'anl 'anr 'anr))))))
		(theorem F blr_addressQuad ((Ls B X class) (bound m n set)) #"sx_isNat B /\ blt_address Ls (natv B) X -> E. n ((sx_isNat n /\ natv n = X) /\ ab_quad_at Ls B = ab_quad n)"
			(named `(Lmpd anr (!! opsElim m (!! eximd n (exp (iand ,(on 'anr 'anl 'anr 'anl)
				,(tr `(sylc ab_quad_atEq ,same ,(mps 'natvInj (on 'anl 'anl) (on 'anr 'anl 'anl 'anl) (sym (on 'anr 'anl 'anl 'anr)))) (on 'anr 'anr)))))))))
		(theorem F blr_hasAddressC ((Ls Nb B class) (b set) (bound x set)) #"b = B -> (((pNat b /\ paLT b Nb) -> E. x blt_address Ls b x) <-> ((pNat B /\ paLT B Nb) -> E. x blt_address Ls B x))" (proof (by congr)))
		(theorem F blr_hasAddressAt ((U Ls Nb class) (bound b x y m set)) #"blr_labels U Ls Nb -> (pNat b /\ paLT b Nb) -> E. x blt_address Ls b x" (named '(Lsyl (!! eal b) anl)))
		(theorem F blr_hasAddress ((U Ls Nb B class) (bound b x y m set)) #"blr_labels U Ls Nb /\ (pNat B /\ paLT B Nb) -> E. x blt_address Ls B x"
			`(!! opsUse b (Lsyl abl_natSet ,(on 'anr 'anl)) (Lmpd ,(on 'anl 'anr) (mpbid (Lsyl blr_hasAddressC anr) (Lsyl (!! blr_hasAddressAt b x y m) ,(on 'anl 'anl))))))
		(define (label-of y m) (str #"((sx_isNat " y #" /\ bl_place U " y " = sx_pLab " m #") -> (pNat (natv " m #") /\ paLT (natv " m ") Nb))"))
		(theorem F blr_labelBelowC ((U Nb Y Cn class) (y m set)) (str #"y = Y /\ m = Cn -> (" (label-of "y" "m") " <-> " (label-of "Y" "Cn") ")") (proof (by congr)))
		(theorem F blr_labelBelowAt ((U Ls Nb class) (bound b x y m set)) (str "blr_labels U Ls Nb -> " (label-of "y" "m")) (named '(Lsyl (!! eal m) (Lsyl (!! eal y) anr))))
		(theorem F blr_labelBelow ((U Ls Nb Y Cn class) (bound b x y m set)) #"blr_labels U Ls Nb /\ (sx_isNat Y /\ (sx_isNat Cn /\ bl_place U Y = sx_pLab Cn)) -> pNat (natv Cn) /\ paLT (natv Cn) Nb"
			(let ((g (λ path (apply on (append '(anl anl) path)))))
				`(!! opsUse y (Lsyl sx_indSet ,(on 'anr 'anl)) (!! opsUse m (Lsyl sx_indSet ,(on 'anl 'anr 'anr 'anl)) (Lmpd (iand ,(g 'anr 'anl) ,(g 'anr 'anr 'anr))
					(mpbid (Lsyl blr_labelBelowC (iand anlr anr)) (Lsyl (!! blr_labelBelowAt b x y m) ,(g 'anl))))))))

		# what `emit-label` needs, from the text with the label
		(theorem F blt_meansSet ((V Ls Z P B class) (bound x w set)) #"(blt_address Ls B x /\ blt_four V P w) /\ w = x -> blt_means V Ls Z P B mz" (named (ex '(x w) `(iand anl (orld (iand ,same anr))))))
		(theorem F blt_meansOf ((V Ls Z P B class) (bound x w set)) #"blt_address Ls B x /\ blt_four V P x -> blt_means V Ls Z P B mz"
			`(!! opsUse w (La1i xSetS) (Lsyl (!! blt_meansSet x w) (iand (iand anll (mpbird ,(congr 'congr_blt_four same same 'anr) anlr)) anr))))
		(define (coming l t) (str #"(sx_isList abs_ins X /\ abl_text V E (ab_puts X Ls T) (pAdd I u4) mz)"))
		(define max32 (expt 2 32))
		(theorem F blr_labelNext ((V Vf M O I H E Y X Ls T Ad K U Nb class) (bound b x y m n m1 n1 w a c d e f j p u set))
			(str #"((blo_to V M O I H E (sx_Cons (sx_iLab Y) X) Ls T /\ blt_owed V Vf Ls Ad K I) /\ blr_labels U Ls Nb) /\ (sx_isNat Y /\ (pNat (natv Y) /\ paLT (natv Y) Nb)) -> "
				(coming "Ls" "T") #" /\ blt_means Vf Ls Ad I (natv Y) mz")
			(let* ((g (λ path (apply on (append '(anl anl) path)))) (to (g 'anl 'anl 'anl)) (nI `(Lsyl ,(on 'anl 'anr 'anr) ,to)) (address (on 'anl 'anr)) (is-n (on 'anr 'anl))
					(less `(Lsyl (!! blr_addressLess m1 n1) ,address))
					(four `(Lsyl blt_quadFour (iand (Lsyl blt_labelText (iand ,to (iand ,(fst is-n) ,(on 'anr 'anr)))) (iand ,(fst is-n) (iand ,(fst less)
						(mpbird (Lsyl blt_remEq ,(snd is-n)) ,(mps 'word_remSmall (n max32) (fst less) (snd less))))))))
					(final `(Lmpd ,(fst four) (Lsyl (!! blt_fourOwed a b c d j e p u f) (iand ,(g 'anl 'anl 'anr) (iand (iand ,nI ,nI) (Lsyl ordIrrefl ,nI)))))))
				`(Lmpd (Lsyl (!! blr_hasAddress b x y m) (iand ,(on 'anl 'anr) ,(on 'anr 'anr))) (!! opsElim x (exp
					(Lmpd (Lsyl (!! blr_addressQuad m n) (iand ,(on 'anl 'anr 'anl) anr)) (!! opsElim n (exp
						(iand (iand ,(fst (fst (snd four))) ,(snd (snd four))) (Lsyl (!! blt_meansOf x w) (iand ,address ,final)))))))))))
))
