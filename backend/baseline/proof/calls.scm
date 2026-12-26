# Contracts of the procedures that emit code: a call is 1 step from a state within a row to the next one
#
# `blr_back`: the run goes on at the word W with the results Rs, from any state that has the text X to come and differs from M only by an emission of
# a procedure whose frame is at F. A contract has the shape CALL: `blm_ready`, that, the state, the word in the frame and PRE give `blp_ok`.
# `emission` proves it for 1 way of ways.scm, from the text lemma of what that stores
(define-library (backend baseline proof calls)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field)
		(only (backend baseline proof ways) needs)
		(only (backend baseline proof links) args-text with-args)
		(only (backend baseline proof relate) core-of)
		(prefix (only (backend baseline proof relate) F) backend/baseline/proof/relate:)
		(prefix (only (backend baseline proof spell) F) backend/baseline/proof/spell:))
	(export F emission more-steps with-args core-text args-text back-text call-text call-binders given-of)
	(begin
		(define F (unit "backend/baseline/proof/calls"))
		(import-unit F backend/baseline/proof/relate:F)
		(import-unit F backend/baseline/proof/spell:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		# --The state with less room
		(define F (congr-lemmas F '((bls_core 18 #t))))
		(define (core-text m i q x) (str "bls_core J V " m " A B C O S G " i " " q " H U D E " x " Ls T"))
		(theorem F blr_roomEnd ((E O I K Q class))
			#"(((pNat O /\ pNat I) /\ (pNat K /\ pNat Q)) /\ pNat E) /\ (~ paLT E (pAdd (pAdd (pAdd O I) K) u10) /\ ~ paLT K Q) -> ~ paLT E (pAdd (pAdd (pAdd O I) Q) u10)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_cut ((K S Q class)) #"((pNat K /\ pNat S) /\ pNat Q) /\ ~ paLT K S -> ~ paLT (pAdd K Q) (pAdd S Q)" (proof (by lia :cert ((0 1)))))
		(theorem F bls_coreCut ((J V M A B C O S G I K Q H U D E X Ls T class))
			(str "(" (core-text "M" "I" "K" "X") #" /\ pNat Q) /\ ~ paLT K Q -> " (core-text "M" "I" "Q" "X"))
			(let ((c (λ (k) (core-of (on 'anl 'anl) k))))
				`(iand ,(c 'ground) (iand (iand ,(c 'to) ,(c 'pos)) (iand
					(iand ,(on 'anl 'anr) (Lsyl blr_roomEnd (iand (iand (iand (iand ,(c 'nat-o) ,(c 'nat-i)) (iand ,(fst (c 'room)) ,(on 'anl 'anr))) (Lsyl bls_natEnd ,(c 'order))) (iand ,(snd (c 'room)) anr))))
					(iand ,(c 'places-type) ,(c 'places)))))))

		# --Where the run goes on
		(def F blr_back ((J V M A B C O S G I Q H U D E X Ls T F P L R W Rs N class) (b set) (dummy m i set)) wff
			(str "A. m A. i ((" (core-text "m" "i" "Q" "X") #" /\ (blm_same (bls_emits A O S F) M m /\ ~ paLT i I)) -> blp_leads P L R W m Rs b N)"))
		(define (back-text f rs n x) (str "blr_back J V M A B C O S G I Q H U D E " x " Ls T " f " P L R W " rs " " n " b"))
		(theorem F blr_backTo ((J V M A B C O S G I Ij Q H U D E X Ls T F P L R W Rs N class) (b set) (bound m i set))
			(str (back-text "F" "Rs" "N" "X") #" /\ (" (core-text "m" "Ij" "Q" "X") #" /\ (blm_same (bls_emits A O S F) M m /\ ~ paLT Ij I)) -> blp_leads P L R W m Rs b N")
			`(!! opsUseNat i ,(core-of (on 'anr 'anl) 'nat-i) (Lmpd
				(iand (mpbird ,(congr 'congr_bls_core same same same same same same same same same '(Lsyl anr anr) same same same same same same same same) ,(on 'anl 'anr 'anl))
					(iand ,(on 'anl 'anr 'anr 'anl) (mpbird (noteqd ,(congr 'congr_paLT '(Lsyl anr anr) same)) ,(on 'anl 'anr 'anr 'anr))))
				(Lsyl (!! eal i) (Lsyl (!! eal m) ,(on 'anl 'anl))))))
		(theorem F blr_onward ((I K class)) #"pNat I /\ pNat K -> ~ paLT (pAdd I K) I" (proof (by lia)))
		(theorem F blr_further ((I K L class)) #"((pNat I /\ pNat K) /\ pNat L) /\ (~ paLT K I /\ ~ paLT L K) -> ~ paLT L I" (proof (by lia :cert ((0 1) (1 1)))))
		# behind K of at most Kx octets
		(theorem F blr_emit ((J V M A B C O S G I Q H U D E Y X Ls T F P L R W Rs N Kx K Wd class) (b set) (bound m i set) (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G")
				(hK "pNat K") (hX "pNat Kx") (hL "~ paLT Kx K") (hW #"pNat Wd /\ ~ paLT u10 Wd") (hF #"pNat F /\ ~ paLT blf_args F"))
			(str "((" (core-text "M" "I" "(pAdd Kx Q)" "Y") #" /\ pNat Q) /\ " (back-text "F" "Rs" "N" "X") #") /\ ((blm_same (blo_out A (pAdd O I) Wd) M m /\ "
				#"mem_raw_loadRel m (pAdd A blf_pos) u8 (pAdd (pAdd O I) K)) /\ blo_to V m O (pAdd I K) H E X Ls T) -> blp_leads P L R W m Rs b N")
			(let ((nQ (on 'anl 'anl 'anr)))
				`(Lmpd (Lsyl (bls_emitted hA hB hC hO hG hW hF) (iand (iand
					(Lsyl bls_coreCut (iand (iand ,(on 'anl 'anl 'anl) (sylc pAddNat (La1i hK) ,nQ)) (Lsyl blr_cut (iand (iand (La1i (iani hX hK)) ,nQ) (La1i hL))))) (iand (La1i hK) ,nQ)) anr))
					(exp (Lsyl (!! blr_backTo m i) (iand ,(on 'anl 'anl 'anr) (iand anrl (iand anrr (Lsyl blr_onward (iand ,(core-of (on 'anl 'anl 'anl 'anl) 'nat-i) (La1i hK)))))))))))

		# --More steps
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(theorem F blr_splitLess ((K R Q class)) #"(pNat K /\ pNat R) /\ pNat Q -> ~ paLT (pAdd (pAdd K R) Q) (pAdd K (pAdd R Q))" (proof (by lia)))
		(theorem F blr_roomOver ((R Q class)) #"pNat R /\ pNat Q -> ~ paLT (pAdd R Q) Q" (proof (by lia)))
		(theorem F blr_split ((J V M A B C O S G I Q H U D E X Ls T K R Z class) (hK "pNat K") (hR "pNat R") (hS "pAdd K R = Z"))
			(str (core-text "M" "I" "(pAdd Z Q)" "X") #" /\ pNat Q -> " (core-text "M" "I" "(pAdd K (pAdd R Q))" "X"))
			`(Lsyl bls_coreCut (iand (iand anl (sylc pAddNat (La1i hK) (sylc pAddNat (La1i hR) anr)))
				(mpbid (noteqd ,(congr 'congr_paLT '(sylc pAddEq (La1i hS) (La1i mEqId)) same)) (Lsyl blr_splitLess (iand (La1i (iani hK hR)) anr))))))
		(theorem F blr_more ((P L R I M G K S N class) (b set) (bound g j set) (hM "xSet M") (hK "pNat K") (hS "pNat S") (hL "~ paLT K S"))
			#"xSet G /\ pNat N -> blp_ok P L R I M G b (pAdd S N) -> blp_ok P L R I M G b (pAdd K N)"
			(let ((args (λ (n) (congr 'congr_blp_ok same same same same same '(Lsyl anr anl) same same))))
				`(!! opsUse g anl (exp (mpbid ,(args 0) (sylc (!! blp_lessOk j hM ,V)
					(iand (sylc pAddNat (La1i hK) (Lsyl anr anll)) (Lsyl blr_cut (iand (iand (La1i (iani hK hS)) (Lsyl anr anll)) (La1i hL)))) (mpbird ,(args 0) anr)))))))

		# --The shape of a contract, and its parts from the context
		(define frame-end (field "args"))
		(define (frame-of block) (field (str block "-frame")))
		# BLOCK with ARGS, which writes at most ROOM octets, the text Y before X, in at most STEPS steps, and comes back with RESULTS
		(define (call-text block args room text steps results pre)
			(str #"((blm_ready P L M A N /\ " (back-text (number-text (frame-of block)) (args-text results) "N" "X") #") /\ ((" (core-text "M" "I" (str "(pAdd " (number-text room) " Q)") text)
				#" /\ pNat Q) /\ mem_raw_loadRel M (pAdd A " (number-text (frame-of block)) #") u8 W)) /\ (" pre ") -> blp_ok P L R bln_" (mm0-name block) " M " (args-text args) " b (pAdd " (number-text steps) " N)"))
		(define call-binders '((P L R J V M A B C O S G I Q H U D E X Ls T W N class) (b set) (bound m i g j set) (hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G")))
		(define (given-of k)
			(case k
				((ready) (on 'anl 'anl 'anl)) ((back) (on 'anl 'anl 'anr)) ((core) (on 'anl 'anr 'anl 'anl)) ((nat-q) (on 'anl 'anr 'anl 'anr)) ((word) (on 'anl 'anr 'anr)) ((pre) 'anr)
				((nat-n) (on 'anl 'anl 'anl 'anl 'anr)) (else (error "calls: nothing given as" k))))

		# the way NAME through BLOCK, whose GIVEN is ITEMS, proves the contract: it says COUNT things besides `blm_same`, the last that K octets were written;
		# a store reaches WIDTH octets from O + I on. KEYED has the proofs of the items that the state does not give, and TEXT makes `blo_to` for X from
		# that for Y and the proof of the thing I
		(define (emission block name items count width k room keyed text)
			(define core (given-of 'core))
			(define width-p `(iani ,(bkM-nat width) ,(le width 16)))
			(define f (frame-of block))
			(define post (λ (i) (part i (+ count 1) 'anr)))
			(define here `(Lsyl (bls_here ,width-p) ,core))
			`(Lsyl (!! ,name m hM) (iand ,(given-of 'ready) (iand
				(!! iald m (exp (Lsyl (!! blr_emit m i hA hB hC hO hG ,(bkM-nat k) ,(bkM-nat room) ,(le k room) ,width-p (iani ,(bkM-nat f) ,(le f frame-end)))
					(iand (Lsyl (iand (iand ,core ,(given-of 'nat-q)) ,(given-of 'back)) anl)
						(iand (iand ,(post 0) ,(post count)) ,(text `(Lsyl bls_textStays (iand (Lsyl ,core anl) ,(post 0))) post))))))
				,(needs items (append keyed (list (cons '(base O) (fst here)) (cons '(apart) (snd here)) (cons '(load A "pos") (core-of core 'pos)) (cons (list 'load 'A (str block "-frame")) (given-of 'word)))))))))
		# `blp_ok` with at most TO steps in place of FROM, by P; NATS prove that the arguments are numbers
		(define (more-steps from to nats p)
			`(Lmpd ,p (Lsyl (!! blr_more g j hM ,(bkM-nat to) ,(bkM-nat from) ,(le from to)) (iand (Lsyl ,(string->symbol (str "blr_args" (number->string (length nats)))) ,(foldr (λ (x r) (if r `(iand ,x ,r) x)) #false nats)) ,(given-of 'nat-n)))))
))
