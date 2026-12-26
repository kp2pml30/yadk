# A constant more: the record of X for the slot S is written from the cursor U to E. The state then has that constant too
(define-library (frontend lisp reader proof adds)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V)
		(only (backend baseline proof blocks) mm0-name)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof orders) between)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof frees) joined far-of less-of fixed slot symbol)
		(prefix (only (frontend lisp reader proof frees) F) frontend/lisp/reader/proof/frees:))
	(export F spans ordered by-ends)
	(begin
		(define F (unit "frontend/lisp/reader/proof/adds"))
		(import-unit F frontend/lisp/reader/proof/frees:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# -- What the way of `constant`, the blocks before it and the copy of octets change
		(define spans '(("count" "primitives") ("const" "consts") ("slots" "blocks") ("const-frame" "bind-frame") ("octets-frame" "is-frame") (U E)))
		(define (end-text e) (if (symbol? e) (symbol->string e) (str "(pAdd A blf_reader_" (mm0-name e) ")")))
		(define (nested xs) (if (null? (cdr xs)) (car xs) (str "(blm_and " (car xs) " " (nested (cdr xs)) ")")))
		(def F lrc_adds ((A U E class)) class (nested (map (λ (s) (str "(blm_span " (end-text (car s)) " " (end-text (cadr s)) ")")) spans)))
		(define behind (between F "lrc_adding" '((U consts_at #false) (E U out) (Z out #false))))
		(define F (car behind)) (define ordered (cadr behind)) (define by-ends (caddr behind))
		(theorem F lrc_addsFar ((A Q U E Z class)) (str ordered " -> blm_far (lrc_adds A U E) (lrc_fixed A)") (far-of by-ends spans #false fixed))
		(theorem F lrc_addsBefore ((A Q U E Z class)) (str ordered " -> blm_far (lrc_adds A U E) (blm_span (lrc_consts_at A Q) U)") (far-of by-ends spans #false '((consts_at U))))
		(theorem F lrc_addsNodes ((A Q U E Z class)) (str ordered " -> blm_far (lrc_adds A U E) (blm_span (lrc_nodes A Q) (lrc_symbols A Q))") (far-of by-ends spans #false '((nodes symbols))))
		(theorem F lrc_addsLess ((A Q U E Z class) (hZ "xSet Z")) (str ordered " -> blm_less (lrc_adds A U E) (blm_span A Z)") (less-of by-ends spans #false 'Z 'hZ))
		(theorem F lrc_addsSymbols ((A Q U E Z class)) (str ordered " -> blm_far (lrc_adds A U E) (lrc_inSymbols A Q blf_symbol_slot blc_size_symbol)")
			`(Lsyl lrcFarFlip ,(joined 'blm_farBoth (map (λ (s) (far-of by-ends '() (list slot symbol) (list s))) spans))))

		# -- With more constants the words of the symbols and primitives are as before
		(theorem F lrcLessSet ((G K class) (s d set)) #"lrc_less G K /\ pr s d e. G -> pr s d e. K" '(Lmpd anr (Lsyl lrcLessUse anl)))
		(define F (lifted F 'lrcLessClass '(G K) '((s set)) '((d D)) (λ (d) (str #"lrc_less G K /\ pr s " d " e. G -> pr s " d " e. K")) 'lrcLessSet))
		(theorem F lrcSlotMore ((X G K D class) (hD "xSet D")) #"lrc_less G K /\ lrc_slotOf X G D -> lrc_slotOf X K D"
			(named '(Lmpd anr (!! eximd s (exp (iand anrl (Lsyl (lrcLessClass hD) (iand anll anrr))))))))
		(theorem F lrc_knownMore ((M A Q Y G K class)) #"lrc_less G K /\ lrc_known M A Q Y G -> lrc_known M A Q Y K"
			(let ((old '(Lmpd anr (Lsyl (!! eal w) (Lsyl (!! eal v) (Lsyl anr anl))))))
				(named `(!! iald v (!! iald w (exp (iand ,(fst old) (Lmpd ,(snd old) (!! eximd x (exp (iand anrl (Lmpd anrr (eord (exp (orld anr))
					(exp (orrd (Lsyl (imp (!! eximd d (exp (iand anrl (Lsyl (lrcSlotMore xSetS) (iand anl anrr)))))) (iand ,(on 'anl 'anl 'anl 'anl) anr)))))))))))))))))
		(theorem F lrc_primsMore ((M A G K class)) #"lrc_less G K /\ lrc_prims M A G -> lrc_prims M A K"
			(named `(!! iald n (exp (Lmpd (Lmpd anr (Lsyl (!! eal n) (Lsyl anr anl))) (!! eximd x (exp (iand anrl (Lmpd anrr (eord (exp (orld anr))
				(exp (orrd (Lsyl (lrcSlotMore ,(pS (num 6) V)) (iand ,(on 'anl 'anl 'anl 'anl) anr))))))))))))))

		# -- The state with 1 constant more
		(define (given-text s x j i u e)
			(str #"((lrc_ready P L M A Q R /\ lrc_has M A Q Y T G " s " " j #") /\ lrc_field M A blf_reader_const " u #") /\ (((pNat " e #" /\ ~ paLT " e " " u #") /\ ~ paLT (lrc_out A Q) " e #") /\ (pNat " i #" /\ ~ paLT " i " (ms " s ")))"))
		(define (put-text s x j i u e)
			(str "(blm_same (lrc_adds A " u " " e #") M N /\ (lrc_field N A blf_reader_const " e #" /\ lrc_field N A blf_reader_slots (ms " s #"))) /\ blv_slot N (lrc_names Y) G (blv_at " u " " j ") " s " " x " (blv_at " e " " i ")"))
		(define (all-text . xs) (str "(" (apply given-text xs) #") /\ (" (apply put-text xs) ")"))
		(define (new-text s x j i u e) (str "lrc_has N A Q Y T (lrc_plus G " s " " x ") (ms " s ") " i))
		(define six '("s" "x" "j" "i" "u" "e"))
		(define all (apply all-text six))
		(theorem F lrcFilledC ((M A Q Y G S J U V class)) "U = V -> (lrc_filled M A Q Y G S J U <-> lrc_filled M A Q Y G S J V)" (proof (by congr)))
		(theorem F lrc_filledAt ((M A Q Y T G S J U class)) #"lrc_has M A Q Y T G S J /\ lrc_field M A blf_reader_const U -> lrc_filled M A Q Y G S J U"
			(named `(Lmpd ,(on 'anl 'anr 'anr) (!! opsElim u (exp (mpbid (Lsyl lrcFilledC (Lsyl (imp abp_loadUniq) (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anl 'anr)))) anr))))))
		(theorem F lrc_hasParts ((M A Q Y T G S J class)) #"lrc_has M A Q Y T G S J -> ((lrc_fields M A Q /\ lrc_text M A Q T) /\ lrc_words Y) /\ (lrc_known M A Q Y G /\ lrc_prims M A G)" (named '(iand anl (Lsyl anl anr))))
		(define ready (on 'anl 'anl 'anl 'anl)) (define has (on 'anl 'anl 'anl 'anr)) (define parts `(Lsyl lrc_hasParts ,has)) (define const-u (on 'anl 'anl 'anr)) (define e-in (on 'anl 'anr 'anl)) (define i-in (on 'anl 'anr 'anr))
		(define same-mem (on 'anr 'anl 'anl)) (define fields (on 'anr 'anl 'anr)) (define slot-put (on 'anr 'anr))
		(define filled `(Lsyl lrc_filledAt (iand ,has ,const-u))) (define sized `(Lsyl lrc_readyNats ,ready))
		(define classes '(P L M N A Q R Y T G class)) (define sets '(s x j i u e set))
		(define (order last) `(iand ,sized (iand ,(pth filled 'anl 'anr 'anl) (iand ,e-in ,last))))
		(define order-out (order `(iand (Lsyl lrc_nat_out ,sized) (Lsyl ordIrrefl (Lsyl lrc_nat_out ,sized)))))
		(define (put-lemma F name hyps claim proof) (add-theorem F name (append (list classes sets) hyps) (str all " -> " claim) proof))
		(define F
			(put-lemma F 'lrcAddInside '() "lrc_inside (lrc_adds A u e) M A Q"
				(named `(!! iald z (exp (Lsyl (lrc_addsLess xSetS) ,(let ((l (λ (p) `(Lsyl ,p anl)))) `(iand ,(l sized) (iand ,(l (pth filled 'anl 'anr 'anl)) (iand ,(l e-in) (Lsyl anr anr)))))))))))
		(define far-fixed `(Lsyl lrc_addsFar ,order-out))
		(define still `(iand (iand ,(fst sized) ,far-fixed) ,same-mem))
		(define less '(La1i lrc_lessMore))
		(define F
			(put-lemma F 'lrcAddFixed '((hA "xSet A")) #"(lrc_fields N A Q /\ lrc_text N A Q T) /\ lrc_words Y"
				`(iand (iand (Lsyl lrc_fieldsStays (iand ,still ,(pth parts 'anl 'anl 'anl)))
					(Lsyl (lrc_textStays hA) (iand (iand (iand ,still ,(snd sized)) lrcAddInside) ,(pth parts 'anl 'anl 'anr)))) ,(pth parts 'anl 'anr))))
		(define F
			(put-lemma F 'lrcAddKnown '() #"lrc_known N A Q Y (lrc_plus G s x) /\ lrc_prims N A (lrc_plus G s x)"
				`(iand (Lsyl lrc_knownMore (iand ,less (Lsyl lrc_knownStays (iand (iand (iand ,sized (Lsyl lrc_addsSymbols ,order-out)) ,same-mem) ,(pth parts 'anr 'anl)))))
					(Lsyl lrc_primsMore (iand ,less (Lsyl lrc_primsStays (iand ,still ,(pth parts 'anr 'anr))))))))
		(define F
			(lifted F 'lrcPlusRun '(O Y L K) '((n x set)) '((w W) (u U) (s S) (v V))
				(λ (w u s v) (str #"(lrc_less L K /\ (pNat n /\ (pr n x e. K /\ blv_slot O Y K " v " n x " w #"))) /\ (pNat " s #" /\ lrc_run O Y L n " u " " s " " v ") -> lrc_run O Y K (ms n) " u " " s " " w)) 'lrc_runPlus))
		(theorem F lrcAddFrom ((C U E class)) #"((pNat C /\ pNat U) /\ pNat E) /\ (~ paLT U C /\ ~ paLT E U) -> ~ paLT E C" 'lrcPartsUpTo)
		(define nat-s (pth filled 'anr 'anl 'anl 'anl)) (define nat-c `(Lsyl lrc_nat_consts_at ,sized)) (define u-from (pth filled 'anl 'anr 'anl))
		(define F
			(put-lemma F 'lrcAddFilled '() "lrc_filled N A Q Y (lrc_plus G s x) (ms s) i e"
				(named `(iand
					(iand ,fields (iand (iand ,(pth e-in 'anl 'anl) (Lsyl lrcAddFrom (iand (iand (iand ,nat-c ,(fst u-from)) ,(pth e-in 'anl 'anl)) (iand ,(snd u-from) ,(pth e-in 'anl 'anr))))) ,(snd e-in)))
					(iand (iand (iand (Lsyl pSuccNat ,nat-s) ,(fst i-in)) ,(snd i-in))
						(iand (Lsyl lrc_rowMore (iand ,(pth filled 'anr 'anr 'anl) ,nat-s))
							(Lsyl (lrcPlusRun ,(pS V V) (xSetP blm_addSet ,(num 0)) ,(num 0) ,(pS V V))
								(iand (iand ,less (iand ,nat-s (iand (La1i (lrc_plusIn xSetS xSetS)) (Lsyl lrc_slotLess (iand ,less ,slot-put)))))
									(iand (La1i ,(bkM-nat 0)) (Lsyl (!! lrc_runStays d xSetS xSetS xSetS)
										(iand (iand (iand ,sized ,(snd ready)) (iand ,same-mem (Lsyl lrc_addsBefore ,order-out))) ,filled)))))))))))
		(define F
			(put-lemma F 'lrcAdded '((hA "xSet A")) (apply new-text six)
				(named `(iand (lrcAddFixed hA) (iand lrcAddKnown (!! xPut w xSetS (mpbird (Lsyl lrcFilledC anr) (Lsyl lrcAddFilled anl))))))))
		(define F
			(lifted F 'lrcAddedAt '(P L M N A Q R Y T G) '((hA "xSet A")) `((s S ,nat-s) (x X) (j J ,(pth filled 'anr 'anl 'anl 'anr)) (i I ,(fst i-in)) (u U ,(fst u-from)) (e E ,(pth e-in 'anl 'anl))) (λ xs (str (apply all-text xs) " -> " (apply new-text xs))) '(lrcAdded hA)))
		(define seven '("S" "X" "J" "I" "U" "E"))
		(theorem F pub lrc_added ((P L M N A Q R Y T G S X J I U E class) (hA "xSet A") (hX "xSet X")) (str (apply all-text seven) " -> " (apply new-text seven)) '(lrcAddedAt hA hX))
))
