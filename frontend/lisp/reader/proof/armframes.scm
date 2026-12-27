# The physical stack below a popped item and the arguments saved across write-record
(define-library (frontend lisp reader proof armframes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) saved)
		(only (frontend lisp reader proof arena) by-parts)
		(prefix (only (frontend lisp reader proof workitem) F) frontend/lisp/reader/proof/workitem:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/armframes"))
		(import-unit F frontend/lisp/reader/proof/workitem:F)
		(define str string-append)
		(def F lrl_popped ((M A Q U S class)) wff
			#"((lrc_top M A U /\ pNat U) /\ ~ paLT (lrc_consts_at A Q) (pAdd U u40)) /\ lrl_stack M (lrc_todos A Q) U S")
		(define (slot i) (saved "reader_put" i))
		(define (load i v) (str "lrc_field M A " (number-text (slot i)) " " v))
		(def F lrl_savedArms ((M A P G K F class)) wff
			(str (load 1 "P") #" /\ (" (load 2 "G") #" /\ (" (load 3 "K") #" /\ " (load 4 "F") "))"))
		(define frame '("put-frame" "const-frame"))
		(define frames '(("words" steps_at)))
		(define todo '(("todo" "todos")))
		(define stack '((todos consts_at)))
		(define (keep nats same far spans c old)
			`(Lmpd ,old (Lsyl (!! blr_wordStays x9 blm_addSet) (iand ,same
				(iand ,((by-parts 'nat) nats c) ,((by-parts 'far-word) nats c far spans))))))
		(theorem F lrlPoppedKept ((D M N A Q class) (u s set))
			(flat #"(((pNat A /\ pNat Q) /\ blm_same D M N) /\
				blm_far D (blm_and (blm_span (pAdd A blf_reader_todo) (pAdd A blf_reader_todos)) (blm_span (lrc_todos A Q) (lrc_consts_at A Q)))) /\
				lrl_popped M A Q u s -> lrl_popped N A Q u s")
			(let* ((nats (fst (fst 'anl))) (same (snd (fst 'anl))) (far (snd 'anl)) (cursor (fst (fst 'anr))) (below (snd (fst 'anr)))
					(end `(Lsyl lrc_nat_consts_at ,nats)) (bound `(Lsyl lrlAboveLess (iand (iand (iand ,(snd cursor) ,end) ,refl) ,below)))
					(top (keep nats same `(Lsyl lrcFarLeft ,far) todo "todo" (fst cursor))))
				`(iand (iand (iand ,top ,(snd cursor)) ,below) (Lmpd (iand (iand ,same (Lsyl lrcFarRight ,far)) (iand ,end ,bound))
					(Lsyl anr (Lsyl lrlFarsEach ,(snd 'anr)))))))

		# The frame is spare, but unlike an arbitrary spare change it misses the whole work stack.
		(theorem F pub lrl_armFrame ((P L M N A Q O Y T F U C V W J Z B G K H X Y1 I S class) (h s i n x p u set) (hA "xSet A"))
			(flat #"(blm_same (blm_span (pAdd A blf_reader_put_frame) (pAdd A blf_reader_const_frame)) M N /\ lrl_popped M A Q u s) /\
				(lrl_working P L M A Q O Y T F U C h V W s i J n x Z B /\
				 lrl_does M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) u2 p G K H X Y1 I S) ->
				lrl_popped N A Q u s /\ (lrl_working P L N A Q O Y T F U C h V W s i J n x Z B /\
				 lrl_does N (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) u2 p G K H X Y1 I S)")
			(let* ((nats (fst `(Lsyl lrlItemBounds ,(fst 'anr)))) (same (fst 'anl))
					(less `(Lsyl blm_lessSpan (Lsyl blm_underRight ,((by-parts 'under) nats frame frames))))
					(far ((by-parts 'far) nats (list frame) (append todo stack))))
				`(iand (Lsyl lrlPoppedKept (iand (iand (iand ,nats ,same) ,far) ,(snd 'anl)))
					(Lsyl (lrl_itemSpare hA) (iand (iand (iand ,same ,less) ,(fst 'anr)) ,(snd 'anr))))))
		(theorem F pub lrl_armSaved ((P L M N A Q O Y T F U C V W J Z B E X G K H class) (h s i n x u set))
			(flat #"((lrl_working P L M A Q O Y T F U C h V W s i J n x Z B /\ pNat E) /\ blm_same (lrl_recordWrites A U E) M N) /\
				(lrl_popped M A Q u s /\ lrl_savedArms M A X G K H) -> lrl_popped N A Q u s /\ lrl_savedArms N A X G K H")
			(let* ((nats (fst `(Lsyl lrlItemBounds ,(fst (fst 'anl))))) (same (snd 'anl)) (far `(Lsyl lrl_workSpare ,(fst 'anl)))
					(saved-word (λ (i p) (keep nats same `(Lsyl lrcFarRight ,far) frames (slot i) p))) (words (snd 'anr)))
				`(iand (Lsyl lrlPoppedKept (iand (iand (iand ,nats ,same) (Lsyl lrcFarRight (Lsyl lrcFarLeft ,far))) ,(fst 'anr)))
					(iand ,(saved-word 1 (fst words)) (iand ,(saved-word 2 (fst (snd words)))
						(iand ,(saved-word 3 (fst (snd (snd words)))) ,(saved-word 4 (snd (snd (snd words))))))))))
))
