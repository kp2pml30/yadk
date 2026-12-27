# The two 56-byte records are at offsets 0 and 64 in the 128-byte push area.
(define-library (frontend lisp reader proof armpush)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (backend object proof simtac) congr)
		(only (model amd64 mem sem) bkM-add bkM-mul)
		(only (frontend sx baseline proof blocks) number-text)
		(prefix (only (frontend lisp reader proof armfinish) F) frontend/lisp/reader/proof/armfinish:)
		(prefix (only (frontend lisp reader proof armways) F) frontend/lisp/reader/proof/armways:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/armpush"))
		(import-unit F frontend/lisp/reader/proof/armfinish:F)
		(import-unit F frontend/lisp/reader/proof/armways:F)
		(define str string-append)
		(theorem F lrlPushEnds ((U class))
			#"pNat U -> (pNat (pAdd U mz) /\ ~ paLT (pAdd U mz) U) /\ (pNat (pAdd U u80) /\ ~ paLT (pAdd U u80) (pAdd U mz))"
			(proof (by lia)))
		(define (record i p)
			(zip (λ (k v) (let ((j (+ i k)))
				(str "mem_raw_loadRel m " (if (= j 0) "u" (str "(pAdd u " (number-text j) ")")) " u8 " v)))
				'(0 8 16 24 32 40 48) (list "mz" p "g" "k" "(ms f)" "mz" "mz")))
		(define loads (foldr (λ (x r) (if r (str "(" x #" /\ " r ")") x)) #false (append (record 0 "p") (record 64 "r"))))
		(define (plus-slot nu k)
			`(mEqTrd (Daddass ,nu (La1i ,(nat 64)) (La1i ,(nat k))) (La1i (Taddeq2 ,(bkM-add 64 k)))))
		(define (address eq load) `(mpbird ,(congr 'congr_mem_raw_loadRel refl eq refl refl) ,load))
		(define (after i p) (if (= i 0) p (after (- i 1) (snd p))))
		(define (holds second nu words)
			(define (slot i)
				(let* ((j (if second (+ i 7) i)) (p (after j words)) (load (if (= j 13) p (fst p))))
					(if (and second (> i 0)) (address (plus-slot nu (* 8 i)) load) load)))
			`(Lsyl (lrl_holdsWords ,(num-set 0) xSetS xSetS xSetS lrlNextNameSet ,(num-set 0) ,(num-set 0))
				(iand ,(if second `(sylc pAddNat ,nu (La1i ,(nat 64))) nu)
					,(foldr (λ (i r) (if r `(iand ,(slot i) ,r) (slot i))) #false '(0 1 2 3 4 5 6)))))
		(theorem F pub lrl_choicePushed ((P L R M A Q O Y T F U K class) (b o p y q v w s d r u set) (bound m h i j n z a l g k f x set) (hA "xSet A") (hK "pNat K"))
			(flat (str #"(((lrl_goesOn P L R A Q O Y T F o w K b /\ o = lra_st (pr h i) j n z a l) /\
				  (w = pAdd d v /\ lrl_does M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) u2 p g k f x y h d)) /\
				lrl_working P L M A Q O Y T F U (pr (ms f) (pr (ms f) q)) q v w s i (lra_one f (lra_let f (ll_isFalse x) j)) n z a l) /\
				((((pNat A /\ pNat Q) /\ lrl_stack M (lrc_todos A Q) u s) /\
				  (~ paLT (lrc_consts_at A Q) (pAdd u u80) /\ mem_raw_loadRel M (pAdd p u10) u8 r)) /\
				 (blm_same (blm_and (blm_span (pAdd A blf_reader_todo) (pAdd A blf_reader_todos)) (blm_span (pAdd u mz) (pAdd u u80))) M m /\
				  (lrc_top m A (pAdd u u80) /\ " loads "))) -> blp_ok P L R lrc_next m (sxd_from1 (cgr_w A mz)) b (lrl_left Q w K)"))
			(let* ((old (fst 'anr)) (post (snd 'anr)) (words (snd (snd post))) (stack (snd (fst old))) (bound (fst (snd old)))
					(from `(Lsyl lrl_stackFrom ,stack)) (nu (snd (fst from))) (ends `(Lsyl lrlPushEnds ,nu))
					(span `(Lsyl lrlItemSpans (iand ,(fst (fst old)) (iand (iand ,nu ,(snd from)) (iand ,(fst ends) (iand ,(snd ends) ,bound))))))
					(ptr (address `(La1i (Taddeq2 ,(bkM-mul 8 2))) (snd (snd old))))
					(eq (plus-slot nu 64)) (top `(mpbird ,(congr 'congr_mem_raw_loadRel refl refl refl eq) ,(fst (snd post)))))
				`(Lsyl (!! lrl_choiceNext m h i j n z a l g k f x hA hK) (iand anl (iand
					(iand (iand ,(fst post) ,span) (iand (iand ,nu ,stack) ,ptr))
					(iand (iand ,top (Lsyl lrlAboveSame (iand ,(sym eq) ,bound))) (iand ,(holds #false nu words) ,(holds #true nu words))))))))
))
