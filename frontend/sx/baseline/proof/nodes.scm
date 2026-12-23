# How values get into a store, and which changes of it keep them
(define-library (frontend sx baseline proof nodes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof trees) F) frontend/sx/baseline/proof/trees:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/nodes"))
		(import-unit F frontend/sx/baseline/proof/trees:F)
		(define V 'xSetS)
		(def F skt_free ((H O class) (dummy t q u set)) wff #"~ E. t E. q E. u skt_node H O t q u")
		(theorem F sktFreeAt ((H O class) (bound t q u set)) #"skt_free H O <-> ~ E. t E. q E. u skt_node H O t q u" (named '(ibii Lid Lid)))
		(theorem F sktNodeAt ((H O T R S class) (bound d set))
			#"skt_node H O T R S <-> (pNat T /\ (pNat R /\ paLT R u100)) /\ E. d (skv_obj H O R u8 S d /\ mem_raw_loadRel d mz u8 (pAdd (pMul u100 T) R))" (named '(ibii Lid Lid)))
		# the goal E. D P from P with D = E, and E = a term that SET proves to be a set in the context
		(define (put-in d e set body) `(!! opsUse ,e ,set ,(put-as d V body)))
		(define put-eq `(mEqTrd anr ,(snd (up 1))))
		(theorem F sktNodeIs ((H O T R S class) (bound d set)) #"skt_node H O T R S -> E. d skv_is H O (yo_object yo_refKind R u8 S d)"
			(map-ex '(d) 'anr (pth 'anr 'anl 'anr)))
		(theorem F sktSome ((H O V class) (bound e f set)) #"skv_is H O V -> E. e pr O e e. H"
			(put-in 'e 'f 'skv_set `(mpbird (Lsyl sktInC (Lsyl xEq2 ,put-eq)) (Lsyl skv_val ,(up 2)))))
		(theorem F sktFreeNew ((H R B O G class) (bound t q u d e f set)) #"yo_makes H R B O G /\ ~ (R = mz /\ B = mz) -> skt_free H O"
			`(Lsyl (bi2i (!! sktFreeAt t q u)) (mtd
				,(el2 'anl `(exp (sylc absurd ,(snd (up 1)) ,(fst 'anr))) `(exp ,(pth 'anr 'anr 'anl 'anr)))
				,(case-ex '(t q u) (uses '(d) '(Lsyl (!! sktNodeIs d) anr) '(Lsyl (!! sktSome e f) anr))))))
		(theorem F pub skt_freeNew ((H R B O G class)) #"yo_makes H R B O G /\ ~ (R = mz /\ B = mz) -> skt_free H O" (named 'sktFreeNew))
		(theorem F sktNodeThere1 ((G O T R S X W class) (bound d set)) #"~ O = X /\ skt_node G O T R S -> skt_node (yb_set G X W) O T R S"
			`(Lsyl (bi2i (!! sktNodeAt d)) (iand (Lsyl anl (Lsyl (bi1i (!! sktNodeAt d)) anr)) ,(map-ex '(d) '(Lsyl anr (Lsyl (bi1i (!! sktNodeAt d)) anr))
				`(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl skv_there (iand ,(fst (up 1)) ,(pth 'anr 'anl 'anr)))) ,(snd 'anr))))))
		(theorem F sktNodeThere ((G O T R S X W class)) #"~ O = X /\ skt_node G O T R S -> skt_node (yb_set G X W) O T R S" (named 'sktNodeThere1))
		(theorem F sktNotIt ((H O class) (bound o t q u set)) #"skt_free H O /\ skt_node H o t q u -> ~ o = O"
			`(mtd (Lsyl (bi1i (!! sktFreeAt t q u)) anl)
				(exp (Lsyl (!! iex t) (Lsyl (!! iex q) (Lsyl (!! iex u) ,(renamed '((o . anr)) (λ (lf rl eq) (lf '(skt_node H o t q u) (snd (up 1)))))))))))
		(theorem F sktKeepsSet ((H G O X class) (bound o t q u set)) #"skt_keeps H G /\ skt_free H O -> skt_keeps H (yb_set G O X)"
			`(Lsyl (bi2i (!! sktKeepsAt o t q u)) (!! iald o (!! iald t (!! iald q (!! iald u (exp
				(Lsyl sktNodeThere (iand (Lsyl (!! sktNotIt o t q u) (iand ,(snd (up 1)) anr)) (sylc (!! skt_keep o t q u) ,(fst (up 1)) anr))))))))))
		(theorem F pub skt_keepsSet ((H G O X class)) #"skt_keeps H G /\ skt_free H O -> skt_keeps H (yb_set G O X)" (named 'sktKeepsSet))
		(theorem F pub skt_keepsRef ((H class)) #"skt_keeps H H" 'sktKeepsRef)
		(theorem F sktLoadC ((D W X class)) #"W = X -> (mem_raw_loadRel D mz u8 W <-> mem_raw_loadRel D mz u8 X)" (proof (by congr)))
		(theorem F pub skt_nodeSet ((G O T R S D W class))
			#"((xSet O /\ (xSet S /\ xSet D)) /\ (pNat T /\ (pNat R /\ paLT R u100))) /\ (mem_raw_loadRel D mz u8 W /\ W = pAdd (pMul u100 T) R) -> skt_node (yb_set G O (yo_object yo_refKind R u8 S D)) O T R S"
			(let* ((w (up 2)) (o (pth w 'anl 'anl 'anl)) (s (pth w 'anl 'anl 'anr 'anl)) (d (pth w 'anl 'anl 'anr 'anr)))
				(named `(Lsyl (bi2i (!! sktNodeAt q1)) (iand ,(pth 'anl 'anr) ,(put-in 'q1 'q2 (pth 'anl 'anl 'anr 'anr) (renamed `((q1 . ,put-eq)) (λ (lf rl eq)
					(rl '(and (skv_obj (yb_set G O (yo_object yo_refKind R u8 S D)) O R u8 S q1) (mem_raw_loadRel q1 mz u8 (pAdd (pMul u100 T) R)))
						`(iand (iand (iand ,o (iand (iand (Lsyl abpD_natSet ,(pth w 'anl 'anr 'anr 'anl)) (La1i ,(num 8))) (iand ,s ,d)))
								(Lsyl skv_here (iand ,o (Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet ,d)))))))
							(mpbid (Lsyl sktLoadC ,(pth w 'anr 'anr)) ,(pth w 'anr 'anl))))))))))))
))
