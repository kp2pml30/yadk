# The start of a block changes no name: only its number is a new one, later than all before
(define-library (backend baseline proof namesgo)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx text terms) open)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof made) on from same sym cases)
		(only (backend baseline proof calms) own-far own-spans far-writes)
		(only (backend baseline proof lasting) stay-in spare-in)
		(prefix (only (backend baseline proof blockslo) F) backend/baseline/proof/blockslo:)
		(prefix (only (backend baseline proof entering) F) backend/baseline/proof/entering:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/namesgo"))
		(import-unit F backend/baseline/proof/blockslo:F)
		(import-unit F backend/baseline/proof/entering:F)
		(define (str . parts) (foldr string-append "" parts))
		(define V 'xSetS)
		(define pair `(xSetP ,V ,V))
		(define (nat-of p) `(Lsyl anl (Lsyl anr (Lsyl blm_loadBits ,p))))

		# --What stays
		(define begin-writes '(("blocks-seen" "shift") ("body" "scope")))
		(define spans (append own-spans '(("known" "arena") ("scope" "wide") ("blocks-end" "blocks-seen"))))
		(define started #"(bls_order A B C O S /\ blm_same (blr_beginning A B C S) M N)")
		(theorem F blp_beginFar ((A B C O S class)) (str "bls_order A B C O S -> " (own-far "(blr_beginning A B C S)" spans))
			(foldr (λ (x r) (let ((one (far-writes (list x) begin-writes))) (if r `(iand ,one ,r) one))) #false spans))
		(define (apart p) `(iand (Lsyl anl ,p) (iand (Lsyl blp_beginFar (Lsyl anl ,p)) (Lsyl anr ,p))))
		(define (stays p f span load) (stay-in spans (apart p) f span load))
		(define (far p span) (spare-in spans (apart p) span))
		(theorem F blp_beginRestored ((M N A B C O S class) (bound s x w v set)) (str started " -> blr_restored M N A")
			(named `(Lsyl (!! blr_restoredOf s) (iand (Lsyl (!! blr_knownFar x w v) (iand anl (iand ,(far 'Lid 3) anr))) (!! iald s (exp ,(stays 'anl "scope" 4 'anr)))))))

		# --The numbers only grow
		(theorem F blp_nextLater ((D class)) "pNat D -> ~ paLT (pAdd D u1) D" (proof (by lia)))
		(theorem F blp_laterNat ((D class)) "pNat D -> pNat (pAdd D u1)" (proof (by lia)))
		(theorem F blp_sameNext ((M Q C D Z class)) #"(mem_raw_loadRel M Q u8 C /\ mem_raw_loadRel M Q u8 D) /\ paLT (pAdd C u1) Z -> paLT (pAdd D u1) Z"
			`(mpbid ,(congr 'congr_paLT '(Lsyl Taddeq1 (sylc abp_loadUniq anll anlr)) same) anr))
		(define begun #"(blr_begins M N A Nb L /\ blr_fresh M A L E)")
		(theorem F blp_beginNumbered ((M N A Nb L E class) (bound s c a d set)) (str begun " -> blr_numbered M N A")
			(named (open '(Lsyl anr anr) (list '(s c) (open '(Lsyl anr (Lsyl (!! blp_beginsCounts a d) (Lsyl anl anl))) (list '(d)
				(let* ((last (on 'anr 'anl)) (nat (nat-of last)))
					`(Lsyl blr_numberedIn (iand (iand ,last ,(on 'anr 'anr 'anl)) (iand (iand ,nat (Lsyl blp_nextLater ,nat))
						(iand (Lsyl blp_laterNat ,nat) (Lsyl blp_sameNext (iand (iand ,(from 1 'anr 'anl 'anr 'anl) ,last) ,(from 1 'anr 'anl 'anr 'anr))))))))))))))
		(theorem F blp_beginWider ((M N A B C O S Y class) (bound t c x set)) (str started #" /\ blr_room M A Y -> blr_wider M N A")
			(named `(Lmpd (Lsyl (!! blr_roomOut t) anr) (!! opsElim t (exp
				(Lsyl blr_widerIn (iand (iand ,(on 'anr 'anl) ,(stays (on 'anl 'anl) "block-count" 5 (on 'anr 'anl))) (iand ,(nat-of (on 'anr 'anl)) (Lsyl ordIrrefl ,(nat-of (on 'anr 'anl)))))))))))

		# --All that is known
		(theorem F blp_beginRanked ((M N A B C O S Nb L E Y class) (bound s l x y n i j k w v z a c d t set) (hM "xSet M") (hN "xSet N") (hY "xSet Y"))
			(str "(" started #" /\ " begun #") /\ pr M Y e. blr_lispRanked A -> (pr N Y e. blr_lispRanked A /\ (blr_widens M N A /\ blr_typesStay M N A)) /\ blr_grown M N A")
			# opened: 1 the names of rank 2
			(let* ((was '(Lsyl (!! blr_rankOut n x hM hY) anr)) (rank `(Lsyl (bi1i (!! blr_rankedIs s l x y hM hY)) ,(fst was)))
					(grown `(iand (Lsyl (!! blp_beginNumbered s c a d) ,(on 'anl 'anr)) (Lsyl (!! blp_beginWider t c x) (iand ,(on 'anl 'anl) ,(snd rank)))))
					(again `(Lsyl (blr_rankedAgain hM hN hY) (iand (iand ,(fst was) (Lsyl (!! blp_beginRestored s x w v) ,(on 'anl 'anl))) ,grown))) (start (from 1 'anl 'anl))
					(keep `(Lsyl (!! blr_lispKeep z i j k w ,V)
						(iand (iand (Lsyl anl ,start) (iand (iand ,(far start 0) (iand ,(far start 1) ,(far start 2))) (Lsyl anr ,start))) (iand ,(on 'anr 'anr 'anl) ,(on 'anr 'anr 'anr 'anl))))))
				(named `(iand ,(open (snd was) (list '(n x)
					`(iand (Lsyl (!! blr_rankIn i j hN hY ,V ,V) (iand (Lsyl ,again anl) (iand ,(on 'anr 'anl) (iand ,(fst keep) ,(on 'anr 'anr 'anr))))) ,(snd keep)))) ,grown))))

		# --The pair of such an item
		(theorem F blp_enLow ((E class) (h f e x v l set) (bound h2 f2 e2 x2 b2 n w set)) #"pr (pr h (blt_with f e x)) v e. blp_en E /\ blt_starts f l -> v = h"
			(let* ((eq `(xInjD ,V (xSetP ,V ,pair) ,V (xSetP ,V ,pair) ,(on 'anr 'anl))) (first (fst `(xInjD ,V ,pair ,V ,pair ,(snd eq)))))
				(named (open `(Lsyl (!! blp_enAll h2 f2 e2 x2 b2 n w) (mpbid (Lsyl blp_enIs (La1i (iani (xSetP ,V (xSetP ,V ,pair)) xSetS))) anl)) (list '(h2 f2 e2 x2 b2)
					(cases (on 'anr 'anr) (list
						(tr (on 'anr 'anr) (sym `(Lsyl ,(fst eq) anl)))
						`(sylc absurd (Lsyl blp_notFirst ,(on 'anr 'anl)) (mpbid (Lsyl blp_startsT (Lsyl ,first anl)) ,(from 2 'anr))))))))))
		(theorem F blp_knownFor ((N K H Ev class)) "K = H -> (pr N K e. Ev <-> pr N H e. Ev)" (proof (by congr)))
		# INTO from both that the memory has grown, and the names and types of rank 2 with it
		(define (names-go into)
			(let ((got `(Lsyl (!! blp_beginRanked s1 l1 x1 y1 n1 i1 j1 k1 w1 v1 z1 a1 c1 d1 t1 ,V ,V ,V)
						(iand (iand (iand anl ,(on 'anr 'anr 'anr 'anl)) (iand ,(on 'anr 'anr 'anr 'anr) ,(on 'anr 'anr 'anl 'anr))) ,(on 'anr 'anl 'anl)))))
				(named (foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (iand (mpbird (Lsyl blp_knownFor (Lsyl (!! blp_enLow h2 f2 e2 x2 b2 n2 w2) (iand ,(on 'anr 'anl 'anr) ,(on 'anr 'anr 'anl 'anl)))) ,(fst (fst got)))
						,(into (snd got) (snd (fst got)))))
					'(m n h f e x v l)))))
		(theorem F pub blp_lispNamesGo ((A B C O S Nb E class)) "bls_order A B C O S -> blr_namesGo A B C S Nb (blr_lispRanked A) (blr_later A) (blp_en E)"
			(names-go (λ (grown calm) `(Lsyl (bi2i (blr_laterIs ,V ,V ,V)) ,grown))))
		(theorem F pub blp_lispNamesGrow ((A B C O S Nb E class)) "bls_order A B C O S -> blr_namesGo A B C S Nb (blr_lispRanked A) (blr_lispGrows A) (blp_en E)"
			(names-go (λ (grown calm) `(Lsyl (blr_lispGrowsIn ,V ,V ,V) (iand ,grown ,calm)))))
	))
