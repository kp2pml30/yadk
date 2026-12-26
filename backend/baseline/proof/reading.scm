# The head of a record is read as the format says, with the number of the steps
(define-library (backend baseline proof reading)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend baseline proof blocktac) walk-block block-number steps-of)
		(prefix (only (backend baseline proof counted) F) backend/baseline/proof/counted:)
		(prefix (only (backend baseline proof blocks) F) backend/baseline/proof/blocks:)
		(prefix (only (backend collector proof sizes) F) backend/collector/proof/sizes:)
		(prefix (only (backend collector proof clear) F) backend/collector/proof/clear:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/reading"))
		(import-unit F backend/baseline/proof/counted:F)
		(import-unit F backend/baseline/proof/blocks:F)
		(import-unit F backend/collector/proof/sizes:F)
		(import-unit F backend/collector/proof/clear:F)
		(define str string-append)

		(def F blr_low ((X class)) wff #"pNat X /\ paLT X u800000000000")
		(define count-at (number-text 152))
		(define rank-at (number-text 160))
		(def F blr_fields ((M A Q E C K class)) wff
			(str #"(mem_raw_loadRel M A u8 E /\ mem_raw_loadRel M (pAdd A u8) u8 Q) /\ (mem_raw_loadRel M (pAdd A " count-at #") u8 C /\ mem_raw_loadRel M (pAdd A " rank-at ") u8 K)"))
		(define behind (str "(pAdd A " (number-text 208144) ")"))
		(def F blr_readApart ((A Q E class)) wff (str "~ paLT Q " behind #" \/ ~ paLT A E"))
		(define end "(pAdd (pAdd Q u40) (pMul u8 W))")
		(def F blr_head ((M E Q O W class)) wff (str #"(pNat W /\ ~ paLT E " end #") /\ (mem_raw_loadRel M Q u8 O /\ mem_raw_loadRel M (pAdd Q u10) u8 W)"))
		(def F blr_ready ((M A Q E C K class)) wff #"((blr_low A /\ (pNat Q /\ blr_low E)) /\ blr_low C) /\ (blr_fields M A Q E C K /\ blr_readApart A Q E)")

		# --Sums and differences
		# A sum is a set, as in model/wasm/extended/sound/calls.scm
		(theorem F blr_finAt ((n v set) (bound a b set)) #"iterEdge n v (relationClass a b (finiteNat a)) <-> finiteNat n" '(relationAt @ a1d opsFiniteEq))
		(theorem F blr_plusFin ((a b c set)) #"zPlus a b c -> finiteNat b"
			'(Lsyl (bi1i (!! blr_finAt d1 d2)) @ ax_mp
				(iani (!! ax_gen e @ Lsyl (bi2i blr_finAt) finiteZero)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i blr_finAt) @ sylc finiteStep (Lsyl (bi1i blr_finAt) anll) anlr))
				foldInduction))
		(theorem F blr_setC ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F blr_addSet ((A B class)) #"xSet (pAdd A B)"
			'(cases
				(!! eex a @ !! eex b @ !! eex c @ Lsyl iex @ opsAddPick anll anlr (Lsyl blr_plusFin anr) anr)
				(mpbird
					(Lsyl blr_setC @ Lsyl (bi2i df_cleq) @ !! iald i @ ibid
						(syl5
							(Lsyl (eximi @ eximi @ eximi anl) (bi1i @ !! mBeta d1 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq))
							absurd)
						(La1i @ Lsyl (ax_mp tru (Lcom12 absurd)) (bi1i mEmptyBit)))
					(La1i (xSetN pZeroNat)))))
		(theorem F blr_wide ((X class)) #"pNat X /\ paLT X u800000000000 -> pNat X /\ paLT X u1000000000000" (proof (by lia :cert (#false ((0 1))))))
		(theorem F blr_bits ((X class)) #"blr_low X -> yb_bits u40 X" '(Lsyl obl_bits48 blr_wide))
		(theorem F blr_sum48 ((A K class)) #"(pNat A /\ paLT A u800000000000) /\ (pNat K /\ paLT K u800000000000) -> pNat (pAdd A K) /\ paLT (pAdd A K) u1000000000000"
			(proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F blr_sum ((A K class)) #"blr_low A /\ (pNat K /\ paLT K u800000000000) -> cgr_sum A K (pAdd A K)" `(iand ,same (Lsyl obl_bits48 blr_sum48)))
		(define minus #"((pNat Q /\ pNat D) /\ blr_low E) /\ pAdd Q D = E -> ")
		(theorem F blr_part ((Q D E class)) #"((pNat Q /\ pNat D) /\ (pNat E /\ paLT E u800000000000)) /\ pAdd Q D = E -> pAdd D Q = E /\ (pNat D /\ paLT D u800000000000)"
			(proof (by lia :cert (((0 1)) (#false ((0 1) (1 1)))))))
		(theorem F blr_diffLow ((Q D E class)) (str minus "blr_low D") '(Lsyl anr blr_part))
		(theorem F blr_diff ((Q D E class)) (str minus #"pAdd D Q = E /\ (yb_bits u40 E /\ yb_bits u40 D)")
			'(iand (Lsyl anl blr_part) (iand (Lsyl blr_bits anlr) (Lsyl blr_bits blr_diffLow))))

		# --What a record inside of the input gives
		(define inside (str #"((pNat Q /\ pNat W) /\ (pNat E /\ paLT E u800000000000)) /\ ~ paLT E " end " -> "))
		(theorem F blr_placeLow ((Q W E class)) (str inside #"(pNat Q /\ paLT Q u800000000000) /\ ~ paLT E Q") (proof (by lia :cert ((#false ((0 1) (1 1))) ((1 1))))))
		(theorem F blr_room ((Q W E D class)) (str #"((pNat Q /\ pNat W) /\ pNat D) /\ (pAdd Q D = E /\ ~ paLT E " end ") -> ~ paLT D u40") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F blr_past ((Q W E D B Z R class))
			(str #"(((pNat Q /\ pNat W) /\ (pNat D /\ pNat B)) /\ (pNat Z /\ pNat R)) /\ ((pAdd Q D = E /\ pAdd u40 B = D) /\ (paLT R u8 /\ pAdd (pMul u8 Z) R = B)) -> paLT Z W -> paLT E " end)
			(proof (by lia :cert ((0 -1) (1 -1) (2 -1) (3 1) (4 8)))))
		(theorem F blr_quoLow ((D B Z R class)) #"((pNat D /\ paLT D u800000000000) /\ (pNat B /\ (pNat Z /\ pNat R))) /\ (pAdd u40 B = D /\ pAdd (pMul u8 Z) R = B) -> paLT Z u10000000000000000"
			(proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F blr_atLeast ((B D class)) #"(pNat B /\ pNat D) /\ pAdd u40 B = D -> ~ paLT D u40" (proof (by lia :cert ((0 1)))))

		# --The store of the count changes no other word that is read
		(define counted-at (str "(pAdd A " count-at ")"))
		(theorem F blr_own ((A class)) (str "pNat A -> ~ paLT " counted-at #" (pAdd A u8) /\ ~ paLT (pAdd A " rank-at ") (pAdd " counted-at " u8)") (proof (by lia)))
		(theorem F blr_above ((A Q class)) (str #"(pNat A /\ pNat Q) /\ ~ paLT Q " behind " -> ~ paLT Q (pAdd " counted-at #" u8) /\ ~ paLT (pAdd Q u10) (pAdd " counted-at " u8)")
			(proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F blr_below ((A Q E W class))
			(str #"((pNat A /\ pNat Q) /\ (pNat E /\ pNat W)) /\ (~ paLT A E /\ ~ paLT E " end ") -> ~ paLT " counted-at #" (pAdd Q u8) /\ ~ paLT " counted-at " (pAdd (pAdd Q u10) u8)")
			(proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(define (clear b) (str "(~ paLT " b " (pAdd " counted-at #" u8) \/ ~ paLT " counted-at " (pAdd " b " u8))"))
		(theorem F blr_clear ((A Q E W class))
			(str #"((pNat A /\ pNat Q) /\ (pNat E /\ pNat W)) /\ (blr_readApart A Q E /\ ~ paLT E " end ") -> " (clear "Q") #" /\ " (clear "(pAdd Q u10)"))
			(let ((above `(Lsyl blr_above (iand ,(pth (up 1) 'anl 'anl) anr))) (below `(Lsyl blr_below (iand ,(pth (up 1) 'anl) (iand anr ,(pth (up 1) 'anr 'anr))))))
				`(Lmpd (Lsyl anl anr) (eord
					(exp (iand (orld ,(fst above)) (orld ,(snd above))))
					(exp (iand (orrd ,(fst below)) (orrd ,(snd below))))))))

		# --The way through the block
		(define has #"(yb_layout P L /\ pr I (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) blb_next_record) e. P)")
		(define given (str "(" has #" /\ ((blr_ready M A Q E C K /\ ~ K = u2) /\ (blr_head M E Q O W /\ pNat N)))"))
		(define (stored m) (str "mem_raw_storeRel M " counted-at " u8 (pAdd C u1) " m))
		(define next "bln_next_record_235")
		(define (goes-on m) (str "blp_ok P L R " next " " m " (sxd_from1 (cgr_w A (cgr_w Q (cgr_w W (cgr_w O mz))))) b N"))
		(define (done n) (str "blp_ok P L R I M (sxd_from1 (cgr_w A mz)) b " n))
		# the parts of GIVEN, from a proof of it
		(define (parts g)
			(define (of . path) (apply pth (cons g path)))
			(define places (of 'anr 'anl 'anl 'anl))
			(define fields (of 'anr 'anl 'anl 'anr 'anl))
			(list
				(cons 'layout (of 'anl 'anl)) (cons 'block (of 'anl 'anr)) (cons 'low-a (pth places 'anl 'anl)) (cons 'nat-a (pth places 'anl 'anl 'anl))
				(cons 'nat-q (pth places 'anl 'anr 'anl)) (cons 'low-e (pth places 'anl 'anr 'anr)) (cons 'nat-e (pth places 'anl 'anr 'anr 'anl))
				(cons 'low-c (pth places 'anr)) (cons 'end-at (pth fields 'anl 'anl)) (cons 'place-at (pth fields 'anl 'anr)) (cons 'count-at (pth fields 'anr 'anl))
				(cons 'rank-at (pth fields 'anr 'anr)) (cons 'apart (of 'anr 'anl 'anl 'anr 'anr)) (cons 'rank (of 'anr 'anl 'anr))
				(cons 'nat-w (of 'anr 'anr 'anl 'anl 'anl)) (cons 'fits (of 'anr 'anr 'anl 'anl 'anr)) (cons 'op-at (of 'anr 'anr 'anl 'anr 'anl))
				(cons 'words-at (of 'anr 'anr 'anl 'anr 'anr)) (cons 'nat-n (of 'anr 'anr 'anr))))
		(define (small n) `(La1i (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 47)))))
		(define work
			#"((pNat D /\ pAdd Q D = E) /\ (pNat B /\ pAdd u40 B = D)) /\ (cgr_shr u8 B Z /\ ~ paLT Z W)")
		(define way
			(let* ((ps (parts '(Lsyl anl anl))) (the (λ (k) (cdr (assq k ps)))) (stored '(Lsyl anl (Lsyl anr anl))) (w (λ path (apply pth (cons '(Lsyl anr (Lsyl anr anl)) path))))
					(sum (λ (low n) (list 'blr_addSet `(Lsyl blr_sum (iand ,low ,(small n))))))
					(nat-at `(sylc pAddNat ,(the 'nat-a) (La1i ,(bkM-nat 152))))
					(kept (λ (nat-b clear load) (mps 'abp_loadKeep nat-at nat-b clear stored load)))
					(own `(Lsyl blr_own ,(the 'nat-a)))
					(clear `(Lsyl blr_clear (iand (iand (iand ,(the 'nat-a) ,(the 'nat-q)) (iand ,(the 'nat-e) ,(the 'nat-w))) (iand ,(the 'apart) ,(the 'fits)))))
					(low-q (fst `(Lsyl blr_placeLow (iand (iand (iand ,(the 'nat-q) ,(the 'nat-w)) ,(the 'low-e)) ,(the 'fits)))))
					(d `(iand (iand (iand ,(the 'nat-q) ,(w 'anl 'anl 'anl)) ,(the 'low-e)) ,(w 'anl 'anl 'anr)))
					(b `(iand (iand (iand (La1i ,(bkM-nat 64)) ,(w 'anl 'anr 'anl)) (Lsyl blr_diffLow ,d)) ,(w 'anl 'anr 'anr))))
				`((3 . ,(sum (the 'low-a) 8)) (4 hQ ,(the 'place-at)) (6 . ,(sum (the 'low-a) 152)) (7 . ,(sum (the 'low-a) 152)) (8 hC ,(the 'count-at))
					(10 . ,(sum (the 'low-c) 1)) ((store 6) hM2 ,stored) (11 hE ,(kept (the 'nat-a) `(orrd ,(fst own)) (the 'end-at)))
					(12 hD (Lsyl blr_diff ,d)) (14 no (Lsyl blr_atLeast (iand (iand ,(w 'anl 'anr 'anl) ,(w 'anl 'anl 'anl)) ,(w 'anl 'anr 'anr))))
					(16 . ,(sum low-q 16)) (17 hW ,(kept `(sylc pAddNat ,(the 'nat-q) (La1i ,(bkM-nat 16))) (snd clear) (the 'words-at)))
					(18 hB (Lsyl blr_diff ,b)) (19 hZ ,(w 'anr 'anl)) (20 no ,(w 'anr 'anr)) (21 hO ,(kept (the 'nat-q) (fst clear) (the 'op-at)))
					(23 . ,(sum (the 'low-a) 160)) (24 hK ,(kept `(sylc pAddNat ,(the 'nat-a) (La1i ,(bkM-nat 160))) `(orld ,(snd own)) (the 'rank-at)))
					(26 no ,(the 'rank)))))
		(define steps (steps-of "next-record" way))
		(define (after n) (if (= n 0) "N" (str "(ms " (after (- n 1)) ")")))
		(theorem F blr_way ((P L R I M A Q E C K O W N M2 D B Z class) (b set) (hM #"xSet M") (hA #"xSet A") (hQ #"xSet Q") (hE #"xSet E") (hC #"xSet C")
				(hK #"xSet K") (hO #"xSet O") (hW #"xSet W") (hM2 #"xSet M2") (hD #"xSet D") (hB #"xSet B") (hZ #"xSet Z"))
			(str given #" /\ (" (stored "M2") #" /\ (" work ")) -> " (goes-on "M2") " -> " (done (after steps)))
			(let ((ps (parts '(Lsyl anl anl)))) (walk-block "next-record" (cdr (assq 'layout ps)) 'hM '(hA) (cdr (assq 'block ps)) way)))

		(theorem F blr_steps ((N class)) (str "pNat N -> " (after steps) " = pAdd " (number-text steps) " N") (proof (by lia)))
		(theorem F blr_bits64 ((X class)) #"yb_bits u40 X -> yb_bits (pMul u8 u8) X" `(mpbird ,(congr 'congr_yb_bits `(La1i ,(bkM-mul 8 8)) same) Lid))
		(theorem F blr_worked ((Q W E class) (d b0 q e set))
			(str #"((((pNat Q /\ pNat W) /\ blr_low E) /\ ~ paLT E " end #") /\ (finiteNat d /\ pAdd Q d = E)) /\ ((finiteNat b0 /\ pAdd u40 b0 = d) /\ "
				#"((finiteNat q /\ finiteNat e) /\ (paLT e u8 /\ pAdd (pMul u8 q) e = b0))) -> cgr_shr u8 b0 q /\ ~ paLT q W")
			(let* ((nat (λ path `(Lsyl indNatCv ,(apply pth path)))) (d-nat (nat 'anl 'anr 'anl)) (b-nat (nat 'anr 'anl 'anl)) (q-nat (nat 'anr 'anr 'anl 'anl))
					(e-nat (nat 'anr 'anr 'anl 'anr)) (d-is (pth 'anl 'anr 'anr)) (b-is (pth 'anr 'anl 'anr)) (rest (pth 'anr 'anr 'anr)) (nats (pth 'anl 'anl 'anl 'anl)))
				(named `(iand
					(Lsyl (!! cgr_shrI r p) (iand (iand ,q-nat (iand ,e-nat ,(fst rest))) (iand ,(snd rest)
						(Lsyl blr_quoLow (iand (iand (Lsyl blr_diffLow (iand (iand (iand ,(fst nats) ,d-nat) ,(pth 'anl 'anl 'anl 'anr)) ,d-is)) (iand ,b-nat (iand ,q-nat ,e-nat)))
							(iand ,b-is ,(snd rest)))))))
					(mtd ,(pth 'anl 'anl 'anr) (Lsyl blr_past (iand (iand (iand ,nats (iand ,d-nat ,b-nat)) (iand ,q-nat ,e-nat)) (iand (iand ,d-is ,b-is) ,rest))))))))
		(theorem F blr_found ((Q W E class) (bound d b0 q e set))
			(str #"((pNat Q /\ pNat W) /\ blr_low E) /\ ~ paLT E " end #" -> E. d E. b0 E. q (((finiteNat d /\ pAdd Q d = E) /\ (finiteNat b0 /\ pAdd u40 b0 = d)) /\ (cgr_shr u8 b0 q /\ ~ paLT q W))")
			(let ((d-nat (λ (k) `(Lsyl indNatCv ,(fst (at k 1))))))
				`(Lmpd ,(mps '(!! cgc_left d) '(iand (Lsyl anl anll) (Lsyl anl anlr)) '(Lsyl anr blr_placeLow)) (!! eximd d (exp
					(Lmpd ,(mps '(!! cgc_left b0) `(iand (La1i ,(bkM-nat 64)) ,(d-nat 1))
							`(Lsyl blr_room (iand (iand (Lsyl anll ,(up 1)) ,(d-nat 1)) (iand ,(snd (at 1 1)) (Lsyl anr ,(up 1))))))
						(!! eximd b0 (exp (Lmpd (Lsyl (!! obl_quo q e) (iand (Lsyl indNatCv (Lsyl anl anr)) (La1i (iani ,(bkM-nat 8) ,(bkM-lt 0 8)))))
							(!! eximd q (!! opsElim e (exp (iand (iand ,(at 3 1) ,(at 3 2))
								(Lsyl blr_worked (iand (iand ,(up 3) ,(at 3 1)) (iand ,(at 3 2) ,(at 3 3)))))))))))))))))
		(theorem F pub blr_nextRecord ((P L R I M A Q E C K O W N class) (b set) (bound m set) (hM #"xSet M") (hA #"xSet A") (hQ #"xSet Q") (hE #"xSet E") (hC #"xSet C")
				(hK #"xSet K") (hO #"xSet O") (hW #"xSet W"))
			(str given " -> A. m (" (stored "m") " -> " (goes-on "m") ") -> " (done (str "(pAdd " (number-text steps) " N)")))
			(let* ((ps (parts 'Lid)) (the (λ (k) (cdr (assq k ps)))) (deep (parts '(Lsyl anl anl))) (fin (λ (p) `(iand (Lsyl indNatCv ,(fst p)) ,(snd p)))))
				(named `(!! obl_atName m
					,(mps '(!! abp_storeSet m hM) `(sylc pAddNat ,(the 'nat-a) (La1i ,(bkM-nat 152)))
						`(iand ,(fst (the 'count-at)) (Lsyl blr_bits64 (Lsyl anr (Lsyl blr_sum (iand ,(the 'low-c) ,(small 1)))))))
					(exp (Lmpd (Lsyl (!! blr_found d b0 q e) (Lsyl (iand (iand (iand ,(the 'nat-q) ,(the 'nat-w)) ,(the 'low-e)) ,(the 'fits)) anl))
						,(elim '(d b0 q) `(mpbid ,(congr 'congr_blp_ok same same same same same same same `(Lsyl blr_steps ,(cdr (assq 'nat-n deep))))
							,(mps `(blr_way hM hA hQ hE hC hK hO hW ,V ,V ,V ,V)
								`(iand (Lsyl anl anl) (iand (Lsyl anl anlr) (iand (iand ,(fin (pth 'anr 'anl 'anl)) ,(fin (pth 'anr 'anl 'anr))) (Lsyl anr anr))))
								'(Lsyl anr anlr))))))))))
))
