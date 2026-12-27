# Each pair of rank 1 is a row for the loop, paid by the tables of costs: as it is, and as an item that opens a body
(define-library (backend baseline proof objectruns)
	(import (owl toplevel)
		(core file)
		(only (frontend sx text terms) ex)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof objects) add-public)
		(prefix (only (backend baseline proof pairgoes) F objects-ready member-of) backend/baseline/proof/pairgoes:)
		(prefix (only (backend baseline proof tolled-steps) F) backend/baseline/proof/tolled-steps:)
		(prefix (only (backend baseline proof liftopens) F) backend/baseline/proof/liftopens:))
	(export F tables cost-names cost-sets add-spends none-more all-left item-steps)
	(begin
		(define F (unit "backend/baseline/proof/objectruns"))
		(import-unit F backend/baseline/proof/pairgoes:F)
		(import-unit F backend/baseline/proof/tolled-steps:F)
		(import-unit F backend/baseline/proof/liftopens:F)
		(define (str . parts) (foldr string-append "" parts))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from k . steps) (apply pth (cons (up k) steps)))
		(define S 'xSetS)
		(define ready backend/baseline/proof/pairgoes:objects-ready)
		(define member-of backend/baseline/proof/pairgoes:member-of)

		# --What the items that a row makes cost less than its own, by each table
		(define item "(pr (blt_with Fi E X) Is)")
		(define pair "blr_pairFor Bs Hk Fi E X Is Yn Ts")
		(define cost-sets '((hFi "xSet Fi") (hE "xSet E") (hX "xSet X") (hIs "xSet Is") (hTs "xSet Ts")))
		(define (spends table k) (str "bli_spends (bld_costs " table ") " item " Ts " k))
		(define (sum-nat set-of sum) `(Lsyl (!! bli_sumNat f r v w y i z ,set-of ,S) ,sum))
		(define item-set '(xSetP (xSetP hFi (xSetP hE hX)) hIs))
		(define cost-names '(n1 t1 t i n a b0 c d v o s u1x n2 m2 h k0 f r w y z))
		# F with the theorem NAME that GIVEN gives this: BY says of TABLE that the sum of the item leaves some `t1` for what the row makes, PAIR proves from GIVEN what it asks, and
		# LEFT gets what that says of the sums
		(define (add-spends F name binders given pair by table k left)
			(add-theorem F name `(,@binders (bound ,@cost-names set) ,@cost-sets) (str given " -> " (spends table k))
				(named `(Lsyl (!! bli_spendsSet n1 t1) (!! iald n1 (exp (Lmpd (Lmpd anr (Lsyl ,by (Lsyl ,pair anl)))
					(!! eximd t1 (exp (iand ,(on 'anr 'anl 'anl) ,(left `(iand ,(sum-nat item-set (on 'anl 'anr)) ,(on 'anr 'anl 'anr)) (on 'anr 'anr))))))))))))
		(theorem F bli_noneMore ((N M class)) #"(pNat N /\ pNat M) /\ ~ paLT N M -> ~ paLT N (pAdd M mz)" (proof (by lia :cert ((0 1)))))
		(define (none-more nats less) `(Lsyl bli_noneMore (iand ,nats ,less)))
		(define (all-left _ less) less)
		(define (object-table name u) `(!! ,name t i n a b0 c d v o s t1 ,u hE hX hIs ,S))
		(define object-classes '(Bs Hk Fi E X Is Yn Ts class))
		(define F (add-spends F 'bli_objectOctets (list object-classes) pair 'Lid (object-table 'bld_pairFor_octets 'u1x) "bld_octets" "mz" none-more))
		(define F (add-spends F 'bli_objectOpened (list object-classes) pair 'Lid (object-table 'bld_pairFor_opens 'u1x) "bld_opens" "mz" none-more))
		(define F (add-spends F 'bli_objectChanges (list object-classes '(k set)) (str "(" pair #" /\ bld_makes Fi E k)") 'anl (object-table 'bld_pairFor_changes 'k) "bld_changes" "k"
			(λ (_ less) `(Lmpd ,(on 'anl 'anl 'anr) (Lsyl (!! eal k) ,less)))))
		(define (steps-left d) (str "(pAdd u800 (pMul u100 " d "))"))
		(define item-steps (steps-left "(blt_drawn Fi E)"))
		(theorem F bli_leftStepsC ((D E N M class)) (str "D = E -> (~ paLT N (pAdd M " (steps-left "D") ") <-> ~ paLT N (pAdd M " (steps-left "E") "))") (proof (by congr)))
		(define F (add-spends F 'bli_objectSteps (list (cons 'Kd object-classes)) (str "(" pair #" /\ bld_makes Fi E Kd)") 'anl (object-table 'bld_pairFor_steps 'u1x) "bcn_steps" item-steps
			(λ (_ less) `(mpbird (Lsyl bli_leftStepsC (Lsyl bld_makesDrawn ,(on 'anl 'anl 'anr))) ,less))))

		# --So a row from any state is one for the loop
		(define heads '(J Vf A B C O S Ls Ad Nb Ku Kp Kq Zs Dp Ev Eh Lo Cn Fi E X Is Y Ts Yn))
		(define tables "(bld_costs bld_octets) (bld_costs bld_changes) (bld_costs bld_opens) (bld_costs bcn_steps)")
		(define (runs-of name y kc pc)
			(str name " J Vf A B C O S Ls Ad Nb Ku (blt_entering Kp Kq Fi E) Zs Dp (blr_sized Ev A Cn) Eh Lo " tables " Fi E X Is " y " Ts Yn " kc " " pc " P L R b"))
		(define (anylift y) (str "bli_anylift J Vf A B C O S Ls Ad Nb Zs Dp (blr_sized Ev A Cn) Eh Lo Fi E X Is " y " Ts Yn k (pAdd (Tb1 (Tb1 u2)) (pAdd (pMul u80 (blt_drawn Fi E)) u400)) P L R b"))
		(theorem F bli_fewC ((D E K class)) #"D = E -> ((pNat K /\ ~ paLT (pAdd D u1) K) <-> (pNat K /\ ~ paLT (pAdd E u1) K))" (proof (by congr)))
		(define F (add-theorem F 'bli_objectPaid `((,@heads Kc Pc P L R Bs Hk class) (b k set) ,@cost-sets)
			(str #"((bli_cheap Ku Kp Kq /\ (bld_makes Fi E k /\ bli_takes Fi E k Kc Pc)) /\ " pair #") /\ (pNat E /\ blr_rowed J A L -> " (anylift "Y") ") -> " (runs-of "bli_lifts" "Y" "Kc" "Pc"))
			(let* ((given (λ way (apply on (append '(anl anl) way)))) (makes (given 'anr 'anl)) (pair-is (on 'anl 'anr)) (both `(iand ,pair-is ,makes))
					(cost (λ (name x) `(Lsyl (!! ,name ,@cost-names hFi hE hX hIs hTs) ,x))))
				(named `(Lsyl (bli_liftsPaid hFi hE hX hIs hTs) (iand
					(iand (iand ,(given 'anr 'anr) (exp (mpbird (Lsyl bli_fewC (Lsyl bld_makesDrawn (Lsyl ,makes anl))) (Lsyl bld_makesFew (iand anr (Lsyl ,makes anl)))))) ,(given 'anl))
					(iand (iand (iand (iand ,(cost 'bli_objectOctets pair-is) (exp (Lsyl ,(cost 'bli_objectChanges both) anl))) ,(cost 'bli_objectOpened pair-is)) (exp (Lsyl ,(cost 'bli_objectSteps both) anl))) anr)))))))

		# --Each pair as it is
		(define pair-sets '((hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hIs "xSet Is") (hY "xSet Y") (hE "xSet E") (hX "xSet X") (hDp "blr_pushesLow A Dp")
			(hFi "xSet Fi") (hYn "xSet Yn") (hTs "xSet Ts") (hCn "xSet Cn")))
		(define cheap #"bli_cheap Ku Kp Kq")
		# E. q E. p BODY from what is given, of which READY is the path to what all pairs ask: k is the number of changes, and BODY is behind what `bli_takes` says of q and p
		(define (with-costs ready body)
			`(Lmpd (Lsyl (!! bli_objectMakes k hA hB hC hO hIs hY hE hX hDp hFi hYn hTs) (iand ,ready anr)) (!! opsElim k (exp
				(Lmpd (La1i (ax_mp tru (!! bli_takesSome q p ,S))) (!! eximd q (!! eximd p (exp ,body))))))))
		(define pair-out '(blr_objectPairsOut hY hFi hE hX hIs hYn hTs))
		(define F (add-public F 'bli_objectLifts `((,@heads P L R Bs class) (b set) (bound q p set) ,@pair-sets)
			(str "(" ready #" /\ " cheap #") /\ " (member-of "Y") " -> E. q E. p " (runs-of "bli_lifts" "Y" "q" "p"))
			(let ((given (λ way (apply from (cons 2 way)))))
				(named (with-costs (on 'anl 'anl) `(Lsyl (bli_objectPaid hFi hE hX hIs hTs) (iand
					(iand (iand ,(given 'anl 'anr) (iand ,(on 'anl 'anr) anr)) (Lsyl ,pair-out ,(given 'anr)))
					(exp (Lsyl (bli_objectAnylift hA hB hC hO hIs hY hE hX hDp hFi hYn hTs hCn)
						(iand (iand ,(from 3 'anl 'anl) (iand anr ,(from 2 'anr))) ,(from 3 'anr)))))))))))

		# --An item that opens a body, from any names in front of it where these aren't the start's
		(theorem F bli_startHeads ((F class) (bound t l set)) "E. t F = pr blc_op_start t -> bli_heads F" (named '(orrd Lid)))
		(define F (add-theorem F 'bli_anyliftFrontC `((,@heads Yf P L R class) (b k set)) (str "Yf = Y -> (" (anylift "Yf") " <-> " (anylift "Y") ")") '(:steps (by congr))))
		(define opens #"blt_opens (blt_with Fi E X)")
		(define F (add-theorem F 'bli_objectFront `((,@heads Yf P L R Bs class) (b k set) (bound t set) ,@pair-sets (hYf "xSet Yf"))
			(str "((" ready #" /\ ((pNat E /\ blr_rowed J A L) /\ bld_makes Fi E k)) /\ (blr_fitting Cn Y /\ (" (member-of "Y") #" /\ " opens #"))) /\ (bli_heads Fi -> Yf = Y) -> " (anylift "Yf"))
			(let ((given (λ way (apply from (cons 1 (cons 'anl way))))))
				(named `(casesda
					(mpbird (Lsyl bli_anyliftFrontC (Lmpd (Lsyl (!! bli_startHeads t l) anr) ,(on 'anl 'anr)))
						(Lsyl (bli_objectAnylift hA hB hC hO hIs hY hE hX hDp hFi hYn hTs hCn) (iand ,(given 'anl) ,(given 'anr 'anr 'anl))))
					(Lsyl (!! bli_objectAnyliftOpen t hA hB hC hO hIs hYf hE hX hDp hFi hYn hTs hCn hY)
						(iand ,(given 'anl) (iand ,(given 'anr 'anl) (iand ,(given 'anr 'anr 'anl) (iand ,(given 'anr 'anr 'anr) anr))))))))))

		# --An opening whose row leaves what its pair says
		(define opening-args '(J Vf A B C O S Ls Ad Nb Ku Kb Zs Dp Ev Eh Lo Co Cc Cb Ct Fi E X Is Y Ts Yn Kc Pc P L R))
		(define (row-of y t) (str "bli_lifts J Vf A B C O S Ls Ad Nb Ku Kb Zs Dp Ev Eh Lo Co Cc Cb Ct Fi E X Is " y " Ts " t " Kc Pc P L R b"))
		(define opening "bli_opening J Vf A B C O S Ls Ad Nb Ku Kb Zs Dp Ev Eh Lo Co Cc Cb Ct Fi E X Is Y Ts Yn Kc Pc P L R b")
		(define (ends-so t) (str #"((bli_heading Ts -> " t #" = Yn) /\ " (row-of "y" t) ")"))
		(define F (add-theorem F 'bli_endsSoC `((,@opening-args T K class) (b y set)) (str "T = K -> (" (ends-so "T") " <-> " (ends-so "K") ")") '(:steps (by congr))))
		(define F (add-theorem F 'bli_openingSet `((,@opening-args class) (b set) (bound y t set)) (str "A. y ((bli_heads Fi -> y = Y) -> E. t " (ends-so "t") ") -> " opening) (named 'Lid)))
		(define F (add-public F 'bli_openingFrom `((,@opening-args class) (b set) (bound y set) (hYn "xSet Yn")) (str "A. y ((bli_heads Fi -> y = Y) -> " (row-of "y" "Yn") ") -> " opening)
			(named `(Lsyl (!! bli_openingSet y t) (!! iald y (exp (!! xPut t hYn (mpbird (Lsyl bli_endsSoC anr) (iand (La1i (La1i mEqId)) (Lsyl (Lmpd anr (Lsyl (!! eal y) anl)) anl))))))))))
		(define F (add-public F 'bli_objectOpens `((,@heads P L R Bs class) (b set) (bound q p set) ,@pair-sets)
			(str "((" ready #" /\ " cheap #") /\ (blr_fitting Cn Y /\ " opens #")) /\ " (member-of "Y") " -> E. q E. p " (runs-of "bli_opening" "Y" "q" "p"))
			# 1 is what is given, 2 the number of changes, 3 `bli_takes`, 4 what is said of the names in front of the item
			(let ((given (λ (d . way) (apply from (cons d way)))))
				(named (with-costs (on 'anl 'anl 'anl) `(Lsyl (!! bli_openingFrom y hYn) (!! iald y (exp
					(Lsyl (bli_objectPaid hFi hE hX hIs hTs) (iand
						(iand (iand ,(given 3 'anl 'anl 'anr) (iand ,(from 2 'anr) ,(from 1 'anr))) (Lsyl ,pair-out ,(given 3 'anr)))
						(exp (Lsyl (!! bli_objectFront t hA hB hC hO hIs hY hE hX hDp hFi hYn hTs hCn ,S)
							(iand (iand (iand ,(given 4 'anl 'anl 'anl) (iand anr ,(from 3 'anr))) (iand ,(given 4 'anl 'anr 'anl) (iand ,(given 4 'anr) ,(given 4 'anl 'anr 'anr)))) ,(from 1 'anr))))))))))))))
	))
