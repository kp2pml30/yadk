(define-library (example link ways)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) uses up at fst snd same pS num ne named split wits put-as tr2)
		(frontend sx baseline proof exec)
		(only (model yair link tac) el el-ex el-or leaf)
		(only (model yair link step) V inj)
		(only (example link doubled) dc-prog dc-blocks)
		(prefix (only (example link doubled) F) example/link/doubled:))
	(export F)
	(begin
		(define F (unit "example/link/ways"))
		(import-unit F example/link/doubled:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))

		# The client has the names 0 to 4
		(define DC (map car dc-blocks))
		(define (has-names ms)
			(if (null? (cdr ms)) '(Lsyl (eori Lid maHasNone) (!! maSetE x xSetS))
				`(Lsyl (eori orl (Lsyl orr ,(has-names (cdr ms)))) (!! maSetE x xSetS))))
		(theorem F wyNames ((b set)) #"yl_has dc_prog b -> b = u4 \/ (b = Tb1 u1 \/ (b = u2 \/ (b = u1 \/ b = mz)))" (has-names DC))
		(define (cases ns arm) (if (null? (cdr ns)) (arm (car ns)) (el-or (arm (car ns)) (cases (cdr ns) arm))))
		# the names NS by P, of a context with yl_has dc_prog b as its left part
		(define (none-of ns p)
			(named (el '(Lsyl wyNames anl) (cases DC (λ (n) (leaf
				(el p (cases ns (λ (m) (leaf `(sylc absurd (La1i ,(ne n m)) ,(tr2 (at 2 1) 'anr))))))))))))
		(theorem F wyApartTw ((b set) (Q wff)) #"yl_has dc_prog b /\ yl_has tw_prog b -> Q" (none-of '(14 13 12) '(Lsyl twNames (Lsyl anr anl))))
		(theorem F wyApartAc ((b set) (Q wff)) #"yl_has dc_prog b /\ yl_has ac_prog b -> Q" (none-of '(9 8 7 6 5) '(Lsyl acNames (Lsyl anr anl))))
		(theorem F wyFits () #"yl_fits dc_prog (yl_or tw_prog ac_prog) tw_N mz"
			(named `(ax_mp tru (Lsyl (bi2i (!! ylFitsAt b s c k)) (iand
				(iand
					(!! iald b (iand
						(La1i (ax_mp ,(split 'anr (split '(Lsyl ylHasOr anr) `(Lsyl wyApartTw (iand ,(fst (up 2)) anr)) `(Lsyl wyApartAc (iand ,(fst (up 2)) anr))) '(Lsyl maHasNone anr)) inot))
						(La1i (ax_mp (Lsyl maHasNone anr) inot))))
					(La1i (ax_mp (iani twFun acFun) (!! ylFunOr i (!! ax_gen i (ax_mp twApart inot))))))
				(iand (!! iald b (!! iald s (!! iald c (exp (Lsyl (!! eximi k (!! ylSubE x (!! ax_gen x (Lsyl (bi2i ylOrC) orl)) ,(pS V V V))) (Lsyl (!! twRows k) anr))))))
					,(put-as 'k (set-of-body (caddr (assq 0 dc-blocks)))
						`(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) (Lsyl (Lsyl skv_val ,(look dc-prog 0)) anl)))))))))

		# No body of it is a call by itself
		(define (body-is k eq names)
			(define rest (caddr (set-of-body k)))
			(case (car k)
				((oLet)
					(wits (list (list (car names) (set-of-body (cadddr k))))
						`(Lsyl (maBodyLet ,(num (cadr k)) ,(set-of-op (caddr k)))
							(iand ,(body-is (cadddr k) 'anr (cdr names)) (mEqTrd (Lsyl ,eq anl) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (opsSym anr)))))))))
				((oJump) `(Lsyl (maBodyEnd8 ,rest) ,eq))
				((oExit) `(Lsyl (maBodyEnd4 ,rest) ,eq))))
		(theorem F wyPlain () #"yl_plain dc_prog"
			(named `(!! ax_gen b (!! ax_gen s (!! ax_gen k ,(foldr (λ (b rest)
				`(Lsyl (eori (Lsyl ,(body-is (caddr b) 'Lid '(j1 j2 j3)) ,(snd (inj V V (cadr b) (set-of-body (caddr b)) 'anr))) (Lsyl ,rest anr)) (ylSetE ,V ,(pS V V))))
				'(Lsyl xNone (iand (La1i mEqId) Lid)) dc-blocks))))))

		# An exit is of the client: what else happens is of `acc`
		(define SHIPS '(tw_ships wyFits wyPlain))
		(define TW '(tw_links wyFits wyPlain))
		(define ACC '(tw_accLinks wyFits wyPlain))
		(define (part links) `(ax_mp (ax_mp ,links anl) yl_partLeft))
		(define (safe links before) `(yl_linkSafe ,links ,(part links) ,before))
		(define (whole p) `(ax_mp ,p (bi1i (ax_mp (iani maLoStart yoStep0) ylc_yl_safe))))
		(define CLIENT '(dc_safe ac_lawful))
		# E. u of the histories above the one that P has
		(define (above links before p) `(Lsyl (bi1i (!! ylImgAt u)) (Lsyl (ax_mp (yl_link ,links ,(part links) ,before) refines_at) ,p)))
		(define (closed p) `(Lsyl (ax_mp (Teqcom yl_closed) maInEq) ,p))
		(define EXITS " /\\ (io_has h e /\\ e = linux_amd64_exitEvent c) -> c = Tb0 (Tb1 u1) \\/ c = u1")
		(define SHIPPED "(yl_or dc_prog (yl_or tw_prog ac_prog))")
		(define LAYERED "(yl_or (yl_or dc_prog tw_prog) ac_prog)")
		(define (safe-stmt p) (str "yl_safe (yo_start " p ") (yo_step " p ")"))
		(theorem F wyCaused ((J F class) (f e c set) (Q wff)) #"pr f e e. tw_C J F /\ e = linux_amd64_exitEvent c -> Q"
			(named (uses '(y) '(Lsyl (!! maEvent y c1 x1 v1) (Lsyl twCOut anl))
				`(sylc absurd (La1i ,(ne 60 16)) ,(fst (inj (num 60) V (num 16) V (tr2 (snd (up 1)) 'anr)))))))
		(define (from-client links rest)
			(named (uses '(u) (above links CLIENT (fst 'Lid))
				(el `(Lsyl (!! yl_causeHas f) (iand ,(snd 'anr) ,(fst (snd 'anl)))) (el-or
					(leaf `(Lsyl (dc_exits ac_lawful) (iand ,(fst (at 2 1)) (iand anr ,(snd (snd (up 2)))))))
					(el-ex '(f) (leaf (rest (snd 'anr) (snd (snd (up 2)))))))))))
		(theorem F pub wy_shipped () (safe-stmt SHIPPED) (whole (safe SHIPS CLIENT)))
		(theorem F wyShippedOpen ((h e c set)) (str "h ec. yl_traces " SHIPPED " mz mz mz mz" EXITS)
			(from-client SHIPS (λ (caused _) `(sylc absurd (La1i tw_quiet) ,caused))))
		(theorem F pub wy_shippedExits ((h e c set)) (str "h ec. yo_traces " SHIPPED EXITS) `(Lsyl wyShippedOpen (iand ,(closed 'anl) anr)))
		(theorem F wyMiddle () #"yl_safe (yl_start (yl_or dc_prog tw_prog) ac_N) (yl_step (yl_or dc_prog tw_prog) ac_N mz (ac_Q ac_J) (ac_R ac_J ac_F))"
			(safe TW CLIENT))
		(theorem F wyMiddleExits ((h e c set)) (str "h ec. yl_traces (yl_or dc_prog tw_prog) ac_N mz (ac_Q ac_J) (ac_R ac_J ac_F)" EXITS)
			(from-client TW (λ (caused exit) `(Lsyl wyCaused (iand ,caused ,exit)))))
		(theorem F pub wy_layered () (safe-stmt LAYERED) (whole (safe ACC 'wyMiddle)))
		(theorem F pub wy_layeredExits ((h e c set)) (str "h ec. yo_traces " LAYERED EXITS)
			(named (uses '(u) (above ACC 'wyMiddle (closed 'anl))
				`(Lsyl wyMiddleExits (iand ,(fst 'anr) (iand (Lsyl yl_causeNone (iand ,(snd 'anr) ,(fst (snd 'anl)))) ,(snd (snd 'anl))))))))
		(theorem F pub wy_same () (str LAYERED " = " SHIPPED) 'yl_orAssoc)
))
