# List induction under a context G: the steps may use G, which the induction class cannot see
(define-library (bootstrap sx rec lind)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx rec fn) F) bootstrap/sx/rec/fn:)
		(prefix (only (bootstrap sx enc enc) F) bootstrap/sx/enc/enc:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/lind"))
		(import-unit F bootstrap/sx/rec/fn:F)
		(import-unit F bootstrap/sx/enc/enc:F)
		(def F local rl_Q ((G wff) (P class) (dummy y set)) class #"{y | G -> y ec. P}")
		(theorem F rl_QAt ((G wff) (P class) (b set)) #"b ec. rl_Q G P <-> (G -> b ec. P)"
			'(!! mBeta y @ imeq2d rec_ecEq))
		(theorem F rl_out0 ((G wff) (P A class) (bound x set)) #"A e. rl_Q G P -> G -> A e. P"
			'(!! eex x @ exp @ Lsyl iex @ iand (Lsyl anl anl) (Lmpd anr (Lsyl (bi1i rl_QAt) (Lsyl anr anl)))))
		(theorem F rl_out ((G wff) (P A class)) #"A e. rl_Q G P -> G -> A e. P" (with-dummies (x) (quote rl_out0)))
		(theorem F rl_in0 ((G wff) (P A class) (bound a set)) #"ws_isSet A -> (G -> A e. P) -> A e. rl_Q G P"
			'(!! eex a @ exp @ Lsyl iex @ iand anl @ Lsyl (bi2i rl_QAt) @ exp @ sylc sx_elEq (Lsyl anl anl) (Lmpd anr (Lsyl anr anl))))
		(theorem F rl_in ((G wff) (P A class)) #"ws_isSet A -> (G -> A e. P) -> A e. rl_Q G P" (with-dummies (a) (quote rl_in0)))
		(theorem F pub rec_listIndG ((G wff) (T P X class) (bound x l set)
				(hn #"G -> sx_Nil e. P") (hc #"G -> x ec. T -> sx_isList T l -> l ec. P -> sx_Cons x l e. P"))
			#"G -> sx_isList T X -> X e. P"
			(lets ((xT '(Lsyl anl (Lsyl anl anl))) (isl '(Lsyl anr (Lsyl anl anl)))
					(lP '(Lmpd anr (Lsyl (bi1i rl_QAt) (Lsyl anr anl))))
					(setpf '(Lsyl sx_indSet (sylc sx_isList_Cons (Lsyl sx_elOf (Lsyl anl anl)) (Lsyl anr anl))))
					(gp `(exp (Lmpd ,lP (Lmpd ,isl (Lmpd ,xT (Lsyl hc anr)))))))
				`(Lcom12 (Lsyl rl_out (!! sx_isListInd x l (ax_mp hn (ax_mp sx_Nil_set rl_in)) (exp (exp (sylc rl_in ,setpf ,gp))))))))))
