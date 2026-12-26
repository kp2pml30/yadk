# The code of a branch behind the test: the jump, and the 2 arms, each as the code of a body of its own
(define-library (backend amd64-baseline proof forks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) pth fst)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof forkop) F) backend/amd64-baseline/proof/forkop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/forks"))
		(import-unit F backend/amd64-baseline/proof/forkop:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define (exs names p) (foldr (λ (x p) `(!! eximi ,x ,p)) p names))

		# -- From wherever the code of a body lies the process comes to X

		(define (from i) (s "(pNat " i #" /\ abl_lies V Ls J S " i " -> abl_go N X (x_addr " i ") R K)"))
		(def F abj_comes ((N X V Ls J S R K class) (dummy i set)) wff (s "A. i " (from "i")))
		(theorem F abj_comesIs ((N X V Ls J S R K class) (bound i set)) (s "abj_comes N X V Ls J S R K <-> A. i " (from "i")) 'biid)
		(theorem F abj_comesOf ((N X V Ls J S R K I E class)) (s "I = E -> (" (from "I") " <-> " (from "E") ")") '(:steps (by congr)))
		(theorem F pub abj_comesAt ((N X V Ls J S R K I class)) #"abj_comes N X V Ls J S R K /\ (pNat I /\ abl_lies V Ls J S I) -> abl_go N X (x_addr I) R K"
			`(Lmpd anr (!! opsUse i (Lsyl abl_natSet ,(pth 'anr 'anl)) (mpbid (Lsyl abj_comesOf anr) (Lsyl (!! eal i) (Lsyl (bi1i (!! abj_comesIs i)) ,(pth 'anl 'anl)))))))
		(theorem F pub abj_comesI ((G wff) (N X V Ls J S class) (r k set) (bound i set) (h #"G /\ (pNat i /\ abl_lies V Ls J S i) -> abl_go N X (x_addr i) r k")) "G -> abj_comes N X V Ls J S r k"
			'(Lsyl (bi2i (!! abj_comesIs i)) (!! iald i (exp h))))

		# -- The jump and the arms

		(define (behind u m n)
			(s "(abl_span V Ls (abl_jcc J " u ") C " m #" /\ ((sx_isNat " u #" /\ pAdd " m " (natv " u ") = " n #") /\ paLT (pAdd u400000 " n #") elf_codeEnd)) /\ "
				"(abl_lies V Ls U S " m #" /\ abl_lies V Ls W P " n ")"))
		# the jump on J is at C, the arms are U after the places S and W after P
		(def F abj_fork ((V Ls J U S W P C class) (dummy u m n set)) wff (s "E. u E. m E. n (" (behind "u" "m" "n") ")"))
		(theorem F abj_forkIs ((V Ls J U S W P C class) (bound u m n set)) (s "abj_fork V Ls J U S W P C <-> E. u E. m E. n (" (behind "u" "m" "n") ")") 'biid)
		(theorem F pub abj_forkOf ((V Ls T J U S W P I class) (bound c u m n set))
			(s #"E. c E. u E. m E. n (((abl_span V Ls T I c /\ abl_span V Ls (abl_jcc J u) c m) /\ ((sx_isNat u /\ pAdd m (natv u) = n) /\ paLT (pAdd u400000 n) elf_codeEnd)) /\ "
				#"(abl_lies V Ls U S m /\ abl_lies V Ls W P n)) -> E. c (abl_span V Ls T I c /\ abj_fork V Ls J U S W P c)")
			`(!! eximi c (iand (!! eex u (!! eex m (!! eex n ,(pth 'anl 'anl 'anl))))
				(Lsyl (bi2i (!! abj_forkIs u m n)) ,(exs '(u m n) `(iand (iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr)) anr))))))
		# the jump is taken if and only if p holds
		(theorem F pub abj_forkSure ((N X V Ls J U S W P C class) (p wff) (r k set))
			(s #"(abj_fork V Ls J U S W P C /\ ((cpu_taken (natv J) (x_reg r x_flags) \/ cpu_kept (natv J) (x_reg r x_flags)) /\ "
				#"((cpu_taken (natv J) (x_reg r x_flags) -> p) /\ (cpu_kept (natv J) (x_reg r x_flags) -> ~ p)))) /\ "
				#"((p -> abj_comes N X V Ls W P r k) /\ (~ p -> abj_comes N X V Ls U S r k)) -> abl_does N X V C Ls sx_Nil sx_Nil r k")
			(let* ((flags (pth 'anl 'anl 'anr)) (span (pth 'anr 'anl 'anl)) (dist (pth 'anr 'anl 'anr)) (nM (pth span 'anl 'anl 'anr))
					(nN `(mpbid (Lsyl abl_layNat ,(pth dist 'anl 'anr)) (sylc pAddNat ,nM (Lsyl natvNat ,(pth dist 'anl 'anl)))))
					(arm (λ (side place lies) `(Lsyl abj_comesAt (iand (Lmpd (Lmpd anr (Lsyl ,(pth flags 'anr side) anl)) (Lsyl ,(pth 'anl 'anr side) anl)) (iand (Lsyl ,place anl) (Lsyl ,lies anl))))))
					(jump `(abl_doJcc (iand ,(fst flags) ,dist) ,(arm 'anl nN (pth 'anr 'anr 'anr)) ,(arm 'anr nM (pth 'anr 'anr 'anl))))
					# where the process is at i
					(set (pth 'anr 'anl 'anl)) (nI (pth 'anr 'anr 'anl 'anl)) (sL `(Lsyl sx_indSet ,(pth set 'anr 'anl 'anl)))
					(here (tr (sym `(Dadd02 ,nI)) `(Lsyl abl_textNone (iand (iand ,sL (iand ,nI (La1i pZeroNat))) ,(pth 'anr 'anr 'anr))))))
				`(Lmpd (Lsyl (bi1i (!! abj_forkIs u m n)) ,(pth 'anl 'anl)) (!! opsElim u (!! opsElim m (!! opsElim n (exp
					(!! abl_doesI i s (mpbird (Lsyl abl_goEq (iand ,(tr (pth 'anr 'anr 'anl 'anr) `(sylc pAddEq ,same ,here)) (iand ,same ,same)))
						(Lmpd (iand (iand ,set (Lsyl ,(pth span 'anl 'anr) anl)) (iand (Lsyl ,(pth span 'anl 'anl 'anl) anl) (Lsyl ,(pth span 'anr) anl)))
							(Lsyl abl_doesAt (Lsyl ,jump anl))))))))))))
))
