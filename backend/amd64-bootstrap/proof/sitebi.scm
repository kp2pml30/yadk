# The steps of the bottom machine from a branch and from an exit, as the sites of them take them
(define-library (backend amd64-bootstrap proof sitebi)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof let) F) backend/amd64-bootstrap/proof/let:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sitebi"))
		(import-unit F backend/amd64-bootstrap/proof/let:F)
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		# instantiate `A. k` at `K`, a set by HK, by P of `phi -> k = K -> D`
		(define (inst hk p) `(Lsyl (eex Lid) (Lmpd (La1i ,hk) (Lsyl exim (alimi ,p)))))
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (keep names body) (list 'Lcom12 (foldr (λ (x k) (list '!! 'eximd x k)) (list 'exp body) names)))
		(define (step-of lem) `(exp ,(el '(Lsyl abpD_stepE anr)
			(keep '(e r) `(iand ,(fst 'anr) (Lsyl ,lem (iand ,(fst (up 1)) ,(snd 'anr))))))))
		(theorem F abp_brE ((P L class) (m g k c i j t set) (bound e r set))
			#"k = yb_branch c i j -> pr (yb_state m g k) t e. yb_step P L -> E. e E. r (t = pr e r /\ (e = mz /\ (yb_at g c (yb_bv u1) u1 /\ r = yb_state m g i \/ yb_at g c (yb_bv u1) mz /\ r = yb_state m g j)))"
			(step-of 'abpD_branchE))
		(theorem F pub abp_ybBranchE ((P L class) (m g c i j t set) (bound e r set))
			#"pr (yb_state m g (yb_branch c i j)) t e. yb_step P L -> E. e E. r (t = pr e r /\ (e = mz /\ (yb_at g c (yb_bv u1) u1 /\ r = yb_state m g i \/ yb_at g c (yb_bv u1) mz /\ r = yb_state m g j)))"
			`(ax_mp (!! ax_gen k abp_brE)
				,(inst '(xSetP (xSetN (gd1 (gd1 (gd1 pZeroNat)))) (xSetP xSetS (xSetP xSetS xSetS)))
					'(exp @ Lmpd (La1i mEqId) @ mpbid (Lsyl abp_letKC anr) anl))))
		(theorem F abp_exE ((P L class) (m g k c t set) (bound e r w set))
			#"k = linux_amd64_exit c -> pr (yb_state m g k) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. w (yb_at g c (yb_bv u40) w /\ (e = linux_amd64_exitEvent w /\ r = mz)))"
			(step-of 'abpD_exitE))
		(theorem F pub abp_ybExitE ((P L class) (m g c t set) (bound e r w set))
			#"pr (yb_state m g (linux_amd64_exit c)) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. w (yb_at g c (yb_bv u40) w /\ (e = linux_amd64_exitEvent w /\ r = mz)))"
			`(ax_mp (!! ax_gen k abp_exE)
				,(inst '(xSetP (xSetN (gd0 (gd0 (gd1 pZeroNat)))) (xSetP (xSetN (gd1 (gd1 pZeroNat))) xSetS))
					'(exp @ Lmpd (La1i mEqId) @ mpbid (Lsyl abp_letKC anr) anl))))))
