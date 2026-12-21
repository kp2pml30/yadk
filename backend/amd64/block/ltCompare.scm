# Transpiled once from R3.2.3/bk/ltCompare.mm1 at e2fee3e7400c; this is the source
(define-library (backend amd64 block ltCompare)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 block ltArith) F) backend/amd64/block/ltArith:))
	(export F)
	(begin
		(define F (unit "backend/amd64/block/ltCompare"))
		(import-unit F backend/amd64/block/ltArith:F)
		# An addition of two canonical words has at most one wrap.
		(theorem F bkU_sumCases
			((G wff) (M A B R class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nr #"G -> pNat R") (la #"G -> paLT A M") (lb #"G -> paLT B M")
				(rem #"G -> paRem (pAdd A B) M R"))
			#"G -> (pAdd A B = R \/ pAdd A B = pAdd R M)"
			(mm1-proof
				(let* ((ns '(sylc pAddNat na nb)) (nk '(Lsyl indNatCv anrl)))
					(refine
						`(Lmpd (sylc word_compare ,ns nm)
							(eord
								(exp (!! opsUse k anr (orrd (mEqTrd (opsSym anrr) (mEqTrd (Lsyl Taddeq2 (word_uniqueD (anwll nm) ,nk (anwll nr) (iand (bkU_cancelL (anwll nm) ,nk (anwll nm) (mpbird (Lsyl word_ltCongL anrr) (anwll (bkU_sumLt na nb nm la lb)))) (word_quoI (La1i (pSuccNat pZeroNat)) (mEqTrd (Lsyl Taddeq1 (Dmul11 (anwll nm))) anrr))) (anwll rem))) (Daddcom (anwll nm) (anwll nr)))))))
								(exp (orld (word_uniqueD (anwl nm) (anwl ,ns) (anwl nr) (Lmpd anr (sylc word_remSmall (anwl nm) (anwl ,ns))) (anwl rem))))))))))
		(theorem F bkU_dropBase
			((G wff) (C U V X Y D M class) (nc #"G -> pNat C") (nu #"G -> pNat U") (nv #"G -> pNat V")
				(nd #"G -> pNat D") (nm #"G -> pNat M") (x #"G -> X = pAdd C U") (y #"G -> Y = pAdd C V")
				(sum #"G -> (pAdd Y D = X \/ pAdd Y D = pAdd X M)"))
			#"G -> (pAdd V D = U \/ pAdd V D = pAdd U M)"
			(let*
				((l '(mEqTrd (opsSym (Daddass nc nv nd)) (Lsyl Taddeq1 (opsSym y))))
					(nvd '(sylc pAddNat nv nd)))
				`(Lmpd sum
					(eord
						(exp
							(orld
								(Lmpd (mEqTrd (anwl ,l) (mEqTrd anr (anwl x))) (Lmpd (anwl nc) (sylc word_cancel (anwl ,nvd) (anwl nu))))))
						(exp
							(orrd
								(Lmpd (mEqTrd (anwl ,l) (mEqTrd anr (mEqTrd (Lsyl Taddeq1 (anwl x)) (Daddass (anwl nc) (anwl nu) (anwl nm))))) (Lmpd (anwl nc) (sylc word_cancel (anwl ,nvd) (sylc pAddNat (anwl nu) (anwl nm)))))))))))
		(theorem F bkU_sameSmall
			((G wff) (U V D H class) (nu #"G -> pNat U") (nv #"G -> pNat V") (nd #"G -> pNat D")
				(lu #"G -> paLT U H") (eq #"G -> pAdd V D = U"))
			#"G -> (~ paLT U V /\ paLT D H)"
			'(iand (bkU_leNot nu (bkU_leftLe nd eq)) (bkU_leLT nd (bkU_rightLe nv nd eq) lu)))
		(theorem F bkU_sameWrap
			((G wff) (U V D H M class) (nu #"G -> pNat U") (nv #"G -> pNat V") (nd #"G -> pNat D")
				(nh #"G -> pNat H") (nm #"G -> pNat M") (mod #"G -> M = pAdd H H") (lv #"G -> paLT V H")
				(wd #"G -> paLT D M") (eq #"G -> pAdd V D = pAdd U M"))
			#"G -> (paLT U V /\ ~ paLT D H)"
			(let* ((ns '(sylc pAddNat nv nd)))
				'(iand
					(bkU_ltOf nu nv
						(inotda
							(sylc absurd
								(bkU_leNot (sylc pAddNat (anwl nm) (anwl nu)) (bkU_addLE (anwl nm) (anwl nv) anr))
								(mpbid (bitrd (Lsyl word_ltCongL (mEqTrd (anwl eq) (Daddcom (anwl nu) (anwl nm)))) (Lsyl ordLtCongR (Daddcom (anwl nv) (anwl nm)))) (bkM_addLtD (anwl nv) (anwl nd) (anwl wd))))))
					(inotda
						(sylc absurd
							(bkU_leNot (sylc pAddNat (anwl nu) (anwl nm))
								(bkU_rightLe (anwl nu) (anwl nm) (La1i mEqId)))
							(mpbid (bitrd (Lsyl word_ltCongL (anwl eq)) (Lsyl ordLtCongR (opsSym (anwl mod))))
								(bkU_sumLt (anwl nv) (anwl nd) (anwl nh) (anwl lv) anr)))))))
		(def F bk_ltResult ((X Y B class)) wff #"(paLT X Y /\ B = u1) \/ (~ paLT X Y /\ B = mz)")
		(theorem F bkU_topLo ((G wff) (H X Q class) (top #"G -> bk_topBit H X Q") (lo #"G -> paLT X H"))
			#"G -> Q = mz"
			'(Lmpd top @ eord (La1i anl) (exp @ sylc absurd anrr (anwl lo))))
		(theorem F bkU_topHi ((G wff) (H X Q class) (top #"G -> bk_topBit H X Q") (hi #"G -> ~ paLT X H"))
			#"G -> Q = u1"
			'(Lmpd top @ eord (exp @ sylc absurd (anwl hi) anrr) (La1i anl)))
		(theorem F bkU_same
			((G wff) (C U V H M X Y D B class) (nc #"G -> pNat C") (nu #"G -> pNat U") (nv #"G -> pNat V")
				(nh #"G -> pNat H") (nd #"G -> pNat D") (nm #"G -> pNat M") (mod #"G -> M = pAdd H H")
				(lu #"G -> paLT U H") (lv #"G -> paLT V H") (wd #"G -> paLT D M") (x #"G -> X = pAdd C U")
				(y #"G -> Y = pAdd C V") (sum #"G -> (pAdd Y D = X \/ pAdd Y D = pAdd X M)")
				(top #"G -> bk_topBit H D B"))
			#"G -> bk_ltResult X Y B"
			(let*
				((cmp '(bitrd (Lsyl word_ltCongL x) (Lsyl ordLtCongR y)))
					(lo '(bkU_sameSmall (anwl nu) (anwl nv) (anwl nd) (anwl lu) anr))
					(hi
						'(bkU_sameWrap (anwl nu) (anwl nv) (anwl nd) (anwl nh) (anwl nm) (anwl mod) (anwl lv)
							(anwl wd) anr)))
				`(Lmpd (bkU_dropBase nc nu nv nd nm x y sum)
					(eord
						(exp
							(orrd
								(iand (inotda (sylc absurd (anwl (Lsyl anl ,lo)) (bkU_cancelL (anwll nc) (anwll nu) (anwll nv) (mpbid (anwll ,cmp) anr)))) (bkU_topLo (anwl top) (Lsyl anr ,lo)))))
						(exp
							(orld
								(iand (mpbird (anwl ,cmp) (bkM_addLtD (anwl nc) (anwl nu) (Lsyl anl ,hi))) (bkU_topHi (anwl top) (Lsyl anr ,hi)))))))))
		(theorem F bkU_different
			((G wff) (X Y A B H class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (nh #"G -> pNat H")
				(x #"G -> bk_topBit H X A") (y #"G -> bk_topBit H Y B") (ne #"G -> ~ A = B"))
			#"G -> bk_ltResult X Y B"
			(mm1-proof
				(let* ((A '(Lsyl anl (Lsyl anr anl))) (B 'anrl) (U '(Lsyl anr (Lsyl anr anl))) (V 'anrr))
					(let ((bad (list 'sylc 'absurd '(anwll ne) (list 'mEqTrd A (list 'opsSym B)))))
						(refine
							`(Lmpd x
								(eord (exp (Lmpd (anwl y) (eord (exp ,bad) (exp (orld (iand (bkM_ltLe (anwll nx) ,U (bkM_nlt (anwll ny) (anwll nh) ,V)) ,B)))))) (exp (Lmpd (anwl y) (eord (exp (orrd (iand (inotda (sylc absurd (anwl ,U) (Lmpd (anwl ,V) (sylc ordTrans (anwl (anwll nx)) anr)))) ,B))) (exp ,bad)))))))))))))
