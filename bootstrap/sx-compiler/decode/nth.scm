# Index lookup `bk_nth` on cons chains `ir_pair` (the old index-defined sequences), and the index graph
# `sxb_ix L = relationClass i b (bk_nth L i b)` of a decoded list
(define-library (bootstrap sx-compiler decode nth)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler decode list) F) bootstrap/sx-compiler/decode/list:)
		(prefix (only (backend amd64 block sNode) F) backend/amd64/block/sNode:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/nth"))
		(import-unit F bootstrap/sx-compiler/decode/list:F)
		(import-unit F backend/amd64/block/sNode:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define pair-set '(ax_mp ws_setSet (ax_mp ws_setSet ir_pairIsSet)))
		(theorem F pub sxb_dropEq ((L M J class) (m set)) #"L = M -> (bk_drop L J m <-> bk_drop M J m)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneq1d Teqeq2))
		(theorem F pub sxb_nthEq ((L M J Y class)) #"L = M -> (bk_nth L J Y <-> bk_nth M J Y)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d sxb_dropEq))
		(theorem F sxb_nthZs ((a r set) (Y class) (bound l q x set)) #"bk_nth (ir_pair a r) mz Y <-> Y = a"
			(lets ((le '(Lsyl (bi1i bkS_dropZero) anll))
					(ze '(Lsyl (bi1i ir_pairOp) anr))
					(xa `(Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl ir_pairInj ,(tr (sym ze) le))))))
				`(ibii (!! eex l @ !! eex q @ !! eex x ,(tr (sym 'anlr) xa))
					(!! opsUse l (La1i (ax_mp ,pair-set sxb_setE)) @
						sxn_syl3 bkS_LnthI (Lsyl (bi2i bkS_dropZero) anr) ,(sym 'anl) (Lsyl (bi2i ir_pairOp) anr)))))
		(theorem F sxb_nthSs ((a r set) (N Y class) (bound l m q x set))
			#"pNat N -> (bk_nth (ir_pair a r) (ms N) Y <-> bk_nth r N Y)"
			`(!! opsUse l (La1i (ax_mp ,pair-set sxb_setE)) @ !! exeqd m @ !! exeqd q @ !! exeqd x @ aneq1d @ aneq1d @
				bitrd (Lsyl sxb_dropEq ,(sym 'anr)) (Lsyl bkS_LshGet (sylc bkS_LshInd (Lsyl (bi2i ir_pairOp) anr) anl))))
		(theorem F sxb_dropEqJ ((L J K class) (m set)) #"J = K -> (bk_drop L J m <-> bk_drop L K m)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneq2d Teqeq2))
		(theorem F sxb_nthNilS ((J Y class) (z set) (bound l q x set)) #"zEmpty z -> ~ bk_nth z J Y"
			(lets ((nat '(Lsyl bkS_snthNat (sxn_syl3 bkS_LnthI anll anlr anr)))
					(le '(Lsyl (bi1i bkS_dropZero) (mpbid (Lsyl sxb_dropEqJ anr) (Lsyl anll anl))))
					(z0 `(exp @ Lsyl (con3 (bi1i ir_emptyCz))
						(mtbird (Lsyl Teqeq1 ,(sym le)) (Lsyl (con3 (bi2i ir_emptyCz)) (Lsyl opNonEmpty (Lsyl anr anl))))))
					(zs `(exp @ Lmpd (La1i (ax_mp mEqId (bi2i bkS_dropZero))) @ Lmpd (sylc ordNonzero (Lsyl ,nat anl) anr) @
						Lmpd (Lsyl anll anl) @ Lmpd (Lsyl ,nat anl) @ Lmpd (La1i pZeroNat) (La1i bkS_LpreNo))))
				`(con2 @ !! eex l @ !! eex q @ !! eex x @ casesd ,z0 ,zs)))
		(theorem F pub sxb_nthNil ((J Y class)) #"~ bk_nth cz J Y"
			'(ax_mp ir_czIsSet @ !! opsUse z (!! sxb_setE z) @
				mtbird (Lsyl sxb_nthEq (Lsyl Teqcom anr)) (Lsyl (!! sxb_nthNilS l q x) (Lsyl (bi2i ir_emptyCz) anr))))
		(define (lift2 body)
			`(exp @ !! opsUse a (Lsyl (!! sxb_setE a) anl) @ !! opsUse r (Lsyl (!! sxb_setE r) anlr) @
				bitrd (Lsyl sxb_nthEq (sylc ir_pairEq ,(sym 'anlr) ,(sym 'anr))) ,body))
		(theorem F pub sxb_nthZ ((A R Y class))
			#"ir_isSet A -> ir_isSet R -> (bk_nth (ir_pair A R) mz Y <-> Y = A)"
			(lift2 '(bitrd (La1i (!! sxb_nthZs l q x)) (Lsyl Teqeq2 anlr))))
		(theorem F pub sxb_nthS ((A R N Y class))
			#"ir_isSet A -> ir_isSet R -> pNat N -> (bk_nth (ir_pair A R) (ms N) Y <-> bk_nth R N Y)"
			`(exp @ exp @ !! opsUse a (Lsyl (!! sxb_setE a) anll) @ !! opsUse r (Lsyl (!! sxb_setE r) anllr) @
				bitrd (Lsyl sxb_nthEq (sylc ir_pairEq ,(sym 'anlr) ,(sym 'anr)))
					(bitrd (Lsyl (!! sxb_nthSs l m q x) anllr) (Lsyl sxb_nthEq anr))))))
