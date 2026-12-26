# The state in front of a text that is only known to be in the whole ELF: nothing waits behind the end of what is written
(define-library (backend baseline proof comes)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend baseline proof relate) core-of)
		(prefix (only (backend baseline proof patched) F) backend/baseline/proof/patched:)
		(prefix (only (backend baseline proof shapes) F) backend/baseline/proof/shapes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/comes"))
		(import-unit F backend/baseline/proof/patched:F)
		(import-unit F backend/baseline/proof/shapes:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(theorem F pub blt_owedText ((V Vf Ls Z K I P E L class))
			#"blt_owed V Vf Ls Z K I /\ ((pNat I /\ pNat P) /\ ~ paLT P I) -> abl_text Vf E L P mz -> abl_text V E L P mz"
			(let ((ends (on 'anl 'anl 'anr)) (more `(sylc pAddNat (La1i pZeroNat) ,(on 'anr 'anl))))
				(named `(exp (iand ,(on 'anr 'anl) (iand
					(Lmpd ,(on 'anr 'anr 'anl) (Lsyl (!! alimd j (exp (exp (Lsyl (!! blt_owedBack j1 b p u a) (iand
						(iand ,(on 'anl 'anl 'anl) (iand (iand ,(pth ends 'anl 'anl) (sylc pAddNat ,(pth ends 'anl 'anr) ,more)) (Lsyl blt_moreEnd (iand ,ends ,more))))
						(Lmpd anr ,(on 'anl 'anr))))))) anl))
					,(on 'anr 'anr 'anr)))))))
		(theorem F pub blr_coreComes ((J V Vf M A B C O S G I Q H U D X Mi Ls Ad K class))
			#"(bls_core J V M A B C O S G I Q H U D I sx_Nil Ls sx_Nil /\ blt_owed V Vf Ls Ad K I) /\ blt_text Vf Ls X I Mi -> bls_core J V M A B C O S G I Q H U D Mi X Ls sx_Nil"
			(let* ((core (on 'anl 'anl)) (to (core-of core 'to)) (text (on 'anr)) (nat (core-of core 'nat-i)))
				`(iand ,(core-of core 'ground) (iand (iand
						(iand ,(fst to) (iand (iand ,(on 'anr 'anl 'anr) ,(pth to 'anr 'anl 'anr)) (Lmpd ,(snd text) (Lsyl blt_owedText (iand ,(on 'anl 'anr) (iand (iand ,nat ,nat) (Lsyl ordIrrefl ,nat)))))))
						,(core-of core 'pos))
					(iand ,(core-of core 'room) (iand ,(core-of core 'places-type) ,(core-of core 'places)))))))
))
