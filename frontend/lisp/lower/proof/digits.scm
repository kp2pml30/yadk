# The sums behind 1 round of the loops over digits
(define-library (frontend lisp lower proof digits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digits"))
		(import-unit F logic/word/lia:F)
		(define (sym p) `(opsSym ,p))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (times a b) `(sylc pMulNat ,a ,b))
		(define (plus a b) `(sylc pAddNat ,a ,b))

		(define nine "((((pNat A /\\ pNat B) /\\ (pNat C /\\ pNat D)) /\\ ((pNat E /\\ pNat K) /\\ (pNat L /\\ pNat M))) /\\ pNat N) /\\ ")
		(theorem F lzRoundSum ((A B C D E K L M N class))
			(str nine "(pAdd A B = pAdd (pAdd C D) N /\\ pAdd (pAdd E K) B = pAdd L M) -> pAdd (pAdd A L) M = pAdd (pAdd (pAdd C E) (pAdd D K)) N")
			(proof (by lia :cert ((0 1) (1 -1)))))

		(define sum-given
			(str #"((((pNat B /\ pNat P) /\ (pNat S /\ pNat C)) /\ ((pNat X /\ pNat Y) /\ (pNat A1 /\ pNat A2))) /\ (pNat I /\ (pNat Q /\ pNat D))) /\ "
				#"(pAdd S (pMul C P) = pAdd (pAdd X Y) I /\ pAdd (pAdd A1 A2) C = pAdd Q (pMul D B))"))
		(define (given . path) (apply pth (cons 'anl path)))
		(define B (given 'anl 'anl 'anl 'anl))
		(define P (given 'anl 'anl 'anl 'anr))
		(define S (given 'anl 'anl 'anr 'anl))
		(define C (given 'anl 'anl 'anr 'anr))
		(define X (given 'anl 'anr 'anl 'anl))
		(define Y (given 'anl 'anr 'anl 'anr))
		(define A1 (given 'anl 'anr 'anr 'anl))
		(define A2 (given 'anl 'anr 'anr 'anr))
		(define I (given 'anr 'anl))
		(define Q (given 'anr 'anr 'anl))
		(define D (given 'anr 'anr 'anr))
		# the equation of the round, P times
		(theorem F lzRoundScaled ((B P S C X Y I A1 A2 Q D class))
			(str sum-given " -> pAdd (pAdd (pMul A1 P) (pMul A2 P)) (pMul C P) = pAdd (pMul Q P) (pMul D (pMul P B))")
			(tr
				(sym (tr `(Daddmul ,(plus A1 A2) ,C ,P) `(Lsyl Taddeq1 (Daddmul ,A1 ,A2 ,P))))
				`(Lsyl Tmuleq1 ,(pth 'anr 'anr))
				`(Daddmul ,Q ,(times D B) ,P)
				`(Lsyl Taddeq2 ,(tr `(Dmulass ,D ,B ,P) `(Lsyl Tmuleq2 (Dmulcom ,B ,P))))))
		(theorem F pub lz_sumRound ((B P S C X Y I A1 A2 Q D class))
			(str sum-given " -> pAdd (pAdd S (pMul Q P)) (pMul D (pMul P B)) = pAdd (pAdd (pAdd X (pMul A1 P)) (pAdd Y (pMul A2 P))) I")
			`(Lsyl lzRoundSum (iand
				(iand (iand (iand (iand ,S ,(times C P)) (iand ,X ,Y)) (iand (iand ,(times A1 P) ,(times A2 P)) (iand ,(times Q P) ,(times D (times P B))))) ,I)
				(iand ,(pth 'anr 'anl) lzRoundScaled))))

		(theorem F lzFourSum ((A B C D class)) #"((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) -> pAdd (pAdd (pAdd A B) C) D = pAdd A (pAdd (pAdd B C) D)" (proof (by lia)))
		(define low-given
			(str #"(((pNat E /\ pNat F) /\ (pNat G /\ pNat H)) /\ ((pNat T /\ pNat V) /\ pNat Z)) /\ "
				#"((W = pAdd (pMul E T) F /\ R = pAdd (pMul W Z) G) /\ pMul T Z = pAdd V H)"))
		(define E (given 'anl 'anl 'anl))
		(define F1 (given 'anl 'anl 'anr))
		(define G (given 'anl 'anr 'anl))
		(define H (given 'anl 'anr 'anr))
		(define T (given 'anr 'anl 'anl))
		(define V (given 'anr 'anl 'anr))
		(define Z (given 'anr 'anr))
		(theorem F pub lz_estimateLow ((E F G H R T V W Z class))
			(str low-given " -> R = pAdd (pMul E V) (pAdd (pAdd (pMul E H) (pMul F Z)) G)")
			(tr
				(pth 'anr 'anl 'anr)
				`(Lsyl Taddeq1 ,(tr
					`(Lsyl Tmuleq1 ,(pth 'anr 'anl 'anl))
					`(Daddmul ,(times E T) ,F1 ,Z)
					`(Lsyl Taddeq1 ,(tr `(Dmulass ,E ,T ,Z) `(Lsyl Tmuleq2 ,(pth 'anr 'anr)) `(Dmuladd ,E ,V ,H)))))
				`(Lsyl lzFourSum (iand (iand ,(times E V) ,(times E H)) (iand ,(times F1 Z) ,G)))))
))
