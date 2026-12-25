# Proofs on octets in front of others, by the list of what writes them, the outermost first: (c K) for the octet K, (u NAT LT)
# for `bw-32` of a number, by the proofs that it is one and has 32 bits
(define-library (backend wasm proof file octs)
	(import (owl toplevel)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-bootstrap proof sx lits) lt)
		(only (backend object proof tac) same)
		(only (backend wasm proof file nums) lit-cons))
	(export nn nats c lit layers law nats-of byte-is lit-is)
	(begin
		(define (nn k) `(La1i ,(sxb-isnat k)))
		(define (nats p) `(Lsyl bwi_nats ,p))
		(define (c k) (list 'c k))
		(define (lit k) `(u ,(nn k) (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (La1i ,(lt k #x100000000)))))
		# they are octets, before the octets R
		(define (layers ls r)
			(foldr (λ (l r) (if (eq? (car l) 'c) (lit-cons (cadr l) r) `(Lsyl bwo_32 (iand (iand ,(cadr l) ,(caddr l)) ,r)))) r ls))
		(define (nats-of ls r)
			(foldr (λ (l r) (if (eq? (car l) 'c) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(nn (cadr l))) ,r) `(sylc bw_32Ty ,(cadr l) ,r))) r ls))
		# appending a set, by RS, goes behind them, where P says what it comes to at the list of numbers R
		(define (law ls r rs p)
			(cdr (foldr
				(λ (l acc)
					(let ((in (car acc)) (p (cdr acc)))
						(cons (nats-of (list l) in)
							(if (eq? (car l) 'c) `(mEqTrd (Lsyl bwa_cons (iand ,(nn (cadr l)) (iand ,in ,rs))) (Lsyl bwa_consEq ,p))
								`(mEqTrd (Lsyl bwa_32 (iand ,(cadr l) (iand ,in ,rs))) (sylc bw_32Eq ,same ,p))))))
				(cons r p) ls)))
		# the rules for the octet K, and for `bw-32` of K, before the numbers R; IS is a closed proof that the numeral K is the value
		(define (value k is) (if is `(mEqTrd ,(sxb-natv k) (La1i ,is)) (sxb-natv k)))
		(define (byte-is k is r) `(mpbid (Lsyl congr_wb_byte (iand ,same (iand ,(value k is) ,same))) (Lsyl bwn_byte (iand ,(nn k) ,r))))
		(define (lit-is k is r)
			`(mpbid (Lsyl congr_wb_u (iand ,same (iand ,same (iand ,(value k is) ,same)))) (Lsyl bwn_u32 (iand (iand ,(nn k) ,(caddr (lit k))) ,r))))))
