# The gate's headline: the demos, and what the generator refuses or makes, checked when the unit is built
(define-library (bootstrap sx rec check)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx rec gen) rec-fn-try rec-group-try rec-cong-table rec-fn-suffix?)
		(only (bootstrap sx rec sized) rec-sized-try)
		(prefix (only (bootstrap sx rec demo) F) bootstrap/sx/rec/demo:)
		(prefix (only (bootstrap sx rec sx) F) bootstrap/sx/rec/sx:)
		(prefix (only (bootstrap sx rec size) F) bootstrap/sx/rec/size:)
		(prefix (only (bootstrap sx rec fold) F) bootstrap/sx/rec/fold:)
		(prefix (only (bootstrap sx rec group) F) bootstrap/sx/rec/group:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/check"))
		(import-unit F bootstrap/sx/rec/demo:F)
		(import-unit F bootstrap/sx/rec/sx:F)
		(import-unit F bootstrap/sx/rec/size:F)
		(import-unit F bootstrap/sx/rec/fold:F)
		(import-unit F bootstrap/sx/rec/group:F)
		(define (refused? r msg) (and (pair? r) (eq? (car r) 'rec-refused) (equal? (cadr r) msg)))
		(define nat-body (λ (call) (list 'ws_if '(pNat X) (list 'ws_if '(wceq X (mz)) '(mz) call) '(mz))))
		(define (def-value ds name)
			(let ((d (find (λ (d) (and (eq? (car (cadr d)) 'def) (eq? (cadr (cadr d)) name))) ds))) (and d (list-ref (cadr d) 5))))
		(define (count-cs e) (if (pair? e) (+ (if (eq? (car e) 'rec_cs) 1 0) (fold + 0 (map count-cs (cdr e)))) 0))
		(define helper '(def chk_h ((reg R class ()) (reg X class ())) (class ()) () (ms (rec_app R (rec_pd X)))))
		(define tests
			(list
				(cons "a nested call is refused"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk (nat-body '(rec_app R (rec_app R (rec_pd X)))) 'X 'auto) "a call inside a call's argument:")))
				(cons "a call on X itself has no decrease lemma"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk (nat-body '(rec_app R X)) 'X 'auto) "no decrease lemma for call site")))
				(cons "a name of fn (rec_T) is taken"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'rec (nat-body '(rec_app R (rec_pd X))) 'X 'auto) "the name is taken:")))
				(cons "a function made twice"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'dbl (nat-body '(rec_app R (rec_pd X))) 'X 'auto) "the name is taken:")))
				(cons "the unary def's name is taken too"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk (nat-body '(rec_app R (rec_pd X))) 'X 'auto '(unary dbl)) "the name is taken:")))
				(cons "a head with no congruence"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk (nat-body '(rec_G (rec_app R (rec_pd X)) X)) 'X 'auto) "no congruence for")))
				(cons "decreases are counted"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk (nat-body '(rec_app R (rec_pd X))) 'X '()) "call sites and decreases differ:")))
				(cons "a helper's call is a call site, a condition with a call is no guard"
					(λ (env)
						(let ((ds (rec-fn-try env rec-cong-table 'chk
									(nat-body '(ws_if (wceq (rec_app R (rec_pd X)) (mz)) (chk_h R X) (mz))) 'X 'auto (list 'helpers helper))))
							(and (pair? ds) (not (eq? (car ds) 'rec-refused)) (= (count-cs (def-value ds 'chk_L)) 2)))))
				(cons "an argument of a value not known sized has no decrease lemma"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk
							'(ws_if (sx_isNat X) (ws_if (wceq (sx_head X) (sym_Z)) (mz) (rec_app R (sx_arg2 X))) (mz)) '(sx_size X) 'auto)
						"no decrease lemma for call site")))
				(cons "a sized value's argument 2 decreases"
					(λ (env) (let ((ds (rec-fn-try env rec-cong-table 'chk
								'(ws_if (sx_sized X) (rec_app R (sx_arg2 X)) (mz)) '(sx_size X) 'auto)))
							(and (pair? ds) (not (eq? (car ds) 'rec-refused))))))
				(cons "the tail of a list that may be empty has no decrease lemma"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk
							'(ws_if (sx_lsized X) (ms (rec_app R (ws_snd X))) (mz)) '(sx_lsize X) 'auto)
						"no decrease lemma for call site")))
				(cons "a packed argument that shrinks another component than the measured one has no decrease lemma"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk
							'(ws_if (wa (sx_sized (ws_fst X)) (sx_sized (ws_snd X))) (rec_app R (ws_pr (sx_arg1 (ws_fst X)) (ws_snd X))) (mz))
							'(sx_size (ws_snd X)) 'auto)
						"no decrease lemma for call site")))
				(cons "a packed argument's measured component decreases only when it is sized"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk
							'(ws_if (sx_sized (ws_fst X)) (rec_app R (ws_pr (ws_fst X) (sx_arg1 (ws_snd X)))) (mz))
							'(sx_size (ws_snd X)) 'auto)
						"no decrease lemma for call site")))
				(cons "sizedness needs a rule lemma"
					(λ (env) (refused? (rec-sized-try env 'chk 'sx_sizeArg1 '()) "not a rule lemma:")))
				(cons "sizedness refuses a rule whose cases build no constructor"
					(λ (env) (refused? (rec-sized-try env 'chk 'sxz_RAt '()) "not a constructor:")))
				(cons "a chain of 2 arguments of a value not known sized has no decrease lemma"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk
							'(ws_if (sx_isNat X) (rec_app R (sx_arg2 (sx_arg1 X))) (mz)) '(sx_size X) 'auto)
						"no decrease lemma for call site")))
				(cons "a chain of arguments of another value than the measured one has no decrease"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk
							'(ws_if (wa (sx_sized (ws_fst X)) (sx_sized (ws_snd X)))
								(rec_app R (ws_pr (ws_fst X) (sx_arg1 (sx_arg2 (ws_fst X))))) (mz))
							'(sx_size (ws_snd X)) 'auto)
						"no decrease lemma for call site")))
				(cons "a chain through a non-argument has no decrease"
					(λ (env) (refused? (rec-fn-try env rec-cong-table 'chk
							'(ws_if (sx_sized X) (rec_app R (sx_arg1 (sx_head (sx_arg1 X)))) (mz)) '(sx_size X) 'auto)
						"no decrease lemma for call site")))
				(cons "a member's call on the same argument has no decrease lemma"
					(λ (env) (refused? (rec-group-try env rec-cong-table 'chk
							'((ca (ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (rec_app (R cb) (rec_pd X))) (mz)))
								(cb (ws_if (pNat X) (rec_app (R ca) X) (mz))))
							'X 'auto '(dec-lemmas rec_pdDecC))
						"no decrease lemma for call site")))
				(cons "by tag, a call on a later member is refused"
					(λ (env) (refused? (rec-group-try env rec-cong-table 'chk
							'((ca (ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (rec_app (R cb) (rec_pd X))) (mz)))
								(cb (ws_if (pNat X) (rec_app (R ca) X) (mz))))
							'X 'auto '(dec-lemmas rec_pdDecC) '(tag))
						"a call raises the tag, member")))
				(cons "by tag, a call on an earlier member needs no decrease"
					(λ (env) (let ((r (rec-group-try env rec-cong-table 'chk
							'((ca (ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (rec_app (R ca) (rec_pd X))) (mz)))
								(cb (ws_if (pNat X) (rec_app (R ca) (ms X)) (mz))))
							'X 'auto '(dec-lemmas rec_pdDecC) '(tag))))
						(and (pair? r) (not (eq? (car r) 'rec-refused))))))
				(cons "a call of no member is refused"
					(λ (env) (refused? (rec-group-try env rec-cong-table 'chk
							'((ca (ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (rec_app (R cz) (rec_pd X))) (mz)))) 'X 'auto)
						"a call of no member:")))
				(cons "a bare R in a member is refused"
					(λ (env) (refused? (rec-group-try env rec-cong-table 'chk '((ca (ws_if (pNat X) R (mz)))) 'X 'auto)
						"R outside a call (rec_app (R g) t):")))
				(cons "a bare R as the group's measure is refused"
					(λ (env) (refused? (rec-group-try env rec-cong-table 'chk '((ca (mz))) 'R 'auto)
						"R outside a call (rec_app (R g) t):")))
				(cons "a member's name is checked"
					(λ (env) (refused? (rec-group-try env rec-cong-table 'chk
							'((ev (ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (rec_app (R ev) (rec_pd X))) (mz)))) 'X 'auto '(dec-lemmas rec_pdDecC))
						"the name is taken:")))
				(cons "reserved suffixes"
					(λ (env) (and (rec-fn-suffix? "_step") (rec-fn-suffix? "_dec12") (rec-fn-suffix? "Eq") (not (rec-fn-suffix? "_dec")) (not (rec-fn-suffix? "_x")))))))
		(generate F
			(λ (env m)
				(for-each (λ (t) (if (not ((cdr t) env)) (error "bootstrap/sx/rec/check: failed:" (car t)))) tests)
				'()))))
