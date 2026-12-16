(import (out mmb) (out link))

(define (main sys)
	(lets ((n 1024) (args (reverse (iota 0 1 n))) (de (dedup n))
			(id _ (subst de (list n de 0 '()) args)))
		(if (not (= id (- n 1))) (error "substitution changed argument order"))
		# keys that differ in 1 element are different nodes, and a key made again is the same 1, shared
		(lets ((keys (append (map (λ (i) (list 'term i 1 2 3)) (iota 0 1 n)) (map (λ (i) (list 'term 'f 1 i 3)) (iota 0 1 n))
					(list (list 'cong 'f 1 2 3) (list 'term 'g))))
				(ids de (add-all add de keys)) (again de2 (add-all add de keys)))
			(if (not (equal? ids (iota n 1 (+ n (length keys))))) (error "distinct keys share a node"))
			(if (not (equal? ids again)) (error "a key made again is another node"))
			(if (or (any (λ (id) (shared? de id)) ids) (not (all (λ (id) (shared? de2 id)) ids))) (error "wrong sharing")))
		0))
