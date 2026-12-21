# Random puts (in the VM) and dels keep an ff a red-black tree: its root black, no red node with a
# red child, as many black nodes on every path, its keys in order

(define (red-node? ff) (and ff (eq? (type ff) 25)))

# the black height of ff, or #false when it is not a red-black tree with keys between lo and hi
(define (height ff lo hi)
	(if (not ff)
		1
		(lets ((l k v r (values (ref ff 1) (ref ff 2) (ref ff 3) (ref ff 4)))
				(hl (height l lo k))
				(hr (height r k hi)))
			(and hl hr (= hl hr)
				(or (not lo) (< lo k))
				(or (not hi) (< k hi))
				(not (and (red-node? ff) (or (red-node? l) (red-node? r))))
				(+ hl (if (red-node? ff) 0 1))))))

(define (work rs ff n)
	(cond
		((not (and (not (red-node? ff)) (height ff #f #f)))
			(print "not a red-black tree after " n " steps"))
		((eq? n 0)
			(print "ok"))
		(else
			(lets ((rs op (rand rs 3)) (rs k (rand rs 500)))
				(work rs (if (eq? op 0) (del ff k) (put ff k n)) (- n 1))))))

(work (seed->rands seed) empty 5000)
