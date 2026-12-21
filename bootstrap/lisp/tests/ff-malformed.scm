# A node made by user code whose child is not an ff: put fails, it does not read past it
(print (get (mkt 24 #f 2 3 #f) 2 0))
(put (mkt 25 #f 2 3 7) 5 0)
