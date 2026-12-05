theorem hWordCong (A B: class): $ A = B -> (x_word A <-> x_word B) $ = '(aneqd bNatCong word_ltCongL);
theorem hWordAt (S K: class) (j: set) (h:$ x_word (x_reg S K) $): $ ~ x_word (x_reg S j) -> ~ j = K $ = '(con3 (mpi h (Lsyl (Lsyl Lbi2 hWordCong) x_atCong)));
theorem hPoint (R S: class) (j:set) (P F:wff) (h:$ ~ x_word (x_reg S j) -> F $) (f:$ F -> x_reg S j = x_reg R j $) (v:$ P -> x_word (x_reg R j) $): $ P -> x_word (x_reg S j) $ = '(ax_3 (Lsyl (con3 v) (Lmpd Lid (Lsyl (Lsyl con3 (Lsyl Lbi2 hWordCong)) (Lsyl f h)))));
theorem hResult (M P R N S B Z D: class): $ x_writeStep M P R N S B Z D -> x_word Z $ = '(Lsyl (eori anll anll) (Lsyl anr x_writeProjection));
