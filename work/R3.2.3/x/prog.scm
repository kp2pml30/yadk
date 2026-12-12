# Transpiled once from R3.2.3/x/prog.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x prog)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 bk main) F) R3.2.3/bk/main:)
		(prefix (only (R3.1.1 r311) F) R3.1.1/r311:))
	(export F)
	(begin
		(define F (unit "R3.2.3/x/prog"))
		(import-unit F R3.2.3/bk/main:F)
		(import-unit F R3.1.1/r311:F)
		# R3.1.1's compiled example `fe_xProg` as a block list; block 0 is the entry
		(def F xc_L () class
			#"ir_pair (ir_block fe_aEntry fe_S0 fe_tInvoke) (ir_pair (ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz)) (ir_pair (ir_block mz fe_S0 fe_tEnd) (ir_pair (ir_block ws_xRet fe_S0 fe_tRet) (ir_pair (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)) (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))))))))))))")
		# A list of 16 cells
		(def F xc_c16 ((A B C D E F G H I J K L M N O P class)) class
			#"ir_pair A (ir_pair B (ir_pair C (ir_pair D (ir_pair E (ir_pair F (ir_pair G (ir_pair H (ir_pair I (ir_pair J (ir_pair K (ir_pair L (ir_pair M (ir_pair N (ir_pair O (ir_pair P cz)))))))))))))))")
		(def F xc_z16 () class #"xc_c16 mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz")
		# Data under budget `B` given as the 16 budget bits `BT`: tables of 2^4 cells, entry `sp fp cp u = 1 0 0 0`, the
		# instance tables of R3.1.1's `fe_xWorld` witness: the stack holds the argument 1 as an i32, the budget bits,
		# all other cells 0 (code 0 is the end block)
		(def F xc_D ((BT class)) class
			#"ir_pair u4 (ir_pair (ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz)))) (ir_pair (ir_pair fe_hOS (ir_pair (ir_tWord ir_w64) (xc_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz))) (ir_pair (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xc_z16)) (ir_pair (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xc_z16)) (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xc_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xc_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xc_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xc_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xc_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz))))))))))")
		(def F xc_D8 () class #"xc_D (xc_c16 c1 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz)")
		(def F xc_D7 () class #"xc_D (xc_c16 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz cz)")))
