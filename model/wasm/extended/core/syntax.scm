# Transpiled once from R2.2-zf.2a/core/syntax.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended core syntax)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm core cong) F) model/wasm/core/cong:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/core/syntax"))
		(import-unit F model/wasm/core/cong:F)
		# Private slice-1 tags (not binary opcodes), as in R2.2-slice `core`: wg-3.0 1.3-syntax.instructions.spectec
		(def F ws_tC32 () class #"mz")
		(def F ws_tC64 () class #"ms ws_tC32")
		(def F ws_tA32 () class #"ms ws_tC64")
		(def F ws_tA64 () class #"ms ws_tA32")
		(def F ws_tS32 () class #"ms ws_tA64")
		(def F ws_tS64 () class #"ms ws_tS32")
		(def F ws_tE32 () class #"ms ws_tS64")
		(def F ws_tE64 () class #"ms ws_tE32")
		(def F ws_tZ32 () class #"ms ws_tE64")
		(def F ws_tZ64 () class #"ms ws_tZ32")
		(def F ws_tGet () class #"ms ws_tZ64")
		(def F ws_tSet () class #"ms ws_tGet")
		(def F ws_tBlock () class #"ms ws_tSet")
		(def F ws_tLoop () class #"ms ws_tBlock")
		(def F ws_tBr () class #"ms ws_tLoop")
		(def F ws_tBrIf () class #"ms ws_tBr")
		(def F ws_tCall () class #"ms ws_tBrIf")
		(def F ws_tRet () class #"ms ws_tCall")
		(def F ws_tLoad () class #"ms ws_tRet")
		(def F ws_tStore () class #"ms ws_tLoad")
		(def F ws_tSize () class #"ms ws_tStore")
		# Slice-2 tags; `call_indirect` has none yet (WFD6 open)
		(def F ws_tIf () class #"ms ws_tSize")
		(def F ws_tTail () class #"ms ws_tIf")
		(def F ws_tGrow () class #"ms ws_tTail")
		# Instruction `(tag, immediate)`; code is a `ws_cons` list ending in `mz`, in execution order.
		# `block` / `loop` take `ws_pr (ws_pr Ps Rs) Body`, `if` takes `ws_pr (ws_pr Ps Rs) (ws_pr Then Else)`
		(def F ws_inst ((Op Imm class)) class #"ws_pr Op Imm")
		(def F ws_cons ((X L class)) class #"ws_pr X L")
		# Function: parameter, result and local type lists (sequences of 0 = i32, 1 = i64), body, annotated operand peak
		(def F ws_func ((Ps Rs Vs Body Peak class)) class #"ws_pr Ps (ws_pr Rs (ws_pr Vs (ws_pr Body Peak)))")
		(def F ws_params ((F class)) class #"ws_fst F")
		(def F ws_results ((F class)) class #"ws_fst (ws_snd F)")
		(def F ws_locals ((F class)) class #"ws_fst (ws_snd (ws_snd F))")
		(def F ws_body ((F class)) class #"ws_fst (ws_snd (ws_snd (ws_snd F)))")
		(def F ws_peak ((F class)) class #"ws_snd (ws_snd (ws_snd (ws_snd F)))")
		# Closed module: function table (a sequence of functions), initial and maximum memory pages, data octets placed at offset 0
		(def F ws_module ((Fs Pages Max Data class)) class #"ws_pr Fs (ws_pr Pages (ws_pr Max Data))")
		(def F ws_funcs ((M class)) class #"ws_fst M")
		(def F ws_pages ((M class)) class #"ws_fst (ws_snd M)")
		(def F ws_maxPages ((M class)) class #"ws_fst (ws_snd (ws_snd M))")
		(def F ws_data ((M class)) class #"ws_snd (ws_snd (ws_snd M))")
		# Getters: `ws_sndN` walks `N` pairs to the right
		(theorem F ws_snd2 ((A B C class)) #"ws_snd (ws_snd (ws_pr A (ws_pr B C))) = C"
			'(mEqTr (ws_sndEq ws_sndPr) ws_sndPr))
		(theorem F ws_snd3 ((A B C D class)) #"ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C D))))) = D"
			'(mEqTr (ws_sndEq ws_snd2) ws_sndPr))
		(theorem F ws_snd4 ((A B C D E class))
			#"ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D E))))))) = E"
			'(mEqTr (ws_sndEq ws_snd3) ws_sndPr))
		(theorem F ws_snd5 ((A B C D E F class))
			#"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E F))))))))) = F"
			'(mEqTr (ws_sndEq ws_snd4) ws_sndPr))
		(theorem F ws_snd6 ((A B C D E F G class))
			#"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F G))))))))))) = G"
			'(mEqTr (ws_sndEq ws_snd5) ws_sndPr))
		(theorem F ws_snd7 ((A B C D E F G H class))
			#"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F (ws_pr G H))))))))))))) = H"
			'(mEqTr (ws_sndEq ws_snd6) ws_sndPr))
		(theorem F ws_fst1 ((A B C class)) #"ws_fst (ws_snd (ws_pr A (ws_pr B C))) = B"
			'(mEqTr (ws_fstEq ws_sndPr) ws_fstPr))
		(theorem F ws_fst2 ((A B C D class)) #"ws_fst (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C D))))) = C"
			'(mEqTr (ws_fstEq ws_snd2) ws_fstPr))
		(theorem F ws_fst3 ((A B C D E class))
			#"ws_fst (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D E))))))) = D"
			'(mEqTr (ws_fstEq ws_snd3) ws_fstPr))
		(theorem F ws_fst4 ((A B C D E F class))
			#"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E F))))))))) = E"
			'(mEqTr (ws_fstEq ws_snd4) ws_fstPr))
		(theorem F ws_fst5 ((A B C D E F G class))
			#"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F G))))))))))) = F"
			'(mEqTr (ws_fstEq ws_snd5) ws_fstPr))
		(theorem F ws_fst6 ((A B C D E F G H class))
			#"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F (ws_pr G H))))))))))))) = G"
			'(mEqTr (ws_fstEq ws_snd6) ws_fstPr))
		(theorem F pub ws_getOp ((Op Imm class)) #"ws_fst (ws_inst Op Imm) = Op"
			'ws_fstPr)
		(theorem F pub ws_getImm ((Op Imm class)) #"ws_snd (ws_inst Op Imm) = Imm"
			'ws_sndPr)
		(theorem F pub ws_getParams ((Ps Rs Vs Body Peak class))
			#"ws_params (ws_func Ps Rs Vs Body Peak) = Ps"
			'ws_fstPr)
		(theorem F pub ws_getResults ((Ps Rs Vs Body Peak class))
			#"ws_results (ws_func Ps Rs Vs Body Peak) = Rs"
			'ws_fst1)
		(theorem F pub ws_getLocals ((Ps Rs Vs Body Peak class))
			#"ws_locals (ws_func Ps Rs Vs Body Peak) = Vs"
			'ws_fst2)
		(theorem F pub ws_getBody ((Ps Rs Vs Body Peak class)) #"ws_body (ws_func Ps Rs Vs Body Peak) = Body"
			'ws_fst3)
		(theorem F pub ws_getPeak ((Ps Rs Vs Body Peak class)) #"ws_peak (ws_func Ps Rs Vs Body Peak) = Peak"
			'ws_snd4)
		(theorem F pub ws_getFuncs ((Fs Pages Max Data class)) #"ws_funcs (ws_module Fs Pages Max Data) = Fs"
			'ws_fstPr)
		(theorem F pub ws_getPages ((Fs Pages Max Data class))
			#"ws_pages (ws_module Fs Pages Max Data) = Pages"
			'ws_fst1)
		(theorem F pub ws_getMax ((Fs Pages Max Data class))
			#"ws_maxPages (ws_module Fs Pages Max Data) = Max"
			'ws_fst2)
		(theorem F pub ws_getData ((Fs Pages Max Data class)) #"ws_data (ws_module Fs Pages Max Data) = Data"
			'ws_snd3)
		# Memory instance: current page count and its octets
		(def F ws_memory ((P Oct class)) class #"ws_pr P Oct")
		(def F ws_mPages ((Mem class)) class #"ws_fst Mem")
		(def F ws_mBytes ((Mem class)) class #"ws_snd Mem")
		(theorem F pub ws_getMPages ((P Oct class)) #"ws_mPages (ws_memory P Oct) = P"
			'ws_fstPr)
		(theorem F pub ws_getMBytes ((P Oct class)) #"ws_mBytes (ws_memory P Oct) = Oct"
			'ws_sndPr)
		# Configuration: tag `mz` and (code, operand stack, locals, labels, caller frames, used slots, memory instance)
		(def F ws_run ((C K V L F U Mem class)) class
			#"ws_pr mz (ws_pr C (ws_pr K (ws_pr V (ws_pr L (ws_pr F (ws_pr U Mem))))))")
		(def F ws_code ((S class)) class #"ws_fst (ws_snd S)")
		(def F ws_stack ((S class)) class #"ws_fst (ws_snd (ws_snd S))")
		(def F ws_vars ((S class)) class #"ws_fst (ws_snd (ws_snd (ws_snd S)))")
		(def F ws_labels ((S class)) class #"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd S))))")
		(def F ws_frames ((S class)) class #"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd S)))))")
		(def F ws_used ((S class)) class #"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd S))))))")
		(def F ws_mem ((S class)) class #"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd S))))))")
		# Terminal outcomes: success with results, budget exhaustion, memory bounds trap, malformed state
		(def F ws_ok ((K Mem class)) class #"ws_pr (ms mz) (ws_pr K Mem)")
		(def F ws_budget ((Mem class)) class #"ws_pr (ms (ms mz)) Mem")
		(def F ws_bounds ((Mem class)) class #"ws_pr (ms (ms (ms mz))) Mem")
		(def F ws_bad ((Mem class)) class #"ws_pr (ms (ms (ms (ms mz)))) Mem")
		(def F ws_live ((S class)) wff #"~ S = mz /\ ws_fst S = mz")
		(theorem F pub ws_getCode ((C K V L F U Mem class)) #"ws_code (ws_run C K V L F U Mem) = C"
			'ws_fst1)
		(theorem F pub ws_getStack ((C K V L F U Mem class)) #"ws_stack (ws_run C K V L F U Mem) = K"
			'ws_fst2)
		(theorem F pub ws_getVars ((C K V L F U Mem class)) #"ws_vars (ws_run C K V L F U Mem) = V"
			'ws_fst3)
		(theorem F pub ws_getLabels ((C K V L F U Mem class)) #"ws_labels (ws_run C K V L F U Mem) = L"
			'ws_fst4)
		(theorem F pub ws_getFrames ((C K V L F U Mem class)) #"ws_frames (ws_run C K V L F U Mem) = F"
			'ws_fst5)
		(theorem F pub ws_getUsed ((C K V L F U Mem class)) #"ws_used (ws_run C K V L F U Mem) = U"
			'ws_fst6)
		(theorem F pub ws_getMem ((C K V L F U Mem class)) #"ws_mem (ws_run C K V L F U Mem) = Mem"
			'ws_snd7)
		(theorem F pub ws_runLive ((C K V L F U Mem class)) #"ws_live (ws_run C K V L F U Mem)"
			'(iani ws_prNe ws_fstPr))
		(theorem F pub ws_runEq ((C K V L F U Mem C2 K2 V2 L2 F2 U2 Mem2 class))
			#"C = C2 -> K = K2 -> V = V2 -> L = L2 -> F = F2 -> U = U2 -> Mem = Mem2 -> ws_run C K V L F U Mem = ws_run C2 K2 V2 L2 F2 U2 Mem2"
			'(exp @ exp @ exp @ exp @ exp @ exp @ sylc ws_prEq (La1i mEqId) @ sylc ws_prEq an6l @ sylc ws_prEq
				(Lsyl anr an5l) @ sylc ws_prEq (Lsyl anr an4l) @ sylc ws_prEq (Lsyl anr an3l) @ sylc ws_prEq
				(Lsyl anr anll) @ sylc ws_prEq anlr anr))))
