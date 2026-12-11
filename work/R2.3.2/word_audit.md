# Word Accessor Audit

```sh
python3 word_audit.py PROOF.mmb...
```

Pass each freshly built, unstripped `.mmb`, e.g. `mm0-rs compile` of ya-elab's MMU. The corpus gate (task R2.3.2, `ya-elab/corpus/R2.3.2.controls`) runs it on our MMB of `yair/verified` and checks that it rejects a leaking accessor proof (`wordAuditLeak`, `wW` unfolded by `id`, added to `yair/word2.scm`). The tool builds an instrumented copy of the local `mm0-c` in `build/word_audit/` using `cc`. No changes to the proof, axioms, or ordinary verifier

MMB v1 `Unfold` (`0x1B`) has **no term-ID operand**. The verifier takes the head of the conversion obligation from its proof stack. The audit inspects that resolved ID on every `Unfold`, including local proofs and expansions after `Sym` or `Cong`. It rejects the 8 concrete accessors `wW`, `wNum`, `wAdd`, `wSub`, `wLt`, `wZext`, `wByte`, `wOp` and the representation helpers `wKey`, `wR`. The only exceptions are exact (theorem, allowed accessor) pairs for the word-layer congruences listed in `word_audit.h`. Reported exception counts count opcodes, not theorems

Scope: emitted proofs in the supplied closure, not every file on disk. The audit trusts the local compiler's index for names; it does not authenticate arbitrary MMBs. For verification against the public MM0 specification and the axiom inventory, run the ordinary checker separately. Law bodies, `wWc`, and numeral definitions may still unfold. The audit is not a ban on mentioning encodings, a statement audit, or a proof that another word model satisfies the laws
