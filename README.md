# Affine Hitting to Extended Frege

This repository gives a constructive proof that Extended Frege can efficiently translate a **given** affine Hitting (Hitting(⊕)) refutation of a CNF. It addresses the question in §1.2 of [Filmus et al.'s full version](https://arxiv.org/abs/2302.06241v2). The route uses affine prefix counts and adaptive descent, not polynomial identity testing. It does not find certificates or address P versus NP.

- [Proof](proof.md): affine consistency, uniform arithmetic derivations, one-branch descent, coverage and polynomial size.
- [Compiler and certificate format](SPEC.md): original DIMACS + JSON → DRAT; DRAT-trim elaborates LRAT for CakeML replay.
- [Verification and limits](verification.md): independently replayed v0.2 results.
- [Lean formalization status](FORMALIZATION.md): kernel-checked v0.3 foundations and the remaining general compiler theorem.

```sh
node verify.mjs
node compiler/verify_drat.mjs --local
bash compiler/verify_drat.sh  # requires drat-trim and cake_lpr
```

This is human-directed, AI-assisted research, not a peer-reviewed publication. The Lean project concerns supporting theorems; it does **not** formalize the affine compiler or its general polynomial-size simulation theorem. No priority claim is made.
