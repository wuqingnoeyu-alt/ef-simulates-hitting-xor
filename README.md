# Affine Hitting to Extended Frege

**Research note v0.1, for independent review.** This repository presents a constructive proof that Extended Frege can efficiently translate a **given** affine Hitting (Hitting(⊕)) refutation of a CNF. It addresses the question identified in §1.2 of [Filmus et al.'s full version](https://arxiv.org/abs/2302.06241v2). The route uses affine prefix counts and adaptive descent, not polynomial identity testing. It is not an algorithm for finding a certificate, nor a result on P versus NP.

- [Read the proof](proof.md): affine consistency, uniform EF arithmetic derivations, one-branch descent, coverage and the polynomial size bound.
- [Read the verification limits](verification.md): what was exercised, which edge cases were included, and what is not yet machine checked.
- Run the checks locally with Node.js 20 or later and no dependencies: `node verify.mjs`.

This is a human-directed, AI-assisted research draft. It has not been peer reviewed. There is no claim of priority and no Lean formalization, DRAT/LRAT emitter, or independently checked full EF proof in this version.
