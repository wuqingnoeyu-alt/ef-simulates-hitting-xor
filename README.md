# Affine Hitting to Extended Frege

**Research note, for independent review.** This repository gives a constructive argument that a **given** Hitting(⊕) refutation of a CNF can be translated into an Extended Resolution refutation of polynomial encoded size, and hence, by the standard correspondence, into Extended Frege. The route uses affine prefix counts and adaptive descent, not polynomial identity testing. It does not find certificates, and it is not a result about P versus NP.

The work is human-directed and AI-assisted, and it has not been peer reviewed. No priority claim is made.

## What Lean checks, and what it does not

The main Lean theorem is [`ER.affineSparsePolynomialRefutation`](lean/HittingXor/SparsePolynomial.lean). From a standard affine certificate and its original CNF, with every original variable index strictly below the stated arena `n`, it constructs a typed Extended Resolution derivation of the empty clause. If `L` is the bit length of the documented sparse input encoding, the complete encoded output, including its raw-name dictionary and arena header, has at most `2^84 · L^23` bits. That degree and coefficient are fixed conservative bounds, not runtime or practical size estimates.

Lean 4.16.0 kernel-checks this theorem. [FORMALIZATION.md](FORMALIZATION.md) records an audit of 480 named declarations with no `sorry` and no custom axioms: only `propext`, `Classical.choice`, and `Quot.sound` appear.

The same formalization does **not**:

- formalize Extended Frege (the EF claim is the standard p-equivalence with Extended Resolution, cited in prose);
- prove a verified polynomial **runtime** (the theorem is about proof size);
- certify the separate JavaScript DRAT emitter, or claim that this emitter was extracted from Lean;
- accept and check arbitrary untrusted bitstreams (`replaySparseRoundTrip` concerns packages the formalization itself constructs).

## Relation to the open question

Filmus, Hirsch, Riazanov, Smal and Vinyals, *Proving Unsatisfiability with Hitting Formulas* ([arXiv:2302.06241v2](https://arxiv.org/abs/2302.06241v2); [ECCC TR23-016](https://eccc.weizmann.ac.il/report/2023/016/); ITCS 2024, [DOI: 10.4230/LIPIcs.ITCS.2024.48](https://doi.org/10.4230/LIPIcs.ITCS.2024.48)), already p-simulate ordinary Hitting and several variants in Extended Frege using a Raz–Shpilka-style noncommutative PIT. In §1.2 they write that the argument does not work as is for Hitting(⊕), and that they therefore do not know even an Extended Frege simulation of Hitting(⊕), though they expect one to exist.

This note claims such a simulation for CNF refutations, by a different construction, formalized in Lean at the Extended Resolution level. It does not address the other questions left in §1.2.

A Hitting(⊕) refutation is an unsatisfiable hitting(⊕) formula: a conjunction of ⊕-clauses whose falsifying sets partition `{0,1}^n` into affine flats, each of which falsifies some clause of the input CNF. The Lean certificate uses this semantic weakening, which is polynomially interconvertible with the literal-inclusion encoding of Definition 2.11.

## How to read the repository

- [proof.md](proof.md): the mathematical construction.
- [FORMALIZATION.md](FORMALIZATION.md): precise Lean scope, including the encoded-size theorem and its boundaries.
- [SPEC.md](SPEC.md): DIMACS/JSON input, DRAT output (DRAT-trim elaborates LRAT for CakeML replay), and the sparse bitstream used in the size theorem.
- [verification.md](verification.md): independent DRAT/LRAT replay of the JavaScript emitter on finite v0.2 fixtures. Those fixtures are finite tests. The general result is the Lean theorem above.

## Build the Lean project

Use the pinned toolchain Lean 4.16.0 (`lean/lean-toolchain`). There is no Mathlib dependency.

```sh
cd lean
lake build
lake env lean NoSorryCheck.lean
```

The audit should mention 480 declarations and allow only `propext`, `Classical.choice`, and `Quot.sound`.

## Other checks (not a substitute for the general formalization)

Node.js, no extra packages. The workflow in `.github/workflows/verify.yml` uses Node.js 24.

```sh
node verify.mjs
node compiler/verify_drat.mjs --local
bash compiler/verify_drat.sh  # requires drat-trim and cake_lpr
```

The v0.1 script still checks the affine counting model and arithmetic templates on small instances. The JavaScript DRAT compiler is tested by independent DRAT/LRAT checkers; Lean does not certify that implementation.

## References

1. Yuval Filmus, Edward A. Hirsch, Artur Riazanov, Alexander Smal, and Marc Vinyals. *Proving Unsatisfiability with Hitting Formulas*. [arXiv:2302.06241v2](https://arxiv.org/abs/2302.06241v2); [ECCC TR23-016](https://eccc.weizmann.ac.il/report/2023/016/); ITCS 2024, [DOI: 10.4230/LIPIcs.ITCS.2024.48](https://doi.org/10.4230/LIPIcs.ITCS.2024.48). Open question: §1.2; Hitting(⊕): Definitions 2.10 and 2.11.
2. Sravanthi Chede, Leroy Chew, and Anil Shukla. *Circuits, Proofs and Propositional Model Counting*. FSTTCS 2024, [DOI: 10.4230/LIPIcs.FSTTCS.2024.18](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.18).
3. For the standard p-equivalence of Extended Frege and Extended Resolution, see Robert A. Reckhow, *On the Lengths of Proofs in the Propositional Calculus*, PhD thesis, University of Toronto, 1976; Stephen A. Cook and Robert A. Reckhow, *The Relative Efficiency of Propositional Proof Systems*, Journal of Symbolic Logic 44 (1979), 36–50, [DOI: 10.2307/2273702](https://doi.org/10.2307/2273702); or Jan Krajíček, *Proof Complexity*, Cambridge University Press, 2019, [DOI: 10.1017/9781108242066](https://doi.org/10.1017/9781108242066).

## License

MIT License. See [LICENSE](LICENSE).
