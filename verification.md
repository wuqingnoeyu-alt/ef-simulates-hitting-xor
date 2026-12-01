# Verification and research status

## v0.2: emitted proofs and independent replay

[Ubuntu proof-check run 46380432960](https://github.com/wuqingnoeyu-alt/ef-simulates-hitting-xor/actions/runs/46380432960) checked the implementation at commit `681772769acc153f3d7c466ad4f284b9889a5c21` with Node.js 24.22.3. **13/13 positive fixtures passed** forward DRAT checking and independently passed CakeML checking of elaborated LRAT. Both checkers rejected the valid proof when replayed against a satisfiable deletion of an essential input clause. All six malformed or invalid certificate tests were rejected. Determinism was tested by compiling twice and comparing both output strings for each fixture. The Windows local suite passed the same fixtures and input rejections; it does not replace the external Linux check.

External checker pins: [DRAT-trim 2e3b2dc](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985), [cake_lpr 033aad5](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2). An explicit empty input clause triggers DRAT-trim's trivial-UNSAT exit; for that one case, the LRAT proof cites the existing empty clause directly and CakeML checks it. Outputs are tested against the source clauses, not certificate facts imported as axioms. A natural mutation can preserve the validity of a certificate, so the negative suite targets actual violations rather than requiring every text change to be rejected.

All timings below are wall-clock milliseconds from one CI run, not a performance guarantee. DRAT steps include extension definitions. The dense fixtures add dependent rows, repeated variables and redundant constants; identical proof sizes are expected after canonicalization.

| Fixture | n | m | W | Extensions | DRAT steps | Compile ms | Forward DRAT ms | LRAT elaboration ms | CakeML ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| zero-vars | 0 | 1 | 3 | 1 | 3 | 1 | 38 | 36 | 2 |
| one-split | 1 | 2 | 5 | 1 | 6 | 10 | 37 | 42 | 2 |
| f2-3-non-parity-tree | 3 | 4 | 8 | 684 | 5080 | 95 | 45 | 43 | 2 |
| f2-3-redundant | 3 | 4 | 8 | 684 | 5080 | 65 | 44 | 43 | 3 |
| four-high-codim | 4 | 8 | 10 | 2373 | 20695 | 238 | 267 | 77 | 7 |
| four-dense | 4 | 8 | 10 | 2373 | 20695 | 235 | 273 | 83 | 6 |
| five-high-codim | 5 | 9 | 11 | 6006 | 43885 | 445 | 1689 | 442 | 19 |
| five-dense | 5 | 9 | 11 | 6006 | 43885 | 444 | 1581 | 411 | 19 |
| six-high-codim | 6 | 10 | 12 | 10149 | 76199 | 761 | 4318 | 1291 | 49 |
| six-dense | 6 | 10 | 12 | 10149 | 76199 | 782 | 4472 | 1246 | 49 |
| eight-high-codim | 8 | 11 | 14 | 26372 | 164628 | 1780 | 20341 | 3545 | 124 |
| eight-dense | 8 | 11 | 14 | 26372 | 164628 | 1774 | 20135 | 3572 | 123 |
| irrelevant-tautology-and-empty | 4 | 8 | 10 | 2373 | 20695 | 235 | 275 | 81 | 7 |

The exploratory 8-variable, 22-flat grid refinement emitted 585,717 steps and exceeded an initial 120 s forward-check budget. It is not a passing result. The final 8-variable fixtures use a chained refinement with the same maximal codimension (6), 11 nonempty flats and a roughly 20 s forward check.

## Mathematical and Lean scope

The v0.1 checks still pass: fixed-point arithmetic-state checks for all positive widths in the specified models; 45,987 oracle-count comparisons, 22,326 local recurrences, 3,215 covered assignments and 862 overfull-prefix descents. The finite affine regressions are not a proof of their general case. The mathematical construction is in [proof.md](proof.md); the circuit seam uses explicit fixed-cut RUP derivations in the emitter rather than a SAT oracle.

[Lean build and dependency audit run 46380432987](https://github.com/wuqingnoeyu-alt/ef-simulates-hitting-xor/actions/runs/46380432987) passed on Lean 4.16.0. It checked six declarations: one-bit full adder, finite-state invariant fold, bounded no-wrap/saturation, abstract prefix bound and saturation, and soundness of a pure clausal extension kernel. They have no `sorryAx` or custom axioms. Two have no axioms; the others use only the audited Lean standard axioms.

Those six declarations are not the general theorem, and the 13 DRAT/LRAT fixtures above are finite tests of the JavaScript emitter. The general result is [`ER.affineSparsePolynomialRefutation`](lean/HittingXor/SparsePolynomial.lean), described in [FORMALIZATION.md](FORMALIZATION.md): from a standard affine certificate and its original CNF it constructs a typed Extended Resolution derivation of the empty clause, and bounds the complete encoded output, including the raw-name dictionary and arena header, by `2^84 · L^23`. Lean does not certify the JavaScript compiler, does not prove a verified runtime bound, and does not formalize Extended Frege. The EF claim is only the standard p-equivalence with Extended Resolution.
