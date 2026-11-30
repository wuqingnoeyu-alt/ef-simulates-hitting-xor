# Verification and review status

## Uniform proof construction

The arithmetic seam is made explicit in §3 of the note. A proof generator can certify reachable states a column at a time using bounded-arity Frege derivations. The math proof uses this for fixed-arity sums and comparisons, with no overflowing addition used to conclude an inequality. Each replay renames extension variables and references inputs by wire. This is an argument about a uniform proof construction, not a claim that an EF emitter has been implemented.

## Reproducible checks

Run `node verify.mjs`. No dependencies or network access are needed.

- For the two bounded-addition implications, modular associativity, and modular commutativity/zero insertion, the script enumerates successive reachable state sets until a fixed point. The transition is width-independent. It checks the terminal predicate at **every** reachable width before stabilization and then for the invariant state set. This checks those specific finite-state arithmetic models for all positive widths; it is not a Frege proof trace.
- For the affine layer, the script constructs nested left-kernel bases by exhaustive enumeration of row masks on small inputs and compares predicted counts with the independent oracle that evaluates the original equations on every full assignment. Seeded cases use up to six variables. Parent/child recurrences, adaptive descent to a genuinely overfull leaf, and saturation on covering partitions are checked separately.
- Fixtures include the zero-variable case, inconsistent and dependent rows, volume matching despite an overlap and hole, and a partition of the three-dimensional cube into four affine lines with spanning directions. In the latter, every nonzero linear query splits at least one block, so it cannot be the first query of a parity decision tree realizing exactly those blocks as its leaves.

Expected local result: 45,987 count comparisons; 22,326 parent/child identities; 3,215 covered assignments; 862 descents from overfull prefixes. These are bounded tests of the affine model, not a proof of its general case.

## What independent reviewers should check first

1. The rank-drop case in §2 and the interpretation of the basis at the leaf.
2. The fixed-state gate derivations and the no-wrap premise in §3.
3. Substitution by fresh extension gates in §4 and the number of copied proofs in §6.
4. The comparison with CLIP, and the distinction between verification of a given certificate and finding one.

The source does not yet emit EF, ER or SAT proof files. Third-party proof checking and formalization are later work, not release criteria already met.
