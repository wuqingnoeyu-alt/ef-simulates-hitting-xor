# v0.3 formalization: verified foundations

This branch advances the Lean proof of the uniform Extended Resolution simulation. It is not a v0.3 release and does not yet state the unconditional simulation theorem.

## What the kernel checks

| Layer | Checked result | Boundary |
|---|---|---|
| Affine elimination | `Affine.countCorrect`, `prefixSplit`, `countShape`: column elimination computes exactly the number of completions, and nonzero counts are powers of two. | The enumeration is a specification, not the elimination algorithm. |
| Standard certificate | `Affine.covers`, `sound`: pairwise disjointness and full volume force exactly one hit, and weakening yields CNF unsatisfiability. | Semantic soundness, not an ER proof-size bound. |
| Witnesses | `Affine.inconsistencyWitness`, `disjointWitness`, `entailmentWitness`: compressed GF(2) coefficients of the stated length, obtained without assuming they are part of a legal input. | The theorems establish identities for every assignment on the specified cube; they do not yet emit clauses for those identities. |
| Symbolic projection | `Affine.symbolicPrefix`, `advanceAtBoundary`, `projectionSize`: a fixed shift and projected affine system work for all assignments of the fixed bits, with the original row count. | With reversed variable order the symbolic fixed suffix is the original prefix; this Lean eliminator is not an assertion that the JavaScript backend and Lean are line-for-line identical. |
| Word encodings | `Word.rippleExact` and `leColumnCorrect`: arbitrary-width ripple bits plus carry equal the integer sum, and each least-significant-first comparator transition gives the correct new order. | Bit-level correctness, not yet a family of emitted clausal lemmas. |
| Syntactic steps | `ER.rupResolution`, `rupEmpty`, `Cut.build`, `GateEvaluations.linearBudget`: explicit unit reasons and bounded local cuts compile to ordinary resolution and weakening. | Bounds are in supplied witness size and cut depth, not yet in the original affine certificate size. |
| Circuit instantiation | Topological AND allocation enforces freshness; arbitrary rewiring preserves the evaluated outputs, propagatability and exact fresh gate count. | This is a generic circuit operation; it does not yet build all affine and word circuits from the input certificate. |
| Actual local clauses | `Circuit.emitLocal` creates bounded cuts from gate definitions and a finite truth-table fact; `emitWiredRow` transports one such implication to actual wires. A two-leaf XOR cancellation and every input row of a full-adder column emit pure resolution traces. | No supplied unit reasons are used in these examples. Cuts may only be charged as polynomial once the number of split inputs is bounded. |
| State transitions | A column derives every forbidden next-state row by finite local cuts, using earlier clauses as premises. A concrete unsigned self-comparison run of width `L` allocates exactly `6L` gates and uses at most `454L` resolution and weakening steps. | No earlier-state proofs are copied. The bound is on steps, not a global encoded length; this concrete run is reflexivity, not the bounded-addition or regrouping machine. |
| Ripple commutativity | A real circuit adds the two words in both orders. Given initial carry equivalence, the proof emits both binary equality clauses for every output bit and for the final carries. Its outputs evaluate to the two actual ripple sums. Width L needs exactly 22L new gates and at most 11000L resolution and weakening steps. | The bound is for this arithmetic template, not for encoded size or for the full affine certificate. |
| Parity witness normalization | The selected rows are combined into a single coefficient vector with its constant. For disjointness it is syntactically constant one on the active coordinates; for entailment its XOR with the target is syntactically zero. | The coefficient witness exists without an added certificate field. This result does not emit the gate clauses for the normalized XOR identity. |
| Two-row affine XOR | `emitAffinePair` starts with the three RHS units, derives the three-input XOR relation column by column, and emits the exact zero-row clause. The outputs evaluate to the two original deficits and the normalized sum deficit. For n coordinates it allocates 15n gates and adds at most 16128n+8 resolution/weakening steps. | This theorem generates one pair with fresh wires. A full witness must still share or equate accumulator wires across successive pairs and derive the linked row-zero and final constant/target clauses. |
| Normalized contradiction | `emitContradictoryAffinePair` uses the zero active coefficients and RHS one of a normalized pair to emit the constant-one unit on the exact same sum wire as the XOR relation. At width n it uses 15n gates and at most 18048n+8 trace steps. The untracked relation retains its old step bound. | This removes the terminal-unit assumption for an explicitly generated contradictory pair. Connecting all original row wires and the final sum of a full witness is separate. |
| Adjacent affine sums | `emitJoinedParity` builds two adjacent row-additions and derives equality between the outgoing and incoming accumulator wires. Both XOR relations are emitted at the actual output wires, using at most 90624n trace steps and exactly 30n gates. `joinedParitySeed` derives the initial relations and equality from RHS units; `joinedGuardedZeros` uses the emitted join to carry guarded zero in one resolution step. | This covers two adjacent additions at arbitrary width, not yet a whole selected-row witness with canonical, possibly previously allocated term wires. |
| Guarded witness propagation | Given the row-zero clauses and the local XOR relation clauses, `propagateWitnessZero` derives guarded zero for the final accumulator in at most `r(6g+12)` steps for `r` selected rows and guard width `g`. `closeWitnessConflict` derives the guard clause by one more resolution with the constant-one unit. | The local relation clauses and constant unit must be generated separately, not assumed in the final theorem. |
| Arbitrary-length affine chain | `propagateLinkedRows` consumes explicit local XOR, guarded row-zero and accumulator link clauses. Every step uses the previous output ID from the actual chain and reuses its clause instead of replaying steps. With r rows and guard width g, contradiction or entailment closure costs at most r(6g+13)+1 added clauses. A checked three-row example uses distinct accumulator IDs and rejects a skipped link. | This checks the assembly and closing step. It does not yet emit every required local clause directly from an original certificate or account for their encoded sizes. |
| Proof assembly | `ER.refuteOverfull`, `propagateFull`, `closeCover`, `finishEmission`: compose explicit local clauses and gate extensions with linear costs and a real `ER.Refutation`. | The local clauses must already have been emitted. They are not hypotheses added to the standard certificate. |

The proof of the RUP bridge retains literals already in the target and resolves away blockers justified by earlier forced units. A reason with (k) blockers costs at most (3k+1) added clauses. A depth-(d) cut with leaf budget (B) costs at most ((B+2)2^d-2) in this step metric. A chain ending in a checked leaf does not unfold the two-branch search tree. These bounds are kernel-checked and explicitly do not count an unrestricted cut as polynomial.

## Remaining obligations for the release

1. Generate all local clauses needed by the arbitrary-length assembler from the selected-row sequence, including original row-wire links and normalized constant/target clauses; instantiate the local state-transition emitter on the combined full-adder and comparison networks for bounded addition, saturation, and regrouping. Connect these to the selected-prefix substitutions.
2. From the standard certificate alone, construct the whole `ER.Emission`. In particular, neither the local count identities nor their clausal derivations may be new hypotheses of the final theorem.
3. Charge extensions, clause lengths and variable identifiers to the encoded original input, and prove a fixed explicit polynomial bound for the resulting refutation. Only then align the final paper and mark v0.3 released.

## Reproduce

Use Lean 4.16.0 (the workspace pin), then:

```sh
cd lean
lake build
lake env lean NoSorryCheck.lean
```

The audit covers 80 named declarations and allows only `propext`, `Classical.choice`, and `Quot.sound`. The compiled examples exercise a two-variable parity flat, contradictory affine rows, symbolic restriction, and a checked empty-clause proof from a unit trail. The unchanged [v0.2 verification report](verification.md) describes the independent DRAT/LRAT sample results, which are not a substitute for the general formalization.
